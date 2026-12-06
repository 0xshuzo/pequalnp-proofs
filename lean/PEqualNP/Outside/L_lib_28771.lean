import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28771

private inductive Node where
  | win (maskA maskB packP packQ : ℕ)
  | branch (v : ℕ) (children : List (ℕ × ℕ))

private inductive CTree where
  | leaf (val : Node)
  | node (sz : ℕ) (l r : CTree)

private def CTree.get : CTree → ℕ → Node
  | CTree.leaf v, _ => v
  | CTree.node sz l r, i => if i < sz then l.get i else r.get (i - sz)

private def nextOf (pack u : ℕ) : ℕ := (pack >>> (4 * u)) &&& 15

private def hasEdge (N : List (List ℕ)) (added : List (ℕ × ℕ)) (u y : ℕ) : Bool :=
  (N.getD u []).contains y || added.contains (u, y)

private def checkMask (N : List (List ℕ)) (n : ℕ) (added : List (ℕ × ℕ)) (mask pack : ℕ) : Bool :=
  (List.range n).all fun u =>
    if mask.testBit u then
      let y := nextOf pack u
      decide (y < n) && mask.testBit y && hasEdge N added u y
    else true

private def checkDAG (N : List (List ℕ)) (n s t : ℕ) (dag : CTree) : ℕ → List (ℕ × ℕ) → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, added, idx =>
    match dag.get idx with
    | Node.win maskA maskB packP packQ =>
        (maskA &&& maskB == 0) &&
        maskA.testBit s && maskB.testBit t &&
        checkMask N n added maskA packP &&
        checkMask N n added maskB packQ
    | Node.branch v children =>
        decide (v < n) &&
        (List.range n).all fun w =>
          if w == v || (N.getD v []).contains w then true
          else match children.lookup w with
            | none => false
            | some cid => checkDAG N n s t dag fuel ((v, w) :: added) cid

private lemma hasEdge_sound {N M : List (List ℕ)} {added : List (ℕ × ℕ)} {u y : ℕ}
    (hN : ∀ w ∈ N.getD u [], w ∈ M.getD u [])
    (hAdd : ∀ p ∈ added, p.2 ∈ M.getD p.1 [])
    (h : hasEdge N added u y = true) : y ∈ M.getD u [] := by
  unfold hasEdge at h
  rw [Bool.or_eq_true] at h
  rcases h with h1 | h2
  · exact hN y (by simpa [List.contains_iff_mem] using h1)
  · exact hAdd (u, y) (by simpa [List.contains_iff_mem] using h2)

private lemma checkMask_step {N M : List (List ℕ)} {n : ℕ} {added : List (ℕ × ℕ)} {mask pack : ℕ}
    (hNM : ∀ v < n, ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (hAdd : ∀ p ∈ added, p.2 ∈ M.getD p.1 [])
    (hchk : checkMask N n added mask pack = true)
    {u : ℕ} (hu_lt : u < n) (hu_bit : mask.testBit u = true) :
    nextOf pack u < n ∧ mask.testBit (nextOf pack u) = true ∧ nextOf pack u ∈ M.getD u [] := by
  unfold checkMask at hchk
  rw [List.all_eq_true] at hchk
  have h1 := hchk u (List.mem_range.mpr hu_lt)
  simp only [hu_bit, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1.1, h1.1.2, hasEdge_sound (hNM u hu_lt) hAdd h1.2⟩

private lemma bit_disjoint_ne {a b x y : ℕ} (hd : (a &&& b) = 0)
    (hx : a.testBit x = true) (hy : b.testBit y = true) : x ≠ y := by
  intro hxy; subst hxy
  have h0 : (a &&& b).testBit x = false := by rw [hd]; simp
  rw [Nat.testBit_and, hx, hy] at h0
  exact Bool.noConfusion h0

private lemma checkDAG_sound {N M : List (List ℕ)} {n s t : ℕ} {dag : CTree}
    (hs : s < n) (ht : t < n)
    (hN2 : ∀ v < n, (N.getD v []).length ≤ 2)
    (hM : ∀ v < n, (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (fuel : ℕ) (added : List (ℕ × ℕ)) (idx : ℕ)
    (hAdd : ∀ p ∈ added, p.2 ∈ M.getD p.1 [])
    (hchk : checkDAG N n s t dag fuel added idx = true) :
    ∃ p q : ℕ → ℕ, p 0 = s ∧ q 0 = t ∧
      (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  induction fuel generalizing added idx with
  | zero => exact Bool.noConfusion hchk
  | succ fuel ih =>
    unfold checkDAG at hchk
    cases hnd : dag.get idx with
    | win maskA maskB packP packQ =>
      rw [hnd] at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      obtain ⟨⟨⟨⟨hd, hsA⟩, htB⟩, hchkA⟩, hchkB⟩ := hchk
      let p : ℕ → ℕ := fun i => (nextOf packP)^[i] s
      let q : ℕ → ℕ := fun i => (nextOf packQ)^[i] t
      have hNM : ∀ v < n, ∀ w ∈ N.getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
      have hp : ∀ i, p i < n ∧ maskA.testBit (p i) = true := by
        intro i; induction i with
        | zero => exact ⟨hs, hsA⟩
        | succ i ihp =>
          have hstep := checkMask_step hNM hAdd hchkA ihp.1 ihp.2
          simpa [p, Function.iterate_succ_apply'] using ⟨hstep.1, hstep.2.1⟩
      have hq : ∀ i, q i < n ∧ maskB.testBit (q i) = true := by
        intro i; induction i with
        | zero => exact ⟨ht, htB⟩
        | succ i ihq =>
          have hstep := checkMask_step hNM hAdd hchkB ihq.1 ihq.2
          simpa [q, Function.iterate_succ_apply'] using ⟨hstep.1, hstep.2.1⟩
      refine ⟨p, q, rfl, rfl, fun i => ?_, fun i j => bit_disjoint_ne hd (hp i).2 (hq j).2⟩
      have hpS := checkMask_step hNM hAdd hchkA (hp i).1 (hp i).2
      have hqS := checkMask_step hNM hAdd hchkB (hq i).1 (hq i).2
      exact ⟨by simpa [p, Function.iterate_succ_apply'] using hpS.2.2, by simpa [q, Function.iterate_succ_apply'] using hqS.2.2⟩
    | branch v children =>
      rw [hnd] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
      obtain ⟨hv_lt, hall⟩ := hchk
      have hcardN : (N.getD v []).toFinset.card ≤ 2 := le_trans (List.toFinset_card_le _) (hN2 v hv_lt)
      have hcardM : 3 ≤ (M.getD v []).toFinset.card := (hM v hv_lt).2.2
      have hlt : (N.getD v []).toFinset.card < (M.getD v []).toFinset.card := by omega
      obtain ⟨w, hwM, hwN⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      rw [List.mem_toFinset] at hwM hwN
      obtain ⟨hw_lt, hw_ne⟩ := (hM v hv_lt).2.1 w hwM
      have hbranch := hall w (List.mem_range.mpr hw_lt)
      have hcond : (w == v || (N.getD v []).contains w) = false := by
        rw [Bool.or_eq_false_iff]
        refine ⟨beq_false_of_ne hw_ne, ?_⟩
        cases hc : (N.getD v []).contains w with
        | false => rfl
        | true => exact False.elim (hwN (List.contains_iff_mem.mp hc))
      rw [hcond] at hbranch
      simp only [Bool.false_eq_true, ↓reduceIte] at hbranch
      cases hlu : children.lookup w with
      | none => rw [hlu] at hbranch; exact Bool.noConfusion hbranch
      | some cid =>
        rw [hlu] at hbranch
        have hAdd' : ∀ p ∈ (v, w) :: added, p.2 ∈ M.getD p.1 [] := by
          intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
          · exact hwM
          · exact hAdd p hp'
        exact ih ((v, w) :: added) cid hAdd' hbranch

private def baseN : List (List ℕ) := [[1, 5], [3, 7], [0, 1], [4, 9], [2, 10], [1, 6], [1, 3], [3, 8], [3, 4], [2, 4], [0, 2]]

private def dagChunk0 : CTree :=
  CTree.node 64 (CTree.node 32 (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 30 97 147760 6291461)) (CTree.leaf (Node.win 406 617 19327484272 56659973))) (CTree.node 1 (CTree.leaf (Node.win 524 1491 137438991104 19344785521)) (CTree.leaf (Node.win 20 586 132096 68736290864)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 37 586 5 68736290864)) (CTree.leaf (Node.win 37 586 2097157 68736290864))) (CTree.node 1 (CTree.leaf (Node.win 556 1491 137442137344 19344785521)) (CTree.leaf (Node.win 53 586 4325381 68736290864))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 437 586 19334823941 68736290864)) (CTree.leaf (Node.win 309 586 17188388869 68736290864))) (CTree.node 1 (CTree.leaf (Node.win 548 1115 137448391936 17449009)) (CTree.leaf (Node.win 1061 586 10485765 68736290864)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 5 [(0, 4), (2, 5), (3, 6), (4, 7), (7, 8), (8, 9), (9, 10), (10, 11)])) (CTree.leaf (Node.win 5 586 2 68736290864))) (CTree.node 1 (CTree.leaf (Node.win 525 1490 137438990339 1118856413296)) (CTree.leaf (Node.win 391 1112 2147483761 3298585886720)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 391 1112 2147483761 4398097514496)) (CTree.leaf (Node.win 391 1144 2147483761 5497612288000))) (CTree.node 1 (CTree.leaf (Node.win 391 1112 2147483761 6597120770048)) (CTree.leaf (Node.win 525 1490 137438990339 7715926179952)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 525 1490 137438990339 8815437807728)) (CTree.leaf (Node.win 391 1624 2147483761 10170533560320))) (CTree.node 1 (CTree.leaf (Node.branch 10 [(1, 14), (3, 15), (4, 16), (5, 17), (6, 18), (7, 19), (8, 20), (9, 21)])) (CTree.leaf (Node.win 29 450 147459 6459228272))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 390 1113 10737418608 51003395)) (CTree.leaf (Node.win 29 482 147459 23640146032))) (CTree.node 1 (CTree.leaf (Node.win 29 450 147459 27934064752)) (CTree.leaf (Node.win 29 450 147459 32229032048)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 29 962 147459 109538443376)) (CTree.leaf (Node.win 1414 89 2244120412528 50348035))) (CTree.node 1 (CTree.leaf (Node.win 525 466 137438990339 19344195696)) (CTree.leaf (Node.win 1415 88 45097156721 50544640))))))) (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1415 120 45097156721 53821440)) (CTree.leaf (Node.win 1415 88 45097156721 50741248))) (CTree.node 1 (CTree.leaf (Node.win 525 466 137438990339 19344588912)) (CTree.leaf (Node.win 525 466 137438990339 19344654448)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1415 600 45097156721 274928844800)) (CTree.leaf (Node.branch 4 [(0, 29), (1, 30), (3, 31), (5, 32), (6, 33), (7, 34), (8, 35), (9, 36)]))) (CTree.node 1 (CTree.leaf (Node.branch 8 [(0, 22), (1, 23), (2, 24), (5, 25), (6, 26), (7, 27), (9, 28), (10, 37)])) (CTree.leaf (Node.win 21 586 131076 68736290864))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 557 1490 137442136069 1118856413296)) (CTree.leaf (Node.win 557 1490 137442136069 7715926179952))) (CTree.node 1 (CTree.leaf (Node.win 557 1490 137442136069 8815437807728)) (CTree.leaf (Node.branch 10 [(1, 40), (3, 15), (4, 16), (5, 17), (6, 18), (7, 41), (8, 42), (9, 21)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 61 450 3293189 6459228272)) (CTree.leaf (Node.win 390 1145 10737418608 54149125))) (CTree.node 1 (CTree.leaf (Node.win 422 1113 23623369072 51003398)) (CTree.leaf (Node.win 61 450 3293189 27934064752)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 61 450 3293189 32229032048)) (CTree.leaf (Node.win 61 962 3293189 109538443376))) (CTree.node 1 (CTree.leaf (Node.win 1414 121 2244120412528 53493765)) (CTree.leaf (Node.win 557 466 137442136069 19344195696)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 557 466 137442136069 19344588912)) (CTree.leaf (Node.win 557 466 137442136069 19344654448))) (CTree.node 1 (CTree.leaf (Node.branch 4 [(0, 50), (1, 51), (3, 31), (5, 32), (6, 33), (7, 52), (8, 53), (9, 36)])) (CTree.leaf (Node.branch 8 [(0, 43), (1, 44), (2, 45), (5, 46), (6, 47), (7, 48), (9, 49), (10, 54)]))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 405 586 19327483911 68736290864)) (CTree.leaf (Node.win 277 586 17180000264 68736290864))) (CTree.node 1 (CTree.leaf (Node.win 406 105 19327484272 53477381)) (CTree.leaf (Node.win 517 74 137438953481 16781360)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 45 1490 3153925 1118856413296)) (CTree.leaf (Node.win 517 1114 137438953481 3298552332336))) (CTree.node 1 (CTree.leaf (Node.win 45 1490 3153925 4417391296624)) (CTree.leaf (Node.win 517 1146 137438953481 5497576636464)))))))) (CTree.node 32 (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 45 1490 3153925 6616414552176)) (CTree.leaf (Node.win 45 1490 3153925 7715926179952))) (CTree.node 1 (CTree.leaf (Node.win 45 1490 3153925 8815437807728)) (CTree.leaf (Node.win 45 2002 3153925 9983668912240)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 10 [(1, 60), (3, 61), (4, 62), (5, 63), (6, 64), (7, 65), (8, 66), (9, 67)])) (CTree.leaf (Node.win 407 104 19327484017 53497856))) (CTree.node 1 (CTree.leaf (Node.win 407 72 19327484017 50356224)) (CTree.leaf (Node.win 517 202 137438953481 822112304))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 517 330 137438953481 12901711920)) (CTree.leaf (Node.win 406 1129 19327484272 53518341))) (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 58), (1, 59), (2, 68), (5, 69), (6, 70), (7, 71), (8, 72), (10, 73)])) (CTree.leaf (Node.win 1029 586 10 68736290864)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 0 [(2, 13), (3, 38), (4, 39), (6, 55), (7, 56), (8, 57), (9, 74), (10, 75)])) (CTree.leaf (Node.win 406 105 19327484272 56623109))) (CTree.node 1 (CTree.leaf (Node.win 549 74 137448390661 16781360)) (CTree.leaf (Node.win 549 1114 137448390661 1099529076784)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 549 1114 137448390661 3298552332336)) (CTree.leaf (Node.win 549 1114 137448390661 4398063960112))) (CTree.node 1 (CTree.leaf (Node.win 5 1146 2 5497576636464)) (CTree.leaf (Node.win 13 1522 8195 5516903972976)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 391 1144 2147483761 5497615433728)) (CTree.leaf (Node.win 391 1144 6442451057 5497615433728))) (CTree.node 1 (CTree.leaf (Node.win 391 1144 10737418353 5497615433728)) (CTree.leaf (Node.win 549 450 137448390661 27934064752))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 391 1144 32212254833 5497615433728)) (CTree.leaf (Node.win 903 1144 109521666161 5497615433728))) (CTree.node 1 (CTree.leaf (Node.win 1414 121 2244120412528 56639493)) (CTree.leaf (Node.win 549 90 137448390661 16859184)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1415 120 45097156721 56967168)) (CTree.leaf (Node.win 549 218 137448390661 822558768))) (CTree.node 1 (CTree.leaf (Node.win 549 346 137448390661 12902219824)) (CTree.leaf (Node.branch 4 [(0, 90), (1, 91), (3, 31), (5, 92), (6, 33), (7, 93), (8, 94), (9, 36)]))))))) (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 8 [(0, 84), (1, 85), (2, 86), (5, 46), (6, 87), (7, 88), (9, 89), (10, 95)])) (CTree.leaf (Node.branch 0 [(2, 82), (3, 83), (4, 39), (6, 96), (7, 56), (8, 57), (9, 63), (10, 75)]))) (CTree.node 1 (CTree.leaf (Node.win 549 1114 137448390661 6597087215664)) (CTree.leaf (Node.win 549 1242 137448390661 7697404149808)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 549 1370 137448390661 8808995373104)) (CTree.leaf (Node.win 391 1624 6442451057 10170533560320))) (CTree.node 1 (CTree.leaf (Node.win 391 1624 10737418353 10170533560320)) (CTree.leaf (Node.win 423 1624 23623368817 10170533560320))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 391 1624 32212254833 10170533560320)) (CTree.leaf (Node.win 902 1145 109521666416 57294853))) (CTree.node 1 (CTree.leaf (Node.branch 8 [(0, 21), (1, 101), (2, 102), (5, 103), (6, 87), (7, 104), (9, 105), (10, 95)])) (CTree.leaf (Node.branch 10 [(1, 79), (3, 80), (4, 81), (5, 97), (6, 98), (7, 99), (8, 100), (9, 106)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 407 104 19327484017 56643584)) (CTree.leaf (Node.win 549 202 137448390661 822112304))) (CTree.node 1 (CTree.leaf (Node.win 549 330 137448390661 12901711920)) (CTree.leaf (Node.win 406 1129 19327484272 56664069)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 77), (1, 78), (2, 107), (5, 108), (6, 70), (7, 109), (8, 110), (10, 111)])) (CTree.leaf (Node.branch 5 [(0, 4), (2, 5), (3, 76), (4, 7), (7, 8), (8, 9), (9, 112), (10, 11)]))) (CTree.node 1 (CTree.leaf (Node.win 404 586 19327485696 68736290864)) (CTree.leaf (Node.win 276 586 17180002304 68736290864)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 516 1115 137438955776 17449009)) (CTree.leaf (Node.win 1028 586 2199023258112 68736290864))) (CTree.node 1 (CTree.leaf (Node.branch 2 [(3, 2), (4, 3), (5, 12), (6, 113), (7, 114), (8, 115), (9, 116), (10, 117)])) (CTree.leaf (Node.win 407 584 19327484017 206208798720))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 407 616 19327484017 343654043648)) (CTree.leaf (Node.win 407 584 19327484017 412367228928))) (CTree.node 1 (CTree.leaf (Node.win 7 712 1 481892012032)) (CTree.leaf (Node.win 7 712 33 481892012032)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 23 712 131137 481892012032)) (CTree.leaf (Node.win 39 712 1048657 481892012032))) (CTree.node 1 (CTree.leaf (Node.win 37 714 5 481858457648)) (CTree.leaf (Node.win 37 714 2097157 481858457648))))))))

private def dagChunk1 : CTree :=
  CTree.node 46 (CTree.node 23 (CTree.node 11 (CTree.node 5 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 61 66 3293189 16777312)) (CTree.leaf (Node.win 53 714 4325381 481858457648))) (CTree.node 1 (CTree.leaf (Node.win 189 66 812793861 16777312)) (CTree.node 1 (CTree.leaf (Node.win 317 66 12893437957 16777312)) (CTree.leaf (Node.win 549 66 137448390661 16777312))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 1061 714 10485765 481858457648)) (CTree.node 1 (CTree.leaf (Node.branch 5 [(0, 126), (2, 127), (3, 128), (4, 129), (7, 130), (8, 131), (9, 132), (10, 133)])) (CTree.leaf (Node.win 279 712 17180000385 481892012032)))) (CTree.node 1 (CTree.leaf (Node.win 518 1145 137438953872 57294853)) (CTree.node 1 (CTree.leaf (Node.win 1031 712 161 481892012032)) (CTree.leaf (Node.branch 1 [(0, 122), (2, 123), (4, 124), (5, 125), (6, 134), (8, 135), (9, 136), (10, 137)])))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 135 840 113 562691084288)) (CTree.node 1 (CTree.leaf (Node.win 135 840 268435569 562691084288)) (CTree.leaf (Node.win 135 840 536871025 562691084288)))) (CTree.node 1 (CTree.leaf (Node.win 151 840 1073873009 562691084288)) (CTree.node 1 (CTree.leaf (Node.win 167 840 1343225969 562691084288)) (CTree.leaf (Node.win 37 842 5 562657529904))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 37 842 2097157 562657529904)) (CTree.node 1 (CTree.leaf (Node.win 61 194 3293189 1627390064)) (CTree.leaf (Node.win 53 842 4325381 562657529904)))) (CTree.node 1 (CTree.leaf (Node.win 7 840 1 562691084288)) (CTree.node 1 (CTree.leaf (Node.win 7 840 33 562691084288)) (CTree.leaf (Node.win 23 840 131137 562691084288))))))) (CTree.node 11 (CTree.node 5 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 39 840 1048657 562691084288)) (CTree.leaf (Node.win 28 194 148224 1627390064))) (CTree.node 1 (CTree.leaf (Node.win 20 842 132096 562657529904)) (CTree.node 1 (CTree.leaf (Node.win 684 1363 138251638016 17197301889)) (CTree.leaf (Node.win 5 842 2 562657529904))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 29 194 147459 1627390064)) (CTree.node 1 (CTree.leaf (Node.win 21 842 131076 562657529904)) (CTree.leaf (Node.win 437 74 19334823941 16781360)))) (CTree.node 1 (CTree.leaf (Node.win 173 1362 812654597 1116708929664)) (CTree.node 1 (CTree.leaf (Node.win 263 1240 129 7697437704192)) (CTree.leaf (Node.win 173 1362 812654597 8813290324096)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 10 [(1, 159), (3, 15), (4, 16), (5, 84), (6, 18), (7, 160), (8, 161), (9, 21)])) (CTree.node 1 (CTree.leaf (Node.win 173 322 812654597 4311744640)) (CTree.leaf (Node.win 390 1145 10737418608 57294853)))) (CTree.node 1 (CTree.leaf (Node.win 173 322 812654597 25786581120)) (CTree.node 1 (CTree.leaf (Node.win 390 1145 32212255088 57294853)) (CTree.leaf (Node.win 173 834 812654597 588427296896))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 173 338 812654597 17196712064)) (CTree.node 1 (CTree.leaf (Node.win 1287 216 42949673089 856113152)) (CTree.leaf (Node.win 173 338 812654597 17197170816)))) (CTree.node 1 (CTree.leaf (Node.branch 4 [(0, 90), (1, 168), (3, 31), (5, 92), (6, 33), (7, 169), (8, 170), (9, 36)])) (CTree.node 1 (CTree.leaf (Node.branch 8 [(0, 162), (1, 163), (2, 164), (5, 46), (6, 165), (7, 166), (9, 167), (10, 171)])) (CTree.leaf (Node.win 279 200 17180000385 855666688)))))))) (CTree.node 23 (CTree.node 11 (CTree.node 5 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 685 1362 138251636741 1116708929664)) (CTree.leaf (Node.win 685 1362 138251636741 8813290324096))) (CTree.node 1 (CTree.leaf (Node.branch 10 [(1, 174), (3, 15), (4, 16), (5, 84), (6, 18), (7, 160), (8, 175), (9, 21)])) (CTree.node 1 (CTree.leaf (Node.win 189 322 812793861 4311744640)) (CTree.leaf (Node.win 189 322 812793861 25786581120))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 189 834 812793861 588427296896)) (CTree.node 1 (CTree.leaf (Node.win 685 338 138251636741 17196712064)) (CTree.leaf (Node.win 685 338 138251636741 17197170816)))) (CTree.node 1 (CTree.leaf (Node.branch 4 [(0, 90), (1, 180), (3, 31), (5, 92), (6, 33), (7, 169), (8, 181), (9, 36)])) (CTree.node 1 (CTree.leaf (Node.branch 8 [(0, 176), (1, 177), (2, 164), (5, 46), (6, 178), (7, 166), (9, 179), (10, 182)])) (CTree.leaf (Node.branch 3 [(0, 77), (1, 158), (2, 172), (5, 108), (6, 70), (7, 173), (8, 183), (10, 111)])))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 141 354 805314567 21492662400)) (CTree.node 1 (CTree.leaf (Node.branch 8 [(0, 162), (1, 163), (2, 164), (5, 185), (6, 165), (7, 166), (9, 167), (10, 171)])) (CTree.leaf (Node.win 157 354 805453831 21492662400)))) (CTree.node 1 (CTree.leaf (Node.branch 8 [(0, 176), (1, 177), (2, 164), (5, 187), (6, 178), (7, 166), (9, 179), (10, 182)])) (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 77), (1, 158), (2, 186), (5, 108), (6, 70), (7, 173), (8, 188), (10, 111)])) (CTree.leaf (Node.win 285 194 12885049352 1627390064))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 517 194 137438953481 1627390064)) (CTree.node 1 (CTree.leaf (Node.win 1029 842 10 562657529904)) (CTree.leaf (Node.branch 0 [(2, 155), (3, 156), (4, 157), (6, 184), (7, 189), (8, 190), (9, 191), (10, 192)])))) (CTree.node 1 (CTree.leaf (Node.win 652 1363 138244298496 17197301889)) (CTree.node 1 (CTree.leaf (Node.win 284 194 12885051392 1627390064)) (CTree.leaf (Node.win 1028 842 2199023258112 562657529904))))))) (CTree.node 11 (CTree.node 5 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 2 [(3, 152), (4, 153), (5, 154), (6, 193), (7, 194), (8, 195), (9, 116), (10, 196)])) (CTree.leaf (Node.win 1031 840 161 562691084288))) (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 148), (2, 149), (4, 150), (5, 151), (6, 130), (8, 197), (9, 136), (10, 198)])) (CTree.node 1 (CTree.leaf (Node.win 317 194 12893437957 1627390064)) (CTree.leaf (Node.win 549 194 137448390661 1627390064))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 1061 842 10485765 562657529904)) (CTree.node 1 (CTree.leaf (Node.branch 5 [(0, 144), (2, 145), (3, 146), (4, 147), (7, 199), (8, 200), (9, 201), (10, 202)])) (CTree.leaf (Node.win 646 1145 139854872944 57294853)))) (CTree.node 1 (CTree.leaf (Node.win 1159 840 2684354673 562691084288)) (CTree.node 1 (CTree.leaf (Node.branch 7 [(0, 139), (1, 140), (2, 141), (4, 142), (5, 143), (6, 203), (9, 204), (10, 205)])) (CTree.leaf (Node.win 406 1641 19327484272 687251427333)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 9 [(0, 1), (1, 118), (3, 119), (5, 120), (6, 121), (7, 138), (8, 206), (10, 207)])) (CTree.node 1 (CTree.leaf (Node.win 526 1137 137438990640 74055685)) (CTree.leaf (Node.win 31 96 147505 90177536)))) (CTree.node 1 (CTree.leaf (Node.win 526 1521 137438990640 19451740165)) (CTree.node 1 (CTree.leaf (Node.win 526 1393 137438990640 17321033733)) (CTree.leaf (Node.win 14 1649 4400 275035848709))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 14 1649 8496 275035848709)) (CTree.node 1 (CTree.leaf (Node.win 142 1649 805335344 275035848709)) (CTree.leaf (Node.win 270 1649 12884934960 275035848709)))) (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 77), (1, 213), (2, 214), (5, 108), (6, 70), (7, 215), (8, 216), (10, 111)])) (CTree.node 1 (CTree.leaf (Node.win 30 1121 147760 174063621)) (CTree.leaf (Node.branch 6 [(0, 0), (2, 208), (4, 209), (5, 210), (7, 211), (8, 212), (9, 217), (10, 218)]))))))))

private def proofDAG : CTree :=
  CTree.node 128 (dagChunk0) (dagChunk1)

set_option maxHeartbeats 800000 in
private lemma proofDAG_ok : checkDAG baseN 11 2 6 proofDAG 12 [] 219 = true := by
  decide +kernel

private lemma baseN_len : ∀ v < 11, (baseN.getD v []).length ≤ 2 := by
  decide

end PEqualNP.Outside.L_lib_28771

theorem PEqualNP.Outside.L_lib_28771 :
    let N : List (List ℕ) := [[1, 5], [3, 7], [0, 1], [4, 9], [2, 10], [1, 6], [1, 3], [3, 8], [3, 4], [2, 4], [0, 2]]
    ∀ M : List (List ℕ), M.length = 11 →
      (∀ v : ℕ, v < 11 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 6 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
    := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_28771.checkDAG_sound (by omega) (by omega) PEqualNP.Outside.L_lib_28771.baseN_len hM 12 [] 219 (by simp) PEqualNP.Outside.L_lib_28771.proofDAG_ok
