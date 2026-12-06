import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28918

private inductive Node where
  | win (maskA maskB packP packQ : ℕ)
  | branch (v : ℕ) (children : List (ℕ × ℕ))

private inductive CTree where
  | leaf (val : Node)
  | node (sz : ℕ) (l r : CTree)

private def CTree.get : CTree → ℕ → Node
  | CTree.leaf v, _ => v
  | CTree.node sz l r, i => if i < sz then l.get i else r.get (i - sz)

private def nextOf (pack u : ℕ) : ℕ := (pack >>> (5 * u)) &&& 31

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
        decide (v < n) && decide ((N.getD v []).length ≤ 2) &&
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
      obtain ⟨⟨hv_lt, hv_len⟩, hall⟩ := hchk
      have hcardN : (N.getD v []).toFinset.card ≤ 2 := le_trans (List.toFinset_card_le _) hv_len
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

private def baseN : List (List ℕ) := [[1, 3], [2, 7], [0, 9], [1, 5], [0, 1], [2, 6], [1, 2], [2, 8], [0, 2], [0, 4]]

private def proofDAG : CTree :=
  CTree.node 50 (CTree.node 25 (CTree.node 12 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 45 402 67272707 1374390583520)) (CTree.node 1 (CTree.leaf (Node.win 5 410 2 3573413871840)) (CTree.leaf (Node.win 518 17 35184372098112 4)))) (CTree.node 1 (CTree.leaf (Node.win 516 403 70368744186880 274877907169)) (CTree.node 1 (CTree.leaf (Node.win 526 17 105553116308544 4)) (CTree.leaf (Node.win 548 403 175921927562240 274877907169))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 582 17 211107306284096 4)) (CTree.node 1 (CTree.leaf (Node.win 644 17 246359324107776 4)) (CTree.leaf (Node.win 772 17 283673999975424 4)))) (CTree.node 1 (CTree.leaf (Node.branch 9 [(1, 2), (2, 3), (3, 4), (5, 5), (6, 6), (7, 7), (8, 8)])) (CTree.node 1 (CTree.leaf (Node.win 37 410 67108869 3573413871840)) (CTree.leaf (Node.win 69 410 2147483654 3573413871840)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 518 401 35184372098112 274877906951)) (CTree.node 1 (CTree.leaf (Node.win 516 19 70368744186880 1)) (CTree.leaf (Node.win 526 401 105553116308544 274877906951)))) (CTree.node 1 (CTree.leaf (Node.win 548 19 175921927562240 1)) (CTree.node 1 (CTree.leaf (Node.win 582 401 211107306284096 274877906951)) (CTree.leaf (Node.win 644 19 246359324107776 1))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 772 19 283673999975424 1)) (CTree.node 1 (CTree.leaf (Node.branch 9 [(1, 12), (2, 13), (3, 14), (5, 15), (6, 16), (7, 17), (8, 18)])) (CTree.leaf (Node.win 133 26 68719476743 1081440)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 45 18 67272707 1048704)) (CTree.leaf (Node.win 133 114 68719476743 1276117152))) (CTree.node 1 (CTree.leaf (Node.win 45 82 67272707 1074790592)) (CTree.leaf (Node.win 133 282 68719476743 3298535964928))))))) (CTree.node 12 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 45 530 67272707 140737489404192)) (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 19), (3, 20), (4, 21), (5, 22), (6, 23), (8, 24), (9, 25)])) (CTree.leaf (Node.win 518 273 35184372098112 8)))) (CTree.node 1 (CTree.leaf (Node.win 516 147 70368744186880 225)) (CTree.node 1 (CTree.leaf (Node.win 526 273 105553116308544 8)) (CTree.leaf (Node.win 548 147 175921927562240 225))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 582 273 211107306284096 8)) (CTree.node 1 (CTree.leaf (Node.win 644 273 246359324107776 8)) (CTree.leaf (Node.win 772 147 283673999975424 225)))) (CTree.node 1 (CTree.leaf (Node.branch 9 [(1, 27), (2, 28), (3, 29), (5, 30), (6, 31), (7, 32), (8, 33)])) (CTree.node 1 (CTree.leaf (Node.win 45 146 67272707 34360787168)) (CTree.leaf (Node.win 261 154 8 103080296672)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 45 146 67272707 137440002272)) (CTree.node 1 (CTree.leaf (Node.win 261 242 8 173074809056)) (CTree.leaf (Node.win 45 210 67272707 207233220832)))) (CTree.node 1 (CTree.leaf (Node.win 45 658 67272707 141046727049440)) (CTree.node 1 (CTree.leaf (Node.branch 7 [(0, 34), (1, 35), (3, 36), (4, 37), (5, 38), (6, 39), (9, 40)])) (CTree.leaf (Node.win 517 410 9 3573413871840))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 0 [(2, 1), (4, 9), (5, 10), (6, 11), (7, 26), (8, 41), (9, 42)])) (CTree.node 1 (CTree.leaf (Node.win 45 402 67272707 4672925466848)) (CTree.leaf (Node.win 13 498 3 5773712163040)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 13 498 65539 5773712163040)) (CTree.leaf (Node.win 518 25 35184372098112 131075))) (CTree.node 1 (CTree.leaf (Node.win 518 57 35184372098112 163843)) (CTree.leaf (Node.win 77 434 2147680259 5772470649056)))))))) (CTree.node 25 (CTree.node 12 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 518 57 35184372098112 100827139)) (CTree.node 1 (CTree.leaf (Node.win 77 434 2147680259 5772571312352)) (CTree.leaf (Node.win 77 434 2147680259 5772671975648)))) (CTree.node 1 (CTree.leaf (Node.win 77 434 2147680259 5772705530080)) (CTree.node 1 (CTree.leaf (Node.win 77 946 2147680259 40957111173344)) (CTree.leaf (Node.branch 5 [(0, 48), (1, 49), (3, 50), (4, 51), (7, 52), (8, 53), (9, 54)]))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 518 153 35184372098112 229379)) (CTree.node 1 (CTree.leaf (Node.win 518 281 35184372098112 262147)) (CTree.leaf (Node.win 525 498 294915 5773712163040)))) (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 45), (2, 46), (4, 47), (6, 55), (7, 56), (8, 57), (9, 58)])) (CTree.node 1 (CTree.leaf (Node.win 556 147 105553183548416 225)) (CTree.leaf (Node.win 580 147 211108380025856 225)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 644 27 246359324107776 32865)) (CTree.node 1 (CTree.leaf (Node.win 644 115 246359324107776 1275068577)) (CTree.leaf (Node.win 644 275 246359324107776 257)))) (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 17), (3, 62), (4, 21), (5, 63), (6, 23), (8, 64), (9, 25)])) (CTree.node 1 (CTree.leaf (Node.branch 9 [(1, 59), (2, 28), (3, 60), (5, 30), (6, 61), (7, 65), (8, 33)])) (CTree.leaf (Node.win 5 154 2 103080296672))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 516 155 70368744186880 103079248097)) (CTree.node 1 (CTree.leaf (Node.win 548 155 175921927562240 103079248097)) (CTree.leaf (Node.win 772 155 283673999975424 103079248097)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 9 [(1, 2), (2, 68), (3, 4), (5, 69), (6, 6), (7, 7), (8, 70)])) (CTree.leaf (Node.win 37 154 67108869 103080296672))) (CTree.node 1 (CTree.leaf (Node.win 69 154 2147483654 103080296672)) (CTree.leaf (Node.win 133 370 68719476743 5498834256128))))))) (CTree.node 12 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 19), (3, 20), (4, 21), (5, 22), (6, 23), (8, 74), (9, 25)])) (CTree.node 1 (CTree.leaf (Node.win 517 154 9 103080296672)) (CTree.leaf (Node.branch 0 [(2, 67), (4, 71), (5, 72), (6, 73), (7, 75), (8, 36), (9, 76)])))) (CTree.node 1 (CTree.leaf (Node.win 13 242 3 173074809056)) (CTree.node 1 (CTree.leaf (Node.win 13 242 65539 173074809056)) (CTree.leaf (Node.win 77 178 2147680259 171833295072))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 77 178 2147680259 171933958368)) (CTree.node 1 (CTree.leaf (Node.win 77 178 2147680259 172034621664)) (CTree.leaf (Node.win 77 434 2147680259 5669626314976)))) (CTree.node 1 (CTree.leaf (Node.win 77 690 2147680259 35356473819360)) (CTree.node 1 (CTree.leaf (Node.branch 5 [(0, 48), (1, 80), (3, 50), (4, 81), (7, 82), (8, 83), (9, 84)])) (CTree.leaf (Node.win 518 409 35184372098112 274878136323)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 269 242 262147 173074809056)) (CTree.node 1 (CTree.leaf (Node.win 525 242 294915 173074809056)) (CTree.leaf (Node.branch 3 [(0, 78), (2, 79), (4, 47), (6, 85), (7, 86), (8, 87), (9, 88)])))) (CTree.node 1 (CTree.leaf (Node.win 516 243 70368744186880 173073760481)) (CTree.node 1 (CTree.leaf (Node.win 556 403 105553183548416 274877907169)) (CTree.leaf (Node.win 580 403 211108380025856 274877907169))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 772 243 283673999975424 173073760481)) (CTree.node 1 (CTree.leaf (Node.branch 9 [(1, 89), (2, 90), (3, 91), (5, 5), (6, 92), (7, 65), (8, 93)])) (CTree.leaf (Node.branch 7 [(0, 66), (1, 35), (3, 77), (4, 37), (5, 94), (6, 39), (9, 40)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 45 466 67272707 6873022464224)) (CTree.leaf (Node.win 45 402 67272707 7971460350176))) (CTree.node 1 (CTree.leaf (Node.win 45 914 67272707 150907971961056)) (CTree.leaf (Node.branch 8 [(1, 0), (3, 43), (4, 44), (5, 95), (6, 96), (7, 97), (9, 98)]))))))))

set_option maxHeartbeats 800000 in
private lemma proofDAG_ok : checkDAG baseN 10 2 4 proofDAG 7 [] 99 = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_28918

theorem PEqualNP.Outside.L_lib_28918 :
    let N : List (List ℕ) := [[1, 3], [2, 7], [0, 9], [1, 5], [0, 1], [2, 6], [1, 2], [2, 8], [0, 2], [0, 4]]
    ∀ M : List (List ℕ), M.length = 10 →
      (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 4 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
    := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_28918.checkDAG_sound (by omega) (by omega) hM 7 [] 99 (by simp) PEqualNP.Outside.L_lib_28918.proofDAG_ok
