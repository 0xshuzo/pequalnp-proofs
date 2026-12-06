import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29008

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

private def baseN : List (List ℕ) := [[3, 4], [5, 6], [0, 7], [8, 9], [1, 2], [0, 2, 6], [0, 2], [0, 3], [1, 4, 9], [1, 4]]

private def proofDAG : CTree :=
  CTree.node 25 (CTree.node 12 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 285 610 4398048870403 35185647157408)) (CTree.node 1 (CTree.leaf (Node.win 21 874 2097156 36287306530976)) (CTree.leaf (Node.win 35 924 161 145238616448000)))) (CTree.node 1 (CTree.leaf (Node.win 5 626 2 35188869431456)) (CTree.node 1 (CTree.leaf (Node.win 33 974 5 36389110684864)) (CTree.leaf (Node.win 65 942 6 36387030310048))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 129 626 7 35188869431456)) (CTree.node 1 (CTree.leaf (Node.win 291 668 1099511627944 140840569969664)) (CTree.leaf (Node.win 17 942 4 36387030310048)))) (CTree.node 1 (CTree.leaf (Node.win 281 678 4398049918979 35218798943392)) (CTree.node 1 (CTree.leaf (Node.win 299 660 1099511890083 140806209936384)) (CTree.leaf (Node.win 299 660 1099511890083 140874929413120)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 331 692 1099511890115 140909356260352)) (CTree.node 1 (CTree.leaf (Node.win 299 724 1099511890083 140945796373504)) (CTree.leaf (Node.win 9 934 3 36558828739744)))) (CTree.node 1 (CTree.leaf (Node.win 43 916 32931 145410414877696)) (CTree.node 1 (CTree.leaf (Node.win 13 626 65539 35188869431456)) (CTree.leaf (Node.win 25 934 3276803 36558828739744))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 41 966 163843 36560909114560)) (CTree.node 1 (CTree.leaf (Node.win 73 934 196611 36558828739744)) (CTree.leaf (Node.win 137 626 229379 35188869431456)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 14), (1, 15), (2, 16), (4, 17), (5, 18), (6, 19), (7, 20)])) (CTree.leaf (Node.win 299 660 1099511890083 141046728104960))) (CTree.node 1 (CTree.leaf (Node.branch 7 [(1, 9), (2, 10), (4, 11), (5, 12), (6, 13), (8, 21), (9, 22)])) (CTree.leaf (Node.win 49 974 5242884 36389110684864))))))) (CTree.node 12 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 299 592 1099511890083 140741789614080)) (CTree.node 1 (CTree.leaf (Node.win 409 550 4398054113283 35184439198880)) (CTree.leaf (Node.win 145 814 7340036 36283951090848)))) (CTree.node 1 (CTree.leaf (Node.win 299 532 1099511890083 140737490456576)) (CTree.node 1 (CTree.leaf (Node.win 331 564 1099511890115 140737557566464)) (CTree.leaf (Node.win 299 596 1099511890083 140739637942272))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 145 806 7340036 36283950833824)) (CTree.node 1 (CTree.leaf (Node.win 299 532 1099511890083 140737490461696)) (CTree.leaf (Node.branch 2 [(1, 26), (3, 27), (4, 28), (5, 29), (6, 30), (8, 31), (9, 32)])))) (CTree.node 1 (CTree.leaf (Node.win 273 686 4398054899716 35287518715040)) (CTree.node 1 (CTree.leaf (Node.win 299 528 1099511890083 140737497792512)) (CTree.leaf (Node.branch 4 [(0, 8), (3, 23), (5, 24), (6, 25), (7, 33), (8, 34), (9, 35)])))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 51 908 1048740 80367428312064)) (CTree.node 1 (CTree.leaf (Node.win 51 776 1048740 115448721178624)) (CTree.leaf (Node.win 83 940 1048772 185920611687424)))) (CTree.node 1 (CTree.leaf (Node.win 51 972 1048740 221107064151040)) (CTree.node 1 (CTree.leaf (Node.win 51 904 1048740 256289288749056)) (CTree.leaf (Node.win 51 768 1048740 291370581360640))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 9 [(0, 36), (2, 37), (3, 38), (5, 39), (6, 40), (7, 41), (8, 42)])) (CTree.node 1 (CTree.leaf (Node.branch 0 [(1, 2), (2, 3), (5, 4), (6, 5), (7, 6), (8, 7), (9, 43)])) (CTree.leaf (Node.win 285 610 4398048870403 35189942124704)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 21 1002 2097156 36394680713376)) (CTree.leaf (Node.win 21 866 2097156 36292674977952))) (CTree.node 1 (CTree.leaf (Node.win 285 610 4398048870403 35194237092000)) (CTree.leaf (Node.branch 6 [(1, 0), (3, 1), (4, 44), (5, 45), (7, 46), (8, 47), (9, 48)])))))))

set_option maxHeartbeats 800000 in
private lemma proofDAG_ok : checkDAG baseN 10 0 9 proofDAG 8 [] 49 = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_29008

theorem PEqualNP.Outside.L_lib_29008 :
    let N : List (List ℕ) := [[3, 4], [5, 6], [0, 7], [8, 9], [1, 2], [0, 2, 6], [0, 2], [0, 3], [1, 4, 9], [1, 4]]
    ∀ M : List (List ℕ), M.length = 10 →
      (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 9 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
    := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_29008.checkDAG_sound (by omega) (by omega) hM 8 [] 49 (by simp) PEqualNP.Outside.L_lib_29008.proofDAG_ok
