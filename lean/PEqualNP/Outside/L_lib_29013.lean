import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29013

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

private def baseN : List (List ℕ) := [[4, 6], [2, 7], [3, 5], [8, 9], [1, 2, 6], [0, 1], [1, 2], [2, 3], [0, 5, 9], [0, 5]]

private def proofDAG : CTree :=
  CTree.node 20 (CTree.node 10 (CTree.node 5 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 302 81 5497591958592 6291460)) (CTree.leaf (Node.win 38 345 33559616 3227779076))) (CTree.node 1 (CTree.leaf (Node.win 302 80 5497591958592 4301258752)) (CTree.node 1 (CTree.leaf (Node.win 53 970 2102276 45184129958112)) (CTree.leaf (Node.win 179 844 1048804 80266496576512))))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 179 844 1048804 115450868665344)) (CTree.leaf (Node.win 163 860 225 150635242851328))) (CTree.node 1 (CTree.leaf (Node.win 37 986 5122 150737247273184)) (CTree.node 1 (CTree.leaf (Node.win 426 85 5600671170784 2149580804)) (CTree.leaf (Node.win 297 70 262147 1073742912)))))) (CTree.node 5 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 297 86 262147 1074794560)) (CTree.leaf (Node.win 297 70 262147 1073748032))) (CTree.node 1 (CTree.leaf (Node.win 297 198 262147 69793225792)) (CTree.node 1 (CTree.leaf (Node.win 698 325 140840602468576 2147491846)) (CTree.leaf (Node.win 297 598 262147 140738563155008))))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 2 [(0, 8), (1, 9), (4, 10), (6, 11), (7, 12), (8, 13), (9, 14)])) (CTree.leaf (Node.win 33 862 5 150634168060992))) (CTree.node 1 (CTree.leaf (Node.win 161 862 7 150634168060992)) (CTree.node 1 (CTree.leaf (Node.win 289 606 8 140738563443776)) (CTree.leaf (Node.win 545 70 9 1073742912))))))) (CTree.node 10 (CTree.node 5 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 545 86 9 1074794560)) (CTree.leaf (Node.win 179 68 1048804 2147489792))) (CTree.node 1 (CTree.leaf (Node.win 545 198 9 69793225792)) (CTree.node 1 (CTree.leaf (Node.win 426 597 5600671170784 2149590020)) (CTree.leaf (Node.branch 2 [(0, 8), (1, 19), (4, 20), (6, 21), (7, 22), (8, 13), (9, 23)]))))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 0 [(1, 6), (2, 7), (3, 15), (5, 16), (7, 17), (8, 18), (9, 24)])) (CTree.leaf (Node.win 179 844 1048804 221003984931840))) (CTree.node 1 (CTree.leaf (Node.win 53 970 2102276 256290362491104)) (CTree.node 1 (CTree.leaf (Node.win 179 844 1048804 291372729109504)) (CTree.leaf (Node.branch 9 [(1, 3), (2, 4), (3, 5), (4, 25), (6, 26), (7, 27), (8, 28)])))))) (CTree.node 5 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 317 194 2362372 35433480416)) (CTree.leaf (Node.win 178 333 137473556704 2147748870))) (CTree.node 1 (CTree.leaf (Node.win 162 349 171832246496 2149846020)) (CTree.node 1 (CTree.leaf (Node.win 317 194 2362372 207232172256)) (CTree.leaf (Node.win 418 605 5772469600480 2149878788))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 674 349 176231131644128 2149846020)) (CTree.node 1 (CTree.leaf (Node.branch 7 [(0, 29), (1, 30), (4, 31), (5, 32), (6, 33), (8, 34), (9, 35)])) (CTree.leaf (Node.win 38 473 33559616 110601961476)))) (CTree.node 1 (CTree.leaf (Node.win 558 337 175921894296640 8596226052)) (CTree.node 1 (CTree.leaf (Node.win 302 593 5497591958592 9669967876)) (CTree.leaf (Node.branch 6 [(0, 0), (3, 1), (4, 2), (5, 36), (7, 37), (8, 38), (9, 39)])))))))

set_option maxHeartbeats 800000 in
private lemma proofDAG_ok : checkDAG baseN 10 5 6 proofDAG 7 [] 40 = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_29013

theorem PEqualNP.Outside.L_lib_29013 :
    let N : List (List ℕ) := [[4, 6], [2, 7], [3, 5], [8, 9], [1, 2, 6], [0, 1], [1, 2], [2, 3], [0, 5, 9], [0, 5]]
    ∀ M : List (List ℕ), M.length = 10 →
      (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 6 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
    := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_29013.checkDAG_sound (by omega) (by omega) hM 7 [] 40 (by simp) PEqualNP.Outside.L_lib_29013.proofDAG_ok
