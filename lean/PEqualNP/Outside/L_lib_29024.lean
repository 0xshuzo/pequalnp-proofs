import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29024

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

private def baseN : List (List ℕ) := [[4, 5], [2, 8], [0, 3], [0, 9], [1, 5, 6], [1, 6], [1, 7], [1, 2], [2, 3], [0, 6]]

private def proofDAG : CTree :=
  CTree.node 21 (CTree.node 10 (CTree.node 5 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 241 262 7722762244 2199023256640)) (CTree.leaf (Node.win 249 262 110801977348 2199023256640))) (CTree.node 1 (CTree.leaf (Node.win 240 262 145161715712 2199023256640)) (CTree.node 1 (CTree.leaf (Node.win 224 279 179516211200 2199024304196)) (CTree.leaf (Node.win 192 279 213674622976 2199024304196))))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 70 313 1073742912 3298540126212)) (CTree.leaf (Node.win 245 778 76308021252 38482907267328))) (CTree.node 1 (CTree.leaf (Node.win 83 780 1074790404 72567767731200)) (CTree.node 1 (CTree.leaf (Node.win 586 309 211107306569824 2199095607300)) (CTree.leaf (Node.win 82 293 1074790528 2199090364421)))))) (CTree.node 5 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 98 780 1107296416 72567767731200)) (CTree.leaf (Node.win 66 309 1073742016 2199095607300))) (CTree.node 1 (CTree.leaf (Node.win 194 309 35433480416 2199095607300)) (CTree.node 1 (CTree.leaf (Node.win 578 309 211107306275104 2199095607300)) (CTree.leaf (Node.branch 1 [(0, 7), (3, 8), (4, 9), (5, 10), (6, 11), (7, 12), (9, 13)]))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 87 776 1074790468 108851651444736)) (CTree.node 1 (CTree.leaf (Node.win 229 794 76302778373 144036024582400)) (CTree.leaf (Node.win 213 810 76241960964 179220429177088)))) (CTree.node 1 (CTree.leaf (Node.win 87 904 1074790468 249864017707008)) (CTree.node 1 (CTree.leaf (Node.win 87 776 1074790468 284773511888896)) (CTree.leaf (Node.branch 9 [(1, 6), (2, 14), (3, 15), (4, 16), (5, 17), (7, 18), (8, 19)]))))))) (CTree.node 11 (CTree.node 5 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 70 313 1073742912 3298640789508)) (CTree.leaf (Node.win 70 313 1073742912 3298674343940))) (CTree.node 1 (CTree.leaf (Node.win 70 441 1073742912 3573652914180)) (CTree.node 1 (CTree.leaf (Node.win 70 313 1073742912 3298808561668)) (CTree.leaf (Node.win 70 825 1073742912 3298842116100))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 5 [(0, 5), (2, 20), (3, 21), (4, 22), (7, 23), (8, 24), (9, 25)])) (CTree.node 1 (CTree.leaf (Node.win 753 262 316960407556 2199023256640)) (CTree.leaf (Node.branch 7 [(0, 0), (3, 1), (4, 2), (5, 3), (6, 4), (8, 26), (9, 27)])))) (CTree.node 1 (CTree.leaf (Node.win 212 299 76241965056 3298568438021)) (CTree.node 1 (CTree.leaf (Node.win 228 283 76437001216 3298535932164)) (CTree.leaf (Node.win 196 283 76235675648 3298535932164)))))) (CTree.node 5 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 196 283 76235676672 3298535932164)) (CTree.leaf (Node.win 83 260 1074790404 2199023263744))) (CTree.node 1 (CTree.leaf (Node.win 91 260 1074790500 2199023263744)) (CTree.node 1 (CTree.leaf (Node.win 82 260 1074790528 2199023263744)) (CTree.leaf (Node.win 98 260 1107296416 2199023263744))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 66 260 1073742016 2199023263744)) (CTree.node 1 (CTree.leaf (Node.win 194 260 35433480416 2199023263744)) (CTree.leaf (Node.win 595 260 1074790692 2199023263744)))) (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 33), (3, 34), (4, 35), (5, 36), (6, 37), (7, 38), (9, 39)])) (CTree.node 1 (CTree.leaf (Node.win 708 283 211182468211712 3298535932164)) (CTree.leaf (Node.branch 2 [(1, 28), (4, 29), (5, 30), (6, 31), (7, 32), (8, 40), (9, 41)])))))))

set_option maxHeartbeats 800000 in
private lemma proofDAG_ok : checkDAG baseN 10 6 8 proofDAG 7 [] 42 = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_29024

theorem PEqualNP.Outside.L_lib_29024 :
    let N : List (List ℕ) := [[4, 5], [2, 8], [0, 3], [0, 9], [1, 5, 6], [1, 6], [1, 7], [1, 2], [2, 3], [0, 6]]
    ∀ M : List (List ℕ), M.length = 10 →
      (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 8 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
    := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_29024.checkDAG_sound (by omega) (by omega) hM 7 [] 42 (by simp) PEqualNP.Outside.L_lib_29024.proofDAG_ok
