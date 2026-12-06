import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29011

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

private def baseN : List (List ℕ) := [[5, 8], [2, 6], [3, 4], [7, 9], [0, 1], [1, 2, 8], [2, 3], [0, 4, 9], [1, 2], [0, 4]]

private def proofDAG : CTree :=
  CTree.node 18 (CTree.node 9 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 218 293 140661457088 2199090364421)) (CTree.leaf (Node.win 235 276 3255009477 2199025356800))) (CTree.node 1 (CTree.leaf (Node.win 152 262 137442328576 1099511628864)) (CTree.leaf (Node.win 203 308 3221455041 2199095611392)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 188 323 137511537664 1099511627976)) (CTree.leaf (Node.win 141 322 232450 1100585369792))) (CTree.node 1 (CTree.leaf (Node.win 141 338 232450 1103807643840)) (CTree.node 1 (CTree.leaf (Node.win 141 354 232450 1104913891520)) (CTree.leaf (Node.win 525 466 297986 1244467822784)))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 141 322 232450 1108101562560)) (CTree.leaf (Node.win 141 850 232450 141846664708288))) (CTree.node 1 (CTree.leaf (Node.branch 6 [(0, 4), (1, 5), (4, 6), (5, 7), (7, 8), (8, 9), (9, 10)])) (CTree.leaf (Node.win 137 262 229379 1099511628864)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 153 262 229380 1099511628864)) (CTree.leaf (Node.win 201 262 3221454854 1099511628864))) (CTree.node 1 (CTree.leaf (Node.win 137 262 229383 1099511628864)) (CTree.node 1 (CTree.leaf (Node.win 649 262 229385 1099511628864)) (CTree.leaf (Node.branch 0 [(1, 3), (2, 11), (3, 12), (4, 13), (6, 14), (7, 15), (9, 16)]))))))) (CTree.node 9 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 216 262 140666699776 1099511628864)) (CTree.leaf (Node.win 152 262 137446522880 1099511628864))) (CTree.node 1 (CTree.leaf (Node.win 235 276 3255009477 2199031648256)) (CTree.leaf (Node.win 235 788 3255009477 142936521052160)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 4 [(2, 1), (3, 2), (5, 17), (6, 18), (7, 19), (8, 20), (9, 21)])) (CTree.leaf (Node.win 218 292 140661457088 2199090369536))) (CTree.node 1 (CTree.leaf (Node.win 171 324 33783813 2201170745344)) (CTree.node 1 (CTree.leaf (Node.win 171 324 33783909 2201170745344)) (CTree.leaf (Node.win 187 324 33783941 2201170745344)))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 171 324 33783973 2201170745344)) (CTree.leaf (Node.win 171 324 33784037 2201170745344))) (CTree.node 1 (CTree.leaf (Node.win 173 258 67341317 1099511628032)) (CTree.leaf (Node.win 683 324 33784101 2201170745344)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 24), (3, 25), (4, 26), (5, 27), (7, 28), (8, 29), (9, 30)])) (CTree.leaf (Node.win 602 421 140740710924480 2199090371589))) (CTree.node 1 (CTree.leaf (Node.win 235 260 3255009477 2199023263744)) (CTree.node 1 (CTree.leaf (Node.win 218 805 140661457088 2199090373637)) (CTree.leaf (Node.branch 2 [(0, 0), (1, 22), (5, 23), (6, 31), (7, 32), (8, 33), (9, 34)])))))))

set_option maxHeartbeats 800000 in
private lemma proofDAG_ok : checkDAG baseN 10 3 8 proofDAG 6 [] 35 = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_29011

theorem PEqualNP.Outside.L_lib_29011 :
    let N : List (List ℕ) := [[5, 8], [2, 6], [3, 4], [7, 9], [0, 1], [1, 2, 8], [2, 3], [0, 4, 9], [1, 2], [0, 4]]
    ∀ M : List (List ℕ), M.length = 10 →
      (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 8 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
    := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_29011.checkDAG_sound (by omega) (by omega) hM 6 [] 35 (by simp) PEqualNP.Outside.L_lib_29011.proofDAG_ok
