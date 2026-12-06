import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28915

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

private def baseN : List (List ℕ) := [[1, 3], [2, 6], [0, 8], [1, 4], [2, 5], [1, 2], [2, 7], [0, 2], [0, 9], [0, 1]]

private def proofDAG : CTree :=
  CTree.node 51 (CTree.node 25 (CTree.node 12 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 774 185 45079976747072 5373955)) (CTree.node 1 (CTree.leaf (Node.win 774 185 45079976747072 106037251)) (CTree.leaf (Node.win 774 185 45079976747072 139591683)))) (CTree.node 1 (CTree.leaf (Node.win 774 249 45079976747072 7722893315)) (CTree.node 1 (CTree.leaf (Node.win 774 185 45079976747072 240254979)) (CTree.leaf (Node.win 774 153 45079976747072 131075))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 6 441 1088 273809411)) (CTree.node 1 (CTree.leaf (Node.win 67 156 193 68721708032)) (CTree.leaf (Node.win 67 148 193 68721577984)))) (CTree.node 1 (CTree.leaf (Node.win 67 164 193 68786590720)) (CTree.node 1 (CTree.leaf (Node.win 70 441 2147489856 273809411)) (CTree.leaf (Node.win 67 132 193 68719483904)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 518 441 35184372098112 273809411)) (CTree.node 1 (CTree.leaf (Node.branch 2 [(1, 6), (3, 7), (4, 8), (5, 9), (6, 10), (7, 11), (9, 12)])) (CTree.leaf (Node.win 66 157 1073742016 2228227)))) (CTree.node 1 (CTree.leaf (Node.win 74 133 3221258432 2)) (CTree.node 1 (CTree.leaf (Node.win 74 149 3221258432 2097156)) (CTree.leaf (Node.win 74 165 3221258432 67108869))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 774 193 45079976747072 7516192774)) (CTree.node 1 (CTree.leaf (Node.win 774 129 45079976747072 7)) (CTree.leaf (Node.win 74 385 3221258432 8)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 74 641 3221258432 9)) (CTree.leaf (Node.branch 0 [(2, 15), (4, 16), (5, 17), (6, 18), (7, 19), (8, 20), (9, 21)]))) (CTree.node 1 (CTree.leaf (Node.win 774 137 45079976747072 3)) (CTree.leaf (Node.win 82 141 4296016064 65539))))))) (CTree.node 13 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 82 173 4296016064 67272707)) (CTree.node 1 (CTree.leaf (Node.win 774 201 45079976747072 7516389379)) (CTree.leaf (Node.win 774 137 45079976747072 229379)))) (CTree.node 1 (CTree.leaf (Node.win 82 393 4296016064 262147)) (CTree.node 1 (CTree.leaf (Node.win 82 649 4296016064 294915)) (CTree.leaf (Node.branch 3 [(0, 23), (2, 24), (5, 25), (6, 26), (7, 27), (8, 28), (9, 29)]))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 98 157 5402263744 2228227)) (CTree.node 1 (CTree.leaf (Node.win 834 157 45088566673600 2228227)) (CTree.leaf (Node.win 578 157 35194035765440 2228227)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 6 [(0, 13), (1, 14), (3, 22), (4, 30), (5, 31), (8, 32), (9, 33)])) (CTree.leaf (Node.win 774 153 45079976747072 3276803))) (CTree.node 1 (CTree.leaf (Node.win 774 217 45079976747072 7522615299)) (CTree.leaf (Node.win 774 153 45079976747072 7471107)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 66 133 1073742016 2)) (CTree.node 1 (CTree.leaf (Node.win 114 133 4333764800 2)) (CTree.leaf (Node.win 98 133 5402263744 2)))) (CTree.node 1 (CTree.leaf (Node.win 323 156 8589934785 68721708032)) (CTree.node 1 (CTree.leaf (Node.win 579 156 9663676609 68721708032)) (CTree.leaf (Node.branch 6 [(0, 7), (1, 38), (3, 15), (4, 39), (5, 40), (8, 41), (9, 42)]))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 14 433 35904 273678340)) (CTree.node 1 (CTree.leaf (Node.win 14 417 35904 268435461)) (CTree.leaf (Node.win 14 193 35904 7516192774)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 14 129 35904 7)) (CTree.leaf (Node.win 14 385 35904 8))) (CTree.node 1 (CTree.leaf (Node.win 14 641 35904 9)) (CTree.leaf (Node.branch 0 [(2, 43), (4, 44), (5, 45), (6, 46), (7, 47), (8, 48), (9, 49)])))))))) (CTree.node 25 (CTree.node 12 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 22 137 2101312 3)) (CTree.node 1 (CTree.leaf (Node.win 66 141 1073742016 65539)) (CTree.leaf (Node.win 74 148 3221258432 68721577984)))) (CTree.node 1 (CTree.leaf (Node.win 114 141 4333764800 65539)) (CTree.node 1 (CTree.leaf (Node.win 98 141 5402263744 65539)) (CTree.leaf (Node.win 323 148 8589934785 68721577984))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 579 148 9663676609 68721577984)) (CTree.node 1 (CTree.leaf (Node.branch 6 [(0, 8), (1, 52), (3, 53), (4, 54), (5, 55), (8, 56), (9, 57)])) (CTree.leaf (Node.win 22 425 2101312 268599299)))) (CTree.node 1 (CTree.leaf (Node.win 22 201 2101312 7516389379)) (CTree.node 1 (CTree.leaf (Node.win 22 137 2101312 229379)) (CTree.leaf (Node.win 22 393 2101312 262147)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 22 649 2101312 294915)) (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 51), (2, 58), (5, 59), (6, 60), (7, 61), (8, 62), (9, 63)])) (CTree.leaf (Node.win 38 409 33559616 8519683)))) (CTree.node 1 (CTree.leaf (Node.win 74 132 3221258432 68719483904)) (CTree.node 1 (CTree.leaf (Node.win 114 132 4333764800 68719483904)) (CTree.leaf (Node.win 323 132 8589934785 68719483904))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 579 132 9663676609 68719483904)) (CTree.node 1 (CTree.leaf (Node.branch 6 [(0, 11), (1, 14), (3, 66), (4, 67), (5, 31), (8, 68), (9, 69)])) (CTree.leaf (Node.branch 2 [(1, 6), (3, 50), (4, 64), (5, 65), (6, 10), (7, 70), (9, 12)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 38 665 33559616 9568259)) (CTree.leaf (Node.branch 2 [(1, 6), (3, 50), (4, 64), (5, 72), (6, 10), (7, 70), (9, 12)]))) (CTree.node 1 (CTree.leaf (Node.branch 4 [(0, 5), (1, 34), (3, 35), (6, 36), (7, 37), (8, 71), (9, 73)])) (CTree.leaf (Node.win 262 697 1099511636032 307363843))))))) (CTree.node 13 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 262 697 2199023263808 307363843)) (CTree.node 1 (CTree.leaf (Node.win 67 412 193 3367256596480)) (CTree.leaf (Node.win 67 404 193 4466768093184)))) (CTree.node 1 (CTree.leaf (Node.win 67 420 193 5566344732672)) (CTree.node 1 (CTree.leaf (Node.win 326 697 6599217258560 307363843)) (CTree.leaf (Node.win 67 388 193 7765300879360))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 8 [(1, 75), (2, 76), (3, 77), (4, 78), (5, 79), (6, 80), (7, 81)])) (CTree.node 1 (CTree.leaf (Node.branch 6 [(0, 82), (1, 14), (3, 22), (4, 30), (5, 31), (8, 32), (9, 33)])) (CTree.leaf (Node.win 6 697 1088 307363843)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 14 689 35904 307232772)) (CTree.leaf (Node.win 14 673 35904 301989893))) (CTree.node 1 (CTree.leaf (Node.branch 0 [(2, 43), (4, 85), (5, 86), (6, 46), (7, 47), (8, 48), (9, 49)])) (CTree.leaf (Node.win 22 681 2101312 302153731)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 51), (2, 58), (5, 88), (6, 60), (7, 61), (8, 62), (9, 63)])) (CTree.node 1 (CTree.leaf (Node.win 70 697 2147489856 307363843)) (CTree.leaf (Node.win 518 409 35184372098112 8519683)))) (CTree.node 1 (CTree.leaf (Node.branch 2 [(1, 84), (3, 87), (4, 89), (5, 65), (6, 90), (7, 70), (9, 91)])) (CTree.node 1 (CTree.leaf (Node.win 294 665 5497591701568 9568259)) (CTree.leaf (Node.branch 8 [(1, 75), (2, 76), (3, 77), (4, 78), (5, 93), (6, 80), (7, 81)]))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 594 173 35188676493504 67272707)) (CTree.node 1 (CTree.leaf (Node.win 114 393 4333764800 262147)) (CTree.leaf (Node.win 114 649 4333764800 294915)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 23), (2, 54), (5, 95), (6, 26), (7, 27), (8, 96), (9, 97)])) (CTree.leaf (Node.branch 6 [(0, 94), (1, 14), (3, 22), (4, 98), (5, 31), (8, 32), (9, 33)]))) (CTree.node 1 (CTree.leaf (Node.branch 4 [(0, 5), (1, 83), (3, 35), (6, 36), (7, 37), (8, 92), (9, 99)])) (CTree.leaf (Node.branch 5 [(0, 0), (3, 1), (4, 2), (6, 3), (7, 4), (8, 74), (9, 100)]))))))))

set_option maxHeartbeats 800000 in
private lemma proofDAG_ok : checkDAG baseN 10 1 7 proofDAG 7 [] 101 = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_28915

theorem PEqualNP.Outside.L_lib_28915 :
    let N : List (List ℕ) := [[1, 3], [2, 6], [0, 8], [1, 4], [2, 5], [1, 2], [2, 7], [0, 2], [0, 9], [0, 1]]
    ∀ M : List (List ℕ), M.length = 10 →
      (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 7 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
    := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_28915.checkDAG_sound (by omega) (by omega) hM 7 [] 101 (by simp) PEqualNP.Outside.L_lib_28915.proofDAG_ok
