import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28928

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
  CTree.node 53 (CTree.node 26 (CTree.node 13 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 57 774 5373955 45079976747072)) (CTree.node 1 (CTree.leaf (Node.win 56 519 106037248 65)) (CTree.leaf (Node.win 48 519 139460608 65)))) (CTree.node 1 (CTree.leaf (Node.win 249 774 7722893315 45079976747072)) (CTree.node 1 (CTree.leaf (Node.win 185 774 240254979 45079976747072)) (CTree.leaf (Node.win 313 518 273809411 35184372089920))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 60 707 69340160 7516192961)) (CTree.node 1 (CTree.leaf (Node.win 52 707 69210112 7516192961)) (CTree.leaf (Node.win 36 707 67113984 7516192961)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 313 582 273809411 35186519578688)) (CTree.leaf (Node.win 313 646 273809411 35253091572800))) (CTree.node 1 (CTree.leaf (Node.win 313 518 273809411 35184372098112)) (CTree.leaf (Node.branch 2 [(1, 5), (3, 6), (4, 7), (5, 8), (6, 9), (7, 10), (9, 11)])))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 226 541 41909485760 2228227)) (CTree.node 1 (CTree.leaf (Node.win 234 517 110628995264 2)) (CTree.leaf (Node.win 234 533 110628995264 2097156)))) (CTree.node 1 (CTree.leaf (Node.win 37 714 67108869 35294967529664)) (CTree.node 1 (CTree.leaf (Node.win 294 705 1099545190464 7516192774)) (CTree.leaf (Node.win 294 705 2199056818240 7516192774))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 302 705 3298568478784 7516192774)) (CTree.node 1 (CTree.leaf (Node.win 310 705 4398082170944 7516192774)) (CTree.leaf (Node.win 294 705 5497591701568 7516192774)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 356 515 6599284367360 1)) (CTree.leaf (Node.win 420 515 7765367988224 1))) (CTree.node 1 (CTree.leaf (Node.branch 8 [(1, 17), (2, 18), (3, 19), (4, 20), (5, 21), (6, 22), (7, 23)])) (CTree.leaf (Node.win 42 581 33587296 2147483654))))))) (CTree.node 13 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 50 581 38797440 2147483654)) (CTree.node 1 (CTree.leaf (Node.win 34 541 33554592 2228227)) (CTree.leaf (Node.win 170 581 103112802528 2147483654)))) (CTree.node 1 (CTree.leaf (Node.win 61 770 69337091 45079976739072)) (CTree.node 1 (CTree.leaf (Node.win 61 514 69337091 35184372089120)) (CTree.leaf (Node.branch 1 [(0, 24), (3, 25), (4, 26), (5, 27), (7, 28), (8, 29), (9, 30)]))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 294 641 1099545190464 7)) (CTree.node 1 (CTree.leaf (Node.win 294 641 2199056818240 7)) (CTree.leaf (Node.win 302 641 3298568478784 7)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 310 641 4398082170944 7)) (CTree.leaf (Node.win 294 641 5497591701568 7))) (CTree.node 1 (CTree.leaf (Node.win 358 641 6599250812992 7)) (CTree.leaf (Node.win 420 579 7765367988224 193)))))) (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 8 [(1, 32), (2, 33), (3, 34), (4, 35), (5, 36), (6, 37), (7, 38)])) (CTree.node 1 (CTree.leaf (Node.win 98 541 1107296448 2228227)) (CTree.leaf (Node.win 106 641 3254812864 7)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 114 641 4333764800 7)) (CTree.leaf (Node.win 98 541 5402263744 2228227))) (CTree.node 1 (CTree.leaf (Node.win 61 834 69337091 45088566673600)) (CTree.leaf (Node.win 61 578 69337091 35194035765440))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 6 [(0, 39), (1, 40), (3, 41), (4, 42), (5, 43), (8, 44), (9, 45)])) (CTree.node 1 (CTree.leaf (Node.win 234 769 110628995264 8)) (CTree.leaf (Node.win 234 513 110628995264 9)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 0 [(2, 14), (4, 15), (5, 16), (6, 31), (7, 46), (8, 47), (9, 48)])) (CTree.leaf (Node.win 242 521 144993943744 3))) (CTree.node 1 (CTree.leaf (Node.win 242 525 144993943744 65539)) (CTree.leaf (Node.win 294 537 1099545190464 131075)))))))) (CTree.node 26 (CTree.node 13 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 294 537 2199056818240 131075)) (CTree.node 1 (CTree.leaf (Node.win 316 707 3298604228608 7516192961)) (CTree.leaf (Node.win 308 707 4398115725312 7516192961)))) (CTree.node 1 (CTree.leaf (Node.win 294 537 5497591701568 131075)) (CTree.node 1 (CTree.leaf (Node.win 358 537 6599250812992 131075)) (CTree.leaf (Node.win 422 537 7765334433856 131075))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 8 [(1, 52), (2, 53), (3, 54), (4, 55), (5, 56), (6, 57), (7, 58)])) (CTree.node 1 (CTree.leaf (Node.win 45 722 67272707 35329328283840)) (CTree.leaf (Node.win 294 537 1099545190464 3276803)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 294 537 2199056818240 3276803)) (CTree.leaf (Node.win 294 537 5497591701568 3276803))) (CTree.node 1 (CTree.leaf (Node.win 358 537 6599250812992 3276803)) (CTree.leaf (Node.win 422 537 7765334433856 3276803)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 8 [(1, 61), (2, 62), (3, 54), (4, 55), (5, 63), (6, 64), (7, 65)])) (CTree.node 1 (CTree.leaf (Node.win 45 722 67272707 35329333526720)) (CTree.leaf (Node.win 45 722 67272707 35329334575296)))) (CTree.node 1 (CTree.leaf (Node.win 45 978 67272707 45224940273856)) (CTree.node 1 (CTree.leaf (Node.win 45 722 67272707 35329336672448)) (CTree.leaf (Node.branch 4 [(0, 59), (1, 60), (3, 66), (6, 67), (7, 68), (8, 69), (9, 70)]))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 294 713 1099545190464 7516389379)) (CTree.node 1 (CTree.leaf (Node.win 294 713 2199056818240 7516389379)) (CTree.leaf (Node.win 316 515 3298604228608 1)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 310 713 4398082170944 7516389379)) (CTree.leaf (Node.win 294 713 5497591701568 7516389379))) (CTree.node 1 (CTree.leaf (Node.branch 8 [(1, 72), (2, 73), (3, 74), (4, 75), (5, 76), (6, 22), (7, 23)])) (CTree.leaf (Node.win 42 517 33587296 2))))))) (CTree.node 13 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 42 533 33587296 2097156)) (CTree.node 1 (CTree.leaf (Node.win 37 522 67108869 35184372121696)) (CTree.leaf (Node.win 42 641 33587296 7)))) (CTree.node 1 (CTree.leaf (Node.win 42 769 33587296 8)) (CTree.node 1 (CTree.leaf (Node.win 42 513 33587296 9)) (CTree.leaf (Node.branch 0 [(2, 78), (4, 79), (5, 80), (6, 25), (7, 81), (8, 82), (9, 83)]))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 50 589 38797440 2147680259)) (CTree.node 1 (CTree.leaf (Node.win 178 589 137477751008 2147680259)) (CTree.leaf (Node.branch 1 [(0, 77), (3, 84), (4, 85), (5, 27), (7, 86), (8, 29), (9, 30)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 294 649 1099545190464 229379)) (CTree.leaf (Node.win 294 649 2199056818240 229379))) (CTree.node 1 (CTree.leaf (Node.win 310 649 4398082170944 229379)) (CTree.leaf (Node.win 294 649 5497591701568 229379)))))) (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 358 649 6599250812992 229379)) (CTree.node 1 (CTree.leaf (Node.win 420 587 7765367988224 3221258433)) (CTree.leaf (Node.win 114 649 4333764800 229379)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 6 [(0, 38), (1, 40), (3, 93), (4, 94), (5, 43), (8, 44), (9, 45)])) (CTree.leaf (Node.branch 8 [(1, 88), (2, 89), (3, 54), (4, 90), (5, 91), (6, 92), (7, 95)]))) (CTree.node 1 (CTree.leaf (Node.win 242 777 144993943744 262147)) (CTree.leaf (Node.win 242 521 144993943744 294915))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 50), (2, 51), (5, 71), (6, 87), (7, 96), (8, 97), (9, 98)])) (CTree.node 1 (CTree.leaf (Node.win 226 541 179348439232 2228227)) (CTree.leaf (Node.win 226 541 213708177600 2228227)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 61 962 69337091 45362370838720)) (CTree.leaf (Node.win 61 706 69337091 35501125927104))) (CTree.node 1 (CTree.leaf (Node.branch 7 [(1, 13), (3, 49), (4, 99), (5, 100), (6, 101), (8, 102), (9, 103)])) (CTree.leaf (Node.branch 5 [(0, 0), (3, 1), (4, 2), (6, 3), (7, 4), (8, 12), (9, 104)]))))))))

set_option maxHeartbeats 800000 in
private lemma proofDAG_ok : checkDAG baseN 10 5 9 proofDAG 7 [] 105 = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_28928

theorem PEqualNP.Outside.L_lib_28928 :
    let N : List (List ℕ) := [[1, 3], [2, 6], [0, 8], [1, 4], [2, 5], [1, 2], [2, 7], [0, 2], [0, 9], [0, 1]]
    ∀ M : List (List ℕ), M.length = 10 →
      (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 9 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
    := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_28928.checkDAG_sound (by omega) (by omega) hM 7 [] 105 (by simp) PEqualNP.Outside.L_lib_28928.proofDAG_ok
