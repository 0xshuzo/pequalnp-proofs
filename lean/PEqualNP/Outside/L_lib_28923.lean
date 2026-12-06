import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28923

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
  CTree.node 47 (CTree.node 23 (CTree.node 11 (CTree.node 5 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 57 774 5373955 45079976747072)) (CTree.leaf (Node.win 56 263 106037248 65))) (CTree.node 1 (CTree.leaf (Node.win 48 263 139460608 65)) (CTree.node 1 (CTree.leaf (Node.win 249 774 7722893315 45079976747072)) (CTree.leaf (Node.win 185 774 240254979 45079976747072))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 29 962 2228227 45121852670144)) (CTree.node 1 (CTree.leaf (Node.win 21 970 2097154 45190572179648)) (CTree.leaf (Node.win 21 970 2097156 45190572179648)))) (CTree.node 1 (CTree.leaf (Node.win 53 970 69206021 45190572179648)) (CTree.node 1 (CTree.leaf (Node.win 22 449 2098240 7516192774)) (CTree.leaf (Node.win 30 449 2133056 7516192774)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 20 259 2101248 1)) (CTree.node 1 (CTree.leaf (Node.win 54 449 35656768 7516192774)) (CTree.leaf (Node.win 84 259 2149586944 1)))) (CTree.node 1 (CTree.leaf (Node.win 148 259 68721581056 1)) (CTree.node 1 (CTree.leaf (Node.win 534 449 35184374195264 7516192774)) (CTree.leaf (Node.branch 2 [(1, 9), (3, 10), (4, 11), (5, 12), (6, 13), (7, 14), (9, 15)]))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 85 778 2149580806 45079976771680)) (CTree.node 1 (CTree.leaf (Node.win 50 325 38797440 2147483654)) (CTree.leaf (Node.win 29 802 2228227 45080010293408)))) (CTree.node 1 (CTree.leaf (Node.win 85 906 2149580806 45183055986912)) (CTree.node 1 (CTree.leaf (Node.win 29 770 2228227 45079976739072)) (CTree.leaf (Node.win 29 770 2228227 45079976739104))))))) (CTree.node 12 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 16), (3, 17), (4, 18), (5, 19), (7, 20), (8, 21), (9, 22)])) (CTree.node 1 (CTree.leaf (Node.win 22 385 2098240 7)) (CTree.leaf (Node.win 30 385 2133056 7)))) (CTree.node 1 (CTree.leaf (Node.win 20 451 2101248 7516192961)) (CTree.node 1 (CTree.leaf (Node.win 54 385 35656768 7)) (CTree.leaf (Node.win 84 385 2149586944 7))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 148 323 68721581056 193)) (CTree.node 1 (CTree.leaf (Node.win 29 834 2228227 45081050480832)) (CTree.leaf (Node.win 149 842 2097159 45083197997248)))) (CTree.node 1 (CTree.leaf (Node.win 114 385 4333764800 7)) (CTree.node 1 (CTree.leaf (Node.win 29 866 2228227 45085379002560)) (CTree.leaf (Node.win 29 834 2228227 45088566673600)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 29 834 2228227 45089640415424)) (CTree.node 1 (CTree.leaf (Node.branch 6 [(0, 29), (1, 30), (3, 31), (4, 32), (5, 33), (8, 34), (9, 35)])) (CTree.leaf (Node.win 534 385 35184374195264 7)))) (CTree.node 1 (CTree.leaf (Node.branch 2 [(1, 24), (3, 25), (4, 26), (5, 27), (6, 28), (7, 36), (9, 37)])) (CTree.node 1 (CTree.leaf (Node.win 250 257 110634238144 8)) (CTree.leaf (Node.win 250 769 110634238144 9))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 0 [(2, 6), (4, 7), (5, 8), (6, 23), (7, 38), (8, 39), (9, 40)])) (CTree.node 1 (CTree.leaf (Node.win 242 265 144993943744 3)) (CTree.leaf (Node.win 242 269 144993943744 65539)))) (CTree.node 1 (CTree.leaf (Node.win 22 297 2098240 268599299)) (CTree.node 1 (CTree.leaf (Node.win 28 451 2231296 7516192961)) (CTree.leaf (Node.win 52 451 69211136 7516192961)))))))) (CTree.node 24 (CTree.node 12 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 84 297 2149586944 268599299)) (CTree.node 1 (CTree.leaf (Node.win 148 297 68721581056 268599299)) (CTree.leaf (Node.win 534 297 35184374195264 268599299)))) (CTree.node 1 (CTree.leaf (Node.branch 2 [(1, 44), (3, 45), (4, 26), (5, 46), (6, 47), (7, 48), (9, 49)])) (CTree.node 1 (CTree.leaf (Node.win 22 457 2098240 7516389379)) (CTree.leaf (Node.win 28 259 2231296 1))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 54 457 35656768 7516389379)) (CTree.node 1 (CTree.leaf (Node.win 534 457 35184374195264 7516389379)) (CTree.leaf (Node.branch 2 [(1, 51), (3, 52), (4, 11), (5, 53), (6, 13), (7, 14), (9, 54)])))) (CTree.node 1 (CTree.leaf (Node.win 21 778 2097154 45079976771680)) (CTree.node 1 (CTree.leaf (Node.win 21 778 2097156 45079976771680)) (CTree.leaf (Node.win 53 778 69206021 45079976771680)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 149 778 2097159 45079976771680)) (CTree.node 1 (CTree.leaf (Node.win 58 257 38830176 8)) (CTree.leaf (Node.win 58 769 38830176 9)))) (CTree.node 1 (CTree.leaf (Node.branch 0 [(2, 56), (4, 57), (5, 58), (6, 17), (7, 59), (8, 60), (9, 61)])) (CTree.node 1 (CTree.leaf (Node.win 50 333 38797440 2147680259)) (CTree.leaf (Node.win 178 333 137477751008 2147680259))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 55), (3, 62), (4, 63), (5, 19), (7, 64), (8, 21), (9, 22)])) (CTree.node 1 (CTree.leaf (Node.win 22 393 2098240 229379)) (CTree.leaf (Node.win 54 393 35656768 229379)))) (CTree.node 1 (CTree.leaf (Node.win 84 393 2149586944 229379)) (CTree.node 1 (CTree.leaf (Node.win 148 331 68721581056 3221258433)) (CTree.leaf (Node.win 114 393 4333764800 229379))))))) (CTree.node 12 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 6 [(0, 29), (1, 30), (3, 69), (4, 70), (5, 33), (8, 34), (9, 35)])) (CTree.node 1 (CTree.leaf (Node.win 534 393 35184374195264 229379)) (CTree.leaf (Node.branch 2 [(1, 66), (3, 45), (4, 26), (5, 67), (6, 68), (7, 71), (9, 72)])))) (CTree.node 1 (CTree.leaf (Node.win 242 265 144993943744 262147)) (CTree.node 1 (CTree.leaf (Node.win 242 777 144993943744 294915)) (CTree.leaf (Node.branch 3 [(0, 42), (2, 43), (5, 50), (6, 65), (7, 73), (8, 74), (9, 75)]))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 29 994 2228227 45259325178048)) (CTree.node 1 (CTree.leaf (Node.win 29 962 2228227 45293651361984)) (CTree.leaf (Node.win 29 962 2228227 45362370838720)))) (CTree.node 1 (CTree.leaf (Node.win 29 962 2228227 45396730577088)) (CTree.node 1 (CTree.leaf (Node.branch 7 [(1, 5), (3, 41), (4, 76), (5, 77), (6, 78), (8, 79), (9, 80)])) (CTree.leaf (Node.win 243 772 7554990273 80264348835840)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 568 263 105553423630336 65)) (CTree.node 1 (CTree.leaf (Node.win 560 263 140737795588096 65)) (CTree.leaf (Node.win 23 800 2097217 185817767084032)))) (CTree.node 1 (CTree.leaf (Node.win 760 263 211217135304704 65)) (CTree.node 1 (CTree.leaf (Node.win 696 263 246393991200768 65)) (CTree.leaf (Node.win 23 768 2097217 291370581360640))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 9 [(2, 82), (3, 83), (4, 84), (5, 85), (6, 86), (7, 87), (8, 88)])) (CTree.node 1 (CTree.leaf (Node.win 752 263 211251494912000 65)) (CTree.leaf (Node.win 688 263 246428350808064 65)))) (CTree.node 1 (CTree.leaf (Node.branch 9 [(2, 82), (3, 83), (4, 84), (5, 85), (6, 90), (7, 91), (8, 88)])) (CTree.node 1 (CTree.leaf (Node.branch 7 [(1, 5), (3, 89), (4, 92), (5, 77), (6, 78), (8, 79), (9, 80)])) (CTree.leaf (Node.branch 5 [(0, 0), (3, 1), (4, 2), (6, 3), (7, 4), (8, 81), (9, 93)]))))))))

set_option maxHeartbeats 800000 in
private lemma proofDAG_ok : checkDAG baseN 10 4 8 proofDAG 7 [] 94 = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_28923

theorem PEqualNP.Outside.L_lib_28923 :
    let N : List (List ℕ) := [[1, 3], [2, 6], [0, 8], [1, 4], [2, 5], [1, 2], [2, 7], [0, 2], [0, 9], [0, 1]]
    ∀ M : List (List ℕ), M.length = 10 →
      (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 8 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
    := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_28923.checkDAG_sound (by omega) (by omega) hM 7 [] 94 (by simp) PEqualNP.Outside.L_lib_28923.proofDAG_ok
