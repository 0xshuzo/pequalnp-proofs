import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28953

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

private def checkMask (n adjMask mask pack : ℕ) : Bool :=
  (List.range n).all fun u =>
    if mask.testBit u then
      let y := nextOf pack u
      decide (y < n) && mask.testBit y && adjMask.testBit (32 * u + y)
    else true

private def checkDAG (baseAdj branchMask n s t : ℕ) (dag : CTree) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, adjMask, idx =>
    match dag.get idx with
    | Node.win maskA maskB packP packQ =>
        (maskA &&& maskB == 0) &&
        maskA.testBit s && maskB.testBit t &&
        checkMask n adjMask maskA packP &&
        checkMask n adjMask maskB packQ
    | Node.branch v children =>
        decide (v < n) && branchMask.testBit v &&
        (List.range n).all fun w =>
          if w == v || baseAdj.testBit (32 * v + w) then true
          else match children.lookup w with
            | none => false
            | some cid => checkDAG baseAdj branchMask n s t dag fuel (adjMask ||| (1 <<< (32 * v + w))) cid

private lemma checkMask_step {M : List (List ℕ)} {n adjMask mask pack : ℕ}
    (hAdj : ∀ u < n, ∀ y < n, adjMask.testBit (32 * u + y) = true → y ∈ M.getD u [])
    (hchk : checkMask n adjMask mask pack = true)
    {u : ℕ} (hu_lt : u < n) (hu_bit : mask.testBit u = true) :
    nextOf pack u < n ∧ mask.testBit (nextOf pack u) = true ∧ nextOf pack u ∈ M.getD u [] := by
  unfold checkMask at hchk
  rw [List.all_eq_true] at hchk
  have h1 := hchk u (List.mem_range.mpr hu_lt)
  simp only [hu_bit, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1.1, h1.1.2, hAdj u hu_lt (nextOf pack u) h1.1.1 h1.2⟩

private lemma bit_disjoint_ne {a b x y : ℕ} (hd : (a &&& b) = 0)
    (hx : a.testBit x = true) (hy : b.testBit y = true) : x ≠ y := by
  intro hxy; subst hxy
  have h0 : (a &&& b).testBit x = false := by rw [hd]; simp
  rw [Nat.testBit_and, hx, hy] at h0
  exact Bool.noConfusion h0

private lemma checkDAG_sound {N M : List (List ℕ)} {baseAdj branchMask n s t : ℕ} {dag : CTree}
    (hn32 : n ≤ 32) (hs : s < n) (ht : t < n)
    (hBase : ∀ u < n, ∀ y < n, baseAdj.testBit (32 * u + y) = true ↔ y ∈ N.getD u [])
    (hBr : ∀ v < n, branchMask.testBit v = true → (N.getD v []).length ≤ 2)
    (hM : ∀ v < n, (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (fuel : ℕ) (adjMask : ℕ) (idx : ℕ)
    (hAdj : ∀ u < n, ∀ y < n, adjMask.testBit (32 * u + y) = true → y ∈ M.getD u [])
    (hchk : checkDAG baseAdj branchMask n s t dag fuel adjMask idx = true) :
    ∃ p q : ℕ → ℕ, p 0 = s ∧ q 0 = t ∧
      (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  induction fuel generalizing adjMask idx with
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
      have hp : ∀ i, p i < n ∧ maskA.testBit (p i) = true := by
        intro i; induction i with
        | zero => exact ⟨hs, hsA⟩
        | succ i ihp =>
          have hstep := checkMask_step hAdj hchkA ihp.1 ihp.2
          simpa [p, Function.iterate_succ_apply'] using ⟨hstep.1, hstep.2.1⟩
      have hq : ∀ i, q i < n ∧ maskB.testBit (q i) = true := by
        intro i; induction i with
        | zero => exact ⟨ht, htB⟩
        | succ i ihq =>
          have hstep := checkMask_step hAdj hchkB ihq.1 ihq.2
          simpa [q, Function.iterate_succ_apply'] using ⟨hstep.1, hstep.2.1⟩
      refine ⟨p, q, rfl, rfl, fun i => ?_, fun i j => bit_disjoint_ne hd (hp i).2 (hq j).2⟩
      have hpS := checkMask_step hAdj hchkA (hp i).1 (hp i).2
      have hqS := checkMask_step hAdj hchkB (hq i).1 (hq i).2
      exact ⟨by simpa [p, Function.iterate_succ_apply'] using hpS.2.2, by simpa [q, Function.iterate_succ_apply'] using hqS.2.2⟩
    | branch v children =>
      rw [hnd] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
      obtain ⟨⟨hv_lt, hv_br⟩, hall⟩ := hchk
      have hcardN : (N.getD v []).toFinset.card ≤ 2 := le_trans (List.toFinset_card_le _) (hBr v hv_lt hv_br)
      have hcardM : 3 ≤ (M.getD v []).toFinset.card := (hM v hv_lt).2.2
      have hlt : (N.getD v []).toFinset.card < (M.getD v []).toFinset.card := by omega
      obtain ⟨w, hwM, hwN⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      rw [List.mem_toFinset] at hwM hwN
      obtain ⟨hw_lt, hw_ne⟩ := (hM v hv_lt).2.1 w hwM
      have hbranch := hall w (List.mem_range.mpr hw_lt)
      have hcond : (w == v || baseAdj.testBit (32 * v + w)) = false := by
        rw [Bool.or_eq_false_iff]
        refine ⟨beq_false_of_ne hw_ne, ?_⟩
        cases hc : baseAdj.testBit (32 * v + w) with
        | false => rfl
        | true => exact False.elim (hwN ((hBase v hv_lt w hw_lt).mp hc))
      rw [hcond] at hbranch
      simp only [Bool.false_eq_true, ↓reduceIte] at hbranch
      cases hlu : children.lookup w with
      | none => rw [hlu] at hbranch; exact Bool.noConfusion hbranch
      | some cid =>
        rw [hlu] at hbranch
        have hAdj' : ∀ u < n, ∀ y < n, (adjMask ||| (1 <<< (32 * v + w))).testBit (32 * u + y) = true → y ∈ M.getD u [] := by
          intro u hu y hy hbit
          rw [Nat.testBit_lor, Bool.or_eq_true] at hbit
          rcases hbit with h1 | h2
          · exact hAdj u hu y hy h1
          · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h2
            have hsub : 32 * u + y - (32 * v + w) = 0 := by
              have h22 := h2.2
              cases hd : (32 * u + y - (32 * v + w)) with
              | zero => rfl
              | succ k => rw [hd, Nat.testBit_succ] at h22; simp at h22
            have huv : u = v ∧ y = w := by omega
            rw [huv.1, huv.2]; exact hwM
        exact ih (adjMask ||| (1 <<< (32 * v + w))) cid hAdj' hbranch

private def baseN : List (List ℕ) := [[2, 3], [5, 6], [3, 7], [4, 8], [1, 9], [0, 2, 6], [0, 2], [3, 4], [1, 4], [0, 1]]
private def baseAdj : ℕ := 1491969711313617533384876982107741114307536172809290397561218565495187253544912255189004
private def branchMask : ℕ := 991

private def proofDAG : CTree :=
  CTree.node 52 (CTree.node 26 (CTree.node 13 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 299 660 1099511890083 70506192575488)) (CTree.node 1 (CTree.leaf (Node.win 35 540 161 105553125837824)) (CTree.leaf (Node.win 98 541 1275068576 9571330)))) (CTree.node 1 (CTree.leaf (Node.win 362 661 1102934442144 137448397826)) (CTree.node 1 (CTree.leaf (Node.win 114 269 4497342624 265218)) (CTree.leaf (Node.win 98 541 5570035872 9571330))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 242 269 145157521568 265218)) (CTree.node 1 (CTree.leaf (Node.win 354 541 1108302889120 9571330)) (CTree.leaf (Node.win 610 269 35194237092000 265218)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 6 [(1, 2), (3, 3), (4, 4), (5, 5), (7, 6), (8, 7), (9, 8)])) (CTree.leaf (Node.win 51 268 1048740 2199023520768))) (CTree.node 1 (CTree.leaf (Node.win 51 268 1048740 3298535148544)) (CTree.leaf (Node.win 83 300 1048772 5497625512960)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 51 332 1048740 6599217515520)) (CTree.node 1 (CTree.leaf (Node.win 51 396 1048740 7799660874752)) (CTree.leaf (Node.win 51 780 1048740 115448721181696)))) (CTree.node 1 (CTree.leaf (Node.branch 8 [(0, 9), (2, 10), (3, 11), (5, 12), (6, 13), (7, 14), (9, 15)])) (CTree.node 1 (CTree.leaf (Node.win 35 540 165 105553125837824)) (CTree.leaf (Node.win 99 540 166 105553125837824))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 163 540 167 105553125837824)) (CTree.node 1 (CTree.leaf (Node.win 163 540 34359738535 105553125837824)) (CTree.leaf (Node.win 59 132 1179811 68719483904)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 163 540 171798692007 105553125837824)) (CTree.leaf (Node.win 59 196 1179811 208305921024))) (CTree.node 1 (CTree.leaf (Node.win 419 540 1374389534887 105553125837824)) (CTree.leaf (Node.win 98 29 1275068576 134146))))))) (CTree.node 13 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 122 645 3423731872 309237652482)) (CTree.node 1 (CTree.leaf (Node.win 114 645 4497342624 309237652482)) (CTree.leaf (Node.win 98 29 5570035872 134146)))) (CTree.node 1 (CTree.leaf (Node.win 738 29 35501327253664 134146)) (CTree.node 1 (CTree.leaf (Node.win 354 29 1108302889120 134146)) (CTree.leaf (Node.win 610 29 35194237092000 134146))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 6 [(1, 25), (3, 26), (4, 27), (5, 28), (7, 29), (8, 30), (9, 31)])) (CTree.node 1 (CTree.leaf (Node.win 299 148 1099511890083 137441057792)) (CTree.leaf (Node.win 675 28 309237645479 3279872)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 331 180 1099511890115 137511312384)) (CTree.leaf (Node.win 299 212 1099511890083 139592735744))) (CTree.node 1 (CTree.leaf (Node.win 299 148 1099511890083 137446300672)) (CTree.leaf (Node.win 675 284 309237645479 4398055033856)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 4 [(0, 32), (2, 33), (3, 34), (5, 35), (6, 36), (7, 37), (8, 38)])) (CTree.node 1 (CTree.leaf (Node.branch 7 [(0, 19), (1, 20), (2, 21), (5, 22), (6, 23), (8, 24), (9, 39)])) (CTree.leaf (Node.win 291 540 1099511627944 105553125837824)))) (CTree.node 1 (CTree.leaf (Node.win 362 149 1102934442144 137438960642)) (CTree.node 1 (CTree.leaf (Node.win 547 268 169 2199023520768)) (CTree.leaf (Node.win 547 268 169 3298535148544))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 579 300 201 5497625512960)) (CTree.node 1 (CTree.leaf (Node.win 547 332 169 6599217515520)) (CTree.leaf (Node.win 547 396 169 7799660874752)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 114 781 4497342624 9895604915202)) (CTree.leaf (Node.branch 8 [(0, 4), (2, 43), (3, 44), (5, 45), (6, 46), (7, 47), (9, 48)]))) (CTree.node 1 (CTree.leaf (Node.win 242 781 145157521568 9895604915202)) (CTree.leaf (Node.branch 8 [(0, 6), (2, 43), (3, 44), (5, 45), (6, 46), (7, 47), (9, 50)])))))))) (CTree.node 26 (CTree.node 13 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 6 [(1, 25), (3, 42), (4, 49), (5, 28), (7, 51), (8, 30), (9, 31)])) (CTree.node 1 (CTree.leaf (Node.win 547 28 169 3279872)) (CTree.leaf (Node.win 547 284 169 4398055033856)))) (CTree.node 1 (CTree.leaf (Node.branch 4 [(0, 52), (2, 33), (3, 53), (5, 35), (6, 36), (7, 37), (8, 54)])) (CTree.node 1 (CTree.leaf (Node.branch 0 [(1, 1), (4, 16), (5, 17), (6, 18), (7, 40), (8, 41), (9, 55)])) (CTree.leaf (Node.win 299 660 1099511890083 140874936753152))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 331 692 1099511890115 176059375950848)) (CTree.node 1 (CTree.leaf (Node.win 299 724 1099511890083 211245828414464)) (CTree.leaf (Node.win 299 660 1099511890083 246428053019648)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 43 916 163 286010471619584)) (CTree.leaf (Node.win 43 916 32931 286010471619584))) (CTree.node 1 (CTree.leaf (Node.win 35 12 161 68608)) (CTree.leaf (Node.win 51 12 1048740 68608)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 35 12 165 68608)) (CTree.node 1 (CTree.leaf (Node.win 99 12 166 68608)) (CTree.leaf (Node.win 179 12 137440002215 68608)))) (CTree.node 1 (CTree.leaf (Node.win 291 12 1099511627944 68608)) (CTree.node 1 (CTree.leaf (Node.win 547 12 169 68608)) (CTree.leaf (Node.branch 0 [(1, 63), (4, 64), (5, 65), (6, 66), (7, 67), (8, 68), (9, 69)]))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 43 916 164003 286010471619584)) (CTree.node 1 (CTree.leaf (Node.win 107 916 196771 286010471619584)) (CTree.leaf (Node.win 35 796 161 285873032793088)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 51 140 1048740 103079447552)) (CTree.leaf (Node.win 35 796 165 285873032793088))) (CTree.node 1 (CTree.leaf (Node.win 99 796 166 285873032793088)) (CTree.leaf (Node.win 114 140 4497342624 103079447552))))))) (CTree.node 13 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 250 5 110797914272 2)) (CTree.node 1 (CTree.leaf (Node.win 163 796 167 285873032793088)) (CTree.leaf (Node.win 163 796 34359738535 285873032793088)))) (CTree.node 1 (CTree.leaf (Node.win 163 796 171798692007 285873032793088)) (CTree.node 1 (CTree.leaf (Node.win 482 541 1382107054240 9571330)) (CTree.leaf (Node.branch 4 [(0, 29), (2, 33), (3, 34), (5, 35), (6, 36), (7, 37), (8, 38)]))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 7 [(0, 79), (1, 80), (2, 21), (5, 81), (6, 23), (8, 82), (9, 83)])) (CTree.node 1 (CTree.leaf (Node.win 171 788 103079444643 285873032663040)) (CTree.leaf (Node.win 91 36 1179843 67113984)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 59 68 1179811 2147489792)) (CTree.leaf (Node.win 171 788 103079444643 285873032667136))) (CTree.node 1 (CTree.leaf (Node.win 171 788 103079444643 285873032668160)) (CTree.leaf (Node.branch 2 [(0, 78), (1, 84), (4, 85), (5, 86), (6, 87), (8, 88), (9, 89)])))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 610 140 35194237092000 103079447552)) (CTree.node 1 (CTree.leaf (Node.branch 6 [(1, 2), (3, 3), (4, 77), (5, 5), (7, 90), (8, 7), (9, 91)])) (CTree.leaf (Node.win 291 140 1099511627944 103079447552)))) (CTree.node 1 (CTree.leaf (Node.win 547 140 169 103079447552)) (CTree.node 1 (CTree.leaf (Node.branch 0 [(1, 73), (4, 74), (5, 75), (6, 76), (7, 92), (8, 93), (9, 94)])) (CTree.leaf (Node.win 114 525 4497342624 297986))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 242 525 145157521568 297986)) (CTree.node 1 (CTree.leaf (Node.win 610 28 35194237092000 3279872)) (CTree.leaf (Node.win 555 404 295075 4535493860352)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 4 [(0, 31), (2, 33), (3, 98), (5, 35), (6, 36), (7, 37), (8, 99)])) (CTree.leaf (Node.branch 6 [(1, 2), (3, 3), (4, 96), (5, 5), (7, 97), (8, 7), (9, 100)]))) (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 61), (1, 62), (2, 70), (5, 71), (6, 72), (7, 95), (9, 101)])) (CTree.leaf (Node.branch 9 [(2, 0), (3, 56), (4, 57), (5, 58), (6, 59), (7, 60), (8, 102)]))))))))

private lemma baseAdj_iff : ∀ u < 10, ∀ y < 10, baseAdj.testBit (32 * u + y) = true ↔ y ∈ baseN.getD u [] := by
  decide +kernel

private lemma baseBr_ok : ∀ v < 10, branchMask.testBit v = true → (baseN.getD v []).length ≤ 2 := by
  decide +kernel

set_option maxHeartbeats 800000 in
private lemma proofDAG_ok : checkDAG baseAdj branchMask 10 1 2 proofDAG 9 baseAdj 103 = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_28953

theorem PEqualNP.Outside.L_lib_28953 :
    let N : List (List ℕ) := [[2, 3], [5, 6], [3, 7], [4, 8], [1, 9], [0, 2, 6], [0, 2], [3, 4], [1, 4], [0, 1]]
    ∀ M : List (List ℕ), M.length = 10 →
      (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
    := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_28953.checkDAG_sound (by omega) (by omega) (by omega) PEqualNP.Outside.L_lib_28953.baseAdj_iff PEqualNP.Outside.L_lib_28953.baseBr_ok hM 9 PEqualNP.Outside.L_lib_28953.baseAdj 103 (fun u hu y hy hb => (hM u hu).1 y ((PEqualNP.Outside.L_lib_28953.baseAdj_iff u hu y hy).mp hb)) PEqualNP.Outside.L_lib_28953.proofDAG_ok
