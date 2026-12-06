import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30416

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

private def baseN : List (List ℕ) := [[7, 8], [2, 3], [3, 10], [4, 11], [5, 12], [6, 13], [0, 14], [1, 2, 8, 9], [1, 2, 9], [1, 2], [3, 4], [4, 5], [5, 6], [0, 6], [0, 1]]
private def baseAdj : ℕ := 2180516183886791996100300705518106067426379453514758424011685292082895508041632789675112225061978730197241964648059542990650510038532480
private def branchMask : ℕ := 32383

private def proofDAG : CTree :=
  CTree.node 36 (CTree.node 18 (CTree.node 9 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 16506 1157 1180591620732650389600 68719486983)) (CTree.leaf (Node.win 865 1158 9895805976584 1125934266591296))) (CTree.node 1 (CTree.leaf (Node.win 889 1158 115448927617032 1125934266591296)) (CTree.leaf (Node.win 881 1158 150633299574792 1125934266591296)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 865 1158 185817666420744 1125934266591296)) (CTree.leaf (Node.win 865 1158 221002038509576 1125934266591296))) (CTree.node 1 (CTree.leaf (Node.win 383 640 1099718331464 246599842267136)) (CTree.node 1 (CTree.leaf (Node.win 865 1158 291370782687240 1125934266591296)) (CTree.leaf (Node.win 16506 133 1180591620732650389600 68719476743)))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1913 134 3739439252766728 34359739456)) (CTree.leaf (Node.win 12073 20694 183883424577454088 1187509149794457096256))) (CTree.node 1 (CTree.leaf (Node.win 8485 20698 2199459468296 1187509149794457223264)) (CTree.leaf (Node.win 10041 16582 3739439487647752 1180591620766803433536)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 379 132 1099718328424 68719483904)) (CTree.leaf (Node.win 16506 388 1180591620732650389600 2267742740480))) (CTree.node 1 (CTree.leaf (Node.win 379 644 1099718328424 70437463663616)) (CTree.node 1 (CTree.leaf (Node.win 10533 20698 180146184554294280 1187509149794457223264)) (CTree.leaf (Node.win 10041 20678 3739439487647752 1187509149794444521536))))))) (CTree.node 9 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 16506 8325 1180591620732650389600 68719490055)) (CTree.leaf (Node.win 1913 16518 3739439252766728 1180591620751771056192))) (CTree.node 1 (CTree.leaf (Node.branch 2 [(0, 8), (1, 9), (4, 10), (5, 11), (6, 12), (7, 13), (8, 14), (9, 15), (11, 16), (12, 17), (13, 18), (14, 19)])) (CTree.leaf (Node.win 2929 1158 144512111980052488 1125934266591296)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 4961 1158 5765039631305277448 1125934266591296)) (CTree.leaf (Node.win 9057 1158 467292643131400 1125934266591296))) (CTree.node 1 (CTree.leaf (Node.win 17249 1158 502477015220232 1125934266591296)) (CTree.node 1 (CTree.leaf (Node.branch 9 [(0, 1), (3, 2), (4, 3), (5, 4), (6, 5), (7, 6), (8, 7), (10, 20), (11, 21), (12, 22), (13, 23), (14, 24)])) (CTree.leaf (Node.win 379 1156 1099718328424 2251868533172224)))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 9509 20698 5631698993686536 1187509149794457223264)) (CTree.leaf (Node.win 18538 5269 1180771764717740195936 4503668359440391))) (CTree.node 1 (CTree.leaf (Node.win 1381 4250 6757598665648136 1152921538979299424)) (CTree.leaf (Node.win 2411 5268 180145084808134760 2310346677573134336)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1381 4250 6757598665648136 3458764548192993376)) (CTree.leaf (Node.win 2411 5268 180145084808134760 4616189686786828288))) (CTree.node 1 (CTree.leaf (Node.win 2411 5268 180145084808134760 8074954200607369216)) (CTree.node 1 (CTree.leaf (Node.win 18538 5524 1180771764717740195936 9227877904237471744)) (CTree.leaf (Node.win 2411 5780 180145084808134760 10380867578565240832)))))))) (CTree.node 18 (CTree.node 9 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 2411 5268 180145084808134760 11533718714427910144)) (CTree.leaf (Node.win 1381 6298 6757598665648136 12826251773123625056))) (CTree.node 1 (CTree.leaf (Node.win 18538 13461 1180771764717740195936 14992483228248451079)) (CTree.leaf (Node.win 1381 20634 6757598665648136 1196732521816279613536)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 12 [(0, 28), (1, 29), (2, 30), (3, 31), (4, 32), (7, 33), (8, 34), (9, 35), (10, 36), (11, 37), (13, 38), (14, 39)])) (CTree.leaf (Node.win 379 1156 1099718328424 7881368067385344))) (CTree.node 1 (CTree.leaf (Node.win 16506 1412 1180591620732650389600 9009466997483520)) (CTree.node 1 (CTree.leaf (Node.win 379 1668 1099718328424 10203536625248256)) (CTree.leaf (Node.win 11557 20698 192531083529562120 1187509149794457223264)))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 18538 1173 1180771764717740195936 4503668346857479)) (CTree.leaf (Node.win 5477 154 5778120521140938760 34360918112))) (CTree.node 1 (CTree.leaf (Node.win 2411 1172 180145084808134760 4503668348954624)) (CTree.leaf (Node.win 5477 154 5778120521140938760 34363015264)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 13605 16602 5778120521375819784 1180591620766809849952)) (CTree.leaf (Node.win 2411 1172 180145084808134760 4503668354197504))) (CTree.node 1 (CTree.leaf (Node.win 18538 1428 1180771764717740195936 4505867378501632)) (CTree.node 1 (CTree.leaf (Node.win 2411 1684 180145084808134760 4574037100472320)) (CTree.leaf (Node.win 2411 1172 180145084808134760 4503668357343232))))))) (CTree.node 9 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 5477 2202 5778120521140938760 144115222447259744)) (CTree.leaf (Node.win 18538 9365 1180771764717740195936 4503668360488967))) (CTree.node 1 (CTree.leaf (Node.win 5477 16538 5778120521140938760 1180591620751785853024)) (CTree.leaf (Node.branch 4 [(0, 45), (1, 46), (2, 47), (3, 48), (6, 49), (7, 50), (8, 51), (9, 52), (10, 53), (11, 54), (13, 55), (14, 56)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 16506 9349 1180591620732650389600 14636767508441095)) (CTree.leaf (Node.win 122 17541 1280442464 15762667415283719))) (CTree.node 1 (CTree.leaf (Node.win 10539 5332 180145085043015784 6922032698148005888)) (CTree.node 1 (CTree.leaf (Node.win 120 17543 3427926016 15762633055545415)) (CTree.leaf (Node.win 112 17543 4501536768 15762633055545415)))))) (CTree.node 5 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 96 17543 5570035712 15762633055545415)) (CTree.leaf (Node.win 10539 5332 180145085043015784 6922032703516715008))) (CTree.node 1 (CTree.leaf (Node.win 378 17541 1108308263008 15762667415283719)) (CTree.node 1 (CTree.leaf (Node.win 634 17541 35194242465888 15762667415283719)) (CTree.leaf (Node.win 10539 5332 180145085043015784 6922032706737940480))))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 2160 17543 144115200093585408 15762633055545415)) (CTree.leaf (Node.win 4192 17543 5764607536120463360 15762633055545415))) (CTree.node 1 (CTree.leaf (Node.win 8288 17543 221360928898674589696 15762633055545415)) (CTree.node 1 (CTree.leaf (Node.branch 6 [(1, 59), (2, 60), (3, 61), (4, 62), (5, 63), (7, 64), (8, 65), (9, 66), (10, 67), (11, 68), (12, 69), (13, 70)])) (CTree.leaf (Node.branch 10 [(0, 0), (1, 25), (2, 26), (5, 27), (6, 40), (7, 41), (8, 42), (9, 43), (11, 44), (12, 57), (13, 58), (14, 71)]))))))))

private lemma baseAdj_iff : ∀ u < 15, ∀ y < 15, baseAdj.testBit (32 * u + y) = true ↔ y ∈ baseN.getD u [] := by
  decide +kernel

private lemma baseBr_ok : ∀ v < 15, branchMask.testBit v = true → (baseN.getD v []).length ≤ 2 := by
  decide +kernel

set_option maxHeartbeats 800000 in
private lemma proofDAG_ok : checkDAG baseAdj branchMask 15 5 7 proofDAG 5 baseAdj 72 = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_30416

theorem PEqualNP.Outside.L_lib_30416 :
    let N : List (List ℕ) := [[7, 8], [2, 3], [3, 10], [4, 11], [5, 12], [6, 13], [0, 14], [1, 2, 8, 9], [1, 2, 9], [1, 2], [3, 4], [4, 5], [5, 6], [0, 6], [0, 1]]
    ∀ M : List (List ℕ), M.length = 15 →
      (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 7 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
    := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_30416.checkDAG_sound (by omega) (by omega) (by omega) PEqualNP.Outside.L_lib_30416.baseAdj_iff PEqualNP.Outside.L_lib_30416.baseBr_ok hM 5 PEqualNP.Outside.L_lib_30416.baseAdj 72 (fun u hu y hy hb => (hM u hu).1 y ((PEqualNP.Outside.L_lib_30416.baseAdj_iff u hu y hy).mp hb)) PEqualNP.Outside.L_lib_30416.proofDAG_ok
