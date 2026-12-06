import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29000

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

private def baseN : List (List ℕ) := [[2, 6], [3, 7], [1, 3], [4, 5], [5, 8], [0, 9], [1, 2, 3], [3, 4], [0, 5], [0, 1]]

private def proofDAG : CTree :=
  CTree.node 48 (CTree.node 24 (CTree.node 12 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 45 402 166914 1236958970080)) (CTree.node 1 (CTree.leaf (Node.win 556 467 70369046334464 138521083910)) (CTree.leaf (Node.win 7 696 1026 105656502845440)))) (CTree.node 1 (CTree.leaf (Node.win 7 696 1026 140840874934272)) (CTree.node 1 (CTree.leaf (Node.win 7 696 1026 176025247023104)) (CTree.leaf (Node.win 7 760 1026 211212840337408))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 7 696 1026 246393991200768)) (CTree.node 1 (CTree.leaf (Node.win 7 952 1026 287075921428480)) (CTree.leaf (Node.branch 9 [(2, 1), (3, 2), (4, 3), (5, 4), (6, 5), (7, 6), (8, 7)])))) (CTree.node 1 (CTree.leaf (Node.win 6 249 1088 106305814534)) (CTree.node 1 (CTree.leaf (Node.win 278 233 2199031645312 106300604422)) (CTree.leaf (Node.win 550 473 35184674079904 106308960262)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 556 467 70369046334464 138521084097)) (CTree.node 1 (CTree.leaf (Node.win 70 696 1073743040 105656502845440)) (CTree.leaf (Node.win 70 696 1073743040 140840874934272)))) (CTree.node 1 (CTree.leaf (Node.win 70 696 1073743040 176025247023104)) (CTree.node 1 (CTree.leaf (Node.win 620 403 211108682173440 137447342305)) (CTree.leaf (Node.win 70 696 1073743040 246393991200768))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 70 952 1073743040 287075921428480)) (CTree.node 1 (CTree.leaf (Node.branch 9 [(2, 12), (3, 13), (4, 14), (5, 15), (6, 16), (7, 17), (8, 18)])) (CTree.leaf (Node.win 70 185 1073743040 103084589059)))) (CTree.node 1 (CTree.leaf (Node.win 558 401 35184674243680 137447342084)) (CTree.node 1 (CTree.leaf (Node.win 70 185 1073743040 103084589061)) (CTree.leaf (Node.win 558 401 35184674243680 137447342087))))))) (CTree.node 12 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 558 401 35184674243680 137447342088)) (CTree.node 1 (CTree.leaf (Node.win 70 697 1073743040 103084589065)) (CTree.leaf (Node.branch 0 [(1, 19), (3, 20), (4, 21), (5, 22), (7, 23), (8, 24), (9, 25)])))) (CTree.node 1 (CTree.leaf (Node.win 262 249 2199023256832 106305814534)) (CTree.node 1 (CTree.leaf (Node.win 518 249 35184372090144 106305814534)) (CTree.leaf (Node.branch 1 [(0, 8), (2, 9), (4, 10), (5, 11), (6, 26), (8, 27), (9, 28)]))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 5 698 2 35287758667872)) (CTree.node 1 (CTree.leaf (Node.win 277 682 8392706 35287753457760)) (CTree.leaf (Node.win 37 408 5122 3401622618112)))) (CTree.node 1 (CTree.leaf (Node.win 68 698 2147489792 35287758667872)) (CTree.node 1 (CTree.leaf (Node.win 7 408 1026 3401622618112)) (CTree.leaf (Node.win 566 201 35184679322752 106300440582)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 556 467 70369046334464 138521084038)) (CTree.node 1 (CTree.leaf (Node.win 279 680 8389762 105656497635328)) (CTree.leaf (Node.win 14 688 33888 140875234541568)))) (CTree.node 1 (CTree.leaf (Node.win 14 688 33888 176059606630400)) (CTree.node 1 (CTree.leaf (Node.win 279 744 8389762 211212835127296)) (CTree.leaf (Node.win 14 688 33888 246428350808064))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 14 944 33888 287110281035776)) (CTree.node 1 (CTree.leaf (Node.branch 9 [(2, 36), (3, 37), (4, 38), (5, 39), (6, 40), (7, 41), (8, 42)])) (CTree.leaf (Node.win 12 243 68608 138517938310)))) (CTree.node 1 (CTree.leaf (Node.win 55 200 5244034 106300637184)) (CTree.node 1 (CTree.leaf (Node.win 55 136 5244034 103079444480)) (CTree.leaf (Node.win 55 392 5244034 3401614360576)))))))) (CTree.node 24 (CTree.node 12 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 54 713 38798464 106300735494)) (CTree.node 1 (CTree.leaf (Node.win 54 713 72352896 106300735494)) (CTree.leaf (Node.win 279 168 8389762 103180042240)))) (CTree.node 1 (CTree.leaf (Node.win 527 176 296034 137578414080)) (CTree.node 1 (CTree.leaf (Node.win 279 232 8389762 106501931008)) (CTree.leaf (Node.win 527 176 296034 137679077376))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 527 432 296034 5635270770688)) (CTree.node 1 (CTree.leaf (Node.branch 5 [(1, 48), (2, 49), (3, 50), (4, 51), (6, 52), (7, 53), (8, 54)])) (CTree.leaf (Node.branch 3 [(0, 35), (1, 43), (2, 44), (6, 45), (7, 46), (8, 47), (9, 55)])))) (CTree.node 1 (CTree.leaf (Node.win 39 408 1186 3401622618112)) (CTree.node 1 (CTree.leaf (Node.win 70 408 1073743040 3401622618112)) (CTree.leaf (Node.win 806 217 40682232218880 106300571654)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 45 146 166914 137440002272)) (CTree.node 1 (CTree.leaf (Node.win 28 195 2231296 1073742054)) (CTree.leaf (Node.win 28 130 2231296 34359738592)))) (CTree.node 1 (CTree.leaf (Node.win 556 467 70369046334464 138521084134)) (CTree.node 1 (CTree.leaf (Node.win 263 696 1282 105656502845440)) (CTree.leaf (Node.win 263 696 1282 140840874934272))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 263 696 1282 176025247023104)) (CTree.node 1 (CTree.leaf (Node.win 263 760 1282 211212840337408)) (CTree.leaf (Node.win 263 696 1282 246393991200768)))) (CTree.node 1 (CTree.leaf (Node.win 15 944 1122 287110281035776)) (CTree.node 1 (CTree.leaf (Node.win 14 944 66656 287110281035776)) (CTree.leaf (Node.win 78 944 1073939552 287110281035776))))))) (CTree.node 12 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 263 136 1282 103079444480)) (CTree.node 1 (CTree.leaf (Node.win 269 690 265218 35322118275296)) (CTree.leaf (Node.win 780 243 284773511891968 138517938406)))) (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 69), (1, 42), (2, 70), (6, 71), (7, 72), (8, 73), (9, 74)])) (CTree.node 1 (CTree.leaf (Node.branch 9 [(2, 63), (3, 64), (4, 65), (5, 66), (6, 67), (7, 68), (8, 75)])) (CTree.leaf (Node.win 28 227 2231296 172872433894))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 28 194 2231296 207232172256)) (CTree.node 1 (CTree.leaf (Node.win 28 451 2231296 275951648998)) (CTree.leaf (Node.win 28 707 2231296 310311387366)))) (CTree.node 1 (CTree.leaf (Node.branch 7 [(0, 61), (1, 62), (2, 76), (5, 77), (6, 78), (8, 79), (9, 80)])) (CTree.node 1 (CTree.leaf (Node.win 263 152 1282 103082491904)) (CTree.leaf (Node.win 263 216 1282 106306863104)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 47 144 164962 137446293504)) (CTree.node 1 (CTree.leaf (Node.win 45 658 166914 35321820479712)) (CTree.leaf (Node.branch 4 [(0, 59), (1, 60), (2, 81), (3, 82), (6, 83), (7, 84), (9, 85)])))) (CTree.node 1 (CTree.leaf (Node.win 519 408 1314 3401622618112)) (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 34), (2, 9), (4, 56), (5, 57), (6, 58), (8, 86), (9, 87)])) (CTree.leaf (Node.win 261 698 8194 35287758667872))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 517 408 9218 3401622618112)) (CTree.node 1 (CTree.leaf (Node.branch 2 [(0, 30), (4, 31), (5, 32), (6, 33), (7, 88), (8, 89), (9, 90)])) (CTree.leaf (Node.win 47 400 164962 4535493853184)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 45 466 166914 6735590850784)) (CTree.leaf (Node.win 47 400 164962 7834028736512))) (CTree.node 1 (CTree.leaf (Node.win 45 914 166914 45217424081120)) (CTree.leaf (Node.branch 8 [(1, 0), (2, 29), (3, 91), (4, 92), (6, 93), (7, 94), (9, 95)]))))))))

set_option maxHeartbeats 800000 in
private lemma proofDAG_ok : checkDAG baseN 10 2 7 proofDAG 9 [] 96 = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_29000

theorem PEqualNP.Outside.L_lib_29000 :
    let N : List (List ℕ) := [[2, 6], [3, 7], [1, 3], [4, 5], [5, 8], [0, 9], [1, 2, 3], [3, 4], [0, 5], [0, 1]]
    ∀ M : List (List ℕ), M.length = 10 →
      (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 7 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
    := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_29000.checkDAG_sound (by omega) (by omega) hM 9 [] 96 (by simp) PEqualNP.Outside.L_lib_29000.proofDAG_ok
