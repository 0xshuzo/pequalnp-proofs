import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28925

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
  CTree.node 36 (CTree.node 18 (CTree.node 9 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 804 195 80264415944704 7516192961)) (CTree.leaf (Node.win 828 195 115448790261760 7516192961))) (CTree.node 1 (CTree.leaf (Node.win 820 195 150633162219520 7516192961)) (CTree.leaf (Node.win 804 195 185817532211200 7516192961)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 35 836 33554433 221003984674816)) (CTree.leaf (Node.win 42 836 33587296 221003984674816))) (CTree.node 1 (CTree.leaf (Node.win 50 836 38797440 221003984674816)) (CTree.node 1 (CTree.leaf (Node.win 34 93 33554592 2149711875)) (CTree.leaf (Node.win 163 836 33554657 221003984674816)))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 802 93 45080010293504 2149711875)) (CTree.leaf (Node.win 546 93 35184405643552 2149711875))) (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 4), (3, 5), (4, 6), (5, 7), (7, 8), (8, 9), (9, 10)])) (CTree.leaf (Node.win 35 964 33554433 256257076240384)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 42 964 33587296 256257076240384)) (CTree.leaf (Node.win 50 964 38797440 256257076240384))) (CTree.node 1 (CTree.leaf (Node.win 932 67 256254995865600 193)) (CTree.node 1 (CTree.leaf (Node.win 61 66 69337091 1073742016)) (CTree.leaf (Node.win 932 74 256254995865600 3221258432))))))) (CTree.node 9 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 806 89 45080010301504 4295098371)) (CTree.leaf (Node.win 932 82 256254995865600 4296016064))) (CTree.node 1 (CTree.leaf (Node.win 39 88 33554497 4298244096)) (CTree.leaf (Node.win 39 80 33554497 4301258752)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 806 217 45080010301504 4302438403)) (CTree.leaf (Node.win 38 345 33555520 4303486979))) (CTree.node 1 (CTree.leaf (Node.win 163 92 33554657 2149714944)) (CTree.node 1 (CTree.leaf (Node.win 163 84 33554657 2149584896)) (CTree.leaf (Node.win 38 345 33559616 4303486979)))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 163 68 33554657 2147489792)) (CTree.leaf (Node.win 166 345 68753038400 4303486979))) (CTree.node 1 (CTree.leaf (Node.win 550 345 35184405652544 4303486979)) (CTree.leaf (Node.branch 2 [(1, 23), (3, 24), (4, 25), (5, 26), (6, 27), (7, 28), (9, 29)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 162 93 34393293024 2149711875)) (CTree.leaf (Node.win 39 728 33554497 246397988372480))) (CTree.node 1 (CTree.leaf (Node.win 39 720 33554497 246432347979776)) (CTree.node 1 (CTree.leaf (Node.win 162 93 171832246496 2149711875)) (CTree.leaf (Node.win 39 720 33554497 246501067456512)))))))) (CTree.node 18 (CTree.node 9 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 39 976 33554497 256465391583232)) (CTree.leaf (Node.win 39 720 33554497 246604146671616))) (CTree.node 1 (CTree.leaf (Node.branch 7 [(1, 31), (3, 32), (4, 33), (5, 34), (6, 35), (8, 36), (9, 37)])) (CTree.leaf (Node.branch 4 [(0, 18), (1, 19), (3, 20), (6, 21), (7, 22), (8, 30), (9, 38)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 170 69 103112802528 2147483650)) (CTree.leaf (Node.win 170 85 103112802528 2149580804))) (CTree.node 1 (CTree.leaf (Node.win 37 202 67108869 110595440832)) (CTree.node 1 (CTree.leaf (Node.win 806 193 45080010301504 7516192774)) (CTree.leaf (Node.win 806 193 45080010301504 7516192775)))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 170 325 103112802528 2147483656)) (CTree.leaf (Node.win 170 581 103112802528 2147483657))) (CTree.node 1 (CTree.leaf (Node.branch 0 [(2, 40), (4, 41), (5, 42), (6, 43), (7, 44), (8, 45), (9, 46)])) (CTree.leaf (Node.win 806 201 45080010301504 7516192771)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 178 77 137477751008 2147549187)) (CTree.leaf (Node.win 806 217 45080010301504 7516323843))) (CTree.node 1 (CTree.leaf (Node.win 45 210 67272707 144956195008)) (CTree.node 1 (CTree.leaf (Node.win 39 216 33554497 144958423040)) (CTree.leaf (Node.win 39 208 33554497 144961437696))))))) (CTree.node 9 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 39 208 33554497 144962486272)) (CTree.leaf (Node.win 39 976 33554497 256331172806656))) (CTree.node 1 (CTree.leaf (Node.win 39 720 33554497 246435569205248)) (CTree.leaf (Node.branch 4 [(0, 50), (1, 51), (3, 52), (6, 53), (7, 54), (8, 55), (9, 56)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 806 201 45080010301504 7516389379)) (CTree.leaf (Node.win 806 201 45080010301504 7516422147))) (CTree.node 1 (CTree.leaf (Node.win 178 333 137477751008 2147745795)) (CTree.node 1 (CTree.leaf (Node.win 178 589 137477751008 2147778563)) (CTree.leaf (Node.branch 3 [(0, 48), (2, 49), (5, 57), (6, 58), (7, 59), (8, 60), (9, 61)])))))) (CTree.node 5 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 39 192 33554497 213674622976)) (CTree.leaf (Node.win 39 960 33554497 256468603371520))) (CTree.node 1 (CTree.leaf (Node.win 39 704 33554497 246607358459904)) (CTree.node 1 (CTree.leaf (Node.branch 7 [(1, 31), (3, 47), (4, 62), (5, 34), (6, 63), (8, 64), (9, 65)])) (CTree.leaf (Node.win 61 834 69337091 45088566673600))))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 61 578 69337091 35194035765440)) (CTree.leaf (Node.branch 6 [(0, 15), (1, 16), (3, 17), (4, 39), (5, 66), (8, 67), (9, 68)]))) (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 12), (3, 13), (4, 14), (5, 7), (7, 69), (8, 9), (9, 10)])) (CTree.node 1 (CTree.leaf (Node.win 804 195 291370648477696 7516192961)) (CTree.leaf (Node.branch 9 [(2, 0), (3, 1), (4, 2), (5, 3), (6, 11), (7, 70), (8, 71)]))))))))

set_option maxHeartbeats 800000 in
private lemma proofDAG_ok : checkDAG baseN 10 5 6 proofDAG 8 [] 72 = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_28925

theorem PEqualNP.Outside.L_lib_28925 :
    let N : List (List ℕ) := [[1, 3], [2, 6], [0, 8], [1, 4], [2, 5], [1, 2], [2, 7], [0, 2], [0, 9], [0, 1]]
    ∀ M : List (List ℕ), M.length = 10 →
      (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 6 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
    := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_28925.checkDAG_sound (by omega) (by omega) hM 8 [] 72 (by simp) PEqualNP.Outside.L_lib_28925.proofDAG_ok
