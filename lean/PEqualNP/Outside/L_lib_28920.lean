import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28920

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

private def baseN : List (List ℕ) := [[2, 4], [0, 2], [3, 6], [1, 9], [3, 5], [2, 3], [3, 8], [1, 2], [1, 3], [1, 7]]

private def dagChunk0 : CTree :=
  CTree.node 64 (CTree.node 32 (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 49 142 5242884 34359774272)) (CTree.leaf (Node.win 51 652 38797316 246359324396544))) (CTree.node 1 (CTree.leaf (Node.win 49 142 139460612 34359774272)) (CTree.leaf (Node.win 371 652 1108308131844 246359324396544)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 325 138 8589940738 34359771232)) (CTree.leaf (Node.win 325 154 8589940738 34362916992))) (CTree.node 1 (CTree.leaf (Node.win 325 170 8589940738 34460434592)) (CTree.leaf (Node.win 5 202 2 37580996800))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 525 450 297986 1142461300928)) (CTree.leaf (Node.win 525 450 70368744475650 1142461300928))) (CTree.node 1 (CTree.leaf (Node.win 525 450 105553116564482 1142461300928)) (CTree.leaf (Node.win 541 450 140737491799042 1142461300928)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 557 450 175921927851010 1142461300928)) (CTree.leaf (Node.win 601 134 211109457199108 34359739456))) (CTree.node 1 (CTree.leaf (Node.win 793 134 281474980151300 34359739456)) (CTree.leaf (Node.branch 9 [(0, 8), (2, 9), (3, 10), (4, 11), (5, 12), (6, 13), (8, 14)])))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 53 202 72355842 37580996800)) (CTree.leaf (Node.win 37 202 67113986 37580996800))) (CTree.node 1 (CTree.leaf (Node.win 27 132 3178500 68719483904)) (CTree.leaf (Node.win 261 202 8194 37580996800)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 27 644 3178500 246359324107776)) (CTree.leaf (Node.branch 2 [(0, 7), (1, 15), (4, 16), (5, 17), (7, 18), (8, 19), (9, 20)]))) (CTree.node 1 (CTree.leaf (Node.win 325 130 8589940738 34359738592)) (CTree.leaf (Node.win 69 386 6146 1133871366400))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 525 386 297986 1133871366400)) (CTree.leaf (Node.win 525 386 70368744475650 1133871366400))) (CTree.node 1 (CTree.leaf (Node.win 525 386 105553116564482 1133871366400)) (CTree.leaf (Node.win 541 386 140737491799042 1133871366400)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 557 386 175921927851010 1133871366400)) (CTree.leaf (Node.win 589 386 211109454056450 1133871366400))) (CTree.node 1 (CTree.leaf (Node.win 793 198 281474980151300 35433486400)) (CTree.leaf (Node.branch 9 [(0, 24), (2, 25), (3, 26), (4, 27), (5, 28), (6, 29), (8, 30)]))))))) (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 69 386 2147489794 1133871366400)) (CTree.leaf (Node.win 117 386 4367325186 1133871366400))) (CTree.node 1 (CTree.leaf (Node.win 101 386 5435824130 1133871366400)) (CTree.leaf (Node.win 27 196 3178500 76235675648)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 27 708 3178500 246368987781120)) (CTree.leaf (Node.branch 6 [(0, 23), (1, 31), (2, 32), (4, 33), (5, 34), (7, 35), (9, 36)]))) (CTree.node 1 (CTree.leaf (Node.win 325 642 8589940738 35218731827488)) (CTree.leaf (Node.branch 1 [(3, 4), (4, 5), (5, 6), (6, 21), (7, 22), (8, 37), (9, 38)]))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 27 452 3178500 2276332673024)) (CTree.leaf (Node.win 3 652 1 246359324396544))) (CTree.node 1 (CTree.leaf (Node.win 11 500 32771 4475428280320)) (CTree.leaf (Node.win 17 142 4 34359774272)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 19 652 1048580 246359324396544)) (CTree.leaf (Node.win 43 468 100696069 4475358025728))) (CTree.node 1 (CTree.leaf (Node.win 339 652 1108107853828 246359324396544)) (CTree.leaf (Node.win 43 468 100696069 4475363268608)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 275 652 1099520016388 246359324396544)) (CTree.leaf (Node.win 43 980 100696069 250765969987584))) (CTree.node 1 (CTree.leaf (Node.branch 4 [(0, 43), (1, 44), (2, 45), (6, 46), (7, 47), (8, 48), (9, 49)])) (CTree.leaf (Node.win 323 652 1108101562374 246359324396544)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 341 138 4406638548994 34359771232)) (CTree.leaf (Node.win 525 178 297986 34599862400))) (CTree.node 1 (CTree.leaf (Node.win 525 178 70368744475650 34599862400)) (CTree.leaf (Node.win 525 178 105553116564482 34599862400))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 537 454 140737491795972 1142461306944)) (CTree.leaf (Node.win 569 454 175921964548100 1142461306944))) (CTree.node 1 (CTree.leaf (Node.win 589 178 211109454056450 34599862400)) (CTree.leaf (Node.win 781 178 284773511891970 34599862400)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 9 [(0, 53), (2, 54), (3, 55), (4, 56), (5, 57), (6, 58), (8, 59)])) (CTree.leaf (Node.win 341 170 4406638548994 34460434592))) (CTree.node 1 (CTree.leaf (Node.win 541 450 140737490750466 1142461300928)) (CTree.leaf (Node.win 793 134 284773515034628 34359739456)))))))) (CTree.node 32 (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 9 [(0, 8), (2, 9), (3, 10), (4, 62), (5, 12), (6, 13), (8, 63)])) (CTree.leaf (Node.win 21 202 2101250 37580996800))) (CTree.node 1 (CTree.leaf (Node.win 277 202 4398048616450 37580996800)) (CTree.leaf (Node.branch 2 [(0, 7), (1, 64), (4, 65), (5, 17), (7, 18), (8, 66), (9, 20)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 341 130 4406638548994 34359738592)) (CTree.leaf (Node.win 541 386 140737490750466 1133871366400))) (CTree.node 1 (CTree.leaf (Node.win 793 198 284773515034628 35433486400)) (CTree.leaf (Node.branch 9 [(0, 24), (2, 25), (3, 26), (4, 69), (5, 28), (6, 29), (8, 70)]))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 85 386 4297070594 1133871366400)) (CTree.leaf (Node.branch 6 [(0, 23), (1, 71), (2, 32), (4, 72), (5, 34), (7, 35), (9, 36)]))) (CTree.node 1 (CTree.leaf (Node.win 341 642 4406638548994 35218731827488)) (CTree.leaf (Node.branch 1 [(3, 52), (4, 60), (5, 61), (6, 67), (7, 68), (8, 73), (9, 74)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 69 138 6146 34359771232)) (CTree.leaf (Node.win 69 154 6146 34362916992))) (CTree.node 1 (CTree.leaf (Node.win 69 170 6146 34460434592)) (CTree.leaf (Node.win 601 134 211106235973636 34359739456)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 9 [(0, 8), (2, 9), (3, 10), (4, 11), (5, 12), (6, 79), (8, 63)])) (CTree.leaf (Node.win 309 202 4398118871042 37580996800))) (CTree.node 1 (CTree.leaf (Node.branch 2 [(0, 7), (1, 80), (4, 16), (5, 17), (7, 18), (8, 81), (9, 20)])) (CTree.leaf (Node.win 69 130 6146 34359738592)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 69 642 6146 35218731827488)) (CTree.leaf (Node.branch 1 [(3, 76), (4, 77), (5, 78), (6, 82), (7, 83), (8, 23), (9, 84)]))) (CTree.node 1 (CTree.leaf (Node.win 537 198 3440644 35433486400)) (CTree.leaf (Node.win 373 138 4406708803586 34359771232))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 525 162 70368744475650 34594619552)) (CTree.leaf (Node.win 525 194 70368744475650 35433480384))) (CTree.node 1 (CTree.leaf (Node.win 525 130 70368744475650 34359738592)) (CTree.leaf (Node.win 373 642 4406708803586 35218731827488)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 1 [(3, 87), (4, 54), (5, 88), (6, 89), (7, 90), (8, 25), (9, 91)])) (CTree.leaf (Node.win 537 198 105553119707140 35433486400))) (CTree.node 1 (CTree.leaf (Node.win 537 198 140737491795972 35433486400)) (CTree.leaf (Node.win 569 198 175921964548100 35433486400))))))) (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 589 162 211109454056450 34594619552)) (CTree.leaf (Node.win 5 194 2 35433480384))) (CTree.node 1 (CTree.leaf (Node.win 53 194 72355842 35433480384)) (CTree.leaf (Node.win 37 194 67113986 35433480384)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 309 194 4398118871042 35433480384)) (CTree.leaf (Node.branch 2 [(0, 97), (1, 13), (4, 98), (5, 99), (7, 18), (8, 100), (9, 20)]))) (CTree.node 1 (CTree.leaf (Node.win 589 130 211109454056450 34359738592)) (CTree.leaf (Node.branch 1 [(3, 87), (4, 58), (5, 96), (6, 101), (7, 102), (8, 29), (9, 91)]))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 9 [(0, 86), (2, 92), (3, 93), (4, 94), (5, 95), (6, 103), (8, 70)])) (CTree.leaf (Node.win 27 196 3178500 70866966528))) (CTree.node 1 (CTree.leaf (Node.win 117 138 4367325186 34359771232)) (CTree.leaf (Node.win 557 146 175921927851010 34367078528)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 9 [(0, 53), (2, 54), (3, 55), (4, 56), (5, 107), (6, 58), (8, 59)])) (CTree.leaf (Node.win 525 162 297986 34594619552))) (CTree.node 1 (CTree.leaf (Node.win 525 162 105553116564482 34594619552)) (CTree.leaf (Node.win 541 162 140737491799042 34594619552)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 781 162 284773511891970 34594619552)) (CTree.leaf (Node.branch 9 [(0, 109), (2, 88), (3, 110), (4, 111), (5, 57), (6, 96), (8, 112)]))) (CTree.node 1 (CTree.leaf (Node.win 525 242 297986 38894829760)) (CTree.leaf (Node.win 525 242 70368744475650 38894829760)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 525 242 105553116564482 38894829760)) (CTree.leaf (Node.win 557 210 175921927851010 38662045888))) (CTree.node 1 (CTree.leaf (Node.win 781 242 284773511891970 38894829760)) (CTree.leaf (Node.branch 9 [(0, 114), (2, 115), (3, 116), (4, 11), (5, 117), (6, 13), (8, 118)]))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 2 [(0, 7), (1, 119), (4, 16), (5, 17), (7, 18), (8, 81), (9, 20)])) (CTree.leaf (Node.win 117 130 4367325186 34359738592))) (CTree.node 1 (CTree.leaf (Node.win 117 642 4367325186 35218731827488)) (CTree.leaf (Node.branch 1 [(3, 106), (4, 108), (5, 113), (6, 120), (7, 121), (8, 33), (9, 122)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 27 228 3178500 74155300864)) (CTree.leaf (Node.branch 6 [(0, 85), (1, 104), (2, 105), (4, 123), (5, 124), (7, 35), (9, 36)]))) (CTree.node 1 (CTree.leaf (Node.win 25 454 3145732 1142461306944)) (CTree.leaf (Node.win 531 140 35184381526020 68719545344))))))))

private def dagChunk1 : CTree :=
  CTree.node 14 (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 25 454 3276804 1142461306944)) (CTree.node 1 (CTree.leaf (Node.win 57 454 103972868 1142461306944)) (CTree.leaf (Node.win 531 204 35184381526020 71940901888)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 531 140 35184381526020 68719709184)) (CTree.leaf (Node.win 531 396 35184381526020 3367254625280))) (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 126), (2, 127), (4, 128), (5, 129), (6, 130), (7, 131), (8, 132)])) (CTree.leaf (Node.branch 4 [(0, 43), (1, 44), (2, 75), (6, 46), (7, 125), (8, 48), (9, 133)]))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 259 652 1099511627784 246359324396544)) (CTree.node 1 (CTree.leaf (Node.win 515 500 35184372088841 4475428280320)) (CTree.leaf (Node.branch 0 [(1, 41), (3, 42), (5, 50), (6, 51), (7, 134), (8, 135), (9, 136)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 327 648 1108101568514 246393684131840)) (CTree.leaf (Node.win 15 176 35842 137679077376))) (CTree.node 1 (CTree.leaf (Node.win 15 160 35842 172033572864)) (CTree.leaf (Node.win 15 496 35842 4613034999808)))))) (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 15 432 35842 4673164541952)) (CTree.node 1 (CTree.leaf (Node.win 15 640 35842 246599842267136)) (CTree.leaf (Node.branch 7 [(0, 137), (3, 138), (4, 139), (5, 140), (6, 141), (8, 142), (9, 143)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 27 484 3178500 5574934665216)) (CTree.leaf (Node.win 27 452 3178500 6674379184128))) (CTree.node 1 (CTree.leaf (Node.win 27 452 3178500 7773890811904)) (CTree.leaf (Node.win 27 964 3178500 256263518689280))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 8 [(0, 39), (2, 40), (4, 144), (5, 145), (6, 146), (7, 147), (9, 148)])) (CTree.leaf (Node.win 307 652 1099785306116 246359324396544))) (CTree.node 1 (CTree.leaf (Node.win 563 140 35184679321604 68719545344)) (CTree.leaf (Node.win 563 204 35184679321604 71940901888)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 563 140 35184679321604 68719709184)) (CTree.leaf (Node.win 563 396 35184679321604 3367254625280))) (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 126), (2, 151), (4, 128), (5, 129), (6, 152), (7, 153), (8, 154)])) (CTree.leaf (Node.branch 5 [(0, 0), (1, 1), (4, 2), (6, 3), (7, 149), (8, 150), (9, 155)]))))))

private def proofDAG : CTree :=
  CTree.node 128 (dagChunk0) (dagChunk1)

set_option maxHeartbeats 800000 in
private lemma proofDAG_ok : checkDAG baseN 10 0 7 proofDAG 11 [] 156 = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_28920

theorem PEqualNP.Outside.L_lib_28920 :
    let N : List (List ℕ) := [[2, 4], [0, 2], [3, 6], [1, 9], [3, 5], [2, 3], [3, 8], [1, 2], [1, 3], [1, 7]]
    ∀ M : List (List ℕ), M.length = 10 →
      (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
    := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_28920.checkDAG_sound (by omega) (by omega) hM 11 [] 156 (by simp) PEqualNP.Outside.L_lib_28920.proofDAG_ok
