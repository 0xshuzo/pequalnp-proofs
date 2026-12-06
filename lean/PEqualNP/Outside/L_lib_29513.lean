import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29513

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

private def baseN : List (List ℕ) := [[9, 10], [2, 11], [3, 12], [4, 13], [5, 14], [6, 7], [15, 16], [8, 17], [0, 1], [1, 2, 10], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [7, 8, 16], [7, 8], [0, 8]]

private def proofDAG : CTree :=
  (CTree.node 79
    (CTree.node 39
      (CTree.node 19
        (CTree.node 9
          (CTree.node 4
            (CTree.node 2
              (CTree.node 1
                (CTree.leaf (Node.win 54101 207018 309319616384365053882377 47148291540498250316808544))
                (CTree.leaf (Node.win 164092 68355 77635704978377567741545472 9671406556952217769738601)))
              (CTree.node 1
                (CTree.leaf (Node.win 164092 68355 116321331206045701332143104 9671406556952217769738601))
                (CTree.leaf (Node.win 164092 68355 155006957433713834922740736 9671406556952217769738601))))
            (CTree.node 2
              (CTree.node 1
                (CTree.leaf (Node.win 164092 68355 193692583661381968513338368 9671406556952217769738601))
                (CTree.leaf (Node.win 164092 68355 232378209889050102103936000 9671406556952217769738601)))
              (CTree.node 1
                (CTree.leaf (Node.win 164092 68355 271063836116718235694533632 9671406556952217769738601))
                (CTree.node 1
                  (CTree.leaf (Node.win 164604 68867 348435088572124871619906560 9671406558042933304492394))
                  (CTree.leaf (Node.win 165116 68355 387120714801974436280011776 9671406556952217769738601))))))
          (CTree.node 5
            (CTree.node 2
              (CTree.node 1
                (CTree.leaf (Node.win 54103 207016 309319616349180681793609 434004553817179586222784512))
                (CTree.leaf (Node.win 168188 68355 464491970713823417468062720 9671406556952217769738601)))
              (CTree.node 1
                (CTree.leaf (Node.win 172284 68355 503177741056679626914532352 9671406556952217769738601))
                (CTree.node 1
                  (CTree.leaf (Node.win 180476 68355 541869122668498757885234176 9671406556952217769738601))
                  (CTree.leaf (Node.win 164092 68355 580548845938063304419314688 9671406556952217769738601)))))
            (CTree.node 2
              (CTree.node 1
                (CTree.leaf (Node.win 33663 196736 302231454938857978596425 627432500379993125788057600))
                (CTree.leaf (Node.branch 17 [(1, 0), (2, 1), (3, 2), (4, 3), (5, 4), (6, 5), (7, 6), (9, 7), (10, 8), (11, 9), (12, 10), (13, 11), (14, 12), (15, 13), (16, 14)])))
              (CTree.node 1
                (CTree.leaf (Node.win 164605 67842 264452523111669304527881 9671406592946929928241504))
                (CTree.node 1
                  (CTree.leaf (Node.win 139949 117074 184467511690190556169 9980721705661298867437920))
                  (CTree.leaf (Node.win 8717 100834 70368744606729 8726933440488480146719072)))))))
        (CTree.node 10
          (CTree.node 5
            (CTree.node 2
              (CTree.node 1
                (CTree.leaf (Node.win 168693 76042 264457134797687731793929 9671443558492671385698656))
                (CTree.leaf (Node.win 8204 101347 73786976294838635520 8726933440522565007180137)))
              (CTree.node 1
                (CTree.leaf (Node.win 8204 101347 110680464442257738752 8726933440522565007180137))
                (CTree.node 1
                  (CTree.leaf (Node.win 135861 108874 4611756971527254025 9973859480837081881018720))
                  (CTree.leaf (Node.win 139917 100706 258254487984793881609 9973638191965791605227872)))))
            (CTree.node 2
              (CTree.node 1
                (CTree.leaf (Node.win 168693 76042 264457134797687731793929 9671701812909703319421280))
                (CTree.leaf (Node.win 8716 101859 332041463695516535808 8726933441613280541933930)))
              (CTree.node 1
                (CTree.leaf (Node.win 9228 101347 368937133274005146624 8726933440522565007180137))
                (CTree.node 1
                  (CTree.leaf (Node.win 168693 76042 264457134797687731793929 9671812493374145576730976))
                  (CTree.leaf (Node.win 12300 101347 446180622282850208768 8726933440522565007180137))))))
          (CTree.node 5
            (CTree.node 2
              (CTree.node 1
                (CTree.leaf (Node.win 135861 125258 4611756971527254025 9981238178466565701665120))
                (CTree.leaf (Node.win 172685 67938 265005925433864278674441 9671406737062135385293152)))
              (CTree.node 1
                (CTree.leaf (Node.win 168693 76042 264457134797687731793929 9671996960814882672247136))
                (CTree.node 1
                  (CTree.leaf (Node.win 139789 100834 627189368874869361673 8726933440488480146719072))
                  (CTree.leaf (Node.branch 13 [(0, 18), (1, 19), (2, 20), (3, 21), (6, 22), (7, 23), (8, 24), (9, 25), (10, 26), (11, 27), (12, 28), (14, 29), (15, 30), (16, 31), (17, 32)])))))
            (CTree.node 2
              (CTree.node 1
                (CTree.leaf (Node.win 131773 100674 70953099987977 9973638227994588422865248))
                (CTree.leaf (Node.win 573 67970 70368749554697 8462480989505357745226080)))
              (CTree.node 1
                (CTree.leaf (Node.win 185045 76074 271540684521992007725065 9671591132445261095666016))
                (CTree.node 1
                  (CTree.leaf (Node.win 60 68483 72485888 8462480989539442605687145))
                  (CTree.leaf (Node.win 60 68483 106040320 8462480989539442605687145))))))))
      (CTree.node 20
        (CTree.node 10
          (CTree.node 5
            (CTree.node 2
              (CTree.node 1
                (CTree.leaf (Node.win 60 68483 139594752 8462480989539442605687145))
                (CTree.leaf (Node.win 185045 76074 271540684521992007725065 9671591132445261330547040)))
              (CTree.node 1
                (CTree.leaf (Node.win 572 68995 70369051544576 8462480990630158140440938))
                (CTree.node 1
                  (CTree.leaf (Node.win 1084 68483 2251800154606592 8462480989539442605687145))
                  (CTree.leaf (Node.win 185045 76074 271540684521992007725065 9671591132445261431210336)))))
            (CTree.node 2
              (CTree.node 1
                (CTree.leaf (Node.win 4156 68483 3458764514228571136 8462480989539442605687145))
                (CTree.leaf (Node.win 8252 68483 147573952590117997568 8462480989539442605687145)))
              (CTree.node 1
                (CTree.leaf (Node.win 16444 68483 5902958103587531656192 8462480989539442605687145))
                (CTree.node 1
                  (CTree.leaf (Node.win 8717 67970 70368744606729 8462480989505357745226080))
                  (CTree.leaf (Node.win 8204 68483 73786976294838635520 8462480989539442605687145))))))
          (CTree.node 5
            (CTree.node 2
              (CTree.node 1
                (CTree.leaf (Node.win 8204 68483 110680464442257738752 8462480989539442605687145))
                (CTree.leaf (Node.win 525 67970 70368744180745 8462480989505357745226080)))
              (CTree.node 1
                (CTree.leaf (Node.win 168693 67850 264457134797687731793929 9671406665004523966202208))
                (CTree.node 1
                  (CTree.leaf (Node.win 12 68483 68608 8462480989539442605687145))
                  (CTree.leaf (Node.win 33150 198273 302231454904773118135360 8462480737654832059383817)))))
            (CTree.node 2
              (CTree.node 1
                (CTree.leaf (Node.win 37238 206473 302236066590791545401408 8462738995449563714060297))
                (CTree.leaf (Node.win 33070 214737 302231454904757308787776 8469564291882753349124105)))
              (CTree.node 1
                (CTree.leaf (Node.win 49502 198305 309315004629077394066496 8462480743284331828477961))
                (CTree.node 1
                  (CTree.leaf (Node.win 33086 198337 302231454904757313997888 8462480744410248680308745))
                  (CTree.leaf (Node.win 33150 198273 302231454904773118135360 8462480745536131407282185)))))))
        (CTree.node 10
          (CTree.node 5
            (CTree.node 2
              (CTree.node 1
                (CTree.leaf (Node.win 164094 67329 38950078750709434150947904 9671406566276076373278729))
                (CTree.leaf (Node.win 164092 67329 77635704978377567741545472 9671406566276076373278729)))
              (CTree.node 1
                (CTree.leaf (Node.win 164092 67329 116321331206045701332143104 9671406566276076373278729))
                (CTree.node 1
                  (CTree.leaf (Node.win 164092 67329 155006957433713834922740736 9671406566276076373278729))
                  (CTree.leaf (Node.win 164092 67329 193692583661381968513338368 9671406566276076373278729)))))
            (CTree.node 2
              (CTree.node 1
                (CTree.leaf (Node.win 164092 67329 232378209889050102103936000 9671406566276076373278729))
                (CTree.leaf (Node.win 164092 67329 271063836116718235694533632 9671406566276076373278729)))
              (CTree.node 1
                (CTree.leaf (Node.win 164606 66817 348435088572089687247817792 9671406565924232652390410))
                (CTree.node 1
                  (CTree.leaf (Node.win 33661 199810 302231454974042350685193 395318743267311803284062560))
                  (CTree.leaf (Node.win 166140 67329 425806341099448364094852096 9671406566276076373278729))))))
          (CTree.node 5
            (CTree.node 2
              (CTree.node 1
                (CTree.leaf (Node.win 168188 67329 464491970713823417468062720 9671406566276076373278729))
                (CTree.leaf (Node.win 172284 67329 503177741056679626914532352 9671406566276076373278729)))
              (CTree.node 1
                (CTree.leaf (Node.win 180476 67329 541869122668498757885234176 9671406566276076373278729))
                (CTree.node 1
                  (CTree.leaf (Node.win 164092 67329 580548845938063304419314688 9671406566276076373278729))
                  (CTree.leaf (Node.branch 17 [(1, 59), (2, 60), (3, 61), (4, 62), (5, 63), (6, 64), (7, 65), (9, 66), (10, 67), (11, 68), (12, 69), (13, 70), (14, 71), (15, 72), (16, 14)])))))
            (CTree.node 2
              (CTree.node 1
                (CTree.leaf (Node.win 33150 198273 302231454904773118135360 8462480747787931220967433))
                (CTree.leaf (Node.win 33150 200321 302231454904773118135360 8462481002241310167400457)))
              (CTree.node 1
                (CTree.leaf (Node.win 33070 218833 302231454904757308787776 8469568912575971031253001))
                (CTree.node 1
                  (CTree.leaf (Node.win 33150 206465 302231454904773118135360 8462739006708562782060553))
                  (CTree.leaf (Node.win 33086 214721 302231454904757313997888 8469564303141752402870281)))))))))
    (CTree.node 39
      (CTree.node 19
        (CTree.node 9
          (CTree.node 4
            (CTree.node 2
              (CTree.node 1
                (CTree.leaf (Node.win 637 67970 70368950881289 8462480989505357745226080))
                (CTree.leaf (Node.win 126 100225 1280445504 8726933277583721556344841)))
              (CTree.node 1
                (CTree.leaf (Node.win 124 68483 2354187264 8462480989539442605687145))
                (CTree.leaf (Node.win 124 68483 3427929088 8462480989539442605687145))))
            (CTree.node 2
              (CTree.node 1
                (CTree.leaf (Node.win 124 68483 4501670912 8462480989539442605687145))
                (CTree.leaf (Node.win 124 68483 5575412736 8462480989539442605687145)))
              (CTree.node 1
                (CTree.leaf (Node.win 152277 100650 7088161481283285823497 9973638119908181763326304))
                (CTree.node 1
                  (CTree.leaf (Node.win 382 231041 1108308266048 8726933277584030793990153))
                  (CTree.leaf (Node.win 638 99713 35194242468928 8726933277231877835456522))))))
          (CTree.node 5
            (CTree.node 2
              (CTree.node 1
                (CTree.leaf (Node.win 1148 68483 2251810757807104 8462480989539442605687145))
                (CTree.leaf (Node.win 2172 100225 72057606055791616 8726933277583721556344841)))
              (CTree.node 1
                (CTree.leaf (Node.win 4220 68483 3458764526912146432 8462480989539442605687145))
                (CTree.node 1
                  (CTree.leaf (Node.win 8316 68483 147573952603841760256 8462480989539442605687145))
                  (CTree.leaf (Node.win 16508 68483 5902958103602295606272 8462480989539442605687145)))))
            (CTree.node 2
              (CTree.node 1
                (CTree.leaf (Node.win 131709 67970 70387204492297 8462480989505357745226080))
                (CTree.leaf (Node.branch 6 [(0, 79), (1, 80), (2, 81), (3, 82), (4, 83), (5, 84), (7, 85), (8, 86), (9, 87), (10, 88), (11, 89), (12, 90), (13, 91), (14, 92), (17, 93)])))
              (CTree.node 1
                (CTree.leaf (Node.win 33150 198273 302231454904773118135360 8462480755669230568865801))
                (CTree.node 1
                  (CTree.leaf (Node.win 33150 198273 302231454904773118135360 8462480756795130475708425))
                  (CTree.leaf (Node.branch 10 [(0, 53), (3, 54), (4, 55), (5, 56), (6, 57), (7, 58), (8, 73), (9, 74), (11, 75), (12, 76), (13, 77), (14, 78), (15, 94), (16, 95), (17, 96)])))))))
        (CTree.node 10
          (CTree.node 5
            (CTree.node 2
              (CTree.node 1
                (CTree.leaf (Node.win 135861 100682 4611756971527254025 9973638119908197366169952))
                (CTree.leaf (Node.win 37238 198281 302236066590791545401408 8462480741032531780141065)))
              (CTree.node 1
                (CTree.leaf (Node.win 41262 214737 302415922345494404566080 8469564291882753349124105))
                (CTree.node 1
                  (CTree.leaf (Node.win 41262 218833 302415922345494404566080 8469568912575971031253001))
                  (CTree.leaf (Node.win 152277 108842 7088161481283285823497 9973822587348918859104608)))))
            (CTree.node 2
              (CTree.node 1
                (CTree.leaf (Node.branch 6 [(0, 79), (1, 80), (2, 81), (3, 82), (4, 83), (5, 84), (7, 102), (8, 86), (9, 87), (10, 88), (11, 89), (12, 90), (13, 91), (14, 92), (17, 93)]))
                (CTree.leaf (Node.branch 10 [(0, 53), (3, 99), (4, 100), (5, 56), (6, 57), (7, 58), (8, 73), (9, 74), (11, 75), (12, 101), (13, 77), (14, 78), (15, 103), (16, 95), (17, 96)])))
              (CTree.node 1
                (CTree.leaf (Node.win 168693 67850 264457134797687731793929 9671406665004523966431584))
                (CTree.node 1
                  (CTree.leaf (Node.win 524 68995 70368744475648 8462480990630158140440938))
                  (CTree.leaf (Node.win 1036 68483 2251799814016000 8462480989539442605687145))))))
          (CTree.node 5
            (CTree.node 2
              (CTree.node 1
                (CTree.leaf (Node.win 168693 67850 264457134797687731793929 9671406665004523966529888))
                (CTree.leaf (Node.win 4108 68483 3458764513820937216 8462480989539442605687145)))
              (CTree.node 1
                (CTree.leaf (Node.win 135861 117066 4611756971527254025 9980721669632501834252640))
                (CTree.node 1
                  (CTree.leaf (Node.win 135861 100618 4611756971527254025 9973638119908181260337504))
                  (CTree.leaf (Node.win 168693 67850 264457134797687731793929 9671406665004523966693728)))))
            (CTree.node 2
              (CTree.node 1
                (CTree.leaf (Node.win 131597 67970 70368744737801 8462480989505357745226080))
                (CTree.leaf (Node.branch 3 [(0, 50), (1, 51), (2, 52), (5, 97), (6, 98), (7, 104), (8, 105), (9, 106), (10, 107), (11, 108), (12, 109), (14, 110), (15, 111), (16, 112), (17, 113)])))
              (CTree.node 1
                (CTree.leaf (Node.win 8716 68995 332041463695516535808 8462480990630158140440938))
                (CTree.node 1
                  (CTree.leaf (Node.win 9228 68483 368937133274005146624 8462480989539442605687145))
                  (CTree.leaf (Node.win 12300 68483 446180622282850208768 8462480989539442605687145))))))))
      (CTree.node 20
        (CTree.node 10
          (CTree.node 5
            (CTree.node 2
              (CTree.node 1
                (CTree.leaf (Node.win 135861 108810 4611756971527254025 9974191522230392546820448))
                (CTree.leaf (Node.win 139789 67970 627189368874869361673 8462480989505357745226080)))
              (CTree.node 1
                (CTree.leaf (Node.branch 13 [(0, 47), (1, 19), (2, 48), (3, 49), (6, 22), (7, 114), (8, 24), (9, 115), (10, 116), (11, 27), (12, 117), (14, 29), (15, 118), (16, 31), (17, 119)]))
                (CTree.node 1
                  (CTree.leaf (Node.win 185045 76074 271540684521992007725065 9671591132445261598982496))
                  (CTree.leaf (Node.win 131645 67970 70369319980041 8462480989505357745226080)))))
            (CTree.node 2
              (CTree.node 1
                (CTree.leaf (Node.branch 5 [(0, 35), (1, 36), (2, 37), (3, 38), (4, 39), (8, 40), (9, 41), (10, 42), (11, 43), (12, 44), (13, 45), (14, 46), (15, 120), (16, 121), (17, 122)]))
                (CTree.leaf (Node.win 164605 67842 264452523111669304527881 9671406845148509060989280)))
              (CTree.node 1
                (CTree.leaf (Node.win 165117 68354 264452525293100374035466 9671406881212490452042080))
                (CTree.node 1
                  (CTree.leaf (Node.win 164605 68866 264452523111669304527881 9671406918332003005759840))
                  (CTree.leaf (Node.win 139949 121170 184467511690190556169 9980726605577693446537568))))))
          (CTree.node 5
            (CTree.node 2
              (CTree.node 1
                (CTree.leaf (Node.win 525 109042 70368744180745 8727081302671445980086624))
                (CTree.leaf (Node.win 12 109555 68608 8727081302705530840547689)))
              (CTree.node 1
                (CTree.leaf (Node.win 131757 125266 70953094777865 9980869603873061714526560))
                (CTree.node 1
                  (CTree.leaf (Node.win 131725 108914 70952859962377 9973786054148757438595424))
                  (CTree.leaf (Node.win 524 110067 70368744475648 8727081303796246375301482)))))
            (CTree.node 2
              (CTree.node 1
                (CTree.leaf (Node.win 1036 109555 2251799814016000 8727081302705530840547689))
                (CTree.leaf (Node.win 4108 109555 3458764513820937216 8727081302705530840547689)))
              (CTree.node 1
                (CTree.leaf (Node.win 164493 76146 264452523111652992191497 9671554599245101218660704))
                (CTree.node 1
                  (CTree.leaf (Node.win 131597 109042 70368744737801 8727081302671445980086624))
                  (CTree.leaf (Node.branch 3 [(0, 128), (1, 51), (2, 129), (5, 130), (6, 98), (7, 131), (8, 105), (9, 132), (10, 133), (11, 108), (12, 134), (14, 110), (15, 135), (16, 112), (17, 136)])))))))
        (CTree.node 10
          (CTree.node 5
            (CTree.node 2
              (CTree.node 1
                (CTree.leaf (Node.win 131773 117058 70953099987977 9980722065949269042397536))
                (CTree.leaf (Node.win 131773 100610 70953099987977 9973638552253745487413600)))
              (CTree.node 1
                (CTree.leaf (Node.win 164605 67842 264452523111669304527881 9671407133378885212701024))
                (CTree.node 1
                  (CTree.leaf (Node.win 33533 198914 264452523111085188975625 319156416990752750956446048))
                  (CTree.leaf (Node.win 54101 75946 309319616384365053882377 8462665312829566970397024)))))
            (CTree.node 2
              (CTree.node 1
                (CTree.leaf (Node.win 33020 199427 264452523040785164274688 9671407169441767092126057))
                (CTree.leaf (Node.win 33020 199427 264452523040819524013056 9671407169441767092126057)))
              (CTree.node 1
                (CTree.leaf (Node.win 33020 199427 264452523040853883751424 9671407169441767092126057))
                (CTree.node 1
                  (CTree.leaf (Node.win 33020 199427 264452523040888243489792 9671407169441767092126057))
                  (CTree.leaf (Node.win 33020 199427 264452523040922603228160 9671407169441767092126057))))))
          (CTree.node 5
            (CTree.node 2
              (CTree.node 1
                (CTree.leaf (Node.win 33532 199939 264452523111394426620928 9671407170532482626879850))
                (CTree.leaf (Node.win 34044 199427 264452525292859855866880 9671407169441767092126057)))
              (CTree.node 1
                (CTree.leaf (Node.win 54103 75944 309319616349180681793609 8462665312829910567780352))
                (CTree.node 1
                  (CTree.leaf (Node.win 37116 199427 264455981805642582199296 9671407169441767092126057))
                  (CTree.leaf (Node.win 41212 199427 264600096993752797809664 9671407169441767092126057)))))
            (CTree.node 2
              (CTree.node 1
                (CTree.leaf (Node.win 49404 199427 270355481144784537652224 9671407169441767092126057))
                (CTree.leaf (Node.win 33020 199427 264452523041231840873472 9671407169441767092126057)))
              (CTree.node 1
                (CTree.leaf (Node.win 33663 65664 302231454938857978596425 8462480737302953978757120))
                (CTree.node 1
                  (CTree.leaf (Node.branch 7 [(0, 141), (1, 142), (2, 143), (3, 144), (4, 145), (5, 146), (6, 147), (9, 148), (10, 149), (11, 150), (12, 151), (13, 152), (14, 153), (15, 154), (16, 155)]))
                  (CTree.leaf (Node.branch 11 [(0, 15), (1, 16), (4, 17), (5, 33), (6, 34), (7, 123), (8, 124), (9, 125), (10, 126), (12, 127), (13, 137), (14, 138), (15, 139), (16, 140), (17, 156)]))))))))))

set_option maxHeartbeats 4000000 in
private lemma proofDAG_ok : checkDAG baseN 18 2 16 proofDAG 7 [] 157 = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_29513

theorem PEqualNP.Outside.L_lib_29513 : (let N : List (List ℕ) := [[9, 10], [2, 11], [3, 12], [4, 13], [5, 14], [6, 7], [15, 16], [8, 17], [0, 1], [1, 2, 10], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [7, 8, 16], [7, 8], [0, 8]]
∀ M : List (List ℕ), M.length = 18 →
  (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 16 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_29513.checkDAG_sound (by omega) (by omega) hM 7 [] 157 (by simp) PEqualNP.Outside.L_lib_29513.proofDAG_ok
