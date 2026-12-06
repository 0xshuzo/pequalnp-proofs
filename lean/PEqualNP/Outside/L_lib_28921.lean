import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28921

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

private def baseN : List (List ℕ) := [[2, 4], [3, 5], [3, 6], [0, 8], [1, 2], [2, 3], [3, 7], [0, 3], [0, 9], [0, 2]]

private def dagChunk0 : CTree :=
  CTree.node 64 (CTree.node 32 (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 778 197 45079977001056 7516198914)) (CTree.leaf (Node.win 778 197 115448721178720 7516198914))) (CTree.node 1 (CTree.leaf (Node.win 794 197 150633094316128 7516198914)) (CTree.leaf (Node.win 810 197 185817566019680 7516198914)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 39 840 67109026 221005058670592)) (CTree.leaf (Node.win 38 840 67110048 221005058670592))) (CTree.node 1 (CTree.leaf (Node.win 54 840 68161696 221005058670592)) (CTree.leaf (Node.win 38 840 67114144 221005058670592))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 167 840 67116194 221005058670592)) (CTree.leaf (Node.win 10 197 32864 7516198914))) (CTree.node 1 (CTree.leaf (Node.win 14 209 68704 7516192772)) (CTree.leaf (Node.win 806 89 80264415944864 3224371204)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 14 241 68704 7521435652)) (CTree.leaf (Node.win 34 77 33554592 3221228546))) (CTree.node 1 (CTree.leaf (Node.win 14 241 68704 7655653380)) (CTree.leaf (Node.win 14 241 68704 7722762244)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 14 241 68704 7756316676)) (CTree.leaf (Node.win 14 497 68704 7789871108))) (CTree.node 1 (CTree.leaf (Node.win 14 753 68704 7823425540)) (CTree.leaf (Node.branch 5 [(0, 12), (1, 13), (4, 14), (6, 15), (7, 16), (8, 17), (9, 18)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 14 209 68704 7522484228)) (CTree.leaf (Node.win 14 209 68704 7523532804))) (CTree.node 1 (CTree.leaf (Node.win 14 465 68704 7524581380)) (CTree.leaf (Node.win 14 721 68704 7525629956))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 4 [(0, 10), (3, 11), (5, 19), (6, 20), (7, 21), (8, 22), (9, 23)])) (CTree.leaf (Node.win 26 197 1179744 7516198914))) (CTree.node 1 (CTree.leaf (Node.win 42 197 100827232 7516198914)) (CTree.leaf (Node.win 295 72 67117218 3221422080)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 295 200 67117218 106300669952)) (CTree.leaf (Node.win 295 584 67117218 211109454053376))) (CTree.node 1 (CTree.leaf (Node.branch 3 [(1, 9), (2, 24), (4, 25), (5, 26), (6, 27), (7, 28), (9, 29)])) (CTree.leaf (Node.win 266 197 1099511890016 7516198914))))))) (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 270 209 2199023520864 7516192772)) (CTree.leaf (Node.win 550 89 70368811295904 3224371204))) (CTree.node 1 (CTree.leaf (Node.win 19 332 1048580 2202244746240)) (CTree.leaf (Node.win 518 121 70368744186944 3327131652)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 18 77 1048704 3221228546)) (CTree.leaf (Node.win 270 241 2199023520864 7521435652))) (CTree.node 1 (CTree.leaf (Node.win 270 241 2199023520864 7655653380)) (CTree.leaf (Node.win 270 241 2199023520864 7722762244))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 270 241 2199023520864 7756316676)) (CTree.leaf (Node.win 551 72 67118242 3221422080))) (CTree.node 1 (CTree.leaf (Node.win 551 200 67118242 106300669952)) (CTree.leaf (Node.win 526 497 70368744475744 7789871108)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 3 [(1, 9), (2, 17), (4, 25), (5, 26), (6, 41), (7, 42), (9, 43)])) (CTree.leaf (Node.win 270 753 2199023520864 7823425540))) (CTree.node 1 (CTree.leaf (Node.branch 5 [(0, 37), (1, 13), (4, 38), (6, 39), (7, 40), (8, 44), (9, 45)])) (CTree.leaf (Node.win 147 332 1048804 2202244746240)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 774 121 72567767442688 3327131652)) (CTree.leaf (Node.win 531 332 1048868 2202244746240))) (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 34), (2, 35), (4, 36), (6, 46), (7, 47), (8, 48), (9, 49)])) (CTree.leaf (Node.win 270 209 2199023520864 7522484228)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 270 209 2199023520864 7523532804)) (CTree.leaf (Node.win 550 345 70368811295904 3229614084))) (CTree.node 1 (CTree.leaf (Node.win 270 721 2199023520864 7525629956)) (CTree.leaf (Node.branch 4 [(0, 32), (3, 33), (5, 50), (6, 51), (7, 52), (8, 53), (9, 54)]))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 266 197 3298535145568 7516198914)) (CTree.leaf (Node.win 282 197 4398047821920 7516198914))) (CTree.node 1 (CTree.leaf (Node.win 298 197 5497659064416 7516198914)) (CTree.leaf (Node.win 551 328 67118242 6600291254272)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 551 456 67118242 7802882097152)) (CTree.leaf (Node.branch 8 [(1, 31), (2, 55), (3, 56), (4, 57), (5, 58), (6, 59), (7, 60)]))) (CTree.node 1 (CTree.leaf (Node.branch 2 [(0, 4), (1, 5), (4, 6), (5, 7), (7, 8), (8, 30), (9, 61)])) (CTree.leaf (Node.win 51 844 1048740 80267570318336)))))))) (CTree.node 32 (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 50 77 135266464 3221228546)) (CTree.leaf (Node.win 906 69 256220569272416 6146))) (CTree.node 1 (CTree.leaf (Node.win 19 844 1048580 80267570318336)) (CTree.leaf (Node.win 7 968 66 256292509974528)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 6 968 1088 256292509974528)) (CTree.leaf (Node.win 22 968 1052736 256292509974528))) (CTree.node 1 (CTree.leaf (Node.win 38 968 67114048 256292509974528)) (CTree.leaf (Node.win 782 209 80264349092928 7516192772))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 134 89 34359745600 3224371204)) (CTree.leaf (Node.win 782 241 80264349092928 7722762244))) (CTree.node 1 (CTree.leaf (Node.win 782 209 80264349092928 7522484228)) (CTree.leaf (Node.win 782 209 80264349092928 7523532804)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 134 345 34359745600 3229614084)) (CTree.leaf (Node.win 134 601 34359745600 3230662660))) (CTree.node 1 (CTree.leaf (Node.branch 4 [(0, 71), (3, 72), (5, 73), (6, 74), (7, 75), (8, 76), (9, 77)])) (CTree.leaf (Node.win 14 209 68672 7516192772)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 774 89 80264348835904 3224371204)) (CTree.leaf (Node.win 14 241 68672 7722762244))) (CTree.node 1 (CTree.leaf (Node.win 14 209 68672 7522484228)) (CTree.leaf (Node.win 14 209 68672 7523532804)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 14 465 68672 7524581380)) (CTree.leaf (Node.win 14 721 68672 7525629956))) (CTree.node 1 (CTree.leaf (Node.branch 4 [(0, 79), (3, 80), (5, 81), (6, 82), (7, 83), (8, 84), (9, 85)])) (CTree.leaf (Node.win 263 104 8258 3322052608))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 263 72 8258 3221422080)) (CTree.leaf (Node.win 263 200 8258 106300669952))) (CTree.node 1 (CTree.leaf (Node.win 263 712 8258 246396905357312)) (CTree.leaf (Node.branch 3 [(1, 9), (2, 86), (4, 25), (5, 87), (6, 88), (7, 89), (9, 90)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 518 89 70368744186944 3224371204)) (CTree.leaf (Node.win 518 345 70368744186944 3229614084))) (CTree.node 1 (CTree.leaf (Node.win 270 721 1099511893056 7525629956)) (CTree.leaf (Node.win 270 721 2199023520832 7525629956))))))) (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 270 721 3298535148608 7525629956)) (CTree.leaf (Node.win 302 721 5497625513024 7525629956))) (CTree.node 1 (CTree.leaf (Node.win 519 328 9282 6600291254272)) (CTree.leaf (Node.win 519 456 9282 7802882097152)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 8 [(1, 94), (2, 95), (3, 96), (4, 57), (5, 97), (6, 98), (7, 99)])) (CTree.leaf (Node.branch 4 [(0, 71), (3, 92), (5, 73), (6, 74), (7, 75), (8, 93), (9, 100)]))) (CTree.node 1 (CTree.leaf (Node.branch 2 [(0, 67), (1, 68), (4, 69), (5, 70), (7, 78), (8, 91), (9, 101)])) (CTree.leaf (Node.win 39 968 67109026 256292509974528))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 38 968 67110048 256292509974528)) (CTree.leaf (Node.win 54 968 68161696 256292509974528))) (CTree.node 1 (CTree.leaf (Node.win 38 968 67114144 256292509974528)) (CTree.leaf (Node.win 782 209 80264349092960 7516192772)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 166 89 34426854560 3224371204)) (CTree.leaf (Node.win 782 241 80264349092960 7722762244))) (CTree.node 1 (CTree.leaf (Node.win 782 209 80264349092960 7522484228)) (CTree.leaf (Node.win 782 209 80264349092960 7523532804)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 166 345 34426854560 3229614084)) (CTree.leaf (Node.win 166 601 34426854560 3230662660))) (CTree.node 1 (CTree.leaf (Node.branch 4 [(0, 107), (3, 108), (5, 109), (6, 110), (7, 111), (8, 112), (9, 113)])) (CTree.leaf (Node.branch 4 [(0, 10), (3, 11), (5, 15), (6, 20), (7, 21), (8, 22), (9, 23)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 295 712 67117218 246396905357312)) (CTree.leaf (Node.branch 3 [(1, 9), (2, 115), (4, 25), (5, 26), (6, 27), (7, 28), (9, 116)]))) (CTree.node 1 (CTree.leaf (Node.win 302 721 5497625513056 7525629956)) (CTree.leaf (Node.branch 8 [(1, 31), (2, 54), (3, 56), (4, 57), (5, 118), (6, 59), (7, 60)]))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 4 [(0, 107), (3, 33), (5, 109), (6, 110), (7, 111), (8, 53), (9, 119)])) (CTree.leaf (Node.branch 2 [(0, 103), (1, 104), (4, 105), (5, 106), (7, 114), (8, 117), (9, 120)]))) (CTree.node 1 (CTree.leaf (Node.win 147 844 1048804 80267570318336)) (CTree.leaf (Node.win 898 77 256220569010432 3221228546)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 642 77 246324964360480 3221228546)) (CTree.leaf (Node.branch 1 [(0, 66), (2, 102), (4, 36), (6, 121), (7, 122), (8, 123), (9, 124)]))) (CTree.node 1 (CTree.leaf (Node.win 27 68 1048676 2147489792)) (CTree.leaf (Node.win 906 84 256220569272416 4297070592))))))))

private def dagChunk1 : CTree :=
  CTree.node 12 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 15 96 3170 5570035712)) (CTree.node 1 (CTree.leaf (Node.win 27 836 1048676 80272938768384)) (CTree.leaf (Node.win 27 580 1048676 70378407860224)))) (CTree.node 1 (CTree.leaf (Node.branch 6 [(0, 65), (1, 125), (2, 126), (4, 127), (5, 128), (8, 129), (9, 130)])) (CTree.node 1 (CTree.leaf (Node.win 179 844 235929764 80267570318336)) (CTree.leaf (Node.win 930 77 256220837445792 3221228546))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 674 77 246325266350240 3221228546)) (CTree.node 1 (CTree.leaf (Node.branch 5 [(0, 63), (1, 13), (4, 64), (6, 131), (7, 132), (8, 133), (9, 134)])) (CTree.leaf (Node.win 778 197 291370581622880 7516198914)))) (CTree.node 1 (CTree.leaf (Node.branch 9 [(1, 0), (3, 1), (4, 2), (5, 3), (6, 62), (7, 135), (8, 136)])) (CTree.node 1 (CTree.leaf (Node.win 27 196 1048676 76235675648)) (CTree.leaf (Node.win 11 212 97 144957249536)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 11 212 99 144957249536)) (CTree.node 1 (CTree.leaf (Node.win 43 212 100663397 144957249536)) (CTree.leaf (Node.win 782 193 80264349092960 7516192774)))) (CTree.node 1 (CTree.leaf (Node.win 782 193 80264349092960 7516192775)) (CTree.node 1 (CTree.leaf (Node.win 267 212 104 144957249536)) (CTree.leaf (Node.win 523 212 105 144957249536))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 0 [(1, 139), (3, 140), (5, 141), (6, 142), (7, 143), (8, 144), (9, 145)])) (CTree.node 1 (CTree.leaf (Node.win 27 228 1048676 179381999616)) (CTree.leaf (Node.win 15 192 3170 213674622976)))) (CTree.node 1 (CTree.leaf (Node.win 27 964 1048676 80546742933504)) (CTree.node 1 (CTree.leaf (Node.win 27 708 1048676 70685498021888)) (CTree.leaf (Node.branch 7 [(1, 137), (2, 138), (4, 146), (5, 147), (6, 148), (8, 149), (9, 150)]))))))

private def proofDAG : CTree :=
  CTree.node 128 (dagChunk0) (dagChunk1)

set_option maxHeartbeats 800000 in
private lemma proofDAG_ok : checkDAG baseN 10 1 6 proofDAG 10 [] 151 = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_28921

theorem PEqualNP.Outside.L_lib_28921 :
    let N : List (List ℕ) := [[2, 4], [3, 5], [3, 6], [0, 8], [1, 2], [2, 3], [3, 7], [0, 3], [0, 9], [0, 2]]
    ∀ M : List (List ℕ), M.length = 10 →
      (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 6 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
    := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_28921.checkDAG_sound (by omega) (by omega) hM 10 [] 151 (by simp) PEqualNP.Outside.L_lib_28921.proofDAG_ok
