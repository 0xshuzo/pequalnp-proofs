import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28770

private inductive Node where
  | win (maskA maskB packP packQ : ℕ)
  | branch (v : ℕ) (children : List (ℕ × ℕ))

private inductive CTree where
  | leaf (val : Node)
  | node (sz : ℕ) (l r : CTree)

private def CTree.get : CTree → ℕ → Node
  | CTree.leaf v, _ => v
  | CTree.node sz l r, i => if i < sz then l.get i else r.get (i - sz)

private def nextOf (pack u : ℕ) : ℕ := (pack >>> (4 * u)) &&& 15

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
        decide (v < n) &&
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
    (hN2 : ∀ v < n, (N.getD v []).length ≤ 2)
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
      obtain ⟨hv_lt, hall⟩ := hchk
      have hcardN : (N.getD v []).toFinset.card ≤ 2 := le_trans (List.toFinset_card_le _) (hN2 v hv_lt)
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

private def baseN : List (List ℕ) := [[2, 6], [0, 5], [3, 9], [4, 10], [0, 1], [0, 7], [2, 8], [0, 2], [2, 3], [3, 4], [1, 4]]

private def dagChunk0 : CTree :=
  CTree.node 64 (CTree.node 32 (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 34 157 1048656 17154)) (CTree.leaf (Node.win 62 449 2179920 134217734))) (CTree.node 1 (CTree.leaf (Node.win 566 1481 274880072016 13019160582)) (CTree.leaf (Node.win 323 1164 4429185030 2199560168192)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 323 1164 4429185030 3299071795968)) (CTree.leaf (Node.win 323 1196 4429185030 5498097148672))) (CTree.node 1 (CTree.leaf (Node.win 566 1481 274880072016 6610088927238)) (CTree.leaf (Node.win 323 1164 4429185030 7697118307072))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 566 1481 274880072016 8809112182790)) (CTree.leaf (Node.win 323 1676 4429185030 10102299992832))) (CTree.node 1 (CTree.leaf (Node.branch 10 [(0, 2), (2, 3), (3, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9)])) (CTree.leaf (Node.win 1070 465 1099513766736 17314086918)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 30 481 82720 21609054214)) (CTree.leaf (Node.win 26 481 81968 21609054214))) (CTree.node 1 (CTree.leaf (Node.win 18 481 65600 21609054214)) (CTree.leaf (Node.win 1354 661 1112530788448 274877909250)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 355 1164 21609054214 2199560168192)) (CTree.leaf (Node.win 355 1164 21609054214 3299071795968))) (CTree.node 1 (CTree.leaf (Node.win 566 457 274880072016 13019119622)) (CTree.leaf (Node.win 331 660 13019123718 275414911232)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 355 156 21609054214 537084672)) (CTree.leaf (Node.win 331 692 13019123718 275417204992))) (CTree.node 1 (CTree.leaf (Node.win 3 220 1 570835712)) (CTree.leaf (Node.win 11 724 4099 275448727808))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 19 1196 4 5498097148672)) (CTree.leaf (Node.win 35 220 5 570835712))) (CTree.node 1 (CTree.leaf (Node.win 46 129 2102096 7)) (CTree.leaf (Node.win 267 724 12884905992 275448727808)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 531 1196 274877906953 5498097148672)) (CTree.leaf (Node.win 1027 220 1099511627786 570835712))) (CTree.node 1 (CTree.leaf (Node.branch 0 [(1, 22), (3, 23), (4, 24), (5, 25), (7, 26), (8, 27), (9, 28), (10, 29)])) (CTree.leaf (Node.win 331 660 13019123718 275415238912))))))) (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 67 412 6 9127346944)) (CTree.leaf (Node.win 67 412 16777222 9127346944))) (CTree.node 1 (CTree.leaf (Node.win 75 916 50335750 284005239040)) (CTree.leaf (Node.win 83 1196 67108870 5498097148672)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 99 412 83886086 9127346944)) (CTree.leaf (Node.win 46 193 2102096 117440518))) (CTree.node 1 (CTree.leaf (Node.win 595 1196 275028901894 5498097148672)) (CTree.leaf (Node.win 1091 412 1099679399942 9127346944))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 6 [(0, 32), (1, 33), (3, 34), (4, 35), (5, 36), (7, 37), (9, 38), (10, 39)])) (CTree.leaf (Node.win 331 660 13019123718 275415369984))) (CTree.node 1 (CTree.leaf (Node.win 331 1684 13019123718 4673461946624)) (CTree.leaf (Node.branch 4 [(2, 19), (3, 20), (5, 21), (6, 30), (7, 31), (8, 40), (9, 41), (10, 42)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 355 140 21609054214 536879872)) (CTree.leaf (Node.win 363 660 13019140102 275414911232))) (CTree.node 1 (CTree.leaf (Node.win 1355 692 1112530788358 275417204992)) (CTree.leaf (Node.win 43 724 20483 275448727808)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 19 172 4 538989312)) (CTree.leaf (Node.win 62 129 2179920 7))) (CTree.node 1 (CTree.leaf (Node.win 299 724 12884922376 275448727808)) (CTree.leaf (Node.win 531 172 274877906953 538989312)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 0 [(1, 22), (3, 47), (4, 48), (5, 25), (7, 49), (8, 50), (9, 51), (10, 29)])) (CTree.leaf (Node.win 363 660 13019140102 275415238912))) (CTree.node 1 (CTree.leaf (Node.win 107 916 50352134 284005239040)) (CTree.leaf (Node.win 83 172 67108870 538989312))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 62 193 2179920 117440518)) (CTree.leaf (Node.win 595 172 275028901894 538989312))) (CTree.node 1 (CTree.leaf (Node.branch 6 [(0, 32), (1, 33), (3, 54), (4, 55), (5, 36), (7, 56), (9, 57), (10, 39)])) (CTree.leaf (Node.win 363 660 13019140102 275415369984)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 363 1684 13019140102 4673461946624)) (CTree.leaf (Node.branch 4 [(2, 45), (3, 20), (5, 46), (6, 52), (7, 53), (8, 58), (9, 59), (10, 60)]))) (CTree.node 1 (CTree.leaf (Node.win 566 457 274880072016 13019144198)) (CTree.leaf (Node.win 355 140 21609054214 536900352)))))))) (CTree.node 32 (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 566 457 274880072016 13019152390)) (CTree.leaf (Node.win 355 652 21609054214 206695338752))) (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 18), (1, 43), (2, 44), (5, 61), (6, 62), (7, 63), (8, 64), (9, 65)])) (CTree.leaf (Node.win 355 1164 21609054214 7697118307072)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 355 1676 21609054214 10102299992832)) (CTree.leaf (Node.branch 10 [(0, 2), (2, 16), (3, 17), (5, 66), (6, 6), (7, 67), (8, 8), (9, 68)]))) (CTree.node 1 (CTree.leaf (Node.win 1290 661 1112396570752 274877909250)) (CTree.leaf (Node.win 538 481 206158512272 21609054214))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1026 157 1099511627936 17154)) (CTree.leaf (Node.branch 1 [(2, 12), (3, 13), (4, 14), (6, 15), (7, 69), (8, 70), (9, 71), (10, 72)]))) (CTree.node 1 (CTree.leaf (Node.win 62 449 2179920 25904021510)) (CTree.leaf (Node.win 62 449 2179920 30198988806)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1070 977 1099513766736 313666830342)) (CTree.leaf (Node.win 46 1489 2102096 4441130401798))) (CTree.node 1 (CTree.leaf (Node.win 1347 140 1142595518470 536879872)) (CTree.leaf (Node.win 1347 172 1142595518470 538989312)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1347 140 1142595518470 536900352)) (CTree.leaf (Node.win 1347 652 1142595518470 206695338752))) (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 18), (1, 77), (2, 78), (5, 79), (6, 62), (7, 80), (8, 64), (9, 81)])) (CTree.leaf (Node.branch 8 [(0, 1), (1, 10), (4, 11), (5, 73), (6, 74), (7, 75), (9, 76), (10, 82)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1066 661 1099514814544 274877909250)) (CTree.leaf (Node.win 50 1165 4259920 41730))) (CTree.node 1 (CTree.leaf (Node.win 50 1165 4259920 2199023297282)) (CTree.leaf (Node.win 50 1165 4259920 3298534925058))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 534 1513 274877974816 5510577299462)) (CTree.leaf (Node.win 1034 661 1099511668784 274877909250))) (CTree.node 1 (CTree.leaf (Node.win 18 1197 65600 5497558180610)) (CTree.leaf (Node.win 50 645 4259920 2306)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 50 133 4259920 2)) (CTree.leaf (Node.win 50 141 4259920 770))) (CTree.node 1 (CTree.leaf (Node.win 323 1196 134217734 5498102391552)) (CTree.leaf (Node.win 323 1196 4429185030 5498102391552))))))) (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 339 1196 17314086918 5498102391552)) (CTree.leaf (Node.win 331 692 13019123718 275419302144))) (CTree.node 1 (CTree.leaf (Node.win 19 1196 4 5498102391552)) (CTree.leaf (Node.win 50 129 4259920 7)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 515 220 68719476745 570835712)) (CTree.leaf (Node.branch 0 [(1, 22), (3, 23), (4, 98), (5, 25), (7, 99), (8, 27), (9, 100), (10, 29)]))) (CTree.node 1 (CTree.leaf (Node.win 83 1196 67108870 5498102391552)) (CTree.leaf (Node.win 50 193 4259920 117440518))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 579 412 68870471686 9127346944)) (CTree.leaf (Node.branch 6 [(0, 32), (1, 33), (3, 34), (4, 102), (5, 36), (7, 103), (9, 104), (10, 39)]))) (CTree.node 1 (CTree.leaf (Node.branch 4 [(2, 19), (3, 20), (5, 97), (6, 101), (7, 31), (8, 105), (9, 41), (10, 42)])) (CTree.leaf (Node.win 323 1196 25904021510 5498102391552)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 50 449 4259920 30198988806)) (CTree.leaf (Node.win 835 1196 107508400134 5498102391552))) (CTree.node 1 (CTree.leaf (Node.win 1347 156 1142595518470 537084672)) (CTree.leaf (Node.branch 4 [(2, 19), (3, 110), (5, 97), (6, 101), (7, 31), (8, 105), (9, 41), (10, 42)])))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 8 [(0, 94), (1, 95), (4, 96), (5, 106), (6, 107), (7, 108), (9, 109), (10, 111)])) (CTree.leaf (Node.win 7 1192 258 5498370826240))) (CTree.node 1 (CTree.leaf (Node.win 7 152 258 1073954816)) (CTree.leaf (Node.win 7 176 258 1078263808)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 7 472 258 14093271040)) (CTree.leaf (Node.win 7 144 258 1074200576))) (CTree.node 1 (CTree.leaf (Node.win 7 408 258 13959184384)) (CTree.leaf (Node.win 7 664 258 207232778240))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 7 1168 258 4399120908288)) (CTree.leaf (Node.branch 4 [(2, 19), (3, 114), (5, 115), (6, 116), (7, 117), (8, 118), (9, 119), (10, 120)]))) (CTree.node 1 (CTree.leaf (Node.win 7 160 258 1349517312)) (CTree.leaf (Node.win 7 1512 258 5512195252224)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 7 1448 258 5512597905408)) (CTree.leaf (Node.win 7 1704 258 5706139869184))) (CTree.node 1 (CTree.leaf (Node.win 7 1184 258 5500249833472)) (CTree.leaf (Node.branch 7 [(1, 112), (3, 113), (4, 121), (5, 122), (6, 123), (8, 124), (9, 125), (10, 126)]))))))))

private def dagChunk1 : CTree :=
  CTree.node 64 (CTree.node 32 (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 50 141 4259920 8962)) (CTree.leaf (Node.win 323 172 134217734 544232192))) (CTree.node 1 (CTree.leaf (Node.win 323 172 4429185030 544232192)) (CTree.leaf (Node.win 339 172 17314086918 544232192)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1355 692 1112530788358 275419302144)) (CTree.leaf (Node.win 19 172 4 544232192))) (CTree.node 1 (CTree.leaf (Node.branch 0 [(1, 22), (3, 47), (4, 133), (5, 25), (7, 99), (8, 50), (9, 100), (10, 29)])) (CTree.leaf (Node.win 83 172 67108870 544232192))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 6 [(0, 32), (1, 33), (3, 54), (4, 135), (5, 36), (7, 103), (9, 104), (10, 39)])) (CTree.leaf (Node.branch 4 [(2, 45), (3, 20), (5, 132), (6, 134), (7, 53), (8, 136), (9, 59), (10, 60)]))) (CTree.node 1 (CTree.leaf (Node.win 323 172 25904021510 544232192)) (CTree.leaf (Node.win 835 172 107508400134 544232192)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1347 172 1142595518470 544232192)) (CTree.leaf (Node.branch 8 [(0, 129), (1, 130), (4, 131), (5, 137), (6, 138), (7, 108), (9, 139), (10, 140)]))) (CTree.node 1 (CTree.leaf (Node.win 50 205 4259920 33579778)) (CTree.leaf (Node.win 50 141 4259920 29442)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 50 397 4259920 8589968130)) (CTree.leaf (Node.win 50 653 4259920 206158467842))) (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 93), (1, 127), (2, 128), (5, 141), (6, 142), (7, 143), (8, 144), (9, 145)])) (CTree.leaf (Node.win 331 148 13019123718 537003008)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 331 180 13019123718 541393920)) (CTree.leaf (Node.win 11 212 4099 570819584))) (CTree.node 1 (CTree.leaf (Node.win 267 212 12884905992 570819584)) (CTree.leaf (Node.branch 0 [(1, 22), (3, 149), (4, 98), (5, 25), (7, 99), (8, 150), (9, 100), (10, 29)]))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 331 148 13019123718 537330688)) (CTree.leaf (Node.win 75 404 50335750 9127330816))) (CTree.node 1 (CTree.leaf (Node.branch 6 [(0, 32), (1, 33), (3, 153), (4, 102), (5, 36), (7, 103), (9, 104), (10, 39)])) (CTree.leaf (Node.win 331 660 13019123718 275415368704)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 331 1172 13019123718 4398584038400)) (CTree.leaf (Node.branch 4 [(2, 147), (3, 20), (5, 148), (6, 151), (7, 152), (8, 154), (9, 155), (10, 156)]))) (CTree.node 1 (CTree.leaf (Node.branch 4 [(2, 147), (3, 110), (5, 148), (6, 151), (7, 152), (8, 154), (9, 155), (10, 156)])) (CTree.leaf (Node.branch 8 [(0, 94), (1, 95), (4, 96), (5, 157), (6, 107), (7, 108), (9, 109), (10, 158)]))))))) (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 23 1192 1026 5498370826240)) (CTree.leaf (Node.win 519 152 68719479042 1073954816))) (CTree.node 1 (CTree.leaf (Node.win 15 176 4866 1078263808)) (CTree.leaf (Node.win 519 472 68719479042 14093271040)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 15 144 4866 1074200576)) (CTree.leaf (Node.win 519 408 68719479042 13959184384))) (CTree.node 1 (CTree.leaf (Node.win 15 656 4866 275952238592)) (CTree.leaf (Node.win 15 1168 4866 4399120908288))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 4 [(2, 147), (3, 161), (5, 162), (6, 163), (7, 164), (8, 165), (9, 166), (10, 167)])) (CTree.leaf (Node.win 15 160 4866 1349517312))) (CTree.node 1 (CTree.leaf (Node.win 23 1512 1026 5512195252224)) (CTree.leaf (Node.win 23 1448 1026 5512597905408)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 23 1704 1026 5706139869184)) (CTree.leaf (Node.win 15 1184 4866 5500249833472))) (CTree.node 1 (CTree.leaf (Node.branch 7 [(1, 159), (3, 160), (4, 168), (5, 169), (6, 170), (8, 171), (9, 172), (10, 173)])) (CTree.leaf (Node.win 363 148 13019140102 537003008)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1355 180 1112530788358 541393920)) (CTree.leaf (Node.win 43 212 20483 570819584))) (CTree.node 1 (CTree.leaf (Node.win 299 212 12884922376 570819584)) (CTree.leaf (Node.branch 0 [(1, 22), (3, 177), (4, 133), (5, 25), (7, 99), (8, 178), (9, 100), (10, 29)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 363 148 13019140102 537330688)) (CTree.leaf (Node.win 107 404 50352134 9127330816))) (CTree.node 1 (CTree.leaf (Node.branch 6 [(0, 32), (1, 33), (3, 181), (4, 135), (5, 36), (7, 103), (9, 104), (10, 39)])) (CTree.leaf (Node.win 363 660 13019140102 275415368704))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 363 1172 13019140102 4398584038400)) (CTree.leaf (Node.branch 4 [(2, 175), (3, 20), (5, 176), (6, 179), (7, 180), (8, 182), (9, 183), (10, 184)]))) (CTree.node 1 (CTree.leaf (Node.branch 8 [(0, 129), (1, 130), (4, 131), (5, 185), (6, 138), (7, 108), (9, 139), (10, 140)])) (CTree.leaf (Node.branch 3 [(0, 93), (1, 174), (2, 128), (5, 186), (6, 142), (7, 143), (8, 144), (9, 145)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 347 164 13019136006 544212224)) (CTree.leaf (Node.win 50 197 4259920 33555970))) (CTree.node 1 (CTree.leaf (Node.win 347 132 13019136006 536872704)) (CTree.leaf (Node.win 50 389 4259920 8589936642)))))))) (CTree.node 32 (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 347 1188 13019136006 5498102352384)) (CTree.leaf (Node.branch 2 [(0, 92), (1, 146), (4, 187), (5, 188), (6, 189), (7, 190), (8, 191), (10, 192)]))) (CTree.node 1 (CTree.leaf (Node.win 347 644 13019136006 137975826688)) (CTree.leaf (Node.win 347 676 13019136006 344141596928)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 50 709 4259920 412350417154)) (CTree.leaf (Node.win 347 644 13019136006 481573210368))) (CTree.node 1 (CTree.leaf (Node.win 50 901 4259920 558345750786)) (CTree.leaf (Node.win 347 1700 13019136006 6185297119488))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 9 [(0, 91), (1, 193), (2, 194), (5, 195), (6, 196), (7, 197), (8, 198), (10, 199)])) (CTree.leaf (Node.win 530 1197 274877972624 5497558180610))) (CTree.node 1 (CTree.leaf (Node.branch 1 [(2, 88), (3, 89), (4, 90), (6, 15), (7, 200), (8, 70), (9, 201), (10, 72)])) (CTree.leaf (Node.win 50 1229 4259920 6597103362818)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 50 1165 4259920 7696581436162)) (CTree.leaf (Node.win 50 1421 4259920 8804682998530))) (CTree.node 1 (CTree.leaf (Node.win 50 1677 4259920 10101763121922)) (CTree.leaf (Node.branch 10 [(0, 85), (2, 86), (3, 87), (5, 202), (6, 203), (7, 204), (8, 205), (9, 206)])))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1386 661 1112537079888 274877909250)) (CTree.leaf (Node.win 1322 661 1112404959312 274877909250))) (CTree.node 1 (CTree.leaf (Node.win 570 133 206167949392 2)) (CTree.leaf (Node.win 562 1165 274887409744 41730)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 562 1165 274887409744 2199023297282)) (CTree.leaf (Node.win 562 1165 274887409744 3298534925058))) (CTree.node 1 (CTree.leaf (Node.win 6 473 288 13019136006)) (CTree.leaf (Node.win 562 141 274887409744 770))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 331 692 13019123718 275422447872)) (CTree.leaf (Node.win 554 129 206167871568 7))) (CTree.node 1 (CTree.leaf (Node.win 515 220 9 570835712)) (CTree.leaf (Node.branch 0 [(1, 22), (3, 23), (4, 98), (5, 25), (7, 217), (8, 27), (9, 218), (10, 29)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 554 193 206167871568 117440518)) (CTree.leaf (Node.win 579 412 150994950 9127346944))) (CTree.node 1 (CTree.leaf (Node.branch 6 [(0, 32), (1, 33), (3, 34), (4, 102), (5, 36), (7, 220), (9, 221), (10, 39)])) (CTree.leaf (Node.branch 4 [(2, 19), (3, 20), (5, 216), (6, 219), (7, 31), (8, 222), (9, 41), (10, 42)]))))))) (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1355 692 1112530788358 275422447872)) (CTree.leaf (Node.win 570 129 206167949392 7))) (CTree.node 1 (CTree.leaf (Node.branch 0 [(1, 22), (3, 47), (4, 133), (5, 25), (7, 225), (8, 50), (9, 218), (10, 29)])) (CTree.leaf (Node.win 570 193 206167949392 117440518)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 6 [(0, 32), (1, 33), (3, 54), (4, 135), (5, 36), (7, 227), (9, 221), (10, 39)])) (CTree.leaf (Node.branch 4 [(2, 45), (3, 20), (5, 224), (6, 226), (7, 53), (8, 228), (9, 59), (10, 60)]))) (CTree.node 1 (CTree.leaf (Node.win 562 205 274887409744 33579778)) (CTree.leaf (Node.win 562 397 274887409744 8589968130))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 215), (1, 223), (2, 44), (5, 229), (6, 230), (7, 63), (8, 231), (9, 65)])) (CTree.leaf (Node.win 546 157 68728914000 17154))) (CTree.node 1 (CTree.leaf (Node.win 866 157 433935351888 17154)) (CTree.leaf (Node.win 802 157 571240087632 17154)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 9 [(0, 232), (1, 233), (2, 194), (5, 195), (6, 234), (7, 197), (8, 235), (10, 199)])) (CTree.leaf (Node.win 570 449 206167949392 30198988806))) (CTree.node 1 (CTree.leaf (Node.win 851 1196 313666830342 5498102391552)) (CTree.leaf (Node.win 554 1489 206167871568 4441130401798)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 215), (1, 239), (2, 78), (5, 140), (6, 230), (7, 80), (8, 231), (9, 81)])) (CTree.leaf (Node.branch 8 [(0, 94), (1, 95), (4, 96), (5, 236), (6, 107), (7, 237), (9, 238), (10, 240)]))) (CTree.node 1 (CTree.leaf (Node.win 1355 660 1112530788358 275414911232)) (CTree.leaf (Node.win 7 176 258 1081409536)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 4 [(2, 242), (3, 114), (5, 243), (6, 116), (7, 117), (8, 118), (9, 119), (10, 120)])) (CTree.leaf (Node.branch 7 [(1, 241), (3, 113), (4, 244), (5, 122), (6, 123), (8, 124), (9, 125), (10, 126)]))) (CTree.node 1 (CTree.leaf (Node.branch 1 [(2, 214), (3, 89), (4, 90), (6, 15), (7, 245), (8, 70), (9, 201), (10, 72)])) (CTree.leaf (Node.win 562 1229 274887409744 6597103362818))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 562 1165 274887409744 7696581436162)) (CTree.leaf (Node.win 562 1421 274887409744 8804682998530))) (CTree.node 1 (CTree.leaf (Node.win 18 1677 65600 10101763121922)) (CTree.leaf (Node.win 323 1676 134217734 10102299992832)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 339 1676 17314086918 10102299992832)) (CTree.leaf (Node.win 323 1676 25904021510 10102299992832))) (CTree.node 1 (CTree.leaf (Node.win 835 156 38788923398 537084672)) (CTree.leaf (Node.win 19 1676 4 10102299992832))))))))

private def dagChunk2 : CTree :=
  CTree.node 30 (CTree.node 15 (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 0 [(1, 22), (3, 23), (4, 255), (5, 25), (7, 217), (8, 27), (9, 218), (10, 29)])) (CTree.node 1 (CTree.leaf (Node.win 83 1676 67108870 10102299992832)) (CTree.leaf (Node.branch 6 [(0, 32), (1, 33), (3, 34), (4, 257), (5, 36), (7, 220), (9, 221), (10, 39)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 4 [(2, 19), (3, 254), (5, 216), (6, 256), (7, 31), (8, 258), (9, 41), (10, 42)])) (CTree.leaf (Node.win 835 140 38788923398 536879872))) (CTree.node 1 (CTree.leaf (Node.win 835 172 38788923398 544232192)) (CTree.leaf (Node.win 835 140 38788923398 536900352))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1035 724 1099511668739 275448727808)) (CTree.leaf (Node.win 19 652 4 206695338752))) (CTree.node 1 (CTree.leaf (Node.win 1291 724 1112396570632 275448727808)) (CTree.leaf (Node.branch 0 [(1, 22), (3, 263), (4, 264), (5, 25), (7, 225), (8, 265), (9, 218), (10, 29)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1355 660 1112530788358 275415238912)) (CTree.leaf (Node.win 1099 916 1099562000390 284005239040))) (CTree.node 1 (CTree.leaf (Node.win 83 652 67108870 206695338752)) (CTree.leaf (Node.branch 6 [(0, 32), (1, 33), (3, 268), (4, 269), (5, 36), (7, 227), (9, 221), (10, 39)])))))) (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 1355 660 1112530788358 275415369984)) (CTree.node 1 (CTree.leaf (Node.win 835 1180 38788923398 4398584054528)) (CTree.leaf (Node.branch 4 [(2, 242), (3, 254), (5, 224), (6, 266), (7, 267), (8, 270), (9, 271), (10, 272)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 215), (1, 259), (2, 260), (5, 261), (6, 230), (7, 262), (8, 231), (9, 273)])) (CTree.leaf (Node.win 866 157 451115221072 17154))) (CTree.node 1 (CTree.leaf (Node.win 802 157 588419956816 17154)) (CTree.leaf (Node.win 347 1668 13019136006 10583336290560))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 9 [(0, 274), (1, 233), (2, 194), (5, 195), (6, 275), (7, 197), (8, 276), (10, 277)])) (CTree.leaf (Node.branch 8 [(0, 251), (1, 9), (4, 252), (5, 68), (6, 253), (7, 237), (9, 278), (10, 240)]))) (CTree.node 1 (CTree.leaf (Node.win 7 1672 258 10102568427520)) (CTree.leaf (Node.win 7 1992 258 10116392853504)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 7 1928 258 10116795506688)) (CTree.leaf (Node.win 7 1672 258 10104179040256))) (CTree.node 1 (CTree.leaf (Node.win 7 1672 258 10104447475712)) (CTree.leaf (Node.branch 7 [(1, 279), (3, 280), (4, 244), (5, 122), (6, 281), (8, 282), (9, 283), (10, 284)]))))))) (CTree.node 15 (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 554 449 206167871568 30198988806)) (CTree.node 1 (CTree.leaf (Node.win 331 644 13019123718 137975826688)) (CTree.leaf (Node.win 331 676 13019123718 344141596928)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 331 644 13019123718 481573210368)) (CTree.leaf (Node.win 331 1668 13019123718 10583336290560))) (CTree.node 1 (CTree.leaf (Node.branch 9 [(0, 259), (1, 233), (2, 287), (5, 288), (6, 275), (7, 289), (8, 276), (10, 290)])) (CTree.leaf (Node.branch 8 [(0, 251), (1, 9), (4, 252), (5, 68), (6, 253), (7, 286), (9, 291), (10, 239)]))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 562 141 274887409744 8962)) (CTree.leaf (Node.win 530 173 274877972624 21250))) (CTree.node 1 (CTree.leaf (Node.win 562 141 274887409744 29442)) (CTree.leaf (Node.win 323 652 134217734 206695338752)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 323 652 4429185030 206695338752)) (CTree.leaf (Node.win 339 652 17314086918 206695338752))) (CTree.node 1 (CTree.leaf (Node.win 323 652 25904021510 206695338752)) (CTree.leaf (Node.branch 9 [(0, 273), (1, 233), (2, 194), (5, 195), (6, 275), (7, 197), (8, 276), (10, 277)])))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 8 [(0, 296), (1, 297), (4, 298), (5, 65), (6, 299), (7, 237), (9, 300), (10, 81)])) (CTree.leaf (Node.branch 3 [(0, 215), (1, 292), (2, 293), (5, 294), (6, 230), (7, 295), (8, 231), (9, 301)]))) (CTree.node 1 (CTree.leaf (Node.branch 1 [(2, 214), (3, 89), (4, 250), (6, 15), (7, 285), (8, 70), (9, 302), (10, 72)])) (CTree.leaf (Node.branch 10 [(0, 211), (2, 212), (3, 213), (5, 246), (6, 247), (7, 248), (8, 249), (9, 303)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1578 149 1305679536208 1026)) (CTree.leaf (Node.win 570 197 206167949392 33555970))) (CTree.node 1 (CTree.leaf (Node.win 570 389 206167949392 8589936642)) (CTree.leaf (Node.win 554 1173 206167871568 4398046513666))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 554 1173 206167887952 4398046513666)) (CTree.leaf (Node.win 874 1173 219187011664 4398046513666))) (CTree.node 1 (CTree.leaf (Node.win 810 1173 219052802128 4398046513666)) (CTree.leaf (Node.win 554 1173 206167904336 4398046513666)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 215), (1, 308), (2, 293), (5, 309), (6, 310), (7, 295), (8, 311), (9, 312)])) (CTree.leaf (Node.branch 2 [(0, 210), (1, 304), (4, 305), (5, 188), (6, 306), (7, 190), (8, 307), (10, 313)]))) (CTree.node 1 (CTree.leaf (Node.win 1058 157 1099522113616 17154)) (CTree.leaf (Node.branch 5 [(1, 0), (2, 83), (3, 84), (4, 207), (6, 208), (8, 209), (9, 314), (10, 315)])))))))

private def proofDAG : CTree :=
  CTree.node 128 (dagChunk0) (CTree.node 128 (dagChunk1) (dagChunk2))

set_option maxHeartbeats 800000 in
private lemma proofDAG_ok : checkDAG baseN 11 1 7 proofDAG 12 [] 316 = true := by
  decide +kernel

private lemma baseN_len : ∀ v < 11, (baseN.getD v []).length ≤ 2 := by
  decide

end PEqualNP.Outside.L_lib_28770

theorem PEqualNP.Outside.L_lib_28770 :
    let N : List (List ℕ) := [[2, 6], [0, 5], [3, 9], [4, 10], [0, 1], [0, 7], [2, 8], [0, 2], [2, 3], [3, 4], [1, 4]]
    ∀ M : List (List ℕ), M.length = 11 →
      (∀ v : ℕ, v < 11 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 7 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
    := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_28770.checkDAG_sound (by omega) (by omega) PEqualNP.Outside.L_lib_28770.baseN_len hM 12 [] 316 (by simp) PEqualNP.Outside.L_lib_28770.proofDAG_ok
