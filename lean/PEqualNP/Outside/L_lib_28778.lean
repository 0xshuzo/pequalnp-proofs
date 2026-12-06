import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28778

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

private def baseN : List (List ℕ) := [[7, 10], [6, 8], [1, 8], [1, 2], [0, 9], [2, 3], [4, 9], [3, 5], [4, 6], [0, 10], [5, 7]]

private def dagChunk0 : CTree :=
  CTree.node 64 (CTree.node 32 (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 139 1844 103079247879 5985741378166784)) (CTree.leaf (Node.win 6 649 1088 103079215111))) (CTree.node 1 (CTree.leaf (Node.win 6 665 1088 103079346183)) (CTree.leaf (Node.win 6 681 1088 103180042247)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 6 729 1088 107374379015)) (CTree.leaf (Node.win 6 649 1088 103079444487))) (CTree.node 1 (CTree.leaf (Node.win 6 921 1088 4501125988359)) (CTree.leaf (Node.win 6 649 1088 103079510023))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 6 1705 1088 5629602714419207)) (CTree.leaf (Node.branch 3 [(0, 1), (4, 2), (5, 3), (6, 4), (7, 5), (8, 6), (9, 7), (10, 8)]))) (CTree.node 1 (CTree.leaf (Node.win 10 949 32864 4569912320007)) (CTree.leaf (Node.win 155 1892 103079248007 5987950055661568)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 38 649 67110048 103079215111)) (CTree.leaf (Node.win 38 665 67110048 103079346183))) (CTree.node 1 (CTree.leaf (Node.win 38 641 67110048 7)) (CTree.leaf (Node.win 211 1576 38654705863 5981343355928576)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 42 917 100696224 4466765996039)) (CTree.leaf (Node.win 38 657 67110048 137438953479))) (CTree.node 1 (CTree.leaf (Node.win 38 721 67110048 210453397511)) (CTree.leaf (Node.win 38 913 67110048 4672924418055)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 38 641 67110048 309237645319)) (CTree.leaf (Node.win 38 1665 67110048 7881642945282055))) (CTree.node 1 (CTree.leaf (Node.branch 7 [(0, 14), (1, 15), (2, 16), (4, 17), (6, 18), (8, 19), (9, 20), (10, 21)])) (CTree.leaf (Node.win 38 729 67110048 107374379015))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 38 649 67110048 103079444487)) (CTree.leaf (Node.win 38 921 67110048 4501125988359))) (CTree.node 1 (CTree.leaf (Node.win 38 649 67110048 103079510023)) (CTree.leaf (Node.win 38 1673 67110048 7881402427441159)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 12), (4, 13), (5, 22), (6, 23), (7, 24), (8, 25), (9, 26), (10, 27)])) (CTree.leaf (Node.win 138 1845 103079248096 5633897647841290))) (CTree.node 1 (CTree.leaf (Node.win 82 653 4296016064 103079280647)) (CTree.leaf (Node.win 86 649 4297065664 103079215111))))))) (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 203 1844 103079248071 5985741370826752)) (CTree.leaf (Node.win 66 653 1073742016 103079280647))) (CTree.node 1 (CTree.leaf (Node.win 70 665 2147484864 103079346183)) (CTree.leaf (Node.win 74 677 3221258432 171865800711)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 102 665 5435819200 103079346183)) (CTree.leaf (Node.win 202 1573 110595440832 5629499601321994))) (CTree.node 1 (CTree.leaf (Node.win 322 653 6605659701440 103079280647)) (CTree.leaf (Node.win 1126 665 5629510338741440 103079346183))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 6 [(0, 32), (1, 33), (2, 34), (3, 35), (5, 36), (7, 37), (8, 38), (10, 39)])) (CTree.leaf (Node.win 86 681 4297065664 103180042247))) (CTree.node 1 (CTree.leaf (Node.win 278 713 4398048609536 112743088135)) (CTree.leaf (Node.win 86 649 4297065664 103079444487)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 86 905 4297065664 103079477255)) (CTree.leaf (Node.win 86 649 4297065664 103079510023))) (CTree.node 1 (CTree.leaf (Node.win 86 1705 4297065664 5629602714419207)) (CTree.leaf (Node.branch 3 [(0, 31), (4, 40), (5, 41), (6, 42), (7, 43), (8, 44), (9, 45), (10, 46)])))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 90 677 4298145984 171865800711)) (CTree.leaf (Node.win 118 649 4367320256 103079215111))) (CTree.node 1 (CTree.leaf (Node.win 203 1844 103079248071 5985741373972480)) (CTree.leaf (Node.branch 6 [(0, 50), (1, 33), (2, 34), (3, 35), (5, 36), (7, 37), (8, 38), (10, 39)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 211 1576 4294967495 5981343355928576)) (CTree.leaf (Node.win 215 1576 73014444231 5981343355928576))) (CTree.node 1 (CTree.leaf (Node.win 211 1576 141733920967 5981343355928576)) (CTree.leaf (Node.win 211 1576 210453397703 5981343355928576))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 467 1576 279172874439 5981343355928576)) (CTree.leaf (Node.win 118 641 4367320256 309237645319))) (CTree.node 1 (CTree.leaf (Node.win 118 1665 4367320256 7881642945282055)) (CTree.leaf (Node.branch 7 [(0, 52), (1, 15), (2, 53), (4, 54), (6, 55), (8, 56), (9, 57), (10, 58)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 310 713 4398118864128 112743088135)) (CTree.leaf (Node.win 118 649 4367320256 103079444487))) (CTree.node 1 (CTree.leaf (Node.win 118 905 4367320256 103079477255)) (CTree.leaf (Node.win 118 649 4367320256 103079510023)))))))) (CTree.node 32 (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 118 1673 4367320256 7881402427441159)) (CTree.leaf (Node.branch 3 [(0, 49), (4, 51), (5, 59), (6, 60), (7, 61), (8, 62), (9, 63), (10, 64)]))) (CTree.node 1 (CTree.leaf (Node.win 82 653 4301258944 103079280647)) (CTree.leaf (Node.win 218 1573 107381555392 5629499601321994)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 338 653 4402349867200 103079280647)) (CTree.leaf (Node.win 203 1844 103079248071 5985741378166784))) (CTree.node 1 (CTree.leaf (Node.win 70 673 2147484864 171798691847)) (CTree.leaf (Node.win 74 673 3221258432 171798691847))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 102 1537 5435819200 10)) (CTree.leaf (Node.win 202 1537 110595440832 10))) (CTree.node 1 (CTree.leaf (Node.win 1142 649 5629503906776256 103079215111)) (CTree.leaf (Node.win 83 1576 4294967489 5981343355928576)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 259 1656 257 5981347660365824)) (CTree.leaf (Node.win 83 1704 4294967489 5981446435209216))) (CTree.node 1 (CTree.leaf (Node.win 1142 905 5629503906776256 103079477255)) (CTree.leaf (Node.win 83 1576 4294967489 5981343356059648)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 83 1576 4294967489 5981343356092416)) (CTree.leaf (Node.branch 3 [(0, 74), (4, 39), (5, 75), (6, 76), (7, 77), (8, 78), (9, 79), (10, 80)]))) (CTree.node 1 (CTree.leaf (Node.win 1146 517 5629503940362432 2)) (CTree.leaf (Node.win 1142 641 5629503906776256 7)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1234 525 7881338013089984 65539)) (CTree.leaf (Node.win 1146 645 5629503940362432 68719476743))) (CTree.node 1 (CTree.leaf (Node.win 1234 525 7881441092305088 65539)) (CTree.leaf (Node.win 1234 525 7881509811781824 65539))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1142 897 5629503906776256 274877906951)) (CTree.leaf (Node.win 91 1664 4295000259 8233452306432000))) (CTree.node 1 (CTree.leaf (Node.win 91 1664 4295000259 8233486666170368)) (CTree.leaf (Node.branch 7 [(0, 83), (1, 84), (2, 85), (4, 86), (6, 87), (8, 88), (9, 89), (10, 90)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1126 529 5629510338741440 4)) (CTree.leaf (Node.win 1242 545 7881406732599488 5))) (CTree.node 1 (CTree.leaf (Node.win 1334 577 5633897658320128 9663676422)) (CTree.leaf (Node.win 1142 769 5629503906776256 8))))))) (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1142 513 5629503906776256 9)) (CTree.leaf (Node.branch 0 [(1, 81), (2, 82), (3, 91), (4, 92), (5, 93), (6, 94), (8, 95), (9, 96)]))) (CTree.node 1 (CTree.leaf (Node.win 1227 788 113816666311 74766800134144)) (CTree.leaf (Node.win 1251 796 182536110279 109951172288512)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1227 528 113816666311 140737497792512)) (CTree.leaf (Node.win 1227 820 113816666311 180319983509504))) (CTree.node 1 (CTree.leaf (Node.win 395 592 103079248135 211110536937472)) (CTree.leaf (Node.win 1091 924 10737418442 250791739858944))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1227 784 113816666311 285873032658944)) (CTree.leaf (Node.branch 9 [(1, 97), (2, 98), (3, 99), (4, 100), (5, 101), (6, 102), (7, 103), (8, 104)]))) (CTree.node 1 (CTree.leaf (Node.branch 6 [(0, 69), (1, 33), (2, 70), (3, 71), (5, 72), (7, 73), (8, 38), (10, 105)])) (CTree.leaf (Node.win 1106 653 1125904212295872 103079280647)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1110 673 2251804119139520 171798691847)) (CTree.leaf (Node.win 1114 673 3377704026013888 171798691847))) (CTree.node 1 (CTree.leaf (Node.win 1106 653 4503603932823744 103079280647)) (CTree.leaf (Node.win 1106 653 6755403746508992 103079280647)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1362 653 9011601606705344 103079280647)) (CTree.leaf (Node.win 219 1536 107374215367 10484942882471936))) (CTree.node 1 (CTree.leaf (Node.branch 10 [(0, 106), (1, 107), (2, 108), (3, 109), (4, 110), (6, 111), (8, 112), (9, 113)])) (CTree.leaf (Node.win 1138 653 5629503873220800 103079280647)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1138 653 5629503973884096 103079280647)) (CTree.leaf (Node.win 1138 653 5629504040992960 103079280647))) (CTree.node 1 (CTree.leaf (Node.win 83 1696 4294967489 5981515288674304)) (CTree.leaf (Node.win 87 1696 4294967490 5981515288674304))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 91 1696 4295000259 5981515288674304)) (CTree.leaf (Node.win 83 1696 4294967492 5981515288674304))) (CTree.node 1 (CTree.leaf (Node.win 1242 549 7881406732599488 67108869)) (CTree.leaf (Node.win 83 1696 4294967494 5981515288674304)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 339 1696 4294967496 5981515288674304)) (CTree.leaf (Node.branch 0 [(1, 118), (2, 119), (3, 120), (4, 121), (5, 122), (6, 123), (8, 124), (9, 96)]))) (CTree.node 1 (CTree.leaf (Node.win 1394 653 5633902154612928 103079280647)) (CTree.leaf (Node.win 219 1568 107374215367 5981343557091328))))))))

private def dagChunk1 : CTree :=
  CTree.node 64 (CTree.node 32 (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 219 1568 107374215367 5981343590645760)) (CTree.leaf (Node.branch 5 [(0, 114), (1, 115), (4, 116), (6, 117), (7, 125), (8, 126), (9, 127), (10, 128)]))) (CTree.node 1 (CTree.leaf (Node.branch 4 [(1, 30), (2, 47), (3, 48), (5, 65), (6, 66), (7, 67), (8, 68), (10, 129)])) (CTree.leaf (Node.win 258 653 1099511628032 103079280647)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 219 1828 107374215367 5983542345474048)) (CTree.leaf (Node.win 266 677 3298534916352 171865800711))) (CTree.node 1 (CTree.leaf (Node.win 219 1828 107374215367 5986840880357376)) (CTree.leaf (Node.win 394 1573 7799660642560 5629499601321994))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 219 1828 107374215367 5991238926868480)) (CTree.leaf (Node.win 219 1828 107374215367 5992338438496256))) (CTree.node 1 (CTree.leaf (Node.branch 8 [(0, 130), (1, 131), (2, 132), (3, 133), (5, 134), (7, 135), (9, 136), (10, 137)])) (CTree.leaf (Node.win 66 653 1073742016 103079283719)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 70 649 2147484864 103079215111)) (CTree.leaf (Node.win 70 681 2147484864 103180042247))) (CTree.node 1 (CTree.leaf (Node.win 70 641 2147484864 7)) (CTree.leaf (Node.win 211 1580 38654705863 5981343322278912)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 407 1640 4466765989127 5981353019637760)) (CTree.leaf (Node.win 70 657 2147484864 137438953479))) (CTree.node 1 (CTree.leaf (Node.win 211 1580 210453397703 5981343322278912)) (CTree.leaf (Node.win 70 913 2147484864 4672924418055)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 70 641 2147484864 309237645319)) (CTree.leaf (Node.win 70 1665 2147484864 7881642945282055))) (CTree.node 1 (CTree.leaf (Node.branch 7 [(0, 142), (1, 143), (2, 144), (4, 145), (6, 146), (8, 147), (9, 148), (10, 149)])) (CTree.leaf (Node.win 70 649 2147484864 103079444487))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 70 921 2147484864 4501125988359)) (CTree.leaf (Node.win 70 649 2147484864 103079510023))) (CTree.node 1 (CTree.leaf (Node.win 70 1705 2147484864 5629602714419207)) (CTree.leaf (Node.branch 3 [(0, 140), (4, 34), (5, 141), (6, 150), (7, 151), (8, 152), (9, 153), (10, 154)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 74 949 3221258432 4569912320007)) (CTree.leaf (Node.win 211 1580 4294967495 5981343322278912))) (CTree.node 1 (CTree.leaf (Node.win 106 917 5469405376 4466765996039)) (CTree.leaf (Node.win 211 1580 141733920967 5981343322278912))))))) (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 467 1580 4677219385543 5981343322278912)) (CTree.leaf (Node.win 102 641 5435819200 309237645319))) (CTree.node 1 (CTree.leaf (Node.win 102 1665 5435819200 7881642945282055)) (CTree.leaf (Node.branch 7 [(0, 157), (1, 143), (2, 158), (4, 159), (6, 146), (8, 160), (9, 161), (10, 162)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 202 1845 110595440832 5633897647841290)) (CTree.leaf (Node.win 322 653 6605659701440 103079283719))) (CTree.node 1 (CTree.leaf (Node.win 83 1580 4294967489 5981343322278912)) (CTree.leaf (Node.win 1130 789 5629510372327616 4398046519298))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1130 917 5629510372327616 4466765996039)) (CTree.leaf (Node.branch 7 [(0, 157), (1, 143), (2, 168), (4, 159), (6, 146), (8, 160), (9, 89), (10, 90)]))) (CTree.node 1 (CTree.leaf (Node.win 83 1580 4294967492 5981343322278912)) (CTree.leaf (Node.win 1226 821 7881413164564672 4398113628165)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 83 1580 4294967494 5981343322278912)) (CTree.leaf (Node.win 339 1580 4402341478600 5981343322278912))) (CTree.node 1 (CTree.leaf (Node.win 1126 513 5629510338741440 9)) (CTree.leaf (Node.branch 0 [(1, 166), (2, 167), (3, 169), (4, 170), (5, 171), (6, 172), (8, 173), (9, 174)])))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 6 [(0, 69), (1, 139), (2, 155), (3, 156), (5, 163), (7, 164), (8, 165), (10, 175)])) (CTree.leaf (Node.win 395 1588 103079248135 5981343331651584))) (CTree.node 1 (CTree.leaf (Node.win 258 669 1099511628032 103079284743)) (CTree.leaf (Node.win 266 693 3298534916352 171865804807)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 394 1589 7799660642560 5629499601326090)) (CTree.leaf (Node.branch 8 [(0, 177), (1, 178), (2, 132), (3, 179), (5, 134), (7, 180), (9, 136), (10, 137)]))) (CTree.node 1 (CTree.leaf (Node.win 219 1572 107374215367 5981343322215424)) (CTree.leaf (Node.win 411 1636 4501125759239 5981352985892864))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 83 1708 4294967489 5981446401498112)) (CTree.leaf (Node.win 82 653 4296016064 103079287810))) (CTree.node 1 (CTree.leaf (Node.win 263 1592 1282 5981343365332992)) (CTree.leaf (Node.win 87 1576 4294968514 5981343355928576)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 263 1656 1282 5981347660365824)) (CTree.leaf (Node.win 87 1704 4294968514 5981446435209216))) (CTree.node 1 (CTree.leaf (Node.win 87 1576 4294968514 5981343356059648)) (CTree.leaf (Node.win 87 1576 4294968514 5981343356092416)))))))) (CTree.node 32 (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 31), (4, 186), (5, 187), (6, 188), (7, 189), (8, 44), (9, 190), (10, 191)])) (CTree.leaf (Node.win 90 677 4298145984 171865807874))) (CTree.node 1 (CTree.leaf (Node.win 122 773 4400906432 8194)) (CTree.leaf (Node.win 82 653 4301258944 103079287810)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 218 773 107381555392 8194)) (CTree.leaf (Node.win 338 653 4402349867200 103079287810))) (CTree.node 1 (CTree.leaf (Node.win 1146 773 5629503940362432 8194)) (CTree.leaf (Node.branch 4 [(1, 185), (2, 192), (3, 193), (5, 194), (6, 195), (7, 196), (8, 197), (10, 198)]))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 91 1700 4295000259 5981515120909312)) (CTree.leaf (Node.win 83 1708 4294967492 5981446401498112))) (CTree.node 1 (CTree.leaf (Node.win 115 1676 4294967493 8233246148074496)) (CTree.leaf (Node.win 115 1676 4328521925 8233246148074496)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 115 1676 4429185221 8233246148074496)) (CTree.leaf (Node.win 115 1676 4496294085 8233246148074496))) (CTree.node 1 (CTree.leaf (Node.win 82 685 4296016064 103146396677)) (CTree.leaf (Node.win 86 673 4297065664 172033572869)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 90 677 4298145984 171865807877)) (CTree.leaf (Node.win 295 1688 67110149 8233246157570048))) (CTree.node 1 (CTree.leaf (Node.win 123 1668 4395663557 8233211788270592)) (CTree.leaf (Node.win 119 1664 4362077381 8233452306432000)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 119 1664 4362077381 8233486666170368)) (CTree.leaf (Node.branch 7 [(0, 52), (1, 15), (2, 210), (4, 54), (6, 55), (8, 56), (9, 211), (10, 212)]))) (CTree.node 1 (CTree.leaf (Node.win 295 1752 67110149 8233250452602880)) (CTree.leaf (Node.win 119 1672 4362077381 8233246148231168))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 119 1672 4362077381 8233246148296704)) (CTree.leaf (Node.win 119 1672 4362077381 8233246148329472))) (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 49), (4, 209), (5, 213), (6, 214), (7, 215), (8, 62), (9, 216), (10, 217)])) (CTree.leaf (Node.win 82 685 4301258944 103146396677)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 218 805 107381555392 67117061)) (CTree.leaf (Node.win 338 685 4402349867200 103146396677))) (CTree.node 1 (CTree.leaf (Node.win 1242 805 7881406732599488 67117061)) (CTree.leaf (Node.branch 4 [(1, 206), (2, 207), (3, 208), (5, 218), (6, 219), (7, 220), (8, 221), (10, 222)]))))))) (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 371 1676 4563402949 8233246148074496)) (CTree.leaf (Node.branch 5 [(0, 202), (1, 203), (4, 204), (6, 205), (7, 223), (8, 224), (9, 127), (10, 128)]))) (CTree.node 1 (CTree.leaf (Node.win 83 1708 4294967494 5981446401498112)) (CTree.leaf (Node.win 339 1708 4294967496 5981446401498112)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 82 653 4296016064 103079287815)) (CTree.leaf (Node.win 86 513 4297065664 9))) (CTree.node 1 (CTree.leaf (Node.win 90 677 4298145984 171865807879)) (CTree.leaf (Node.win 118 513 4367320256 9))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 82 653 4301258944 103079287815)) (CTree.leaf (Node.win 218 513 107381555392 9))) (CTree.node 1 (CTree.leaf (Node.win 338 653 4402349867200 103079287815)) (CTree.leaf (Node.branch 4 [(1, 228), (2, 229), (3, 230), (5, 231), (6, 232), (7, 233), (8, 234), (10, 96)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 0 [(1, 184), (2, 199), (3, 200), (4, 201), (5, 225), (6, 226), (8, 227), (9, 235)])) (CTree.leaf (Node.win 258 653 1099511628032 103079287815))) (CTree.node 1 (CTree.leaf (Node.win 266 677 3298534916352 171865807879)) (CTree.leaf (Node.win 394 1569 7799660642560 5629499534213130)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 66 653 1073742016 103079287810)) (CTree.leaf (Node.win 279 1640 4398046512386 5981353019637760))) (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 140), (4, 34), (5, 141), (6, 241), (7, 151), (8, 152), (9, 153), (10, 154)])) (CTree.leaf (Node.win 74 677 3221258432 171865807874)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 98 653 5402263744 103079287810)) (CTree.leaf (Node.win 202 789 110595440832 4398046519298))) (CTree.node 1 (CTree.leaf (Node.win 322 653 6605659701440 103079287810)) (CTree.leaf (Node.win 1122 653 5629510305185984 103079287810))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 6 [(0, 69), (1, 240), (2, 242), (3, 243), (5, 244), (7, 245), (8, 246), (10, 247)])) (CTree.leaf (Node.win 394 1585 7799660642560 5629499668430858))) (CTree.node 1 (CTree.leaf (Node.win 279 1632 4398046512386 5981353120104448)) (CTree.leaf (Node.win 87 1696 4294968514 5981515288674304)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 87 1952 4294968514 5989211903623168)) (CTree.leaf (Node.win 87 1568 4294968514 5981343557091328))) (CTree.node 1 (CTree.leaf (Node.win 87 1568 4294968514 5981343590645760)) (CTree.leaf (Node.branch 5 [(0, 239), (1, 248), (4, 249), (6, 250), (7, 251), (8, 252), (9, 253), (10, 254)]))))))))

private def dagChunk2 : CTree :=
  CTree.node 20 (CTree.node 10 (CTree.node 5 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 66 685 1073742016 103146396677)) (CTree.leaf (Node.win 70 673 2147484864 172033572869))) (CTree.node 1 (CTree.leaf (Node.win 74 677 3221258432 171865807877)) (CTree.node 1 (CTree.leaf (Node.win 102 649 5435819200 103079215111)) (CTree.leaf (Node.win 119 1920 4362077381 8241114528088064))))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 7 [(0, 52), (1, 15), (2, 210), (4, 54), (6, 55), (8, 260), (9, 211), (10, 212)])) (CTree.leaf (Node.win 311 1736 4398113621253 8233255811874816))) (CTree.node 1 (CTree.leaf (Node.win 119 1928 4362077381 8240942729658368)) (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 259), (4, 36), (5, 261), (6, 262), (7, 215), (8, 263), (9, 216), (10, 217)])) (CTree.leaf (Node.win 202 821 110595440832 4398113628165)))))) (CTree.node 5 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 322 685 6605659701440 103146396677)) (CTree.leaf (Node.branch 6 [(0, 69), (1, 256), (2, 257), (3, 258), (5, 264), (7, 265), (8, 266), (10, 171)]))) (CTree.node 1 (CTree.leaf (Node.win 371 1676 4402609914053 8233246148074496)) (CTree.node 1 (CTree.leaf (Node.branch 5 [(0, 202), (1, 203), (4, 204), (6, 205), (7, 267), (8, 268), (9, 127), (10, 128)])) (CTree.leaf (Node.win 339 1708 4402341478600 5981446401498112))))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 394 513 7799660642560 9)) (CTree.leaf (Node.branch 0 [(1, 184), (2, 255), (3, 200), (4, 201), (5, 269), (6, 226), (8, 270), (9, 271)]))) (CTree.node 1 (CTree.leaf (Node.branch 8 [(0, 236), (1, 237), (2, 132), (3, 238), (5, 134), (7, 272), (9, 136), (10, 137)])) (CTree.node 1 (CTree.leaf (Node.win 219 1572 107374215367 5981343322219520)) (CTree.leaf (Node.win 219 1572 107374215367 5981343322220544))))))) (CTree.node 10 (CTree.node 5 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 2 [(0, 138), (3, 176), (4, 181), (5, 182), (6, 183), (7, 273), (9, 274), (10, 275)])) (CTree.leaf (Node.win 1062 649 5629499601323328 103079215111))) (CTree.node 1 (CTree.leaf (Node.win 1062 665 5629499601323328 103079346183)) (CTree.node 1 (CTree.leaf (Node.win 275 1640 4398046511361 5981353019637760)) (CTree.leaf (Node.win 1062 921 5629499601323328 4501125988359))))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 277), (4, 278), (5, 75), (6, 279), (7, 77), (8, 280), (9, 79), (10, 80)])) (CTree.leaf (Node.win 1066 789 5629499634909504 4398046519298))) (CTree.node 1 (CTree.leaf (Node.win 1062 641 5629499601323328 7)) (CTree.node 1 (CTree.leaf (Node.win 1154 797 7881333707637056 4398046584835)) (CTree.leaf (Node.win 1066 917 5629499634909504 4466765996039)))))) (CTree.node 5 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1062 657 5629499601323328 137438953479)) (CTree.leaf (Node.win 283 1728 4398046544131 8233358890893312))) (CTree.node 1 (CTree.leaf (Node.win 1062 913 5629499601323328 4672924418055)) (CTree.node 1 (CTree.leaf (Node.branch 7 [(0, 283), (1, 284), (2, 285), (4, 286), (6, 287), (8, 288), (9, 89), (10, 90)])) (CTree.leaf (Node.win 1062 529 5629499601323328 4))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 1162 821 7881402427146560 4398113628165)) (CTree.node 1 (CTree.leaf (Node.win 1062 593 5629499601323328 4294967302)) (CTree.leaf (Node.win 1062 785 5629499601323328 4398046511112)))) (CTree.node 1 (CTree.leaf (Node.win 1062 513 5629499601323328 9)) (CTree.node 1 (CTree.leaf (Node.branch 0 [(1, 281), (2, 282), (3, 289), (4, 290), (5, 291), (6, 292), (8, 293), (9, 294)])) (CTree.leaf (Node.branch 1 [(0, 0), (2, 9), (3, 10), (4, 11), (5, 28), (7, 29), (9, 276), (10, 295)])))))))

private def proofDAG : CTree :=
  CTree.node 128 (dagChunk0) (CTree.node 128 (dagChunk1) (dagChunk2))

set_option maxHeartbeats 800000 in
private lemma proofDAG_ok : checkDAG baseN 11 1 9 proofDAG 12 [] 296 = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_28778

theorem PEqualNP.Outside.L_lib_28778 :
    let N : List (List ℕ) := [[7, 10], [6, 8], [1, 8], [1, 2], [0, 9], [2, 3], [4, 9], [3, 5], [4, 6], [0, 10], [5, 7]]
    ∀ M : List (List ℕ), M.length = 11 →
      (∀ v : ℕ, v < 11 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 9 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
    := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_28778.checkDAG_sound (by omega) (by omega) hM 12 [] 296 (by simp) PEqualNP.Outside.L_lib_28778.proofDAG_ok
