import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28911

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

private def dagChunk0 : CTree :=
  CTree.node 64 (CTree.node 32 (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 195 788 7516192961 80264350932992)) (CTree.leaf (Node.win 195 796 7516192961 115448723152896))) (CTree.node 1 (CTree.leaf (Node.win 195 788 7516192961 150633095110656)) (CTree.leaf (Node.win 195 820 7516192961 185817534308352)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 3 852 1 221003986771968)) (CTree.leaf (Node.win 11 852 32865 221003986771968))) (CTree.node 1 (CTree.leaf (Node.win 9 790 3 45079978844224)) (CTree.leaf (Node.win 13 50 65539 38797440))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 5 50 2 38797440)) (CTree.leaf (Node.win 41 790 163843 45079978844224))) (CTree.node 1 (CTree.leaf (Node.win 7 56 65 106037248)) (CTree.leaf (Node.win 7 48 65 139460608)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 233 790 7717683203 45079978844224)) (CTree.leaf (Node.win 169 790 235044867 45079978844224))) (CTree.node 1 (CTree.leaf (Node.win 297 22 268599299 2098240)) (CTree.leaf (Node.win 195 28 7516192961 2231296)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 195 20 7516192961 2101248)) (CTree.leaf (Node.win 195 52 7516192961 69211136))) (CTree.node 1 (CTree.leaf (Node.win 297 84 268599299 2149586944)) (CTree.leaf (Node.win 297 148 268599299 68721581056)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 297 534 268599299 35184374195264)) (CTree.leaf (Node.branch 2 [(1, 14), (3, 15), (4, 16), (5, 17), (6, 18), (7, 19), (9, 20)]))) (CTree.node 1 (CTree.leaf (Node.win 553 278 302153731 1099513733184)) (CTree.leaf (Node.win 195 276 7516192961 2199025360896))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 195 284 7516192961 3298537119744)) (CTree.leaf (Node.win 195 276 7516192961 4398048616448))) (CTree.node 1 (CTree.leaf (Node.win 195 308 7516192961 5497627353088)) (CTree.leaf (Node.win 553 340 302153731 6599219355648)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 553 404 302153731 7765302976512)) (CTree.leaf (Node.branch 8 [(1, 22), (2, 23), (3, 24), (4, 25), (5, 26), (6, 27), (7, 28)]))) (CTree.node 1 (CTree.leaf (Node.branch 5 [(0, 9), (3, 10), (4, 11), (6, 12), (7, 13), (8, 21), (9, 29)])) (CTree.leaf (Node.win 69 50 2147483654 38797440))))))) (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 129 790 7 45079978844224)) (CTree.leaf (Node.win 257 50 8 38797440))) (CTree.node 1 (CTree.leaf (Node.win 513 50 9 38797440)) (CTree.leaf (Node.branch 0 [(2, 8), (4, 30), (5, 30), (6, 31), (7, 32), (8, 33), (9, 34)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 77 50 2147680259 38797440)) (CTree.leaf (Node.win 137 790 229379 45079978844224))) (CTree.node 1 (CTree.leaf (Node.win 265 50 262147 38797440)) (CTree.leaf (Node.win 521 50 294915 38797440))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 6), (2, 7), (5, 35), (6, 36), (7, 37), (8, 38), (9, 39)])) (CTree.leaf (Node.win 35 852 33554593 221003986771968))) (CTree.node 1 (CTree.leaf (Node.win 131 852 225 221003986771968)) (CTree.leaf (Node.win 9 22 3 2098240)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 13 818 65539 45080015536384)) (CTree.leaf (Node.win 41 22 163843 2098240))) (CTree.node 1 (CTree.leaf (Node.win 233 22 7717683203 2098240)) (CTree.leaf (Node.win 169 22 235044867 2098240)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 553 22 302153731 2098240)) (CTree.leaf (Node.branch 5 [(0, 45), (3, 10), (4, 11), (6, 46), (7, 47), (8, 14), (9, 48)]))) (CTree.node 1 (CTree.leaf (Node.win 77 818 2147680259 45080015536384)) (CTree.leaf (Node.win 137 22 229379 2098240)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 265 22 262147 2098240)) (CTree.leaf (Node.win 521 22 294915 2098240))) (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 43), (2, 44), (5, 49), (6, 50), (7, 51), (8, 52), (9, 53)])) (CTree.leaf (Node.win 259 84 257 2149586944))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 259 148 257 68721581056)) (CTree.leaf (Node.win 259 596 257 211108382123008))) (CTree.node 1 (CTree.leaf (Node.branch 2 [(1, 54), (3, 15), (4, 16), (5, 17), (6, 55), (7, 56), (9, 57)])) (CTree.leaf (Node.win 9 278 3 1099513733184)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 13 562 65539 35184410886432)) (CTree.leaf (Node.win 41 278 163843 1099513733184))) (CTree.node 1 (CTree.leaf (Node.win 233 278 7717683203 1099513733184)) (CTree.leaf (Node.win 169 278 235044867 1099513733184)))))))) (CTree.node 32 (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 515 84 289 2149586944)) (CTree.leaf (Node.win 515 148 289 68721581056))) (CTree.node 1 (CTree.leaf (Node.branch 2 [(1, 14), (3, 15), (4, 16), (5, 17), (6, 64), (7, 65), (9, 20)])) (CTree.leaf (Node.branch 5 [(0, 61), (3, 10), (4, 11), (6, 62), (7, 63), (8, 66), (9, 22)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 77 562 2147680259 35184410886432)) (CTree.leaf (Node.win 137 278 229379 1099513733184))) (CTree.node 1 (CTree.leaf (Node.win 265 562 262147 35184410886432)) (CTree.leaf (Node.win 521 278 294915 1099513733184))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 59), (2, 60), (5, 67), (6, 68), (7, 69), (8, 70), (9, 71)])) (CTree.leaf (Node.win 515 340 289 6599219355648))) (CTree.node 1 (CTree.leaf (Node.win 515 404 289 7765302976512)) (CTree.leaf (Node.branch 8 [(1, 72), (2, 23), (3, 24), (4, 25), (5, 26), (6, 73), (7, 74)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 4), (3, 5), (4, 40), (5, 41), (7, 42), (8, 58), (9, 75)])) (CTree.leaf (Node.win 67 916 193 256254930853888))) (CTree.node 1 (CTree.leaf (Node.win 67 916 1073742017 256254930853888)) (CTree.leaf (Node.win 75 916 3221258433 256254930853888)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 13 114 65539 4333764800)) (CTree.leaf (Node.win 5 114 2 4333764800))) (CTree.node 1 (CTree.leaf (Node.win 7 112 65 4501536768)) (CTree.leaf (Node.branch 5 [(0, 9), (3, 10), (4, 11), (6, 82), (7, 13), (8, 21), (9, 29)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 45 82 67272707 4296016064)) (CTree.leaf (Node.win 7 24 65 3276800))) (CTree.node 1 (CTree.leaf (Node.win 7 80 65 4301258752)) (CTree.leaf (Node.win 45 210 67272707 38662045888))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 7 152 65 103086686208)) (CTree.leaf (Node.win 7 144 65 137446293504))) (CTree.node 1 (CTree.leaf (Node.win 7 176 65 172038815744)) (CTree.leaf (Node.win 7 944 65 256358281641984)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 7 688 65 246462710546432)) (CTree.leaf (Node.branch 5 [(0, 9), (3, 10), (4, 11), (6, 82), (7, 90), (8, 91), (9, 92)]))) (CTree.node 1 (CTree.leaf (Node.win 7 208 65 210460737536)) (CTree.leaf (Node.win 7 912 65 256461094518784))))))) (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 7 656 65 246599849607168)) (CTree.leaf (Node.branch 7 [(1, 87), (3, 88), (4, 89), (5, 93), (6, 94), (8, 95), (9, 96)]))) (CTree.node 1 (CTree.leaf (Node.win 45 850 67272707 45084280094912)) (CTree.leaf (Node.win 45 594 67272707 35188676493504)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 4 [(0, 83), (1, 84), (3, 85), (6, 86), (7, 97), (8, 98), (9, 99)])) (CTree.leaf (Node.win 193 790 7516192774 45079978844224))) (CTree.node 1 (CTree.leaf (Node.win 257 114 8 4333764800)) (CTree.leaf (Node.win 513 114 9 4333764800))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 0 [(2, 81), (4, 100), (5, 100), (6, 101), (7, 32), (8, 102), (9, 103)])) (CTree.leaf (Node.win 201 790 7516389379 45079978844224))) (CTree.node 1 (CTree.leaf (Node.win 265 114 262147 4333764800)) (CTree.leaf (Node.win 521 114 294915 4333764800)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 6), (2, 80), (5, 104), (6, 105), (7, 37), (8, 106), (9, 107)])) (CTree.leaf (Node.win 99 916 5402263745 256254930853888))) (CTree.node 1 (CTree.leaf (Node.win 13 882 65539 45088605470912)) (CTree.leaf (Node.win 201 22 7516389379 2098240)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 43), (2, 110), (5, 49), (6, 111), (7, 51), (8, 52), (9, 53)])) (CTree.leaf (Node.win 3 84 1 2149586944))) (CTree.node 1 (CTree.leaf (Node.win 11 84 32865 2149586944)) (CTree.leaf (Node.win 9 84 3 2149586944)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 41 84 163843 2149586944)) (CTree.leaf (Node.win 169 84 235044867 2149586944))) (CTree.node 1 (CTree.leaf (Node.win 553 84 302153731 2149586944)) (CTree.leaf (Node.branch 5 [(0, 116), (3, 10), (4, 11), (6, 12), (7, 117), (8, 18), (9, 118)]))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 137 84 229379 2149586944)) (CTree.leaf (Node.win 265 84 262147 2149586944))) (CTree.node 1 (CTree.leaf (Node.win 521 84 294915 2149586944)) (CTree.leaf (Node.branch 3 [(0, 115), (2, 7), (5, 119), (6, 36), (7, 120), (8, 121), (9, 122)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 35 84 33554593 2149586944)) (CTree.leaf (Node.win 131 84 225 2149586944))) (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 113), (3, 114), (4, 123), (5, 124), (7, 125), (8, 55), (9, 64)])) (CTree.leaf (Node.win 323 148 8589934785 68721581056))))))))

private def dagChunk1 : CTree :=
  CTree.node 12 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 323 660 8589934785 246359326204928)) (CTree.node 1 (CTree.leaf (Node.branch 2 [(1, 112), (3, 15), (4, 16), (5, 17), (6, 126), (7, 127), (9, 128)])) (CTree.leaf (Node.win 13 626 65539 35194074562752)))) (CTree.node 1 (CTree.leaf (Node.win 579 148 9663676609 68721581056)) (CTree.node 1 (CTree.leaf (Node.branch 2 [(1, 14), (3, 15), (4, 16), (5, 17), (6, 18), (7, 131), (9, 20)])) (CTree.leaf (Node.win 579 404 9663676609 7765302976512))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 8 [(1, 22), (2, 23), (3, 24), (4, 25), (5, 26), (6, 27), (7, 133)])) (CTree.node 1 (CTree.leaf (Node.branch 5 [(0, 9), (3, 10), (4, 11), (6, 12), (7, 13), (8, 132), (9, 134)])) (CTree.leaf (Node.win 45 594 67272707 35194036814016)))) (CTree.node 1 (CTree.leaf (Node.win 45 594 67272707 35194042056896)) (CTree.node 1 (CTree.leaf (Node.win 45 210 67272707 41883271360)) (CTree.leaf (Node.win 7 240 65 179521454080)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 5 [(0, 9), (3, 10), (4, 11), (6, 139), (7, 90), (8, 91), (9, 92)])) (CTree.node 1 (CTree.leaf (Node.win 7 208 65 213681963008)) (CTree.leaf (Node.branch 7 [(1, 138), (3, 88), (4, 89), (5, 140), (6, 141), (8, 95), (9, 96)])))) (CTree.node 1 (CTree.leaf (Node.win 45 850 67272707 45089648804032)) (CTree.node 1 (CTree.leaf (Node.win 45 594 67272707 35194045202624)) (CTree.leaf (Node.branch 4 [(0, 135), (1, 136), (3, 85), (6, 137), (7, 142), (8, 143), (9, 144)]))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 265 626 262147 35194074562752)) (CTree.node 1 (CTree.leaf (Node.win 521 340 294915 6599219355648)) (CTree.leaf (Node.branch 8 [(1, 71), (2, 23), (3, 24), (4, 25), (5, 26), (6, 147), (7, 133)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 6), (2, 130), (5, 145), (6, 105), (7, 37), (8, 146), (9, 148)])) (CTree.leaf (Node.branch 6 [(0, 77), (1, 78), (3, 79), (4, 108), (5, 109), (8, 129), (9, 149)]))) (CTree.node 1 (CTree.leaf (Node.win 195 788 7516192961 291370583465984)) (CTree.leaf (Node.branch 9 [(2, 0), (3, 1), (4, 2), (5, 3), (6, 76), (7, 150), (8, 151)]))))))

private def proofDAG : CTree :=
  CTree.node 128 (dagChunk0) (dagChunk1)

set_option maxHeartbeats 800000 in
private lemma proofDAG_ok : checkDAG baseN 10 0 4 proofDAG 9 [] 152 = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_28911

theorem PEqualNP.Outside.L_lib_28911 :
    let N : List (List ℕ) := [[1, 3], [2, 6], [0, 8], [1, 4], [2, 5], [1, 2], [2, 7], [0, 2], [0, 9], [0, 1]]
    ∀ M : List (List ℕ), M.length = 10 →
      (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
    := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_28911.checkDAG_sound (by omega) (by omega) hM 9 [] 152 (by simp) PEqualNP.Outside.L_lib_28911.proofDAG_ok
