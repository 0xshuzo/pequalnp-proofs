import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28929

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
  CTree.node 64 (CTree.node 32 (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 249 774 7521566723 45079976747072)) (CTree.leaf (Node.win 249 774 7622230019 45079976747072))) (CTree.node 1 (CTree.leaf (Node.win 249 774 7655784451 45079976747072)) (CTree.leaf (Node.win 249 774 7722893315 45079976747072)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 249 774 7756447747 45079976747072)) (CTree.leaf (Node.win 195 772 7516192961 80264348835840))) (CTree.node 1 (CTree.leaf (Node.win 71 824 2147483713 115448994725888)) (CTree.leaf (Node.win 71 816 2147483713 150633366683648))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 71 800 2147483713 185817733529600)) (CTree.leaf (Node.win 70 313 2147484736 273809411))) (CTree.node 1 (CTree.leaf (Node.win 92 259 2149714944 1)) (CTree.leaf (Node.win 69 778 2147483650 45079976771680)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 69 818 2147483650 45080015536256)) (CTree.leaf (Node.win 69 802 2147483650 45080010293408))) (CTree.node 1 (CTree.leaf (Node.win 92 387 2149714944 225)) (CTree.leaf (Node.win 69 770 2147483650 45079976739072)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 69 770 2147483650 45079976739104)) (CTree.leaf (Node.branch 1 [(0, 10), (3, 11), (4, 12), (5, 13), (7, 14), (8, 15), (9, 16)]))) (CTree.node 1 (CTree.leaf (Node.win 78 305 2147519552 273678340)) (CTree.leaf (Node.win 78 289 2147519552 268435461)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 193 782 7516192774 45079976774720)) (CTree.leaf (Node.win 78 385 2147519552 7))) (CTree.node 1 (CTree.leaf (Node.win 78 257 2147519552 8)) (CTree.leaf (Node.win 78 769 2147519552 9))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 0 [(2, 17), (4, 18), (5, 19), (6, 20), (7, 21), (8, 22), (9, 23)])) (CTree.leaf (Node.win 84 259 2149584896 1))) (CTree.node 1 (CTree.leaf (Node.win 84 267 2149584896 32865)) (CTree.leaf (Node.win 77 818 2147483651 45080015536256)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 77 818 2147549187 45080015536256)) (CTree.leaf (Node.win 84 297 2149584896 268599299))) (CTree.node 1 (CTree.leaf (Node.win 77 818 2147680259 45080015536256)) (CTree.leaf (Node.win 205 818 2147713027 45080015536256))))))) (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 84 265 2149584896 262147)) (CTree.leaf (Node.win 84 777 2149584896 294915))) (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 27), (2, 28), (5, 29), (6, 30), (7, 31), (8, 32), (9, 33)])) (CTree.leaf (Node.win 93 802 2149711875 45080010293408)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 84 387 2149584896 225)) (CTree.leaf (Node.win 93 770 2149711875 45079976739072))) (CTree.node 1 (CTree.leaf (Node.win 93 770 2149711875 45079976739104)) (CTree.leaf (Node.branch 1 [(0, 25), (3, 26), (4, 34), (5, 35), (7, 36), (8, 37), (9, 38)]))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 100 259 2214597632 1)) (CTree.leaf (Node.win 100 267 2214597632 32865))) (CTree.node 1 (CTree.leaf (Node.win 102 281 2181043264 131075)) (CTree.leaf (Node.win 100 275 2214597632 1048705)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 102 281 2181043264 3276803)) (CTree.leaf (Node.win 217 806 7522615299 45080010298432))) (CTree.node 1 (CTree.leaf (Node.win 102 409 2181043264 7471107)) (CTree.leaf (Node.win 102 281 2181043264 8519683)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 102 793 2181043264 9568259)) (CTree.leaf (Node.branch 4 [(0, 42), (1, 43), (3, 44), (6, 45), (7, 46), (8, 47), (9, 48)]))) (CTree.node 1 (CTree.leaf (Node.win 100 387 2214597632 225)) (CTree.leaf (Node.branch 1 [(0, 40), (3, 41), (4, 49), (5, 35), (7, 50), (8, 37), (9, 38)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 68 313 2147489792 273809411)) (CTree.leaf (Node.win 196 313 70866967552 273809411))) (CTree.node 1 (CTree.leaf (Node.win 582 313 35186519581760 273809411)) (CTree.leaf (Node.branch 2 [(1, 9), (3, 24), (4, 39), (5, 51), (6, 52), (7, 53), (9, 54)]))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 194 285 41875931328 2228227)) (CTree.leaf (Node.win 71 952 2147483713 256289562296320))) (CTree.node 1 (CTree.leaf (Node.win 71 944 2147483713 256323921903616)) (CTree.leaf (Node.win 71 928 2147483713 256358276399104)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 192 263 213674622976 65)) (CTree.leaf (Node.win 71 896 2147483713 256461087178752))) (CTree.node 1 (CTree.leaf (Node.win 71 896 2147483713 256495446917120)) (CTree.leaf (Node.branch 7 [(1, 56), (3, 57), (4, 58), (5, 59), (6, 60), (8, 61), (9, 62)])))))))) (CTree.node 32 (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 71 768 2147483713 291370581360640)) (CTree.leaf (Node.branch 9 [(2, 5), (3, 6), (4, 7), (5, 8), (6, 55), (7, 63), (8, 64)]))) (CTree.node 1 (CTree.leaf (Node.win 761 262 7823556611 1099511636032)) (CTree.leaf (Node.win 195 260 7516192961 2199023263744)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 195 284 7516192961 3298537119744)) (CTree.leaf (Node.win 195 276 7516192961 4398048616448))) (CTree.node 1 (CTree.leaf (Node.win 195 292 7516192961 5497625255936)) (CTree.leaf (Node.win 71 824 2147483713 115449028280320))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 71 816 2147483713 150633400238080)) (CTree.leaf (Node.win 71 800 2147483713 185817767084032))) (CTree.node 1 (CTree.leaf (Node.win 760 263 211217135304704 65)) (CTree.leaf (Node.win 752 263 211251494912000 65)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 226 285 179348439232 2228227)) (CTree.leaf (Node.win 70 825 2147484736 307363843))) (CTree.node 1 (CTree.leaf (Node.win 68 259 2147489792 1)) (CTree.leaf (Node.win 196 259 70866967552 1)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 580 259 211108380025856 1)) (CTree.leaf (Node.branch 2 [(1, 77), (3, 10), (4, 25), (5, 40), (6, 78), (7, 79), (9, 80)]))) (CTree.node 1 (CTree.leaf (Node.win 69 778 2 45079976771680)) (CTree.leaf (Node.win 85 778 2097156 45079976771680)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 101 778 67108869 45079976771680)) (CTree.leaf (Node.win 65 782 6 45079976774720))) (CTree.node 1 (CTree.leaf (Node.win 193 782 7 45079976774720)) (CTree.leaf (Node.branch 0 [(2, 82), (4, 83), (5, 84), (6, 85), (7, 86), (8, 22), (9, 23)]))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 68 267 2147489792 32865)) (CTree.leaf (Node.win 196 267 70866967552 32865))) (CTree.node 1 (CTree.leaf (Node.win 580 267 211108380025856 32865)) (CTree.leaf (Node.branch 2 [(1, 77), (3, 87), (4, 26), (5, 41), (6, 88), (7, 89), (9, 90)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 69 818 2 45080015536256)) (CTree.leaf (Node.win 78 817 2147519552 307232772))) (CTree.node 1 (CTree.leaf (Node.win 78 801 2147519552 301989893)) (CTree.leaf (Node.branch 0 [(2, 92), (4, 93), (5, 94), (6, 85), (7, 86), (8, 22), (9, 23)]))))))) (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 73 790 3 45079978840128)) (CTree.leaf (Node.win 77 818 65539 45080015536256))) (CTree.node 1 (CTree.leaf (Node.win 84 809 2149584896 302153731)) (CTree.leaf (Node.win 73 790 196611 45079978840128)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 201 790 229379 45079978840128)) (CTree.leaf (Node.branch 3 [(0, 96), (2, 97), (5, 98), (6, 99), (7, 100), (8, 32), (9, 33)]))) (CTree.node 1 (CTree.leaf (Node.win 89 806 131075 45080010298432)) (CTree.leaf (Node.win 89 806 3276803 45080010298432))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 89 806 6422531 45080010298432)) (CTree.leaf (Node.win 217 806 7471107 45080010298432))) (CTree.node 1 (CTree.leaf (Node.branch 4 [(0, 102), (1, 43), (3, 103), (6, 104), (7, 105), (8, 47), (9, 48)])) (CTree.leaf (Node.win 68 307 2147489792 38797441)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 196 307 70866967552 38797441)) (CTree.leaf (Node.win 580 307 211108380025856 38797441))) (CTree.node 1 (CTree.leaf (Node.branch 2 [(1, 77), (3, 95), (4, 101), (5, 106), (6, 107), (7, 108), (9, 109)])) (CTree.leaf (Node.win 93 802 2228227 45080010293408)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 93 898 2228227 45354854645984)) (CTree.leaf (Node.win 93 770 2228227 45079976739072))) (CTree.node 1 (CTree.leaf (Node.win 93 770 2228227 45079976739104)) (CTree.leaf (Node.branch 1 [(0, 81), (3, 91), (4, 110), (5, 111), (7, 112), (8, 113), (9, 114)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 66 285 1073742016 2228227)) (CTree.leaf (Node.win 632 263 211109761122304 65))) (CTree.node 1 (CTree.leaf (Node.win 624 263 211110834733056 65)) (CTree.leaf (Node.win 98 285 5402263744 2228227))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 85 778 2149580804 45079976771680)) (CTree.leaf (Node.win 101 778 2214592517 45079976771680))) (CTree.node 1 (CTree.leaf (Node.win 69 778 2147483654 45079976771680)) (CTree.leaf (Node.win 197 778 2147483655 45079976771680)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 0 [(2, 11), (4, 120), (5, 121), (6, 122), (7, 123), (8, 22), (9, 23)])) (CTree.leaf (Node.branch 2 [(1, 77), (3, 124), (4, 26), (5, 41), (6, 88), (7, 89), (9, 90)]))) (CTree.node 1 (CTree.leaf (Node.win 69 818 2147483654 45080015536256)) (CTree.leaf (Node.win 197 818 2147483655 45080015536256))))))))

private def dagChunk1 : CTree :=
  CTree.node 18 (CTree.node 9 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 0 [(2, 12), (4, 93), (5, 94), (6, 126), (7, 127), (8, 22), (9, 23)])) (CTree.leaf (Node.branch 3 [(0, 27), (2, 28), (5, 98), (6, 30), (7, 31), (8, 32), (9, 33)]))) (CTree.node 1 (CTree.leaf (Node.branch 2 [(1, 77), (3, 128), (4, 129), (5, 49), (6, 107), (7, 108), (9, 109)])) (CTree.leaf (Node.win 93 898 2149711875 45354854645984)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 81), (3, 125), (4, 130), (5, 35), (7, 131), (8, 37), (9, 38)])) (CTree.leaf (Node.win 578 285 35194035765440 2228227))) (CTree.node 1 (CTree.leaf (Node.branch 6 [(0, 115), (1, 116), (3, 117), (4, 118), (5, 119), (8, 132), (9, 133)])) (CTree.node 1 (CTree.leaf (Node.win 706 285 35501125927104 2228227)) (CTree.leaf (Node.branch 7 [(1, 56), (3, 74), (4, 75), (5, 76), (6, 60), (8, 134), (9, 135)])))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 71 952 2147483713 256289595850752)) (CTree.leaf (Node.win 71 944 2147483713 256323955458048))) (CTree.node 1 (CTree.leaf (Node.win 71 928 2147483713 256358309953536)) (CTree.leaf (Node.branch 7 [(1, 56), (3, 137), (4, 138), (5, 139), (6, 60), (8, 61), (9, 62)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 9 [(2, 5), (3, 71), (4, 72), (5, 73), (6, 136), (7, 140), (8, 64)])) (CTree.leaf (Node.win 67 388 193 7765300879360))) (CTree.node 1 (CTree.leaf (Node.win 74 388 3221258432 7765300879360)) (CTree.node 1 (CTree.leaf (Node.win 114 388 4333764800 7765300879360)) (CTree.leaf (Node.win 202 261 110595440832 2))))))) (CTree.node 9 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 202 277 110595440832 2097156)) (CTree.leaf (Node.win 202 293 110595440832 67108869))) (CTree.node 1 (CTree.leaf (Node.win 193 774 7516192774 45079976747072)) (CTree.leaf (Node.win 193 774 7516192775 45079976747072)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 202 257 110595440832 8)) (CTree.leaf (Node.win 202 769 110595440832 9))) (CTree.node 1 (CTree.leaf (Node.branch 0 [(2, 145), (4, 146), (5, 147), (6, 148), (7, 149), (8, 150), (9, 151)])) (CTree.node 1 (CTree.leaf (Node.win 71 952 2147483713 113387443978240)) (CTree.leaf (Node.win 71 944 2147483713 148571815936000)))))) (CTree.node 5 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 71 944 2147483713 183756188024832)) (CTree.leaf (Node.win 71 944 2147483713 254124932202496))) (CTree.node 1 (CTree.leaf (Node.win 71 944 2147483713 289309304291328)) (CTree.node 1 (CTree.leaf (Node.branch 9 [(2, 5), (3, 153), (4, 154), (5, 155), (6, 75), (7, 156), (8, 157)])) (CTree.leaf (Node.win 71 384 2147483713 7971459301376))))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 7 [(1, 56), (3, 152), (4, 158), (5, 76), (6, 60), (8, 159), (9, 135)])) (CTree.leaf (Node.win 579 388 9663676609 7765300879360))) (CTree.node 1 (CTree.leaf (Node.branch 6 [(0, 142), (1, 116), (3, 143), (4, 144), (5, 119), (8, 160), (9, 161)])) (CTree.node 1 (CTree.leaf (Node.branch 8 [(1, 66), (2, 67), (3, 68), (4, 69), (5, 70), (6, 141), (7, 162)])) (CTree.leaf (Node.branch 5 [(0, 0), (3, 1), (4, 2), (6, 3), (7, 4), (8, 65), (9, 163)])))))))

private def proofDAG : CTree :=
  CTree.node 128 (dagChunk0) (dagChunk1)

set_option maxHeartbeats 800000 in
private lemma proofDAG_ok : checkDAG baseN 10 6 8 proofDAG 10 [] 164 = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_28929

theorem PEqualNP.Outside.L_lib_28929 :
    let N : List (List ℕ) := [[1, 3], [2, 6], [0, 8], [1, 4], [2, 5], [1, 2], [2, 7], [0, 2], [0, 9], [0, 1]]
    ∀ M : List (List ℕ), M.length = 10 →
      (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 8 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
    := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_28929.checkDAG_sound (by omega) (by omega) hM 10 [] 164 (by simp) PEqualNP.Outside.L_lib_28929.proofDAG_ok
