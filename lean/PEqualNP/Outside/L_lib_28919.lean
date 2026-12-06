import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28919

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
  CTree.node 64 (CTree.node 32 (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 57 774 5373955 45079976747072)) (CTree.leaf (Node.win 56 263 106037248 65))) (CTree.node 1 (CTree.leaf (Node.win 56 263 139591680 65)) (CTree.leaf (Node.win 249 774 7722893315 45079976747072)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 185 774 240254979 45079976747072)) (CTree.leaf (Node.win 29 962 2228227 45121852670144))) (CTree.node 1 (CTree.leaf (Node.win 202 261 110595440832 2)) (CTree.leaf (Node.win 202 277 110595440832 2097156))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 202 293 110595440832 67108869)) (CTree.leaf (Node.win 14 449 33856 7516192774))) (CTree.node 1 (CTree.leaf (Node.win 14 449 35904 7516192774)) (CTree.leaf (Node.win 30 449 2134080 7516192774)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 46 449 33592384 7516192774)) (CTree.leaf (Node.win 92 259 2149718016 1))) (CTree.node 1 (CTree.leaf (Node.win 156 259 68721712128 1)) (CTree.leaf (Node.win 526 449 35184372130880 7516192774)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 2 [(1, 9), (3, 10), (4, 11), (5, 12), (6, 13), (7, 14), (9, 15)])) (CTree.leaf (Node.win 10 325 32864 2147483654))) (CTree.node 1 (CTree.leaf (Node.win 58 325 38830208 2147483654)) (CTree.leaf (Node.win 42 325 33587360 2147483654)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 138 325 103079248096 2147483654)) (CTree.leaf (Node.win 29 770 2228227 45079976739072))) (CTree.node 1 (CTree.leaf (Node.win 522 325 35184372121888 2147483654)) (CTree.leaf (Node.branch 1 [(0, 16), (3, 17), (4, 18), (5, 19), (7, 20), (8, 21), (9, 22)]))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 14 385 33856 7)) (CTree.leaf (Node.win 14 385 35904 7))) (CTree.node 1 (CTree.leaf (Node.win 30 385 2134080 7)) (CTree.leaf (Node.win 46 385 33592384 7)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 78 385 2147522624 7)) (CTree.leaf (Node.win 156 323 68721712128 193))) (CTree.node 1 (CTree.leaf (Node.win 74 385 1073774784 7)) (CTree.leaf (Node.win 74 385 3221258432 7))))))) (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 122 385 4333797568 7)) (CTree.leaf (Node.win 106 385 5402296512 7))) (CTree.node 1 (CTree.leaf (Node.win 29 834 2228227 45088566673600)) (CTree.leaf (Node.win 586 385 35194035798208 7)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 6 [(0, 29), (1, 30), (3, 31), (4, 32), (5, 33), (8, 34), (9, 35)])) (CTree.leaf (Node.win 526 385 35184372130880 7))) (CTree.node 1 (CTree.leaf (Node.branch 2 [(1, 24), (3, 25), (4, 26), (5, 27), (6, 28), (7, 36), (9, 37)])) (CTree.leaf (Node.win 202 257 110595440832 8))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 202 769 110595440832 9)) (CTree.leaf (Node.branch 0 [(2, 6), (4, 7), (5, 8), (6, 23), (7, 38), (8, 39), (9, 40)]))) (CTree.node 1 (CTree.leaf (Node.win 203 772 7516225729 80264348835840)) (CTree.leaf (Node.win 9 774 3 45079976747072)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 13 1010 65539 45224970682560)) (CTree.leaf (Node.win 25 774 131075 45079976747072))) (CTree.node 1 (CTree.leaf (Node.win 45 978 67272707 45224932933824)) (CTree.leaf (Node.win 24 263 3276800 65)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 217 774 7522615299 45079976747072)) (CTree.leaf (Node.win 153 774 7471107 45079976747072))) (CTree.node 1 (CTree.leaf (Node.win 45 978 67272707 45224940273856)) (CTree.leaf (Node.win 536 263 105553125834752 65)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 4 [(0, 45), (1, 46), (3, 47), (6, 48), (7, 49), (8, 50), (9, 51)])) (CTree.leaf (Node.win 201 774 7516389379 45079976747072))) (CTree.node 1 (CTree.leaf (Node.win 137 774 229379 45079976747072)) (CTree.leaf (Node.win 218 261 144956227776 2))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 14 305 33856 273678340)) (CTree.leaf (Node.win 14 305 35904 273678340))) (CTree.node 1 (CTree.leaf (Node.win 28 451 2232320 7516192961)) (CTree.leaf (Node.win 60 451 69342208 7516192961)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 78 305 2147522624 273678340)) (CTree.leaf (Node.win 142 305 68719516736 273678340))) (CTree.node 1 (CTree.leaf (Node.win 526 305 35184372130880 273678340)) (CTree.leaf (Node.branch 2 [(1, 56), (3, 57), (4, 58), (5, 59), (6, 60), (7, 61), (9, 62)])))))))) (CTree.node 32 (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 218 293 144956227776 67108869)) (CTree.leaf (Node.win 30 449 1085504 7516192774))) (CTree.node 1 (CTree.leaf (Node.branch 2 [(1, 9), (3, 10), (4, 65), (5, 12), (6, 13), (7, 14), (9, 15)])) (CTree.leaf (Node.win 26 325 1081472 2147483654)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 154 325 137440035040 2147483654)) (CTree.leaf (Node.win 29 258 2228227 1099511628032))) (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 66), (3, 17), (4, 67), (5, 19), (7, 68), (8, 69), (9, 22)])) (CTree.leaf (Node.win 30 385 1085504 7))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 90 385 4296048832 7)) (CTree.leaf (Node.win 29 322 2228227 1108101562560))) (CTree.node 1 (CTree.leaf (Node.branch 6 [(0, 29), (1, 30), (3, 31), (4, 72), (5, 33), (8, 73), (9, 35)])) (CTree.leaf (Node.branch 2 [(1, 24), (3, 25), (4, 71), (5, 27), (6, 28), (7, 74), (9, 37)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 218 257 144956227776 8)) (CTree.leaf (Node.win 218 769 144956227776 9))) (CTree.node 1 (CTree.leaf (Node.branch 0 [(2, 55), (4, 63), (5, 64), (6, 70), (7, 75), (8, 76), (9, 77)])) (CTree.leaf (Node.win 203 260 7516225729 2199023263744)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 66), (3, 17), (4, 67), (5, 19), (7, 68), (8, 21), (9, 22)])) (CTree.leaf (Node.branch 6 [(0, 29), (1, 30), (3, 31), (4, 72), (5, 33), (8, 34), (9, 35)]))) (CTree.node 1 (CTree.leaf (Node.branch 2 [(1, 24), (3, 25), (4, 71), (5, 27), (6, 28), (7, 81), (9, 37)])) (CTree.leaf (Node.branch 0 [(2, 55), (4, 63), (5, 64), (6, 80), (7, 82), (8, 76), (9, 77)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 15 304 32833 4398320189440)) (CTree.leaf (Node.win 15 288 32833 5497826574336))) (CTree.node 1 (CTree.leaf (Node.win 15 496 32833 6742298591232)) (CTree.leaf (Node.win 15 432 32833 7834294026240))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 8 [(1, 78), (2, 79), (3, 83), (4, 84), (5, 85), (6, 86), (7, 87)])) (CTree.leaf (Node.win 250 261 144993976512 2))) (CTree.node 1 (CTree.leaf (Node.win 14 289 33856 268435461)) (CTree.leaf (Node.win 14 257 33856 8)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 14 769 33856 9)) (CTree.leaf (Node.branch 0 [(2, 89), (4, 56), (5, 90), (6, 9), (7, 24), (8, 91), (9, 92)]))) (CTree.node 1 (CTree.leaf (Node.win 28 451 2231296 7516192961)) (CTree.leaf (Node.win 78 289 2147522624 268435461))))))) (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 186 325 137477783776 2147483654)) (CTree.leaf (Node.branch 1 [(0, 13), (3, 17), (4, 18), (5, 19), (7, 96), (8, 69), (9, 22)]))) (CTree.node 1 (CTree.leaf (Node.win 78 257 2147522624 8)) (CTree.leaf (Node.win 78 769 2147522624 9)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 0 [(2, 89), (4, 60), (5, 95), (6, 97), (7, 28), (8, 98), (9, 99)])) (CTree.leaf (Node.win 142 289 68719516736 268435461))) (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 14), (3, 17), (4, 18), (5, 19), (7, 96), (8, 69), (9, 22)])) (CTree.leaf (Node.branch 6 [(0, 29), (1, 30), (3, 31), (4, 32), (5, 33), (8, 73), (9, 35)]))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 142 257 68719516736 8)) (CTree.leaf (Node.win 142 769 68719516736 9))) (CTree.node 1 (CTree.leaf (Node.branch 0 [(2, 89), (4, 61), (5, 101), (6, 102), (7, 103), (8, 104), (9, 105)])) (CTree.leaf (Node.win 540 451 105553118503936 7516192961)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 2 [(1, 93), (3, 94), (4, 58), (5, 59), (6, 100), (7, 106), (9, 107)])) (CTree.leaf (Node.branch 1 [(0, 13), (3, 17), (4, 18), (5, 19), (7, 96), (8, 21), (9, 22)]))) (CTree.node 1 (CTree.leaf (Node.branch 0 [(2, 89), (4, 60), (5, 95), (6, 109), (7, 28), (8, 98), (9, 99)])) (CTree.leaf (Node.branch 1 [(0, 14), (3, 17), (4, 18), (5, 19), (7, 96), (8, 21), (9, 22)])))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 0 [(2, 89), (4, 61), (5, 101), (6, 111), (7, 36), (8, 104), (9, 105)])) (CTree.leaf (Node.branch 2 [(1, 93), (3, 94), (4, 58), (5, 59), (6, 110), (7, 112), (9, 107)]))) (CTree.node 1 (CTree.leaf (Node.branch 8 [(1, 108), (2, 79), (3, 113), (4, 84), (5, 85), (6, 86), (7, 87)])) (CTree.leaf (Node.branch 4 [(0, 45), (1, 88), (3, 47), (6, 48), (7, 49), (8, 114), (9, 51)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 520 263 105553116561408 65)) (CTree.leaf (Node.branch 3 [(0, 43), (2, 44), (5, 52), (6, 53), (7, 54), (8, 115), (9, 116)]))) (CTree.node 1 (CTree.leaf (Node.win 15 816 32833 150633366683648)) (CTree.leaf (Node.win 15 800 32833 185817733529600))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 15 1008 32833 221147066007552)) (CTree.leaf (Node.win 15 944 32833 256323921903616))) (CTree.node 1 (CTree.leaf (Node.win 15 768 32833 291370581360640)) (CTree.leaf (Node.branch 9 [(2, 42), (3, 117), (4, 118), (5, 119), (6, 120), (7, 121), (8, 122)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 29 994 2228227 45259325178048)) (CTree.leaf (Node.win 29 962 2228227 45293651361984))) (CTree.node 1 (CTree.leaf (Node.win 29 962 2228227 45362370838720)) (CTree.leaf (Node.win 29 962 2228227 45396730577088))))))))

private def dagChunk1 : CTree :=
  CTree.node 9 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 7 [(1, 5), (3, 41), (4, 123), (5, 124), (6, 125), (8, 126), (9, 127)])) (CTree.leaf (Node.win 569 262 307363843 1099511636032))) (CTree.node 1 (CTree.leaf (Node.win 568 263 105553423630336 65)) (CTree.leaf (Node.win 15 816 32833 150633400238080)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 15 800 32833 185817767084032)) (CTree.leaf (Node.win 760 263 211217135304704 65))) (CTree.node 1 (CTree.leaf (Node.win 696 263 246393991200768 65)) (CTree.node 1 (CTree.leaf (Node.branch 9 [(2, 42), (3, 130), (4, 131), (5, 132), (6, 133), (7, 134), (8, 122)])) (CTree.leaf (Node.win 15 1008 32833 221147099561984)))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 15 944 32833 256323955458048)) (CTree.leaf (Node.branch 9 [(2, 42), (3, 130), (4, 131), (5, 132), (6, 136), (7, 137), (8, 122)]))) (CTree.node 1 (CTree.leaf (Node.branch 7 [(1, 5), (3, 135), (4, 138), (5, 124), (6, 125), (8, 126), (9, 127)])) (CTree.leaf (Node.win 203 276 7516225729 4398048616448)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 203 292 7516225729 5497625255936)) (CTree.leaf (Node.win 569 324 307363843 6599217258496))) (CTree.node 1 (CTree.leaf (Node.win 569 388 307363843 7765300879360)) (CTree.node 1 (CTree.leaf (Node.branch 8 [(1, 129), (2, 79), (3, 139), (4, 140), (5, 141), (6, 142), (7, 143)])) (CTree.leaf (Node.branch 5 [(0, 0), (3, 1), (4, 2), (6, 3), (7, 4), (8, 128), (9, 144)]))))))

private def proofDAG : CTree :=
  CTree.node 128 (dagChunk0) (dagChunk1)

set_option maxHeartbeats 800000 in
private lemma proofDAG_ok : checkDAG baseN 10 3 8 proofDAG 11 [] 145 = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_28919

theorem PEqualNP.Outside.L_lib_28919 :
    let N : List (List ℕ) := [[1, 3], [2, 6], [0, 8], [1, 4], [2, 5], [1, 2], [2, 7], [0, 2], [0, 9], [0, 1]]
    ∀ M : List (List ℕ), M.length = 10 →
      (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 8 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
    := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_28919.checkDAG_sound (by omega) (by omega) hM 11 [] 145 (by simp) PEqualNP.Outside.L_lib_28919.proofDAG_ok
