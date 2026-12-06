import Mathlib.Data.Finset.Card

set_option maxHeartbeats 600000 in
theorem PEqualNP.Outside.L_lib_30880 : (let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 12], [5, 6], [6, 13], [0, 15], [1, 8], [2, 9], [1, 2], [2, 3], [3, 4], [4, 5], [6, 14], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have P : ∀ v a b : ℕ, v < 16 →
      ∃ w, w ∈ M.getD v [] ∧ w < 16 ∧ w ≠ v ∧ w ≠ a ∧ w ≠ b := by
    intro v a b hv
    by_contra h
    have hsub : (M.getD v []).toFinset ⊆ ({a, b} : Finset ℕ) := by
      intro x hx
      rw [List.mem_toFinset] at hx
      have h1 := (hM v hv).2.1 x hx
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hxa : x = a
      · exact Or.inl hxa
      · by_cases hxb : x = b
        · exact Or.inr hxb
        · exact False.elim (h ⟨x, hx, h1.1, h1.2, hxa, hxb⟩)
    have hcard := Finset.card_le_card hsub
    have h2 : ({a, b} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    have h3 := (hM v hv).2.2
    omega
  let edgesOk (es : List (ℕ × ℕ)) : Prop :=
    es.foldr (fun e acc => e.2 ∈ M.getD e.1 [] ∧ acc) True
  have edgesOk_mem : ∀ es, edgesOk es → ∀ e ∈ es, e.2 ∈ M.getD e.1 [] := by
    intro es h
    induction es with
    | nil => intro _ he; cases he
    | cons hd tl ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | ht
      · exact h.1
      · exact ih h.2 e ht
  let lassoEdges (L : List ℕ) (r : ℕ) : List (ℕ × ℕ) :=
    (List.range L.length).map (fun j => (L.getD j 0, L.getD (if j + 1 < L.length then j + 1 else r) 0))
  let idxStep (k r : ℕ) : ℕ → ℕ :=
    Nat.rec 0 (fun _ j => if j + 1 < k then j + 1 else r)
  have idxStep_lt : ∀ k r i, 0 < k → r < k → idxStep k r i < k := by
    intro k r i hk hr
    induction i with
    | zero => exact hk
    | succ m _ =>
      change (if idxStep k r m + 1 < k then idxStep k r m + 1 else r) < k
      split_ifs with h
      · exact h
      · exact hr
  have getD_mem : ∀ (L : List ℕ) (j : ℕ), j < L.length → L.getD j 0 ∈ L := by
    intro L
    induction L with
    | nil => intro j hj; simp at hj
    | cons a tl ih =>
      intro j hj
      cases j with
      | zero => exact List.mem_cons_self
      | succ j' => exact List.mem_cons_of_mem a (ih j' (Nat.lt_of_succ_lt_succ hj))
  have W : ∀ (pa qb : List ℕ) (r1 r2 : ℕ),
      edgesOk (lassoEdges pa r1) →
      edgesOk (lassoEdges qb r2) →
      (pa.getD 0 0 == 3 && qb.getD 0 0 == 9 &&
       decide (0 < pa.length) && decide (r1 < pa.length) &&
       decide (0 < qb.length) && decide (r2 < qb.length) &&
       pa.all (fun x => qb.all (fun y => x != y))) = true →
      ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 9 ∧
        (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
    intro pa qb r1 r2 hpa hqb hok
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨hp0, hq0⟩, hpl⟩, hr1⟩, hql⟩, hr2⟩, hdisj⟩
    let p : ℕ → ℕ := fun i => pa.getD (idxStep pa.length r1 i) 0
    let q : ℕ → ℕ := fun j => qb.getD (idxStep qb.length r2 j) 0
    refine ⟨p, q, hp0, hq0, ?_, ?_⟩
    · intro i
      have hi := idxStep_lt pa.length r1 i hpl hr1
      have hj := idxStep_lt qb.length r2 i hql hr2
      have em1 : (pa.getD (idxStep pa.length r1 i) 0,
                  pa.getD (if idxStep pa.length r1 i + 1 < pa.length then idxStep pa.length r1 i + 1 else r1) 0) ∈
                 lassoEdges pa r1 :=
        List.mem_map_of_mem (List.mem_range.mpr hi)
      have em2 : (qb.getD (idxStep qb.length r2 i) 0,
                  qb.getD (if idxStep qb.length r2 i + 1 < qb.length then idxStep qb.length r2 i + 1 else r2) 0) ∈
                 lassoEdges qb r2 :=
        List.mem_map_of_mem (List.mem_range.mpr hj)
      exact ⟨edgesOk_mem _ hpa _ em1, edgesOk_mem _ hqb _ em2⟩
    · intro i j
      have hi := idxStep_lt pa.length r1 i hpl hr1
      have hj := idxStep_lt qb.length r2 j hql hr2
      exact hdisj (p i) (getD_mem pa _ hi) (q j) (getD_mem qb _ hj)
  let T : True := trivial
  let no {Q : Prop} {x : ℕ} (h : x ≠ x) : Q := (h rfl).elim
  let bad {Q : Prop} {k : ℕ} (h : k + 16 < 16) : Q := (Nat.not_lt.mpr (Nat.le_add_left 16 k) h).elim
  have e0_1 : 1 ∈ M.getD 0 [] := (hM 0 (by decide)).1 1 (by decide)
  have e0_7 : 7 ∈ M.getD 0 [] := (hM 0 (by decide)).1 7 (by decide)
  have e1_2 : 2 ∈ M.getD 1 [] := (hM 1 (by decide)).1 2 (by decide)
  have e1_10 : 10 ∈ M.getD 1 [] := (hM 1 (by decide)).1 10 (by decide)
  have e2_3 : 3 ∈ M.getD 2 [] := (hM 2 (by decide)).1 3 (by decide)
  have e2_11 : 11 ∈ M.getD 2 [] := (hM 2 (by decide)).1 11 (by decide)
  have e3_4 : 4 ∈ M.getD 3 [] := (hM 3 (by decide)).1 4 (by decide)
  have e3_12 : 12 ∈ M.getD 3 [] := (hM 3 (by decide)).1 12 (by decide)
  have e4_5 : 5 ∈ M.getD 4 [] := (hM 4 (by decide)).1 5 (by decide)
  have e4_6 : 6 ∈ M.getD 4 [] := (hM 4 (by decide)).1 6 (by decide)
  have e5_6 : 6 ∈ M.getD 5 [] := (hM 5 (by decide)).1 6 (by decide)
  have e5_13 : 13 ∈ M.getD 5 [] := (hM 5 (by decide)).1 13 (by decide)
  have e6_0 : 0 ∈ M.getD 6 [] := (hM 6 (by decide)).1 0 (by decide)
  have e6_15 : 15 ∈ M.getD 6 [] := (hM 6 (by decide)).1 15 (by decide)
  have e7_1 : 1 ∈ M.getD 7 [] := (hM 7 (by decide)).1 1 (by decide)
  have e7_8 : 8 ∈ M.getD 7 [] := (hM 7 (by decide)).1 8 (by decide)
  have e8_2 : 2 ∈ M.getD 8 [] := (hM 8 (by decide)).1 2 (by decide)
  have e8_9 : 9 ∈ M.getD 8 [] := (hM 8 (by decide)).1 9 (by decide)
  have e9_1 : 1 ∈ M.getD 9 [] := (hM 9 (by decide)).1 1 (by decide)
  have e9_2 : 2 ∈ M.getD 9 [] := (hM 9 (by decide)).1 2 (by decide)
  have e10_2 : 2 ∈ M.getD 10 [] := (hM 10 (by decide)).1 2 (by decide)
  have e10_3 : 3 ∈ M.getD 10 [] := (hM 10 (by decide)).1 3 (by decide)
  have e11_3 : 3 ∈ M.getD 11 [] := (hM 11 (by decide)).1 3 (by decide)
  have e11_4 : 4 ∈ M.getD 11 [] := (hM 11 (by decide)).1 4 (by decide)
  have e12_4 : 4 ∈ M.getD 12 [] := (hM 12 (by decide)).1 4 (by decide)
  have e12_5 : 5 ∈ M.getD 12 [] := (hM 12 (by decide)).1 5 (by decide)
  have e13_6 : 6 ∈ M.getD 13 [] := (hM 13 (by decide)).1 6 (by decide)
  have e13_14 : 14 ∈ M.getD 13 [] := (hM 13 (by decide)).1 14 (by decide)
  have e14_0 : 0 ∈ M.getD 14 [] := (hM 14 (by decide)).1 0 (by decide)
  have e14_6 : 6 ∈ M.getD 14 [] := (hM 14 (by decide)).1 6 (by decide)
  have e15_0 : 0 ∈ M.getD 15 [] := (hM 15 (by decide)).1 0 (by decide)
  have e15_1 : 1 ∈ M.getD 15 [] := (hM 15 (by decide)).1 1 (by decide)
  exact (
match P 11 3 4 (by decide) with
| ⟨w,hw,hl,hv,ha,hb⟩ => match w,hw,hl,hv,ha,hb with
| 0,h1,_,_,_,_ => (W [3,12,5,6,15,1,10] [9,2,11,0,7,8] 0 1 ⟨e3_12,e12_5,e5_6,e6_15,e15_1,e1_10,e10_3,T⟩ ⟨e9_2,e2_11,h1,e0_7,e7_8,e8_2,T⟩ rfl)
| 1,h1,_,_,_,_ => (match P 15 0 1 (by decide) with
| ⟨w,hw,hl,hv,ha,hb⟩ => match w,hw,hl,hv,ha,hb with
| 0,_,_,_,h,_ => no h
| 1,_,_,_,_,h => no h
| 2,h2,_,_,_,_ => (W [3,12,5,13,14,0,1,10] [9,2,11,4,6,15] 0 1 ⟨e3_12,e12_5,e5_13,e13_14,e14_0,e0_1,e1_10,e10_3,T⟩ ⟨e9_2,e2_11,e11_4,e4_6,e6_15,h2,T⟩ rfl)
| 3,h2,_,_,_,_ => (W [3,12,5,6,15] [9,1,2,11] 0 1 ⟨e3_12,e12_5,e5_6,e6_15,h2,T⟩ ⟨e9_1,e1_2,e2_11,h1,T⟩ rfl)
| 4,h2,_,_,_,_ => (W [3,4,6,15] [9,1,2,11] 1 1 ⟨e3_4,e4_6,e6_15,h2,T⟩ ⟨e9_1,e1_2,e2_11,h1,T⟩ rfl)
| 5,h2,_,_,_,_ => (W [3,12,5,6,15] [9,1,2,11] 2 1 ⟨e3_12,e12_5,e5_6,e6_15,h2,T⟩ ⟨e9_1,e1_2,e2_11,h1,T⟩ rfl)
| 6,h2,_,_,_,_ => (W [3,12,5,6,15] [9,1,2,11] 3 1 ⟨e3_12,e12_5,e5_6,e6_15,h2,T⟩ ⟨e9_1,e1_2,e2_11,h1,T⟩ rfl)
| 7,h2,_,_,_,_ => (W [3,12,5,13,14,0,1,10] [9,2,11,4,6,15,7,8] 0 1 ⟨e3_12,e12_5,e5_13,e13_14,e14_0,e0_1,e1_10,e10_3,T⟩ ⟨e9_2,e2_11,e11_4,e4_6,e6_15,h2,e7_8,e8_2,T⟩ rfl)
| 8,h2,_,_,_,_ => (W [3,12,5,13,14,0,1,10] [9,2,11,4,6,15,8] 0 1 ⟨e3_12,e12_5,e5_13,e13_14,e14_0,e0_1,e1_10,e10_3,T⟩ ⟨e9_2,e2_11,e11_4,e4_6,e6_15,h2,e8_2,T⟩ rfl)
| 9,h2,_,_,_,_ => (W [3,12,5,13,14,0,1,10] [9,2,11,4,6,15] 0 0 ⟨e3_12,e12_5,e5_13,e13_14,e14_0,e0_1,e1_10,e10_3,T⟩ ⟨e9_2,e2_11,e11_4,e4_6,e6_15,h2,T⟩ rfl)
| 10,h2,_,_,_,_ => (W [3,12,5,6,15,10] [9,1,2,11] 0 1 ⟨e3_12,e12_5,e5_6,e6_15,h2,e10_3,T⟩ ⟨e9_1,e1_2,e2_11,h1,T⟩ rfl)
| 11,h2,_,_,_,_ => (W [3,12,5,13,14,0,1,10] [9,2,11,4,6,15] 0 2 ⟨e3_12,e12_5,e5_13,e13_14,e14_0,e0_1,e1_10,e10_3,T⟩ ⟨e9_2,e2_11,e11_4,e4_6,e6_15,h2,T⟩ rfl)
| 12,h2,_,_,_,_ => (W [3,12,5,6,15] [9,1,2,11] 1 1 ⟨e3_12,e12_5,e5_6,e6_15,h2,T⟩ ⟨e9_1,e1_2,e2_11,h1,T⟩ rfl)
| 13,h2,_,_,_,_ => (W [3,12,5,6,15,13] [9,1,2,11] 3 1 ⟨e3_12,e12_5,e5_6,e6_15,h2,e13_6,T⟩ ⟨e9_1,e1_2,e2_11,h1,T⟩ rfl)
| 14,h2,_,_,_,_ => (W [3,12,5,6,15,14] [9,1,2,11] 3 1 ⟨e3_12,e12_5,e5_6,e6_15,h2,e14_6,T⟩ ⟨e9_1,e1_2,e2_11,h1,T⟩ rfl)
| 15,_,_,h,_,_ => no h
| _+16,_,h,_,_,_ => bad h)
| 2,h1,_,_,_,_ => (W [3,12,5,6,15,1,10] [9,2,11] 0 1 ⟨e3_12,e12_5,e5_6,e6_15,e15_1,e1_10,e10_3,T⟩ ⟨e9_2,e2_11,h1,T⟩ rfl)
| 3,_,_,_,h,_ => no h
| 4,_,_,_,_,h => no h
| 5,h1,_,_,_,_ => (W [3,4,6,15,1,10] [9,2,11,5,13,14,0,7,8] 0 1 ⟨e3_4,e4_6,e6_15,e15_1,e1_10,e10_3,T⟩ ⟨e9_2,e2_11,h1,e5_13,e13_14,e14_0,e0_7,e7_8,e8_2,T⟩ rfl)
| 6,h1,_,_,_,_ => (match P 4 5 6 (by decide) with
| ⟨w,hw,hl,hv,ha,hb⟩ => match w,hw,hl,hv,ha,hb with
| 0,h2,_,_,_,_ => (W [3,12,5,6,15,1,10] [9,2,11,4,0,7,8] 0 1 ⟨e3_12,e12_5,e5_6,e6_15,e15_1,e1_10,e10_3,T⟩ ⟨e9_2,e2_11,e11_4,h2,e0_7,e7_8,e8_2,T⟩ rfl)
| 1,h2,_,_,_,_ => (W [3,4,1,10] [9,2,11,6,0,7,8] 0 1 ⟨e3_4,h2,e1_10,e10_3,T⟩ ⟨e9_2,e2_11,h1,e6_0,e0_7,e7_8,e8_2,T⟩ rfl)
| 2,h2,_,_,_,_ => (W [3,12,5,6,15,1,10] [9,2,11,4] 0 1 ⟨e3_12,e12_5,e5_6,e6_15,e15_1,e1_10,e10_3,T⟩ ⟨e9_2,e2_11,e11_4,h2,T⟩ rfl)
| 3,h2,_,_,_,_ => (W [3,4] [9,1,2,11,6,15] 0 1 ⟨e3_4,h2,T⟩ ⟨e9_1,e1_2,e2_11,h1,e6_15,e15_1,T⟩ rfl)
| 4,_,_,h,_,_ => no h
| 5,_,_,_,h,_ => no h
| 6,_,_,_,_,h => no h
| 7,h2,_,_,_,_ => (W [3,12,5,6,15,1,10] [9,2,11,4,7,8] 0 1 ⟨e3_12,e12_5,e5_6,e6_15,e15_1,e1_10,e10_3,T⟩ ⟨e9_2,e2_11,e11_4,h2,e7_8,e8_2,T⟩ rfl)
| 8,h2,_,_,_,_ => (W [3,12,5,6,15,1,10] [9,2,11,4,8] 0 1 ⟨e3_12,e12_5,e5_6,e6_15,e15_1,e1_10,e10_3,T⟩ ⟨e9_2,e2_11,e11_4,h2,e8_2,T⟩ rfl)
| 9,h2,_,_,_,_ => (W [3,12,5,6,15,1,10] [9,2,11,4] 0 0 ⟨e3_12,e12_5,e5_6,e6_15,e15_1,e1_10,e10_3,T⟩ ⟨e9_2,e2_11,e11_4,h2,T⟩ rfl)
| 10,h2,_,_,_,_ => (W [3,4,10] [9,1,2,11,6,15] 0 1 ⟨e3_4,h2,e10_3,T⟩ ⟨e9_1,e1_2,e2_11,h1,e6_15,e15_1,T⟩ rfl)
| 11,h2,_,_,_,_ => (W [3,12,5,6,15,1,10] [9,2,11,4] 0 2 ⟨e3_12,e12_5,e5_6,e6_15,e15_1,e1_10,e10_3,T⟩ ⟨e9_2,e2_11,e11_4,h2,T⟩ rfl)
| 12,h2,_,_,_,_ => (W [3,4,12] [9,1,2,11,6,15] 1 1 ⟨e3_4,h2,e12_4,T⟩ ⟨e9_1,e1_2,e2_11,h1,e6_15,e15_1,T⟩ rfl)
| 13,h2,_,_,_,_ => (W [3,12,5,6,15,1,10] [9,2,11,4,13,14,0,7,8] 0 1 ⟨e3_12,e12_5,e5_6,e6_15,e15_1,e1_10,e10_3,T⟩ ⟨e9_2,e2_11,e11_4,h2,e13_14,e14_0,e0_7,e7_8,e8_2,T⟩ rfl)
| 14,h2,_,_,_,_ => (W [3,12,5,6,15,1,10] [9,2,11,4,14,0,7,8] 0 1 ⟨e3_12,e12_5,e5_6,e6_15,e15_1,e1_10,e10_3,T⟩ ⟨e9_2,e2_11,e11_4,h2,e14_0,e0_7,e7_8,e8_2,T⟩ rfl)
| 15,h2,_,_,_,_ => (W [3,4,15,1,10] [9,2,11,6,0,7,8] 0 1 ⟨e3_4,h2,e15_1,e1_10,e10_3,T⟩ ⟨e9_2,e2_11,h1,e6_0,e0_7,e7_8,e8_2,T⟩ rfl)
| _+16,_,h,_,_,_ => bad h)
| 7,h1,_,_,_,_ => (W [3,12,5,6,15,1,10] [9,2,11,7,8] 0 1 ⟨e3_12,e12_5,e5_6,e6_15,e15_1,e1_10,e10_3,T⟩ ⟨e9_2,e2_11,h1,e7_8,e8_2,T⟩ rfl)
| 8,h1,_,_,_,_ => (W [3,12,5,6,15,1,10] [9,2,11,8] 0 1 ⟨e3_12,e12_5,e5_6,e6_15,e15_1,e1_10,e10_3,T⟩ ⟨e9_2,e2_11,h1,e8_2,T⟩ rfl)
| 9,h1,_,_,_,_ => (W [3,12,5,6,15,1,10] [9,2,11] 0 0 ⟨e3_12,e12_5,e5_6,e6_15,e15_1,e1_10,e10_3,T⟩ ⟨e9_2,e2_11,h1,T⟩ rfl)
| 10,h1,_,_,_,_ => (match P 1 2 10 (by decide) with
| ⟨w,hw,hl,hv,ha,hb⟩ => match w,hw,hl,hv,ha,hb with
| 0,h2,_,_,_,_ => (W [3,12,5,6,0,1] [9,2,11,10] 4 1 ⟨e3_12,e12_5,e5_6,e6_0,e0_1,h2,T⟩ ⟨e9_2,e2_11,h1,e10_2,T⟩ rfl)
| 1,_,_,h,_,_ => no h
| 2,_,_,_,h,_ => no h
| 3,h2,_,_,_,_ => (W [3,12,5,6,15,1] [9,2,11,10] 0 1 ⟨e3_12,e12_5,e5_6,e6_15,e15_1,h2,T⟩ ⟨e9_2,e2_11,h1,e10_2,T⟩ rfl)
| 4,h2,_,_,_,_ => (W [3,4,5,6,15,1] [9,2,11,10] 1 1 ⟨e3_4,e4_5,e5_6,e6_15,e15_1,h2,T⟩ ⟨e9_2,e2_11,h1,e10_2,T⟩ rfl)
| 5,h2,_,_,_,_ => (W [3,12,5,13,14,0,1] [9,2,11,10] 2 1 ⟨e3_12,e12_5,e5_13,e13_14,e14_0,e0_1,h2,T⟩ ⟨e9_2,e2_11,h1,e10_2,T⟩ rfl)
| 6,h2,_,_,_,_ => (W [3,12,5,6,15,1] [9,2,11,10] 3 1 ⟨e3_12,e12_5,e5_6,e6_15,e15_1,h2,T⟩ ⟨e9_2,e2_11,h1,e10_2,T⟩ rfl)
| 7,h2,_,_,_,_ => (W [3,12,5,13,14,0,1,7] [9,2,11,10] 6 1 ⟨e3_12,e12_5,e5_13,e13_14,e14_0,e0_1,h2,e7_1,T⟩ ⟨e9_2,e2_11,h1,e10_2,T⟩ rfl)
| 8,h2,_,_,_,_ => (match P 15 0 1 (by decide) with
| ⟨w,hw,hl,hv,ha,hb⟩ => match w,hw,hl,hv,ha,hb with
| 0,_,_,_,h,_ => no h
| 1,_,_,_,_,h => no h
| 2,h3,_,_,_,_ => (W [3,12,5,6,15,2] [9,1,8] 0 0 ⟨e3_12,e12_5,e5_6,e6_15,h3,e2_3,T⟩ ⟨e9_1,h2,e8_9,T⟩ rfl)
| 3,h3,_,_,_,_ => (W [3,12,5,6,15] [9,1,8] 0 0 ⟨e3_12,e12_5,e5_6,e6_15,h3,T⟩ ⟨e9_1,h2,e8_9,T⟩ rfl)
| 4,h3,_,_,_,_ => (W [3,4,6,15] [9,1,8] 1 0 ⟨e3_4,e4_6,e6_15,h3,T⟩ ⟨e9_1,h2,e8_9,T⟩ rfl)
| 5,h3,_,_,_,_ => (W [3,12,5,6,15] [9,1,8] 2 0 ⟨e3_12,e12_5,e5_6,e6_15,h3,T⟩ ⟨e9_1,h2,e8_9,T⟩ rfl)
| 6,h3,_,_,_,_ => (W [3,12,5,6,15] [9,1,8] 3 0 ⟨e3_12,e12_5,e5_6,e6_15,h3,T⟩ ⟨e9_1,h2,e8_9,T⟩ rfl)
| 7,h3,_,_,_,_ => (W [3,12,5,13,14,0,1,10] [9,2,11,4,6,15,7,8] 0 1 ⟨e3_12,e12_5,e5_13,e13_14,e14_0,e0_1,e1_10,e10_3,T⟩ ⟨e9_2,e2_11,e11_4,e4_6,e6_15,h3,e7_8,e8_2,T⟩ rfl)
| 8,h3,_,_,_,_ => (W [3,12,5,13,14,0,1,10] [9,2,11,4,6,15,8] 0 1 ⟨e3_12,e12_5,e5_13,e13_14,e14_0,e0_1,e1_10,e10_3,T⟩ ⟨e9_2,e2_11,e11_4,e4_6,e6_15,h3,e8_2,T⟩ rfl)
| 9,h3,_,_,_,_ => (W [3,12,5,13,14,0,1,10] [9,2,11,4,6,15] 0 0 ⟨e3_12,e12_5,e5_13,e13_14,e14_0,e0_1,e1_10,e10_3,T⟩ ⟨e9_2,e2_11,e11_4,e4_6,e6_15,h3,T⟩ rfl)
| 10,h3,_,_,_,_ => (W [3,12,5,6,15,10] [9,1,8] 0 0 ⟨e3_12,e12_5,e5_6,e6_15,h3,e10_3,T⟩ ⟨e9_1,h2,e8_9,T⟩ rfl)
| 11,h3,_,_,_,_ => (W [3,12,5,6,15,11] [9,1,8] 0 0 ⟨e3_12,e12_5,e5_6,e6_15,h3,e11_3,T⟩ ⟨e9_1,h2,e8_9,T⟩ rfl)
| 12,h3,_,_,_,_ => (W [3,12,5,6,15] [9,1,8] 1 0 ⟨e3_12,e12_5,e5_6,e6_15,h3,T⟩ ⟨e9_1,h2,e8_9,T⟩ rfl)
| 13,h3,_,_,_,_ => (W [3,12,5,6,15,13] [9,1,8] 3 0 ⟨e3_12,e12_5,e5_6,e6_15,h3,e13_6,T⟩ ⟨e9_1,h2,e8_9,T⟩ rfl)
| 14,h3,_,_,_,_ => (W [3,12,5,6,15,14] [9,1,8] 3 0 ⟨e3_12,e12_5,e5_6,e6_15,h3,e14_6,T⟩ ⟨e9_1,h2,e8_9,T⟩ rfl)
| 15,_,_,h,_,_ => no h
| _+16,_,h,_,_,_ => bad h)
| 9,h2,_,_,_,_ => (W [3,4,6,0,7,8,2] [9,1] 0 0 ⟨e3_4,e4_6,e6_0,e0_7,e7_8,e8_2,e2_3,T⟩ ⟨e9_1,h2,T⟩ rfl)
| 10,_,_,_,_,h => no h
| 11,h2,_,_,_,_ => (W [3,12,5,13,14,0,7,8,2] [9,1,11,4,6,15] 0 1 ⟨e3_12,e12_5,e5_13,e13_14,e14_0,e0_7,e7_8,e8_2,e2_3,T⟩ ⟨e9_1,h2,e11_4,e4_6,e6_15,e15_1,T⟩ rfl)
| 12,h2,_,_,_,_ => (W [3,12,5,6,15,1] [9,2,11,10] 1 1 ⟨e3_12,e12_5,e5_6,e6_15,e15_1,h2,T⟩ ⟨e9_2,e2_11,h1,e10_2,T⟩ rfl)
| 13,h2,_,_,_,_ => (W [3,12,5,6,15,1,13] [9,2,11,10] 3 1 ⟨e3_12,e12_5,e5_6,e6_15,e15_1,h2,e13_6,T⟩ ⟨e9_2,e2_11,h1,e10_2,T⟩ rfl)
| 14,h2,_,_,_,_ => (W [3,12,5,6,15,1,14] [9,2,11,10] 3 1 ⟨e3_12,e12_5,e5_6,e6_15,e15_1,h2,e14_6,T⟩ ⟨e9_2,e2_11,h1,e10_2,T⟩ rfl)
| 15,h2,_,_,_,_ => (W [3,12,5,6,15,1] [9,2,11,10] 4 1 ⟨e3_12,e12_5,e5_6,e6_15,e15_1,h2,T⟩ ⟨e9_2,e2_11,h1,e10_2,T⟩ rfl)
| _+16,_,h,_,_,_ => bad h)
| 11,_,_,h,_,_ => no h
| 12,h1,_,_,_,_ => (W [3,4,6,15,1,10] [9,2,11,12,5,13,14,0,7,8] 0 1 ⟨e3_4,e4_6,e6_15,e15_1,e1_10,e10_3,T⟩ ⟨e9_2,e2_11,h1,e12_5,e5_13,e13_14,e14_0,e0_7,e7_8,e8_2,T⟩ rfl)
| 13,h1,_,_,_,_ => (W [3,12,5,6,15,1,10] [9,2,11,13,14,0,7,8] 0 1 ⟨e3_12,e12_5,e5_6,e6_15,e15_1,e1_10,e10_3,T⟩ ⟨e9_2,e2_11,h1,e13_14,e14_0,e0_7,e7_8,e8_2,T⟩ rfl)
| 14,h1,_,_,_,_ => (W [3,12,5,6,15,1,10] [9,2,11,14,0,7,8] 0 1 ⟨e3_12,e12_5,e5_6,e6_15,e15_1,e1_10,e10_3,T⟩ ⟨e9_2,e2_11,h1,e14_0,e0_7,e7_8,e8_2,T⟩ rfl)
| 15,h1,_,_,_,_ => (match P 6 0 15 (by decide) with
| ⟨w,hw,hl,hv,ha,hb⟩ => match w,hw,hl,hv,ha,hb with
| 0,_,_,_,h,_ => no h
| 1,h2,_,_,_,_ => (W [3,12,5,6,1,10] [9,2,11,15,0,7,8] 0 1 ⟨e3_12,e12_5,e5_6,h2,e1_10,e10_3,T⟩ ⟨e9_2,e2_11,h1,e15_0,e0_7,e7_8,e8_2,T⟩ rfl)
| 2,h2,_,_,_,_ => (W [3,12,5,13,14,0,1,10] [9,2,11,4,6] 0 1 ⟨e3_12,e12_5,e5_13,e13_14,e14_0,e0_1,e1_10,e10_3,T⟩ ⟨e9_2,e2_11,e11_4,e4_6,h2,T⟩ rfl)
| 3,h2,_,_,_,_ => (W [3,4,6] [9,1,2,11,15] 0 1 ⟨e3_4,e4_6,h2,T⟩ ⟨e9_1,e1_2,e2_11,h1,e15_1,T⟩ rfl)
| 4,h2,_,_,_,_ => (W [3,4,6] [9,1,2,11,15] 1 1 ⟨e3_4,e4_6,h2,T⟩ ⟨e9_1,e1_2,e2_11,h1,e15_1,T⟩ rfl)
| 5,h2,_,_,_,_ => (W [3,4,5,6] [9,1,2,11,15] 2 1 ⟨e3_4,e4_5,e5_6,h2,T⟩ ⟨e9_1,e1_2,e2_11,h1,e15_1,T⟩ rfl)
| 6,_,_,h,_,_ => no h
| 7,h2,_,_,_,_ => (W [3,12,5,13,14,0,1,10] [9,2,11,4,6,7,8] 0 1 ⟨e3_12,e12_5,e5_13,e13_14,e14_0,e0_1,e1_10,e10_3,T⟩ ⟨e9_2,e2_11,e11_4,e4_6,h2,e7_8,e8_2,T⟩ rfl)
| 8,h2,_,_,_,_ => (W [3,12,5,13,14,0,1,10] [9,2,11,4,6,8] 0 1 ⟨e3_12,e12_5,e5_13,e13_14,e14_0,e0_1,e1_10,e10_3,T⟩ ⟨e9_2,e2_11,e11_4,e4_6,h2,e8_2,T⟩ rfl)
| 9,h2,_,_,_,_ => (W [3,12,5,13,14,0,1,10] [9,2,11,4,6] 0 0 ⟨e3_12,e12_5,e5_13,e13_14,e14_0,e0_1,e1_10,e10_3,T⟩ ⟨e9_2,e2_11,e11_4,e4_6,h2,T⟩ rfl)
| 10,h2,_,_,_,_ => (W [3,4,6,10] [9,1,2,11,15] 0 1 ⟨e3_4,e4_6,h2,e10_3,T⟩ ⟨e9_1,e1_2,e2_11,h1,e15_1,T⟩ rfl)
| 11,h2,_,_,_,_ => (W [3,12,5,13,14,0,1,10] [9,2,11,4,6] 0 2 ⟨e3_12,e12_5,e5_13,e13_14,e14_0,e0_1,e1_10,e10_3,T⟩ ⟨e9_2,e2_11,e11_4,e4_6,h2,T⟩ rfl)
| 12,h2,_,_,_,_ => (W [3,4,5,6,12] [9,1,2,11,15] 1 1 ⟨e3_4,e4_5,e5_6,h2,e12_4,T⟩ ⟨e9_1,e1_2,e2_11,h1,e15_1,T⟩ rfl)
| 13,h2,_,_,_,_ => (W [3,12,5,6,13] [9,1,2,11,15] 3 1 ⟨e3_12,e12_5,e5_6,h2,e13_6,T⟩ ⟨e9_1,e1_2,e2_11,h1,e15_1,T⟩ rfl)
| 14,h2,_,_,_,_ => (W [3,12,5,6,14] [9,1,2,11,15] 3 1 ⟨e3_12,e12_5,e5_6,h2,e14_6,T⟩ ⟨e9_1,e1_2,e2_11,h1,e15_1,T⟩ rfl)
| 15,_,_,_,_,h => no h
| _+16,_,h,_,_,_ => bad h)
| _+16,_,h,_,_,_ => bad h
  )
