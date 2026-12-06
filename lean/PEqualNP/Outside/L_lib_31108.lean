import Mathlib.Data.Finset.Card

set_option maxHeartbeats 600000 in
theorem PEqualNP.Outside.L_lib_31108 : (let N : List (List ℕ) := [[3, 4], [27, 28], [36, 37], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 8, 9], [2, 9, 10], [1, 10, 11], [2, 11, 12], [1, 12, 13], [2, 13, 14], [1, 14, 15], [2, 15, 16], [1, 16, 17], [2, 17, 18], [1, 18, 19], [2, 19, 20], [1, 20, 21], [2, 21, 22], [1, 22, 23], [2, 23, 24], [1, 24, 25], [2, 25, 26], [1, 2, 26], [1, 2], [2, 28, 29], [0, 29, 30], [2, 30, 31], [0, 31, 32], [2, 32, 33], [0, 33, 34], [2, 34, 35], [0, 2, 35], [0, 2], [0, 37, 38], [1, 38, 39], [0, 1, 39], [0, 1]]
∀ M : List (List ℕ), M.length = 40 →
  (∀ v : ℕ, v < 40 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 40 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 21 ∧ q 0 = 24 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have P : ∀ v a b : ℕ, v < 40 →
      ∃ w, w ∈ M.getD v [] ∧ w < 40 ∧ w ≠ v ∧ w ≠ a ∧ w ≠ b := by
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
      (pa.getD 0 0 == 21 && qb.getD 0 0 == 24 &&
       decide (0 < pa.length) && decide (r1 < pa.length) &&
       decide (0 < qb.length) && decide (r2 < qb.length) &&
       pa.all (fun x => qb.all (fun y => x != y))) = true →
      ∃ p q : ℕ → ℕ, p 0 = 21 ∧ q 0 = 24 ∧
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
  let bad {Q : Prop} {k : ℕ} (h : k + 40 < 40) : Q := (Nat.not_lt.mpr (Nat.le_add_left 40 k) h).elim
  have e0_3 : 3 ∈ M.getD 0 [] := (hM 0 (by decide)).1 3 (by decide)
  have e0_4 : 4 ∈ M.getD 0 [] := (hM 0 (by decide)).1 4 (by decide)
  have e1_27 : 27 ∈ M.getD 1 [] := (hM 1 (by decide)).1 27 (by decide)
  have e1_28 : 28 ∈ M.getD 1 [] := (hM 1 (by decide)).1 28 (by decide)
  have e2_36 : 36 ∈ M.getD 2 [] := (hM 2 (by decide)).1 36 (by decide)
  have e2_37 : 37 ∈ M.getD 2 [] := (hM 2 (by decide)).1 37 (by decide)
  have e3_1 : 1 ∈ M.getD 3 [] := (hM 3 (by decide)).1 1 (by decide)
  have e3_5 : 5 ∈ M.getD 3 [] := (hM 3 (by decide)).1 5 (by decide)
  have e4_5 : 5 ∈ M.getD 4 [] := (hM 4 (by decide)).1 5 (by decide)
  have e4_6 : 6 ∈ M.getD 4 [] := (hM 4 (by decide)).1 6 (by decide)
  have e5_1 : 1 ∈ M.getD 5 [] := (hM 5 (by decide)).1 1 (by decide)
  have e5_7 : 7 ∈ M.getD 5 [] := (hM 5 (by decide)).1 7 (by decide)
  have e6_7 : 7 ∈ M.getD 6 [] := (hM 6 (by decide)).1 7 (by decide)
  have e6_8 : 8 ∈ M.getD 6 [] := (hM 6 (by decide)).1 8 (by decide)
  have e7_1 : 1 ∈ M.getD 7 [] := (hM 7 (by decide)).1 1 (by decide)
  have e7_9 : 9 ∈ M.getD 7 [] := (hM 7 (by decide)).1 9 (by decide)
  have e8_9 : 9 ∈ M.getD 8 [] := (hM 8 (by decide)).1 9 (by decide)
  have e8_10 : 10 ∈ M.getD 8 [] := (hM 8 (by decide)).1 10 (by decide)
  have e9_1 : 1 ∈ M.getD 9 [] := (hM 9 (by decide)).1 1 (by decide)
  have e9_11 : 11 ∈ M.getD 9 [] := (hM 9 (by decide)).1 11 (by decide)
  have e10_12 : 12 ∈ M.getD 10 [] := (hM 10 (by decide)).1 12 (by decide)
  have e11_12 : 12 ∈ M.getD 11 [] := (hM 11 (by decide)).1 12 (by decide)
  have e11_13 : 13 ∈ M.getD 11 [] := (hM 11 (by decide)).1 13 (by decide)
  have e12_14 : 14 ∈ M.getD 12 [] := (hM 12 (by decide)).1 14 (by decide)
  have e13_14 : 14 ∈ M.getD 13 [] := (hM 13 (by decide)).1 14 (by decide)
  have e13_15 : 15 ∈ M.getD 13 [] := (hM 13 (by decide)).1 15 (by decide)
  have e14_16 : 16 ∈ M.getD 14 [] := (hM 14 (by decide)).1 16 (by decide)
  have e15_16 : 16 ∈ M.getD 15 [] := (hM 15 (by decide)).1 16 (by decide)
  have e15_17 : 17 ∈ M.getD 15 [] := (hM 15 (by decide)).1 17 (by decide)
  have e16_18 : 18 ∈ M.getD 16 [] := (hM 16 (by decide)).1 18 (by decide)
  have e17_18 : 18 ∈ M.getD 17 [] := (hM 17 (by decide)).1 18 (by decide)
  have e17_19 : 19 ∈ M.getD 17 [] := (hM 17 (by decide)).1 19 (by decide)
  have e18_19 : 19 ∈ M.getD 18 [] := (hM 18 (by decide)).1 19 (by decide)
  have e18_20 : 20 ∈ M.getD 18 [] := (hM 18 (by decide)).1 20 (by decide)
  have e19_20 : 20 ∈ M.getD 19 [] := (hM 19 (by decide)).1 20 (by decide)
  have e19_21 : 21 ∈ M.getD 19 [] := (hM 19 (by decide)).1 21 (by decide)
  have e20_21 : 21 ∈ M.getD 20 [] := (hM 20 (by decide)).1 21 (by decide)
  have e20_22 : 22 ∈ M.getD 20 [] := (hM 20 (by decide)).1 22 (by decide)
  have e21_1 : 1 ∈ M.getD 21 [] := (hM 21 (by decide)).1 1 (by decide)
  have e21_22 : 22 ∈ M.getD 21 [] := (hM 21 (by decide)).1 22 (by decide)
  have e22_23 : 23 ∈ M.getD 22 [] := (hM 22 (by decide)).1 23 (by decide)
  have e22_24 : 24 ∈ M.getD 22 [] := (hM 22 (by decide)).1 24 (by decide)
  have e23_24 : 24 ∈ M.getD 23 [] := (hM 23 (by decide)).1 24 (by decide)
  have e23_25 : 25 ∈ M.getD 23 [] := (hM 23 (by decide)).1 25 (by decide)
  have e24_2 : 2 ∈ M.getD 24 [] := (hM 24 (by decide)).1 2 (by decide)
  have e24_25 : 25 ∈ M.getD 24 [] := (hM 24 (by decide)).1 25 (by decide)
  have e25_26 : 26 ∈ M.getD 25 [] := (hM 25 (by decide)).1 26 (by decide)
  have e27_2 : 2 ∈ M.getD 27 [] := (hM 27 (by decide)).1 2 (by decide)
  have e27_29 : 29 ∈ M.getD 27 [] := (hM 27 (by decide)).1 29 (by decide)
  have e28_0 : 0 ∈ M.getD 28 [] := (hM 28 (by decide)).1 0 (by decide)
  have e28_29 : 29 ∈ M.getD 28 [] := (hM 28 (by decide)).1 29 (by decide)
  have e28_30 : 30 ∈ M.getD 28 [] := (hM 28 (by decide)).1 30 (by decide)
  have e29_2 : 2 ∈ M.getD 29 [] := (hM 29 (by decide)).1 2 (by decide)
  have e29_30 : 30 ∈ M.getD 29 [] := (hM 29 (by decide)).1 30 (by decide)
  have e29_31 : 31 ∈ M.getD 29 [] := (hM 29 (by decide)).1 31 (by decide)
  have e30_0 : 0 ∈ M.getD 30 [] := (hM 30 (by decide)).1 0 (by decide)
  have e30_31 : 31 ∈ M.getD 30 [] := (hM 30 (by decide)).1 31 (by decide)
  have e30_32 : 32 ∈ M.getD 30 [] := (hM 30 (by decide)).1 32 (by decide)
  have e31_2 : 2 ∈ M.getD 31 [] := (hM 31 (by decide)).1 2 (by decide)
  have e31_32 : 32 ∈ M.getD 31 [] := (hM 31 (by decide)).1 32 (by decide)
  have e31_33 : 33 ∈ M.getD 31 [] := (hM 31 (by decide)).1 33 (by decide)
  have e32_0 : 0 ∈ M.getD 32 [] := (hM 32 (by decide)).1 0 (by decide)
  have e32_34 : 34 ∈ M.getD 32 [] := (hM 32 (by decide)).1 34 (by decide)
  have e33_34 : 34 ∈ M.getD 33 [] := (hM 33 (by decide)).1 34 (by decide)
  have e33_35 : 35 ∈ M.getD 33 [] := (hM 33 (by decide)).1 35 (by decide)
  have e34_0 : 0 ∈ M.getD 34 [] := (hM 34 (by decide)).1 0 (by decide)
  have e34_2 : 2 ∈ M.getD 34 [] := (hM 34 (by decide)).1 2 (by decide)
  have e35_0 : 0 ∈ M.getD 35 [] := (hM 35 (by decide)).1 0 (by decide)
  have e36_0 : 0 ∈ M.getD 36 [] := (hM 36 (by decide)).1 0 (by decide)
  have e36_38 : 38 ∈ M.getD 36 [] := (hM 36 (by decide)).1 38 (by decide)
  have e37_1 : 1 ∈ M.getD 37 [] := (hM 37 (by decide)).1 1 (by decide)
  have e37_39 : 39 ∈ M.getD 37 [] := (hM 37 (by decide)).1 39 (by decide)
  have e38_0 : 0 ∈ M.getD 38 [] := (hM 38 (by decide)).1 0 (by decide)
  have e38_1 : 1 ∈ M.getD 38 [] := (hM 38 (by decide)).1 1 (by decide)
  have e39_0 : 0 ∈ M.getD 39 [] := (hM 39 (by decide)).1 0 (by decide)
  exact (
match P 26 1 2 (by decide) with
| ⟨w,hw,hl,hv,ha,hb⟩ => match w,hw,hl,hv,ha,hb with
| 0,h1,_,_,_,_ => (W [21,1,27,2,36,38] [24,25,26,0,4,6,8,10,12,14,16,18,20,22] 1 0 ⟨e21_1,e1_27,e27_2,e2_36,e36_38,e38_1,T⟩ ⟨e24_25,e25_26,h1,e0_4,e4_6,e6_8,e8_10,e10_12,e12_14,e14_16,e16_18,e18_20,e20_22,e22_24,T⟩ rfl)
| 1,_,_,_,h,_ => no h
| 2,_,_,_,_,h => no h
| 3,h1,_,_,_,_ => (W [21,1,28,30,31,2,37] [24,25,26,3,5,7,9,11,13,14,16,18,20,22] 1 0 ⟨e21_1,e1_28,e28_30,e30_31,e31_2,e2_37,e37_1,T⟩ ⟨e24_25,e25_26,h1,e3_5,e5_7,e7_9,e9_11,e11_13,e13_14,e14_16,e16_18,e18_20,e20_22,e22_24,T⟩ rfl)
| 4,h1,_,_,_,_ => (W [21,1,28,0,3] [24,25,26,4,6,8,10,12,14,16,18,20,22] 1 0 ⟨e21_1,e1_28,e28_0,e0_3,e3_1,T⟩ ⟨e24_25,e25_26,h1,e4_6,e6_8,e8_10,e10_12,e12_14,e14_16,e16_18,e18_20,e20_22,e22_24,T⟩ rfl)
| 5,h1,_,_,_,_ => (W [21,1,27,29,30,0,3] [24,25,26,5,7,9,11,13,14,16,18,20,22] 1 0 ⟨e21_1,e1_27,e27_29,e29_30,e30_0,e0_3,e3_1,T⟩ ⟨e24_25,e25_26,h1,e5_7,e7_9,e9_11,e11_13,e13_14,e14_16,e16_18,e18_20,e20_22,e22_24,T⟩ rfl)
| 6,h1,_,_,_,_ => (W [21,1,28,0,3] [24,25,26,6,8,10,12,14,16,18,20,22] 1 0 ⟨e21_1,e1_28,e28_0,e0_3,e3_1,T⟩ ⟨e24_25,e25_26,h1,e6_8,e8_10,e10_12,e12_14,e14_16,e16_18,e18_20,e20_22,e22_24,T⟩ rfl)
| 7,h1,_,_,_,_ => (W [21,1,27,29,30,0,3] [24,25,26,7,9,11,13,14,16,18,20,22] 1 0 ⟨e21_1,e1_27,e27_29,e29_30,e30_0,e0_3,e3_1,T⟩ ⟨e24_25,e25_26,h1,e7_9,e9_11,e11_13,e13_14,e14_16,e16_18,e18_20,e20_22,e22_24,T⟩ rfl)
| 8,h1,_,_,_,_ => (W [21,1,28,0,4,6,7] [24,25,26,8,10,12,14,16,18,20,22] 1 0 ⟨e21_1,e1_28,e28_0,e0_4,e4_6,e6_7,e7_1,T⟩ ⟨e24_25,e25_26,h1,e8_10,e10_12,e12_14,e14_16,e16_18,e18_20,e20_22,e22_24,T⟩ rfl)
| 9,h1,_,_,_,_ => (W [21,1,28,0,3] [24,25,26,9,11,13,15,17,18,20,22] 1 0 ⟨e21_1,e1_28,e28_0,e0_3,e3_1,T⟩ ⟨e24_25,e25_26,h1,e9_11,e11_13,e13_15,e15_17,e17_18,e18_20,e20_22,e22_24,T⟩ rfl)
| 10,h1,_,_,_,_ => (W [21,1,28,0,3] [24,25,26,10,12,14,16,18,20,22] 1 0 ⟨e21_1,e1_28,e28_0,e0_3,e3_1,T⟩ ⟨e24_25,e25_26,h1,e10_12,e12_14,e14_16,e16_18,e18_20,e20_22,e22_24,T⟩ rfl)
| 11,h1,_,_,_,_ => (W [21,1,28,0,3] [24,25,26,11,13,15,17,18,20,22] 1 0 ⟨e21_1,e1_28,e28_0,e0_3,e3_1,T⟩ ⟨e24_25,e25_26,h1,e11_13,e13_15,e15_17,e17_18,e18_20,e20_22,e22_24,T⟩ rfl)
| 12,h1,_,_,_,_ => (W [21,1,27,29,30,0,4,6,7] [24,25,26,12,14,16,18,20,22] 1 0 ⟨e21_1,e1_27,e27_29,e29_30,e30_0,e0_4,e4_6,e6_7,e7_1,T⟩ ⟨e24_25,e25_26,h1,e12_14,e14_16,e16_18,e18_20,e20_22,e22_24,T⟩ rfl)
| 13,h1,_,_,_,_ => (W [21,1,28,0,4,6,7] [24,25,26,13,15,17,18,20,22] 1 0 ⟨e21_1,e1_28,e28_0,e0_4,e4_6,e6_7,e7_1,T⟩ ⟨e24_25,e25_26,h1,e13_15,e15_17,e17_18,e18_20,e20_22,e22_24,T⟩ rfl)
| 14,h1,_,_,_,_ => (W [21,1,28,0,4,6,8,9] [24,25,26,14,16,18,20,22] 1 0 ⟨e21_1,e1_28,e28_0,e0_4,e4_6,e6_8,e8_9,e9_1,T⟩ ⟨e24_25,e25_26,h1,e14_16,e16_18,e18_20,e20_22,e22_24,T⟩ rfl)
| 15,h1,_,_,_,_ => (W [21,1,28,0,3] [24,25,26,15,17,19,20,22] 1 0 ⟨e21_1,e1_28,e28_0,e0_3,e3_1,T⟩ ⟨e24_25,e25_26,h1,e15_17,e17_19,e19_20,e20_22,e22_24,T⟩ rfl)
| 16,h1,_,_,_,_ => (W [21,1,28,0,4,6,7] [24,25,26,16,18,20,22] 1 0 ⟨e21_1,e1_28,e28_0,e0_4,e4_6,e6_7,e7_1,T⟩ ⟨e24_25,e25_26,h1,e16_18,e18_20,e20_22,e22_24,T⟩ rfl)
| 17,h1,_,_,_,_ => (W [21,1,28,0,4,5] [24,25,26,17,19,20,22] 1 0 ⟨e21_1,e1_28,e28_0,e0_4,e4_5,e5_1,T⟩ ⟨e24_25,e25_26,h1,e17_19,e19_20,e20_22,e22_24,T⟩ rfl)
| 18,h1,_,_,_,_ => (W [21,1,28,0,3] [24,25,26,18,20,22] 1 0 ⟨e21_1,e1_28,e28_0,e0_3,e3_1,T⟩ ⟨e24_25,e25_26,h1,e18_20,e20_22,e22_24,T⟩ rfl)
| 19,h1,_,_,_,_ => (W [21,1,28,0,4,6,7] [24,25,26,19,20,22] 1 0 ⟨e21_1,e1_28,e28_0,e0_4,e4_6,e6_7,e7_1,T⟩ ⟨e24_25,e25_26,h1,e19_20,e20_22,e22_24,T⟩ rfl)
| 20,h1,_,_,_,_ => (W [21,1,28,0,4,6,7] [24,25,26,20,22] 1 0 ⟨e21_1,e1_28,e28_0,e0_4,e4_6,e6_7,e7_1,T⟩ ⟨e24_25,e25_26,h1,e20_22,e22_24,T⟩ rfl)
| 21,h1,_,_,_,_ => (W [21,22,23,25,26] [24,2,36,0,3,1,28] 0 3 ⟨e21_22,e22_23,e23_25,e25_26,h1,T⟩ ⟨e24_2,e2_36,e36_0,e0_3,e3_1,e1_28,e28_0,T⟩ rfl)
| 22,h1,_,_,_,_ => (W [21,1,28,0,4,6,7] [24,25,26,22] 1 0 ⟨e21_1,e1_28,e28_0,e0_4,e4_6,e6_7,e7_1,T⟩ ⟨e24_25,e25_26,h1,e22_24,T⟩ rfl)
| 23,h1,_,_,_,_ => (W [21,1,28,0,4,6,7] [24,25,26,23] 1 0 ⟨e21_1,e1_28,e28_0,e0_4,e4_6,e6_7,e7_1,T⟩ ⟨e24_25,e25_26,h1,e23_24,T⟩ rfl)
| 24,h1,_,_,_,_ => (W [21,1,28,0,3] [24,25,26] 1 0 ⟨e21_1,e1_28,e28_0,e0_3,e3_1,T⟩ ⟨e24_25,e25_26,h1,T⟩ rfl)
| 25,h1,_,_,_,_ => (W [21,1,28,0,3] [24,25,26] 1 1 ⟨e21_1,e1_28,e28_0,e0_3,e3_1,T⟩ ⟨e24_25,e25_26,h1,T⟩ rfl)
| 26,_,_,h,_,_ => no h
| 27,h1,_,_,_,_ => (W [21,1,28,30,32,34,2,36,38] [24,25,26,27,29,31,33,35,0,4,5,7,9,11,13,15,16,18,20,22] 1 0 ⟨e21_1,e1_28,e28_30,e30_32,e32_34,e34_2,e2_36,e36_38,e38_1,T⟩ ⟨e24_25,e25_26,h1,e27_29,e29_31,e31_33,e33_35,e35_0,e0_4,e4_5,e5_7,e7_9,e9_11,e11_13,e13_15,e15_16,e16_18,e18_20,e20_22,e22_24,T⟩ rfl)
| 28,h1,_,_,_,_ => (W [21,1,27,2,36,38] [24,25,26,28,0,4,6,8,10,12,14,16,18,20,22] 1 0 ⟨e21_1,e1_27,e27_2,e2_36,e36_38,e38_1,T⟩ ⟨e24_25,e25_26,h1,e28_0,e0_4,e4_6,e6_8,e8_10,e10_12,e12_14,e14_16,e16_18,e18_20,e20_22,e22_24,T⟩ rfl)
| 29,h1,_,_,_,_ => (W [21,1,27,2,37] [24,25,26,29,30,0,3,5,7,9,11,13,15,17,19,20,22] 1 0 ⟨e21_1,e1_27,e27_2,e2_37,e37_1,T⟩ ⟨e24_25,e25_26,h1,e29_30,e30_0,e0_3,e3_5,e5_7,e7_9,e9_11,e11_13,e13_15,e15_17,e17_19,e19_20,e20_22,e22_24,T⟩ rfl)
| 30,h1,_,_,_,_ => (W [21,1,27,2,36,38] [24,25,26,30,0,3,5,7,9,11,13,15,17,19,20,22] 1 0 ⟨e21_1,e1_27,e27_2,e2_36,e36_38,e38_1,T⟩ ⟨e24_25,e25_26,h1,e30_0,e0_3,e3_5,e5_7,e7_9,e9_11,e11_13,e13_15,e15_17,e17_19,e19_20,e20_22,e22_24,T⟩ rfl)
| 31,h1,_,_,_,_ => (W [21,1,27,2,37] [24,25,26,31,32,0,3,5,7,9,11,13,15,16,18,20,22] 1 0 ⟨e21_1,e1_27,e27_2,e2_37,e37_1,T⟩ ⟨e24_25,e25_26,h1,e31_32,e32_0,e0_3,e3_5,e5_7,e7_9,e9_11,e11_13,e13_15,e15_16,e16_18,e18_20,e20_22,e22_24,T⟩ rfl)
| 32,h1,_,_,_,_ => (W [21,1,28,29,2,37] [24,25,26,32,0,3,5,7,9,11,13,15,16,18,20,22] 1 0 ⟨e21_1,e1_28,e28_29,e29_2,e2_37,e37_1,T⟩ ⟨e24_25,e25_26,h1,e32_0,e0_3,e3_5,e5_7,e7_9,e9_11,e11_13,e13_15,e15_16,e16_18,e18_20,e20_22,e22_24,T⟩ rfl)
| 33,h1,_,_,_,_ => (W [21,1,27,2,36,38] [24,25,26,33,34,0,3,5,7,9,11,13,15,17,19,20,22] 1 0 ⟨e21_1,e1_27,e27_2,e2_36,e36_38,e38_1,T⟩ ⟨e24_25,e25_26,h1,e33_34,e34_0,e0_3,e3_5,e5_7,e7_9,e9_11,e11_13,e13_15,e15_17,e17_19,e19_20,e20_22,e22_24,T⟩ rfl)
| 34,h1,_,_,_,_ => (W [21,1,27,2,36,38] [24,25,26,34,0,3,5,7,9,11,13,15,17,19,20,22] 1 0 ⟨e21_1,e1_27,e27_2,e2_36,e36_38,e38_1,T⟩ ⟨e24_25,e25_26,h1,e34_0,e0_3,e3_5,e5_7,e7_9,e9_11,e11_13,e13_15,e15_17,e17_19,e19_20,e20_22,e22_24,T⟩ rfl)
| 35,h1,_,_,_,_ => (W [21,1,28,30,31,2,37] [24,25,26,35,0,4,6,8,10,12,14,16,18,20,22] 1 0 ⟨e21_1,e1_28,e28_30,e30_31,e31_2,e2_37,e37_1,T⟩ ⟨e24_25,e25_26,h1,e35_0,e0_4,e4_6,e6_8,e8_10,e10_12,e12_14,e14_16,e16_18,e18_20,e20_22,e22_24,T⟩ rfl)
| 36,h1,_,_,_,_ => (W [21,1,28,30,31,2,37] [24,25,26,36,0,4,6,8,10,12,14,16,18,20,22] 1 0 ⟨e21_1,e1_28,e28_30,e30_31,e31_2,e2_37,e37_1,T⟩ ⟨e24_25,e25_26,h1,e36_0,e0_4,e4_6,e6_8,e8_10,e10_12,e12_14,e14_16,e16_18,e18_20,e20_22,e22_24,T⟩ rfl)
| 37,h1,_,_,_,_ => (W [21,22,23,25,26,37,39,0,4,6,7,9,11,12,14,16,18,19] [24,2,36,38,1,28,30,32,34] 0 1 ⟨e21_22,e22_23,e23_25,e25_26,h1,e37_39,e39_0,e0_4,e4_6,e6_7,e7_9,e9_11,e11_12,e12_14,e14_16,e16_18,e18_19,e19_21,T⟩ ⟨e24_2,e2_36,e36_38,e38_1,e1_28,e28_30,e30_32,e32_34,e34_2,T⟩ rfl)
| 38,h1,_,_,_,_ => (W [21,22,23,25,26,38,0,4,5,7,9,11,13,15,16,18,20] [24,2,37,1,28,30,32,34] 0 1 ⟨e21_22,e22_23,e23_25,e25_26,h1,e38_0,e0_4,e4_5,e5_7,e7_9,e9_11,e11_13,e13_15,e15_16,e16_18,e18_20,e20_21,T⟩ ⟨e24_2,e2_37,e37_1,e1_28,e28_30,e30_32,e32_34,e34_2,T⟩ rfl)
| 39,h1,_,_,_,_ => (W [21,22,23,25,26,39,0,4,6,8,10,12,14,16,18,20] [24,2,37,1,28,30,32,34] 0 1 ⟨e21_22,e22_23,e23_25,e25_26,h1,e39_0,e0_4,e4_6,e6_8,e8_10,e10_12,e12_14,e14_16,e16_18,e18_20,e20_21,T⟩ ⟨e24_2,e2_37,e37_1,e1_28,e28_30,e30_32,e32_34,e34_2,T⟩ rfl)
| _+40,_,h,_,_,_ => bad h
  )
