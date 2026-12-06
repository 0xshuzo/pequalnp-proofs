import Mathlib.Data.Finset.Card

theorem PEqualNP.Outside.L_lib_29982 : (let N : List (List ℕ) := [[1, 7], [2, 9], [3, 10], [4, 5], [5, 11], [0, 6], [0, 1], [1, 8], [1, 2], [2, 3], [3, 4], [5, 12], [5, 6]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have pick3 : ∀ v a b : ℕ, v < 13 →
      ∃ w, w ∈ M.getD v [] ∧ w < 13 ∧ w ≠ v ∧ w ≠ a ∧ w ≠ b := by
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
  have win : ∀ (pa qb : List ℕ) (r1 r2 : ℕ),
      edgesOk (lassoEdges pa r1) →
      edgesOk (lassoEdges qb r2) →
      (pa.getD 0 0 == 5 && qb.getD 0 0 == 7 &&
       decide (0 < pa.length) && decide (r1 < pa.length) &&
       decide (0 < qb.length) && decide (r2 < qb.length) &&
       pa.all (fun x => qb.all (fun y => x != y))) = true →
      ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 7 ∧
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
  have e0_1 : 1 ∈ M.getD 0 [] := (hM 0 (by decide)).1 1 (by decide)
  have e0_7 : 7 ∈ M.getD 0 [] := (hM 0 (by decide)).1 7 (by decide)
  have e1_2 : 2 ∈ M.getD 1 [] := (hM 1 (by decide)).1 2 (by decide)
  have e1_9 : 9 ∈ M.getD 1 [] := (hM 1 (by decide)).1 9 (by decide)
  have e2_3 : 3 ∈ M.getD 2 [] := (hM 2 (by decide)).1 3 (by decide)
  have e2_10 : 10 ∈ M.getD 2 [] := (hM 2 (by decide)).1 10 (by decide)
  have e3_4 : 4 ∈ M.getD 3 [] := (hM 3 (by decide)).1 4 (by decide)
  have e3_5 : 5 ∈ M.getD 3 [] := (hM 3 (by decide)).1 5 (by decide)
  have e4_5 : 5 ∈ M.getD 4 [] := (hM 4 (by decide)).1 5 (by decide)
  have e4_11 : 11 ∈ M.getD 4 [] := (hM 4 (by decide)).1 11 (by decide)
  have e5_0 : 0 ∈ M.getD 5 [] := (hM 5 (by decide)).1 0 (by decide)
  have e5_6 : 6 ∈ M.getD 5 [] := (hM 5 (by decide)).1 6 (by decide)
  have e6_0 : 0 ∈ M.getD 6 [] := (hM 6 (by decide)).1 0 (by decide)
  have e6_1 : 1 ∈ M.getD 6 [] := (hM 6 (by decide)).1 1 (by decide)
  have e7_1 : 1 ∈ M.getD 7 [] := (hM 7 (by decide)).1 1 (by decide)
  have e7_8 : 8 ∈ M.getD 7 [] := (hM 7 (by decide)).1 8 (by decide)
  have e8_1 : 1 ∈ M.getD 8 [] := (hM 8 (by decide)).1 1 (by decide)
  have e8_2 : 2 ∈ M.getD 8 [] := (hM 8 (by decide)).1 2 (by decide)
  have e9_2 : 2 ∈ M.getD 9 [] := (hM 9 (by decide)).1 2 (by decide)
  have e9_3 : 3 ∈ M.getD 9 [] := (hM 9 (by decide)).1 3 (by decide)
  have e10_3 : 3 ∈ M.getD 10 [] := (hM 10 (by decide)).1 3 (by decide)
  have e10_4 : 4 ∈ M.getD 10 [] := (hM 10 (by decide)).1 4 (by decide)
  have e11_5 : 5 ∈ M.getD 11 [] := (hM 11 (by decide)).1 5 (by decide)
  have e11_12 : 12 ∈ M.getD 11 [] := (hM 11 (by decide)).1 12 (by decide)
  have e12_5 : 5 ∈ M.getD 12 [] := (hM 12 (by decide)).1 5 (by decide)
  have e12_6 : 6 ∈ M.getD 12 [] := (hM 12 (by decide)).1 6 (by decide)
  exact (
match pick3 6 0 1 (by decide) with
  | ⟨w1, hw1, hl1, hv1, ha1, hb1⟩ =>
  match w1, hw1, hl1, hv1, ha1, hb1 with
  | 0, _, _, _, h, _ => False.elim (h rfl)
  | 1, _, _, _, _, h => False.elim (h rfl)
  | 2, h1, _, _, _, _ => (win [5,0,1,9,3] [7,8,2,10,4,11,12,6] 0 2 ⟨e5_0, e0_1, e1_9, e9_3, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, e10_4, e4_11, e11_12, e12_6, h1, trivial⟩ rfl)
  | 3, h1, _, _, _, _ => (match pick3 12 5 6 (by decide) with
    | ⟨w2, hw2, hl2, hv2, ha2, hb2⟩ =>
    match w2, hw2, hl2, hv2, ha2, hb2 with
    | 0, h2, _, _, _, _ => (win [5,6,3] [7,1,2,10,4,11,12,0] 0 1 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, e11_12, h2, e0_1, trivial⟩ rfl)
    | 1, h2, _, _, _, _ => (win [5,6,3] [7,1,2,10,4,11,12] 0 1 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, e11_12, h2, trivial⟩ rfl)
    | 2, h2, _, _, _, _ => (win [5,6,3] [7,1,2,10,4,11,12] 0 2 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, e11_12, h2, trivial⟩ rfl)
    | 3, h2, _, _, _, _ => (match pick3 11 5 12 (by decide) with
      | ⟨w3, hw3, hl3, hv3, ha3, hb3⟩ =>
      match w3, hw3, hl3, hv3, ha3, hb3 with
      | 0, h3, _, _, _, _ => (win [5,6,3] [7,1,2,10,4,11,0] 0 1 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, h3, e0_1, trivial⟩ rfl)
      | 1, h3, _, _, _, _ => (win [5,6,3] [7,1,2,10,4,11] 0 1 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, h3, trivial⟩ rfl)
      | 2, h3, _, _, _, _ => (win [5,6,3] [7,1,2,10,4,11] 0 2 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, h3, trivial⟩ rfl)
      | 3, h3, _, _, _, _ => (match pick3 4 5 11 (by decide) with
        | ⟨w4, hw4, hl4, hv4, ha4, hb4⟩ =>
        match w4, hw4, hl4, hv4, ha4, hb4 with
        | 0, h4, _, _, _, _ => (win [5,6,3] [7,1,2,10,4,0] 0 1 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, h4, e0_1, trivial⟩ rfl)
        | 1, h4, _, _, _, _ => (win [5,6,3] [7,1,2,10,4] 0 1 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, h4, trivial⟩ rfl)
        | 2, h4, _, _, _, _ => (win [5,6,1,9,3] [7,8,2,10,4] 0 2 ⟨e5_6, e6_1, e1_9, e9_3, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, e10_4, h4, trivial⟩ rfl)
        | 3, h4, _, _, _, _ => (match pick3 9 2 3 (by decide) with
          | ⟨w5, hw5, hl5, hv5, ha5, hb5⟩ =>
          match w5, hw5, hl5, hv5, ha5, hb5 with
          | 0, h5, _, _, _, _ => (win [5,0,1,9] [7,8,2,3,4] 1 3 ⟨e5_0, e0_1, e1_9, h5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, trivial⟩ rfl)
          | 1, h5, _, _, _, _ => (win [5,6,1,9] [7,8,2,3,4] 2 3 ⟨e5_6, e6_1, e1_9, h5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, trivial⟩ rfl)
          | 2, _, _, _, h, _ => False.elim (h rfl)
          | 3, _, _, _, _, h => False.elim (h rfl)
          | 4, h5, _, _, _, _ => (match pick3 0 1 7 (by decide) with
            | ⟨w6, hw6, hl6, hv6, ha6, hb6⟩ =>
            match w6, hw6, hl6, hv6, ha6, hb6 with
            | 0, _, _, h, _, _ => False.elim (h rfl)
            | 1, _, _, _, h, _ => False.elim (h rfl)
            | 2, h6, _, _, _, _ => (win [5,0,2,3] [7,1,9,4,11,12,6] 0 1 ⟨e5_0, h6, e2_3, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, e4_11, e11_12, e12_6, e6_1, trivial⟩ rfl)
            | 3, h6, _, _, _, _ => (win [5,0,3] [7,1,2,10,4,11,12,6] 0 1 ⟨e5_0, h6, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, e11_12, e12_6, e6_1, trivial⟩ rfl)
            | 4, h6, _, _, _, _ => (match pick3 3 4 5 (by decide) with
              | ⟨w7, hw7, hl7, hv7, ha7, hb7⟩ =>
              match w7, hw7, hl7, hv7, ha7, hb7 with
              | 0, h7, _, _, _, _ => (win [5,6,1,9,4] [7,8,2,3,0] 0 0 ⟨e5_6, e6_1, e1_9, h5, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h7, e0_7, trivial⟩ rfl)
              | 1, h7, _, _, _, _ => (win [5,0,4] [7,1,2,3] 0 1 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_2, e2_3, h7, trivial⟩ rfl)
              | 2, h7, _, _, _, _ => (win [5,0,4] [7,1,2,3] 0 2 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_2, e2_3, h7, trivial⟩ rfl)
              | 3, _, _, h, _, _ => False.elim (h rfl)
              | 4, _, _, _, h, _ => False.elim (h rfl)
              | 5, _, _, _, _, h => False.elim (h rfl)
              | 6, h7, _, _, _, _ => (win [5,0,4] [7,1,2,3,6] 0 1 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_2, e2_3, h7, e6_1, trivial⟩ rfl)
              | 7, h7, _, _, _, _ => (win [5,0,4] [7,1,2,3] 0 0 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_2, e2_3, h7, trivial⟩ rfl)
              | 8, h7, _, _, _, _ => (win [5,6,1,9,4] [7,8,2,3] 0 1 ⟨e5_6, e6_1, e1_9, h5, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h7, trivial⟩ rfl)
              | 9, h7, _, _, _, _ => (win [5,0,4] [7,1,9,3] 0 2 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_9, e9_3, h7, trivial⟩ rfl)
              | 10, h7, _, _, _, _ => (win [5,0,4] [7,1,9,3,10] 0 3 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_9, e9_3, h7, e10_3, trivial⟩ rfl)
              | 11, h7, _, _, _, _ => (win [5,0,4] [7,1,9,3,11,12,6] 0 1 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_9, e9_3, h7, e11_12, e12_6, e6_1, trivial⟩ rfl)
              | 12, h7, _, _, _, _ => (win [5,0,1,9,4] [7,8,2,3,12,6] 0 3 ⟨e5_0, e0_1, e1_9, h5, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h7, e12_6, h1, trivial⟩ rfl)
              | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
            | 5, h6, _, _, _, _ => (win [5,0] [7,1,2,3,4] 0 3 ⟨e5_0, h6, trivial⟩ ⟨e7_1, e1_2, e2_3, e3_4, h4, trivial⟩ rfl)
            | 6, h6, _, _, _, _ => (win [5,0,6] [7,1,2,3,4] 1 3 ⟨e5_0, h6, e6_0, trivial⟩ ⟨e7_1, e1_2, e2_3, e3_4, h4, trivial⟩ rfl)
            | 7, _, _, _, _, h => False.elim (h rfl)
            | 8, h6, _, _, _, _ => (win [5,0,8,2,3] [7,1,9,4,11,12,6] 0 1 ⟨e5_0, h6, e8_2, e2_3, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, e4_11, e11_12, e12_6, e6_1, trivial⟩ rfl)
            | 9, h6, _, _, _, _ => (win [5,0,9,3] [7,1,2,10,4,11,12,6] 0 1 ⟨e5_0, h6, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, e11_12, e12_6, e6_1, trivial⟩ rfl)
            | 10, h6, _, _, _, _ => (win [5,0,10,3] [7,1,9,4,11,12,6] 0 1 ⟨e5_0, h6, e10_3, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, e4_11, e11_12, e12_6, e6_1, trivial⟩ rfl)
            | 11, h6, _, _, _, _ => (win [5,0,11] [7,1,2,3,4] 0 3 ⟨e5_0, h6, e11_5, trivial⟩ ⟨e7_1, e1_2, e2_3, e3_4, h4, trivial⟩ rfl)
            | 12, h6, _, _, _, _ => (win [5,0,12] [7,1,2,3,4] 0 3 ⟨e5_0, h6, e12_5, trivial⟩ ⟨e7_1, e1_2, e2_3, e3_4, h4, trivial⟩ rfl)
            | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
          | 5, h5, _, _, _, _ => (win [5,6,1,9] [7,8,2,3,4] 0 3 ⟨e5_6, e6_1, e1_9, h5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, trivial⟩ rfl)
          | 6, h5, _, _, _, _ => (win [5,6,1,9] [7,8,2,3,4] 1 3 ⟨e5_6, e6_1, e1_9, h5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, trivial⟩ rfl)
          | 7, h5, _, _, _, _ => (win [5,6,3] [7,1,9] 0 0 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, trivial⟩ rfl)
          | 8, h5, _, _, _, _ => (win [5,6,3] [7,1,9,8] 0 1 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, e8_1, trivial⟩ rfl)
          | 9, _, _, h, _, _ => False.elim (h rfl)
          | 10, h5, _, _, _, _ => (match pick3 10 3 4 (by decide) with
            | ⟨w6, hw6, hl6, hv6, ha6, hb6⟩ =>
            match w6, hw6, hl6, hv6, ha6, hb6 with
            | 0, h6, _, _, _, _ => (win [5,0,1,9,10] [7,8,2,3,4] 1 3 ⟨e5_0, e0_1, e1_9, h5, h6, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, trivial⟩ rfl)
            | 1, h6, _, _, _, _ => (win [5,6,1,9,10] [7,8,2,3,4] 2 3 ⟨e5_6, e6_1, e1_9, h5, h6, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, trivial⟩ rfl)
            | 2, h6, _, _, _, _ => (win [5,6,3] [7,1,2,10] 0 2 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, h6, trivial⟩ rfl)
            | 3, _, _, _, h, _ => False.elim (h rfl)
            | 4, _, _, _, _, h => False.elim (h rfl)
            | 5, h6, _, _, _, _ => (win [5,6,1,9,10] [7,8,2,3,4] 0 3 ⟨e5_6, e6_1, e1_9, h5, h6, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, trivial⟩ rfl)
            | 6, h6, _, _, _, _ => (win [5,6,1,9,10] [7,8,2,3,4] 1 3 ⟨e5_6, e6_1, e1_9, h5, h6, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, trivial⟩ rfl)
            | 7, h6, _, _, _, _ => (win [5,6,3] [7,1,9,10] 0 0 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, h6, trivial⟩ rfl)
            | 8, h6, _, _, _, _ => (win [5,6,3] [7,1,9,10,8] 0 1 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, h6, e8_1, trivial⟩ rfl)
            | 9, h6, _, _, _, _ => (win [5,6,1,9,10] [7,8,2,3,4] 3 3 ⟨e5_6, e6_1, e1_9, h5, h6, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, trivial⟩ rfl)
            | 10, _, _, h, _, _ => False.elim (h rfl)
            | 11, h6, _, _, _, _ => (win [5,6,1,9,10,11] [7,8,2,3,4] 0 3 ⟨e5_6, e6_1, e1_9, h5, h6, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, trivial⟩ rfl)
            | 12, h6, _, _, _, _ => (win [5,6,1,9,10,12] [7,8,2,3,4] 0 3 ⟨e5_6, e6_1, e1_9, h5, h6, e12_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, trivial⟩ rfl)
            | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
          | 11, h5, _, _, _, _ => (win [5,6,1,9,11] [7,8,2,3,4] 0 3 ⟨e5_6, e6_1, e1_9, h5, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, trivial⟩ rfl)
          | 12, h5, _, _, _, _ => (win [5,6,1,9,12] [7,8,2,3,4] 0 3 ⟨e5_6, e6_1, e1_9, h5, e12_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, trivial⟩ rfl)
          | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
        | 4, _, _, h, _, _ => False.elim (h rfl)
        | 5, _, _, _, h, _ => False.elim (h rfl)
        | 6, h4, _, _, _, _ => (match pick3 9 2 3 (by decide) with
          | ⟨w5, hw5, hl5, hv5, ha5, hb5⟩ =>
          match w5, hw5, hl5, hv5, ha5, hb5 with
          | 0, h5, _, _, _, _ => (win [5,0,1,9] [7,8,2,3,4,6] 1 3 ⟨e5_0, e0_1, e1_9, h5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, h1, trivial⟩ rfl)
          | 1, h5, _, _, _, _ => (win [5,0,1,9] [7,8,2,3,4,6] 2 3 ⟨e5_0, e0_1, e1_9, h5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, h1, trivial⟩ rfl)
          | 2, _, _, _, h, _ => False.elim (h rfl)
          | 3, _, _, _, _, h => False.elim (h rfl)
          | 4, h5, _, _, _, _ => (match pick3 0 1 7 (by decide) with
            | ⟨w6, hw6, hl6, hv6, ha6, hb6⟩ =>
            match w6, hw6, hl6, hv6, ha6, hb6 with
            | 0, _, _, h, _, _ => False.elim (h rfl)
            | 1, _, _, _, h, _ => False.elim (h rfl)
            | 2, h6, _, _, _, _ => (win [5,0,2,3] [7,1,9,4,6] 0 1 ⟨e5_0, h6, e2_3, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, h4, e6_1, trivial⟩ rfl)
            | 3, h6, _, _, _, _ => (win [5,0,3] [7,1,9,4,6] 0 1 ⟨e5_0, h6, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, h4, e6_1, trivial⟩ rfl)
            | 4, h6, _, _, _, _ => (match pick3 3 4 5 (by decide) with
              | ⟨w7, hw7, hl7, hv7, ha7, hb7⟩ =>
              match w7, hw7, hl7, hv7, ha7, hb7 with
              | 0, h7, _, _, _, _ => (win [5,6,1,9,4] [7,8,2,3,0] 0 0 ⟨e5_6, e6_1, e1_9, h5, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h7, e0_7, trivial⟩ rfl)
              | 1, h7, _, _, _, _ => (win [5,0,4] [7,1,2,3] 0 1 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_2, e2_3, h7, trivial⟩ rfl)
              | 2, h7, _, _, _, _ => (win [5,0,4] [7,1,2,3] 0 2 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_2, e2_3, h7, trivial⟩ rfl)
              | 3, _, _, h, _, _ => False.elim (h rfl)
              | 4, _, _, _, h, _ => False.elim (h rfl)
              | 5, _, _, _, _, h => False.elim (h rfl)
              | 6, h7, _, _, _, _ => (win [5,0,4] [7,1,2,3,6] 0 1 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_2, e2_3, h7, e6_1, trivial⟩ rfl)
              | 7, h7, _, _, _, _ => (win [5,0,4] [7,1,2,3] 0 0 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_2, e2_3, h7, trivial⟩ rfl)
              | 8, h7, _, _, _, _ => (win [5,6,1,9,4] [7,8,2,3] 0 1 ⟨e5_6, e6_1, e1_9, h5, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h7, trivial⟩ rfl)
              | 9, h7, _, _, _, _ => (win [5,0,4] [7,8,2,3,9] 0 2 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h7, e9_2, trivial⟩ rfl)
              | 10, h7, _, _, _, _ => (win [5,0,4] [7,1,9,3,10] 0 3 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_9, e9_3, h7, e10_3, trivial⟩ rfl)
              | 11, h7, _, _, _, _ => (win [5,0,4] [7,1,2,3,11,12] 0 3 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_2, e2_3, h7, e11_12, h2, trivial⟩ rfl)
              | 12, h7, _, _, _, _ => (win [5,0,4] [7,8,2,3,12] 0 3 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h7, h2, trivial⟩ rfl)
              | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
            | 5, h6, _, _, _, _ => (win [5,0] [7,1,2,3,4,6] 0 1 ⟨e5_0, h6, trivial⟩ ⟨e7_1, e1_2, e2_3, e3_4, h4, e6_1, trivial⟩ rfl)
            | 6, h6, _, _, _, _ => (win [5,0,6] [7,8,2,3,4,11] 1 3 ⟨e5_0, h6, e6_0, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, e4_11, h3, trivial⟩ rfl)
            | 7, _, _, _, _, h => False.elim (h rfl)
            | 8, h6, _, _, _, _ => (win [5,0,8,2,3] [7,1,9,4,6] 0 1 ⟨e5_0, h6, e8_2, e2_3, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, h4, e6_1, trivial⟩ rfl)
            | 9, h6, _, _, _, _ => (win [5,0,9,3] [7,1,2,10,4,6] 0 1 ⟨e5_0, h6, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, h4, e6_1, trivial⟩ rfl)
            | 10, h6, _, _, _, _ => (win [5,0,10,3] [7,1,9,4,6] 0 1 ⟨e5_0, h6, e10_3, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, h4, e6_1, trivial⟩ rfl)
            | 11, h6, _, _, _, _ => (win [5,0,11] [7,1,2,3,4,6] 0 1 ⟨e5_0, h6, e11_5, trivial⟩ ⟨e7_1, e1_2, e2_3, e3_4, h4, e6_1, trivial⟩ rfl)
            | 12, h6, _, _, _, _ => (win [5,0,12] [7,1,2,3,4,6] 0 1 ⟨e5_0, h6, e12_5, trivial⟩ ⟨e7_1, e1_2, e2_3, e3_4, h4, e6_1, trivial⟩ rfl)
            | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
          | 5, h5, _, _, _, _ => (win [5,0,1,9] [7,8,2,3,4,6] 0 3 ⟨e5_0, e0_1, e1_9, h5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, h1, trivial⟩ rfl)
          | 6, h5, _, _, _, _ => (win [5,0,1,9,6] [7,8,2,3,4,11] 1 3 ⟨e5_0, e0_1, e1_9, h5, e6_0, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, e4_11, h3, trivial⟩ rfl)
          | 7, h5, _, _, _, _ => (win [5,6,3] [7,1,9] 0 0 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, trivial⟩ rfl)
          | 8, h5, _, _, _, _ => (win [5,6,3] [7,1,9,8] 0 1 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, e8_1, trivial⟩ rfl)
          | 9, _, _, h, _, _ => False.elim (h rfl)
          | 10, h5, _, _, _, _ => (match pick3 10 3 4 (by decide) with
            | ⟨w6, hw6, hl6, hv6, ha6, hb6⟩ =>
            match w6, hw6, hl6, hv6, ha6, hb6 with
            | 0, h6, _, _, _, _ => (win [5,0,1,9,10] [7,8,2,3,4,6] 1 3 ⟨e5_0, e0_1, e1_9, h5, h6, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, h1, trivial⟩ rfl)
            | 1, h6, _, _, _, _ => (win [5,0,1,9,10] [7,8,2,3,4,6] 2 3 ⟨e5_0, e0_1, e1_9, h5, h6, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, h1, trivial⟩ rfl)
            | 2, h6, _, _, _, _ => (win [5,6,3] [7,1,2,10] 0 2 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, h6, trivial⟩ rfl)
            | 3, _, _, _, h, _ => False.elim (h rfl)
            | 4, _, _, _, _, h => False.elim (h rfl)
            | 5, h6, _, _, _, _ => (win [5,0,1,9,10] [7,8,2,3,4,6] 0 3 ⟨e5_0, e0_1, e1_9, h5, h6, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, h1, trivial⟩ rfl)
            | 6, h6, _, _, _, _ => (win [5,0,1,9,10,6] [7,8,2,3,4,11,12] 1 3 ⟨e5_0, e0_1, e1_9, h5, h6, e6_0, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, e4_11, e11_12, h2, trivial⟩ rfl)
            | 7, h6, _, _, _, _ => (win [5,6,3] [7,1,9,10] 0 0 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, h6, trivial⟩ rfl)
            | 8, h6, _, _, _, _ => (win [5,6,3] [7,1,9,10,8] 0 1 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, h6, e8_1, trivial⟩ rfl)
            | 9, h6, _, _, _, _ => (win [5,0,1,9,10] [7,8,2,3,4,6] 3 3 ⟨e5_0, e0_1, e1_9, h5, h6, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, h1, trivial⟩ rfl)
            | 10, _, _, h, _, _ => False.elim (h rfl)
            | 11, h6, _, _, _, _ => (win [5,0,1,9,10,11] [7,8,2,3,4,6] 0 3 ⟨e5_0, e0_1, e1_9, h5, h6, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, h1, trivial⟩ rfl)
            | 12, h6, _, _, _, _ => (win [5,0,1,9,10,12] [7,8,2,3,4,6] 0 3 ⟨e5_0, e0_1, e1_9, h5, h6, e12_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, h1, trivial⟩ rfl)
            | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
          | 11, h5, _, _, _, _ => (win [5,0,1,9,11] [7,8,2,3,4,6] 0 3 ⟨e5_0, e0_1, e1_9, h5, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, h1, trivial⟩ rfl)
          | 12, h5, _, _, _, _ => (win [5,0,1,9,12] [7,8,2,3,4,6] 0 3 ⟨e5_0, e0_1, e1_9, h5, e12_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, h1, trivial⟩ rfl)
          | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
        | 7, h4, _, _, _, _ => (win [5,6,3] [7,1,2,10,4] 0 0 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, h4, trivial⟩ rfl)
        | 8, h4, _, _, _, _ => (win [5,6,1,9,3] [7,8,2,10,4] 0 1 ⟨e5_6, e6_1, e1_9, e9_3, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, e10_4, h4, trivial⟩ rfl)
        | 9, h4, _, _, _, _ => (win [5,6,3] [7,8,2,10,4,9] 0 2 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, e10_4, h4, e9_2, trivial⟩ rfl)
        | 10, h4, _, _, _, _ => (win [5,0,1,9,3] [7,8,2,10,4] 0 3 ⟨e5_0, e0_1, e1_9, e9_3, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, e10_4, h4, trivial⟩ rfl)
        | 11, _, _, _, _, h => False.elim (h rfl)
        | 12, h4, _, _, _, _ => (match pick3 9 2 3 (by decide) with
          | ⟨w5, hw5, hl5, hv5, ha5, hb5⟩ =>
          match w5, hw5, hl5, hv5, ha5, hb5 with
          | 0, h5, _, _, _, _ => (win [5,6,3] [7,1,9,0] 0 1 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, e0_1, trivial⟩ rfl)
          | 1, h5, _, _, _, _ => (win [5,6,3] [7,1,9] 0 1 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, trivial⟩ rfl)
          | 2, _, _, _, h, _ => False.elim (h rfl)
          | 3, _, _, _, _, h => False.elim (h rfl)
          | 4, h5, _, _, _, _ => (match pick3 0 1 7 (by decide) with
            | ⟨w6, hw6, hl6, hv6, ha6, hb6⟩ =>
            match w6, hw6, hl6, hv6, ha6, hb6 with
            | 0, _, _, h, _, _ => False.elim (h rfl)
            | 1, _, _, _, h, _ => False.elim (h rfl)
            | 2, h6, _, _, _, _ => (win [5,0,2,3] [7,1,9,4,11,12,6] 0 1 ⟨e5_0, h6, e2_3, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, e4_11, e11_12, e12_6, e6_1, trivial⟩ rfl)
            | 3, h6, _, _, _, _ => (win [5,0,3] [7,1,2,10,4,11,12,6] 0 1 ⟨e5_0, h6, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, e11_12, e12_6, e6_1, trivial⟩ rfl)
            | 4, h6, _, _, _, _ => (match pick3 3 4 5 (by decide) with
              | ⟨w7, hw7, hl7, hv7, ha7, hb7⟩ =>
              match w7, hw7, hl7, hv7, ha7, hb7 with
              | 0, h7, _, _, _, _ => (win [5,6,1,9,4] [7,8,2,3,0] 0 0 ⟨e5_6, e6_1, e1_9, h5, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h7, e0_7, trivial⟩ rfl)
              | 1, h7, _, _, _, _ => (win [5,0,4] [7,1,2,3] 0 1 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_2, e2_3, h7, trivial⟩ rfl)
              | 2, h7, _, _, _, _ => (win [5,0,4] [7,1,2,3] 0 2 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_2, e2_3, h7, trivial⟩ rfl)
              | 3, _, _, h, _, _ => False.elim (h rfl)
              | 4, _, _, _, h, _ => False.elim (h rfl)
              | 5, _, _, _, _, h => False.elim (h rfl)
              | 6, h7, _, _, _, _ => (win [5,0,4] [7,1,2,3,6] 0 1 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_2, e2_3, h7, e6_1, trivial⟩ rfl)
              | 7, h7, _, _, _, _ => (win [5,0,4] [7,1,2,3] 0 0 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_2, e2_3, h7, trivial⟩ rfl)
              | 8, h7, _, _, _, _ => (win [5,0,4] [7,1,2,3,8] 0 1 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_2, e2_3, h7, e8_1, trivial⟩ rfl)
              | 9, h7, _, _, _, _ => (win [5,0,4] [7,1,9,3] 0 2 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_9, e9_3, h7, trivial⟩ rfl)
              | 10, h7, _, _, _, _ => (win [5,0,1,9,4] [7,8,2,3,10] 0 3 ⟨e5_0, e0_1, e1_9, h5, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h7, e10_3, trivial⟩ rfl)
              | 11, h7, _, _, _, _ => (win [5,0,4] [7,8,2,3,11] 0 3 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h7, h3, trivial⟩ rfl)
              | 12, h7, _, _, _, _ => (win [5,6,1,9,4] [7,8,2,3,12] 0 3 ⟨e5_6, e6_1, e1_9, h5, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h7, h2, trivial⟩ rfl)
              | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
            | 5, h6, _, _, _, _ => (win [5,0] [7,1,2,3,4,12] 0 3 ⟨e5_0, h6, trivial⟩ ⟨e7_1, e1_2, e2_3, e3_4, h4, h2, trivial⟩ rfl)
            | 6, h6, _, _, _, _ => (win [5,0,6] [7,1,2,3,4,12] 1 3 ⟨e5_0, h6, e6_0, trivial⟩ ⟨e7_1, e1_2, e2_3, e3_4, h4, h2, trivial⟩ rfl)
            | 7, _, _, _, _, h => False.elim (h rfl)
            | 8, h6, _, _, _, _ => (win [5,0,8,2,3] [7,1,9,4,11,12,6] 0 1 ⟨e5_0, h6, e8_2, e2_3, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, e4_11, e11_12, e12_6, e6_1, trivial⟩ rfl)
            | 9, h6, _, _, _, _ => (win [5,0,9,3] [7,1,2,10,4,11,12,6] 0 1 ⟨e5_0, h6, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, e11_12, e12_6, e6_1, trivial⟩ rfl)
            | 10, h6, _, _, _, _ => (win [5,0,10,3] [7,1,9,4,11,12,6] 0 1 ⟨e5_0, h6, e10_3, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, e4_11, e11_12, e12_6, e6_1, trivial⟩ rfl)
            | 11, h6, _, _, _, _ => (win [5,0,11] [7,1,2,3,4,12] 0 3 ⟨e5_0, h6, e11_5, trivial⟩ ⟨e7_1, e1_2, e2_3, e3_4, h4, h2, trivial⟩ rfl)
            | 12, h6, _, _, _, _ => (win [5,0,12] [7,1,2,3,4,11] 0 3 ⟨e5_0, h6, e12_5, trivial⟩ ⟨e7_1, e1_2, e2_3, e3_4, e4_11, h3, trivial⟩ rfl)
            | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
          | 5, h5, _, _, _, _ => (win [5,0,1,9] [7,8,2,3,4,11,12,6] 0 3 ⟨e5_0, e0_1, e1_9, h5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, e4_11, e11_12, e12_6, h1, trivial⟩ rfl)
          | 6, h5, _, _, _, _ => (win [5,0,1,9,6] [7,8,2,3,4,11,12] 1 3 ⟨e5_0, e0_1, e1_9, h5, e6_0, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, e4_11, e11_12, h2, trivial⟩ rfl)
          | 7, h5, _, _, _, _ => (win [5,6,3] [7,1,9] 0 0 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, trivial⟩ rfl)
          | 8, h5, _, _, _, _ => (win [5,6,3] [7,1,9,8] 0 1 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, e8_1, trivial⟩ rfl)
          | 9, _, _, h, _, _ => False.elim (h rfl)
          | 10, h5, _, _, _, _ => (match pick3 10 3 4 (by decide) with
            | ⟨w6, hw6, hl6, hv6, ha6, hb6⟩ =>
            match w6, hw6, hl6, hv6, ha6, hb6 with
            | 0, h6, _, _, _, _ => (win [5,6,3] [7,8,2,10,0] 0 0 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, h6, e0_7, trivial⟩ rfl)
            | 1, h6, _, _, _, _ => (win [5,6,3] [7,1,2,10] 0 1 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, h6, trivial⟩ rfl)
            | 2, h6, _, _, _, _ => (win [5,6,3] [7,8,2,10] 0 2 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, h6, trivial⟩ rfl)
            | 3, _, _, _, h, _ => False.elim (h rfl)
            | 4, _, _, _, _, h => False.elim (h rfl)
            | 5, h6, _, _, _, _ => (win [5,0,1,9,10] [7,8,2,3,4,11,12,6] 0 3 ⟨e5_0, e0_1, e1_9, h5, h6, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, e4_11, e11_12, e12_6, h1, trivial⟩ rfl)
            | 6, h6, _, _, _, _ => (win [5,0,1,9,10,6] [7,8,2,3,4,11,12] 1 3 ⟨e5_0, e0_1, e1_9, h5, h6, e6_0, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, e4_11, e11_12, h2, trivial⟩ rfl)
            | 7, h6, _, _, _, _ => (win [5,6,3] [7,8,2,10] 0 0 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, h6, trivial⟩ rfl)
            | 8, h6, _, _, _, _ => (win [5,6,3] [7,8,2,10] 0 1 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, h6, trivial⟩ rfl)
            | 9, h6, _, _, _, _ => (win [5,6,3] [7,8,2,10,9] 0 2 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, h6, e9_2, trivial⟩ rfl)
            | 10, _, _, h, _, _ => False.elim (h rfl)
            | 11, h6, _, _, _, _ => (win [5,6,1,9,10,11] [7,8,2,3,4,12] 0 3 ⟨e5_6, e6_1, e1_9, h5, h6, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, h2, trivial⟩ rfl)
            | 12, h6, _, _, _, _ => (win [5,6,1,9,10,12] [7,8,2,3,4,11] 0 3 ⟨e5_6, e6_1, e1_9, h5, h6, e12_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, e4_11, h3, trivial⟩ rfl)
            | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
          | 11, h5, _, _, _, _ => (win [5,6,1,9,11] [7,8,2,3,4,12] 0 3 ⟨e5_6, e6_1, e1_9, h5, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, h2, trivial⟩ rfl)
          | 12, h5, _, _, _, _ => (win [5,6,1,9,12] [7,8,2,3,4,11] 0 3 ⟨e5_6, e6_1, e1_9, h5, e12_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, e4_11, h3, trivial⟩ rfl)
          | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
        | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
      | 4, h3, _, _, _, _ => (win [5,6,3] [7,1,2,10,4,11] 0 4 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, h3, trivial⟩ rfl)
      | 5, _, _, _, h, _ => False.elim (h rfl)
      | 6, h3, _, _, _, _ => (match pick3 4 5 11 (by decide) with
        | ⟨w4, hw4, hl4, hv4, ha4, hb4⟩ =>
        match w4, hw4, hl4, hv4, ha4, hb4 with
        | 0, h4, _, _, _, _ => (win [5,6,3] [7,1,2,10,4,0] 0 1 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, h4, e0_1, trivial⟩ rfl)
        | 1, h4, _, _, _, _ => (win [5,6,3] [7,1,2,10,4] 0 1 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, h4, trivial⟩ rfl)
        | 2, h4, _, _, _, _ => (win [5,6,1,9,3] [7,8,2,10,4] 0 2 ⟨e5_6, e6_1, e1_9, e9_3, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, e10_4, h4, trivial⟩ rfl)
        | 3, h4, _, _, _, _ => (match pick3 9 2 3 (by decide) with
          | ⟨w5, hw5, hl5, hv5, ha5, hb5⟩ =>
          match w5, hw5, hl5, hv5, ha5, hb5 with
          | 0, h5, _, _, _, _ => (win [5,0,1,9] [7,8,2,3,4] 1 3 ⟨e5_0, e0_1, e1_9, h5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, trivial⟩ rfl)
          | 1, h5, _, _, _, _ => (win [5,6,1,9] [7,8,2,3,4] 2 3 ⟨e5_6, e6_1, e1_9, h5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, trivial⟩ rfl)
          | 2, _, _, _, h, _ => False.elim (h rfl)
          | 3, _, _, _, _, h => False.elim (h rfl)
          | 4, h5, _, _, _, _ => (match pick3 0 1 7 (by decide) with
            | ⟨w6, hw6, hl6, hv6, ha6, hb6⟩ =>
            match w6, hw6, hl6, hv6, ha6, hb6 with
            | 0, _, _, h, _, _ => False.elim (h rfl)
            | 1, _, _, _, h, _ => False.elim (h rfl)
            | 2, h6, _, _, _, _ => (win [5,0,2,3] [7,1,9,4,11,12,6] 0 1 ⟨e5_0, h6, e2_3, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, e4_11, e11_12, e12_6, e6_1, trivial⟩ rfl)
            | 3, h6, _, _, _, _ => (win [5,0,3] [7,1,2,10,4,11,12,6] 0 1 ⟨e5_0, h6, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, e11_12, e12_6, e6_1, trivial⟩ rfl)
            | 4, h6, _, _, _, _ => (match pick3 3 4 5 (by decide) with
              | ⟨w7, hw7, hl7, hv7, ha7, hb7⟩ =>
              match w7, hw7, hl7, hv7, ha7, hb7 with
              | 0, h7, _, _, _, _ => (win [5,6,1,9,4] [7,8,2,3,0] 0 0 ⟨e5_6, e6_1, e1_9, h5, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h7, e0_7, trivial⟩ rfl)
              | 1, h7, _, _, _, _ => (win [5,0,4] [7,1,2,3] 0 1 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_2, e2_3, h7, trivial⟩ rfl)
              | 2, h7, _, _, _, _ => (win [5,0,4] [7,1,2,3] 0 2 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_2, e2_3, h7, trivial⟩ rfl)
              | 3, _, _, h, _, _ => False.elim (h rfl)
              | 4, _, _, _, h, _ => False.elim (h rfl)
              | 5, _, _, _, _, h => False.elim (h rfl)
              | 6, h7, _, _, _, _ => (win [5,0,4] [7,1,2,3,6] 0 1 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_2, e2_3, h7, e6_1, trivial⟩ rfl)
              | 7, h7, _, _, _, _ => (win [5,0,4] [7,1,2,3] 0 0 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_2, e2_3, h7, trivial⟩ rfl)
              | 8, h7, _, _, _, _ => (win [5,6,1,9,4] [7,8,2,3] 0 1 ⟨e5_6, e6_1, e1_9, h5, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h7, trivial⟩ rfl)
              | 9, h7, _, _, _, _ => (win [5,0,4] [7,1,9,3] 0 2 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_9, e9_3, h7, trivial⟩ rfl)
              | 10, h7, _, _, _, _ => (win [5,0,4] [7,1,9,3,10] 0 3 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_9, e9_3, h7, e10_3, trivial⟩ rfl)
              | 11, h7, _, _, _, _ => (win [5,0,4] [7,1,9,3,11,12] 0 3 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_9, e9_3, h7, e11_12, h2, trivial⟩ rfl)
              | 12, h7, _, _, _, _ => (win [5,0,4] [7,1,9,3,12,6] 0 1 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_9, e9_3, h7, e12_6, e6_1, trivial⟩ rfl)
              | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
            | 5, h6, _, _, _, _ => (win [5,0] [7,1,2,3,4] 0 3 ⟨e5_0, h6, trivial⟩ ⟨e7_1, e1_2, e2_3, e3_4, h4, trivial⟩ rfl)
            | 6, h6, _, _, _, _ => (win [5,0,6] [7,1,2,3,4] 1 3 ⟨e5_0, h6, e6_0, trivial⟩ ⟨e7_1, e1_2, e2_3, e3_4, h4, trivial⟩ rfl)
            | 7, _, _, _, _, h => False.elim (h rfl)
            | 8, h6, _, _, _, _ => (win [5,0,8,2,3] [7,1,9,4,11,12,6] 0 1 ⟨e5_0, h6, e8_2, e2_3, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, e4_11, e11_12, e12_6, e6_1, trivial⟩ rfl)
            | 9, h6, _, _, _, _ => (win [5,0,9,3] [7,1,2,10,4,11,12,6] 0 1 ⟨e5_0, h6, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, e11_12, e12_6, e6_1, trivial⟩ rfl)
            | 10, h6, _, _, _, _ => (win [5,0,10,3] [7,1,9,4,11,12,6] 0 1 ⟨e5_0, h6, e10_3, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, e4_11, e11_12, e12_6, e6_1, trivial⟩ rfl)
            | 11, h6, _, _, _, _ => (win [5,0,11] [7,1,2,3,4] 0 3 ⟨e5_0, h6, e11_5, trivial⟩ ⟨e7_1, e1_2, e2_3, e3_4, h4, trivial⟩ rfl)
            | 12, h6, _, _, _, _ => (win [5,0,12] [7,1,2,3,4] 0 3 ⟨e5_0, h6, e12_5, trivial⟩ ⟨e7_1, e1_2, e2_3, e3_4, h4, trivial⟩ rfl)
            | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
          | 5, h5, _, _, _, _ => (win [5,6,1,9] [7,8,2,3,4] 0 3 ⟨e5_6, e6_1, e1_9, h5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, trivial⟩ rfl)
          | 6, h5, _, _, _, _ => (win [5,6,1,9] [7,8,2,3,4] 1 3 ⟨e5_6, e6_1, e1_9, h5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, trivial⟩ rfl)
          | 7, h5, _, _, _, _ => (win [5,6,3] [7,1,9] 0 0 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, trivial⟩ rfl)
          | 8, h5, _, _, _, _ => (win [5,6,3] [7,1,9,8] 0 1 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, e8_1, trivial⟩ rfl)
          | 9, _, _, h, _, _ => False.elim (h rfl)
          | 10, h5, _, _, _, _ => (match pick3 10 3 4 (by decide) with
            | ⟨w6, hw6, hl6, hv6, ha6, hb6⟩ =>
            match w6, hw6, hl6, hv6, ha6, hb6 with
            | 0, h6, _, _, _, _ => (win [5,0,1,9,10] [7,8,2,3,4] 1 3 ⟨e5_0, e0_1, e1_9, h5, h6, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, trivial⟩ rfl)
            | 1, h6, _, _, _, _ => (win [5,6,1,9,10] [7,8,2,3,4] 2 3 ⟨e5_6, e6_1, e1_9, h5, h6, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, trivial⟩ rfl)
            | 2, h6, _, _, _, _ => (win [5,6,3] [7,1,2,10] 0 2 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, h6, trivial⟩ rfl)
            | 3, _, _, _, h, _ => False.elim (h rfl)
            | 4, _, _, _, _, h => False.elim (h rfl)
            | 5, h6, _, _, _, _ => (win [5,6,1,9,10] [7,8,2,3,4] 0 3 ⟨e5_6, e6_1, e1_9, h5, h6, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, trivial⟩ rfl)
            | 6, h6, _, _, _, _ => (win [5,6,1,9,10] [7,8,2,3,4] 1 3 ⟨e5_6, e6_1, e1_9, h5, h6, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, trivial⟩ rfl)
            | 7, h6, _, _, _, _ => (win [5,6,3] [7,1,9,10] 0 0 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, h6, trivial⟩ rfl)
            | 8, h6, _, _, _, _ => (win [5,6,3] [7,1,9,10,8] 0 1 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, h6, e8_1, trivial⟩ rfl)
            | 9, h6, _, _, _, _ => (win [5,6,1,9,10] [7,8,2,3,4] 3 3 ⟨e5_6, e6_1, e1_9, h5, h6, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, trivial⟩ rfl)
            | 10, _, _, h, _, _ => False.elim (h rfl)
            | 11, h6, _, _, _, _ => (win [5,6,1,9,10,11] [7,8,2,3,4] 0 3 ⟨e5_6, e6_1, e1_9, h5, h6, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, trivial⟩ rfl)
            | 12, h6, _, _, _, _ => (win [5,6,1,9,10,12] [7,8,2,3,4] 0 3 ⟨e5_6, e6_1, e1_9, h5, h6, e12_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, trivial⟩ rfl)
            | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
          | 11, h5, _, _, _, _ => (win [5,6,1,9,11] [7,8,2,3,4] 0 3 ⟨e5_6, e6_1, e1_9, h5, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, trivial⟩ rfl)
          | 12, h5, _, _, _, _ => (win [5,6,1,9,12] [7,8,2,3,4] 0 3 ⟨e5_6, e6_1, e1_9, h5, e12_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, trivial⟩ rfl)
          | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
        | 4, _, _, h, _, _ => False.elim (h rfl)
        | 5, _, _, _, h, _ => False.elim (h rfl)
        | 6, h4, _, _, _, _ => (match pick3 9 2 3 (by decide) with
          | ⟨w5, hw5, hl5, hv5, ha5, hb5⟩ =>
          match w5, hw5, hl5, hv5, ha5, hb5 with
          | 0, h5, _, _, _, _ => (win [5,0,1,9] [7,8,2,3,4,6] 1 3 ⟨e5_0, e0_1, e1_9, h5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, h1, trivial⟩ rfl)
          | 1, h5, _, _, _, _ => (win [5,0,1,9] [7,8,2,3,4,6] 2 3 ⟨e5_0, e0_1, e1_9, h5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, h1, trivial⟩ rfl)
          | 2, _, _, _, h, _ => False.elim (h rfl)
          | 3, _, _, _, _, h => False.elim (h rfl)
          | 4, h5, _, _, _, _ => (match pick3 0 1 7 (by decide) with
            | ⟨w6, hw6, hl6, hv6, ha6, hb6⟩ =>
            match w6, hw6, hl6, hv6, ha6, hb6 with
            | 0, _, _, h, _, _ => False.elim (h rfl)
            | 1, _, _, _, h, _ => False.elim (h rfl)
            | 2, h6, _, _, _, _ => (win [5,0,2,3] [7,1,9,4,6] 0 1 ⟨e5_0, h6, e2_3, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, h4, e6_1, trivial⟩ rfl)
            | 3, h6, _, _, _, _ => (win [5,0,3] [7,1,9,4,6] 0 1 ⟨e5_0, h6, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, h4, e6_1, trivial⟩ rfl)
            | 4, h6, _, _, _, _ => (match pick3 3 4 5 (by decide) with
              | ⟨w7, hw7, hl7, hv7, ha7, hb7⟩ =>
              match w7, hw7, hl7, hv7, ha7, hb7 with
              | 0, h7, _, _, _, _ => (win [5,6,1,9,4] [7,8,2,3,0] 0 0 ⟨e5_6, e6_1, e1_9, h5, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h7, e0_7, trivial⟩ rfl)
              | 1, h7, _, _, _, _ => (win [5,0,4] [7,1,2,3] 0 1 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_2, e2_3, h7, trivial⟩ rfl)
              | 2, h7, _, _, _, _ => (win [5,0,4] [7,1,2,3] 0 2 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_2, e2_3, h7, trivial⟩ rfl)
              | 3, _, _, h, _, _ => False.elim (h rfl)
              | 4, _, _, _, h, _ => False.elim (h rfl)
              | 5, _, _, _, _, h => False.elim (h rfl)
              | 6, h7, _, _, _, _ => (win [5,0,4] [7,1,2,3,6] 0 1 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_2, e2_3, h7, e6_1, trivial⟩ rfl)
              | 7, h7, _, _, _, _ => (win [5,0,4] [7,1,2,3] 0 0 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_2, e2_3, h7, trivial⟩ rfl)
              | 8, h7, _, _, _, _ => (win [5,6,1,9,4] [7,8,2,3] 0 1 ⟨e5_6, e6_1, e1_9, h5, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h7, trivial⟩ rfl)
              | 9, h7, _, _, _, _ => (win [5,0,4] [7,8,2,3,9] 0 2 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h7, e9_2, trivial⟩ rfl)
              | 10, h7, _, _, _, _ => (win [5,0,4] [7,1,9,3,10] 0 3 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_9, e9_3, h7, e10_3, trivial⟩ rfl)
              | 11, h7, _, _, _, _ => (win [5,6,1,9,4] [7,8,2,3,11,12] 0 3 ⟨e5_6, e6_1, e1_9, h5, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h7, e11_12, h2, trivial⟩ rfl)
              | 12, h7, _, _, _, _ => (win [5,0,4] [7,1,9,3,12,6] 0 1 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_9, e9_3, h7, e12_6, e6_1, trivial⟩ rfl)
              | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
            | 5, h6, _, _, _, _ => (win [5,0] [7,1,2,3,4,6] 0 1 ⟨e5_0, h6, trivial⟩ ⟨e7_1, e1_2, e2_3, e3_4, h4, e6_1, trivial⟩ rfl)
            | 6, h6, _, _, _, _ => (win [5,0,6] [7,8,2,3,4,11,12] 1 3 ⟨e5_0, h6, e6_0, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, e4_11, e11_12, h2, trivial⟩ rfl)
            | 7, _, _, _, _, h => False.elim (h rfl)
            | 8, h6, _, _, _, _ => (win [5,0,8,2,3] [7,1,9,4,6] 0 1 ⟨e5_0, h6, e8_2, e2_3, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, h4, e6_1, trivial⟩ rfl)
            | 9, h6, _, _, _, _ => (win [5,0,9,3] [7,1,2,10,4,6] 0 1 ⟨e5_0, h6, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, h4, e6_1, trivial⟩ rfl)
            | 10, h6, _, _, _, _ => (win [5,0,10,3] [7,1,9,4,6] 0 1 ⟨e5_0, h6, e10_3, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, h4, e6_1, trivial⟩ rfl)
            | 11, h6, _, _, _, _ => (win [5,0,11] [7,1,2,3,4,6] 0 1 ⟨e5_0, h6, e11_5, trivial⟩ ⟨e7_1, e1_2, e2_3, e3_4, h4, e6_1, trivial⟩ rfl)
            | 12, h6, _, _, _, _ => (win [5,0,12] [7,1,2,3,4,6] 0 1 ⟨e5_0, h6, e12_5, trivial⟩ ⟨e7_1, e1_2, e2_3, e3_4, h4, e6_1, trivial⟩ rfl)
            | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
          | 5, h5, _, _, _, _ => (win [5,0,1,9] [7,8,2,3,4,6] 0 3 ⟨e5_0, e0_1, e1_9, h5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, h1, trivial⟩ rfl)
          | 6, h5, _, _, _, _ => (win [5,0,1,9,6] [7,8,2,3,4,11,12] 1 3 ⟨e5_0, e0_1, e1_9, h5, e6_0, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, e4_11, e11_12, h2, trivial⟩ rfl)
          | 7, h5, _, _, _, _ => (win [5,6,3] [7,1,9] 0 0 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, trivial⟩ rfl)
          | 8, h5, _, _, _, _ => (win [5,6,3] [7,1,9,8] 0 1 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, e8_1, trivial⟩ rfl)
          | 9, _, _, h, _, _ => False.elim (h rfl)
          | 10, h5, _, _, _, _ => (match pick3 10 3 4 (by decide) with
            | ⟨w6, hw6, hl6, hv6, ha6, hb6⟩ =>
            match w6, hw6, hl6, hv6, ha6, hb6 with
            | 0, h6, _, _, _, _ => (win [5,0,1,9,10] [7,8,2,3,4,6] 1 3 ⟨e5_0, e0_1, e1_9, h5, h6, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, h1, trivial⟩ rfl)
            | 1, h6, _, _, _, _ => (win [5,0,1,9,10] [7,8,2,3,4,6] 2 3 ⟨e5_0, e0_1, e1_9, h5, h6, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, h1, trivial⟩ rfl)
            | 2, h6, _, _, _, _ => (win [5,6,3] [7,1,2,10] 0 2 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, h6, trivial⟩ rfl)
            | 3, _, _, _, h, _ => False.elim (h rfl)
            | 4, _, _, _, _, h => False.elim (h rfl)
            | 5, h6, _, _, _, _ => (win [5,0,1,9,10] [7,8,2,3,4,6] 0 3 ⟨e5_0, e0_1, e1_9, h5, h6, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, h1, trivial⟩ rfl)
            | 6, h6, _, _, _, _ => (win [5,0,1,9,10,6] [7,8,2,3,4,11,12] 1 3 ⟨e5_0, e0_1, e1_9, h5, h6, e6_0, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, e4_11, e11_12, h2, trivial⟩ rfl)
            | 7, h6, _, _, _, _ => (win [5,6,3] [7,1,9,10] 0 0 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, h6, trivial⟩ rfl)
            | 8, h6, _, _, _, _ => (win [5,6,3] [7,1,9,10,8] 0 1 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, h6, e8_1, trivial⟩ rfl)
            | 9, h6, _, _, _, _ => (win [5,0,1,9,10] [7,8,2,3,4,6] 3 3 ⟨e5_0, e0_1, e1_9, h5, h6, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, h1, trivial⟩ rfl)
            | 10, _, _, h, _, _ => False.elim (h rfl)
            | 11, h6, _, _, _, _ => (win [5,0,1,9,10,11] [7,8,2,3,4,6] 0 3 ⟨e5_0, e0_1, e1_9, h5, h6, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, h1, trivial⟩ rfl)
            | 12, h6, _, _, _, _ => (win [5,0,1,9,10,12] [7,8,2,3,4,6] 0 3 ⟨e5_0, e0_1, e1_9, h5, h6, e12_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, h1, trivial⟩ rfl)
            | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
          | 11, h5, _, _, _, _ => (win [5,0,1,9,11] [7,8,2,3,4,6] 0 3 ⟨e5_0, e0_1, e1_9, h5, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, h1, trivial⟩ rfl)
          | 12, h5, _, _, _, _ => (win [5,0,1,9,12] [7,8,2,3,4,6] 0 3 ⟨e5_0, e0_1, e1_9, h5, e12_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, h1, trivial⟩ rfl)
          | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
        | 7, h4, _, _, _, _ => (win [5,6,3] [7,1,2,10,4] 0 0 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, h4, trivial⟩ rfl)
        | 8, h4, _, _, _, _ => (win [5,6,1,9,3] [7,8,2,10,4] 0 1 ⟨e5_6, e6_1, e1_9, e9_3, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, e10_4, h4, trivial⟩ rfl)
        | 9, h4, _, _, _, _ => (win [5,6,3] [7,8,2,10,4,9] 0 2 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, e10_4, h4, e9_2, trivial⟩ rfl)
        | 10, h4, _, _, _, _ => (win [5,0,1,9,3] [7,8,2,10,4] 0 3 ⟨e5_0, e0_1, e1_9, e9_3, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, e10_4, h4, trivial⟩ rfl)
        | 11, _, _, _, _, h => False.elim (h rfl)
        | 12, h4, _, _, _, _ => (match pick3 9 2 3 (by decide) with
          | ⟨w5, hw5, hl5, hv5, ha5, hb5⟩ =>
          match w5, hw5, hl5, hv5, ha5, hb5 with
          | 0, h5, _, _, _, _ => (win [5,6,3] [7,1,9,0] 0 1 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, e0_1, trivial⟩ rfl)
          | 1, h5, _, _, _, _ => (win [5,6,3] [7,1,9] 0 1 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, trivial⟩ rfl)
          | 2, _, _, _, h, _ => False.elim (h rfl)
          | 3, _, _, _, _, h => False.elim (h rfl)
          | 4, h5, _, _, _, _ => (match pick3 0 1 7 (by decide) with
            | ⟨w6, hw6, hl6, hv6, ha6, hb6⟩ =>
            match w6, hw6, hl6, hv6, ha6, hb6 with
            | 0, _, _, h, _, _ => False.elim (h rfl)
            | 1, _, _, _, h, _ => False.elim (h rfl)
            | 2, h6, _, _, _, _ => (win [5,0,2,3] [7,1,9,4,12,6] 0 1 ⟨e5_0, h6, e2_3, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, h4, e12_6, e6_1, trivial⟩ rfl)
            | 3, h6, _, _, _, _ => (win [5,0,3] [7,1,2,10,4,11,6] 0 1 ⟨e5_0, h6, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, h3, e6_1, trivial⟩ rfl)
            | 4, h6, _, _, _, _ => (match pick3 3 4 5 (by decide) with
              | ⟨w7, hw7, hl7, hv7, ha7, hb7⟩ =>
              match w7, hw7, hl7, hv7, ha7, hb7 with
              | 0, h7, _, _, _, _ => (win [5,6,1,9,4] [7,8,2,3,0] 0 0 ⟨e5_6, e6_1, e1_9, h5, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h7, e0_7, trivial⟩ rfl)
              | 1, h7, _, _, _, _ => (win [5,0,4] [7,1,2,3] 0 1 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_2, e2_3, h7, trivial⟩ rfl)
              | 2, h7, _, _, _, _ => (win [5,0,4] [7,1,2,3] 0 2 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_2, e2_3, h7, trivial⟩ rfl)
              | 3, _, _, h, _, _ => False.elim (h rfl)
              | 4, _, _, _, h, _ => False.elim (h rfl)
              | 5, _, _, _, _, h => False.elim (h rfl)
              | 6, h7, _, _, _, _ => (win [5,0,4] [7,1,2,3,6] 0 1 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_2, e2_3, h7, e6_1, trivial⟩ rfl)
              | 7, h7, _, _, _, _ => (win [5,0,4] [7,1,2,3] 0 0 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_2, e2_3, h7, trivial⟩ rfl)
              | 8, h7, _, _, _, _ => (win [5,0,4] [7,1,2,3,8] 0 1 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_2, e2_3, h7, e8_1, trivial⟩ rfl)
              | 9, h7, _, _, _, _ => (win [5,0,4] [7,1,9,3] 0 2 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_9, e9_3, h7, trivial⟩ rfl)
              | 10, h7, _, _, _, _ => (win [5,0,1,9,4] [7,8,2,3,10] 0 3 ⟨e5_0, e0_1, e1_9, h5, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h7, e10_3, trivial⟩ rfl)
              | 11, h7, _, _, _, _ => (win [5,0,4] [7,1,2,3,11,6] 0 1 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_2, e2_3, h7, h3, e6_1, trivial⟩ rfl)
              | 12, h7, _, _, _, _ => (win [5,6,1,9,4] [7,8,2,3,12] 0 3 ⟨e5_6, e6_1, e1_9, h5, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h7, h2, trivial⟩ rfl)
              | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
            | 5, h6, _, _, _, _ => (win [5,0] [7,1,2,3,4,12] 0 3 ⟨e5_0, h6, trivial⟩ ⟨e7_1, e1_2, e2_3, e3_4, h4, h2, trivial⟩ rfl)
            | 6, h6, _, _, _, _ => (win [5,0,6] [7,1,2,3,4,12] 1 3 ⟨e5_0, h6, e6_0, trivial⟩ ⟨e7_1, e1_2, e2_3, e3_4, h4, h2, trivial⟩ rfl)
            | 7, _, _, _, _, h => False.elim (h rfl)
            | 8, h6, _, _, _, _ => (win [5,0,8,2,3] [7,1,9,4,12,6] 0 1 ⟨e5_0, h6, e8_2, e2_3, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, h4, e12_6, e6_1, trivial⟩ rfl)
            | 9, h6, _, _, _, _ => (win [5,0,9,3] [7,1,2,10,4,11,6] 0 1 ⟨e5_0, h6, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, h3, e6_1, trivial⟩ rfl)
            | 10, h6, _, _, _, _ => (win [5,0,10,3] [7,1,9,4,11,6] 0 1 ⟨e5_0, h6, e10_3, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, e4_11, h3, e6_1, trivial⟩ rfl)
            | 11, h6, _, _, _, _ => (win [5,0,11] [7,1,2,3,4,12] 0 3 ⟨e5_0, h6, e11_5, trivial⟩ ⟨e7_1, e1_2, e2_3, e3_4, h4, h2, trivial⟩ rfl)
            | 12, h6, _, _, _, _ => (win [5,0,12] [7,1,2,3,4,11,6] 0 1 ⟨e5_0, h6, e12_5, trivial⟩ ⟨e7_1, e1_2, e2_3, e3_4, e4_11, h3, e6_1, trivial⟩ rfl)
            | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
          | 5, h5, _, _, _, _ => (win [5,0,1,9] [7,8,2,3,4,12] 0 3 ⟨e5_0, e0_1, e1_9, h5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, h2, trivial⟩ rfl)
          | 6, h5, _, _, _, _ => (win [5,6,1,9] [7,8,2,3,4,11,12] 1 3 ⟨e5_6, e6_1, e1_9, h5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, e4_11, e11_12, h2, trivial⟩ rfl)
          | 7, h5, _, _, _, _ => (win [5,6,3] [7,1,9] 0 0 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, trivial⟩ rfl)
          | 8, h5, _, _, _, _ => (win [5,6,3] [7,1,9,8] 0 1 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_9, h5, e8_1, trivial⟩ rfl)
          | 9, _, _, h, _, _ => False.elim (h rfl)
          | 10, h5, _, _, _, _ => (match pick3 10 3 4 (by decide) with
            | ⟨w6, hw6, hl6, hv6, ha6, hb6⟩ =>
            match w6, hw6, hl6, hv6, ha6, hb6 with
            | 0, h6, _, _, _, _ => (win [5,6,3] [7,8,2,10,0] 0 0 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, h6, e0_7, trivial⟩ rfl)
            | 1, h6, _, _, _, _ => (win [5,6,3] [7,1,2,10] 0 1 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, h6, trivial⟩ rfl)
            | 2, h6, _, _, _, _ => (win [5,6,3] [7,8,2,10] 0 2 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, h6, trivial⟩ rfl)
            | 3, _, _, _, h, _ => False.elim (h rfl)
            | 4, _, _, _, _, h => False.elim (h rfl)
            | 5, h6, _, _, _, _ => (win [5,0,1,9,10] [7,8,2,3,4,12] 0 3 ⟨e5_0, e0_1, e1_9, h5, h6, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, h2, trivial⟩ rfl)
            | 6, h6, _, _, _, _ => (win [5,0,1,9,10,6] [7,8,2,3,4,11,12] 1 3 ⟨e5_0, e0_1, e1_9, h5, h6, e6_0, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, e4_11, e11_12, h2, trivial⟩ rfl)
            | 7, h6, _, _, _, _ => (win [5,6,3] [7,8,2,10] 0 0 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, h6, trivial⟩ rfl)
            | 8, h6, _, _, _, _ => (win [5,6,3] [7,8,2,10] 0 1 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, h6, trivial⟩ rfl)
            | 9, h6, _, _, _, _ => (win [5,6,3] [7,8,2,10,9] 0 2 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, h6, e9_2, trivial⟩ rfl)
            | 10, _, _, h, _, _ => False.elim (h rfl)
            | 11, h6, _, _, _, _ => (win [5,6,1,9,10,11] [7,8,2,3,4,12] 0 3 ⟨e5_6, e6_1, e1_9, h5, h6, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, h2, trivial⟩ rfl)
            | 12, h6, _, _, _, _ => (win [5,0,1,9,10,12] [7,8,2,3,4,11,6] 0 3 ⟨e5_0, e0_1, e1_9, h5, h6, e12_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, e4_11, h3, h1, trivial⟩ rfl)
            | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
          | 11, h5, _, _, _, _ => (win [5,6,1,9,11] [7,8,2,3,4,12] 0 3 ⟨e5_6, e6_1, e1_9, h5, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h4, h2, trivial⟩ rfl)
          | 12, h5, _, _, _, _ => (win [5,0,1,9,12] [7,8,2,3,4,11,6] 0 3 ⟨e5_0, e0_1, e1_9, h5, e12_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, e4_11, h3, h1, trivial⟩ rfl)
          | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
        | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
      | 7, h3, _, _, _, _ => (win [5,6,3] [7,1,2,10,4,11] 0 0 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, h3, trivial⟩ rfl)
      | 8, h3, _, _, _, _ => (win [5,6,3] [7,1,2,10,4,11,8] 0 1 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, h3, e8_1, trivial⟩ rfl)
      | 9, h3, _, _, _, _ => (win [5,6,3] [7,1,2,10,4,11,9] 0 2 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, h3, e9_2, trivial⟩ rfl)
      | 10, h3, _, _, _, _ => (win [5,6,3] [7,1,2,10,4,11] 0 3 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, h3, trivial⟩ rfl)
      | 11, _, _, h, _, _ => False.elim (h rfl)
      | 12, _, _, _, _, h => False.elim (h rfl)
      | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
    | 4, h2, _, _, _, _ => (win [5,6,3] [7,1,2,10,4,11,12] 0 4 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, e11_12, h2, trivial⟩ rfl)
    | 5, _, _, _, h, _ => False.elim (h rfl)
    | 6, _, _, _, _, h => False.elim (h rfl)
    | 7, h2, _, _, _, _ => (win [5,6,3] [7,1,2,10,4,11,12] 0 0 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, e11_12, h2, trivial⟩ rfl)
    | 8, h2, _, _, _, _ => (win [5,6,3] [7,1,2,10,4,11,12,8] 0 1 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, e11_12, h2, e8_1, trivial⟩ rfl)
    | 9, h2, _, _, _, _ => (win [5,6,3] [7,8,2,10,4,11,12,9] 0 2 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, e10_4, e4_11, e11_12, h2, e9_2, trivial⟩ rfl)
    | 10, h2, _, _, _, _ => (win [5,6,3] [7,1,2,10,4,11,12] 0 3 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, e11_12, h2, trivial⟩ rfl)
    | 11, h2, _, _, _, _ => (win [5,6,3] [7,1,2,10,4,11,12] 0 5 ⟨e5_6, h1, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, e11_12, h2, trivial⟩ rfl)
    | 12, _, _, h, _, _ => False.elim (h rfl)
    | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
  | 4, h1, _, _, _, _ => (win [5,0,1,9,3] [7,8,2,10,4,11,12,6] 0 4 ⟨e5_0, e0_1, e1_9, e9_3, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, e10_4, e4_11, e11_12, e12_6, h1, trivial⟩ rfl)
  | 5, h1, _, _, _, _ => (match pick3 12 5 6 (by decide) with
    | ⟨w2, hw2, hl2, hv2, ha2, hb2⟩ =>
    match w2, hw2, hl2, hv2, ha2, hb2 with
    | 0, h2, _, _, _, _ => (win [5,6] [7,1,2,3,4,11,12,0] 0 1 ⟨e5_6, h1, trivial⟩ ⟨e7_1, e1_2, e2_3, e3_4, e4_11, e11_12, h2, e0_1, trivial⟩ rfl)
    | 1, h2, _, _, _, _ => (win [5,6] [7,1,2,3,4,11,12] 0 1 ⟨e5_6, h1, trivial⟩ ⟨e7_1, e1_2, e2_3, e3_4, e4_11, e11_12, h2, trivial⟩ rfl)
    | 2, h2, _, _, _, _ => (win [5,6] [7,1,2,3,4,11,12] 0 2 ⟨e5_6, h1, trivial⟩ ⟨e7_1, e1_2, e2_3, e3_4, e4_11, e11_12, h2, trivial⟩ rfl)
    | 3, h2, _, _, _, _ => (win [5,6] [7,1,2,3,4,11,12] 0 3 ⟨e5_6, h1, trivial⟩ ⟨e7_1, e1_2, e2_3, e3_4, e4_11, e11_12, h2, trivial⟩ rfl)
    | 4, h2, _, _, _, _ => (win [5,6] [7,1,2,3,4,11,12] 0 4 ⟨e5_6, h1, trivial⟩ ⟨e7_1, e1_2, e2_3, e3_4, e4_11, e11_12, h2, trivial⟩ rfl)
    | 5, _, _, _, h, _ => False.elim (h rfl)
    | 6, _, _, _, _, h => False.elim (h rfl)
    | 7, h2, _, _, _, _ => (win [5,6] [7,1,2,3,4,11,12] 0 0 ⟨e5_6, h1, trivial⟩ ⟨e7_1, e1_2, e2_3, e3_4, e4_11, e11_12, h2, trivial⟩ rfl)
    | 8, h2, _, _, _, _ => (win [5,6] [7,1,2,3,4,11,12,8] 0 1 ⟨e5_6, h1, trivial⟩ ⟨e7_1, e1_2, e2_3, e3_4, e4_11, e11_12, h2, e8_1, trivial⟩ rfl)
    | 9, h2, _, _, _, _ => (win [5,6] [7,1,2,3,4,11,12,9] 0 2 ⟨e5_6, h1, trivial⟩ ⟨e7_1, e1_2, e2_3, e3_4, e4_11, e11_12, h2, e9_2, trivial⟩ rfl)
    | 10, h2, _, _, _, _ => (win [5,6] [7,1,2,10,4,11,12] 0 3 ⟨e5_6, h1, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, e11_12, h2, trivial⟩ rfl)
    | 11, h2, _, _, _, _ => (win [5,6] [7,1,2,3,4,11,12] 0 5 ⟨e5_6, h1, trivial⟩ ⟨e7_1, e1_2, e2_3, e3_4, e4_11, e11_12, h2, trivial⟩ rfl)
    | 12, _, _, h, _, _ => False.elim (h rfl)
    | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
  | 6, _, _, h, _, _ => False.elim (h rfl)
  | 7, h1, _, _, _, _ => (win [5,0,1,9,3] [7,8,2,10,4,11,12,6] 0 0 ⟨e5_0, e0_1, e1_9, e9_3, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, e10_4, e4_11, e11_12, e12_6, h1, trivial⟩ rfl)
  | 8, h1, _, _, _, _ => (win [5,0,1,9,3] [7,8,2,10,4,11,12,6] 0 1 ⟨e5_0, e0_1, e1_9, e9_3, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, e10_4, e4_11, e11_12, e12_6, h1, trivial⟩ rfl)
  | 9, h1, _, _, _, _ => (match pick3 12 5 6 (by decide) with
    | ⟨w2, hw2, hl2, hv2, ha2, hb2⟩ =>
    match w2, hw2, hl2, hv2, ha2, hb2 with
    | 0, h2, _, _, _, _ => (win [5,6,9,3] [7,1,2,10,4,11,12,0] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, e11_12, h2, e0_1, trivial⟩ rfl)
    | 1, h2, _, _, _, _ => (win [5,6,9,3] [7,1,2,10,4,11,12] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, e11_12, h2, trivial⟩ rfl)
    | 2, h2, _, _, _, _ => (win [5,6,9,3] [7,1,2,10,4,11,12] 0 2 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, e11_12, h2, trivial⟩ rfl)
    | 3, h2, _, _, _, _ => (match pick3 11 5 12 (by decide) with
      | ⟨w3, hw3, hl3, hv3, ha3, hb3⟩ =>
      match w3, hw3, hl3, hv3, ha3, hb3 with
      | 0, h3, _, _, _, _ => (win [5,6,9,3] [7,1,2,10,4,11,0] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, h3, e0_1, trivial⟩ rfl)
      | 1, h3, _, _, _, _ => (win [5,6,9,3] [7,1,2,10,4,11] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, h3, trivial⟩ rfl)
      | 2, h3, _, _, _, _ => (win [5,6,9,3] [7,1,2,10,4,11] 0 2 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, h3, trivial⟩ rfl)
      | 3, h3, _, _, _, _ => (match pick3 1 2 9 (by decide) with
        | ⟨w4, hw4, hl4, hv4, ha4, hb4⟩ =>
        match w4, hw4, hl4, hv4, ha4, hb4 with
        | 0, h4, _, _, _, _ => (win [5,6,9,3] [7,1,0] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, h4, e0_1, trivial⟩ rfl)
        | 1, _, _, h, _, _ => False.elim (h rfl)
        | 2, _, _, _, h, _ => False.elim (h rfl)
        | 3, h4, _, _, _, _ => (win [5,0,1,3] [7,8,2,10,4,11,12,6,9] 0 2 ⟨e5_0, e0_1, h4, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, e10_4, e4_11, e11_12, e12_6, h1, e9_2, trivial⟩ rfl)
        | 4, h4, _, _, _, _ => (match pick3 10 3 4 (by decide) with
          | ⟨w5, hw5, hl5, hv5, ha5, hb5⟩ =>
          match w5, hw5, hl5, hv5, ha5, hb5 with
          | 0, h5, _, _, _, _ => (win [5,6,9,3] [7,8,2,10,0] 0 0 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, h5, e0_7, trivial⟩ rfl)
          | 1, h5, _, _, _, _ => (win [5,6,9,3] [7,1,2,10] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, h5, trivial⟩ rfl)
          | 2, h5, _, _, _, _ => (win [5,6,9,3] [7,8,2,10] 0 2 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, h5, trivial⟩ rfl)
          | 3, _, _, _, h, _ => False.elim (h rfl)
          | 4, _, _, _, _, h => False.elim (h rfl)
          | 5, h5, _, _, _, _ => (win [5,6,9,2,10] [7,1,4,11,12,3] 0 2 ⟨e5_6, h1, e9_2, e2_10, h5, trivial⟩ ⟨e7_1, h4, e4_11, e11_12, h2, e3_4, trivial⟩ rfl)
          | 6, h5, _, _, _, _ => (win [5,0,1,4] [7,8,2,10,6,9] 0 2 ⟨e5_0, e0_1, h4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_10, h5, h1, e9_2, trivial⟩ rfl)
          | 7, h5, _, _, _, _ => (win [5,6,9,3] [7,8,2,10] 0 0 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, h5, trivial⟩ rfl)
          | 8, h5, _, _, _, _ => (win [5,6,9,3] [7,8,2,10] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, h5, trivial⟩ rfl)
          | 9, h5, _, _, _, _ => (win [5,6,1,4] [7,8,2,10,9] 0 2 ⟨e5_6, e6_1, h4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_10, h5, e9_2, trivial⟩ rfl)
          | 10, _, _, h, _, _ => False.elim (h rfl)
          | 11, h5, _, _, _, _ => (win [5,0,1,4] [7,8,2,10,11,12,6,9] 0 2 ⟨e5_0, e0_1, h4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_10, h5, e11_12, e12_6, h1, e9_2, trivial⟩ rfl)
          | 12, h5, _, _, _, _ => (win [5,6,9,2,10,12] [7,1,4,11,3] 0 2 ⟨e5_6, h1, e9_2, e2_10, h5, e12_5, trivial⟩ ⟨e7_1, h4, e4_11, h3, e3_4, trivial⟩ rfl)
          | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
        | 5, h4, _, _, _, _ => (win [5,6,1] [7,8,2,3,4,11,12] 0 3 ⟨e5_6, e6_1, h4, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, e4_11, e11_12, h2, trivial⟩ rfl)
        | 6, h4, _, _, _, _ => (win [5,0,1,6] [7,8,2,3,4,11,12] 1 3 ⟨e5_0, e0_1, h4, e6_0, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, e4_11, e11_12, h2, trivial⟩ rfl)
        | 7, h4, _, _, _, _ => (win [5,6,9,3] [7,1] 0 0 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, h4, trivial⟩ rfl)
        | 8, h4, _, _, _, _ => (win [5,6,9,3] [7,1,8] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, h4, e8_1, trivial⟩ rfl)
        | 9, _, _, _, _, h => False.elim (h rfl)
        | 10, h4, _, _, _, _ => (match pick3 2 3 10 (by decide) with
          | ⟨w5, hw5, hl5, hv5, ha5, hb5⟩ =>
          match w5, hw5, hl5, hv5, ha5, hb5 with
          | 0, h5, _, _, _, _ => (win [5,6,9,3] [7,1,2,0] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, h5, e0_1, trivial⟩ rfl)
          | 1, h5, _, _, _, _ => (win [5,6,9,3] [7,1,2] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, h5, trivial⟩ rfl)
          | 2, _, _, h, _, _ => False.elim (h rfl)
          | 3, _, _, _, h, _ => False.elim (h rfl)
          | 4, h5, _, _, _, _ => (win [5,0,1,10,3] [7,8,2,4,11,12,6,9] 0 2 ⟨e5_0, e0_1, h4, e10_3, e3_5, trivial⟩ ⟨e7_8, e8_2, h5, e4_11, e11_12, e12_6, h1, e9_2, trivial⟩ rfl)
          | 5, h5, _, _, _, _ => (win [5,6,9,2] [7,1,10,3,4,11,12] 0 3 ⟨e5_6, h1, e9_2, h5, trivial⟩ ⟨e7_1, h4, e10_3, e3_4, e4_11, e11_12, h2, trivial⟩ rfl)
          | 6, h5, _, _, _, _ => (win [5,0,1,10,4] [7,8,2,6,9] 0 2 ⟨e5_0, e0_1, h4, e10_4, e4_5, trivial⟩ ⟨e7_8, e8_2, h5, h1, e9_2, trivial⟩ rfl)
          | 7, h5, _, _, _, _ => (win [5,6,9,3] [7,1,2] 0 0 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, h5, trivial⟩ rfl)
          | 8, h5, _, _, _, _ => (win [5,0,1,9,3] [7,8,2] 0 1 ⟨e5_0, e0_1, e1_9, e9_3, e3_5, trivial⟩ ⟨e7_8, e8_2, h5, trivial⟩ rfl)
          | 9, h5, _, _, _, _ => (win [5,6,1,10,3] [7,8,2,9] 0 2 ⟨e5_6, e6_1, h4, e10_3, e3_5, trivial⟩ ⟨e7_8, e8_2, h5, e9_2, trivial⟩ rfl)
          | 10, _, _, _, _, h => False.elim (h rfl)
          | 11, h5, _, _, _, _ => (win [5,0,1,10,3] [7,8,2,11,12,6,9] 0 2 ⟨e5_0, e0_1, h4, e10_3, e3_5, trivial⟩ ⟨e7_8, e8_2, h5, e11_12, e12_6, h1, e9_2, trivial⟩ rfl)
          | 12, h5, _, _, _, _ => (win [5,6,9,2,12] [7,1,10,3,4,11] 0 3 ⟨e5_6, h1, e9_2, h5, e12_5, trivial⟩ ⟨e7_1, h4, e10_3, e3_4, e4_11, h3, trivial⟩ rfl)
          | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
        | 11, h4, _, _, _, _ => (match pick3 3 4 5 (by decide) with
          | ⟨w5, hw5, hl5, hv5, ha5, hb5⟩ =>
          match w5, hw5, hl5, hv5, ha5, hb5 with
          | 0, h5, _, _, _, _ => (win [5,6,1,11] [7,8,2,3,0] 0 0 ⟨e5_6, e6_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, e0_7, trivial⟩ rfl)
          | 1, h5, _, _, _, _ => (win [5,6,9,2,10,4] [7,1,11,12,3] 0 1 ⟨e5_6, h1, e9_2, e2_10, e10_4, e4_5, trivial⟩ ⟨e7_1, h4, e11_12, h2, h5, trivial⟩ rfl)
          | 2, h5, _, _, _, _ => (win [5,6,1,11] [7,8,2,3] 0 2 ⟨e5_6, e6_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, trivial⟩ rfl)
          | 3, _, _, h, _, _ => False.elim (h rfl)
          | 4, _, _, _, h, _ => False.elim (h rfl)
          | 5, _, _, _, _, h => False.elim (h rfl)
          | 6, h5, _, _, _, _ => (win [5,0,1,11] [7,8,2,3,6,9] 0 2 ⟨e5_0, e0_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, h1, e9_2, trivial⟩ rfl)
          | 7, h5, _, _, _, _ => (win [5,6,1,11] [7,8,2,3] 0 0 ⟨e5_6, e6_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, trivial⟩ rfl)
          | 8, h5, _, _, _, _ => (win [5,6,1,11] [7,8,2,3] 0 1 ⟨e5_6, e6_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, trivial⟩ rfl)
          | 9, h5, _, _, _, _ => (win [5,6,1,11] [7,8,2,3,9] 0 2 ⟨e5_6, e6_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, e9_2, trivial⟩ rfl)
          | 10, h5, _, _, _, _ => (win [5,0,1,11] [7,8,2,3,10] 0 3 ⟨e5_0, e0_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, e10_3, trivial⟩ rfl)
          | 11, h5, _, _, _, _ => (win [5,6,9,2,10,4] [7,1,11,12,3] 0 2 ⟨e5_6, h1, e9_2, e2_10, e10_4, e4_5, trivial⟩ ⟨e7_1, h4, e11_12, h2, h5, trivial⟩ rfl)
          | 12, h5, _, _, _, _ => (win [5,0,1,11] [7,8,2,3,12,6,9] 0 2 ⟨e5_0, e0_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, e12_6, h1, e9_2, trivial⟩ rfl)
          | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
        | 12, h4, _, _, _, _ => (win [5,6,1,12] [7,8,2,3,4,11] 0 3 ⟨e5_6, e6_1, h4, e12_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, e4_11, h3, trivial⟩ rfl)
        | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
      | 4, h3, _, _, _, _ => (win [5,6,9,3] [7,1,2,10,4,11] 0 4 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, h3, trivial⟩ rfl)
      | 5, _, _, _, h, _ => False.elim (h rfl)
      | 6, h3, _, _, _, _ => (match pick3 1 2 9 (by decide) with
        | ⟨w4, hw4, hl4, hv4, ha4, hb4⟩ =>
        match w4, hw4, hl4, hv4, ha4, hb4 with
        | 0, h4, _, _, _, _ => (win [5,6,9,3] [7,1,0] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, h4, e0_1, trivial⟩ rfl)
        | 1, _, _, h, _, _ => False.elim (h rfl)
        | 2, _, _, _, h, _ => False.elim (h rfl)
        | 3, h4, _, _, _, _ => (win [5,0,1,3] [7,8,2,10,4,11,12,6,9] 0 2 ⟨e5_0, e0_1, h4, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, e10_4, e4_11, e11_12, e12_6, h1, e9_2, trivial⟩ rfl)
        | 4, h4, _, _, _, _ => (match pick3 10 3 4 (by decide) with
          | ⟨w5, hw5, hl5, hv5, ha5, hb5⟩ =>
          match w5, hw5, hl5, hv5, ha5, hb5 with
          | 0, h5, _, _, _, _ => (win [5,6,9,3] [7,8,2,10,0] 0 0 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, h5, e0_7, trivial⟩ rfl)
          | 1, h5, _, _, _, _ => (win [5,6,9,3] [7,1,2,10] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, h5, trivial⟩ rfl)
          | 2, h5, _, _, _, _ => (win [5,6,9,3] [7,8,2,10] 0 2 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, h5, trivial⟩ rfl)
          | 3, _, _, _, h, _ => False.elim (h rfl)
          | 4, _, _, _, _, h => False.elim (h rfl)
          | 5, h5, _, _, _, _ => (win [5,6,9,2,10] [7,1,4,11,12,3] 0 2 ⟨e5_6, h1, e9_2, e2_10, h5, trivial⟩ ⟨e7_1, h4, e4_11, e11_12, h2, e3_4, trivial⟩ rfl)
          | 6, h5, _, _, _, _ => (win [5,0,1,4] [7,8,2,10,6,9] 0 2 ⟨e5_0, e0_1, h4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_10, h5, h1, e9_2, trivial⟩ rfl)
          | 7, h5, _, _, _, _ => (win [5,6,9,3] [7,8,2,10] 0 0 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, h5, trivial⟩ rfl)
          | 8, h5, _, _, _, _ => (win [5,6,9,3] [7,8,2,10] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, h5, trivial⟩ rfl)
          | 9, h5, _, _, _, _ => (win [5,6,1,4] [7,8,2,10,9] 0 2 ⟨e5_6, e6_1, h4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_10, h5, e9_2, trivial⟩ rfl)
          | 10, _, _, h, _, _ => False.elim (h rfl)
          | 11, h5, _, _, _, _ => (win [5,0,1,4] [7,8,2,10,11,12,6,9] 0 2 ⟨e5_0, e0_1, h4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_10, h5, e11_12, e12_6, h1, e9_2, trivial⟩ rfl)
          | 12, h5, _, _, _, _ => (win [5,0,1,4] [7,8,2,10,12,6,9] 0 2 ⟨e5_0, e0_1, h4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_10, h5, e12_6, h1, e9_2, trivial⟩ rfl)
          | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
        | 5, h4, _, _, _, _ => (win [5,6,1] [7,8,2,3,4,11,12] 0 3 ⟨e5_6, e6_1, h4, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, e4_11, e11_12, h2, trivial⟩ rfl)
        | 6, h4, _, _, _, _ => (win [5,0,1,6] [7,8,2,3,4,11,12] 1 3 ⟨e5_0, e0_1, h4, e6_0, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, e4_11, e11_12, h2, trivial⟩ rfl)
        | 7, h4, _, _, _, _ => (win [5,6,9,3] [7,1] 0 0 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, h4, trivial⟩ rfl)
        | 8, h4, _, _, _, _ => (win [5,6,9,3] [7,1,8] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, h4, e8_1, trivial⟩ rfl)
        | 9, _, _, _, _, h => False.elim (h rfl)
        | 10, h4, _, _, _, _ => (match pick3 2 3 10 (by decide) with
          | ⟨w5, hw5, hl5, hv5, ha5, hb5⟩ =>
          match w5, hw5, hl5, hv5, ha5, hb5 with
          | 0, h5, _, _, _, _ => (win [5,6,9,3] [7,1,2,0] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, h5, e0_1, trivial⟩ rfl)
          | 1, h5, _, _, _, _ => (win [5,6,9,3] [7,1,2] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, h5, trivial⟩ rfl)
          | 2, _, _, h, _, _ => False.elim (h rfl)
          | 3, _, _, _, h, _ => False.elim (h rfl)
          | 4, h5, _, _, _, _ => (win [5,0,1,10,3] [7,8,2,4,11,12,6,9] 0 2 ⟨e5_0, e0_1, h4, e10_3, e3_5, trivial⟩ ⟨e7_8, e8_2, h5, e4_11, e11_12, e12_6, h1, e9_2, trivial⟩ rfl)
          | 5, h5, _, _, _, _ => (win [5,6,9,2] [7,1,10,3,4,11,12] 0 3 ⟨e5_6, h1, e9_2, h5, trivial⟩ ⟨e7_1, h4, e10_3, e3_4, e4_11, e11_12, h2, trivial⟩ rfl)
          | 6, h5, _, _, _, _ => (win [5,0,1,10,4] [7,8,2,6,9] 0 2 ⟨e5_0, e0_1, h4, e10_4, e4_5, trivial⟩ ⟨e7_8, e8_2, h5, h1, e9_2, trivial⟩ rfl)
          | 7, h5, _, _, _, _ => (win [5,6,9,3] [7,1,2] 0 0 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, h5, trivial⟩ rfl)
          | 8, h5, _, _, _, _ => (win [5,0,1,9,3] [7,8,2] 0 1 ⟨e5_0, e0_1, e1_9, e9_3, e3_5, trivial⟩ ⟨e7_8, e8_2, h5, trivial⟩ rfl)
          | 9, h5, _, _, _, _ => (win [5,6,1,10,3] [7,8,2,9] 0 2 ⟨e5_6, e6_1, h4, e10_3, e3_5, trivial⟩ ⟨e7_8, e8_2, h5, e9_2, trivial⟩ rfl)
          | 10, _, _, _, _, h => False.elim (h rfl)
          | 11, h5, _, _, _, _ => (win [5,0,1,10,3] [7,8,2,11,12,6,9] 0 2 ⟨e5_0, e0_1, h4, e10_3, e3_5, trivial⟩ ⟨e7_8, e8_2, h5, e11_12, e12_6, h1, e9_2, trivial⟩ rfl)
          | 12, h5, _, _, _, _ => (win [5,0,1,10,3] [7,8,2,12,6,9] 0 2 ⟨e5_0, e0_1, h4, e10_3, e3_5, trivial⟩ ⟨e7_8, e8_2, h5, e12_6, h1, e9_2, trivial⟩ rfl)
          | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
        | 11, h4, _, _, _, _ => (match pick3 3 4 5 (by decide) with
          | ⟨w5, hw5, hl5, hv5, ha5, hb5⟩ =>
          match w5, hw5, hl5, hv5, ha5, hb5 with
          | 0, h5, _, _, _, _ => (win [5,6,1,11] [7,8,2,3,0] 0 0 ⟨e5_6, e6_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, e0_7, trivial⟩ rfl)
          | 1, h5, _, _, _, _ => (win [5,6,9,2,10,4] [7,1,11,12,3] 0 1 ⟨e5_6, h1, e9_2, e2_10, e10_4, e4_5, trivial⟩ ⟨e7_1, h4, e11_12, h2, h5, trivial⟩ rfl)
          | 2, h5, _, _, _, _ => (win [5,6,1,11] [7,8,2,3] 0 2 ⟨e5_6, e6_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, trivial⟩ rfl)
          | 3, _, _, h, _, _ => False.elim (h rfl)
          | 4, _, _, _, h, _ => False.elim (h rfl)
          | 5, _, _, _, _, h => False.elim (h rfl)
          | 6, h5, _, _, _, _ => (win [5,0,1,11] [7,8,2,3,6,9] 0 2 ⟨e5_0, e0_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, h1, e9_2, trivial⟩ rfl)
          | 7, h5, _, _, _, _ => (win [5,6,1,11] [7,8,2,3] 0 0 ⟨e5_6, e6_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, trivial⟩ rfl)
          | 8, h5, _, _, _, _ => (win [5,6,1,11] [7,8,2,3] 0 1 ⟨e5_6, e6_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, trivial⟩ rfl)
          | 9, h5, _, _, _, _ => (win [5,6,1,11] [7,8,2,3,9] 0 2 ⟨e5_6, e6_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, e9_2, trivial⟩ rfl)
          | 10, h5, _, _, _, _ => (win [5,0,1,11] [7,8,2,3,10] 0 3 ⟨e5_0, e0_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, e10_3, trivial⟩ rfl)
          | 11, h5, _, _, _, _ => (win [5,6,9,2,10,4] [7,1,11,12,3] 0 2 ⟨e5_6, h1, e9_2, e2_10, e10_4, e4_5, trivial⟩ ⟨e7_1, h4, e11_12, h2, h5, trivial⟩ rfl)
          | 12, h5, _, _, _, _ => (win [5,6,1,11] [7,8,2,3,12] 0 3 ⟨e5_6, e6_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, h2, trivial⟩ rfl)
          | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
        | 12, h4, _, _, _, _ => (win [5,0,1,12] [7,8,2,10,4,11,6,9] 0 2 ⟨e5_0, e0_1, h4, e12_5, trivial⟩ ⟨e7_8, e8_2, e2_10, e10_4, e4_11, h3, h1, e9_2, trivial⟩ rfl)
        | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
      | 7, h3, _, _, _, _ => (win [5,6,9,3] [7,1,2,10,4,11] 0 0 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, h3, trivial⟩ rfl)
      | 8, h3, _, _, _, _ => (win [5,6,9,3] [7,1,2,10,4,11,8] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, h3, e8_1, trivial⟩ rfl)
      | 9, h3, _, _, _, _ => (match pick3 1 2 9 (by decide) with
        | ⟨w4, hw4, hl4, hv4, ha4, hb4⟩ =>
        match w4, hw4, hl4, hv4, ha4, hb4 with
        | 0, h4, _, _, _, _ => (win [5,6,9,3] [7,1,0] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, h4, e0_1, trivial⟩ rfl)
        | 1, _, _, h, _, _ => False.elim (h rfl)
        | 2, _, _, _, h, _ => False.elim (h rfl)
        | 3, h4, _, _, _, _ => (win [5,6,1,3] [7,8,2,10,4,11,9] 0 2 ⟨e5_6, e6_1, h4, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, e10_4, e4_11, h3, e9_2, trivial⟩ rfl)
        | 4, h4, _, _, _, _ => (match pick3 10 3 4 (by decide) with
          | ⟨w5, hw5, hl5, hv5, ha5, hb5⟩ =>
          match w5, hw5, hl5, hv5, ha5, hb5 with
          | 0, h5, _, _, _, _ => (win [5,6,9,3] [7,8,2,10,0] 0 0 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, h5, e0_7, trivial⟩ rfl)
          | 1, h5, _, _, _, _ => (win [5,6,9,3] [7,1,2,10] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, h5, trivial⟩ rfl)
          | 2, h5, _, _, _, _ => (win [5,6,9,3] [7,8,2,10] 0 2 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, h5, trivial⟩ rfl)
          | 3, _, _, _, h, _ => False.elim (h rfl)
          | 4, _, _, _, _, h => False.elim (h rfl)
          | 5, h5, _, _, _, _ => (win [5,6,9,2,10] [7,1,4,11,12,3] 0 2 ⟨e5_6, h1, e9_2, e2_10, h5, trivial⟩ ⟨e7_1, h4, e4_11, e11_12, h2, e3_4, trivial⟩ rfl)
          | 6, h5, _, _, _, _ => (win [5,0,1,4] [7,8,2,10,6,9] 0 2 ⟨e5_0, e0_1, h4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_10, h5, h1, e9_2, trivial⟩ rfl)
          | 7, h5, _, _, _, _ => (win [5,6,9,3] [7,8,2,10] 0 0 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, h5, trivial⟩ rfl)
          | 8, h5, _, _, _, _ => (win [5,6,9,3] [7,8,2,10] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, h5, trivial⟩ rfl)
          | 9, h5, _, _, _, _ => (win [5,6,1,4] [7,8,2,10,9] 0 2 ⟨e5_6, e6_1, h4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_10, h5, e9_2, trivial⟩ rfl)
          | 10, _, _, h, _, _ => False.elim (h rfl)
          | 11, h5, _, _, _, _ => (win [5,6,1,4] [7,8,2,10,11,9] 0 2 ⟨e5_6, e6_1, h4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_10, h5, h3, e9_2, trivial⟩ rfl)
          | 12, h5, _, _, _, _ => (win [5,0,1,4] [7,8,2,10,12,6,9] 0 2 ⟨e5_0, e0_1, h4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_10, h5, e12_6, h1, e9_2, trivial⟩ rfl)
          | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
        | 5, h4, _, _, _, _ => (win [5,6,1] [7,8,2,3,4,11,12] 0 3 ⟨e5_6, e6_1, h4, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, e4_11, e11_12, h2, trivial⟩ rfl)
        | 6, h4, _, _, _, _ => (win [5,0,1,6] [7,8,2,3,4,11,12] 1 3 ⟨e5_0, e0_1, h4, e6_0, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, e4_11, e11_12, h2, trivial⟩ rfl)
        | 7, h4, _, _, _, _ => (win [5,6,9,3] [7,1] 0 0 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, h4, trivial⟩ rfl)
        | 8, h4, _, _, _, _ => (win [5,6,9,3] [7,1,8] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, h4, e8_1, trivial⟩ rfl)
        | 9, _, _, _, _, h => False.elim (h rfl)
        | 10, h4, _, _, _, _ => (match pick3 2 3 10 (by decide) with
          | ⟨w5, hw5, hl5, hv5, ha5, hb5⟩ =>
          match w5, hw5, hl5, hv5, ha5, hb5 with
          | 0, h5, _, _, _, _ => (win [5,6,9,3] [7,1,2,0] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, h5, e0_1, trivial⟩ rfl)
          | 1, h5, _, _, _, _ => (win [5,6,9,3] [7,1,2] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, h5, trivial⟩ rfl)
          | 2, _, _, h, _, _ => False.elim (h rfl)
          | 3, _, _, _, h, _ => False.elim (h rfl)
          | 4, h5, _, _, _, _ => (win [5,6,1,10,3] [7,8,2,4,11,9] 0 2 ⟨e5_6, e6_1, h4, e10_3, e3_5, trivial⟩ ⟨e7_8, e8_2, h5, e4_11, h3, e9_2, trivial⟩ rfl)
          | 5, h5, _, _, _, _ => (win [5,6,9,2] [7,1,10,3,4,11,12] 0 3 ⟨e5_6, h1, e9_2, h5, trivial⟩ ⟨e7_1, h4, e10_3, e3_4, e4_11, e11_12, h2, trivial⟩ rfl)
          | 6, h5, _, _, _, _ => (win [5,0,1,10,4] [7,8,2,6,9] 0 2 ⟨e5_0, e0_1, h4, e10_4, e4_5, trivial⟩ ⟨e7_8, e8_2, h5, h1, e9_2, trivial⟩ rfl)
          | 7, h5, _, _, _, _ => (win [5,6,9,3] [7,1,2] 0 0 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, h5, trivial⟩ rfl)
          | 8, h5, _, _, _, _ => (win [5,0,1,9,3] [7,8,2] 0 1 ⟨e5_0, e0_1, e1_9, e9_3, e3_5, trivial⟩ ⟨e7_8, e8_2, h5, trivial⟩ rfl)
          | 9, h5, _, _, _, _ => (win [5,6,1,10,3] [7,8,2,9] 0 2 ⟨e5_6, e6_1, h4, e10_3, e3_5, trivial⟩ ⟨e7_8, e8_2, h5, e9_2, trivial⟩ rfl)
          | 10, _, _, _, _, h => False.elim (h rfl)
          | 11, h5, _, _, _, _ => (win [5,6,1,10,3] [7,8,2,11,9] 0 2 ⟨e5_6, e6_1, h4, e10_3, e3_5, trivial⟩ ⟨e7_8, e8_2, h5, h3, e9_2, trivial⟩ rfl)
          | 12, h5, _, _, _, _ => (win [5,0,1,10,3] [7,8,2,12,6,9] 0 2 ⟨e5_0, e0_1, h4, e10_3, e3_5, trivial⟩ ⟨e7_8, e8_2, h5, e12_6, h1, e9_2, trivial⟩ rfl)
          | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
        | 11, h4, _, _, _, _ => (match pick3 3 4 5 (by decide) with
          | ⟨w5, hw5, hl5, hv5, ha5, hb5⟩ =>
          match w5, hw5, hl5, hv5, ha5, hb5 with
          | 0, h5, _, _, _, _ => (win [5,6,1,11] [7,8,2,3,0] 0 0 ⟨e5_6, e6_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, e0_7, trivial⟩ rfl)
          | 1, h5, _, _, _, _ => (win [5,6,9,2,10,4] [7,1,11,12,3] 0 1 ⟨e5_6, h1, e9_2, e2_10, e10_4, e4_5, trivial⟩ ⟨e7_1, h4, e11_12, h2, h5, trivial⟩ rfl)
          | 2, h5, _, _, _, _ => (win [5,6,1,11] [7,8,2,3] 0 2 ⟨e5_6, e6_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, trivial⟩ rfl)
          | 3, _, _, h, _, _ => False.elim (h rfl)
          | 4, _, _, _, h, _ => False.elim (h rfl)
          | 5, _, _, _, _, h => False.elim (h rfl)
          | 6, h5, _, _, _, _ => (win [5,0,1,11] [7,8,2,3,6,9] 0 2 ⟨e5_0, e0_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, h1, e9_2, trivial⟩ rfl)
          | 7, h5, _, _, _, _ => (win [5,6,1,11] [7,8,2,3] 0 0 ⟨e5_6, e6_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, trivial⟩ rfl)
          | 8, h5, _, _, _, _ => (win [5,6,1,11] [7,8,2,3] 0 1 ⟨e5_6, e6_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, trivial⟩ rfl)
          | 9, h5, _, _, _, _ => (win [5,6,1,11] [7,8,2,3,9] 0 2 ⟨e5_6, e6_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, e9_2, trivial⟩ rfl)
          | 10, h5, _, _, _, _ => (win [5,0,1,11] [7,8,2,3,10] 0 3 ⟨e5_0, e0_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, e10_3, trivial⟩ rfl)
          | 11, h5, _, _, _, _ => (win [5,6,9,2,10,4] [7,1,11,12,3] 0 2 ⟨e5_6, h1, e9_2, e2_10, e10_4, e4_5, trivial⟩ ⟨e7_1, h4, e11_12, h2, h5, trivial⟩ rfl)
          | 12, h5, _, _, _, _ => (win [5,6,1,11] [7,8,2,3,12] 0 3 ⟨e5_6, e6_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, h2, trivial⟩ rfl)
          | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
        | 12, h4, _, _, _, _ => (win [5,6,1,12] [7,8,2,10,4,11,9] 0 2 ⟨e5_6, e6_1, h4, e12_5, trivial⟩ ⟨e7_8, e8_2, e2_10, e10_4, e4_11, h3, e9_2, trivial⟩ rfl)
        | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
      | 10, h3, _, _, _, _ => (win [5,6,9,3] [7,1,2,10,4,11] 0 3 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, h3, trivial⟩ rfl)
      | 11, _, _, h, _, _ => False.elim (h rfl)
      | 12, _, _, _, _, h => False.elim (h rfl)
      | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
    | 4, h2, _, _, _, _ => (win [5,6,9,3] [7,1,2,10,4,11,12] 0 4 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, e11_12, h2, trivial⟩ rfl)
    | 5, _, _, _, h, _ => False.elim (h rfl)
    | 6, _, _, _, _, h => False.elim (h rfl)
    | 7, h2, _, _, _, _ => (win [5,6,9,3] [7,1,2,10,4,11,12] 0 0 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, e11_12, h2, trivial⟩ rfl)
    | 8, h2, _, _, _, _ => (win [5,6,9,3] [7,1,2,10,4,11,12,8] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, e11_12, h2, e8_1, trivial⟩ rfl)
    | 9, h2, _, _, _, _ => (match pick3 11 5 12 (by decide) with
      | ⟨w3, hw3, hl3, hv3, ha3, hb3⟩ =>
      match w3, hw3, hl3, hv3, ha3, hb3 with
      | 0, h3, _, _, _, _ => (win [5,6,9,3] [7,1,2,10,4,11,0] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, h3, e0_1, trivial⟩ rfl)
      | 1, h3, _, _, _, _ => (win [5,6,9,3] [7,1,2,10,4,11] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, h3, trivial⟩ rfl)
      | 2, h3, _, _, _, _ => (win [5,6,9,3] [7,1,2,10,4,11] 0 2 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, h3, trivial⟩ rfl)
      | 3, h3, _, _, _, _ => (match pick3 1 2 9 (by decide) with
        | ⟨w4, hw4, hl4, hv4, ha4, hb4⟩ =>
        match w4, hw4, hl4, hv4, ha4, hb4 with
        | 0, h4, _, _, _, _ => (win [5,6,9,3] [7,1,0] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, h4, e0_1, trivial⟩ rfl)
        | 1, _, _, h, _, _ => False.elim (h rfl)
        | 2, _, _, _, h, _ => False.elim (h rfl)
        | 3, h4, _, _, _, _ => (win [5,6,1,3] [7,8,2,10,4,11,12,9] 0 2 ⟨e5_6, e6_1, h4, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, e10_4, e4_11, e11_12, h2, e9_2, trivial⟩ rfl)
        | 4, h4, _, _, _, _ => (match pick3 10 3 4 (by decide) with
          | ⟨w5, hw5, hl5, hv5, ha5, hb5⟩ =>
          match w5, hw5, hl5, hv5, ha5, hb5 with
          | 0, h5, _, _, _, _ => (win [5,6,9,3] [7,8,2,10,0] 0 0 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, h5, e0_7, trivial⟩ rfl)
          | 1, h5, _, _, _, _ => (win [5,6,9,3] [7,1,2,10] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, h5, trivial⟩ rfl)
          | 2, h5, _, _, _, _ => (win [5,6,9,3] [7,8,2,10] 0 2 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, h5, trivial⟩ rfl)
          | 3, _, _, _, h, _ => False.elim (h rfl)
          | 4, _, _, _, _, h => False.elim (h rfl)
          | 5, h5, _, _, _, _ => (win [5,6,9,2,10] [7,1,4,11,3] 0 2 ⟨e5_6, h1, e9_2, e2_10, h5, trivial⟩ ⟨e7_1, h4, e4_11, h3, e3_4, trivial⟩ rfl)
          | 6, h5, _, _, _, _ => (win [5,0,1,4] [7,8,2,10,6,9] 0 2 ⟨e5_0, e0_1, h4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_10, h5, h1, e9_2, trivial⟩ rfl)
          | 7, h5, _, _, _, _ => (win [5,6,9,3] [7,8,2,10] 0 0 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, h5, trivial⟩ rfl)
          | 8, h5, _, _, _, _ => (win [5,6,9,3] [7,8,2,10] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, h5, trivial⟩ rfl)
          | 9, h5, _, _, _, _ => (win [5,6,1,4] [7,8,2,10,9] 0 2 ⟨e5_6, e6_1, h4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_10, h5, e9_2, trivial⟩ rfl)
          | 10, _, _, h, _, _ => False.elim (h rfl)
          | 11, h5, _, _, _, _ => (win [5,6,1,4] [7,8,2,10,11,12,9] 0 2 ⟨e5_6, e6_1, h4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_10, h5, e11_12, h2, e9_2, trivial⟩ rfl)
          | 12, h5, _, _, _, _ => (win [5,6,9,2,10,12] [7,1,4,11,3] 0 2 ⟨e5_6, h1, e9_2, e2_10, h5, e12_5, trivial⟩ ⟨e7_1, h4, e4_11, h3, e3_4, trivial⟩ rfl)
          | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
        | 5, h4, _, _, _, _ => (win [5,6,1] [7,8,2,3,4,11] 0 3 ⟨e5_6, e6_1, h4, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, e4_11, h3, trivial⟩ rfl)
        | 6, h4, _, _, _, _ => (win [5,0,1,6] [7,8,2,3,4,11] 1 3 ⟨e5_0, e0_1, h4, e6_0, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, e4_11, h3, trivial⟩ rfl)
        | 7, h4, _, _, _, _ => (win [5,6,9,3] [7,1] 0 0 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, h4, trivial⟩ rfl)
        | 8, h4, _, _, _, _ => (win [5,6,9,3] [7,1,8] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, h4, e8_1, trivial⟩ rfl)
        | 9, _, _, _, _, h => False.elim (h rfl)
        | 10, h4, _, _, _, _ => (match pick3 2 3 10 (by decide) with
          | ⟨w5, hw5, hl5, hv5, ha5, hb5⟩ =>
          match w5, hw5, hl5, hv5, ha5, hb5 with
          | 0, h5, _, _, _, _ => (win [5,6,9,3] [7,1,2,0] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, h5, e0_1, trivial⟩ rfl)
          | 1, h5, _, _, _, _ => (win [5,6,9,3] [7,1,2] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, h5, trivial⟩ rfl)
          | 2, _, _, h, _, _ => False.elim (h rfl)
          | 3, _, _, _, h, _ => False.elim (h rfl)
          | 4, h5, _, _, _, _ => (win [5,6,1,10,3] [7,8,2,4,11,12,9] 0 2 ⟨e5_6, e6_1, h4, e10_3, e3_5, trivial⟩ ⟨e7_8, e8_2, h5, e4_11, e11_12, h2, e9_2, trivial⟩ rfl)
          | 5, h5, _, _, _, _ => (win [5,6,9,2] [7,1,10,3,4,11] 0 3 ⟨e5_6, h1, e9_2, h5, trivial⟩ ⟨e7_1, h4, e10_3, e3_4, e4_11, h3, trivial⟩ rfl)
          | 6, h5, _, _, _, _ => (win [5,0,1,10,4] [7,8,2,6,9] 0 2 ⟨e5_0, e0_1, h4, e10_4, e4_5, trivial⟩ ⟨e7_8, e8_2, h5, h1, e9_2, trivial⟩ rfl)
          | 7, h5, _, _, _, _ => (win [5,6,9,3] [7,1,2] 0 0 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, h5, trivial⟩ rfl)
          | 8, h5, _, _, _, _ => (win [5,0,1,9,3] [7,8,2] 0 1 ⟨e5_0, e0_1, e1_9, e9_3, e3_5, trivial⟩ ⟨e7_8, e8_2, h5, trivial⟩ rfl)
          | 9, h5, _, _, _, _ => (win [5,6,1,10,3] [7,8,2,9] 0 2 ⟨e5_6, e6_1, h4, e10_3, e3_5, trivial⟩ ⟨e7_8, e8_2, h5, e9_2, trivial⟩ rfl)
          | 10, _, _, _, _, h => False.elim (h rfl)
          | 11, h5, _, _, _, _ => (win [5,6,1,10,3] [7,8,2,11,12,9] 0 2 ⟨e5_6, e6_1, h4, e10_3, e3_5, trivial⟩ ⟨e7_8, e8_2, h5, e11_12, h2, e9_2, trivial⟩ rfl)
          | 12, h5, _, _, _, _ => (win [5,6,9,2,12] [7,1,10,3,4,11] 0 3 ⟨e5_6, h1, e9_2, h5, e12_5, trivial⟩ ⟨e7_1, h4, e10_3, e3_4, e4_11, h3, trivial⟩ rfl)
          | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
        | 11, h4, _, _, _, _ => (match pick3 3 4 5 (by decide) with
          | ⟨w5, hw5, hl5, hv5, ha5, hb5⟩ =>
          match w5, hw5, hl5, hv5, ha5, hb5 with
          | 0, h5, _, _, _, _ => (win [5,6,1,11] [7,8,2,3,0] 0 0 ⟨e5_6, e6_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, e0_7, trivial⟩ rfl)
          | 1, h5, _, _, _, _ => (win [5,6,9,2,10,4] [7,1,11,3] 0 1 ⟨e5_6, h1, e9_2, e2_10, e10_4, e4_5, trivial⟩ ⟨e7_1, h4, h3, h5, trivial⟩ rfl)
          | 2, h5, _, _, _, _ => (win [5,6,1,11] [7,8,2,3] 0 2 ⟨e5_6, e6_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, trivial⟩ rfl)
          | 3, _, _, h, _, _ => False.elim (h rfl)
          | 4, _, _, _, h, _ => False.elim (h rfl)
          | 5, _, _, _, _, h => False.elim (h rfl)
          | 6, h5, _, _, _, _ => (win [5,0,1,11] [7,8,2,3,6,9] 0 2 ⟨e5_0, e0_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, h1, e9_2, trivial⟩ rfl)
          | 7, h5, _, _, _, _ => (win [5,6,1,11] [7,8,2,3] 0 0 ⟨e5_6, e6_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, trivial⟩ rfl)
          | 8, h5, _, _, _, _ => (win [5,6,1,11] [7,8,2,3] 0 1 ⟨e5_6, e6_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, trivial⟩ rfl)
          | 9, h5, _, _, _, _ => (win [5,6,1,11] [7,8,2,3,9] 0 2 ⟨e5_6, e6_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, e9_2, trivial⟩ rfl)
          | 10, h5, _, _, _, _ => (win [5,0,1,11] [7,8,2,3,10] 0 3 ⟨e5_0, e0_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, e10_3, trivial⟩ rfl)
          | 11, h5, _, _, _, _ => (win [5,6,9,2,10,4] [7,1,11,3] 0 2 ⟨e5_6, h1, e9_2, e2_10, e10_4, e4_5, trivial⟩ ⟨e7_1, h4, h3, h5, trivial⟩ rfl)
          | 12, h5, _, _, _, _ => (win [5,0,1,11] [7,8,2,3,12,6,9] 0 2 ⟨e5_0, e0_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, e12_6, h1, e9_2, trivial⟩ rfl)
          | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
        | 12, h4, _, _, _, _ => (win [5,6,1,12] [7,8,2,3,4,11] 0 3 ⟨e5_6, e6_1, h4, e12_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, e4_11, h3, trivial⟩ rfl)
        | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
      | 4, h3, _, _, _, _ => (win [5,6,9,3] [7,1,2,10,4,11] 0 4 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, h3, trivial⟩ rfl)
      | 5, _, _, _, h, _ => False.elim (h rfl)
      | 6, h3, _, _, _, _ => (match pick3 1 2 9 (by decide) with
        | ⟨w4, hw4, hl4, hv4, ha4, hb4⟩ =>
        match w4, hw4, hl4, hv4, ha4, hb4 with
        | 0, h4, _, _, _, _ => (win [5,6,9,3] [7,1,0] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, h4, e0_1, trivial⟩ rfl)
        | 1, _, _, h, _, _ => False.elim (h rfl)
        | 2, _, _, _, h, _ => False.elim (h rfl)
        | 3, h4, _, _, _, _ => (win [5,6,1,3] [7,8,2,10,4,11,12,9] 0 2 ⟨e5_6, e6_1, h4, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, e10_4, e4_11, e11_12, h2, e9_2, trivial⟩ rfl)
        | 4, h4, _, _, _, _ => (match pick3 3 4 5 (by decide) with
          | ⟨w5, hw5, hl5, hv5, ha5, hb5⟩ =>
          match w5, hw5, hl5, hv5, ha5, hb5 with
          | 0, h5, _, _, _, _ => (win [5,6,1,4] [7,8,2,3,0] 0 0 ⟨e5_6, e6_1, h4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, e0_7, trivial⟩ rfl)
          | 1, h5, _, _, _, _ => (match pick3 0 1 7 (by decide) with
            | ⟨w6, hw6, hl6, hv6, ha6, hb6⟩ =>
            match w6, hw6, hl6, hv6, ha6, hb6 with
            | 0, _, _, h, _, _ => False.elim (h rfl)
            | 1, _, _, _, h, _ => False.elim (h rfl)
            | 2, h6, _, _, _, _ => (win [5,0,2,10,4] [7,1,9,3] 0 1 ⟨e5_0, h6, e2_10, e10_4, e4_5, trivial⟩ ⟨e7_1, e1_9, e9_3, h5, trivial⟩ rfl)
            | 3, h6, _, _, _, _ => (win [5,0,3] [7,1,4,11,12,6] 0 1 ⟨e5_0, h6, e3_5, trivial⟩ ⟨e7_1, h4, e4_11, e11_12, e12_6, e6_1, trivial⟩ rfl)
            | 4, h6, _, _, _, _ => (win [5,0,4] [7,1,2,3] 0 1 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_2, e2_3, h5, trivial⟩ rfl)
            | 5, h6, _, _, _, _ => (win [5,0] [7,1,2,3] 0 1 ⟨e5_0, h6, trivial⟩ ⟨e7_1, e1_2, e2_3, h5, trivial⟩ rfl)
            | 6, h6, _, _, _, _ => (win [5,0,6] [7,1,2,3] 1 1 ⟨e5_0, h6, e6_0, trivial⟩ ⟨e7_1, e1_2, e2_3, h5, trivial⟩ rfl)
            | 7, _, _, _, _, h => False.elim (h rfl)
            | 8, h6, _, _, _, _ => (win [5,0,8,2,10,4] [7,1,9,3] 0 1 ⟨e5_0, h6, e8_2, e2_10, e10_4, e4_5, trivial⟩ ⟨e7_1, e1_9, e9_3, h5, trivial⟩ rfl)
            | 9, h6, _, _, _, _ => (win [5,0,9,3] [7,1,2,10,4,11,12,6] 0 1 ⟨e5_0, h6, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, e11_12, e12_6, e6_1, trivial⟩ rfl)
            | 10, h6, _, _, _, _ => (win [5,0,10,4] [7,1,2,3] 0 1 ⟨e5_0, h6, e10_4, e4_5, trivial⟩ ⟨e7_1, e1_2, e2_3, h5, trivial⟩ rfl)
            | 11, h6, _, _, _, _ => (win [5,0,11] [7,1,2,3] 0 1 ⟨e5_0, h6, e11_5, trivial⟩ ⟨e7_1, e1_2, e2_3, h5, trivial⟩ rfl)
            | 12, h6, _, _, _, _ => (win [5,0,12] [7,1,2,3] 0 1 ⟨e5_0, h6, e12_5, trivial⟩ ⟨e7_1, e1_2, e2_3, h5, trivial⟩ rfl)
            | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
          | 2, h5, _, _, _, _ => (win [5,6,1,4] [7,8,2,3] 0 2 ⟨e5_6, e6_1, h4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, trivial⟩ rfl)
          | 3, _, _, h, _, _ => False.elim (h rfl)
          | 4, _, _, _, h, _ => False.elim (h rfl)
          | 5, _, _, _, _, h => False.elim (h rfl)
          | 6, h5, _, _, _, _ => (win [5,0,1,4] [7,8,2,3,6,9] 0 2 ⟨e5_0, e0_1, h4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, h1, e9_2, trivial⟩ rfl)
          | 7, h5, _, _, _, _ => (win [5,6,1,4] [7,8,2,3] 0 0 ⟨e5_6, e6_1, h4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, trivial⟩ rfl)
          | 8, h5, _, _, _, _ => (win [5,6,1,4] [7,8,2,3] 0 1 ⟨e5_6, e6_1, h4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, trivial⟩ rfl)
          | 9, h5, _, _, _, _ => (win [5,6,1,4] [7,8,2,3,9] 0 2 ⟨e5_6, e6_1, h4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, e9_2, trivial⟩ rfl)
          | 10, h5, _, _, _, _ => (win [5,0,1,4] [7,8,2,3,10] 0 3 ⟨e5_0, e0_1, h4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, e10_3, trivial⟩ rfl)
          | 11, h5, _, _, _, _ => (win [5,6,1,4] [7,8,2,3,11,12,9] 0 2 ⟨e5_6, e6_1, h4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, e11_12, h2, e9_2, trivial⟩ rfl)
          | 12, h5, _, _, _, _ => (win [5,6,1,4] [7,8,2,3,12,9] 0 2 ⟨e5_6, e6_1, h4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, h2, e9_2, trivial⟩ rfl)
          | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
        | 5, h4, _, _, _, _ => (win [5,6,1] [7,8,2,10,4,11,12,9] 0 2 ⟨e5_6, e6_1, h4, trivial⟩ ⟨e7_8, e8_2, e2_10, e10_4, e4_11, e11_12, h2, e9_2, trivial⟩ rfl)
        | 6, h4, _, _, _, _ => (win [5,0,1,6] [7,8,2,10,4,11,12,9] 1 2 ⟨e5_0, e0_1, h4, e6_0, trivial⟩ ⟨e7_8, e8_2, e2_10, e10_4, e4_11, e11_12, h2, e9_2, trivial⟩ rfl)
        | 7, h4, _, _, _, _ => (win [5,6,9,3] [7,1] 0 0 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, h4, trivial⟩ rfl)
        | 8, h4, _, _, _, _ => (win [5,6,9,3] [7,1,8] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, h4, e8_1, trivial⟩ rfl)
        | 9, _, _, _, _, h => False.elim (h rfl)
        | 10, h4, _, _, _, _ => (match pick3 2 3 10 (by decide) with
          | ⟨w5, hw5, hl5, hv5, ha5, hb5⟩ =>
          match w5, hw5, hl5, hv5, ha5, hb5 with
          | 0, h5, _, _, _, _ => (win [5,6,9,3] [7,1,2,0] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, h5, e0_1, trivial⟩ rfl)
          | 1, h5, _, _, _, _ => (win [5,6,9,3] [7,1,2] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, h5, trivial⟩ rfl)
          | 2, _, _, h, _, _ => False.elim (h rfl)
          | 3, _, _, _, h, _ => False.elim (h rfl)
          | 4, h5, _, _, _, _ => (win [5,0,1,10,3] [7,8,2,4,11,12,6,9] 0 2 ⟨e5_0, e0_1, h4, e10_3, e3_5, trivial⟩ ⟨e7_8, e8_2, h5, e4_11, e11_12, e12_6, h1, e9_2, trivial⟩ rfl)
          | 5, h5, _, _, _, _ => (match pick3 3 4 5 (by decide) with
            | ⟨w6, hw6, hl6, hv6, ha6, hb6⟩ =>
            match w6, hw6, hl6, hv6, ha6, hb6 with
            | 0, h6, _, _, _, _ => (win [5,6,1,10,4] [7,8,2,3,0] 0 0 ⟨e5_6, e6_1, h4, e10_4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h6, e0_7, trivial⟩ rfl)
            | 1, h6, _, _, _, _ => (win [5,6,9,2] [7,1,10,3] 0 1 ⟨e5_6, h1, e9_2, h5, trivial⟩ ⟨e7_1, h4, e10_3, h6, trivial⟩ rfl)
            | 2, h6, _, _, _, _ => (win [5,6,1,10,4] [7,8,2,3] 0 2 ⟨e5_6, e6_1, h4, e10_4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h6, trivial⟩ rfl)
            | 3, _, _, h, _, _ => False.elim (h rfl)
            | 4, _, _, _, h, _ => False.elim (h rfl)
            | 5, _, _, _, _, h => False.elim (h rfl)
            | 6, h6, _, _, _, _ => (win [5,0,1,10,4] [7,8,2,3,6,9] 0 2 ⟨e5_0, e0_1, h4, e10_4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h6, h1, e9_2, trivial⟩ rfl)
            | 7, h6, _, _, _, _ => (win [5,6,1,10,4] [7,8,2,3] 0 0 ⟨e5_6, e6_1, h4, e10_4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h6, trivial⟩ rfl)
            | 8, h6, _, _, _, _ => (win [5,6,1,10,4] [7,8,2,3] 0 1 ⟨e5_6, e6_1, h4, e10_4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h6, trivial⟩ rfl)
            | 9, h6, _, _, _, _ => (win [5,6,1,10,4] [7,8,2,3,9] 0 2 ⟨e5_6, e6_1, h4, e10_4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h6, e9_2, trivial⟩ rfl)
            | 10, h6, _, _, _, _ => (win [5,6,9,2] [7,1,10,3] 0 2 ⟨e5_6, h1, e9_2, h5, trivial⟩ ⟨e7_1, h4, e10_3, h6, trivial⟩ rfl)
            | 11, h6, _, _, _, _ => (win [5,6,1,10,4] [7,8,2,3,11,12,9] 0 2 ⟨e5_6, e6_1, h4, e10_4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h6, e11_12, h2, e9_2, trivial⟩ rfl)
            | 12, h6, _, _, _, _ => (win [5,6,1,10,4] [7,8,2,3,12,9] 0 2 ⟨e5_6, e6_1, h4, e10_4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h6, h2, e9_2, trivial⟩ rfl)
            | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
          | 6, h5, _, _, _, _ => (win [5,0,1,10,4] [7,8,2,6,9] 0 2 ⟨e5_0, e0_1, h4, e10_4, e4_5, trivial⟩ ⟨e7_8, e8_2, h5, h1, e9_2, trivial⟩ rfl)
          | 7, h5, _, _, _, _ => (win [5,6,9,3] [7,1,2] 0 0 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, h5, trivial⟩ rfl)
          | 8, h5, _, _, _, _ => (win [5,0,1,9,3] [7,8,2] 0 1 ⟨e5_0, e0_1, e1_9, e9_3, e3_5, trivial⟩ ⟨e7_8, e8_2, h5, trivial⟩ rfl)
          | 9, h5, _, _, _, _ => (win [5,6,1,10,3] [7,8,2,9] 0 2 ⟨e5_6, e6_1, h4, e10_3, e3_5, trivial⟩ ⟨e7_8, e8_2, h5, e9_2, trivial⟩ rfl)
          | 10, _, _, _, _, h => False.elim (h rfl)
          | 11, h5, _, _, _, _ => (win [5,0,1,10,3] [7,8,2,11,12,6,9] 0 2 ⟨e5_0, e0_1, h4, e10_3, e3_5, trivial⟩ ⟨e7_8, e8_2, h5, e11_12, e12_6, h1, e9_2, trivial⟩ rfl)
          | 12, h5, _, _, _, _ => (win [5,6,1,10,3] [7,8,2,12,9] 0 2 ⟨e5_6, e6_1, h4, e10_3, e3_5, trivial⟩ ⟨e7_8, e8_2, h5, h2, e9_2, trivial⟩ rfl)
          | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
        | 11, h4, _, _, _, _ => (match pick3 4 5 11 (by decide) with
          | ⟨w5, hw5, hl5, hv5, ha5, hb5⟩ =>
          match w5, hw5, hl5, hv5, ha5, hb5 with
          | 0, h5, _, _, _, _ => (win [5,6,1,11] [7,8,2,3,4,0] 0 0 ⟨e5_6, e6_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h5, e0_7, trivial⟩ rfl)
          | 1, h5, _, _, _, _ => (win [5,6,9,3] [7,1,2,10,4] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, h5, trivial⟩ rfl)
          | 2, h5, _, _, _, _ => (win [5,6,1,11] [7,8,2,3,4] 0 2 ⟨e5_6, e6_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h5, trivial⟩ rfl)
          | 3, h5, _, _, _, _ => (win [5,6,1,11] [7,8,2,3,4] 0 3 ⟨e5_6, e6_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h5, trivial⟩ rfl)
          | 4, _, _, h, _, _ => False.elim (h rfl)
          | 5, _, _, _, h, _ => False.elim (h rfl)
          | 6, h5, _, _, _, _ => (win [5,0,1,11] [7,8,2,3,4,6,9] 0 2 ⟨e5_0, e0_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h5, h1, e9_2, trivial⟩ rfl)
          | 7, h5, _, _, _, _ => (win [5,6,1,11] [7,8,2,3,4] 0 0 ⟨e5_6, e6_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h5, trivial⟩ rfl)
          | 8, h5, _, _, _, _ => (win [5,6,1,11] [7,8,2,3,4] 0 1 ⟨e5_6, e6_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h5, trivial⟩ rfl)
          | 9, h5, _, _, _, _ => (win [5,6,1,11] [7,8,2,3,4,9] 0 2 ⟨e5_6, e6_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h5, e9_2, trivial⟩ rfl)
          | 10, h5, _, _, _, _ => (win [5,0,1,9,3] [7,8,2,10,4] 0 3 ⟨e5_0, e0_1, e1_9, e9_3, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, e10_4, h5, trivial⟩ rfl)
          | 11, _, _, _, _, h => False.elim (h rfl)
          | 12, h5, _, _, _, _ => (win [5,6,1,11] [7,8,2,3,4,12,9] 0 2 ⟨e5_6, e6_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h5, h2, e9_2, trivial⟩ rfl)
          | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
        | 12, h4, _, _, _, _ => (win [5,0,1,12] [7,8,2,10,4,11,6,9] 0 2 ⟨e5_0, e0_1, h4, e12_5, trivial⟩ ⟨e7_8, e8_2, e2_10, e10_4, e4_11, h3, h1, e9_2, trivial⟩ rfl)
        | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
      | 7, h3, _, _, _, _ => (win [5,6,9,3] [7,1,2,10,4,11] 0 0 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, h3, trivial⟩ rfl)
      | 8, h3, _, _, _, _ => (win [5,6,9,3] [7,1,2,10,4,11,8] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, h3, e8_1, trivial⟩ rfl)
      | 9, h3, _, _, _, _ => (match pick3 1 2 9 (by decide) with
        | ⟨w4, hw4, hl4, hv4, ha4, hb4⟩ =>
        match w4, hw4, hl4, hv4, ha4, hb4 with
        | 0, h4, _, _, _, _ => (win [5,6,9,3] [7,1,0] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, h4, e0_1, trivial⟩ rfl)
        | 1, _, _, h, _, _ => False.elim (h rfl)
        | 2, _, _, _, h, _ => False.elim (h rfl)
        | 3, h4, _, _, _, _ => (win [5,6,1,3] [7,8,2,10,4,11,12,9] 0 2 ⟨e5_6, e6_1, h4, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, e10_4, e4_11, e11_12, h2, e9_2, trivial⟩ rfl)
        | 4, h4, _, _, _, _ => (match pick3 3 4 5 (by decide) with
          | ⟨w5, hw5, hl5, hv5, ha5, hb5⟩ =>
          match w5, hw5, hl5, hv5, ha5, hb5 with
          | 0, h5, _, _, _, _ => (win [5,6,1,4] [7,8,2,3,0] 0 0 ⟨e5_6, e6_1, h4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, e0_7, trivial⟩ rfl)
          | 1, h5, _, _, _, _ => (match pick3 0 1 7 (by decide) with
            | ⟨w6, hw6, hl6, hv6, ha6, hb6⟩ =>
            match w6, hw6, hl6, hv6, ha6, hb6 with
            | 0, _, _, h, _, _ => False.elim (h rfl)
            | 1, _, _, _, h, _ => False.elim (h rfl)
            | 2, h6, _, _, _, _ => (win [5,0,2,10,4] [7,1,9,3] 0 1 ⟨e5_0, h6, e2_10, e10_4, e4_5, trivial⟩ ⟨e7_1, e1_9, e9_3, h5, trivial⟩ rfl)
            | 3, h6, _, _, _, _ => (win [5,0,3] [7,1,4,11,12,6] 0 1 ⟨e5_0, h6, e3_5, trivial⟩ ⟨e7_1, h4, e4_11, e11_12, e12_6, e6_1, trivial⟩ rfl)
            | 4, h6, _, _, _, _ => (win [5,0,4] [7,1,2,3] 0 1 ⟨e5_0, h6, e4_5, trivial⟩ ⟨e7_1, e1_2, e2_3, h5, trivial⟩ rfl)
            | 5, h6, _, _, _, _ => (win [5,0] [7,1,2,3] 0 1 ⟨e5_0, h6, trivial⟩ ⟨e7_1, e1_2, e2_3, h5, trivial⟩ rfl)
            | 6, h6, _, _, _, _ => (win [5,0,6] [7,1,2,3] 1 1 ⟨e5_0, h6, e6_0, trivial⟩ ⟨e7_1, e1_2, e2_3, h5, trivial⟩ rfl)
            | 7, _, _, _, _, h => False.elim (h rfl)
            | 8, h6, _, _, _, _ => (win [5,0,8,2,10,4] [7,1,9,3] 0 1 ⟨e5_0, h6, e8_2, e2_10, e10_4, e4_5, trivial⟩ ⟨e7_1, e1_9, e9_3, h5, trivial⟩ rfl)
            | 9, h6, _, _, _, _ => (win [5,0,9,3] [7,1,2,10,4,11,12,6] 0 1 ⟨e5_0, h6, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, e11_12, e12_6, e6_1, trivial⟩ rfl)
            | 10, h6, _, _, _, _ => (win [5,0,10,4] [7,1,2,3] 0 1 ⟨e5_0, h6, e10_4, e4_5, trivial⟩ ⟨e7_1, e1_2, e2_3, h5, trivial⟩ rfl)
            | 11, h6, _, _, _, _ => (win [5,0,11] [7,1,2,3] 0 1 ⟨e5_0, h6, e11_5, trivial⟩ ⟨e7_1, e1_2, e2_3, h5, trivial⟩ rfl)
            | 12, h6, _, _, _, _ => (win [5,0,12] [7,1,2,3] 0 1 ⟨e5_0, h6, e12_5, trivial⟩ ⟨e7_1, e1_2, e2_3, h5, trivial⟩ rfl)
            | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
          | 2, h5, _, _, _, _ => (win [5,6,1,4] [7,8,2,3] 0 2 ⟨e5_6, e6_1, h4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, trivial⟩ rfl)
          | 3, _, _, h, _, _ => False.elim (h rfl)
          | 4, _, _, _, h, _ => False.elim (h rfl)
          | 5, _, _, _, _, h => False.elim (h rfl)
          | 6, h5, _, _, _, _ => (win [5,0,1,4] [7,8,2,3,6,9] 0 2 ⟨e5_0, e0_1, h4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, h1, e9_2, trivial⟩ rfl)
          | 7, h5, _, _, _, _ => (win [5,6,1,4] [7,8,2,3] 0 0 ⟨e5_6, e6_1, h4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, trivial⟩ rfl)
          | 8, h5, _, _, _, _ => (win [5,6,1,4] [7,8,2,3] 0 1 ⟨e5_6, e6_1, h4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, trivial⟩ rfl)
          | 9, h5, _, _, _, _ => (win [5,6,1,4] [7,8,2,3,9] 0 2 ⟨e5_6, e6_1, h4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, e9_2, trivial⟩ rfl)
          | 10, h5, _, _, _, _ => (win [5,0,1,4] [7,8,2,3,10] 0 3 ⟨e5_0, e0_1, h4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, e10_3, trivial⟩ rfl)
          | 11, h5, _, _, _, _ => (win [5,6,1,4] [7,8,2,3,11,12,9] 0 2 ⟨e5_6, e6_1, h4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, e11_12, h2, e9_2, trivial⟩ rfl)
          | 12, h5, _, _, _, _ => (win [5,6,1,4] [7,8,2,3,12,9] 0 2 ⟨e5_6, e6_1, h4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h5, h2, e9_2, trivial⟩ rfl)
          | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
        | 5, h4, _, _, _, _ => (win [5,6,1] [7,8,2,3,4,11,12,9] 0 2 ⟨e5_6, e6_1, h4, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, e4_11, e11_12, h2, e9_2, trivial⟩ rfl)
        | 6, h4, _, _, _, _ => (win [5,0,1,6] [7,8,2,10,4,11,12,9] 1 2 ⟨e5_0, e0_1, h4, e6_0, trivial⟩ ⟨e7_8, e8_2, e2_10, e10_4, e4_11, e11_12, h2, e9_2, trivial⟩ rfl)
        | 7, h4, _, _, _, _ => (win [5,6,9,3] [7,1] 0 0 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, h4, trivial⟩ rfl)
        | 8, h4, _, _, _, _ => (win [5,6,9,3] [7,1,8] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, h4, e8_1, trivial⟩ rfl)
        | 9, _, _, _, _, h => False.elim (h rfl)
        | 10, h4, _, _, _, _ => (match pick3 2 3 10 (by decide) with
          | ⟨w5, hw5, hl5, hv5, ha5, hb5⟩ =>
          match w5, hw5, hl5, hv5, ha5, hb5 with
          | 0, h5, _, _, _, _ => (win [5,6,9,3] [7,1,2,0] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, h5, e0_1, trivial⟩ rfl)
          | 1, h5, _, _, _, _ => (win [5,6,9,3] [7,1,2] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, h5, trivial⟩ rfl)
          | 2, _, _, h, _, _ => False.elim (h rfl)
          | 3, _, _, _, h, _ => False.elim (h rfl)
          | 4, h5, _, _, _, _ => (win [5,6,1,10,3] [7,8,2,4,11,12,9] 0 2 ⟨e5_6, e6_1, h4, e10_3, e3_5, trivial⟩ ⟨e7_8, e8_2, h5, e4_11, e11_12, h2, e9_2, trivial⟩ rfl)
          | 5, h5, _, _, _, _ => (match pick3 3 4 5 (by decide) with
            | ⟨w6, hw6, hl6, hv6, ha6, hb6⟩ =>
            match w6, hw6, hl6, hv6, ha6, hb6 with
            | 0, h6, _, _, _, _ => (win [5,6,1,10,4] [7,8,2,3,0] 0 0 ⟨e5_6, e6_1, h4, e10_4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h6, e0_7, trivial⟩ rfl)
            | 1, h6, _, _, _, _ => (win [5,6,9,2] [7,1,10,3] 0 1 ⟨e5_6, h1, e9_2, h5, trivial⟩ ⟨e7_1, h4, e10_3, h6, trivial⟩ rfl)
            | 2, h6, _, _, _, _ => (win [5,6,1,10,4] [7,8,2,3] 0 2 ⟨e5_6, e6_1, h4, e10_4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h6, trivial⟩ rfl)
            | 3, _, _, h, _, _ => False.elim (h rfl)
            | 4, _, _, _, h, _ => False.elim (h rfl)
            | 5, _, _, _, _, h => False.elim (h rfl)
            | 6, h6, _, _, _, _ => (win [5,0,1,10,4] [7,8,2,3,6,9] 0 2 ⟨e5_0, e0_1, h4, e10_4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h6, h1, e9_2, trivial⟩ rfl)
            | 7, h6, _, _, _, _ => (win [5,6,1,10,4] [7,8,2,3] 0 0 ⟨e5_6, e6_1, h4, e10_4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h6, trivial⟩ rfl)
            | 8, h6, _, _, _, _ => (win [5,6,1,10,4] [7,8,2,3] 0 1 ⟨e5_6, e6_1, h4, e10_4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h6, trivial⟩ rfl)
            | 9, h6, _, _, _, _ => (win [5,6,1,10,4] [7,8,2,3,9] 0 2 ⟨e5_6, e6_1, h4, e10_4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h6, e9_2, trivial⟩ rfl)
            | 10, h6, _, _, _, _ => (win [5,6,9,2] [7,1,10,3] 0 2 ⟨e5_6, h1, e9_2, h5, trivial⟩ ⟨e7_1, h4, e10_3, h6, trivial⟩ rfl)
            | 11, h6, _, _, _, _ => (win [5,6,1,10,4] [7,8,2,3,11,12,9] 0 2 ⟨e5_6, e6_1, h4, e10_4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h6, e11_12, h2, e9_2, trivial⟩ rfl)
            | 12, h6, _, _, _, _ => (win [5,6,1,10,4] [7,8,2,3,12,9] 0 2 ⟨e5_6, e6_1, h4, e10_4, e4_5, trivial⟩ ⟨e7_8, e8_2, e2_3, h6, h2, e9_2, trivial⟩ rfl)
            | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
          | 6, h5, _, _, _, _ => (win [5,0,1,10,4] [7,8,2,6,9] 0 2 ⟨e5_0, e0_1, h4, e10_4, e4_5, trivial⟩ ⟨e7_8, e8_2, h5, h1, e9_2, trivial⟩ rfl)
          | 7, h5, _, _, _, _ => (win [5,6,9,3] [7,1,2] 0 0 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, h5, trivial⟩ rfl)
          | 8, h5, _, _, _, _ => (win [5,0,1,9,3] [7,8,2] 0 1 ⟨e5_0, e0_1, e1_9, e9_3, e3_5, trivial⟩ ⟨e7_8, e8_2, h5, trivial⟩ rfl)
          | 9, h5, _, _, _, _ => (win [5,6,1,10,3] [7,8,2,9] 0 2 ⟨e5_6, e6_1, h4, e10_3, e3_5, trivial⟩ ⟨e7_8, e8_2, h5, e9_2, trivial⟩ rfl)
          | 10, _, _, _, _, h => False.elim (h rfl)
          | 11, h5, _, _, _, _ => (win [5,6,1,10,4] [7,8,2,11,12,9] 0 2 ⟨e5_6, e6_1, h4, e10_4, e4_5, trivial⟩ ⟨e7_8, e8_2, h5, e11_12, h2, e9_2, trivial⟩ rfl)
          | 12, h5, _, _, _, _ => (win [5,6,1,10,3] [7,8,2,12,9] 0 2 ⟨e5_6, e6_1, h4, e10_3, e3_5, trivial⟩ ⟨e7_8, e8_2, h5, h2, e9_2, trivial⟩ rfl)
          | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
        | 11, h4, _, _, _, _ => (match pick3 4 5 11 (by decide) with
          | ⟨w5, hw5, hl5, hv5, ha5, hb5⟩ =>
          match w5, hw5, hl5, hv5, ha5, hb5 with
          | 0, h5, _, _, _, _ => (win [5,6,1,11] [7,8,2,3,4,0] 0 0 ⟨e5_6, e6_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h5, e0_7, trivial⟩ rfl)
          | 1, h5, _, _, _, _ => (win [5,6,9,3] [7,1,2,10,4] 0 1 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, h5, trivial⟩ rfl)
          | 2, h5, _, _, _, _ => (win [5,6,1,11] [7,8,2,3,4] 0 2 ⟨e5_6, e6_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h5, trivial⟩ rfl)
          | 3, h5, _, _, _, _ => (win [5,6,1,11] [7,8,2,3,4] 0 3 ⟨e5_6, e6_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h5, trivial⟩ rfl)
          | 4, _, _, h, _, _ => False.elim (h rfl)
          | 5, _, _, _, h, _ => False.elim (h rfl)
          | 6, h5, _, _, _, _ => (win [5,0,1,11] [7,8,2,3,4,6,9] 0 2 ⟨e5_0, e0_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h5, h1, e9_2, trivial⟩ rfl)
          | 7, h5, _, _, _, _ => (win [5,6,1,11] [7,8,2,3,4] 0 0 ⟨e5_6, e6_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h5, trivial⟩ rfl)
          | 8, h5, _, _, _, _ => (win [5,6,1,11] [7,8,2,3,4] 0 1 ⟨e5_6, e6_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h5, trivial⟩ rfl)
          | 9, h5, _, _, _, _ => (win [5,6,1,11] [7,8,2,3,4,9] 0 2 ⟨e5_6, e6_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_3, e3_4, h5, e9_2, trivial⟩ rfl)
          | 10, h5, _, _, _, _ => (win [5,0,1,9,3] [7,8,2,10,4] 0 3 ⟨e5_0, e0_1, e1_9, e9_3, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, e10_4, h5, trivial⟩ rfl)
          | 11, _, _, _, _, h => False.elim (h rfl)
          | 12, h5, _, _, _, _ => (win [5,6,1,11] [7,8,2,10,4,12,9] 0 2 ⟨e5_6, e6_1, h4, e11_5, trivial⟩ ⟨e7_8, e8_2, e2_10, e10_4, h5, h2, e9_2, trivial⟩ rfl)
          | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
        | 12, h4, _, _, _, _ => (win [5,6,1,12] [7,8,2,10,4,11,9] 0 2 ⟨e5_6, e6_1, h4, e12_5, trivial⟩ ⟨e7_8, e8_2, e2_10, e10_4, e4_11, h3, e9_2, trivial⟩ rfl)
        | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
      | 10, h3, _, _, _, _ => (win [5,6,9,3] [7,1,2,10,4,11] 0 3 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, h3, trivial⟩ rfl)
      | 11, _, _, h, _, _ => False.elim (h rfl)
      | 12, _, _, _, _, h => False.elim (h rfl)
      | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
    | 10, h2, _, _, _, _ => (win [5,6,9,3] [7,1,2,10,4,11,12] 0 3 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, e11_12, h2, trivial⟩ rfl)
    | 11, h2, _, _, _, _ => (win [5,6,9,3] [7,1,2,10,4,11,12] 0 5 ⟨e5_6, h1, e9_3, e3_5, trivial⟩ ⟨e7_1, e1_2, e2_10, e10_4, e4_11, e11_12, h2, trivial⟩ rfl)
    | 12, _, _, h, _, _ => False.elim (h rfl)
    | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl))
  | 10, h1, _, _, _, _ => (win [5,0,1,9,3] [7,8,2,10,4,11,12,6] 0 3 ⟨e5_0, e0_1, e1_9, e9_3, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, e10_4, e4_11, e11_12, e12_6, h1, trivial⟩ rfl)
  | 11, h1, _, _, _, _ => (win [5,0,1,9,3] [7,8,2,10,4,11,12,6] 0 5 ⟨e5_0, e0_1, e1_9, e9_3, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, e10_4, e4_11, e11_12, e12_6, h1, trivial⟩ rfl)
  | 12, h1, _, _, _, _ => (win [5,0,1,9,3] [7,8,2,10,4,11,12,6] 0 6 ⟨e5_0, e0_1, e1_9, e9_3, e3_5, trivial⟩ ⟨e7_8, e8_2, e2_10, e10_4, e4_11, e11_12, e12_6, h1, trivial⟩ rfl)
  | k + 13, _, hl, _, _, _ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 13 k) hl)
  )
