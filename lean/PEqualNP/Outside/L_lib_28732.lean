import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28732_aux

def N : List (List ℕ) := [[1, 5], [2, 7], [3, 4], [4, 8], [0, 9], [1, 6], [1, 2], [2, 3], [0, 4], [0, 1]]

def nx (len back : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if nx len back i + 1 < len then nx len back i + 1 else back

theorem nx_lt (len back : ℕ) (h : back < len) : ∀ i, nx len back i < len := by
  intro i
  induction i with
  | zero => simp [nx]; omega
  | succ i ih => simp only [nx]; split_ifs <;> omega

theorem lasso {M : List (List ℕ)} (w : List ℕ) (len back : ℕ) (hb : back < len)
    (h : ∀ k, k < len → w.getD (if k + 1 < len then k + 1 else back) 0 ∈ M.getD (w.getD k 0) []) :
    ∀ i, w.getD (nx len back (i + 1)) 0 ∈ M.getD (w.getD (nx len back i) 0) [] :=
  fun i => h _ (nx_lt len back hb i)

theorem extra (M : List (List ℕ)) (v : ℕ) (hv : (N.getD v []).length ≤ 2)
    (hsub : ∀ w ∈ N.getD v [], w ∈ M.getD v []) (hbd : ∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v)
    (hc : 3 ≤ (M.getD v []).toFinset.card) :
    ∃ w ∈ M.getD v [], w ∉ N.getD v [] ∧ w < 10 ∧ w ≠ v := by
  by_contra hno
  push_neg at hno
  have hs : (M.getD v []).toFinset ⊆ (N.getD v []).toFinset := by
    intro w hw
    rw [List.mem_toFinset] at hw ⊢
    by_contra hn
    exact (hbd w hw).2 (hno w hw hn (hbd w hw).1)
  have h1 := Finset.card_le_card hs
  have h2 := List.toFinset_card_le (N.getD v [])
  omega

theorem opts0 : ∀ w, w < 10 → w ∉ N.getD 0 [] → w ≠ 0 → w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 9 := by
  intro w hw
  have key : ∀ x : Fin 10, (x : ℕ) ∉ N.getD 0 [] → (x : ℕ) ≠ 0 → (x : ℕ) = 2 ∨ (x : ℕ) = 3 ∨ (x : ℕ) = 4 ∨ (x : ℕ) = 6 ∨ (x : ℕ) = 7 ∨ (x : ℕ) = 8 ∨ (x : ℕ) = 9 := by
    decide
  exact key ⟨w, hw⟩

theorem opts1 : ∀ w, w < 10 → w ∉ N.getD 1 [] → w ≠ 1 → w = 0 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 8 ∨ w = 9 := by
  intro w hw
  have key : ∀ x : Fin 10, (x : ℕ) ∉ N.getD 1 [] → (x : ℕ) ≠ 1 → (x : ℕ) = 0 ∨ (x : ℕ) = 3 ∨ (x : ℕ) = 4 ∨ (x : ℕ) = 5 ∨ (x : ℕ) = 6 ∨ (x : ℕ) = 8 ∨ (x : ℕ) = 9 := by
    decide
  exact key ⟨w, hw⟩

theorem opts2 : ∀ w, w < 10 → w ∉ N.getD 2 [] → w ≠ 2 → w = 0 ∨ w = 1 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 9 := by
  intro w hw
  have key : ∀ x : Fin 10, (x : ℕ) ∉ N.getD 2 [] → (x : ℕ) ≠ 2 → (x : ℕ) = 0 ∨ (x : ℕ) = 1 ∨ (x : ℕ) = 5 ∨ (x : ℕ) = 6 ∨ (x : ℕ) = 7 ∨ (x : ℕ) = 8 ∨ (x : ℕ) = 9 := by
    decide
  exact key ⟨w, hw⟩

theorem opts3 : ∀ w, w < 10 → w ∉ N.getD 3 [] → w ≠ 3 → w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 9 := by
  intro w hw
  have key : ∀ x : Fin 10, (x : ℕ) ∉ N.getD 3 [] → (x : ℕ) ≠ 3 → (x : ℕ) = 0 ∨ (x : ℕ) = 1 ∨ (x : ℕ) = 2 ∨ (x : ℕ) = 5 ∨ (x : ℕ) = 6 ∨ (x : ℕ) = 7 ∨ (x : ℕ) = 9 := by
    decide
  exact key ⟨w, hw⟩

theorem opts6 : ∀ w, w < 10 → w ∉ N.getD 6 [] → w ≠ 6 → w = 0 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 7 ∨ w = 8 ∨ w = 9 := by
  intro w hw
  have key : ∀ x : Fin 10, (x : ℕ) ∉ N.getD 6 [] → (x : ℕ) ≠ 6 → (x : ℕ) = 0 ∨ (x : ℕ) = 3 ∨ (x : ℕ) = 4 ∨ (x : ℕ) = 5 ∨ (x : ℕ) = 7 ∨ (x : ℕ) = 8 ∨ (x : ℕ) = 9 := by
    decide
  exact key ⟨w, hw⟩

theorem opts7 : ∀ w, w < 10 → w ∉ N.getD 7 [] → w ≠ 7 → w = 0 ∨ w = 1 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 8 ∨ w = 9 := by
  intro w hw
  have key : ∀ x : Fin 10, (x : ℕ) ∉ N.getD 7 [] → (x : ℕ) ≠ 7 → (x : ℕ) = 0 ∨ (x : ℕ) = 1 ∨ (x : ℕ) = 4 ∨ (x : ℕ) = 5 ∨ (x : ℕ) = 6 ∨ (x : ℕ) = 8 ∨ (x : ℕ) = 9 := by
    decide
  exact key ⟨w, hw⟩

theorem opts8 : ∀ w, w < 10 → w ∉ N.getD 8 [] → w ≠ 8 → w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 9 := by
  intro w hw
  have key : ∀ x : Fin 10, (x : ℕ) ∉ N.getD 8 [] → (x : ℕ) ≠ 8 → (x : ℕ) = 1 ∨ (x : ℕ) = 2 ∨ (x : ℕ) = 3 ∨ (x : ℕ) = 5 ∨ (x : ℕ) = 6 ∨ (x : ℕ) = 7 ∨ (x : ℕ) = 9 := by
    decide
  exact key ⟨w, hw⟩

theorem opts9 : ∀ w, w < 10 → w ∉ N.getD 9 [] → w ≠ 9 → w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 := by
  intro w hw
  have key : ∀ x : Fin 10, (x : ℕ) ∉ N.getD 9 [] → (x : ℕ) ≠ 9 → (x : ℕ) = 2 ∨ (x : ℕ) = 3 ∨ (x : ℕ) = 4 ∨ (x : ℕ) = 5 ∨ (x : ℕ) = 6 ∨ (x : ℕ) = 7 ∨ (x : ℕ) = 8 := by
    decide
  exact key ⟨w, hw⟩

end PEqualNP.Outside.L_lib_28732_aux

open PEqualNP.Outside.L_lib_28732_aux in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_28732 :
    let N : List (List ℕ) := [[1, 5], [2, 7], [3, 4], [4, 8], [0, 9], [1, 6], [1, 2], [2, 3], [0, 4], [0, 1]]
    ∀ M : List (List ℕ), M.length = 10 →
      (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 5 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  obtain ⟨w2, h2, hn2, hl2, he2⟩ := extra M 2 (by decide) (hM 2 (by norm_num)).1 (hM 2 (by norm_num)).2.1 (hM 2 (by norm_num)).2.2
  rcases opts2 w2 hl2 hn2 he2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨fun i => ([4, 9, 1, 7, 3] : List ℕ).getD (nx 5 0 i) 0, fun i => ([5, 6, 2, 0] : List ℕ).getD (nx 4 0 i) 0, rfl, rfl, fun i => ⟨lasso _ 5 0 (by norm_num) ?_ i, lasso _ 4 0 (by norm_num) ?_ i⟩, fun i j => ?_⟩
    · intro k hk
      interval_cases k
      · exact (hM 4 (by norm_num)).1 _ (by decide)
      · exact (hM 9 (by norm_num)).1 _ (by decide)
      · exact (hM 1 (by norm_num)).1 _ (by decide)
      · exact (hM 7 (by norm_num)).1 _ (by decide)
      · exact (hM 3 (by norm_num)).1 _ (by decide)
    · intro k hk
      interval_cases k
      · exact (hM 5 (by norm_num)).1 _ (by decide)
      · exact (hM 6 (by norm_num)).1 _ (by decide)
      · exact h2
      · exact (hM 0 (by norm_num)).1 _ (by decide)
    · beta_reduce
      have hp := nx_lt 5 0 (by norm_num) i
      have hq := nx_lt 4 0 (by norm_num) j
      generalize nx 5 0 i = x at hp ⊢
      generalize nx 4 0 j = y at hq ⊢
      interval_cases x <;> interval_cases y <;> decide
  · obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨w7, h7, hn7, hl7, he7⟩ := extra M 7 (by decide) (hM 7 (by norm_num)).1 (hM 7 (by norm_num)).2.1 (hM 7 (by norm_num)).2.2
      rcases opts7 w7 hl7 hn7 he7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨w8, h8, hn8, hl8, he8⟩ := extra M 8 (by decide) (hM 8 (by norm_num)).1 (hM 8 (by norm_num)).2.1 (hM 8 (by norm_num)).2.2
        rcases opts8 w8 hl8 hn8 he8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · refine ⟨fun i => ([4, 0, 2] : List ℕ).getD (nx 3 0 i) 0, fun i => ([5, 1, 7, 3, 8] : List ℕ).getD (nx 5 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 0 (by norm_num) ?_ i, lasso _ 5 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
          · intro k hk
            interval_cases k
            · exact (hM 4 (by norm_num)).1 _ (by decide)
            · exact h0
            · exact (hM 2 (by norm_num)).1 _ (by decide)
          · intro k hk
            interval_cases k
            · exact (hM 5 (by norm_num)).1 _ (by decide)
            · exact (hM 1 (by norm_num)).1 _ (by decide)
            · exact (hM 7 (by norm_num)).1 _ (by decide)
            · exact (hM 3 (by norm_num)).1 _ (by decide)
            · exact h8
          · beta_reduce
            have hp := nx_lt 3 0 (by norm_num) i
            have hq := nx_lt 5 1 (by norm_num) j
            generalize nx 3 0 i = x at hp ⊢
            generalize nx 5 1 j = y at hq ⊢
            interval_cases x <;> interval_cases y <;> decide
        · refine ⟨fun i => ([4, 0, 1, 7] : List ℕ).getD (nx 4 1 i) 0, fun i => ([5, 6, 2, 3, 8] : List ℕ).getD (nx 5 2 i) 0, rfl, rfl, fun i => ⟨lasso _ 4 1 (by norm_num) ?_ i, lasso _ 5 2 (by norm_num) ?_ i⟩, fun i j => ?_⟩
          · intro k hk
            interval_cases k
            · exact (hM 4 (by norm_num)).1 _ (by decide)
            · exact (hM 0 (by norm_num)).1 _ (by decide)
            · exact (hM 1 (by norm_num)).1 _ (by decide)
            · exact h7
          · intro k hk
            interval_cases k
            · exact (hM 5 (by norm_num)).1 _ (by decide)
            · exact (hM 6 (by norm_num)).1 _ (by decide)
            · exact (hM 2 (by norm_num)).1 _ (by decide)
            · exact (hM 3 (by norm_num)).1 _ (by decide)
            · exact h8
          · beta_reduce
            have hp := nx_lt 4 1 (by norm_num) i
            have hq := nx_lt 5 2 (by norm_num) j
            generalize nx 4 1 i = x at hp ⊢
            generalize nx 5 2 j = y at hq ⊢
            interval_cases x <;> interval_cases y <;> decide
        · refine ⟨fun i => ([4, 0, 1, 7] : List ℕ).getD (nx 4 1 i) 0, fun i => ([5, 6, 2, 3, 8] : List ℕ).getD (nx 5 3 i) 0, rfl, rfl, fun i => ⟨lasso _ 4 1 (by norm_num) ?_ i, lasso _ 5 3 (by norm_num) ?_ i⟩, fun i j => ?_⟩
          · intro k hk
            interval_cases k
            · exact (hM 4 (by norm_num)).1 _ (by decide)
            · exact (hM 0 (by norm_num)).1 _ (by decide)
            · exact (hM 1 (by norm_num)).1 _ (by decide)
            · exact h7
          · intro k hk
            interval_cases k
            · exact (hM 5 (by norm_num)).1 _ (by decide)
            · exact (hM 6 (by norm_num)).1 _ (by decide)
            · exact (hM 2 (by norm_num)).1 _ (by decide)
            · exact (hM 3 (by norm_num)).1 _ (by decide)
            · exact h8
          · beta_reduce
            have hp := nx_lt 4 1 (by norm_num) i
            have hq := nx_lt 5 3 (by norm_num) j
            generalize nx 4 1 i = x at hp ⊢
            generalize nx 5 3 j = y at hq ⊢
            interval_cases x <;> interval_cases y <;> decide
        · refine ⟨fun i => ([4, 0, 1, 7] : List ℕ).getD (nx 4 1 i) 0, fun i => ([5, 6, 2, 3, 8] : List ℕ).getD (nx 5 0 i) 0, rfl, rfl, fun i => ⟨lasso _ 4 1 (by norm_num) ?_ i, lasso _ 5 0 (by norm_num) ?_ i⟩, fun i j => ?_⟩
          · intro k hk
            interval_cases k
            · exact (hM 4 (by norm_num)).1 _ (by decide)
            · exact (hM 0 (by norm_num)).1 _ (by decide)
            · exact (hM 1 (by norm_num)).1 _ (by decide)
            · exact h7
          · intro k hk
            interval_cases k
            · exact (hM 5 (by norm_num)).1 _ (by decide)
            · exact (hM 6 (by norm_num)).1 _ (by decide)
            · exact (hM 2 (by norm_num)).1 _ (by decide)
            · exact (hM 3 (by norm_num)).1 _ (by decide)
            · exact h8
          · beta_reduce
            have hp := nx_lt 4 1 (by norm_num) i
            have hq := nx_lt 5 0 (by norm_num) j
            generalize nx 4 1 i = x at hp ⊢
            generalize nx 5 0 j = y at hq ⊢
            interval_cases x <;> interval_cases y <;> decide
        · refine ⟨fun i => ([4, 0, 1, 7] : List ℕ).getD (nx 4 1 i) 0, fun i => ([5, 6, 2, 3, 8] : List ℕ).getD (nx 5 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 4 1 (by norm_num) ?_ i, lasso _ 5 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
          · intro k hk
            interval_cases k
            · exact (hM 4 (by norm_num)).1 _ (by decide)
            · exact (hM 0 (by norm_num)).1 _ (by decide)
            · exact (hM 1 (by norm_num)).1 _ (by decide)
            · exact h7
          · intro k hk
            interval_cases k
            · exact (hM 5 (by norm_num)).1 _ (by decide)
            · exact (hM 6 (by norm_num)).1 _ (by decide)
            · exact (hM 2 (by norm_num)).1 _ (by decide)
            · exact (hM 3 (by norm_num)).1 _ (by decide)
            · exact h8
          · beta_reduce
            have hp := nx_lt 4 1 (by norm_num) i
            have hq := nx_lt 5 1 (by norm_num) j
            generalize nx 4 1 i = x at hp ⊢
            generalize nx 5 1 j = y at hq ⊢
            interval_cases x <;> interval_cases y <;> decide
        · refine ⟨fun i => ([4, 0, 2] : List ℕ).getD (nx 3 0 i) 0, fun i => ([5, 1, 7, 3, 8] : List ℕ).getD (nx 5 2 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 0 (by norm_num) ?_ i, lasso _ 5 2 (by norm_num) ?_ i⟩, fun i j => ?_⟩
          · intro k hk
            interval_cases k
            · exact (hM 4 (by norm_num)).1 _ (by decide)
            · exact h0
            · exact (hM 2 (by norm_num)).1 _ (by decide)
          · intro k hk
            interval_cases k
            · exact (hM 5 (by norm_num)).1 _ (by decide)
            · exact (hM 1 (by norm_num)).1 _ (by decide)
            · exact (hM 7 (by norm_num)).1 _ (by decide)
            · exact (hM 3 (by norm_num)).1 _ (by decide)
            · exact h8
          · beta_reduce
            have hp := nx_lt 3 0 (by norm_num) i
            have hq := nx_lt 5 2 (by norm_num) j
            generalize nx 3 0 i = x at hp ⊢
            generalize nx 5 2 j = y at hq ⊢
            interval_cases x <;> interval_cases y <;> decide
        · refine ⟨fun i => ([4, 0, 2] : List ℕ).getD (nx 3 0 i) 0, fun i => ([5, 1, 7, 3, 8, 9] : List ℕ).getD (nx 6 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 0 (by norm_num) ?_ i, lasso _ 6 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
          · intro k hk
            interval_cases k
            · exact (hM 4 (by norm_num)).1 _ (by decide)
            · exact h0
            · exact (hM 2 (by norm_num)).1 _ (by decide)
          · intro k hk
            interval_cases k
            · exact (hM 5 (by norm_num)).1 _ (by decide)
            · exact (hM 1 (by norm_num)).1 _ (by decide)
            · exact (hM 7 (by norm_num)).1 _ (by decide)
            · exact (hM 3 (by norm_num)).1 _ (by decide)
            · exact h8
            · exact (hM 9 (by norm_num)).1 _ (by decide)
          · beta_reduce
            have hp := nx_lt 3 0 (by norm_num) i
            have hq := nx_lt 6 1 (by norm_num) j
            generalize nx 3 0 i = x at hp ⊢
            generalize nx 6 1 j = y at hq ⊢
            interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 0, 2, 3] : List ℕ).getD (nx 4 0 i) 0, fun i => ([5, 1, 7] : List ℕ).getD (nx 3 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 4 0 (by norm_num) ?_ i, lasso _ 3 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact h0
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact h7
        · beta_reduce
          have hp := nx_lt 4 0 (by norm_num) i
          have hq := nx_lt 3 1 (by norm_num) j
          generalize nx 4 0 i = x at hp ⊢
          generalize nx 3 1 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 9, 1, 7] : List ℕ).getD (nx 4 0 i) 0, fun i => ([5, 6, 2, 3, 8, 0] : List ℕ).getD (nx 6 2 i) 0, rfl, rfl, fun i => ⟨lasso _ 4 0 (by norm_num) ?_ i, lasso _ 6 2 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 9 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact h7
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 8 (by norm_num)).1 _ (by decide)
          · exact h0
        · beta_reduce
          have hp := nx_lt 4 0 (by norm_num) i
          have hq := nx_lt 6 2 (by norm_num) j
          generalize nx 4 0 i = x at hp ⊢
          generalize nx 6 2 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 0, 2, 3] : List ℕ).getD (nx 4 0 i) 0, fun i => ([5, 1, 7] : List ℕ).getD (nx 3 0 i) 0, rfl, rfl, fun i => ⟨lasso _ 4 0 (by norm_num) ?_ i, lasso _ 3 0 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact h0
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact h7
        · beta_reduce
          have hp := nx_lt 4 0 (by norm_num) i
          have hq := nx_lt 3 0 (by norm_num) j
          generalize nx 4 0 i = x at hp ⊢
          generalize nx 3 0 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 0, 2, 3] : List ℕ).getD (nx 4 0 i) 0, fun i => ([5, 1, 7, 6] : List ℕ).getD (nx 4 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 4 0 (by norm_num) ?_ i, lasso _ 4 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact h0
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact h7
          · exact (hM 6 (by norm_num)).1 _ (by decide)
        · beta_reduce
          have hp := nx_lt 4 0 (by norm_num) i
          have hq := nx_lt 4 1 (by norm_num) j
          generalize nx 4 0 i = x at hp ⊢
          generalize nx 4 1 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · obtain ⟨w3, h3, hn3, hl3, he3⟩ := extra M 3 (by decide) (hM 3 (by norm_num)).1 (hM 3 (by norm_num)).2.1 (hM 3 (by norm_num)).2.2
        rcases opts3 w3 hl3 hn3 he3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · refine ⟨fun i => ([4, 9, 1, 7, 8] : List ℕ).getD (nx 5 0 i) 0, fun i => ([5, 6, 2, 3, 0] : List ℕ).getD (nx 5 2 i) 0, rfl, rfl, fun i => ⟨lasso _ 5 0 (by norm_num) ?_ i, lasso _ 5 2 (by norm_num) ?_ i⟩, fun i j => ?_⟩
          · intro k hk
            interval_cases k
            · exact (hM 4 (by norm_num)).1 _ (by decide)
            · exact (hM 9 (by norm_num)).1 _ (by decide)
            · exact (hM 1 (by norm_num)).1 _ (by decide)
            · exact h7
            · exact (hM 8 (by norm_num)).1 _ (by decide)
          · intro k hk
            interval_cases k
            · exact (hM 5 (by norm_num)).1 _ (by decide)
            · exact (hM 6 (by norm_num)).1 _ (by decide)
            · exact (hM 2 (by norm_num)).1 _ (by decide)
            · exact h3
            · exact h0
          · beta_reduce
            have hp := nx_lt 5 0 (by norm_num) i
            have hq := nx_lt 5 2 (by norm_num) j
            generalize nx 5 0 i = x at hp ⊢
            generalize nx 5 2 j = y at hq ⊢
            interval_cases x <;> interval_cases y <;> decide
        · refine ⟨fun i => ([4, 0, 2] : List ℕ).getD (nx 3 0 i) 0, fun i => ([5, 1, 7, 3] : List ℕ).getD (nx 4 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 0 (by norm_num) ?_ i, lasso _ 4 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
          · intro k hk
            interval_cases k
            · exact (hM 4 (by norm_num)).1 _ (by decide)
            · exact h0
            · exact (hM 2 (by norm_num)).1 _ (by decide)
          · intro k hk
            interval_cases k
            · exact (hM 5 (by norm_num)).1 _ (by decide)
            · exact (hM 1 (by norm_num)).1 _ (by decide)
            · exact (hM 7 (by norm_num)).1 _ (by decide)
            · exact h3
          · beta_reduce
            have hp := nx_lt 3 0 (by norm_num) i
            have hq := nx_lt 4 1 (by norm_num) j
            generalize nx 3 0 i = x at hp ⊢
            generalize nx 4 1 j = y at hq ⊢
            interval_cases x <;> interval_cases y <;> decide
        · refine ⟨fun i => ([4, 0, 1, 7, 8] : List ℕ).getD (nx 5 1 i) 0, fun i => ([5, 6, 2, 3] : List ℕ).getD (nx 4 2 i) 0, rfl, rfl, fun i => ⟨lasso _ 5 1 (by norm_num) ?_ i, lasso _ 4 2 (by norm_num) ?_ i⟩, fun i j => ?_⟩
          · intro k hk
            interval_cases k
            · exact (hM 4 (by norm_num)).1 _ (by decide)
            · exact (hM 0 (by norm_num)).1 _ (by decide)
            · exact (hM 1 (by norm_num)).1 _ (by decide)
            · exact h7
            · exact (hM 8 (by norm_num)).1 _ (by decide)
          · intro k hk
            interval_cases k
            · exact (hM 5 (by norm_num)).1 _ (by decide)
            · exact (hM 6 (by norm_num)).1 _ (by decide)
            · exact (hM 2 (by norm_num)).1 _ (by decide)
            · exact h3
          · beta_reduce
            have hp := nx_lt 5 1 (by norm_num) i
            have hq := nx_lt 4 2 (by norm_num) j
            generalize nx 5 1 i = x at hp ⊢
            generalize nx 4 2 j = y at hq ⊢
            interval_cases x <;> interval_cases y <;> decide
        · refine ⟨fun i => ([4, 0, 1, 7, 8] : List ℕ).getD (nx 5 1 i) 0, fun i => ([5, 6, 2, 3] : List ℕ).getD (nx 4 0 i) 0, rfl, rfl, fun i => ⟨lasso _ 5 1 (by norm_num) ?_ i, lasso _ 4 0 (by norm_num) ?_ i⟩, fun i j => ?_⟩
          · intro k hk
            interval_cases k
            · exact (hM 4 (by norm_num)).1 _ (by decide)
            · exact (hM 0 (by norm_num)).1 _ (by decide)
            · exact (hM 1 (by norm_num)).1 _ (by decide)
            · exact h7
            · exact (hM 8 (by norm_num)).1 _ (by decide)
          · intro k hk
            interval_cases k
            · exact (hM 5 (by norm_num)).1 _ (by decide)
            · exact (hM 6 (by norm_num)).1 _ (by decide)
            · exact (hM 2 (by norm_num)).1 _ (by decide)
            · exact h3
          · beta_reduce
            have hp := nx_lt 5 1 (by norm_num) i
            have hq := nx_lt 4 0 (by norm_num) j
            generalize nx 5 1 i = x at hp ⊢
            generalize nx 4 0 j = y at hq ⊢
            interval_cases x <;> interval_cases y <;> decide
        · refine ⟨fun i => ([4, 0, 1, 7, 8] : List ℕ).getD (nx 5 1 i) 0, fun i => ([5, 6, 2, 3] : List ℕ).getD (nx 4 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 5 1 (by norm_num) ?_ i, lasso _ 4 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
          · intro k hk
            interval_cases k
            · exact (hM 4 (by norm_num)).1 _ (by decide)
            · exact (hM 0 (by norm_num)).1 _ (by decide)
            · exact (hM 1 (by norm_num)).1 _ (by decide)
            · exact h7
            · exact (hM 8 (by norm_num)).1 _ (by decide)
          · intro k hk
            interval_cases k
            · exact (hM 5 (by norm_num)).1 _ (by decide)
            · exact (hM 6 (by norm_num)).1 _ (by decide)
            · exact (hM 2 (by norm_num)).1 _ (by decide)
            · exact h3
          · beta_reduce
            have hp := nx_lt 5 1 (by norm_num) i
            have hq := nx_lt 4 1 (by norm_num) j
            generalize nx 5 1 i = x at hp ⊢
            generalize nx 4 1 j = y at hq ⊢
            interval_cases x <;> interval_cases y <;> decide
        · refine ⟨fun i => ([4, 0, 2] : List ℕ).getD (nx 3 0 i) 0, fun i => ([5, 1, 7, 3] : List ℕ).getD (nx 4 2 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 0 (by norm_num) ?_ i, lasso _ 4 2 (by norm_num) ?_ i⟩, fun i j => ?_⟩
          · intro k hk
            interval_cases k
            · exact (hM 4 (by norm_num)).1 _ (by decide)
            · exact h0
            · exact (hM 2 (by norm_num)).1 _ (by decide)
          · intro k hk
            interval_cases k
            · exact (hM 5 (by norm_num)).1 _ (by decide)
            · exact (hM 1 (by norm_num)).1 _ (by decide)
            · exact (hM 7 (by norm_num)).1 _ (by decide)
            · exact h3
          · beta_reduce
            have hp := nx_lt 3 0 (by norm_num) i
            have hq := nx_lt 4 2 (by norm_num) j
            generalize nx 3 0 i = x at hp ⊢
            generalize nx 4 2 j = y at hq ⊢
            interval_cases x <;> interval_cases y <;> decide
        · refine ⟨fun i => ([4, 0, 2] : List ℕ).getD (nx 3 0 i) 0, fun i => ([5, 1, 7, 3, 9] : List ℕ).getD (nx 5 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 0 (by norm_num) ?_ i, lasso _ 5 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
          · intro k hk
            interval_cases k
            · exact (hM 4 (by norm_num)).1 _ (by decide)
            · exact h0
            · exact (hM 2 (by norm_num)).1 _ (by decide)
          · intro k hk
            interval_cases k
            · exact (hM 5 (by norm_num)).1 _ (by decide)
            · exact (hM 1 (by norm_num)).1 _ (by decide)
            · exact (hM 7 (by norm_num)).1 _ (by decide)
            · exact h3
            · exact (hM 9 (by norm_num)).1 _ (by decide)
          · beta_reduce
            have hp := nx_lt 3 0 (by norm_num) i
            have hq := nx_lt 5 1 (by norm_num) j
            generalize nx 3 0 i = x at hp ⊢
            generalize nx 5 1 j = y at hq ⊢
            interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 0, 2, 3] : List ℕ).getD (nx 4 0 i) 0, fun i => ([5, 1, 7, 9] : List ℕ).getD (nx 4 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 4 0 (by norm_num) ?_ i, lasso _ 4 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact h0
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact h7
          · exact (hM 9 (by norm_num)).1 _ (by decide)
        · beta_reduce
          have hp := nx_lt 4 0 (by norm_num) i
          have hq := nx_lt 4 1 (by norm_num) j
          generalize nx 4 0 i = x at hp ⊢
          generalize nx 4 1 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
    · refine ⟨fun i => ([4, 0, 3] : List ℕ).getD (nx 3 0 i) 0, fun i => ([5, 1, 2] : List ℕ).getD (nx 3 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 0 (by norm_num) ?_ i, lasso _ 3 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
      · intro k hk
        interval_cases k
        · exact (hM 4 (by norm_num)).1 _ (by decide)
        · exact h0
        · exact (hM 3 (by norm_num)).1 _ (by decide)
      · intro k hk
        interval_cases k
        · exact (hM 5 (by norm_num)).1 _ (by decide)
        · exact (hM 1 (by norm_num)).1 _ (by decide)
        · exact h2
      · beta_reduce
        have hp := nx_lt 3 0 (by norm_num) i
        have hq := nx_lt 3 1 (by norm_num) j
        generalize nx 3 0 i = x at hp ⊢
        generalize nx 3 1 j = y at hq ⊢
        interval_cases x <;> interval_cases y <;> decide
    · refine ⟨fun i => ([4, 0] : List ℕ).getD (nx 2 0 i) 0, fun i => ([5, 1, 2] : List ℕ).getD (nx 3 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 2 0 (by norm_num) ?_ i, lasso _ 3 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
      · intro k hk
        interval_cases k
        · exact (hM 4 (by norm_num)).1 _ (by decide)
        · exact h0
      · intro k hk
        interval_cases k
        · exact (hM 5 (by norm_num)).1 _ (by decide)
        · exact (hM 1 (by norm_num)).1 _ (by decide)
        · exact h2
      · beta_reduce
        have hp := nx_lt 2 0 (by norm_num) i
        have hq := nx_lt 3 1 (by norm_num) j
        generalize nx 2 0 i = x at hp ⊢
        generalize nx 3 1 j = y at hq ⊢
        interval_cases x <;> interval_cases y <;> decide
    · obtain ⟨w6, h6, hn6, hl6, he6⟩ := extra M 6 (by decide) (hM 6 (by norm_num)).1 (hM 6 (by norm_num)).2.1 (hM 6 (by norm_num)).2.2
      rcases opts6 w6 hl6 hn6 he6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨fun i => ([4, 0, 6] : List ℕ).getD (nx 3 1 i) 0, fun i => ([5, 1, 2] : List ℕ).getD (nx 3 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 1 (by norm_num) ?_ i, lasso _ 3 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact h0
          · exact h6
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact h2
        · beta_reduce
          have hp := nx_lt 3 1 (by norm_num) i
          have hq := nx_lt 3 1 (by norm_num) j
          generalize nx 3 1 i = x at hp ⊢
          generalize nx 3 1 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 0, 6, 3] : List ℕ).getD (nx 4 0 i) 0, fun i => ([5, 1, 2] : List ℕ).getD (nx 3 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 4 0 (by norm_num) ?_ i, lasso _ 3 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact h0
          · exact h6
          · exact (hM 3 (by norm_num)).1 _ (by decide)
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact h2
        · beta_reduce
          have hp := nx_lt 4 0 (by norm_num) i
          have hq := nx_lt 3 1 (by norm_num) j
          generalize nx 4 0 i = x at hp ⊢
          generalize nx 3 1 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 0, 6] : List ℕ).getD (nx 3 0 i) 0, fun i => ([5, 1, 2] : List ℕ).getD (nx 3 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 0 (by norm_num) ?_ i, lasso _ 3 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact h0
          · exact h6
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact h2
        · beta_reduce
          have hp := nx_lt 3 0 (by norm_num) i
          have hq := nx_lt 3 1 (by norm_num) j
          generalize nx 3 0 i = x at hp ⊢
          generalize nx 3 1 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 0, 1, 2] : List ℕ).getD (nx 4 2 i) 0, fun i => ([5, 6] : List ℕ).getD (nx 2 0 i) 0, rfl, rfl, fun i => ⟨lasso _ 4 2 (by norm_num) ?_ i, lasso _ 2 0 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact h2
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact h6
        · beta_reduce
          have hp := nx_lt 4 2 (by norm_num) i
          have hq := nx_lt 2 0 (by norm_num) j
          generalize nx 4 2 i = x at hp ⊢
          generalize nx 2 0 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 0, 6, 7, 3] : List ℕ).getD (nx 5 0 i) 0, fun i => ([5, 1, 2] : List ℕ).getD (nx 3 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 5 0 (by norm_num) ?_ i, lasso _ 3 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact h0
          · exact h6
          · exact (hM 7 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact h2
        · beta_reduce
          have hp := nx_lt 5 0 (by norm_num) i
          have hq := nx_lt 3 1 (by norm_num) j
          generalize nx 5 0 i = x at hp ⊢
          generalize nx 3 1 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 0, 6, 8] : List ℕ).getD (nx 4 1 i) 0, fun i => ([5, 1, 2] : List ℕ).getD (nx 3 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 4 1 (by norm_num) ?_ i, lasso _ 3 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact h0
          · exact h6
          · exact (hM 8 (by norm_num)).1 _ (by decide)
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact h2
        · beta_reduce
          have hp := nx_lt 4 1 (by norm_num) i
          have hq := nx_lt 3 1 (by norm_num) j
          generalize nx 4 1 i = x at hp ⊢
          generalize nx 3 1 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 0, 6, 9] : List ℕ).getD (nx 4 1 i) 0, fun i => ([5, 1, 2] : List ℕ).getD (nx 3 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 4 1 (by norm_num) ?_ i, lasso _ 3 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact h0
          · exact h6
          · exact (hM 9 (by norm_num)).1 _ (by decide)
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact h2
        · beta_reduce
          have hp := nx_lt 4 1 (by norm_num) i
          have hq := nx_lt 3 1 (by norm_num) j
          generalize nx 4 1 i = x at hp ⊢
          generalize nx 3 1 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
    · refine ⟨fun i => ([4, 0, 7, 3] : List ℕ).getD (nx 4 0 i) 0, fun i => ([5, 1, 2] : List ℕ).getD (nx 3 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 4 0 (by norm_num) ?_ i, lasso _ 3 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
      · intro k hk
        interval_cases k
        · exact (hM 4 (by norm_num)).1 _ (by decide)
        · exact h0
        · exact (hM 7 (by norm_num)).1 _ (by decide)
        · exact (hM 3 (by norm_num)).1 _ (by decide)
      · intro k hk
        interval_cases k
        · exact (hM 5 (by norm_num)).1 _ (by decide)
        · exact (hM 1 (by norm_num)).1 _ (by decide)
        · exact h2
      · beta_reduce
        have hp := nx_lt 4 0 (by norm_num) i
        have hq := nx_lt 3 1 (by norm_num) j
        generalize nx 4 0 i = x at hp ⊢
        generalize nx 3 1 j = y at hq ⊢
        interval_cases x <;> interval_cases y <;> decide
    · refine ⟨fun i => ([4, 0, 8] : List ℕ).getD (nx 3 1 i) 0, fun i => ([5, 1, 2] : List ℕ).getD (nx 3 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 1 (by norm_num) ?_ i, lasso _ 3 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
      · intro k hk
        interval_cases k
        · exact (hM 4 (by norm_num)).1 _ (by decide)
        · exact h0
        · exact (hM 8 (by norm_num)).1 _ (by decide)
      · intro k hk
        interval_cases k
        · exact (hM 5 (by norm_num)).1 _ (by decide)
        · exact (hM 1 (by norm_num)).1 _ (by decide)
        · exact h2
      · beta_reduce
        have hp := nx_lt 3 1 (by norm_num) i
        have hq := nx_lt 3 1 (by norm_num) j
        generalize nx 3 1 i = x at hp ⊢
        generalize nx 3 1 j = y at hq ⊢
        interval_cases x <;> interval_cases y <;> decide
    · refine ⟨fun i => ([4, 0, 9] : List ℕ).getD (nx 3 1 i) 0, fun i => ([5, 1, 2] : List ℕ).getD (nx 3 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 1 (by norm_num) ?_ i, lasso _ 3 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
      · intro k hk
        interval_cases k
        · exact (hM 4 (by norm_num)).1 _ (by decide)
        · exact h0
        · exact (hM 9 (by norm_num)).1 _ (by decide)
      · intro k hk
        interval_cases k
        · exact (hM 5 (by norm_num)).1 _ (by decide)
        · exact (hM 1 (by norm_num)).1 _ (by decide)
        · exact h2
      · beta_reduce
        have hp := nx_lt 3 1 (by norm_num) i
        have hq := nx_lt 3 1 (by norm_num) j
        generalize nx 3 1 i = x at hp ⊢
        generalize nx 3 1 j = y at hq ⊢
        interval_cases x <;> interval_cases y <;> decide
  · refine ⟨fun i => ([4, 0, 1, 7, 3] : List ℕ).getD (nx 5 0 i) 0, fun i => ([5, 6, 2] : List ℕ).getD (nx 3 0 i) 0, rfl, rfl, fun i => ⟨lasso _ 5 0 (by norm_num) ?_ i, lasso _ 3 0 (by norm_num) ?_ i⟩, fun i j => ?_⟩
    · intro k hk
      interval_cases k
      · exact (hM 4 (by norm_num)).1 _ (by decide)
      · exact (hM 0 (by norm_num)).1 _ (by decide)
      · exact (hM 1 (by norm_num)).1 _ (by decide)
      · exact (hM 7 (by norm_num)).1 _ (by decide)
      · exact (hM 3 (by norm_num)).1 _ (by decide)
    · intro k hk
      interval_cases k
      · exact (hM 5 (by norm_num)).1 _ (by decide)
      · exact (hM 6 (by norm_num)).1 _ (by decide)
      · exact h2
    · beta_reduce
      have hp := nx_lt 5 0 (by norm_num) i
      have hq := nx_lt 3 0 (by norm_num) j
      generalize nx 5 0 i = x at hp ⊢
      generalize nx 3 0 j = y at hq ⊢
      interval_cases x <;> interval_cases y <;> decide
  · refine ⟨fun i => ([4, 0, 1, 7, 3] : List ℕ).getD (nx 5 0 i) 0, fun i => ([5, 6, 2] : List ℕ).getD (nx 3 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 5 0 (by norm_num) ?_ i, lasso _ 3 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
    · intro k hk
      interval_cases k
      · exact (hM 4 (by norm_num)).1 _ (by decide)
      · exact (hM 0 (by norm_num)).1 _ (by decide)
      · exact (hM 1 (by norm_num)).1 _ (by decide)
      · exact (hM 7 (by norm_num)).1 _ (by decide)
      · exact (hM 3 (by norm_num)).1 _ (by decide)
    · intro k hk
      interval_cases k
      · exact (hM 5 (by norm_num)).1 _ (by decide)
      · exact (hM 6 (by norm_num)).1 _ (by decide)
      · exact h2
    · beta_reduce
      have hp := nx_lt 5 0 (by norm_num) i
      have hq := nx_lt 3 1 (by norm_num) j
      generalize nx 5 0 i = x at hp ⊢
      generalize nx 3 1 j = y at hq ⊢
      interval_cases x <;> interval_cases y <;> decide
  · obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
    rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨w1, h1, hn1, hl1, he1⟩ := extra M 1 (by decide) (hM 1 (by norm_num)).1 (hM 1 (by norm_num)).2.1 (hM 1 (by norm_num)).2.2
      rcases opts1 w1 hl1 hn1 he1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨fun i => ([4, 0, 1] : List ℕ).getD (nx 3 1 i) 0, fun i => ([5, 6, 2, 7] : List ℕ).getD (nx 4 2 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 1 (by norm_num) ?_ i, lasso _ 4 2 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact h1
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact h2
          · exact (hM 7 (by norm_num)).1 _ (by decide)
        · beta_reduce
          have hp := nx_lt 3 1 (by norm_num) i
          have hq := nx_lt 4 2 (by norm_num) j
          generalize nx 3 1 i = x at hp ⊢
          generalize nx 4 2 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 0, 1, 3] : List ℕ).getD (nx 4 0 i) 0, fun i => ([5, 6, 2, 7] : List ℕ).getD (nx 4 2 i) 0, rfl, rfl, fun i => ⟨lasso _ 4 0 (by norm_num) ?_ i, lasso _ 4 2 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact h1
          · exact (hM 3 (by norm_num)).1 _ (by decide)
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact h2
          · exact (hM 7 (by norm_num)).1 _ (by decide)
        · beta_reduce
          have hp := nx_lt 4 0 (by norm_num) i
          have hq := nx_lt 4 2 (by norm_num) j
          generalize nx 4 0 i = x at hp ⊢
          generalize nx 4 2 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 0, 1] : List ℕ).getD (nx 3 0 i) 0, fun i => ([5, 6, 2, 7] : List ℕ).getD (nx 4 2 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 0 (by norm_num) ?_ i, lasso _ 4 2 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact h1
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact h2
          · exact (hM 7 (by norm_num)).1 _ (by decide)
        · beta_reduce
          have hp := nx_lt 3 0 (by norm_num) i
          have hq := nx_lt 4 2 (by norm_num) j
          generalize nx 3 0 i = x at hp ⊢
          generalize nx 4 2 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 0, 2, 3] : List ℕ).getD (nx 4 0 i) 0, fun i => ([5, 1] : List ℕ).getD (nx 2 0 i) 0, rfl, rfl, fun i => ⟨lasso _ 4 0 (by norm_num) ?_ i, lasso _ 2 0 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact h0
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact h1
        · beta_reduce
          have hp := nx_lt 4 0 (by norm_num) i
          have hq := nx_lt 2 0 (by norm_num) j
          generalize nx 4 0 i = x at hp ⊢
          generalize nx 2 0 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 0, 2, 3] : List ℕ).getD (nx 4 0 i) 0, fun i => ([5, 1, 6] : List ℕ).getD (nx 3 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 4 0 (by norm_num) ?_ i, lasso _ 3 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact h0
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact h1
          · exact (hM 6 (by norm_num)).1 _ (by decide)
        · beta_reduce
          have hp := nx_lt 4 0 (by norm_num) i
          have hq := nx_lt 3 1 (by norm_num) j
          generalize nx 4 0 i = x at hp ⊢
          generalize nx 3 1 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 0, 1, 8] : List ℕ).getD (nx 4 1 i) 0, fun i => ([5, 6, 2, 7] : List ℕ).getD (nx 4 2 i) 0, rfl, rfl, fun i => ⟨lasso _ 4 1 (by norm_num) ?_ i, lasso _ 4 2 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact h1
          · exact (hM 8 (by norm_num)).1 _ (by decide)
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact h2
          · exact (hM 7 (by norm_num)).1 _ (by decide)
        · beta_reduce
          have hp := nx_lt 4 1 (by norm_num) i
          have hq := nx_lt 4 2 (by norm_num) j
          generalize nx 4 1 i = x at hp ⊢
          generalize nx 4 2 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 0, 1, 9] : List ℕ).getD (nx 4 1 i) 0, fun i => ([5, 6, 2, 7] : List ℕ).getD (nx 4 2 i) 0, rfl, rfl, fun i => ⟨lasso _ 4 1 (by norm_num) ?_ i, lasso _ 4 2 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact h1
          · exact (hM 9 (by norm_num)).1 _ (by decide)
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact h2
          · exact (hM 7 (by norm_num)).1 _ (by decide)
        · beta_reduce
          have hp := nx_lt 4 1 (by norm_num) i
          have hq := nx_lt 4 2 (by norm_num) j
          generalize nx 4 1 i = x at hp ⊢
          generalize nx 4 2 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
    · refine ⟨fun i => ([4, 0, 3] : List ℕ).getD (nx 3 0 i) 0, fun i => ([5, 1, 2, 7] : List ℕ).getD (nx 4 2 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 0 (by norm_num) ?_ i, lasso _ 4 2 (by norm_num) ?_ i⟩, fun i j => ?_⟩
      · intro k hk
        interval_cases k
        · exact (hM 4 (by norm_num)).1 _ (by decide)
        · exact h0
        · exact (hM 3 (by norm_num)).1 _ (by decide)
      · intro k hk
        interval_cases k
        · exact (hM 5 (by norm_num)).1 _ (by decide)
        · exact (hM 1 (by norm_num)).1 _ (by decide)
        · exact h2
        · exact (hM 7 (by norm_num)).1 _ (by decide)
      · beta_reduce
        have hp := nx_lt 3 0 (by norm_num) i
        have hq := nx_lt 4 2 (by norm_num) j
        generalize nx 3 0 i = x at hp ⊢
        generalize nx 4 2 j = y at hq ⊢
        interval_cases x <;> interval_cases y <;> decide
    · refine ⟨fun i => ([4, 0] : List ℕ).getD (nx 2 0 i) 0, fun i => ([5, 1, 2, 7] : List ℕ).getD (nx 4 2 i) 0, rfl, rfl, fun i => ⟨lasso _ 2 0 (by norm_num) ?_ i, lasso _ 4 2 (by norm_num) ?_ i⟩, fun i j => ?_⟩
      · intro k hk
        interval_cases k
        · exact (hM 4 (by norm_num)).1 _ (by decide)
        · exact h0
      · intro k hk
        interval_cases k
        · exact (hM 5 (by norm_num)).1 _ (by decide)
        · exact (hM 1 (by norm_num)).1 _ (by decide)
        · exact h2
        · exact (hM 7 (by norm_num)).1 _ (by decide)
      · beta_reduce
        have hp := nx_lt 2 0 (by norm_num) i
        have hq := nx_lt 4 2 (by norm_num) j
        generalize nx 2 0 i = x at hp ⊢
        generalize nx 4 2 j = y at hq ⊢
        interval_cases x <;> interval_cases y <;> decide
    · obtain ⟨w6, h6, hn6, hl6, he6⟩ := extra M 6 (by decide) (hM 6 (by norm_num)).1 (hM 6 (by norm_num)).2.1 (hM 6 (by norm_num)).2.2
      rcases opts6 w6 hl6 hn6 he6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨fun i => ([4, 0, 6] : List ℕ).getD (nx 3 1 i) 0, fun i => ([5, 1, 2, 7] : List ℕ).getD (nx 4 2 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 1 (by norm_num) ?_ i, lasso _ 4 2 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact h0
          · exact h6
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact h2
          · exact (hM 7 (by norm_num)).1 _ (by decide)
        · beta_reduce
          have hp := nx_lt 3 1 (by norm_num) i
          have hq := nx_lt 4 2 (by norm_num) j
          generalize nx 3 1 i = x at hp ⊢
          generalize nx 4 2 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 0, 6, 3] : List ℕ).getD (nx 4 0 i) 0, fun i => ([5, 1, 2, 7] : List ℕ).getD (nx 4 2 i) 0, rfl, rfl, fun i => ⟨lasso _ 4 0 (by norm_num) ?_ i, lasso _ 4 2 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact h0
          · exact h6
          · exact (hM 3 (by norm_num)).1 _ (by decide)
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact h2
          · exact (hM 7 (by norm_num)).1 _ (by decide)
        · beta_reduce
          have hp := nx_lt 4 0 (by norm_num) i
          have hq := nx_lt 4 2 (by norm_num) j
          generalize nx 4 0 i = x at hp ⊢
          generalize nx 4 2 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 0, 6] : List ℕ).getD (nx 3 0 i) 0, fun i => ([5, 1, 2, 7] : List ℕ).getD (nx 4 2 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 0 (by norm_num) ?_ i, lasso _ 4 2 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact h0
          · exact h6
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact h2
          · exact (hM 7 (by norm_num)).1 _ (by decide)
        · beta_reduce
          have hp := nx_lt 3 0 (by norm_num) i
          have hq := nx_lt 4 2 (by norm_num) j
          generalize nx 3 0 i = x at hp ⊢
          generalize nx 4 2 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 0, 1, 2, 3] : List ℕ).getD (nx 5 0 i) 0, fun i => ([5, 6] : List ℕ).getD (nx 2 0 i) 0, rfl, rfl, fun i => ⟨lasso _ 5 0 (by norm_num) ?_ i, lasso _ 2 0 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact h6
        · beta_reduce
          have hp := nx_lt 5 0 (by norm_num) i
          have hq := nx_lt 2 0 (by norm_num) j
          generalize nx 5 0 i = x at hp ⊢
          generalize nx 2 0 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 9, 1, 2] : List ℕ).getD (nx 4 0 i) 0, fun i => ([5, 6, 7, 3, 8, 0] : List ℕ).getD (nx 6 0 i) 0, rfl, rfl, fun i => ⟨lasso _ 4 0 (by norm_num) ?_ i, lasso _ 6 0 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 9 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact (hM 2 (by norm_num)).1 _ (by decide)
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact h6
          · exact (hM 7 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 8 (by norm_num)).1 _ (by decide)
          · exact (hM 0 (by norm_num)).1 _ (by decide)
        · beta_reduce
          have hp := nx_lt 4 0 (by norm_num) i
          have hq := nx_lt 6 0 (by norm_num) j
          generalize nx 4 0 i = x at hp ⊢
          generalize nx 6 0 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 0, 6, 8] : List ℕ).getD (nx 4 1 i) 0, fun i => ([5, 1, 2, 7] : List ℕ).getD (nx 4 2 i) 0, rfl, rfl, fun i => ⟨lasso _ 4 1 (by norm_num) ?_ i, lasso _ 4 2 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact h0
          · exact h6
          · exact (hM 8 (by norm_num)).1 _ (by decide)
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact h2
          · exact (hM 7 (by norm_num)).1 _ (by decide)
        · beta_reduce
          have hp := nx_lt 4 1 (by norm_num) i
          have hq := nx_lt 4 2 (by norm_num) j
          generalize nx 4 1 i = x at hp ⊢
          generalize nx 4 2 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 0, 6, 9] : List ℕ).getD (nx 4 1 i) 0, fun i => ([5, 1, 2, 7] : List ℕ).getD (nx 4 2 i) 0, rfl, rfl, fun i => ⟨lasso _ 4 1 (by norm_num) ?_ i, lasso _ 4 2 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact h0
          · exact h6
          · exact (hM 9 (by norm_num)).1 _ (by decide)
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact h2
          · exact (hM 7 (by norm_num)).1 _ (by decide)
        · beta_reduce
          have hp := nx_lt 4 1 (by norm_num) i
          have hq := nx_lt 4 2 (by norm_num) j
          generalize nx 4 1 i = x at hp ⊢
          generalize nx 4 2 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
    · obtain ⟨w1, h1, hn1, hl1, he1⟩ := extra M 1 (by decide) (hM 1 (by norm_num)).1 (hM 1 (by norm_num)).2.1 (hM 1 (by norm_num)).2.2
      rcases opts1 w1 hl1 hn1 he1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨fun i => ([4, 0, 1] : List ℕ).getD (nx 3 1 i) 0, fun i => ([5, 6, 2, 7] : List ℕ).getD (nx 4 2 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 1 (by norm_num) ?_ i, lasso _ 4 2 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact h1
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact h2
          · exact (hM 7 (by norm_num)).1 _ (by decide)
        · beta_reduce
          have hp := nx_lt 3 1 (by norm_num) i
          have hq := nx_lt 4 2 (by norm_num) j
          generalize nx 3 1 i = x at hp ⊢
          generalize nx 4 2 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 0, 1, 3] : List ℕ).getD (nx 4 0 i) 0, fun i => ([5, 6, 2, 7] : List ℕ).getD (nx 4 2 i) 0, rfl, rfl, fun i => ⟨lasso _ 4 0 (by norm_num) ?_ i, lasso _ 4 2 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact h1
          · exact (hM 3 (by norm_num)).1 _ (by decide)
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact h2
          · exact (hM 7 (by norm_num)).1 _ (by decide)
        · beta_reduce
          have hp := nx_lt 4 0 (by norm_num) i
          have hq := nx_lt 4 2 (by norm_num) j
          generalize nx 4 0 i = x at hp ⊢
          generalize nx 4 2 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 0, 1] : List ℕ).getD (nx 3 0 i) 0, fun i => ([5, 6, 2, 7] : List ℕ).getD (nx 4 2 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 0 (by norm_num) ?_ i, lasso _ 4 2 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact h1
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact h2
          · exact (hM 7 (by norm_num)).1 _ (by decide)
        · beta_reduce
          have hp := nx_lt 3 0 (by norm_num) i
          have hq := nx_lt 4 2 (by norm_num) j
          generalize nx 3 0 i = x at hp ⊢
          generalize nx 4 2 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 0, 7, 2, 3] : List ℕ).getD (nx 5 0 i) 0, fun i => ([5, 1] : List ℕ).getD (nx 2 0 i) 0, rfl, rfl, fun i => ⟨lasso _ 5 0 (by norm_num) ?_ i, lasso _ 2 0 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact h0
          · exact (hM 7 (by norm_num)).1 _ (by decide)
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact h1
        · beta_reduce
          have hp := nx_lt 5 0 (by norm_num) i
          have hq := nx_lt 2 0 (by norm_num) j
          generalize nx 5 0 i = x at hp ⊢
          generalize nx 2 0 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 0, 7, 2, 3] : List ℕ).getD (nx 5 0 i) 0, fun i => ([5, 1, 6] : List ℕ).getD (nx 3 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 5 0 (by norm_num) ?_ i, lasso _ 3 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact h0
          · exact (hM 7 (by norm_num)).1 _ (by decide)
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact h1
          · exact (hM 6 (by norm_num)).1 _ (by decide)
        · beta_reduce
          have hp := nx_lt 5 0 (by norm_num) i
          have hq := nx_lt 3 1 (by norm_num) j
          generalize nx 5 0 i = x at hp ⊢
          generalize nx 3 1 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 0, 1, 8] : List ℕ).getD (nx 4 1 i) 0, fun i => ([5, 6, 2, 7] : List ℕ).getD (nx 4 2 i) 0, rfl, rfl, fun i => ⟨lasso _ 4 1 (by norm_num) ?_ i, lasso _ 4 2 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact h1
          · exact (hM 8 (by norm_num)).1 _ (by decide)
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact h2
          · exact (hM 7 (by norm_num)).1 _ (by decide)
        · beta_reduce
          have hp := nx_lt 4 1 (by norm_num) i
          have hq := nx_lt 4 2 (by norm_num) j
          generalize nx 4 1 i = x at hp ⊢
          generalize nx 4 2 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 0, 1, 9] : List ℕ).getD (nx 4 1 i) 0, fun i => ([5, 6, 2, 7] : List ℕ).getD (nx 4 2 i) 0, rfl, rfl, fun i => ⟨lasso _ 4 1 (by norm_num) ?_ i, lasso _ 4 2 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact h1
          · exact (hM 9 (by norm_num)).1 _ (by decide)
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact h2
          · exact (hM 7 (by norm_num)).1 _ (by decide)
        · beta_reduce
          have hp := nx_lt 4 1 (by norm_num) i
          have hq := nx_lt 4 2 (by norm_num) j
          generalize nx 4 1 i = x at hp ⊢
          generalize nx 4 2 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
    · refine ⟨fun i => ([4, 0, 8] : List ℕ).getD (nx 3 1 i) 0, fun i => ([5, 1, 2, 7] : List ℕ).getD (nx 4 2 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 1 (by norm_num) ?_ i, lasso _ 4 2 (by norm_num) ?_ i⟩, fun i j => ?_⟩
      · intro k hk
        interval_cases k
        · exact (hM 4 (by norm_num)).1 _ (by decide)
        · exact h0
        · exact (hM 8 (by norm_num)).1 _ (by decide)
      · intro k hk
        interval_cases k
        · exact (hM 5 (by norm_num)).1 _ (by decide)
        · exact (hM 1 (by norm_num)).1 _ (by decide)
        · exact h2
        · exact (hM 7 (by norm_num)).1 _ (by decide)
      · beta_reduce
        have hp := nx_lt 3 1 (by norm_num) i
        have hq := nx_lt 4 2 (by norm_num) j
        generalize nx 3 1 i = x at hp ⊢
        generalize nx 4 2 j = y at hq ⊢
        interval_cases x <;> interval_cases y <;> decide
    · refine ⟨fun i => ([4, 0, 9] : List ℕ).getD (nx 3 1 i) 0, fun i => ([5, 1, 2, 7] : List ℕ).getD (nx 4 2 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 1 (by norm_num) ?_ i, lasso _ 4 2 (by norm_num) ?_ i⟩, fun i j => ?_⟩
      · intro k hk
        interval_cases k
        · exact (hM 4 (by norm_num)).1 _ (by decide)
        · exact h0
        · exact (hM 9 (by norm_num)).1 _ (by decide)
      · intro k hk
        interval_cases k
        · exact (hM 5 (by norm_num)).1 _ (by decide)
        · exact (hM 1 (by norm_num)).1 _ (by decide)
        · exact h2
        · exact (hM 7 (by norm_num)).1 _ (by decide)
      · beta_reduce
        have hp := nx_lt 3 1 (by norm_num) i
        have hq := nx_lt 4 2 (by norm_num) j
        generalize nx 3 1 i = x at hp ⊢
        generalize nx 4 2 j = y at hq ⊢
        interval_cases x <;> interval_cases y <;> decide
  · refine ⟨fun i => ([4, 9, 1, 7, 3] : List ℕ).getD (nx 5 0 i) 0, fun i => ([5, 6, 2, 8, 0] : List ℕ).getD (nx 5 0 i) 0, rfl, rfl, fun i => ⟨lasso _ 5 0 (by norm_num) ?_ i, lasso _ 5 0 (by norm_num) ?_ i⟩, fun i j => ?_⟩
    · intro k hk
      interval_cases k
      · exact (hM 4 (by norm_num)).1 _ (by decide)
      · exact (hM 9 (by norm_num)).1 _ (by decide)
      · exact (hM 1 (by norm_num)).1 _ (by decide)
      · exact (hM 7 (by norm_num)).1 _ (by decide)
      · exact (hM 3 (by norm_num)).1 _ (by decide)
    · intro k hk
      interval_cases k
      · exact (hM 5 (by norm_num)).1 _ (by decide)
      · exact (hM 6 (by norm_num)).1 _ (by decide)
      · exact h2
      · exact (hM 8 (by norm_num)).1 _ (by decide)
      · exact (hM 0 (by norm_num)).1 _ (by decide)
    · beta_reduce
      have hp := nx_lt 5 0 (by norm_num) i
      have hq := nx_lt 5 0 (by norm_num) j
      generalize nx 5 0 i = x at hp ⊢
      generalize nx 5 0 j = y at hq ⊢
      interval_cases x <;> interval_cases y <;> decide
  · obtain ⟨w9, h9, hn9, hl9, he9⟩ := extra M 9 (by decide) (hM 9 (by norm_num)).1 (hM 9 (by norm_num)).2.1 (hM 9 (by norm_num)).2.2
    rcases opts9 w9 hl9 hn9 he9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨fun i => ([4, 0, 1, 7, 3] : List ℕ).getD (nx 5 0 i) 0, fun i => ([5, 6, 2, 9] : List ℕ).getD (nx 4 2 i) 0, rfl, rfl, fun i => ⟨lasso _ 5 0 (by norm_num) ?_ i, lasso _ 4 2 (by norm_num) ?_ i⟩, fun i j => ?_⟩
      · intro k hk
        interval_cases k
        · exact (hM 4 (by norm_num)).1 _ (by decide)
        · exact (hM 0 (by norm_num)).1 _ (by decide)
        · exact (hM 1 (by norm_num)).1 _ (by decide)
        · exact (hM 7 (by norm_num)).1 _ (by decide)
        · exact (hM 3 (by norm_num)).1 _ (by decide)
      · intro k hk
        interval_cases k
        · exact (hM 5 (by norm_num)).1 _ (by decide)
        · exact (hM 6 (by norm_num)).1 _ (by decide)
        · exact h2
        · exact h9
      · beta_reduce
        have hp := nx_lt 5 0 (by norm_num) i
        have hq := nx_lt 4 2 (by norm_num) j
        generalize nx 5 0 i = x at hp ⊢
        generalize nx 4 2 j = y at hq ⊢
        interval_cases x <;> interval_cases y <;> decide
    · obtain ⟨w7, h7, hn7, hl7, he7⟩ := extra M 7 (by decide) (hM 7 (by norm_num)).1 (hM 7 (by norm_num)).2.1 (hM 7 (by norm_num)).2.2
      rcases opts7 w7 hl7 hn7 he7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨fun i => ([4, 9, 3] : List ℕ).getD (nx 3 0 i) 0, fun i => ([5, 1, 7, 0] : List ℕ).getD (nx 4 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 0 (by norm_num) ?_ i, lasso _ 4 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact h9
          · exact (hM 3 (by norm_num)).1 _ (by decide)
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact h7
          · exact (hM 0 (by norm_num)).1 _ (by decide)
        · beta_reduce
          have hp := nx_lt 3 0 (by norm_num) i
          have hq := nx_lt 4 1 (by norm_num) j
          generalize nx 3 0 i = x at hp ⊢
          generalize nx 4 1 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 9, 1, 7] : List ℕ).getD (nx 4 2 i) 0, fun i => ([5, 6, 2, 3, 8, 0] : List ℕ).getD (nx 6 0 i) 0, rfl, rfl, fun i => ⟨lasso _ 4 2 (by norm_num) ?_ i, lasso _ 6 0 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 9 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact h7
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 8 (by norm_num)).1 _ (by decide)
          · exact (hM 0 (by norm_num)).1 _ (by decide)
        · beta_reduce
          have hp := nx_lt 4 2 (by norm_num) i
          have hq := nx_lt 6 0 (by norm_num) j
          generalize nx 4 2 i = x at hp ⊢
          generalize nx 6 0 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 9, 1, 7] : List ℕ).getD (nx 4 0 i) 0, fun i => ([5, 6, 2, 3, 8, 0] : List ℕ).getD (nx 6 0 i) 0, rfl, rfl, fun i => ⟨lasso _ 4 0 (by norm_num) ?_ i, lasso _ 6 0 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 9 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact h7
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 8 (by norm_num)).1 _ (by decide)
          · exact (hM 0 (by norm_num)).1 _ (by decide)
        · beta_reduce
          have hp := nx_lt 4 0 (by norm_num) i
          have hq := nx_lt 6 0 (by norm_num) j
          generalize nx 4 0 i = x at hp ⊢
          generalize nx 6 0 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 9, 3] : List ℕ).getD (nx 3 0 i) 0, fun i => ([5, 1, 7] : List ℕ).getD (nx 3 0 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 0 (by norm_num) ?_ i, lasso _ 3 0 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact h9
          · exact (hM 3 (by norm_num)).1 _ (by decide)
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact h7
        · beta_reduce
          have hp := nx_lt 3 0 (by norm_num) i
          have hq := nx_lt 3 0 (by norm_num) j
          generalize nx 3 0 i = x at hp ⊢
          generalize nx 3 0 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 9, 3] : List ℕ).getD (nx 3 0 i) 0, fun i => ([5, 1, 7, 6] : List ℕ).getD (nx 4 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 0 (by norm_num) ?_ i, lasso _ 4 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact h9
          · exact (hM 3 (by norm_num)).1 _ (by decide)
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact h7
          · exact (hM 6 (by norm_num)).1 _ (by decide)
        · beta_reduce
          have hp := nx_lt 3 0 (by norm_num) i
          have hq := nx_lt 4 1 (by norm_num) j
          generalize nx 3 0 i = x at hp ⊢
          generalize nx 4 1 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 9, 3] : List ℕ).getD (nx 3 0 i) 0, fun i => ([5, 1, 7, 8, 0] : List ℕ).getD (nx 5 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 0 (by norm_num) ?_ i, lasso _ 5 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact h9
          · exact (hM 3 (by norm_num)).1 _ (by decide)
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact h7
          · exact (hM 8 (by norm_num)).1 _ (by decide)
          · exact (hM 0 (by norm_num)).1 _ (by decide)
        · beta_reduce
          have hp := nx_lt 3 0 (by norm_num) i
          have hq := nx_lt 5 1 (by norm_num) j
          generalize nx 3 0 i = x at hp ⊢
          generalize nx 5 1 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 9, 1, 7] : List ℕ).getD (nx 4 1 i) 0, fun i => ([5, 6, 2, 3, 8, 0] : List ℕ).getD (nx 6 0 i) 0, rfl, rfl, fun i => ⟨lasso _ 4 1 (by norm_num) ?_ i, lasso _ 6 0 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 9 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact h7
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 8 (by norm_num)).1 _ (by decide)
          · exact (hM 0 (by norm_num)).1 _ (by decide)
        · beta_reduce
          have hp := nx_lt 4 1 (by norm_num) i
          have hq := nx_lt 6 0 (by norm_num) j
          generalize nx 4 1 i = x at hp ⊢
          generalize nx 6 0 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
    · refine ⟨fun i => ([4, 9] : List ℕ).getD (nx 2 0 i) 0, fun i => ([5, 1, 2, 3, 8, 0] : List ℕ).getD (nx 6 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 2 0 (by norm_num) ?_ i, lasso _ 6 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
      · intro k hk
        interval_cases k
        · exact (hM 4 (by norm_num)).1 _ (by decide)
        · exact h9
      · intro k hk
        interval_cases k
        · exact (hM 5 (by norm_num)).1 _ (by decide)
        · exact (hM 1 (by norm_num)).1 _ (by decide)
        · exact (hM 2 (by norm_num)).1 _ (by decide)
        · exact (hM 3 (by norm_num)).1 _ (by decide)
        · exact (hM 8 (by norm_num)).1 _ (by decide)
        · exact (hM 0 (by norm_num)).1 _ (by decide)
      · beta_reduce
        have hp := nx_lt 2 0 (by norm_num) i
        have hq := nx_lt 6 1 (by norm_num) j
        generalize nx 2 0 i = x at hp ⊢
        generalize nx 6 1 j = y at hq ⊢
        interval_cases x <;> interval_cases y <;> decide
    · refine ⟨fun i => ([4, 0, 1, 7, 3] : List ℕ).getD (nx 5 0 i) 0, fun i => ([5, 6, 2, 9] : List ℕ).getD (nx 4 0 i) 0, rfl, rfl, fun i => ⟨lasso _ 5 0 (by norm_num) ?_ i, lasso _ 4 0 (by norm_num) ?_ i⟩, fun i j => ?_⟩
      · intro k hk
        interval_cases k
        · exact (hM 4 (by norm_num)).1 _ (by decide)
        · exact (hM 0 (by norm_num)).1 _ (by decide)
        · exact (hM 1 (by norm_num)).1 _ (by decide)
        · exact (hM 7 (by norm_num)).1 _ (by decide)
        · exact (hM 3 (by norm_num)).1 _ (by decide)
      · intro k hk
        interval_cases k
        · exact (hM 5 (by norm_num)).1 _ (by decide)
        · exact (hM 6 (by norm_num)).1 _ (by decide)
        · exact h2
        · exact h9
      · beta_reduce
        have hp := nx_lt 5 0 (by norm_num) i
        have hq := nx_lt 4 0 (by norm_num) j
        generalize nx 5 0 i = x at hp ⊢
        generalize nx 4 0 j = y at hq ⊢
        interval_cases x <;> interval_cases y <;> decide
    · refine ⟨fun i => ([4, 0, 1, 7, 3] : List ℕ).getD (nx 5 0 i) 0, fun i => ([5, 6, 2, 9] : List ℕ).getD (nx 4 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 5 0 (by norm_num) ?_ i, lasso _ 4 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
      · intro k hk
        interval_cases k
        · exact (hM 4 (by norm_num)).1 _ (by decide)
        · exact (hM 0 (by norm_num)).1 _ (by decide)
        · exact (hM 1 (by norm_num)).1 _ (by decide)
        · exact (hM 7 (by norm_num)).1 _ (by decide)
        · exact (hM 3 (by norm_num)).1 _ (by decide)
      · intro k hk
        interval_cases k
        · exact (hM 5 (by norm_num)).1 _ (by decide)
        · exact (hM 6 (by norm_num)).1 _ (by decide)
        · exact h2
        · exact h9
      · beta_reduce
        have hp := nx_lt 5 0 (by norm_num) i
        have hq := nx_lt 4 1 (by norm_num) j
        generalize nx 5 0 i = x at hp ⊢
        generalize nx 4 1 j = y at hq ⊢
        interval_cases x <;> interval_cases y <;> decide
    · obtain ⟨w1, h1, hn1, hl1, he1⟩ := extra M 1 (by decide) (hM 1 (by norm_num)).1 (hM 1 (by norm_num)).2.1 (hM 1 (by norm_num)).2.2
      rcases opts1 w1 hl1 hn1 he1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨fun i => ([4, 0, 1] : List ℕ).getD (nx 3 1 i) 0, fun i => ([5, 6, 2, 9, 7] : List ℕ).getD (nx 5 2 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 1 (by norm_num) ?_ i, lasso _ 5 2 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact h1
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact h2
          · exact h9
          · exact (hM 7 (by norm_num)).1 _ (by decide)
        · beta_reduce
          have hp := nx_lt 3 1 (by norm_num) i
          have hq := nx_lt 5 2 (by norm_num) j
          generalize nx 3 1 i = x at hp ⊢
          generalize nx 5 2 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 0, 1, 3] : List ℕ).getD (nx 4 0 i) 0, fun i => ([5, 6, 2, 9, 7] : List ℕ).getD (nx 5 2 i) 0, rfl, rfl, fun i => ⟨lasso _ 4 0 (by norm_num) ?_ i, lasso _ 5 2 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact h1
          · exact (hM 3 (by norm_num)).1 _ (by decide)
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact h2
          · exact h9
          · exact (hM 7 (by norm_num)).1 _ (by decide)
        · beta_reduce
          have hp := nx_lt 4 0 (by norm_num) i
          have hq := nx_lt 5 2 (by norm_num) j
          generalize nx 4 0 i = x at hp ⊢
          generalize nx 5 2 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 0, 1] : List ℕ).getD (nx 3 0 i) 0, fun i => ([5, 6, 2, 9, 7] : List ℕ).getD (nx 5 2 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 0 (by norm_num) ?_ i, lasso _ 5 2 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact h1
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact h2
          · exact h9
          · exact (hM 7 (by norm_num)).1 _ (by decide)
        · beta_reduce
          have hp := nx_lt 3 0 (by norm_num) i
          have hq := nx_lt 5 2 (by norm_num) j
          generalize nx 3 0 i = x at hp ⊢
          generalize nx 5 2 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 9, 7, 2, 3] : List ℕ).getD (nx 5 0 i) 0, fun i => ([5, 1] : List ℕ).getD (nx 2 0 i) 0, rfl, rfl, fun i => ⟨lasso _ 5 0 (by norm_num) ?_ i, lasso _ 2 0 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact h9
          · exact (hM 7 (by norm_num)).1 _ (by decide)
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact h1
        · beta_reduce
          have hp := nx_lt 5 0 (by norm_num) i
          have hq := nx_lt 2 0 (by norm_num) j
          generalize nx 5 0 i = x at hp ⊢
          generalize nx 2 0 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 9, 7, 2, 3] : List ℕ).getD (nx 5 0 i) 0, fun i => ([5, 1, 6] : List ℕ).getD (nx 3 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 5 0 (by norm_num) ?_ i, lasso _ 3 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact h9
          · exact (hM 7 (by norm_num)).1 _ (by decide)
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact h1
          · exact (hM 6 (by norm_num)).1 _ (by decide)
        · beta_reduce
          have hp := nx_lt 5 0 (by norm_num) i
          have hq := nx_lt 3 1 (by norm_num) j
          generalize nx 5 0 i = x at hp ⊢
          generalize nx 3 1 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 0, 1, 8] : List ℕ).getD (nx 4 1 i) 0, fun i => ([5, 6, 2, 9, 7] : List ℕ).getD (nx 5 2 i) 0, rfl, rfl, fun i => ⟨lasso _ 4 1 (by norm_num) ?_ i, lasso _ 5 2 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact h1
          · exact (hM 8 (by norm_num)).1 _ (by decide)
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact h2
          · exact h9
          · exact (hM 7 (by norm_num)).1 _ (by decide)
        · beta_reduce
          have hp := nx_lt 4 1 (by norm_num) i
          have hq := nx_lt 5 2 (by norm_num) j
          generalize nx 4 1 i = x at hp ⊢
          generalize nx 5 2 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 9, 1] : List ℕ).getD (nx 3 1 i) 0, fun i => ([5, 6, 2, 3, 8, 0] : List ℕ).getD (nx 6 0 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 1 (by norm_num) ?_ i, lasso _ 6 0 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 9 (by norm_num)).1 _ (by decide)
          · exact h1
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 8 (by norm_num)).1 _ (by decide)
          · exact (hM 0 (by norm_num)).1 _ (by decide)
        · beta_reduce
          have hp := nx_lt 3 1 (by norm_num) i
          have hq := nx_lt 6 0 (by norm_num) j
          generalize nx 3 1 i = x at hp ⊢
          generalize nx 6 0 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
    · obtain ⟨w0, h0, hn0, hl0, he0⟩ := extra M 0 (by decide) (hM 0 (by norm_num)).1 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
      rcases opts0 w0 hl0 hn0 he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨w3, h3, hn3, hl3, he3⟩ := extra M 3 (by decide) (hM 3 (by norm_num)).1 (hM 3 (by norm_num)).2.1 (hM 3 (by norm_num)).2.2
        rcases opts3 w3 hl3 hn3 he3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · refine ⟨fun i => ([4, 9, 8] : List ℕ).getD (nx 3 0 i) 0, fun i => ([5, 1, 2, 3, 0] : List ℕ).getD (nx 5 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 0 (by norm_num) ?_ i, lasso _ 5 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
          · intro k hk
            interval_cases k
            · exact (hM 4 (by norm_num)).1 _ (by decide)
            · exact h9
            · exact (hM 8 (by norm_num)).1 _ (by decide)
          · intro k hk
            interval_cases k
            · exact (hM 5 (by norm_num)).1 _ (by decide)
            · exact (hM 1 (by norm_num)).1 _ (by decide)
            · exact (hM 2 (by norm_num)).1 _ (by decide)
            · exact h3
            · exact (hM 0 (by norm_num)).1 _ (by decide)
          · beta_reduce
            have hp := nx_lt 3 0 (by norm_num) i
            have hq := nx_lt 5 1 (by norm_num) j
            generalize nx 3 0 i = x at hp ⊢
            generalize nx 5 1 j = y at hq ⊢
            interval_cases x <;> interval_cases y <;> decide
        · refine ⟨fun i => ([4, 0, 2] : List ℕ).getD (nx 3 0 i) 0, fun i => ([5, 1, 7, 3] : List ℕ).getD (nx 4 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 0 (by norm_num) ?_ i, lasso _ 4 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
          · intro k hk
            interval_cases k
            · exact (hM 4 (by norm_num)).1 _ (by decide)
            · exact h0
            · exact (hM 2 (by norm_num)).1 _ (by decide)
          · intro k hk
            interval_cases k
            · exact (hM 5 (by norm_num)).1 _ (by decide)
            · exact (hM 1 (by norm_num)).1 _ (by decide)
            · exact (hM 7 (by norm_num)).1 _ (by decide)
            · exact h3
          · beta_reduce
            have hp := nx_lt 3 0 (by norm_num) i
            have hq := nx_lt 4 1 (by norm_num) j
            generalize nx 3 0 i = x at hp ⊢
            generalize nx 4 1 j = y at hq ⊢
            interval_cases x <;> interval_cases y <;> decide
        · refine ⟨fun i => ([4, 9, 8] : List ℕ).getD (nx 3 0 i) 0, fun i => ([5, 1, 2, 3] : List ℕ).getD (nx 4 2 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 0 (by norm_num) ?_ i, lasso _ 4 2 (by norm_num) ?_ i⟩, fun i j => ?_⟩
          · intro k hk
            interval_cases k
            · exact (hM 4 (by norm_num)).1 _ (by decide)
            · exact h9
            · exact (hM 8 (by norm_num)).1 _ (by decide)
          · intro k hk
            interval_cases k
            · exact (hM 5 (by norm_num)).1 _ (by decide)
            · exact (hM 1 (by norm_num)).1 _ (by decide)
            · exact (hM 2 (by norm_num)).1 _ (by decide)
            · exact h3
          · beta_reduce
            have hp := nx_lt 3 0 (by norm_num) i
            have hq := nx_lt 4 2 (by norm_num) j
            generalize nx 3 0 i = x at hp ⊢
            generalize nx 4 2 j = y at hq ⊢
            interval_cases x <;> interval_cases y <;> decide
        · refine ⟨fun i => ([4, 0, 2] : List ℕ).getD (nx 3 0 i) 0, fun i => ([5, 1, 7, 3] : List ℕ).getD (nx 4 0 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 0 (by norm_num) ?_ i, lasso _ 4 0 (by norm_num) ?_ i⟩, fun i j => ?_⟩
          · intro k hk
            interval_cases k
            · exact (hM 4 (by norm_num)).1 _ (by decide)
            · exact h0
            · exact (hM 2 (by norm_num)).1 _ (by decide)
          · intro k hk
            interval_cases k
            · exact (hM 5 (by norm_num)).1 _ (by decide)
            · exact (hM 1 (by norm_num)).1 _ (by decide)
            · exact (hM 7 (by norm_num)).1 _ (by decide)
            · exact h3
          · beta_reduce
            have hp := nx_lt 3 0 (by norm_num) i
            have hq := nx_lt 4 0 (by norm_num) j
            generalize nx 3 0 i = x at hp ⊢
            generalize nx 4 0 j = y at hq ⊢
            interval_cases x <;> interval_cases y <;> decide
        · refine ⟨fun i => ([4, 0, 2] : List ℕ).getD (nx 3 0 i) 0, fun i => ([5, 1, 7, 3, 6] : List ℕ).getD (nx 5 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 0 (by norm_num) ?_ i, lasso _ 5 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
          · intro k hk
            interval_cases k
            · exact (hM 4 (by norm_num)).1 _ (by decide)
            · exact h0
            · exact (hM 2 (by norm_num)).1 _ (by decide)
          · intro k hk
            interval_cases k
            · exact (hM 5 (by norm_num)).1 _ (by decide)
            · exact (hM 1 (by norm_num)).1 _ (by decide)
            · exact (hM 7 (by norm_num)).1 _ (by decide)
            · exact h3
            · exact (hM 6 (by norm_num)).1 _ (by decide)
          · beta_reduce
            have hp := nx_lt 3 0 (by norm_num) i
            have hq := nx_lt 5 1 (by norm_num) j
            generalize nx 3 0 i = x at hp ⊢
            generalize nx 5 1 j = y at hq ⊢
            interval_cases x <;> interval_cases y <;> decide
        · refine ⟨fun i => ([4, 0, 2] : List ℕ).getD (nx 3 0 i) 0, fun i => ([5, 1, 7, 3] : List ℕ).getD (nx 4 2 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 0 (by norm_num) ?_ i, lasso _ 4 2 (by norm_num) ?_ i⟩, fun i j => ?_⟩
          · intro k hk
            interval_cases k
            · exact (hM 4 (by norm_num)).1 _ (by decide)
            · exact h0
            · exact (hM 2 (by norm_num)).1 _ (by decide)
          · intro k hk
            interval_cases k
            · exact (hM 5 (by norm_num)).1 _ (by decide)
            · exact (hM 1 (by norm_num)).1 _ (by decide)
            · exact (hM 7 (by norm_num)).1 _ (by decide)
            · exact h3
          · beta_reduce
            have hp := nx_lt 3 0 (by norm_num) i
            have hq := nx_lt 4 2 (by norm_num) j
            generalize nx 3 0 i = x at hp ⊢
            generalize nx 4 2 j = y at hq ⊢
            interval_cases x <;> interval_cases y <;> decide
        · refine ⟨fun i => ([4, 0, 2] : List ℕ).getD (nx 3 0 i) 0, fun i => ([5, 1, 7, 3, 9] : List ℕ).getD (nx 5 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 0 (by norm_num) ?_ i, lasso _ 5 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
          · intro k hk
            interval_cases k
            · exact (hM 4 (by norm_num)).1 _ (by decide)
            · exact h0
            · exact (hM 2 (by norm_num)).1 _ (by decide)
          · intro k hk
            interval_cases k
            · exact (hM 5 (by norm_num)).1 _ (by decide)
            · exact (hM 1 (by norm_num)).1 _ (by decide)
            · exact (hM 7 (by norm_num)).1 _ (by decide)
            · exact h3
            · exact (hM 9 (by norm_num)).1 _ (by decide)
          · beta_reduce
            have hp := nx_lt 3 0 (by norm_num) i
            have hq := nx_lt 5 1 (by norm_num) j
            generalize nx 3 0 i = x at hp ⊢
            generalize nx 5 1 j = y at hq ⊢
            interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 0, 3] : List ℕ).getD (nx 3 0 i) 0, fun i => ([5, 1, 2, 9] : List ℕ).getD (nx 4 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 0 (by norm_num) ?_ i, lasso _ 4 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact h0
          · exact (hM 3 (by norm_num)).1 _ (by decide)
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact h2
          · exact (hM 9 (by norm_num)).1 _ (by decide)
        · beta_reduce
          have hp := nx_lt 3 0 (by norm_num) i
          have hq := nx_lt 4 1 (by norm_num) j
          generalize nx 3 0 i = x at hp ⊢
          generalize nx 4 1 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 0] : List ℕ).getD (nx 2 0 i) 0, fun i => ([5, 1, 2, 9] : List ℕ).getD (nx 4 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 2 0 (by norm_num) ?_ i, lasso _ 4 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact h0
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact h2
          · exact (hM 9 (by norm_num)).1 _ (by decide)
        · beta_reduce
          have hp := nx_lt 2 0 (by norm_num) i
          have hq := nx_lt 4 1 (by norm_num) j
          generalize nx 2 0 i = x at hp ⊢
          generalize nx 4 1 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · obtain ⟨w3, h3, hn3, hl3, he3⟩ := extra M 3 (by decide) (hM 3 (by norm_num)).1 (hM 3 (by norm_num)).2.1 (hM 3 (by norm_num)).2.2
        rcases opts3 w3 hl3 hn3 he3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · refine ⟨fun i => ([4, 9, 8] : List ℕ).getD (nx 3 0 i) 0, fun i => ([5, 1, 2, 3, 0] : List ℕ).getD (nx 5 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 0 (by norm_num) ?_ i, lasso _ 5 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
          · intro k hk
            interval_cases k
            · exact (hM 4 (by norm_num)).1 _ (by decide)
            · exact h9
            · exact (hM 8 (by norm_num)).1 _ (by decide)
          · intro k hk
            interval_cases k
            · exact (hM 5 (by norm_num)).1 _ (by decide)
            · exact (hM 1 (by norm_num)).1 _ (by decide)
            · exact (hM 2 (by norm_num)).1 _ (by decide)
            · exact h3
            · exact (hM 0 (by norm_num)).1 _ (by decide)
          · beta_reduce
            have hp := nx_lt 3 0 (by norm_num) i
            have hq := nx_lt 5 1 (by norm_num) j
            generalize nx 3 0 i = x at hp ⊢
            generalize nx 5 1 j = y at hq ⊢
            interval_cases x <;> interval_cases y <;> decide
        · refine ⟨fun i => ([4, 0, 6, 2] : List ℕ).getD (nx 4 0 i) 0, fun i => ([5, 1, 7, 3] : List ℕ).getD (nx 4 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 4 0 (by norm_num) ?_ i, lasso _ 4 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
          · intro k hk
            interval_cases k
            · exact (hM 4 (by norm_num)).1 _ (by decide)
            · exact h0
            · exact (hM 6 (by norm_num)).1 _ (by decide)
            · exact (hM 2 (by norm_num)).1 _ (by decide)
          · intro k hk
            interval_cases k
            · exact (hM 5 (by norm_num)).1 _ (by decide)
            · exact (hM 1 (by norm_num)).1 _ (by decide)
            · exact (hM 7 (by norm_num)).1 _ (by decide)
            · exact h3
          · beta_reduce
            have hp := nx_lt 4 0 (by norm_num) i
            have hq := nx_lt 4 1 (by norm_num) j
            generalize nx 4 0 i = x at hp ⊢
            generalize nx 4 1 j = y at hq ⊢
            interval_cases x <;> interval_cases y <;> decide
        · refine ⟨fun i => ([4, 9, 8] : List ℕ).getD (nx 3 0 i) 0, fun i => ([5, 1, 2, 3] : List ℕ).getD (nx 4 2 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 0 (by norm_num) ?_ i, lasso _ 4 2 (by norm_num) ?_ i⟩, fun i j => ?_⟩
          · intro k hk
            interval_cases k
            · exact (hM 4 (by norm_num)).1 _ (by decide)
            · exact h9
            · exact (hM 8 (by norm_num)).1 _ (by decide)
          · intro k hk
            interval_cases k
            · exact (hM 5 (by norm_num)).1 _ (by decide)
            · exact (hM 1 (by norm_num)).1 _ (by decide)
            · exact (hM 2 (by norm_num)).1 _ (by decide)
            · exact h3
          · beta_reduce
            have hp := nx_lt 3 0 (by norm_num) i
            have hq := nx_lt 4 2 (by norm_num) j
            generalize nx 3 0 i = x at hp ⊢
            generalize nx 4 2 j = y at hq ⊢
            interval_cases x <;> interval_cases y <;> decide
        · refine ⟨fun i => ([4, 0, 6, 2] : List ℕ).getD (nx 4 0 i) 0, fun i => ([5, 1, 7, 3] : List ℕ).getD (nx 4 0 i) 0, rfl, rfl, fun i => ⟨lasso _ 4 0 (by norm_num) ?_ i, lasso _ 4 0 (by norm_num) ?_ i⟩, fun i j => ?_⟩
          · intro k hk
            interval_cases k
            · exact (hM 4 (by norm_num)).1 _ (by decide)
            · exact h0
            · exact (hM 6 (by norm_num)).1 _ (by decide)
            · exact (hM 2 (by norm_num)).1 _ (by decide)
          · intro k hk
            interval_cases k
            · exact (hM 5 (by norm_num)).1 _ (by decide)
            · exact (hM 1 (by norm_num)).1 _ (by decide)
            · exact (hM 7 (by norm_num)).1 _ (by decide)
            · exact h3
          · beta_reduce
            have hp := nx_lt 4 0 (by norm_num) i
            have hq := nx_lt 4 0 (by norm_num) j
            generalize nx 4 0 i = x at hp ⊢
            generalize nx 4 0 j = y at hq ⊢
            interval_cases x <;> interval_cases y <;> decide
        · refine ⟨fun i => ([4, 9, 8] : List ℕ).getD (nx 3 0 i) 0, fun i => ([5, 1, 2, 3, 6] : List ℕ).getD (nx 5 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 0 (by norm_num) ?_ i, lasso _ 5 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
          · intro k hk
            interval_cases k
            · exact (hM 4 (by norm_num)).1 _ (by decide)
            · exact h9
            · exact (hM 8 (by norm_num)).1 _ (by decide)
          · intro k hk
            interval_cases k
            · exact (hM 5 (by norm_num)).1 _ (by decide)
            · exact (hM 1 (by norm_num)).1 _ (by decide)
            · exact (hM 2 (by norm_num)).1 _ (by decide)
            · exact h3
            · exact (hM 6 (by norm_num)).1 _ (by decide)
          · beta_reduce
            have hp := nx_lt 3 0 (by norm_num) i
            have hq := nx_lt 5 1 (by norm_num) j
            generalize nx 3 0 i = x at hp ⊢
            generalize nx 5 1 j = y at hq ⊢
            interval_cases x <;> interval_cases y <;> decide
        · refine ⟨fun i => ([4, 0, 6, 2] : List ℕ).getD (nx 4 0 i) 0, fun i => ([5, 1, 7, 3] : List ℕ).getD (nx 4 2 i) 0, rfl, rfl, fun i => ⟨lasso _ 4 0 (by norm_num) ?_ i, lasso _ 4 2 (by norm_num) ?_ i⟩, fun i j => ?_⟩
          · intro k hk
            interval_cases k
            · exact (hM 4 (by norm_num)).1 _ (by decide)
            · exact h0
            · exact (hM 6 (by norm_num)).1 _ (by decide)
            · exact (hM 2 (by norm_num)).1 _ (by decide)
          · intro k hk
            interval_cases k
            · exact (hM 5 (by norm_num)).1 _ (by decide)
            · exact (hM 1 (by norm_num)).1 _ (by decide)
            · exact (hM 7 (by norm_num)).1 _ (by decide)
            · exact h3
          · beta_reduce
            have hp := nx_lt 4 0 (by norm_num) i
            have hq := nx_lt 4 2 (by norm_num) j
            generalize nx 4 0 i = x at hp ⊢
            generalize nx 4 2 j = y at hq ⊢
            interval_cases x <;> interval_cases y <;> decide
        · refine ⟨fun i => ([4, 0, 6, 2] : List ℕ).getD (nx 4 0 i) 0, fun i => ([5, 1, 7, 3, 9] : List ℕ).getD (nx 5 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 4 0 (by norm_num) ?_ i, lasso _ 5 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
          · intro k hk
            interval_cases k
            · exact (hM 4 (by norm_num)).1 _ (by decide)
            · exact h0
            · exact (hM 6 (by norm_num)).1 _ (by decide)
            · exact (hM 2 (by norm_num)).1 _ (by decide)
          · intro k hk
            interval_cases k
            · exact (hM 5 (by norm_num)).1 _ (by decide)
            · exact (hM 1 (by norm_num)).1 _ (by decide)
            · exact (hM 7 (by norm_num)).1 _ (by decide)
            · exact h3
            · exact (hM 9 (by norm_num)).1 _ (by decide)
          · beta_reduce
            have hp := nx_lt 4 0 (by norm_num) i
            have hq := nx_lt 5 1 (by norm_num) j
            generalize nx 4 0 i = x at hp ⊢
            generalize nx 5 1 j = y at hq ⊢
            interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 0, 7, 3] : List ℕ).getD (nx 4 0 i) 0, fun i => ([5, 1, 2, 9] : List ℕ).getD (nx 4 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 4 0 (by norm_num) ?_ i, lasso _ 4 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact h0
          · exact (hM 7 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact h2
          · exact (hM 9 (by norm_num)).1 _ (by decide)
        · beta_reduce
          have hp := nx_lt 4 0 (by norm_num) i
          have hq := nx_lt 4 1 (by norm_num) j
          generalize nx 4 0 i = x at hp ⊢
          generalize nx 4 1 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · refine ⟨fun i => ([4, 0, 8] : List ℕ).getD (nx 3 1 i) 0, fun i => ([5, 1, 2, 9] : List ℕ).getD (nx 4 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 1 (by norm_num) ?_ i, lasso _ 4 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
        · intro k hk
          interval_cases k
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact h0
          · exact (hM 8 (by norm_num)).1 _ (by decide)
        · intro k hk
          interval_cases k
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact h2
          · exact (hM 9 (by norm_num)).1 _ (by decide)
        · beta_reduce
          have hp := nx_lt 3 1 (by norm_num) i
          have hq := nx_lt 4 1 (by norm_num) j
          generalize nx 3 1 i = x at hp ⊢
          generalize nx 4 1 j = y at hq ⊢
          interval_cases x <;> interval_cases y <;> decide
      · obtain ⟨w8, h8, hn8, hl8, he8⟩ := extra M 8 (by decide) (hM 8 (by norm_num)).1 (hM 8 (by norm_num)).2.1 (hM 8 (by norm_num)).2.2
        rcases opts8 w8 hl8 hn8 he8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · refine ⟨fun i => ([4, 0, 9] : List ℕ).getD (nx 3 1 i) 0, fun i => ([5, 1, 2, 3, 8] : List ℕ).getD (nx 5 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 1 (by norm_num) ?_ i, lasso _ 5 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
          · intro k hk
            interval_cases k
            · exact (hM 4 (by norm_num)).1 _ (by decide)
            · exact h0
            · exact (hM 9 (by norm_num)).1 _ (by decide)
          · intro k hk
            interval_cases k
            · exact (hM 5 (by norm_num)).1 _ (by decide)
            · exact (hM 1 (by norm_num)).1 _ (by decide)
            · exact (hM 2 (by norm_num)).1 _ (by decide)
            · exact (hM 3 (by norm_num)).1 _ (by decide)
            · exact h8
          · beta_reduce
            have hp := nx_lt 3 1 (by norm_num) i
            have hq := nx_lt 5 1 (by norm_num) j
            generalize nx 3 1 i = x at hp ⊢
            generalize nx 5 1 j = y at hq ⊢
            interval_cases x <;> interval_cases y <;> decide
        · refine ⟨fun i => ([4, 0, 1, 7, 3] : List ℕ).getD (nx 5 0 i) 0, fun i => ([5, 6, 2, 9, 8] : List ℕ).getD (nx 5 2 i) 0, rfl, rfl, fun i => ⟨lasso _ 5 0 (by norm_num) ?_ i, lasso _ 5 2 (by norm_num) ?_ i⟩, fun i j => ?_⟩
          · intro k hk
            interval_cases k
            · exact (hM 4 (by norm_num)).1 _ (by decide)
            · exact (hM 0 (by norm_num)).1 _ (by decide)
            · exact (hM 1 (by norm_num)).1 _ (by decide)
            · exact (hM 7 (by norm_num)).1 _ (by decide)
            · exact (hM 3 (by norm_num)).1 _ (by decide)
          · intro k hk
            interval_cases k
            · exact (hM 5 (by norm_num)).1 _ (by decide)
            · exact (hM 6 (by norm_num)).1 _ (by decide)
            · exact h2
            · exact h9
            · exact h8
          · beta_reduce
            have hp := nx_lt 5 0 (by norm_num) i
            have hq := nx_lt 5 2 (by norm_num) j
            generalize nx 5 0 i = x at hp ⊢
            generalize nx 5 2 j = y at hq ⊢
            interval_cases x <;> interval_cases y <;> decide
        · refine ⟨fun i => ([4, 0, 9] : List ℕ).getD (nx 3 1 i) 0, fun i => ([5, 1, 2, 3, 8] : List ℕ).getD (nx 5 3 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 1 (by norm_num) ?_ i, lasso _ 5 3 (by norm_num) ?_ i⟩, fun i j => ?_⟩
          · intro k hk
            interval_cases k
            · exact (hM 4 (by norm_num)).1 _ (by decide)
            · exact h0
            · exact (hM 9 (by norm_num)).1 _ (by decide)
          · intro k hk
            interval_cases k
            · exact (hM 5 (by norm_num)).1 _ (by decide)
            · exact (hM 1 (by norm_num)).1 _ (by decide)
            · exact (hM 2 (by norm_num)).1 _ (by decide)
            · exact (hM 3 (by norm_num)).1 _ (by decide)
            · exact h8
          · beta_reduce
            have hp := nx_lt 3 1 (by norm_num) i
            have hq := nx_lt 5 3 (by norm_num) j
            generalize nx 3 1 i = x at hp ⊢
            generalize nx 5 3 j = y at hq ⊢
            interval_cases x <;> interval_cases y <;> decide
        · refine ⟨fun i => ([4, 0, 1, 7, 3] : List ℕ).getD (nx 5 0 i) 0, fun i => ([5, 6, 2, 9, 8] : List ℕ).getD (nx 5 0 i) 0, rfl, rfl, fun i => ⟨lasso _ 5 0 (by norm_num) ?_ i, lasso _ 5 0 (by norm_num) ?_ i⟩, fun i j => ?_⟩
          · intro k hk
            interval_cases k
            · exact (hM 4 (by norm_num)).1 _ (by decide)
            · exact (hM 0 (by norm_num)).1 _ (by decide)
            · exact (hM 1 (by norm_num)).1 _ (by decide)
            · exact (hM 7 (by norm_num)).1 _ (by decide)
            · exact (hM 3 (by norm_num)).1 _ (by decide)
          · intro k hk
            interval_cases k
            · exact (hM 5 (by norm_num)).1 _ (by decide)
            · exact (hM 6 (by norm_num)).1 _ (by decide)
            · exact h2
            · exact h9
            · exact h8
          · beta_reduce
            have hp := nx_lt 5 0 (by norm_num) i
            have hq := nx_lt 5 0 (by norm_num) j
            generalize nx 5 0 i = x at hp ⊢
            generalize nx 5 0 j = y at hq ⊢
            interval_cases x <;> interval_cases y <;> decide
        · refine ⟨fun i => ([4, 0, 1, 7, 3] : List ℕ).getD (nx 5 0 i) 0, fun i => ([5, 6, 2, 9, 8] : List ℕ).getD (nx 5 1 i) 0, rfl, rfl, fun i => ⟨lasso _ 5 0 (by norm_num) ?_ i, lasso _ 5 1 (by norm_num) ?_ i⟩, fun i j => ?_⟩
          · intro k hk
            interval_cases k
            · exact (hM 4 (by norm_num)).1 _ (by decide)
            · exact (hM 0 (by norm_num)).1 _ (by decide)
            · exact (hM 1 (by norm_num)).1 _ (by decide)
            · exact (hM 7 (by norm_num)).1 _ (by decide)
            · exact (hM 3 (by norm_num)).1 _ (by decide)
          · intro k hk
            interval_cases k
            · exact (hM 5 (by norm_num)).1 _ (by decide)
            · exact (hM 6 (by norm_num)).1 _ (by decide)
            · exact h2
            · exact h9
            · exact h8
          · beta_reduce
            have hp := nx_lt 5 0 (by norm_num) i
            have hq := nx_lt 5 1 (by norm_num) j
            generalize nx 5 0 i = x at hp ⊢
            generalize nx 5 1 j = y at hq ⊢
            interval_cases x <;> interval_cases y <;> decide
        · refine ⟨fun i => ([4, 0, 9] : List ℕ).getD (nx 3 1 i) 0, fun i => ([5, 1, 2, 3, 8, 7] : List ℕ).getD (nx 6 2 i) 0, rfl, rfl, fun i => ⟨lasso _ 3 1 (by norm_num) ?_ i, lasso _ 6 2 (by norm_num) ?_ i⟩, fun i j => ?_⟩
          · intro k hk
            interval_cases k
            · exact (hM 4 (by norm_num)).1 _ (by decide)
            · exact h0
            · exact (hM 9 (by norm_num)).1 _ (by decide)
          · intro k hk
            interval_cases k
            · exact (hM 5 (by norm_num)).1 _ (by decide)
            · exact (hM 1 (by norm_num)).1 _ (by decide)
            · exact (hM 2 (by norm_num)).1 _ (by decide)
            · exact (hM 3 (by norm_num)).1 _ (by decide)
            · exact h8
            · exact (hM 7 (by norm_num)).1 _ (by decide)
          · beta_reduce
            have hp := nx_lt 3 1 (by norm_num) i
            have hq := nx_lt 6 2 (by norm_num) j
            generalize nx 3 1 i = x at hp ⊢
            generalize nx 6 2 j = y at hq ⊢
            interval_cases x <;> interval_cases y <;> decide
        · refine ⟨fun i => ([4, 0, 1, 7, 3] : List ℕ).getD (nx 5 0 i) 0, fun i => ([5, 6, 2, 9, 8] : List ℕ).getD (nx 5 3 i) 0, rfl, rfl, fun i => ⟨lasso _ 5 0 (by norm_num) ?_ i, lasso _ 5 3 (by norm_num) ?_ i⟩, fun i j => ?_⟩
          · intro k hk
            interval_cases k
            · exact (hM 4 (by norm_num)).1 _ (by decide)
            · exact (hM 0 (by norm_num)).1 _ (by decide)
            · exact (hM 1 (by norm_num)).1 _ (by decide)
            · exact (hM 7 (by norm_num)).1 _ (by decide)
            · exact (hM 3 (by norm_num)).1 _ (by decide)
          · intro k hk
            interval_cases k
            · exact (hM 5 (by norm_num)).1 _ (by decide)
            · exact (hM 6 (by norm_num)).1 _ (by decide)
            · exact h2
            · exact h9
            · exact h8
          · beta_reduce
            have hp := nx_lt 5 0 (by norm_num) i
            have hq := nx_lt 5 3 (by norm_num) j
            generalize nx 5 0 i = x at hp ⊢
            generalize nx 5 3 j = y at hq ⊢
            interval_cases x <;> interval_cases y <;> decide
