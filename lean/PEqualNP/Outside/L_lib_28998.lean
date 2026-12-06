import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28998

theorem extra (L Nv : List ℕ) (hN : ∀ w ∈ Nv, w ∈ L) (hc : 3 ≤ L.toFinset.card)
    (hnd : Nv.toFinset.card ≤ 2) : ∃ w ∈ L, w ∉ Nv := by
  by_contra hcon
  push_neg at hcon
  have hsub : L.toFinset ⊆ Nv.toFinset := by
    intro x hx
    rw [List.mem_toFinset] at hx ⊢
    exact hcon x hx
  have := Finset.card_le_card hsub
  omega

theorem walk (M : List (List ℕ)) (A : ℕ → Prop) (s : ℕ) (hs : A s)
    (hA : ∀ v, A v → ∃ w, A w ∧ w ∈ M.getD v []) :
    ∃ p : ℕ → ℕ, p 0 = s ∧ (∀ i, A (p i)) ∧ ∀ i, p (i + 1) ∈ M.getD (p i) [] := by
  classical
  choose! f hfA hfM using hA
  have hall : ∀ i, A (f^[i] s) := by
    intro i
    induction i with
    | zero => exact hs
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact hfA _ ih
  refine ⟨fun i => f^[i] s, rfl, hall, ?_⟩
  intro i
  show f^[i + 1] s ∈ M.getD (f^[i] s) []
  rw [Function.iterate_succ_apply']
  exact hfM _ (hall i)

theorem fin (M : List (List ℕ)) (LA LB : List ℕ) (sA sB : ℕ) (hsA : sA ∈ LA) (hsB : sB ∈ LB)
    (hdis : ∀ x ∈ LA, x ∉ LB)
    (hA : ∀ v ∈ LA, ∃ w ∈ LA, w ∈ M.getD v [])
    (hB : ∀ v ∈ LB, ∃ w ∈ LB, w ∈ M.getD v []) :
    ∃ p q : ℕ → ℕ, p 0 = sA ∧ q 0 = sB ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨p, hp0, hpA, hpM⟩ := walk M (fun v => v ∈ LA) sA hsA
    (fun v hv => by obtain ⟨w, hw, hm⟩ := hA v hv; exact ⟨w, hw, hm⟩)
  obtain ⟨q, hq0, hqB, hqM⟩ := walk M (fun v => v ∈ LB) sB hsB
    (fun v hv => by obtain ⟨w, hw, hm⟩ := hB v hv; exact ⟨w, hw, hm⟩)
  refine ⟨p, q, hp0, hq0, fun i => ⟨hpM i, hqM i⟩, ?_⟩
  intro i j h
  exact hdis _ (hpA i) (h ▸ hqB j)

theorem fin3 (M : List (List ℕ)) (El : List (ℕ × ℕ)) (hE : ∀ p ∈ El, p.2 ∈ M.getD p.1 [])
    (hNM : ∀ v : ℕ, v < 10 → ∀ w ∈ ([[2, 7], [3, 8], [1, 3, 7], [4, 5], [5, 6], [0, 9], [0, 5], [1, 3], [3, 4], [0, 1]] : List (List ℕ)).getD v [], w ∈ M.getD v [])
    (LA LB : List ℕ) (hltA : ∀ v ∈ LA, v < 10) (hltB : ∀ v ∈ LB, v < 10)
    (hsA : 2 ∈ LA) (hsB : 6 ∈ LB) (hdis : ∀ x ∈ LA, x ∉ LB)
    (hA : ∀ v ∈ LA, ∃ w ∈ LA, w ∈ ([[2, 7], [3, 8], [1, 3, 7], [4, 5], [5, 6], [0, 9], [0, 5], [1, 3], [3, 4], [0, 1]] : List (List ℕ)).getD v [] ∨ (v, w) ∈ El)
    (hB : ∀ v ∈ LB, ∃ w ∈ LB, w ∈ ([[2, 7], [3, 8], [1, 3, 7], [4, 5], [5, 6], [0, 9], [0, 5], [1, 3], [3, 4], [0, 1]] : List (List ℕ)).getD v [] ∨ (v, w) ∈ El) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  refine PEqualNP.Outside.L_lib_28998.fin M LA LB 2 6 hsA hsB hdis ?_ ?_
  · intro v hv
    obtain ⟨w, hw, h | h⟩ := hA v hv
    · exact ⟨w, hw, hNM v (hltA v hv) w h⟩
    · exact ⟨w, hw, hE _ h⟩
  · intro v hv
    obtain ⟨w, hw, h | h⟩ := hB v hv
    · exact ⟨w, hw, hNM v (hltB v hv) w h⟩
    · exact ⟨w, hw, hE _ h⟩

set_option maxHeartbeats 4000000 in
theorem part1 (M : List (List ℕ)) (hM : ∀ v : ℕ, v < 10 → (∀ w ∈ ([[2, 7], [3, 8], [1, 3, 7], [4, 5], [5, 6], [0, 9], [0, 5], [1, 3], [3, 4], [0, 1]] : List (List ℕ)).getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) (e0 : ℕ) (h0 : e0 ∈ M.getD 0 []) (c0 : e0 = 1 ∨ e0 = 3 ∨ e0 = 4 ∨ e0 = 5 ∨ e0 = 6 ∨ e0 = 8 ∨ e0 = 9) (e1 : ℕ) (h1 : e1 ∈ M.getD 1 []) (c1 : e1 = 0 ∨ e1 = 2 ∨ e1 = 4 ∨ e1 = 5 ∨ e1 = 6 ∨ e1 = 7 ∨ e1 = 9) (e3 : ℕ) (h3 : e3 ∈ M.getD 3 []) (c3 : e3 = 0 ∨ e3 = 1 ∨ e3 = 2 ∨ e3 = 6 ∨ e3 = 7 ∨ e3 = 8 ∨ e3 = 9) (e4 : ℕ) (h4 : e4 ∈ M.getD 4 []) (c4 : e4 = 0 ∨ e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 7 ∨ e4 = 8 ∨ e4 = 9) (e5 : ℕ) (h5 : e5 ∈ M.getD 5 []) (c5 : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6 ∨ e5 = 7 ∨ e5 = 8) (e6 : ℕ) (h6 : e6 ∈ M.getD 6 []) (c6 : e6 = 1 ∨ e6 = 2 ∨ e6 = 3 ∨ e6 = 4 ∨ e6 = 7 ∨ e6 = 8 ∨ e6 = 9) (e7 : ℕ) (h7 : e7 ∈ M.getD 7 []) (c7 : e7 = 0 ∨ e7 = 2 ∨ e7 = 4 ∨ e7 = 5 ∨ e7 = 6 ∨ e7 = 8 ∨ e7 = 9) (e8 : ℕ) (h8 : e8 ∈ M.getD 8 []) (c8 : e8 = 0 ∨ e8 = 1 ∨ e8 = 2 ∨ e8 = 5 ∨ e8 = 6 ∨ e8 = 7 ∨ e8 = 9) (e9 : ℕ) (h9 : e9 ∈ M.getD 9 []) (c9 : e9 = 2 ∨ e9 = 3 ∨ e9 = 4 ∨ e9 = 5 ∨ e9 = 6 ∨ e9 = 7 ∨ e9 = 8) (ce : e0 = 1) : ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  have fin3 := PEqualNP.Outside.L_lib_28998.fin3
  have hNM : ∀ v : ℕ, v < 10 → ∀ w ∈ ([[2, 7], [3, 8], [1, 3, 7], [4, 5], [5, 6], [0, 9], [0, 5], [1, 3], [3, 4], [0, 1]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  subst ce
  rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 1->0
    rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- 3->0
      exact fin3 M [(0, 1), (1, 0), (3, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7] [1, 4, 5, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->1
      rcases c4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- 4->0
        rcases c5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · -- 5->1
          rcases c6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · -- 6->1
            exact fin3 M [(0, 1), (1, 0), (3, 1), (4, 0), (5, 1), (6, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 2, 3, 5, 7, 9] [1, 4, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->2
            rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · -- 7->0
              exact fin3 M [(0, 1), (1, 0), (3, 1), (4, 0), (5, 1), (6, 2), (7, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 7, 8, 9] [1, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->2
              exact fin3 M [(0, 1), (1, 0), (3, 1), (4, 0), (5, 1), (6, 2), (7, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 7, 8, 9] [1, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->4
              exact fin3 M [(0, 1), (1, 0), (3, 1), (4, 0), (5, 1), (6, 2), (7, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 7, 8, 9] [1, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->5
              exact fin3 M [(0, 1), (1, 0), (3, 1), (4, 0), (5, 1), (6, 2), (7, 5)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [1, 2, 3, 8, 9] [0, 4, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->6
              exact fin3 M [(0, 1), (1, 0), (3, 1), (4, 0), (5, 1), (6, 2), (7, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [1, 2, 3, 4, 5, 8, 9] [0, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->8
              exact fin3 M [(0, 1), (1, 0), (3, 1), (4, 0), (5, 1), (6, 2), (7, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 7, 8, 9] [1, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->9
              exact fin3 M [(0, 1), (1, 0), (3, 1), (4, 0), (5, 1), (6, 2), (7, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 7, 8, 9] [1, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->3
            exact fin3 M [(0, 1), (1, 0), (3, 1), (4, 0), (5, 1), (6, 3)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 1, 2, 5, 7, 9] [3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->4
            exact fin3 M [(0, 1), (1, 0), (3, 1), (4, 0), (5, 1), (6, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 1, 2, 3, 5, 7, 8, 9] [4, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->7
            exact fin3 M [(0, 1), (1, 0), (3, 1), (4, 0), (5, 1), (6, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 1, 2, 5, 9] [3, 4, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->8
            exact fin3 M [(0, 1), (1, 0), (3, 1), (4, 0), (5, 1), (6, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 1, 2, 3, 5, 7, 9] [4, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->9
            exact fin3 M [(0, 1), (1, 0), (3, 1), (4, 0), (5, 1), (6, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 2, 3, 5, 7] [1, 4, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->2
          exact fin3 M [(0, 1), (1, 0), (3, 1), (4, 0), (5, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [2, 3, 4, 5, 7, 8] [0, 1, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->3
          exact fin3 M [(0, 1), (1, 0), (3, 1), (4, 0), (5, 3)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 4, 7, 8, 9] [3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->4
          exact fin3 M [(0, 1), (1, 0), (3, 1), (4, 0), (5, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 7, 8, 9] [4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->6
          exact fin3 M [(0, 1), (1, 0), (3, 1), (4, 0), (5, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 4, 7, 8, 9] [5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->7
          exact fin3 M [(0, 1), (1, 0), (3, 1), (4, 0), (5, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 4, 8, 9] [3, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->8
          exact fin3 M [(0, 1), (1, 0), (3, 1), (4, 0), (5, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 7, 9] [4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->1
        exact fin3 M [(0, 1), (1, 0), (3, 1), (4, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 8, 9] [0, 3, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->2
        exact fin3 M [(0, 1), (1, 0), (3, 1), (4, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 8, 9] [0, 3, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->3
        exact fin3 M [(0, 1), (1, 0), (3, 1), (4, 3)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [2, 3, 4, 7, 8] [0, 1, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->7
        exact fin3 M [(0, 1), (1, 0), (3, 1), (4, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [2, 3, 4, 7, 8] [0, 1, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->8
        exact fin3 M [(0, 1), (1, 0), (3, 1), (4, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 8, 9] [0, 3, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->9
        exact fin3 M [(0, 1), (1, 0), (3, 1), (4, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 8, 9] [0, 3, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->2
      exact fin3 M [(0, 1), (1, 0), (3, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7] [1, 4, 5, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->6
      exact fin3 M [(0, 1), (1, 0), (3, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 4, 5, 8, 9] [0, 3, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->7
      exact fin3 M [(0, 1), (1, 0), (3, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7] [1, 4, 5, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->8
      exact fin3 M [(0, 1), (1, 0), (3, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [2, 3, 7, 8] [0, 1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->9
      rcases c4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- 4->0
        rcases c5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · -- 5->1
          exact fin3 M [(0, 1), (1, 0), (3, 9), (4, 0), (5, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 2, 3, 7, 9] [1, 4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->2
          exact fin3 M [(0, 1), (1, 0), (3, 9), (4, 0), (5, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [1, 2, 4, 5, 8] [0, 3, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->3
          exact fin3 M [(0, 1), (1, 0), (3, 9), (4, 0), (5, 3)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 4, 7, 8, 9] [3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->4
          exact fin3 M [(0, 1), (1, 0), (3, 9), (4, 0), (5, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 7, 8, 9] [4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->6
          exact fin3 M [(0, 1), (1, 0), (3, 9), (4, 0), (5, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 4, 7, 8, 9] [5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->7
          exact fin3 M [(0, 1), (1, 0), (3, 9), (4, 0), (5, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 4, 8, 9] [3, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->8
          exact fin3 M [(0, 1), (1, 0), (3, 9), (4, 0), (5, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 7, 9] [4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->1
        exact fin3 M [(0, 1), (1, 0), (3, 9), (4, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 8, 9] [0, 3, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->2
        exact fin3 M [(0, 1), (1, 0), (3, 9), (4, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 8, 9] [0, 3, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->3
        exact fin3 M [(0, 1), (1, 0), (3, 9), (4, 3)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [2, 3, 4, 7, 8] [0, 1, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->7
        exact fin3 M [(0, 1), (1, 0), (3, 9), (4, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [2, 3, 4, 7, 8] [0, 1, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->8
        exact fin3 M [(0, 1), (1, 0), (3, 9), (4, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 8, 9] [0, 3, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->9
        exact fin3 M [(0, 1), (1, 0), (3, 9), (4, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 8, 9] [0, 3, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->2
    exact fin3 M [(0, 1), (1, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, by simp⟩) hNM [1, 2, 5, 9] [0, 3, 4, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->4
    rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- 3->0
      exact fin3 M [(0, 1), (1, 4), (3, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->1
      rcases c4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- 4->0
        rcases c5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · -- 5->1
          rcases c6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · -- 6->1
            exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 0), (5, 1), (6, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 2, 3, 5, 7, 8, 9] [1, 4, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->2
            rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · -- 7->0
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 0), (5, 1), (6, 2), (7, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 7, 8, 9] [1, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->2
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 0), (5, 1), (6, 2), (7, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 7, 8, 9] [1, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->4
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 0), (5, 1), (6, 2), (7, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 7, 8, 9] [1, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->5
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 0), (5, 1), (6, 2), (7, 5)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [1, 2, 3, 8, 9] [0, 4, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->6
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 0), (5, 1), (6, 2), (7, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [1, 2, 3, 4, 5, 8, 9] [0, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->8
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 0), (5, 1), (6, 2), (7, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 7, 8, 9] [1, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->9
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 0), (5, 1), (6, 2), (7, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 7, 8, 9] [1, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->3
            rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · -- 7->0
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 0), (5, 1), (6, 3), (7, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 5, 7, 8, 9] [1, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->2
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 0), (5, 1), (6, 3), (7, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 5, 7, 8, 9] [1, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->4
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 0), (5, 1), (6, 3), (7, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 5, 7, 8, 9] [1, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->5
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 0), (5, 1), (6, 3), (7, 5)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 5, 7, 8, 9] [1, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->6
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 0), (5, 1), (6, 3), (7, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [1, 2, 3, 4, 5, 8, 9] [0, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->8
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 0), (5, 1), (6, 3), (7, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 5, 7, 8, 9] [1, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->9
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 0), (5, 1), (6, 3), (7, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 5, 7, 8, 9] [1, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->4
            exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 0), (5, 1), (6, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 1, 2, 3, 5, 7, 8, 9] [4, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->7
            exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 0), (5, 1), (6, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 2, 3, 5, 8, 9] [1, 4, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->8
            exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 0), (5, 1), (6, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 1, 2, 3, 5, 7, 9] [4, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->9
            exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 0), (5, 1), (6, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 2, 3, 5, 7, 8] [1, 4, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->2
          exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 0), (5, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [2, 3, 5, 7, 8] [0, 1, 4, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->3
          exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 0), (5, 3)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 4, 7, 8, 9] [3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->4
          exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 0), (5, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 7, 8, 9] [4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->6
          exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 0), (5, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 4, 7, 8, 9] [5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->7
          exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 0), (5, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 4, 8, 9] [3, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->8
          exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 0), (5, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 7, 9] [4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->1
        exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 8, 9] [0, 3, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->2
        exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 8, 9] [0, 3, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->3
        rcases c5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · -- 5->1
          rcases c6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · -- 6->1
            exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 3), (5, 1), (6, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 2, 3, 5, 7, 8, 9] [1, 4, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->2
            rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · -- 7->0
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 3), (5, 1), (6, 2), (7, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 7, 9] [1, 3, 4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->2
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 3), (5, 1), (6, 2), (7, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 7, 9] [1, 3, 4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->4
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 3), (5, 1), (6, 2), (7, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [1, 2, 3, 5, 8, 9] [0, 4, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->5
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 3), (5, 1), (6, 2), (7, 5)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [1, 2, 3, 4, 8, 9] [0, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->6
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 3), (5, 1), (6, 2), (7, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [1, 2, 3, 4, 5, 8, 9] [0, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->8
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 3), (5, 1), (6, 2), (7, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [1, 2, 3, 5, 9] [0, 4, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->9
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 3), (5, 1), (6, 2), (7, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 7, 9] [1, 3, 4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->3
            rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · -- 7->0
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 3), (5, 1), (6, 3), (7, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 5, 7, 8, 9] [1, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->2
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 3), (5, 1), (6, 3), (7, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 5, 7, 8, 9] [1, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->4
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 3), (5, 1), (6, 3), (7, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 5, 7, 8, 9] [1, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->5
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 3), (5, 1), (6, 3), (7, 5)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 5, 7, 8, 9] [1, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->6
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 3), (5, 1), (6, 3), (7, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [1, 2, 3, 4, 5, 8, 9] [0, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->8
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 3), (5, 1), (6, 3), (7, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 5, 7, 8, 9] [1, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->9
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 3), (5, 1), (6, 3), (7, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 5, 7, 8, 9] [1, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->4
            exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 3), (5, 1), (6, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 1, 2, 3, 5, 7, 8, 9] [4, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->7
            exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 3), (5, 1), (6, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 2, 3, 5, 8, 9] [1, 4, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->8
            exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 3), (5, 1), (6, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 1, 2, 3, 5, 7, 9] [4, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->9
            exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 3), (5, 1), (6, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 2, 3, 5, 7, 8] [1, 4, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->2
          exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 3), (5, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [2, 3, 5, 7, 8] [0, 1, 4, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->3
          exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 3), (5, 3)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [2, 3, 5, 7, 8] [0, 1, 4, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->4
          exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 3), (5, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 7, 8, 9] [4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->6
          exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 3), (5, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 4, 7, 8, 9] [5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->7
          exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 3), (5, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [2, 3, 5, 7, 8] [0, 1, 4, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->8
          exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 3), (5, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 7, 9] [4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->7
        rcases c5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · -- 5->1
          rcases c6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · -- 6->1
            exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 7), (5, 1), (6, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 2, 3, 5, 7, 8, 9] [1, 4, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->2
            rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · -- 7->0
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 7), (5, 1), (6, 2), (7, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 7, 8, 9] [1, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->2
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 7), (5, 1), (6, 2), (7, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 7, 8, 9] [1, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->4
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 7), (5, 1), (6, 2), (7, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 7, 8, 9] [1, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->5
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 7), (5, 1), (6, 2), (7, 5)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [1, 2, 3, 8, 9] [0, 4, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->6
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 7), (5, 1), (6, 2), (7, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [1, 2, 3, 4, 5, 8, 9] [0, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->8
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 7), (5, 1), (6, 2), (7, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 7, 8, 9] [1, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->9
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 7), (5, 1), (6, 2), (7, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 7, 8, 9] [1, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->3
            rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · -- 7->0
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 7), (5, 1), (6, 3), (7, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 5, 7, 8, 9] [1, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->2
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 7), (5, 1), (6, 3), (7, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 5, 7, 8, 9] [1, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->4
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 7), (5, 1), (6, 3), (7, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 5, 7, 8, 9] [1, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->5
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 7), (5, 1), (6, 3), (7, 5)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 5, 7, 8, 9] [1, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->6
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 7), (5, 1), (6, 3), (7, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [1, 2, 3, 4, 5, 8, 9] [0, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->8
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 7), (5, 1), (6, 3), (7, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 5, 7, 8, 9] [1, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->9
              exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 7), (5, 1), (6, 3), (7, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 5, 7, 8, 9] [1, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->4
            exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 7), (5, 1), (6, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 1, 2, 3, 5, 7, 8, 9] [4, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->7
            exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 7), (5, 1), (6, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 2, 3, 5, 8, 9] [1, 4, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->8
            exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 7), (5, 1), (6, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 1, 2, 3, 5, 7, 9] [4, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->9
            exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 7), (5, 1), (6, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 2, 3, 5, 7, 8] [1, 4, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->2
          exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 7), (5, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [2, 3, 5, 7, 8] [0, 1, 4, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->3
          exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 7), (5, 3)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 4, 7, 8, 9] [3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->4
          exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 7), (5, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 7, 8, 9] [4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->6
          exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 7), (5, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 4, 7, 8, 9] [5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->7
          exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 7), (5, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [2, 3, 5, 7, 8] [0, 1, 4, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->8
          exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 7), (5, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 7, 9] [4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->8
        exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 8, 9] [0, 3, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->9
        exact fin3 M [(0, 1), (1, 4), (3, 1), (4, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 8, 9] [0, 3, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->2
      exact fin3 M [(0, 1), (1, 4), (3, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->6
      exact fin3 M [(0, 1), (1, 4), (3, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 4, 5, 8, 9] [0, 3, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->7
      exact fin3 M [(0, 1), (1, 4), (3, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->8
      exact fin3 M [(0, 1), (1, 4), (3, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->9
      rcases c4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- 4->0
        rcases c5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · -- 5->1
          exact fin3 M [(0, 1), (1, 4), (3, 9), (4, 0), (5, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 2, 3, 7, 8, 9] [1, 4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->2
          exact fin3 M [(0, 1), (1, 4), (3, 9), (4, 0), (5, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [1, 2, 4, 5, 8] [0, 3, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->3
          exact fin3 M [(0, 1), (1, 4), (3, 9), (4, 0), (5, 3)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 4, 7, 8, 9] [3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->4
          exact fin3 M [(0, 1), (1, 4), (3, 9), (4, 0), (5, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 7, 8, 9] [4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->6
          exact fin3 M [(0, 1), (1, 4), (3, 9), (4, 0), (5, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 4, 7, 8, 9] [5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->7
          exact fin3 M [(0, 1), (1, 4), (3, 9), (4, 0), (5, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 4, 8, 9] [3, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->8
          exact fin3 M [(0, 1), (1, 4), (3, 9), (4, 0), (5, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 7, 9] [4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->1
        exact fin3 M [(0, 1), (1, 4), (3, 9), (4, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 8, 9] [0, 3, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->2
        exact fin3 M [(0, 1), (1, 4), (3, 9), (4, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 8, 9] [0, 3, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->3
        rcases c5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · -- 5->1
          exact fin3 M [(0, 1), (1, 4), (3, 9), (4, 3), (5, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 2, 3, 7, 8, 9] [1, 4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->2
          exact fin3 M [(0, 1), (1, 4), (3, 9), (4, 3), (5, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [1, 2, 4, 5, 8] [0, 3, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->3
          exact fin3 M [(0, 1), (1, 4), (3, 9), (4, 3), (5, 3)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [2, 3, 5, 7, 8] [0, 1, 4, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->4
          exact fin3 M [(0, 1), (1, 4), (3, 9), (4, 3), (5, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 7, 8, 9] [4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->6
          exact fin3 M [(0, 1), (1, 4), (3, 9), (4, 3), (5, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 4, 7, 8, 9] [5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->7
          exact fin3 M [(0, 1), (1, 4), (3, 9), (4, 3), (5, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 2, 3, 8, 9] [1, 4, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->8
          exact fin3 M [(0, 1), (1, 4), (3, 9), (4, 3), (5, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 7, 9] [4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->7
        rcases c5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · -- 5->1
          exact fin3 M [(0, 1), (1, 4), (3, 9), (4, 7), (5, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 2, 3, 7, 8, 9] [1, 4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->2
          exact fin3 M [(0, 1), (1, 4), (3, 9), (4, 7), (5, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [1, 2, 4, 5, 8] [0, 3, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->3
          exact fin3 M [(0, 1), (1, 4), (3, 9), (4, 7), (5, 3)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 4, 7, 8, 9] [3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->4
          exact fin3 M [(0, 1), (1, 4), (3, 9), (4, 7), (5, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 7, 8, 9] [4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->6
          exact fin3 M [(0, 1), (1, 4), (3, 9), (4, 7), (5, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 4, 7, 8, 9] [5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->7
          exact fin3 M [(0, 1), (1, 4), (3, 9), (4, 7), (5, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 2, 3, 8, 9] [1, 4, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->8
          exact fin3 M [(0, 1), (1, 4), (3, 9), (4, 7), (5, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 7, 9] [4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->8
        exact fin3 M [(0, 1), (1, 4), (3, 9), (4, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 8, 9] [0, 3, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->9
        exact fin3 M [(0, 1), (1, 4), (3, 9), (4, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 8, 9] [0, 3, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->5
    exact fin3 M [(0, 1), (1, 5)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, by simp⟩) hNM [1, 2, 5, 9] [0, 3, 4, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->6
    rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- 3->0
      exact fin3 M [(0, 1), (1, 6), (3, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->1
      rcases c4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- 4->0
        exact fin3 M [(0, 1), (1, 6), (3, 1), (4, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [0, 2, 3, 4, 7, 8] [1, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->1
        exact fin3 M [(0, 1), (1, 6), (3, 1), (4, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 8, 9] [0, 3, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->2
        exact fin3 M [(0, 1), (1, 6), (3, 1), (4, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [0, 2, 3, 4, 7, 8] [1, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->3
        exact fin3 M [(0, 1), (1, 6), (3, 1), (4, 3)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [0, 2, 3, 4, 7, 8] [1, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->7
        exact fin3 M [(0, 1), (1, 6), (3, 1), (4, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [0, 2, 3, 4, 7, 8] [1, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->8
        exact fin3 M [(0, 1), (1, 6), (3, 1), (4, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [0, 2, 3, 4, 7, 8] [1, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->9
        exact fin3 M [(0, 1), (1, 6), (3, 1), (4, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 8, 9] [0, 3, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->2
      exact fin3 M [(0, 1), (1, 6), (3, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->6
      exact fin3 M [(0, 1), (1, 6), (3, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 4, 5, 8, 9] [0, 3, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->7
      exact fin3 M [(0, 1), (1, 6), (3, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->8
      exact fin3 M [(0, 1), (1, 6), (3, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->9
      rcases c4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- 4->0
        exact fin3 M [(0, 1), (1, 6), (3, 9), (4, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [0, 2, 3, 4, 7, 8] [1, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->1
        exact fin3 M [(0, 1), (1, 6), (3, 9), (4, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 8, 9] [0, 3, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->2
        exact fin3 M [(0, 1), (1, 6), (3, 9), (4, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [0, 2, 3, 4, 7, 8] [1, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->3
        exact fin3 M [(0, 1), (1, 6), (3, 9), (4, 3)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [0, 2, 3, 4, 7, 8] [1, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->7
        exact fin3 M [(0, 1), (1, 6), (3, 9), (4, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [0, 2, 3, 4, 7, 8] [1, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->8
        exact fin3 M [(0, 1), (1, 6), (3, 9), (4, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [0, 2, 3, 4, 7, 8] [1, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->9
        exact fin3 M [(0, 1), (1, 6), (3, 9), (4, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 8, 9] [0, 3, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->7
    rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- 3->0
      exact fin3 M [(0, 1), (1, 7), (3, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7] [1, 4, 5, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->1
      rcases c4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- 4->0
        exact fin3 M [(0, 1), (1, 7), (3, 1), (4, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [0, 2, 3, 4, 8] [1, 5, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->1
        exact fin3 M [(0, 1), (1, 7), (3, 1), (4, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 8, 9] [0, 3, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->2
        exact fin3 M [(0, 1), (1, 7), (3, 1), (4, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [0, 2, 3, 4, 8] [1, 5, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->3
        exact fin3 M [(0, 1), (1, 7), (3, 1), (4, 3)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [0, 2, 3, 4, 8] [1, 5, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->7
        rcases c5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · -- 5->1
          rcases c6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · -- 6->1
            exact fin3 M [(0, 1), (1, 7), (3, 1), (4, 7), (5, 1), (6, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 2, 3, 4, 5, 8, 9] [1, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->2
            rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · -- 7->0
              exact fin3 M [(0, 1), (1, 7), (3, 1), (4, 7), (5, 1), (6, 2), (7, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 7, 8, 9] [1, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->2
              exact fin3 M [(0, 1), (1, 7), (3, 1), (4, 7), (5, 1), (6, 2), (7, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 7, 8, 9] [1, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->4
              exact fin3 M [(0, 1), (1, 7), (3, 1), (4, 7), (5, 1), (6, 2), (7, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 7, 8, 9] [1, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->5
              exact fin3 M [(0, 1), (1, 7), (3, 1), (4, 7), (5, 1), (6, 2), (7, 5)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [1, 2, 3, 8, 9] [0, 4, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->6
              exact fin3 M [(0, 1), (1, 7), (3, 1), (4, 7), (5, 1), (6, 2), (7, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [1, 2, 3, 4, 5, 8, 9] [0, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->8
              exact fin3 M [(0, 1), (1, 7), (3, 1), (4, 7), (5, 1), (6, 2), (7, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 7, 8, 9] [1, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->9
              exact fin3 M [(0, 1), (1, 7), (3, 1), (4, 7), (5, 1), (6, 2), (7, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 7, 8, 9] [1, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->3
            exact fin3 M [(0, 1), (1, 7), (3, 1), (4, 7), (5, 1), (6, 3)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 1, 2, 5, 7, 9] [3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->4
            exact fin3 M [(0, 1), (1, 7), (3, 1), (4, 7), (5, 1), (6, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 1, 2, 3, 5, 7, 8, 9] [4, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->7
            exact fin3 M [(0, 1), (1, 7), (3, 1), (4, 7), (5, 1), (6, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 2, 3, 4, 5, 8, 9] [1, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->8
            exact fin3 M [(0, 1), (1, 7), (3, 1), (4, 7), (5, 1), (6, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 1, 2, 3, 5, 7, 9] [4, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->9
            exact fin3 M [(0, 1), (1, 7), (3, 1), (4, 7), (5, 1), (6, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 2, 3, 4, 5, 8] [1, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->2
          exact fin3 M [(0, 1), (1, 7), (3, 1), (4, 7), (5, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [2, 3, 4, 5, 8] [0, 1, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->3
          exact fin3 M [(0, 1), (1, 7), (3, 1), (4, 7), (5, 3)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 4, 7, 8, 9] [3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->4
          exact fin3 M [(0, 1), (1, 7), (3, 1), (4, 7), (5, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 7, 8, 9] [4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->6
          exact fin3 M [(0, 1), (1, 7), (3, 1), (4, 7), (5, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 4, 7, 8, 9] [5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->7
          exact fin3 M [(0, 1), (1, 7), (3, 1), (4, 7), (5, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [2, 3, 5, 7] [0, 1, 4, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->8
          exact fin3 M [(0, 1), (1, 7), (3, 1), (4, 7), (5, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 7, 9] [4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->8
        exact fin3 M [(0, 1), (1, 7), (3, 1), (4, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [0, 2, 3, 4, 8] [1, 5, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->9
        exact fin3 M [(0, 1), (1, 7), (3, 1), (4, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 8, 9] [0, 3, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->2
      exact fin3 M [(0, 1), (1, 7), (3, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7] [1, 4, 5, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->6
      exact fin3 M [(0, 1), (1, 7), (3, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 4, 5, 8, 9] [0, 3, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->7
      exact fin3 M [(0, 1), (1, 7), (3, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7] [1, 4, 5, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->8
      exact fin3 M [(0, 1), (1, 7), (3, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 8] [1, 4, 5, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->9
      rcases c4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- 4->0
        exact fin3 M [(0, 1), (1, 7), (3, 9), (4, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [0, 2, 3, 4, 8] [1, 5, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->1
        exact fin3 M [(0, 1), (1, 7), (3, 9), (4, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 8, 9] [0, 3, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->2
        exact fin3 M [(0, 1), (1, 7), (3, 9), (4, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [0, 2, 3, 4, 8] [1, 5, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->3
        exact fin3 M [(0, 1), (1, 7), (3, 9), (4, 3)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [0, 2, 3, 4, 8] [1, 5, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->7
        rcases c5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · -- 5->1
          exact fin3 M [(0, 1), (1, 7), (3, 9), (4, 7), (5, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 2, 3, 7, 9] [1, 4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->2
          exact fin3 M [(0, 1), (1, 7), (3, 9), (4, 7), (5, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [1, 2, 4, 5, 8] [0, 3, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->3
          exact fin3 M [(0, 1), (1, 7), (3, 9), (4, 7), (5, 3)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 4, 7, 8, 9] [3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->4
          exact fin3 M [(0, 1), (1, 7), (3, 9), (4, 7), (5, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 7, 8, 9] [4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->6
          exact fin3 M [(0, 1), (1, 7), (3, 9), (4, 7), (5, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 4, 7, 8, 9] [5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->7
          exact fin3 M [(0, 1), (1, 7), (3, 9), (4, 7), (5, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 2, 3, 8, 9] [1, 4, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->8
          exact fin3 M [(0, 1), (1, 7), (3, 9), (4, 7), (5, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 7, 9] [4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->8
        exact fin3 M [(0, 1), (1, 7), (3, 9), (4, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [0, 2, 3, 4, 8] [1, 5, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->9
        exact fin3 M [(0, 1), (1, 7), (3, 9), (4, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 8, 9] [0, 3, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->9
    exact fin3 M [(0, 1), (1, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, by simp⟩) hNM [1, 2, 5, 9] [0, 3, 4, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 4000000 in
theorem part3 (M : List (List ℕ)) (hM : ∀ v : ℕ, v < 10 → (∀ w ∈ ([[2, 7], [3, 8], [1, 3, 7], [4, 5], [5, 6], [0, 9], [0, 5], [1, 3], [3, 4], [0, 1]] : List (List ℕ)).getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) (e0 : ℕ) (h0 : e0 ∈ M.getD 0 []) (c0 : e0 = 1 ∨ e0 = 3 ∨ e0 = 4 ∨ e0 = 5 ∨ e0 = 6 ∨ e0 = 8 ∨ e0 = 9) (e1 : ℕ) (h1 : e1 ∈ M.getD 1 []) (c1 : e1 = 0 ∨ e1 = 2 ∨ e1 = 4 ∨ e1 = 5 ∨ e1 = 6 ∨ e1 = 7 ∨ e1 = 9) (e3 : ℕ) (h3 : e3 ∈ M.getD 3 []) (c3 : e3 = 0 ∨ e3 = 1 ∨ e3 = 2 ∨ e3 = 6 ∨ e3 = 7 ∨ e3 = 8 ∨ e3 = 9) (e4 : ℕ) (h4 : e4 ∈ M.getD 4 []) (c4 : e4 = 0 ∨ e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 7 ∨ e4 = 8 ∨ e4 = 9) (e5 : ℕ) (h5 : e5 ∈ M.getD 5 []) (c5 : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6 ∨ e5 = 7 ∨ e5 = 8) (e6 : ℕ) (h6 : e6 ∈ M.getD 6 []) (c6 : e6 = 1 ∨ e6 = 2 ∨ e6 = 3 ∨ e6 = 4 ∨ e6 = 7 ∨ e6 = 8 ∨ e6 = 9) (e7 : ℕ) (h7 : e7 ∈ M.getD 7 []) (c7 : e7 = 0 ∨ e7 = 2 ∨ e7 = 4 ∨ e7 = 5 ∨ e7 = 6 ∨ e7 = 8 ∨ e7 = 9) (e8 : ℕ) (h8 : e8 ∈ M.getD 8 []) (c8 : e8 = 0 ∨ e8 = 1 ∨ e8 = 2 ∨ e8 = 5 ∨ e8 = 6 ∨ e8 = 7 ∨ e8 = 9) (e9 : ℕ) (h9 : e9 ∈ M.getD 9 []) (c9 : e9 = 2 ∨ e9 = 3 ∨ e9 = 4 ∨ e9 = 5 ∨ e9 = 6 ∨ e9 = 7 ∨ e9 = 8) (ce : e0 = 3) : ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  have fin3 := PEqualNP.Outside.L_lib_28998.fin3
  have hNM : ∀ v : ℕ, v < 10 → ∀ w ∈ ([[2, 7], [3, 8], [1, 3, 7], [4, 5], [5, 6], [0, 9], [0, 5], [1, 3], [3, 4], [0, 1]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  subst ce
  rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 1->0
    rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- 3->0
      exact fin3 M [(0, 3), (1, 0), (3, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7] [1, 4, 5, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->1
      rcases c4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- 4->0
        rcases c5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · -- 5->1
          rcases c6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · -- 6->1
            exact fin3 M [(0, 3), (1, 0), (3, 1), (4, 0), (5, 1), (6, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 2, 3, 5, 7, 9] [1, 4, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->2
            rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · -- 7->0
              exact fin3 M [(0, 3), (1, 0), (3, 1), (4, 0), (5, 1), (6, 2), (7, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 7, 8, 9] [1, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->2
              exact fin3 M [(0, 3), (1, 0), (3, 1), (4, 0), (5, 1), (6, 2), (7, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 7, 8, 9] [1, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->4
              exact fin3 M [(0, 3), (1, 0), (3, 1), (4, 0), (5, 1), (6, 2), (7, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 7, 8, 9] [1, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->5
              exact fin3 M [(0, 3), (1, 0), (3, 1), (4, 0), (5, 1), (6, 2), (7, 5)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [1, 2, 3, 8, 9] [0, 4, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->6
              exact fin3 M [(0, 3), (1, 0), (3, 1), (4, 0), (5, 1), (6, 2), (7, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [1, 2, 3, 4, 5, 8, 9] [0, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->8
              exact fin3 M [(0, 3), (1, 0), (3, 1), (4, 0), (5, 1), (6, 2), (7, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 7, 8, 9] [1, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->9
              exact fin3 M [(0, 3), (1, 0), (3, 1), (4, 0), (5, 1), (6, 2), (7, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 7, 8, 9] [1, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->3
            exact fin3 M [(0, 3), (1, 0), (3, 1), (4, 0), (5, 1), (6, 3)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 1, 2, 5, 7, 9] [3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->4
            exact fin3 M [(0, 3), (1, 0), (3, 1), (4, 0), (5, 1), (6, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 1, 2, 3, 5, 7, 8, 9] [4, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->7
            exact fin3 M [(0, 3), (1, 0), (3, 1), (4, 0), (5, 1), (6, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 1, 2, 5, 9] [3, 4, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->8
            exact fin3 M [(0, 3), (1, 0), (3, 1), (4, 0), (5, 1), (6, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 1, 2, 3, 5, 7, 9] [4, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->9
            exact fin3 M [(0, 3), (1, 0), (3, 1), (4, 0), (5, 1), (6, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 2, 3, 5, 7] [1, 4, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->2
          exact fin3 M [(0, 3), (1, 0), (3, 1), (4, 0), (5, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [2, 3, 4, 5, 8] [0, 1, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->3
          exact fin3 M [(0, 3), (1, 0), (3, 1), (4, 0), (5, 3)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 4, 7, 8, 9] [3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->4
          exact fin3 M [(0, 3), (1, 0), (3, 1), (4, 0), (5, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 7, 8, 9] [4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->6
          exact fin3 M [(0, 3), (1, 0), (3, 1), (4, 0), (5, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 4, 7, 8, 9] [5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->7
          exact fin3 M [(0, 3), (1, 0), (3, 1), (4, 0), (5, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 4, 8, 9] [3, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->8
          exact fin3 M [(0, 3), (1, 0), (3, 1), (4, 0), (5, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 7, 9] [4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->1
        exact fin3 M [(0, 3), (1, 0), (3, 1), (4, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 7, 8, 9] [0, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->2
        exact fin3 M [(0, 3), (1, 0), (3, 1), (4, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 7, 8, 9] [0, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->3
        exact fin3 M [(0, 3), (1, 0), (3, 1), (4, 3)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [2, 3, 4, 8] [0, 1, 5, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->7
        exact fin3 M [(0, 3), (1, 0), (3, 1), (4, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 7, 8, 9] [0, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->8
        exact fin3 M [(0, 3), (1, 0), (3, 1), (4, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 7, 8, 9] [0, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->9
        exact fin3 M [(0, 3), (1, 0), (3, 1), (4, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 7, 8, 9] [0, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->2
      exact fin3 M [(0, 3), (1, 0), (3, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7] [1, 4, 5, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->6
      exact fin3 M [(0, 3), (1, 0), (3, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 4, 5, 7, 8, 9] [0, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->7
      exact fin3 M [(0, 3), (1, 0), (3, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7] [1, 4, 5, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->8
      exact fin3 M [(0, 3), (1, 0), (3, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [2, 3, 8] [0, 1, 4, 5, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->9
      rcases c4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- 4->0
        rcases c5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · -- 5->1
          exact fin3 M [(0, 3), (1, 0), (3, 9), (4, 0), (5, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 2, 3, 7, 9] [1, 4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->2
          exact fin3 M [(0, 3), (1, 0), (3, 9), (4, 0), (5, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [1, 2, 4, 5, 7, 8] [0, 3, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->3
          exact fin3 M [(0, 3), (1, 0), (3, 9), (4, 0), (5, 3)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 4, 7, 8, 9] [3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->4
          exact fin3 M [(0, 3), (1, 0), (3, 9), (4, 0), (5, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 7, 8, 9] [4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->6
          exact fin3 M [(0, 3), (1, 0), (3, 9), (4, 0), (5, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 4, 7, 8, 9] [5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->7
          exact fin3 M [(0, 3), (1, 0), (3, 9), (4, 0), (5, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 4, 8, 9] [3, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->8
          exact fin3 M [(0, 3), (1, 0), (3, 9), (4, 0), (5, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 7, 9] [4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->1
        exact fin3 M [(0, 3), (1, 0), (3, 9), (4, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 7, 8, 9] [0, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->2
        exact fin3 M [(0, 3), (1, 0), (3, 9), (4, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 7, 8, 9] [0, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->3
        exact fin3 M [(0, 3), (1, 0), (3, 9), (4, 3)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [2, 3, 4, 8] [0, 1, 5, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->7
        exact fin3 M [(0, 3), (1, 0), (3, 9), (4, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 7, 8, 9] [0, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->8
        exact fin3 M [(0, 3), (1, 0), (3, 9), (4, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 7, 8, 9] [0, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->9
        exact fin3 M [(0, 3), (1, 0), (3, 9), (4, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 7, 8, 9] [0, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->2
    exact fin3 M [(0, 3), (1, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, by simp⟩) hNM [1, 2, 5, 7, 9] [0, 3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->4
    rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- 3->0
      exact fin3 M [(0, 3), (1, 4), (3, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->1
      rcases c4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- 4->0
        rcases c5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · -- 5->1
          rcases c6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · -- 6->1
            exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 0), (5, 1), (6, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 2, 3, 5, 7, 8, 9] [1, 4, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->2
            rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · -- 7->0
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 0), (5, 1), (6, 2), (7, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 7, 8, 9] [1, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->2
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 0), (5, 1), (6, 2), (7, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 7, 8, 9] [1, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->4
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 0), (5, 1), (6, 2), (7, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 7, 8, 9] [1, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->5
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 0), (5, 1), (6, 2), (7, 5)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [1, 2, 3, 8, 9] [0, 4, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->6
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 0), (5, 1), (6, 2), (7, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [1, 2, 3, 4, 5, 8, 9] [0, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->8
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 0), (5, 1), (6, 2), (7, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 7, 8, 9] [1, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->9
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 0), (5, 1), (6, 2), (7, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 7, 8, 9] [1, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->3
            rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · -- 7->0
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 0), (5, 1), (6, 3), (7, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 5, 7, 8, 9] [1, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->2
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 0), (5, 1), (6, 3), (7, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 5, 7, 8, 9] [1, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->4
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 0), (5, 1), (6, 3), (7, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 5, 7, 8, 9] [1, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->5
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 0), (5, 1), (6, 3), (7, 5)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 5, 7, 8, 9] [1, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->6
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 0), (5, 1), (6, 3), (7, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [1, 2, 3, 4, 5, 8, 9] [0, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->8
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 0), (5, 1), (6, 3), (7, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 5, 7, 8, 9] [1, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->9
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 0), (5, 1), (6, 3), (7, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 5, 7, 8, 9] [1, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->4
            exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 0), (5, 1), (6, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 1, 2, 3, 5, 7, 8, 9] [4, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->7
            exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 0), (5, 1), (6, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 2, 3, 5, 8, 9] [1, 4, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->8
            exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 0), (5, 1), (6, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 1, 2, 3, 5, 7, 9] [4, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->9
            exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 0), (5, 1), (6, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 2, 3, 5, 7, 8] [1, 4, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->2
          exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 0), (5, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [2, 3, 5, 8] [0, 1, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->3
          exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 0), (5, 3)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 4, 7, 8, 9] [3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->4
          exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 0), (5, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 7, 8, 9] [4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->6
          exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 0), (5, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 4, 7, 8, 9] [5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->7
          exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 0), (5, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 4, 8, 9] [3, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->8
          exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 0), (5, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 7, 9] [4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->1
        exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 7, 8, 9] [0, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->2
        exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 7, 8, 9] [0, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->3
        rcases c5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · -- 5->1
          rcases c6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · -- 6->1
            exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 1), (6, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 2, 3, 5, 7, 8, 9] [1, 4, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->2
            rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · -- 7->0
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 1), (6, 2), (7, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 7, 9] [1, 3, 4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->2
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 1), (6, 2), (7, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 7, 9] [1, 3, 4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->4
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 1), (6, 2), (7, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [1, 2, 3, 5, 8, 9] [0, 4, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->5
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 1), (6, 2), (7, 5)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [1, 2, 3, 4, 8, 9] [0, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->6
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 1), (6, 2), (7, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [1, 2, 3, 4, 5, 8, 9] [0, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->8
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 1), (6, 2), (7, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [1, 2, 3, 5, 9] [0, 4, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->9
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 1), (6, 2), (7, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 7, 9] [1, 3, 4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->3
            rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · -- 7->0
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 1), (6, 3), (7, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 5, 7, 8, 9] [1, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->2
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 1), (6, 3), (7, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 5, 7, 8, 9] [1, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->4
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 1), (6, 3), (7, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 5, 7, 8, 9] [1, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->5
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 1), (6, 3), (7, 5)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 5, 7, 8, 9] [1, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->6
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 1), (6, 3), (7, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [1, 2, 3, 4, 5, 8, 9] [0, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->8
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 1), (6, 3), (7, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 5, 7, 8, 9] [1, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->9
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 1), (6, 3), (7, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 5, 7, 8, 9] [1, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->4
            exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 1), (6, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 1, 2, 3, 5, 7, 8, 9] [4, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->7
            exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 1), (6, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 2, 3, 5, 8, 9] [1, 4, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->8
            exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 1), (6, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 1, 2, 3, 5, 7, 9] [4, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->9
            exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 1), (6, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 2, 3, 5, 7, 8] [1, 4, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->2
          exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [2, 3, 5, 8] [0, 1, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->3
          exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 3)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [2, 3, 5, 8] [0, 1, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->4
          exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 7, 8, 9] [4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->6
          exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 4, 7, 8, 9] [5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->7
          rcases c6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · -- 6->1
            exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 7), (6, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 2, 3, 5, 7, 8, 9] [1, 4, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->2
            rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · -- 7->0
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 7), (6, 2), (7, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 7] [1, 3, 4, 5, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->2
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 7), (6, 2), (7, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 7] [1, 3, 4, 5, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->4
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 7), (6, 2), (7, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 1, 2, 3, 8, 9] [4, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->5
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 7), (6, 2), (7, 5)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 1, 2, 3, 4, 8, 9] [5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->6
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 7), (6, 2), (7, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 1, 2, 3, 4, 8, 9] [5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->8
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 7), (6, 2), (7, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 1, 2, 3, 9] [4, 5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->9
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 7), (6, 2), (7, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [1, 2, 3, 4, 8] [0, 5, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->3
            rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · -- 7->0
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 7), (6, 3), (7, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 5, 7, 8, 9] [1, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->2
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 7), (6, 3), (7, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 5, 7, 8, 9] [1, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->4
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 7), (6, 3), (7, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 1, 2, 3, 8, 9] [4, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->5
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 7), (6, 3), (7, 5)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 1, 2, 3, 4, 8, 9] [5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->6
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 7), (6, 3), (7, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 1, 2, 3, 4, 8, 9] [5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->8
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 7), (6, 3), (7, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 1, 2, 3, 9] [4, 5, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · -- 7->9
              exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 7), (6, 3), (7, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, h7, by simp⟩) hNM [0, 2, 4, 5, 7, 8, 9] [1, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->4
            exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 7), (6, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 1, 2, 3, 5, 7, 8, 9] [4, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->7
            exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 7), (6, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 2, 3, 5, 8, 9] [1, 4, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->8
            exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 7), (6, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 1, 2, 3, 5, 7, 9] [4, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · -- 6->9
            exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 7), (6, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, h6, by simp⟩) hNM [0, 2, 3, 5, 7, 8] [1, 4, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->8
          exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 3), (5, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 7, 9] [4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->7
        exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 7, 8, 9] [0, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->8
        exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 7, 8, 9] [0, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->9
        exact fin3 M [(0, 3), (1, 4), (3, 1), (4, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 7, 8, 9] [0, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->2
      exact fin3 M [(0, 3), (1, 4), (3, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->6
      exact fin3 M [(0, 3), (1, 4), (3, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 4, 5, 7, 8, 9] [0, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->7
      exact fin3 M [(0, 3), (1, 4), (3, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->8
      exact fin3 M [(0, 3), (1, 4), (3, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->9
      rcases c4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- 4->0
        rcases c5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · -- 5->1
          exact fin3 M [(0, 3), (1, 4), (3, 9), (4, 0), (5, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 2, 3, 7, 8, 9] [1, 4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->2
          exact fin3 M [(0, 3), (1, 4), (3, 9), (4, 0), (5, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [1, 2, 4, 5, 7, 8] [0, 3, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->3
          exact fin3 M [(0, 3), (1, 4), (3, 9), (4, 0), (5, 3)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 4, 7, 8, 9] [3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->4
          exact fin3 M [(0, 3), (1, 4), (3, 9), (4, 0), (5, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 7, 8, 9] [4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->6
          exact fin3 M [(0, 3), (1, 4), (3, 9), (4, 0), (5, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 4, 7, 8, 9] [5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->7
          exact fin3 M [(0, 3), (1, 4), (3, 9), (4, 0), (5, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 4, 8, 9] [3, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->8
          exact fin3 M [(0, 3), (1, 4), (3, 9), (4, 0), (5, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 7, 9] [4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->1
        exact fin3 M [(0, 3), (1, 4), (3, 9), (4, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 7, 8, 9] [0, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->2
        exact fin3 M [(0, 3), (1, 4), (3, 9), (4, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 7, 8, 9] [0, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->3
        rcases c5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · -- 5->1
          exact fin3 M [(0, 3), (1, 4), (3, 9), (4, 3), (5, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 2, 3, 7, 8, 9] [1, 4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->2
          exact fin3 M [(0, 3), (1, 4), (3, 9), (4, 3), (5, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [1, 2, 4, 5, 7, 8] [0, 3, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->3
          exact fin3 M [(0, 3), (1, 4), (3, 9), (4, 3), (5, 3)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [2, 3, 5, 8] [0, 1, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->4
          exact fin3 M [(0, 3), (1, 4), (3, 9), (4, 3), (5, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 7, 8, 9] [4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->6
          exact fin3 M [(0, 3), (1, 4), (3, 9), (4, 3), (5, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 4, 7, 8, 9] [5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->7
          exact fin3 M [(0, 3), (1, 4), (3, 9), (4, 3), (5, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 2, 3, 8, 9] [1, 4, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->8
          exact fin3 M [(0, 3), (1, 4), (3, 9), (4, 3), (5, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 7, 9] [4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->7
        exact fin3 M [(0, 3), (1, 4), (3, 9), (4, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 7, 8, 9] [0, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->8
        exact fin3 M [(0, 3), (1, 4), (3, 9), (4, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 7, 8, 9] [0, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->9
        exact fin3 M [(0, 3), (1, 4), (3, 9), (4, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 7, 8, 9] [0, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->5
    exact fin3 M [(0, 3), (1, 5)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, by simp⟩) hNM [1, 2, 5, 7, 9] [0, 3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->6
    rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- 3->0
      exact fin3 M [(0, 3), (1, 6), (3, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->1
      rcases c4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- 4->0
        exact fin3 M [(0, 3), (1, 6), (3, 1), (4, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [0, 2, 3, 4, 7, 8] [1, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->1
        exact fin3 M [(0, 3), (1, 6), (3, 1), (4, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 7, 8, 9] [0, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->2
        exact fin3 M [(0, 3), (1, 6), (3, 1), (4, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [0, 2, 3, 4, 7, 8] [1, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->3
        exact fin3 M [(0, 3), (1, 6), (3, 1), (4, 3)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [0, 2, 3, 4, 7, 8] [1, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->7
        exact fin3 M [(0, 3), (1, 6), (3, 1), (4, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [0, 2, 3, 4, 7, 8] [1, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->8
        exact fin3 M [(0, 3), (1, 6), (3, 1), (4, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [0, 2, 3, 4, 7, 8] [1, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->9
        exact fin3 M [(0, 3), (1, 6), (3, 1), (4, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 7, 8, 9] [0, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->2
      exact fin3 M [(0, 3), (1, 6), (3, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->6
      exact fin3 M [(0, 3), (1, 6), (3, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 4, 5, 7, 8, 9] [0, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->7
      exact fin3 M [(0, 3), (1, 6), (3, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->8
      exact fin3 M [(0, 3), (1, 6), (3, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->9
      rcases c4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- 4->0
        exact fin3 M [(0, 3), (1, 6), (3, 9), (4, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [0, 2, 3, 4, 7, 8] [1, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->1
        exact fin3 M [(0, 3), (1, 6), (3, 9), (4, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 7, 8, 9] [0, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->2
        exact fin3 M [(0, 3), (1, 6), (3, 9), (4, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [0, 2, 3, 4, 7, 8] [1, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->3
        exact fin3 M [(0, 3), (1, 6), (3, 9), (4, 3)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [0, 2, 3, 4, 7, 8] [1, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->7
        exact fin3 M [(0, 3), (1, 6), (3, 9), (4, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [0, 2, 3, 4, 7, 8] [1, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->8
        exact fin3 M [(0, 3), (1, 6), (3, 9), (4, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [0, 2, 3, 4, 7, 8] [1, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->9
        exact fin3 M [(0, 3), (1, 6), (3, 9), (4, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 7, 8, 9] [0, 3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->7
    exact fin3 M [(0, 3), (1, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, by simp⟩) hNM [1, 2, 5, 7, 9] [0, 3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->9
    exact fin3 M [(0, 3), (1, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, by simp⟩) hNM [1, 2, 5, 7, 9] [0, 3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 4000000 in
theorem part4 (M : List (List ℕ)) (hM : ∀ v : ℕ, v < 10 → (∀ w ∈ ([[2, 7], [3, 8], [1, 3, 7], [4, 5], [5, 6], [0, 9], [0, 5], [1, 3], [3, 4], [0, 1]] : List (List ℕ)).getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) (e0 : ℕ) (h0 : e0 ∈ M.getD 0 []) (c0 : e0 = 1 ∨ e0 = 3 ∨ e0 = 4 ∨ e0 = 5 ∨ e0 = 6 ∨ e0 = 8 ∨ e0 = 9) (e1 : ℕ) (h1 : e1 ∈ M.getD 1 []) (c1 : e1 = 0 ∨ e1 = 2 ∨ e1 = 4 ∨ e1 = 5 ∨ e1 = 6 ∨ e1 = 7 ∨ e1 = 9) (e3 : ℕ) (h3 : e3 ∈ M.getD 3 []) (c3 : e3 = 0 ∨ e3 = 1 ∨ e3 = 2 ∨ e3 = 6 ∨ e3 = 7 ∨ e3 = 8 ∨ e3 = 9) (e4 : ℕ) (h4 : e4 ∈ M.getD 4 []) (c4 : e4 = 0 ∨ e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 7 ∨ e4 = 8 ∨ e4 = 9) (e5 : ℕ) (h5 : e5 ∈ M.getD 5 []) (c5 : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6 ∨ e5 = 7 ∨ e5 = 8) (e6 : ℕ) (h6 : e6 ∈ M.getD 6 []) (c6 : e6 = 1 ∨ e6 = 2 ∨ e6 = 3 ∨ e6 = 4 ∨ e6 = 7 ∨ e6 = 8 ∨ e6 = 9) (e7 : ℕ) (h7 : e7 ∈ M.getD 7 []) (c7 : e7 = 0 ∨ e7 = 2 ∨ e7 = 4 ∨ e7 = 5 ∨ e7 = 6 ∨ e7 = 8 ∨ e7 = 9) (e8 : ℕ) (h8 : e8 ∈ M.getD 8 []) (c8 : e8 = 0 ∨ e8 = 1 ∨ e8 = 2 ∨ e8 = 5 ∨ e8 = 6 ∨ e8 = 7 ∨ e8 = 9) (e9 : ℕ) (h9 : e9 ∈ M.getD 9 []) (c9 : e9 = 2 ∨ e9 = 3 ∨ e9 = 4 ∨ e9 = 5 ∨ e9 = 6 ∨ e9 = 7 ∨ e9 = 8) (ce : e0 = 4) : ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  have fin3 := PEqualNP.Outside.L_lib_28998.fin3
  have hNM : ∀ v : ℕ, v < 10 → ∀ w ∈ ([[2, 7], [3, 8], [1, 3, 7], [4, 5], [5, 6], [0, 9], [0, 5], [1, 3], [3, 4], [0, 1]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  subst ce
  rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 1->0
    rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- 3->0
      exact fin3 M [(0, 4), (1, 0), (3, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7] [1, 4, 5, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->1
      exact fin3 M [(0, 4), (1, 0), (3, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 3, 7, 8, 9] [0, 4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->2
      exact fin3 M [(0, 4), (1, 0), (3, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7] [1, 4, 5, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->6
      exact fin3 M [(0, 4), (1, 0), (3, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 4, 5, 8, 9] [0, 3, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->7
      exact fin3 M [(0, 4), (1, 0), (3, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7] [1, 4, 5, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->8
      exact fin3 M [(0, 4), (1, 0), (3, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 3, 7, 8, 9] [0, 4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->9
      exact fin3 M [(0, 4), (1, 0), (3, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 3, 7, 8, 9] [0, 4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->2
    exact fin3 M [(0, 4), (1, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, by simp⟩) hNM [1, 2, 5, 7, 9] [0, 3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->4
    rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- 3->0
      exact fin3 M [(0, 4), (1, 4), (3, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->1
      exact fin3 M [(0, 4), (1, 4), (3, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 3, 7, 8, 9] [0, 4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->2
      exact fin3 M [(0, 4), (1, 4), (3, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->6
      exact fin3 M [(0, 4), (1, 4), (3, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 4, 5, 8, 9] [0, 3, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->7
      exact fin3 M [(0, 4), (1, 4), (3, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->8
      exact fin3 M [(0, 4), (1, 4), (3, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->9
      exact fin3 M [(0, 4), (1, 4), (3, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 3, 7, 8, 9] [0, 4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->5
    exact fin3 M [(0, 4), (1, 5)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, by simp⟩) hNM [1, 2, 5, 7, 9] [0, 3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->6
    rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- 3->0
      exact fin3 M [(0, 4), (1, 6), (3, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->1
      exact fin3 M [(0, 4), (1, 6), (3, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 3, 7, 8, 9] [0, 4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->2
      exact fin3 M [(0, 4), (1, 6), (3, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->6
      exact fin3 M [(0, 4), (1, 6), (3, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 4, 5, 8, 9] [0, 3, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->7
      exact fin3 M [(0, 4), (1, 6), (3, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->8
      exact fin3 M [(0, 4), (1, 6), (3, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->9
      exact fin3 M [(0, 4), (1, 6), (3, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 3, 7, 8, 9] [0, 4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->7
    exact fin3 M [(0, 4), (1, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, by simp⟩) hNM [1, 2, 5, 7, 9] [0, 3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->9
    exact fin3 M [(0, 4), (1, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, by simp⟩) hNM [1, 2, 5, 7, 9] [0, 3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 4000000 in
theorem part5 (M : List (List ℕ)) (hM : ∀ v : ℕ, v < 10 → (∀ w ∈ ([[2, 7], [3, 8], [1, 3, 7], [4, 5], [5, 6], [0, 9], [0, 5], [1, 3], [3, 4], [0, 1]] : List (List ℕ)).getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) (e0 : ℕ) (h0 : e0 ∈ M.getD 0 []) (c0 : e0 = 1 ∨ e0 = 3 ∨ e0 = 4 ∨ e0 = 5 ∨ e0 = 6 ∨ e0 = 8 ∨ e0 = 9) (e1 : ℕ) (h1 : e1 ∈ M.getD 1 []) (c1 : e1 = 0 ∨ e1 = 2 ∨ e1 = 4 ∨ e1 = 5 ∨ e1 = 6 ∨ e1 = 7 ∨ e1 = 9) (e3 : ℕ) (h3 : e3 ∈ M.getD 3 []) (c3 : e3 = 0 ∨ e3 = 1 ∨ e3 = 2 ∨ e3 = 6 ∨ e3 = 7 ∨ e3 = 8 ∨ e3 = 9) (e4 : ℕ) (h4 : e4 ∈ M.getD 4 []) (c4 : e4 = 0 ∨ e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 7 ∨ e4 = 8 ∨ e4 = 9) (e5 : ℕ) (h5 : e5 ∈ M.getD 5 []) (c5 : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6 ∨ e5 = 7 ∨ e5 = 8) (e6 : ℕ) (h6 : e6 ∈ M.getD 6 []) (c6 : e6 = 1 ∨ e6 = 2 ∨ e6 = 3 ∨ e6 = 4 ∨ e6 = 7 ∨ e6 = 8 ∨ e6 = 9) (e7 : ℕ) (h7 : e7 ∈ M.getD 7 []) (c7 : e7 = 0 ∨ e7 = 2 ∨ e7 = 4 ∨ e7 = 5 ∨ e7 = 6 ∨ e7 = 8 ∨ e7 = 9) (e8 : ℕ) (h8 : e8 ∈ M.getD 8 []) (c8 : e8 = 0 ∨ e8 = 1 ∨ e8 = 2 ∨ e8 = 5 ∨ e8 = 6 ∨ e8 = 7 ∨ e8 = 9) (e9 : ℕ) (h9 : e9 ∈ M.getD 9 []) (c9 : e9 = 2 ∨ e9 = 3 ∨ e9 = 4 ∨ e9 = 5 ∨ e9 = 6 ∨ e9 = 7 ∨ e9 = 8) (ce : e0 = 5) : ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  have fin3 := PEqualNP.Outside.L_lib_28998.fin3
  have hNM : ∀ v : ℕ, v < 10 → ∀ w ∈ ([[2, 7], [3, 8], [1, 3, 7], [4, 5], [5, 6], [0, 9], [0, 5], [1, 3], [3, 4], [0, 1]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  subst ce
  rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 1->0
    rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- 3->0
      exact fin3 M [(0, 5), (1, 0), (3, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7] [1, 4, 5, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->1
      exact fin3 M [(0, 5), (1, 0), (3, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 3, 7, 8, 9] [0, 4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->2
      exact fin3 M [(0, 5), (1, 0), (3, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7] [1, 4, 5, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->6
      exact fin3 M [(0, 5), (1, 0), (3, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 4, 5, 8, 9] [0, 3, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->7
      exact fin3 M [(0, 5), (1, 0), (3, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7] [1, 4, 5, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->8
      exact fin3 M [(0, 5), (1, 0), (3, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 3, 7, 8, 9] [0, 4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->9
      exact fin3 M [(0, 5), (1, 0), (3, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 3, 7, 8, 9] [0, 4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->2
    exact fin3 M [(0, 5), (1, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, by simp⟩) hNM [1, 2, 5, 9] [0, 3, 4, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->4
    rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- 3->0
      exact fin3 M [(0, 5), (1, 4), (3, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->1
      exact fin3 M [(0, 5), (1, 4), (3, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 3, 7, 8, 9] [0, 4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->2
      exact fin3 M [(0, 5), (1, 4), (3, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->6
      exact fin3 M [(0, 5), (1, 4), (3, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 4, 5, 8, 9] [0, 3, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->7
      exact fin3 M [(0, 5), (1, 4), (3, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->8
      exact fin3 M [(0, 5), (1, 4), (3, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->9
      exact fin3 M [(0, 5), (1, 4), (3, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 3, 7, 8, 9] [0, 4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->5
    exact fin3 M [(0, 5), (1, 5)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, by simp⟩) hNM [1, 2, 5, 9] [0, 3, 4, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->6
    rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- 3->0
      exact fin3 M [(0, 5), (1, 6), (3, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->1
      exact fin3 M [(0, 5), (1, 6), (3, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 3, 7, 8, 9] [0, 4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->2
      exact fin3 M [(0, 5), (1, 6), (3, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->6
      exact fin3 M [(0, 5), (1, 6), (3, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 4, 5, 8, 9] [0, 3, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->7
      exact fin3 M [(0, 5), (1, 6), (3, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->8
      exact fin3 M [(0, 5), (1, 6), (3, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->9
      exact fin3 M [(0, 5), (1, 6), (3, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 3, 7, 8, 9] [0, 4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->7
    exact fin3 M [(0, 5), (1, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, by simp⟩) hNM [1, 2, 7, 9] [0, 3, 4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->9
    exact fin3 M [(0, 5), (1, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, by simp⟩) hNM [1, 2, 5, 9] [0, 3, 4, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 4000000 in
theorem part6 (M : List (List ℕ)) (hM : ∀ v : ℕ, v < 10 → (∀ w ∈ ([[2, 7], [3, 8], [1, 3, 7], [4, 5], [5, 6], [0, 9], [0, 5], [1, 3], [3, 4], [0, 1]] : List (List ℕ)).getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) (e0 : ℕ) (h0 : e0 ∈ M.getD 0 []) (c0 : e0 = 1 ∨ e0 = 3 ∨ e0 = 4 ∨ e0 = 5 ∨ e0 = 6 ∨ e0 = 8 ∨ e0 = 9) (e1 : ℕ) (h1 : e1 ∈ M.getD 1 []) (c1 : e1 = 0 ∨ e1 = 2 ∨ e1 = 4 ∨ e1 = 5 ∨ e1 = 6 ∨ e1 = 7 ∨ e1 = 9) (e3 : ℕ) (h3 : e3 ∈ M.getD 3 []) (c3 : e3 = 0 ∨ e3 = 1 ∨ e3 = 2 ∨ e3 = 6 ∨ e3 = 7 ∨ e3 = 8 ∨ e3 = 9) (e4 : ℕ) (h4 : e4 ∈ M.getD 4 []) (c4 : e4 = 0 ∨ e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 7 ∨ e4 = 8 ∨ e4 = 9) (e5 : ℕ) (h5 : e5 ∈ M.getD 5 []) (c5 : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6 ∨ e5 = 7 ∨ e5 = 8) (e6 : ℕ) (h6 : e6 ∈ M.getD 6 []) (c6 : e6 = 1 ∨ e6 = 2 ∨ e6 = 3 ∨ e6 = 4 ∨ e6 = 7 ∨ e6 = 8 ∨ e6 = 9) (e7 : ℕ) (h7 : e7 ∈ M.getD 7 []) (c7 : e7 = 0 ∨ e7 = 2 ∨ e7 = 4 ∨ e7 = 5 ∨ e7 = 6 ∨ e7 = 8 ∨ e7 = 9) (e8 : ℕ) (h8 : e8 ∈ M.getD 8 []) (c8 : e8 = 0 ∨ e8 = 1 ∨ e8 = 2 ∨ e8 = 5 ∨ e8 = 6 ∨ e8 = 7 ∨ e8 = 9) (e9 : ℕ) (h9 : e9 ∈ M.getD 9 []) (c9 : e9 = 2 ∨ e9 = 3 ∨ e9 = 4 ∨ e9 = 5 ∨ e9 = 6 ∨ e9 = 7 ∨ e9 = 8) (ce : e0 = 6) : ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  have fin3 := PEqualNP.Outside.L_lib_28998.fin3
  have hNM : ∀ v : ℕ, v < 10 → ∀ w ∈ ([[2, 7], [3, 8], [1, 3, 7], [4, 5], [5, 6], [0, 9], [0, 5], [1, 3], [3, 4], [0, 1]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  subst ce
  rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 1->0
    rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- 3->0
      exact fin3 M [(0, 6), (1, 0), (3, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7] [1, 4, 5, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->1
      exact fin3 M [(0, 6), (1, 0), (3, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 3, 7, 8, 9] [0, 4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->2
      exact fin3 M [(0, 6), (1, 0), (3, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7] [1, 4, 5, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->6
      exact fin3 M [(0, 6), (1, 0), (3, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 4, 5, 7, 8, 9] [0, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->7
      exact fin3 M [(0, 6), (1, 0), (3, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7] [1, 4, 5, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->8
      exact fin3 M [(0, 6), (1, 0), (3, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 3, 7, 8, 9] [0, 4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->9
      exact fin3 M [(0, 6), (1, 0), (3, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 3, 7, 8, 9] [0, 4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->2
    exact fin3 M [(0, 6), (1, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, by simp⟩) hNM [1, 2, 5, 7, 9] [0, 3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->4
    exact fin3 M [(0, 6), (1, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, by simp⟩) hNM [1, 2, 4, 5, 7, 9] [0, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->5
    exact fin3 M [(0, 6), (1, 5)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, by simp⟩) hNM [1, 2, 5, 7, 9] [0, 3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->6
    rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- 3->0
      exact fin3 M [(0, 6), (1, 6), (3, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->1
      exact fin3 M [(0, 6), (1, 6), (3, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 3, 7, 8, 9] [0, 4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->2
      exact fin3 M [(0, 6), (1, 6), (3, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->6
      exact fin3 M [(0, 6), (1, 6), (3, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 4, 5, 7, 8, 9] [0, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->7
      exact fin3 M [(0, 6), (1, 6), (3, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->8
      exact fin3 M [(0, 6), (1, 6), (3, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->9
      exact fin3 M [(0, 6), (1, 6), (3, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 3, 7, 8, 9] [0, 4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->7
    exact fin3 M [(0, 6), (1, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, by simp⟩) hNM [1, 2, 5, 7, 9] [0, 3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->9
    exact fin3 M [(0, 6), (1, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, by simp⟩) hNM [1, 2, 5, 7, 9] [0, 3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 4000000 in
theorem part8 (M : List (List ℕ)) (hM : ∀ v : ℕ, v < 10 → (∀ w ∈ ([[2, 7], [3, 8], [1, 3, 7], [4, 5], [5, 6], [0, 9], [0, 5], [1, 3], [3, 4], [0, 1]] : List (List ℕ)).getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) (e0 : ℕ) (h0 : e0 ∈ M.getD 0 []) (c0 : e0 = 1 ∨ e0 = 3 ∨ e0 = 4 ∨ e0 = 5 ∨ e0 = 6 ∨ e0 = 8 ∨ e0 = 9) (e1 : ℕ) (h1 : e1 ∈ M.getD 1 []) (c1 : e1 = 0 ∨ e1 = 2 ∨ e1 = 4 ∨ e1 = 5 ∨ e1 = 6 ∨ e1 = 7 ∨ e1 = 9) (e3 : ℕ) (h3 : e3 ∈ M.getD 3 []) (c3 : e3 = 0 ∨ e3 = 1 ∨ e3 = 2 ∨ e3 = 6 ∨ e3 = 7 ∨ e3 = 8 ∨ e3 = 9) (e4 : ℕ) (h4 : e4 ∈ M.getD 4 []) (c4 : e4 = 0 ∨ e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 7 ∨ e4 = 8 ∨ e4 = 9) (e5 : ℕ) (h5 : e5 ∈ M.getD 5 []) (c5 : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6 ∨ e5 = 7 ∨ e5 = 8) (e6 : ℕ) (h6 : e6 ∈ M.getD 6 []) (c6 : e6 = 1 ∨ e6 = 2 ∨ e6 = 3 ∨ e6 = 4 ∨ e6 = 7 ∨ e6 = 8 ∨ e6 = 9) (e7 : ℕ) (h7 : e7 ∈ M.getD 7 []) (c7 : e7 = 0 ∨ e7 = 2 ∨ e7 = 4 ∨ e7 = 5 ∨ e7 = 6 ∨ e7 = 8 ∨ e7 = 9) (e8 : ℕ) (h8 : e8 ∈ M.getD 8 []) (c8 : e8 = 0 ∨ e8 = 1 ∨ e8 = 2 ∨ e8 = 5 ∨ e8 = 6 ∨ e8 = 7 ∨ e8 = 9) (e9 : ℕ) (h9 : e9 ∈ M.getD 9 []) (c9 : e9 = 2 ∨ e9 = 3 ∨ e9 = 4 ∨ e9 = 5 ∨ e9 = 6 ∨ e9 = 7 ∨ e9 = 8) (ce : e0 = 8) : ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  have fin3 := PEqualNP.Outside.L_lib_28998.fin3
  have hNM : ∀ v : ℕ, v < 10 → ∀ w ∈ ([[2, 7], [3, 8], [1, 3, 7], [4, 5], [5, 6], [0, 9], [0, 5], [1, 3], [3, 4], [0, 1]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  subst ce
  rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 1->0
    rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- 3->0
      exact fin3 M [(0, 8), (1, 0), (3, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7] [1, 4, 5, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->1
      exact fin3 M [(0, 8), (1, 0), (3, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 3, 7, 9] [0, 4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->2
      exact fin3 M [(0, 8), (1, 0), (3, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7] [1, 4, 5, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->6
      exact fin3 M [(0, 8), (1, 0), (3, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 4, 5, 8, 9] [0, 3, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->7
      exact fin3 M [(0, 8), (1, 0), (3, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7] [1, 4, 5, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->8
      exact fin3 M [(0, 8), (1, 0), (3, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [2, 3, 8] [0, 1, 4, 5, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->9
      exact fin3 M [(0, 8), (1, 0), (3, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 3, 7, 9] [0, 4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->2
    exact fin3 M [(0, 8), (1, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, by simp⟩) hNM [1, 2, 5, 7, 9] [0, 3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->4
    rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- 3->0
      exact fin3 M [(0, 8), (1, 4), (3, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->1
      exact fin3 M [(0, 8), (1, 4), (3, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 3, 7, 9] [0, 4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->2
      exact fin3 M [(0, 8), (1, 4), (3, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->6
      exact fin3 M [(0, 8), (1, 4), (3, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 4, 5, 7, 9] [0, 3, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->7
      exact fin3 M [(0, 8), (1, 4), (3, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->8
      exact fin3 M [(0, 8), (1, 4), (3, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->9
      exact fin3 M [(0, 8), (1, 4), (3, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 3, 7, 9] [0, 4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->5
    exact fin3 M [(0, 8), (1, 5)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, by simp⟩) hNM [1, 2, 5, 7, 9] [0, 3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->6
    rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- 3->0
      exact fin3 M [(0, 8), (1, 6), (3, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->1
      exact fin3 M [(0, 8), (1, 6), (3, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 3, 7, 9] [0, 4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->2
      exact fin3 M [(0, 8), (1, 6), (3, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->6
      exact fin3 M [(0, 8), (1, 6), (3, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 4, 5, 8, 9] [0, 3, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->7
      exact fin3 M [(0, 8), (1, 6), (3, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->8
      exact fin3 M [(0, 8), (1, 6), (3, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->9
      exact fin3 M [(0, 8), (1, 6), (3, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 3, 7, 9] [0, 4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->7
    exact fin3 M [(0, 8), (1, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, by simp⟩) hNM [1, 2, 5, 7, 9] [0, 3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->9
    exact fin3 M [(0, 8), (1, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, by simp⟩) hNM [1, 2, 5, 7, 9] [0, 3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 4000000 in
theorem part9 (M : List (List ℕ)) (hM : ∀ v : ℕ, v < 10 → (∀ w ∈ ([[2, 7], [3, 8], [1, 3, 7], [4, 5], [5, 6], [0, 9], [0, 5], [1, 3], [3, 4], [0, 1]] : List (List ℕ)).getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) (e0 : ℕ) (h0 : e0 ∈ M.getD 0 []) (c0 : e0 = 1 ∨ e0 = 3 ∨ e0 = 4 ∨ e0 = 5 ∨ e0 = 6 ∨ e0 = 8 ∨ e0 = 9) (e1 : ℕ) (h1 : e1 ∈ M.getD 1 []) (c1 : e1 = 0 ∨ e1 = 2 ∨ e1 = 4 ∨ e1 = 5 ∨ e1 = 6 ∨ e1 = 7 ∨ e1 = 9) (e3 : ℕ) (h3 : e3 ∈ M.getD 3 []) (c3 : e3 = 0 ∨ e3 = 1 ∨ e3 = 2 ∨ e3 = 6 ∨ e3 = 7 ∨ e3 = 8 ∨ e3 = 9) (e4 : ℕ) (h4 : e4 ∈ M.getD 4 []) (c4 : e4 = 0 ∨ e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 7 ∨ e4 = 8 ∨ e4 = 9) (e5 : ℕ) (h5 : e5 ∈ M.getD 5 []) (c5 : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6 ∨ e5 = 7 ∨ e5 = 8) (e6 : ℕ) (h6 : e6 ∈ M.getD 6 []) (c6 : e6 = 1 ∨ e6 = 2 ∨ e6 = 3 ∨ e6 = 4 ∨ e6 = 7 ∨ e6 = 8 ∨ e6 = 9) (e7 : ℕ) (h7 : e7 ∈ M.getD 7 []) (c7 : e7 = 0 ∨ e7 = 2 ∨ e7 = 4 ∨ e7 = 5 ∨ e7 = 6 ∨ e7 = 8 ∨ e7 = 9) (e8 : ℕ) (h8 : e8 ∈ M.getD 8 []) (c8 : e8 = 0 ∨ e8 = 1 ∨ e8 = 2 ∨ e8 = 5 ∨ e8 = 6 ∨ e8 = 7 ∨ e8 = 9) (e9 : ℕ) (h9 : e9 ∈ M.getD 9 []) (c9 : e9 = 2 ∨ e9 = 3 ∨ e9 = 4 ∨ e9 = 5 ∨ e9 = 6 ∨ e9 = 7 ∨ e9 = 8) (ce : e0 = 9) : ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  have fin3 := PEqualNP.Outside.L_lib_28998.fin3
  have hNM : ∀ v : ℕ, v < 10 → ∀ w ∈ ([[2, 7], [3, 8], [1, 3, 7], [4, 5], [5, 6], [0, 9], [0, 5], [1, 3], [3, 4], [0, 1]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  subst ce
  rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 1->0
    rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- 3->0
      exact fin3 M [(0, 9), (1, 0), (3, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7] [1, 4, 5, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->1
      exact fin3 M [(0, 9), (1, 0), (3, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 3, 7, 8] [0, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->2
      exact fin3 M [(0, 9), (1, 0), (3, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7] [1, 4, 5, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->6
      exact fin3 M [(0, 9), (1, 0), (3, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 4, 5, 8, 9] [0, 3, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->7
      exact fin3 M [(0, 9), (1, 0), (3, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7] [1, 4, 5, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->8
      exact fin3 M [(0, 9), (1, 0), (3, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 3, 7, 8] [0, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->9
      rcases c4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- 4->0
        rcases c5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · -- 5->1
          exact fin3 M [(0, 9), (1, 0), (3, 9), (4, 0), (5, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 2, 3, 7, 9] [1, 4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->2
          exact fin3 M [(0, 9), (1, 0), (3, 9), (4, 0), (5, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [1, 2, 3, 4, 5, 7, 8] [0, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->3
          exact fin3 M [(0, 9), (1, 0), (3, 9), (4, 0), (5, 3)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 4, 7, 8, 9] [3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->4
          exact fin3 M [(0, 9), (1, 0), (3, 9), (4, 0), (5, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 7, 8, 9] [4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->6
          exact fin3 M [(0, 9), (1, 0), (3, 9), (4, 0), (5, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 4, 7, 8, 9] [5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->7
          exact fin3 M [(0, 9), (1, 0), (3, 9), (4, 0), (5, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 4, 8, 9] [3, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->8
          exact fin3 M [(0, 9), (1, 0), (3, 9), (4, 0), (5, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 7, 9] [4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->1
        exact fin3 M [(0, 9), (1, 0), (3, 9), (4, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 3, 4, 7, 8] [0, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->2
        exact fin3 M [(0, 9), (1, 0), (3, 9), (4, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 3, 4, 7, 8] [0, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->3
        exact fin3 M [(0, 9), (1, 0), (3, 9), (4, 3)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 3, 4, 7, 8] [0, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->7
        exact fin3 M [(0, 9), (1, 0), (3, 9), (4, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 3, 4, 7, 8] [0, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->8
        exact fin3 M [(0, 9), (1, 0), (3, 9), (4, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 3, 4, 7, 8] [0, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->9
        exact fin3 M [(0, 9), (1, 0), (3, 9), (4, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 8, 9] [0, 3, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->2
    exact fin3 M [(0, 9), (1, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, by simp⟩) hNM [1, 2, 5, 9] [0, 3, 4, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->4
    rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- 3->0
      exact fin3 M [(0, 9), (1, 4), (3, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->1
      exact fin3 M [(0, 9), (1, 4), (3, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 3, 7, 8] [0, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->2
      exact fin3 M [(0, 9), (1, 4), (3, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->6
      exact fin3 M [(0, 9), (1, 4), (3, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 4, 5, 8, 9] [0, 3, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->7
      exact fin3 M [(0, 9), (1, 4), (3, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->8
      exact fin3 M [(0, 9), (1, 4), (3, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->9
      rcases c4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- 4->0
        rcases c5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · -- 5->1
          exact fin3 M [(0, 9), (1, 4), (3, 9), (4, 0), (5, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 2, 3, 7, 8, 9] [1, 4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->2
          exact fin3 M [(0, 9), (1, 4), (3, 9), (4, 0), (5, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [1, 2, 3, 4, 5, 7, 8] [0, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->3
          exact fin3 M [(0, 9), (1, 4), (3, 9), (4, 0), (5, 3)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 4, 7, 8, 9] [3, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->4
          exact fin3 M [(0, 9), (1, 4), (3, 9), (4, 0), (5, 4)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 7, 8, 9] [4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->6
          exact fin3 M [(0, 9), (1, 4), (3, 9), (4, 0), (5, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 4, 7, 8, 9] [5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->7
          exact fin3 M [(0, 9), (1, 4), (3, 9), (4, 0), (5, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 4, 8, 9] [3, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 5->8
          exact fin3 M [(0, 9), (1, 4), (3, 9), (4, 0), (5, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, h5, by simp⟩) hNM [0, 1, 2, 3, 7, 9] [4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->1
        exact fin3 M [(0, 9), (1, 4), (3, 9), (4, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 3, 4, 7, 8] [0, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->2
        exact fin3 M [(0, 9), (1, 4), (3, 9), (4, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 3, 4, 7, 8] [0, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->3
        exact fin3 M [(0, 9), (1, 4), (3, 9), (4, 3)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 3, 4, 7, 8] [0, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->7
        exact fin3 M [(0, 9), (1, 4), (3, 9), (4, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 3, 4, 7, 8] [0, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->8
        exact fin3 M [(0, 9), (1, 4), (3, 9), (4, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 3, 4, 7, 8] [0, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->9
        exact fin3 M [(0, 9), (1, 4), (3, 9), (4, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 8, 9] [0, 3, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->5
    exact fin3 M [(0, 9), (1, 5)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, by simp⟩) hNM [1, 2, 5, 9] [0, 3, 4, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->6
    rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- 3->0
      exact fin3 M [(0, 9), (1, 6), (3, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->1
      exact fin3 M [(0, 9), (1, 6), (3, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 3, 7, 8] [0, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->2
      exact fin3 M [(0, 9), (1, 6), (3, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->6
      exact fin3 M [(0, 9), (1, 6), (3, 6)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [1, 2, 4, 5, 8, 9] [0, 3, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->7
      exact fin3 M [(0, 9), (1, 6), (3, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->8
      exact fin3 M [(0, 9), (1, 6), (3, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, by simp⟩) hNM [0, 2, 3, 7, 8] [1, 4, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 3->9
      rcases c4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- 4->0
        exact fin3 M [(0, 9), (1, 6), (3, 9), (4, 0)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [0, 2, 3, 4, 7, 8] [1, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->1
        exact fin3 M [(0, 9), (1, 6), (3, 9), (4, 1)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 3, 4, 7, 8] [0, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->2
        exact fin3 M [(0, 9), (1, 6), (3, 9), (4, 2)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [0, 2, 3, 4, 7, 8] [1, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->3
        exact fin3 M [(0, 9), (1, 6), (3, 9), (4, 3)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [0, 2, 3, 4, 7, 8] [1, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->7
        exact fin3 M [(0, 9), (1, 6), (3, 9), (4, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [0, 2, 3, 4, 7, 8] [1, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->8
        exact fin3 M [(0, 9), (1, 6), (3, 9), (4, 8)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [0, 2, 3, 4, 7, 8] [1, 5, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 4->9
        exact fin3 M [(0, 9), (1, 6), (3, 9), (4, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, h3, h4, by simp⟩) hNM [1, 2, 4, 8, 9] [0, 3, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->7
    exact fin3 M [(0, 9), (1, 7)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, by simp⟩) hNM [1, 2, 7] [0, 3, 4, 5, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 1->9
    exact fin3 M [(0, 9), (1, 9)] (by simp only [List.forall_mem_cons]; exact ⟨h0, h1, by simp⟩) hNM [1, 2, 5, 9] [0, 3, 4, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end PEqualNP.Outside.L_lib_28998

theorem PEqualNP.Outside.L_lib_28998 : let N : List (List ℕ) := [[2, 7], [3, 8], [1, 3, 7], [4, 5], [5, 6], [0, 9], [0, 5], [1, 3], [3, 4], [0, 1]]
∀ M : List (List ℕ), M.length = 10 →
  (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M hlen hM
  have extra := PEqualNP.Outside.L_lib_28998.extra
  obtain ⟨e0, h0, hn0⟩ := extra (M.getD 0 []) (([[2, 7], [3, 8], [1, 3, 7], [4, 5], [5, 6], [0, 9], [0, 5], [1, 3], [3, 4], [0, 1]] : List (List ℕ)).getD 0 []) ((hM 0 (by decide)).1) ((hM 0 (by decide)).2.2) (by decide)
  have c0 : e0 = 1 ∨ e0 = 3 ∨ e0 = 4 ∨ e0 = 5 ∨ e0 = 6 ∨ e0 = 8 ∨ e0 = 9 := by
    have hb := (hM 0 (by decide)).2.1 e0 h0
    simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hn0
    omega
  obtain ⟨e1, h1, hn1⟩ := extra (M.getD 1 []) (([[2, 7], [3, 8], [1, 3, 7], [4, 5], [5, 6], [0, 9], [0, 5], [1, 3], [3, 4], [0, 1]] : List (List ℕ)).getD 1 []) ((hM 1 (by decide)).1) ((hM 1 (by decide)).2.2) (by decide)
  have c1 : e1 = 0 ∨ e1 = 2 ∨ e1 = 4 ∨ e1 = 5 ∨ e1 = 6 ∨ e1 = 7 ∨ e1 = 9 := by
    have hb := (hM 1 (by decide)).2.1 e1 h1
    simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hn1
    omega
  obtain ⟨e3, h3, hn3⟩ := extra (M.getD 3 []) (([[2, 7], [3, 8], [1, 3, 7], [4, 5], [5, 6], [0, 9], [0, 5], [1, 3], [3, 4], [0, 1]] : List (List ℕ)).getD 3 []) ((hM 3 (by decide)).1) ((hM 3 (by decide)).2.2) (by decide)
  have c3 : e3 = 0 ∨ e3 = 1 ∨ e3 = 2 ∨ e3 = 6 ∨ e3 = 7 ∨ e3 = 8 ∨ e3 = 9 := by
    have hb := (hM 3 (by decide)).2.1 e3 h3
    simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hn3
    omega
  obtain ⟨e4, h4, hn4⟩ := extra (M.getD 4 []) (([[2, 7], [3, 8], [1, 3, 7], [4, 5], [5, 6], [0, 9], [0, 5], [1, 3], [3, 4], [0, 1]] : List (List ℕ)).getD 4 []) ((hM 4 (by decide)).1) ((hM 4 (by decide)).2.2) (by decide)
  have c4 : e4 = 0 ∨ e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 7 ∨ e4 = 8 ∨ e4 = 9 := by
    have hb := (hM 4 (by decide)).2.1 e4 h4
    simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hn4
    omega
  obtain ⟨e5, h5, hn5⟩ := extra (M.getD 5 []) (([[2, 7], [3, 8], [1, 3, 7], [4, 5], [5, 6], [0, 9], [0, 5], [1, 3], [3, 4], [0, 1]] : List (List ℕ)).getD 5 []) ((hM 5 (by decide)).1) ((hM 5 (by decide)).2.2) (by decide)
  have c5 : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6 ∨ e5 = 7 ∨ e5 = 8 := by
    have hb := (hM 5 (by decide)).2.1 e5 h5
    simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hn5
    omega
  obtain ⟨e6, h6, hn6⟩ := extra (M.getD 6 []) (([[2, 7], [3, 8], [1, 3, 7], [4, 5], [5, 6], [0, 9], [0, 5], [1, 3], [3, 4], [0, 1]] : List (List ℕ)).getD 6 []) ((hM 6 (by decide)).1) ((hM 6 (by decide)).2.2) (by decide)
  have c6 : e6 = 1 ∨ e6 = 2 ∨ e6 = 3 ∨ e6 = 4 ∨ e6 = 7 ∨ e6 = 8 ∨ e6 = 9 := by
    have hb := (hM 6 (by decide)).2.1 e6 h6
    simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hn6
    omega
  obtain ⟨e7, h7, hn7⟩ := extra (M.getD 7 []) (([[2, 7], [3, 8], [1, 3, 7], [4, 5], [5, 6], [0, 9], [0, 5], [1, 3], [3, 4], [0, 1]] : List (List ℕ)).getD 7 []) ((hM 7 (by decide)).1) ((hM 7 (by decide)).2.2) (by decide)
  have c7 : e7 = 0 ∨ e7 = 2 ∨ e7 = 4 ∨ e7 = 5 ∨ e7 = 6 ∨ e7 = 8 ∨ e7 = 9 := by
    have hb := (hM 7 (by decide)).2.1 e7 h7
    simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hn7
    omega
  obtain ⟨e8, h8, hn8⟩ := extra (M.getD 8 []) (([[2, 7], [3, 8], [1, 3, 7], [4, 5], [5, 6], [0, 9], [0, 5], [1, 3], [3, 4], [0, 1]] : List (List ℕ)).getD 8 []) ((hM 8 (by decide)).1) ((hM 8 (by decide)).2.2) (by decide)
  have c8 : e8 = 0 ∨ e8 = 1 ∨ e8 = 2 ∨ e8 = 5 ∨ e8 = 6 ∨ e8 = 7 ∨ e8 = 9 := by
    have hb := (hM 8 (by decide)).2.1 e8 h8
    simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hn8
    omega
  obtain ⟨e9, h9, hn9⟩ := extra (M.getD 9 []) (([[2, 7], [3, 8], [1, 3, 7], [4, 5], [5, 6], [0, 9], [0, 5], [1, 3], [3, 4], [0, 1]] : List (List ℕ)).getD 9 []) ((hM 9 (by decide)).1) ((hM 9 (by decide)).2.2) (by decide)
  have c9 : e9 = 2 ∨ e9 = 3 ∨ e9 = 4 ∨ e9 = 5 ∨ e9 = 6 ∨ e9 = 7 ∨ e9 = 8 := by
    have hb := (hM 9 (by decide)).2.1 e9 h9
    simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hn9
    omega
  have c0b := c0
  rcases c0b with h | h | h | h | h | h | h
  · exact PEqualNP.Outside.L_lib_28998.part1 M hM e0 h0 c0 e1 h1 c1 e3 h3 c3 e4 h4 c4 e5 h5 c5 e6 h6 c6 e7 h7 c7 e8 h8 c8 e9 h9 c9 h
  · exact PEqualNP.Outside.L_lib_28998.part3 M hM e0 h0 c0 e1 h1 c1 e3 h3 c3 e4 h4 c4 e5 h5 c5 e6 h6 c6 e7 h7 c7 e8 h8 c8 e9 h9 c9 h
  · exact PEqualNP.Outside.L_lib_28998.part4 M hM e0 h0 c0 e1 h1 c1 e3 h3 c3 e4 h4 c4 e5 h5 c5 e6 h6 c6 e7 h7 c7 e8 h8 c8 e9 h9 c9 h
  · exact PEqualNP.Outside.L_lib_28998.part5 M hM e0 h0 c0 e1 h1 c1 e3 h3 c3 e4 h4 c4 e5 h5 c5 e6 h6 c6 e7 h7 c7 e8 h8 c8 e9 h9 c9 h
  · exact PEqualNP.Outside.L_lib_28998.part6 M hM e0 h0 c0 e1 h1 c1 e3 h3 c3 e4 h4 c4 e5 h5 c5 e6 h6 c6 e7 h7 c7 e8 h8 c8 e9 h9 c9 h
  · exact PEqualNP.Outside.L_lib_28998.part8 M hM e0 h0 c0 e1 h1 c1 e3 h3 c3 e4 h4 c4 e5 h5 c5 e6 h6 c6 e7 h7 c7 e8 h8 c8 e9 h9 c9 h
  · exact PEqualNP.Outside.L_lib_28998.part9 M hM e0 h0 c0 e1 h1 c1 e3 h3 c3 e4 h4 c4 e5 h5 c5 e6 h6 c6 e7 h7 c7 e8 h8 c8 e9 h9 c9 h
