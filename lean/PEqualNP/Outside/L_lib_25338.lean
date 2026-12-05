import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25338 : (
  ∀ (nv : ℕ) (cl : List (ℕ × ℕ × ℕ)) (m : ℕ),
    (∀ t ∈ cl, t.1 < 3 + nv ∧ t.2.1 < 3 + nv ∧ t.2.2 < 3 + nv ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) →
    let n : ℕ := 3 + nv + 4 * cl.length;
    let e : ℕ → ℕ → Prop := fun u v =>
      (u < v ∧ v < 3) ∨
      (∃ j : ℕ, ∃ t : ℕ × ℕ × ℕ, cl[j]? = some t ∧
        ((u = t.2.1 ∧ v = 3 + nv + 4 * j) ∨ (u = t.2.2 ∧ v = 3 + nv + 4 * j) ∨ (u = t.1 ∧ v = 4 + nv + 4 * j) ∨ (u = t.2.2 ∧ v = 4 + nv + 4 * j) ∨ (u = t.1 ∧ v = 5 + nv + 4 * j) ∨ (u = t.2.1 ∧ v = 5 + nv + 4 * j) ∨ (u = t.1 ∧ v = 6 + nv + 4 * j) ∨ (u = t.2.1 ∧ v = 6 + nv + 4 * j) ∨ (u = 3 + nv + 4 * j ∧ v = 4 + nv + 4 * j) ∨ (u = 3 + nv + 4 * j ∧ v = 6 + nv + 4 * j) ∨ (u = 4 + nv + 4 * j ∧ v = 5 + nv + 4 * j)));
    (∀ u v : ℕ, u < n → v < n → (PEqualNP.UniformTemplate.adj m u v = true ↔ (e u v ∨ e v u))) →
    ∀ (j : ℕ) (t : ℕ × ℕ × ℕ), cl[j]? = some t →
      ∀ u : ℕ, u < n →
        (PEqualNP.UniformTemplate.adj m (3 + nv + 4 * j) u = true ↔ (u = t.2.1 ∨ u = t.2.2 ∨ u = 4 + nv + 4 * j ∨ u = 6 + nv + 4 * j)) ∧
        (PEqualNP.UniformTemplate.adj m (4 + nv + 4 * j) u = true ↔ (u = t.1 ∨ u = t.2.2 ∨ u = 3 + nv + 4 * j ∨ u = 5 + nv + 4 * j)) ∧
        (PEqualNP.UniformTemplate.adj m (5 + nv + 4 * j) u = true ↔ (u = t.1 ∨ u = t.2.1 ∨ u = 4 + nv + 4 * j)) ∧
        (PEqualNP.UniformTemplate.adj m (6 + nv + 4 * j) u = true ↔ (u = t.1 ∨ u = t.2.1 ∨ u = 3 + nv + 4 * j))
  ) := by
  intro nv cl m hcl n e hadj j t hjt u hu
  have hjlen : j < cl.length := (List.getElem?_eq_some_iff.mp hjt).1
  have hbt := hcl t (List.mem_of_getElem? hjt)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hadj _ _ (by omega) hu]
    constructor
    · intro h0
      simp only [e] at h0
      rcases h0 with (h | ⟨j2, t2, hj2, h⟩) | (h | ⟨j2, t2, hj2, h⟩)
      · omega
      · have hb := hcl t2 (List.mem_of_getElem? hj2)
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (first
          | omega
          | (have hj : j2 = j := by omega
             subst hj
             rw [hjt] at hj2
             cases hj2
             omega))
      · omega
      · have hb := hcl t2 (List.mem_of_getElem? hj2)
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (first
          | omega
          | (have hj : j2 = j := by omega
             subst hj
             rw [hjt] at hj2
             cases hj2
             omega))
    · intro hu'
      simp only [e]
      rcases hu' with hu' | hu' | hu' | hu' <;> first
        | (right; right; exact ⟨j, t, hjt, by omega⟩)
        | (left; right; exact ⟨j, t, hjt, by omega⟩)
  · rw [hadj _ _ (by omega) hu]
    constructor
    · intro h0
      simp only [e] at h0
      rcases h0 with (h | ⟨j2, t2, hj2, h⟩) | (h | ⟨j2, t2, hj2, h⟩)
      · omega
      · have hb := hcl t2 (List.mem_of_getElem? hj2)
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (first
          | omega
          | (have hj : j2 = j := by omega
             subst hj
             rw [hjt] at hj2
             cases hj2
             omega))
      · omega
      · have hb := hcl t2 (List.mem_of_getElem? hj2)
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (first
          | omega
          | (have hj : j2 = j := by omega
             subst hj
             rw [hjt] at hj2
             cases hj2
             omega))
    · intro hu'
      simp only [e]
      rcases hu' with hu' | hu' | hu' | hu' <;> first
        | (right; right; exact ⟨j, t, hjt, by omega⟩)
        | (left; right; exact ⟨j, t, hjt, by omega⟩)
  · rw [hadj _ _ (by omega) hu]
    constructor
    · intro h0
      simp only [e] at h0
      rcases h0 with (h | ⟨j2, t2, hj2, h⟩) | (h | ⟨j2, t2, hj2, h⟩)
      · omega
      · have hb := hcl t2 (List.mem_of_getElem? hj2)
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (first
          | omega
          | (have hj : j2 = j := by omega
             subst hj
             rw [hjt] at hj2
             cases hj2
             omega))
      · omega
      · have hb := hcl t2 (List.mem_of_getElem? hj2)
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (first
          | omega
          | (have hj : j2 = j := by omega
             subst hj
             rw [hjt] at hj2
             cases hj2
             omega))
    · intro hu'
      simp only [e]
      rcases hu' with hu' | hu' | hu' | hu' <;> first
        | (right; right; exact ⟨j, t, hjt, by omega⟩)
        | (left; right; exact ⟨j, t, hjt, by omega⟩)
  · rw [hadj _ _ (by omega) hu]
    constructor
    · intro h0
      simp only [e] at h0
      rcases h0 with (h | ⟨j2, t2, hj2, h⟩) | (h | ⟨j2, t2, hj2, h⟩)
      · omega
      · have hb := hcl t2 (List.mem_of_getElem? hj2)
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (first
          | omega
          | (have hj : j2 = j := by omega
             subst hj
             rw [hjt] at hj2
             cases hj2
             omega))
      · omega
      · have hb := hcl t2 (List.mem_of_getElem? hj2)
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (first
          | omega
          | (have hj : j2 = j := by omega
             subst hj
             rw [hjt] at hj2
             cases hj2
             omega))
    · intro hu'
      simp only [e]
      rcases hu' with hu' | hu' | hu' | hu' <;> first
        | (right; right; exact ⟨j, t, hjt, by omega⟩)
        | (left; right; exact ⟨j, t, hjt, by omega⟩)
