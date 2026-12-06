import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25558 : ∀ (nv : ℕ) (cl : List (ℕ × ℕ × ℕ)) (m : ℕ),
  (∀ t ∈ cl, t.1 < nv ∧ t.2.1 < nv ∧ t.2.2 < nv) →
  let n : ℕ := 1 + 2 * nv + 2 * cl.length;
  let e : ℕ → ℕ → Prop := fun u v =>
    (u = 0 ∧ 1 ≤ v ∧ v ≤ 2 * nv) ∨
    (∃ i : ℕ, i < nv ∧ u = 1 + 2 * i ∧ v = 2 + 2 * i) ∨
    (∃ j : ℕ, ∃ t : ℕ × ℕ × ℕ, cl[j]? = some t ∧
      ((u = 1 + 2 * nv + 2 * j ∧ v = 2 + 2 * nv + 2 * j) ∨
       (v = 1 + 2 * nv + 2 * j ∧ (u = 1 + 2 * t.1 ∨ u = 2 + 2 * t.2.1)) ∨
       (v = 2 + 2 * nv + 2 * j ∧ (u = 2 + 2 * t.2.1 ∨ u = 1 + 2 * t.2.2))));
  (∀ u v : ℕ, u < n → v < n → (PEqualNP.UniformTemplate.adj m u v = true ↔ (e u v ∨ e v u))) →
  ∀ u : ℕ, u < n → u ≠ 0 → PEqualNP.UniformTemplate.adj m 0 u = false →
    1 + 2 * nv ≤ u ∧
    ∃! v : ℕ, v < n ∧ v ≠ 0 ∧ PEqualNP.UniformTemplate.adj m 0 v = false ∧
      PEqualNP.UniformTemplate.adj m u v = true := by
  intro nv cl m hcl n e hadj u hu hu0 hu0f
  have hn : n = 1 + 2 * nv + 2 * cl.length := rfl
  have hmem : ∀ (j : ℕ) (t : ℕ × ℕ × ℕ), cl[j]? = some t → t.1 < nv ∧ t.2.1 < nv ∧ t.2.2 < nv :=
    fun j t h => hcl t (List.mem_of_getElem? h)
  have cls : ∀ a b, e a b → (a = 0 ∧ 1 ≤ b ∧ b ≤ 2 * nv) ∨ (1 ≤ a ∧ a ≤ 2 * nv ∧ 1 ≤ b ∧ b ≤ 2 * nv) ∨
      (∃ j, a = 1 + 2 * nv + 2 * j ∧ b = 2 + 2 * nv + 2 * j) ∨ (1 ≤ a ∧ a ≤ 2 * nv ∧ 1 + 2 * nv ≤ b) := by
    intro a b h
    simp only [e] at h
    rcases h with h | ⟨i, hi, h1, h2⟩ | ⟨j, t, ht, h⟩
    · exact Or.inl h
    · right; left; omega
    · obtain ⟨b1, b2, b3⟩ := hmem j t ht
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
      · exact Or.inr (Or.inr (Or.inl ⟨j, h1, h2⟩))
      all_goals (right; right; right; omega)
  have adjF : ∀ a b, a < n → b < n → ¬ (e a b ∨ e b a) → PEqualNP.UniformTemplate.adj m a b = false := by
    intro a b ha hb h
    cases hab : PEqualNP.UniformTemplate.adj m a b
    · rfl
    · exact absurd ((hadj a b ha hb).1 hab) h
  have adjT : ∀ a b, a < n → b < n → (e a b ∨ e b a) → PEqualNP.UniformTemplate.adj m a b = true :=
    fun a b ha hb h => (hadj a b ha hb).2 h
  have hv : ∀ v, v < n → v ≠ 0 → PEqualNP.UniformTemplate.adj m 0 v = false → 1 + 2 * nv ≤ v := by
    intro v hvn hv0 hf
    by_contra hlt
    have h0 : e 0 v := by
      simp only [e]
      exact Or.inl ⟨by trivial, by omega, by omega⟩
    have := adjT 0 v (by omega) hvn (Or.inl h0)
    rw [hf] at this
    exact Bool.false_ne_true this
  have nn0 : ∀ w, 1 + 2 * nv ≤ w → w < n → PEqualNP.UniformTemplate.adj m 0 w = false := by
    intro w hw1 hw2
    apply adjF 0 w (by omega) hw2
    rintro (h | h)
    · rcases cls 0 w h with h' | h' | ⟨j, h1, h2⟩ | h' <;> omega
    · rcases cls w 0 h with h' | h' | ⟨j, h1, h2⟩ | h' <;> omega
  have pair : ∀ a b, 1 + 2 * nv ≤ a → 1 + 2 * nv ≤ b → (e a b ∨ e b a) →
      ∃ j, (a = 1 + 2 * nv + 2 * j ∧ b = 2 + 2 * nv + 2 * j) ∨
        (b = 1 + 2 * nv + 2 * j ∧ a = 2 + 2 * nv + 2 * j) := by
    intro a b ha hb h
    rcases h with h | h
    · rcases cls a b h with h' | h' | ⟨j, h1, h2⟩ | h'
      all_goals first | (exfalso; omega) | exact ⟨j, by omega⟩
    · rcases cls b a h with h' | h' | ⟨j, h1, h2⟩ | h'
      all_goals first | (exfalso; omega) | exact ⟨j, by omega⟩
  have low := hv u hu hu0 hu0f
  apply And.intro low
  obtain ⟨j, hj⟩ : ∃ j, u = 1 + 2 * nv + 2 * j ∨ u = 2 + 2 * nv + 2 * j :=
    ⟨(u - (1 + 2 * nv)) / 2, by omega⟩
  have hjl : j < cl.length := by omega
  have hcj : cl[j]? = some cl[j] := List.getElem?_eq_getElem hjl
  rcases hj with hj | hj
  · have hE : e u (2 + 2 * nv + 2 * j) := by
      simp only [e]
      exact Or.inr (Or.inr ⟨j, cl[j], hcj, Or.inl ⟨hj, rfl⟩⟩)
    apply ExistsUnique.intro (2 + 2 * nv + 2 * j) ⟨by omega, by omega, nn0 (2 + 2 * nv + 2 * j) (by omega) (by omega),
      adjT u (2 + 2 * nv + 2 * j) hu (by omega) (Or.inl hE)⟩
    rintro v ⟨hvn, hv0, hvf, hvt⟩
    have hv1 := hv v hvn hv0 hvf
    obtain ⟨j', hj'⟩ := pair u v low hv1 ((hadj u v hu hvn).1 hvt)
    omega
  · have hE : e (1 + 2 * nv + 2 * j) u := by
      simp only [e]
      exact Or.inr (Or.inr ⟨j, cl[j], hcj, Or.inl ⟨rfl, hj⟩⟩)
    apply ExistsUnique.intro (1 + 2 * nv + 2 * j) ⟨by omega, by omega, nn0 (1 + 2 * nv + 2 * j) (by omega) (by omega),
      adjT u (1 + 2 * nv + 2 * j) hu (by omega) (Or.inr hE)⟩
    rintro v ⟨hvn, hv0, hvf, hvt⟩
    have hv1 := hv v hvn hv0 hvf
    obtain ⟨j', hj'⟩ := pair u v low hv1 ((hadj u v hu hvn).1 hvt)
    omega
