import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25337 :
∀ (nv : ℕ) (cl : List (ℕ × ℕ × ℕ)) (m : ℕ),
  (∀ t ∈ cl, t.1 < 3 + nv ∧ t.2.1 < 3 + nv ∧ t.2.2 < 3 + nv ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) →
  let n : ℕ := 3 + nv + 4 * cl.length;
  let e : ℕ → ℕ → Prop := fun u v =>
    (u < v ∧ v < 3) ∨
    (∃ j : ℕ, ∃ t : ℕ × ℕ × ℕ, cl[j]? = some t ∧
      ((u = t.2.1 ∧ v = 3 + nv + 4 * j) ∨ (u = t.2.2 ∧ v = 3 + nv + 4 * j) ∨ (u = t.1 ∧ v = 4 + nv + 4 * j) ∨ (u = t.2.2 ∧ v = 4 + nv + 4 * j) ∨ (u = t.1 ∧ v = 5 + nv + 4 * j) ∨ (u = t.2.1 ∧ v = 5 + nv + 4 * j) ∨ (u = t.1 ∧ v = 6 + nv + 4 * j) ∨ (u = t.2.1 ∧ v = 6 + nv + 4 * j) ∨ (u = 3 + nv + 4 * j ∧ v = 4 + nv + 4 * j) ∨ (u = 3 + nv + 4 * j ∧ v = 6 + nv + 4 * j) ∨ (u = 4 + nv + 4 * j ∧ v = 5 + nv + 4 * j)));
  (∀ u v : ℕ, u < n → v < n → (PEqualNP.UniformTemplate.adj m u v = true ↔ (e u v ∨ e v u))) →
  ∀ (j : ℕ) (t : ℕ × ℕ × ℕ), cl[j]? = some t →
    6 + nv + 4 * j < n ∧
    PEqualNP.UniformTemplate.adj m t.2.1 (3 + nv + 4 * j) = true ∧
    PEqualNP.UniformTemplate.adj m t.2.2 (3 + nv + 4 * j) = true ∧
    PEqualNP.UniformTemplate.adj m t.1 (4 + nv + 4 * j) = true ∧
    PEqualNP.UniformTemplate.adj m t.2.2 (4 + nv + 4 * j) = true ∧
    PEqualNP.UniformTemplate.adj m t.1 (5 + nv + 4 * j) = true ∧
    PEqualNP.UniformTemplate.adj m t.2.1 (5 + nv + 4 * j) = true ∧
    PEqualNP.UniformTemplate.adj m t.1 (6 + nv + 4 * j) = true ∧
    PEqualNP.UniformTemplate.adj m t.2.1 (6 + nv + 4 * j) = true ∧
    PEqualNP.UniformTemplate.adj m (3 + nv + 4 * j) (4 + nv + 4 * j) = true ∧
    PEqualNP.UniformTemplate.adj m (3 + nv + 4 * j) (6 + nv + 4 * j) = true ∧
    PEqualNP.UniformTemplate.adj m (4 + nv + 4 * j) (5 + nv + 4 * j) = true := by
  intro nv cl m hcl
  dsimp only
  intro hadj j t h
  obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨h1, h2, h3, _, _, _⟩ := hcl t (List.mem_of_getElem? h)
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hadj _ _ (by omega) (by omega)).2 (Or.inl (Or.inr ⟨j, t, h, Or.inl ⟨rfl, rfl⟩⟩))
  · exact (hadj _ _ (by omega) (by omega)).2 (Or.inl (Or.inr ⟨j, t, h, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))
  · exact (hadj _ _ (by omega) (by omega)).2 (Or.inl (Or.inr ⟨j, t, h, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩))
  · exact (hadj _ _ (by omega) (by omega)).2 (Or.inl (Or.inr ⟨j, t, h, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩))
  · exact (hadj _ _ (by omega) (by omega)).2 (Or.inl (Or.inr ⟨j, t, h, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩))
  · exact (hadj _ _ (by omega) (by omega)).2 (Or.inl (Or.inr ⟨j, t, h, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))⟩))
  · exact (hadj _ _ (by omega) (by omega)).2 (Or.inl (Or.inr ⟨j, t, h, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))⟩))
  · exact (hadj _ _ (by omega) (by omega)).2 (Or.inl (Or.inr ⟨j, t, h, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))⟩))
  · exact (hadj _ _ (by omega) (by omega)).2 (Or.inl (Or.inr ⟨j, t, h, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))⟩))
  · exact (hadj _ _ (by omega) (by omega)).2 (Or.inl (Or.inr ⟨j, t, h, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))⟩))
  · exact (hadj _ _ (by omega) (by omega)).2 (Or.inl (Or.inr ⟨j, t, h, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))))))⟩))
