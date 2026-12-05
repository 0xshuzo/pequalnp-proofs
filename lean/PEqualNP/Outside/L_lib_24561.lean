import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24561 : (∀ (n m : ℕ), PEqualNP.UniformTemplate.threeCol n m = true →
  ∃ c : Fin n → Fin 3, ∀ u v : Fin n,
    PEqualNP.UniformTemplate.adj m u.val v.val = true → c u ≠ c v) := by
  intro n m h
  unfold PEqualNP.UniformTemplate.threeCol at h
  rw [List.any_eq_true] at h
  obtain ⟨c, _, hc⟩ := h
  refine ⟨fun u => ⟨PEqualNP.UniformTemplate.dig 3 c (u.val + 1),
    Nat.mod_lt _ (by decide)⟩, ?_⟩
  intro u v hadj heq
  rw [List.all_eq_true] at hc
  have hu := hc u.val (List.mem_range.mpr u.isLt)
  rw [List.all_eq_true] at hu
  have huv := hu v.val (List.mem_range.mpr v.isLt)
  have hdig := congrArg Fin.val heq
  simp only at hdig
  rw [hadj, hdig] at huv
  simp at huv
