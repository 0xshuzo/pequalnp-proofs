import PEqualNP.Defs

open PEqualNP.UniformTemplate

theorem PEqualNP.Outside.L_lib_24990 : (∀ (n m a b c d : ℕ), a < n → b < n → c < n → d < n →
  PEqualNP.UniformTemplate.adj m a b = true → PEqualNP.UniformTemplate.adj m a c = true → PEqualNP.UniformTemplate.adj m a d = true →
  PEqualNP.UniformTemplate.adj m b c = true → PEqualNP.UniformTemplate.adj m b d = true → PEqualNP.UniformTemplate.adj m c d = true →
  PEqualNP.UniformTemplate.threeCol n m = false) := by
  intro n m a b c d ha hb hc hd hab hac had hbc hbd hcd
  cases h : threeCol n m with
  | false => rfl
  | true =>
    simp only [threeCol, List.any_eq_true, List.all_eq_true, List.mem_range] at h
    obtain ⟨code, _, valid⟩ := h
    let color (v : ℕ) : Fin 3 := ⟨dig 3 code (v + 1), Nat.mod_lt _ (by decide)⟩
    have sep {u v : ℕ} (hu : u < n) (hv : v < n) (edge : adj m u v = true) :
        color u ≠ color v := by
      intro eq
      have same : dig 3 code (u + 1) = dig 3 code (v + 1) := congrArg Fin.val eq
      simpa [edge, same] using valid u hu v hv
    have pigeon : ∀ w x y z : Fin 3,
        w ≠ x → w ≠ y → w ≠ z → x ≠ y → x ≠ z → y ≠ z → False := by
      intro w x y z
      simp only [Ne, Fin.ext_iff]
      omega
    exact (pigeon _ _ _ _ (sep ha hb hab) (sep ha hc hac) (sep ha hd had)
      (sep hb hc hbc) (sep hb hd hbd) (sep hc hd hcd)).elim
