import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24572 :
    ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → Bool),
      (∀ x y, adj x y = adj y x) → (∀ x, adj x x = false) →
      (∃ b : Fin n → Bool, ∀ x y, adj x y = true → b x ≠ b y) →
      ∃ K : Finset (Fin n),
        (∀ x y, x ∈ K → adj x y = true → c x ≠ c y → y ∈ K) ∧
        ∀ x y, adj x y = true →
          (if x ∈ K then !(c x) else c x) ≠ (if y ∈ K then !(c y) else c y) := by
  intro n adj c _ _ ⟨b, hb⟩
  refine ⟨Finset.univ.filter (fun v => c v ≠ b v), ?_, ?_⟩
  · intro x y hx hadj hcxy
    have hxb : c x ≠ b x := (Finset.mem_filter.mp hx).2
    have hbxy : b x ≠ b y := hb x y hadj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩
    cases hcx : c x <;> cases hcy : c y <;> cases hbx : b x <;> cases hby : b y <;> simp_all
  · intro x y hadj
    have hflip : ∀ v, (if v ∈ Finset.univ.filter (fun w => c w ≠ b w) then !(c v) else c v) = b v := by
      intro v
      by_cases h : c v ≠ b v
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, h, ite_true]
        cases hcv : c v <;> cases hbv : b v <;> simp_all
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, h, ite_false]
        exact not_ne_iff.mp h
    rw [hflip x, hflip y]
    exact hb x y hadj
