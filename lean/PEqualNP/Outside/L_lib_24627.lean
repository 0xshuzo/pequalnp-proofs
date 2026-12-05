import Mathlib

theorem PEqualNP.Outside.L_lib_24627 :
∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
  (∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) →
  (∀ a b : Fin n, a ≠ b → adj a b = false →
    ¬ ∃ c : Fin n → Fin 3, ∀ u v : Fin n,
      (if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else adj u v) = true → c u ≠ c v) →
  ∀ x y z, adj x y = false → adj y z = false → adj x z = false := by
  intro n adj hc0 hmax x y z hxy hyz
  obtain ⟨c, hc⟩ := hc0
  have same : ∀ a b, a ≠ b → adj a b = false → c a = c b := by
    intro a b hab hadj
    by_contra hne
    apply hmax a b hab hadj
    refine ⟨c, fun u v huv => ?_⟩
    split_ifs at huv with h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne
      · exact Ne.symm hne
    · exact hc u v huv
  by_contra hxz
  have hxz' : adj x z = true := by simpa using hxz
  have hxy_ne : x ≠ y := by
    rintro rfl
    rw [hyz] at hxz'
    exact Bool.false_ne_true hxz'
  have hyz_ne : y ≠ z := by
    rintro rfl
    rw [hxy] at hxz'
    exact Bool.false_ne_true hxz'
  exact hc x z hxz' ((same x y hxy_ne hxy).trans (same y z hyz_ne hyz))
