import Mathlib
import PEqualNP.Defs

set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_24936 : (
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (∀ x y z, adj x y = true → adj y z = true → adj x z = false) →
    ∀ a b d e : Fin n, a ≠ b → d ≠ e →
      (∃ f : Fin 4 → Fin n, ∀ x y, x ≠ y →
        (adj (f x) (f y) = true ∨ (f x = a ∧ f y = b) ∨ (f x = b ∧ f y = a) ∨ (f x = d ∧ f y = e) ∨ (f x = e ∧ f y = d))) →
      adj a d = true ∧ adj a e = true ∧ adj b d = true ∧ adj b e = true
  ) := by
  intro n adj hsym hloop htri a b d e hab hde ⟨f, hf⟩
  have inj : ∀ x y, x ≠ y → f x ≠ f y := by
    intro x y hxy heq
    rcases hf x y hxy with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [heq, hloop] at h; exact Bool.false_ne_true h
    · exact hab (h1.symm.trans (heq ▸ h2))
    · exact hab ((heq ▸ h2).symm.trans h1)
    · exact hde (h1.symm.trans (heq ▸ h2))
    · exact hde ((heq ▸ h2).symm.trans h1)
  have P : ∀ x y, x ≠ y →
      (adj (f x) (f y) = true ∧ adj (f y) (f x) = true) ∨ (f x = a ∧ f y = b) ∨ (f x = b ∧ f y = a) ∨
        (f x = d ∧ f y = e) ∨ (f x = e ∧ f y = d) := by
    intro x y hxy
    rcases hf x y hxy with h | h
    · exact Or.inl ⟨h, by rw [hsym]; exact h⟩
    · exact Or.inr h
  have T : ∀ x y z, ¬ (adj (f x) (f y) = true ∧ adj (f y) (f z) = true ∧ adj (f x) (f z) = true) := by
    rintro x y z ⟨h1, h2, h3⟩
    rw [htri _ _ _ h1 h2] at h3; exact Bool.false_ne_true h3
  have i01 := inj 0 1 (by decide); have i02 := inj 0 2 (by decide); have i03 := inj 0 3 (by decide)
  have i12 := inj 1 2 (by decide); have i13 := inj 1 3 (by decide); have i23 := inj 2 3 (by decide)
  have t012 := T 0 1 2; have t013 := T 0 1 3; have t023 := T 0 2 3; have t123 := T 1 2 3
  have p01 := P 0 1 (by decide); have p02 := P 0 2 (by decide); have p03 := P 0 3 (by decide)
  have p12 := P 1 2 (by decide); have p13 := P 1 3 (by decide); have p23 := P 2 3 (by decide)
  clear P T inj hf hsym hloop htri
  generalize f 0 = w0 at *
  generalize f 1 = w1 at *
  generalize f 2 = w2 at *
  generalize f 3 = w3 at *
  clear f
  rcases p01 with ⟨e01, e10⟩ | ⟨h01a, h01b⟩ | ⟨h01a, h01b⟩ | ⟨h01a, h01b⟩ | ⟨h01a, h01b⟩ <;>
  rcases p23 with ⟨e23, e32⟩ | ⟨h23a, h23b⟩ | ⟨h23a, h23b⟩ | ⟨h23a, h23b⟩ | ⟨h23a, h23b⟩ <;>
  rcases p02 with ⟨e02, e20⟩ | ⟨h02a, h02b⟩ | ⟨h02a, h02b⟩ | ⟨h02a, h02b⟩ | ⟨h02a, h02b⟩ <;>
  try (subst_vars; simp_all; done)
  all_goals
  rcases p13 with ⟨e13, e31⟩ | ⟨h13a, h13b⟩ | ⟨h13a, h13b⟩ | ⟨h13a, h13b⟩ | ⟨h13a, h13b⟩ <;>
  try (subst_vars; simp_all; done)
  all_goals
  rcases p03 with ⟨e03, e30⟩ | ⟨h03a, h03b⟩ | ⟨h03a, h03b⟩ | ⟨h03a, h03b⟩ | ⟨h03a, h03b⟩ <;>
  try (subst_vars; simp_all; done)
  all_goals
  rcases p12 with ⟨e12, e21⟩ | ⟨h12a, h12b⟩ | ⟨h12a, h12b⟩ | ⟨h12a, h12b⟩ | ⟨h12a, h12b⟩ <;>
  subst_vars <;> simp_all
