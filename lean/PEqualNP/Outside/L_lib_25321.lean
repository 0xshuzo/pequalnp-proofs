import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25321 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (a b : Fin n),
  let q : Fin n → Fin n := fun x => if x = b then a else x
  let adjQ : Fin n → Fin n → Prop := fun x y => ∃ u v : Fin n, q u = x ∧ q v = y ∧ adj u v = true
  ((∀ x, ¬ adjQ x x) ↔ ((∀ u, adj u u = false) ∧ adj a b = false ∧ adj b a = false)) := by
  intro n adj a b q adjQ
  have hqa : q a = a := by simp only [q]; split <;> rfl
  have hqb : q b = a := by simp [q]
  constructor
  · intro h
    refine ⟨fun u => ?_, ?_, ?_⟩
    · by_contra hu
      exact h (q u) ⟨u, u, rfl, rfl, by simpa using hu⟩
    · by_contra hab
      exact h a ⟨a, b, hqa, hqb, by simpa using hab⟩
    · by_contra hba
      exact h a ⟨b, a, hqb, hqa, by simpa using hba⟩
  · rintro ⟨h1, h2, h3⟩ x ⟨u, v, hu, hv, huv⟩
    simp only [q] at hu hv
    by_cases hub : u = b <;> by_cases hvb : v = b <;> simp_all
