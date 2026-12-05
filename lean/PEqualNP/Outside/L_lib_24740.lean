import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24740 : (
  ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (b : Fin n → Bool) (p : Fin (k + 1) → Fin n),
    (∀ u v, adj u v = true → b u ≠ b v) →
    (∀ i : Fin k, adj (p i.castSucc) (p i.succ) = true) →
    (b (p 0) = b (p (Fin.last k)) ↔ Even k)
  ) := by
  intro n k adj b p hcol hwalk
  have key : ∀ i : ℕ, ∀ hi : i < k + 1, (b (p 0) = b (p ⟨i, hi⟩) ↔ Even i) := by
    intro i
    induction i with
    | zero => intro hi; simp
    | succ j ih =>
      intro hi
      have hj : j < k := by omega
      have h1 := hwalk ⟨j, hj⟩
      have e1 : (⟨j, hj⟩ : Fin k).castSucc = ⟨j, by omega⟩ := rfl
      have e2 : (⟨j, hj⟩ : Fin k).succ = ⟨j + 1, hi⟩ := rfl
      rw [e1, e2] at h1
      have hne := hcol _ _ h1
      have ih' := ih (by omega)
      rw [Nat.even_add_one, ← ih']
      constructor
      · intro h h'
        exact hne (h' ▸ h ▸ rfl)
      · intro h
        cases hb0 : b (p 0) <;> cases hbj : b (p ⟨j, by omega⟩) <;>
          cases hbs : b (p ⟨j + 1, hi⟩) <;> simp_all
  have := key k (by omega)
  simpa [Fin.last] using this
