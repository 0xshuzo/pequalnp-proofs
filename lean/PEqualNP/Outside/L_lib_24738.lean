import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24738 : (∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (a : Fin n), 1 ≤ k →
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  (∀ v, v ≠ a → adj a v = true) →
  ((∃ c : Fin n → Fin (k + 1), ∀ u v, adj u v = true → c u ≠ c v) ↔
   ∃ c : Fin n → Fin k, ∀ u v, u ≠ a → v ≠ a → adj u v = true → c u ≠ c v)) := by
  intro n k adj a hk _hsym hirr hdom
  constructor
  ·

    rintro ⟨c, hc⟩
    have hne : ∀ v, v ≠ a → (c v : ℕ) ≠ (c a : ℕ) := by
      intro v hv h
      exact (hc a v (hdom v hv)) (Fin.ext h).symm
    refine ⟨fun v => ⟨if (c v : ℕ) < (c a : ℕ) then (c v : ℕ) else (c v : ℕ) - 1, ?_⟩, ?_⟩
    · have h1 := (c v).isLt
      have h2 := (c a).isLt
      split <;> omega
    · intro u v hu hv huv
      have e1 : (c u : ℕ) ≠ (c v : ℕ) := fun h => (hc u v huv) (Fin.ext h)
      have e2 := hne u hu
      have e3 := hne v hv
      apply Fin.ne_of_val_ne
      show (if (c u : ℕ) < (c a : ℕ) then (c u : ℕ) else (c u : ℕ) - 1)
          ≠ (if (c v : ℕ) < (c a : ℕ) then (c v : ℕ) else (c v : ℕ) - 1)
      split_ifs <;> omega
  ·
    rintro ⟨c, hc⟩
    refine ⟨fun v => if v = a then ⟨k, by omega⟩
      else ⟨(c v : ℕ), by have := (c v).isLt; omega⟩, ?_⟩
    intro u v huv
    have hne : u ≠ v := by
      intro h
      rw [h, hirr v] at huv
      exact Bool.false_ne_true huv
    apply Fin.ne_of_val_ne
    dsimp only
    split_ifs with h1 h2 h2
    · exact absurd (h1.trans h2.symm) hne
    · have := (c v).isLt
      show k ≠ (c v : ℕ)
      omega
    · have := (c u).isLt
      show (c u : ℕ) ≠ k
      omega
    · exact fun h => (hc u v h1 h2 huv) (Fin.ext h)
