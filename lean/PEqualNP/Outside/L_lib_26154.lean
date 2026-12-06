import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26154 : (∀ (N : List (List ℕ)) (u v x : ℕ) (B : ℕ → Prop),
  (∀ q : ℕ → ℕ, q 0 = v → (∀ i : ℕ, q (i + 1) ∈ N.getD (q i) []) → (∀ i : ℕ, q i ≠ u) →
     ∀ b : ℕ, B b → ∃ i : ℕ, q i = b) →
  (∀ p : ℕ → ℕ, p 0 = u → (∀ i : ℕ, p (i + 1) ∈ N.getD (p i) []) → (∀ i : ℕ, ¬ B (p i)) →
     ∃ i : ℕ, p i = x) →
  ∀ p q : ℕ → ℕ, p 0 = u → q 0 = v →
    (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) → (∀ i j : ℕ, p i ≠ q j) →
    ∃ i : ℕ, p i = x) := by
  intro N u v x B hq hp p q hp0 hq0 hstep hdisj
  have hqu : ∀ i : ℕ, q i ≠ u := fun i hi => hdisj 0 i (hp0.trans hi.symm)
  have hqB : ∀ b : ℕ, B b → ∃ i : ℕ, q i = b := hq q hq0 (fun i => (hstep i).2) hqu
  have hpB : ∀ i : ℕ, ¬ B (p i) := fun i hBi => by
    obtain ⟨j, hj⟩ := hqB (p i) hBi
    exact hdisj i j hj.symm
  exact hp p hp0 (fun i => (hstep i).1) hpB
