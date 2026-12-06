import Mathlib.Tactic.Linarith
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_457

theorem zero_of_admissible
    (E : List (Fin 3 × Fin 3)) (hE : E = [(0, 1), (0, 2), (1, 2)])
    (τ : Fin 3 × Fin 3 → Finset (Fin 3) → Fin 3)
    (hτ : ∀ e ∈ E, ∀ I : Finset (Fin 3), (∀ f ∈ E, ¬ (f.1 ∈ I ∧ f.2 ∈ I)) →
      (τ e I = e.1 ∨ τ e I = e.2) ∧ τ e I ∉ I)
    (c : Fin 3 × Fin 3 → ℚ)
    (hc : ∀ I : Finset (Fin 3), (∀ f ∈ E, ¬ (f.1 ∈ I ∧ f.2 ∈ I)) →
      ∀ v : Fin 3, ((E.filter (fun e => τ e I = v)).map c).sum = 0) :
    ∀ e ∈ E, c e = 0 := by
  subst hE
  have hI0 : ∀ f ∈ ([(0, 1), (0, 2), (1, 2)] : List (Fin 3 × Fin 3)), ¬ (f.1 ∈ ({0} : Finset (Fin 3)) ∧ f.2 ∈ ({0} : Finset (Fin 3))) := by decide
  have hI1 : ∀ f ∈ ([(0, 1), (0, 2), (1, 2)] : List (Fin 3 × Fin 3)), ¬ (f.1 ∈ ({1} : Finset (Fin 3)) ∧ f.2 ∈ ({1} : Finset (Fin 3))) := by decide
  have hI2 : ∀ f ∈ ([(0, 1), (0, 2), (1, 2)] : List (Fin 3 × Fin 3)), ¬ (f.1 ∈ ({2} : Finset (Fin 3)) ∧ f.2 ∈ ({2} : Finset (Fin 3))) := by decide
  have t0_01 := hτ (0, 1) (by decide) {0} hI0
  have t0_02 := hτ (0, 2) (by decide) {0} hI0
  have t0_12 := hτ (1, 2) (by decide) {0} hI0
  have c0_1 := hc {0} hI0 1
  have c0_2 := hc {0} hI0 2
  have t1_01 := hτ (0, 1) (by decide) {1} hI1
  have t1_02 := hτ (0, 2) (by decide) {1} hI1
  have t1_12 := hτ (1, 2) (by decide) {1} hI1
  have c1_0 := hc {1} hI1 0
  have c1_2 := hc {1} hI1 2
  have t2_01 := hτ (0, 1) (by decide) {2} hI2
  have t2_02 := hτ (0, 2) (by decide) {2} hI2
  have t2_12 := hτ (1, 2) (by decide) {2} hI2
  have c2_0 := hc {2} hI2 0
  have c2_1 := hc {2} hI2 1
  have h01_0 : τ (0, 1) {0} = 1 := by rcases t0_01 with ⟨h | h, hn⟩ <;> [simp [h] at hn; exact h]
  have h02_0 : τ (0, 2) {0} = 2 := by rcases t0_02 with ⟨h | h, hn⟩ <;> [simp [h] at hn; exact h]
  have h12_0 : τ (1, 2) {0} = 1 ∨ τ (1, 2) {0} = 2 := t0_12.1
  have h01_1 : τ (0, 1) {1} = 0 := by rcases t1_01 with ⟨h | h, hn⟩ <;> [exact h; simp [h] at hn]
  have h12_1 : τ (1, 2) {1} = 2 := by rcases t1_12 with ⟨h | h, hn⟩ <;> [simp [h] at hn; exact h]
  have h02_1 : τ (0, 2) {1} = 0 ∨ τ (0, 2) {1} = 2 := t1_02.1
  have h02_2 : τ (0, 2) {2} = 0 := by rcases t2_02 with ⟨h | h, hn⟩ <;> [exact h; simp [h] at hn]
  have h12_2 : τ (1, 2) {2} = 1 := by rcases t2_12 with ⟨h | h, hn⟩ <;> [exact h; simp [h] at hn]
  have h01_2 : τ (0, 1) {2} = 0 ∨ τ (0, 1) {2} = 1 := t2_01.1
  simp only [List.filter_cons, List.filter_nil] at c0_1 c0_2 c1_0 c1_2 c2_0 c2_1
  rcases h12_0 with h12a | h12a <;> rcases h02_1 with h02a | h02a <;> rcases h01_2 with h01a | h01a <;>
    simp [h01_0, h02_0, h12a, h01_1, h12_1, h02a, h02_2, h12_2, h01a] at c0_1 c0_2 c1_0 c1_2 c2_0 c2_1 <;>
    {
      have z01 : c (0, 1) = 0 := by linarith
      have z02 : c (0, 2) = 0 := by linarith
      have z12 : c (1, 2) = 0 := by linarith
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> assumption
    }

end PEqualNP.Outside.L_meta_457

theorem PEqualNP.Outside.L_meta_457 :
    ∀ E : List (Fin 3 × Fin 3), E = [(0, 1), (0, 2), (1, 2)] → ∀ τ : Fin 3 × Fin 3 → Finset (Fin 3) → Fin 3, (∀ e ∈ E, ∀ I : Finset (Fin 3), (∀ f ∈ E, ¬ (f.1 ∈ I ∧ f.2 ∈ I)) → (τ e I = e.1 ∨ τ e I = e.2) ∧ τ e I ∉ I) → ∀ c : Fin 3 × Fin 3 → ℚ, (∀ I : Finset (Fin 3), (∀ f ∈ E, ¬ (f.1 ∈ I ∧ f.2 ∈ I)) → ∀ v : Fin 3, ((E.filter (fun e => τ e I = v)).map c).sum = 0) → ∀ e ∈ E, c e = 0 :=
  PEqualNP.Outside.L_meta_457.zero_of_admissible
