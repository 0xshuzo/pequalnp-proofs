import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_505

open PEqualNP.MetaComplexity

def vars {n : ℕ} : DMFormula n → Finset (Fin n)
  | DMFormula.lit i _ => {i}
  | DMFormula.and φ ψ => vars φ ∪ vars ψ
  | DMFormula.or φ ψ => vars φ ∪ vars ψ

theorem vars_card {n : ℕ} (φ : DMFormula n) : (vars φ).card ≤ φ.leaves := by
  induction φ with
  | lit i b => simp [vars, DMFormula.leaves]
  | and φ ψ ih1 ih2 =>
    simp only [vars, DMFormula.leaves]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add ih1 ih2)
  | or φ ψ ih1 ih2 =>
    simp only [vars, DMFormula.leaves]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add ih1 ih2)

theorem eval_update {n : ℕ} (φ : DMFormula n) (x : Fin n → Bool) (i : Fin n) (v : Bool)
    (hi : i ∉ vars φ) : φ.eval (Function.update x i v) = φ.eval x := by
  induction φ with
  | lit j b =>
    have hji : j ≠ i := by
      intro h
      apply hi
      simp [vars, h]
    simp only [DMFormula.eval, Function.update_of_ne hji]
  | and φ ψ ih1 ih2 =>
    simp only [vars, Finset.mem_union, not_or] at hi
    simp only [DMFormula.eval, ih1 hi.1, ih2 hi.2]
  | or φ ψ ih1 ih2 =>
    simp only [vars, Finset.mem_union, not_or] at hi
    simp only [DMFormula.eval, ih1 hi.1, ih2 hi.2]

end PEqualNP.Outside.L_clb_505

open PEqualNP.Outside.L_clb_505 in
theorem PEqualNP.Outside.L_clb_505 : ∀ (n r : ℕ) (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)),
  (∀ i ∈ S, ∃ x : Fin n → Bool, f x ≠ f (Function.update x i (!(x i)))) →
  PEqualNP.MetaComplexity.HasLeafSize n f r →
  S.card ≤ r := by
  intro n r f S hS hleaf
  obtain ⟨φ, hl, he⟩ := hleaf
  have hsub : S ⊆ vars φ := by
    intro i hi
    by_contra hni
    obtain ⟨x, hx⟩ := hS i hi
    apply hx
    rw [← he x, ← he (Function.update x i (!(x i))), eval_update φ x i _ hni]
  exact (Finset.card_le_card hsub).trans ((vars_card φ).trans hl)
