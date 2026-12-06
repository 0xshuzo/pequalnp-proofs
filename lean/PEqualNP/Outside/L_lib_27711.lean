import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27711_aux

def colourStep (x y : Fin 3) : ℤ :=
  if x = y + 1 then 1 else if y = x + 1 then -1 else 0

lemma colourStep_unit : ∀ x y : Fin 3, x ≠ y → (colourStep x y = 1 ∨ colourStep x y = -1) := by
  unfold colourStep; decide

lemma colourStep_antisymm : ∀ x y : Fin 3, colourStep y x = - colourStep x y := by
  unfold colourStep; decide

lemma colourStep_square : ∀ x y z w : Fin 3, x ≠ y → y ≠ z → z ≠ w → w ≠ x →
    colourStep x y + colourStep y z + colourStep z w + colourStep w x = 0 := by
  unfold colourStep; decide

lemma ends_differ (E : List (ℕ × ℕ)) (col : ℕ → Fin 3)
    (hproper : ∀ e ∈ E, col e.1 ≠ col e.2) (u v : ℕ)
    (hadj : (u, v) ∈ E ∨ (v, u) ∈ E) : col u ≠ col v := by
  rcases hadj with hmem | hmem
  · exact hproper _ hmem
  · exact fun heq => hproper _ hmem heq.symm

end PEqualNP.Outside.L_lib_27711_aux

theorem PEqualNP.Outside.L_lib_27711 : (∀ (E : List (ℕ × ℕ)) (col : ℕ → Fin 3),
  (∀ e ∈ E, col e.1 ≠ col e.2) →
  ∃ d : ℕ → ℕ → ℤ,
    (∀ e ∈ E, (d e.1 e.2 = 1 ∨ d e.1 e.2 = -1) ∧ d e.2 e.1 = - d e.1 e.2) ∧
    ∀ a b c f : ℕ,
      ((a, b) ∈ E ∨ (b, a) ∈ E) → ((b, c) ∈ E ∨ (c, b) ∈ E) →
      ((c, f) ∈ E ∨ (f, c) ∈ E) → ((f, a) ∈ E ∨ (a, f) ∈ E) →
      d a b + d b c + d c f + d f a = 0) := by
  intro E col hproper
  refine ⟨fun u v => PEqualNP.Outside.L_lib_27711_aux.colourStep (col u) (col v), ?_, ?_⟩
  · intro e he
    exact ⟨PEqualNP.Outside.L_lib_27711_aux.colourStep_unit _ _ (hproper e he),
      PEqualNP.Outside.L_lib_27711_aux.colourStep_antisymm _ _⟩
  · intro a b c f hab hbc hcf hfa
    exact PEqualNP.Outside.L_lib_27711_aux.colourStep_square _ _ _ _
      (PEqualNP.Outside.L_lib_27711_aux.ends_differ E col hproper a b hab)
      (PEqualNP.Outside.L_lib_27711_aux.ends_differ E col hproper b c hbc)
      (PEqualNP.Outside.L_lib_27711_aux.ends_differ E col hproper c f hcf)
      (PEqualNP.Outside.L_lib_27711_aux.ends_differ E col hproper f a hfa)
