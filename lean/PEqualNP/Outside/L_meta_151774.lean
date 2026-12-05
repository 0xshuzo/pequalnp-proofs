import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_meta_151774 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069671817045 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[
    ⟨.not, [3]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 5]⟩
  ], 11⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp at hg
    rcases hg with h | h | h | h | h | h <;>
      subst g <;> simp
  · decide
  · intro x
    have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
      funext i
      fin_cases i <;> rfl
    rw [hx]
    clear hx
    cases h0 : x 0 <;>
      cases h1 : x 1 <;>
      cases h2 : x 2 <;>
      cases h3 : x 3 <;>
      cases h4 : x 4 <;>
      cases h5 : x 5 <;>
      decide
