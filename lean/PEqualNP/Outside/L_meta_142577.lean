import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_142577 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18419899089278730240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [3, 4]⟩,
      ⟨.and, [0, 2]⟩,
      ⟨.and, [7, 5]⟩,
      ⟨.or, [6, 8]⟩], 9⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    simp [C] at hg
    rcases hg with h | h | h | h <;>
      subst g <;> simp
  · decide
  · decide +kernel
