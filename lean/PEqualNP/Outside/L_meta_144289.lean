import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144289 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1519143629599610133 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [1, 2]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [9, 7]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
