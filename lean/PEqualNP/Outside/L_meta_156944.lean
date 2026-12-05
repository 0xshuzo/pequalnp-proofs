import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156944 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777141280145663 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.or, [1, 0]⟩, ⟨.not, [5]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [6, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
