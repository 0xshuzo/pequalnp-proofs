import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153852 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641480869961968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [2, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
