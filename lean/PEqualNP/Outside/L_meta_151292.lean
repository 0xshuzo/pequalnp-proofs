import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151292 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
