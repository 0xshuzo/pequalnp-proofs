import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154442 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462594437807870 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [4, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [0, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
