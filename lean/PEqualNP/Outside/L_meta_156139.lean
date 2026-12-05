import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156139 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (506381209782321666 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [2, 11]⟩, ⟨.and, [6, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
