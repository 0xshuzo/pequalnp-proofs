import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146621 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398892597515386741 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [4, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [3]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [0, 11]⟩, ⟨.not, [12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
