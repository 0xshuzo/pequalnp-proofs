import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154675 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395258970983660 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [3, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [9, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
