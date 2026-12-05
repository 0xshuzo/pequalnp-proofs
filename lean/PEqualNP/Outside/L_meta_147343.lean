import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147343 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148895999538840661 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.not, [0]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [8, 1]⟩, ⟨.not, [7]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 9]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
