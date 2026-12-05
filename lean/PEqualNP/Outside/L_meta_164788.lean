import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164788 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (808465203 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [4, 1]⟩, ⟨.not, [1]⟩, ⟨.not, [6]⟩, ⟨.not, [5]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
