import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168799 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12250072459992825855 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.and, [4, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [6, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
