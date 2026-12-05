import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153888 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294086455114657792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [2, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 2]⟩, ⟨.and, [11, 3]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
