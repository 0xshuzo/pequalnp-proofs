import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157518 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3675837808892904195 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [3, 5]⟩, ⟨.not, [2]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
