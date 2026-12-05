import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164457 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072367352575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.not, [3]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
