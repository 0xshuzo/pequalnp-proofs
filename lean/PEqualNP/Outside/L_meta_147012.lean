import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147012 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085097073538170880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [0, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.not, [2]⟩, ⟨.and, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
