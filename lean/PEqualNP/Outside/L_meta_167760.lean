import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167760 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446724285936225280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [5, 1]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [11, 6]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
