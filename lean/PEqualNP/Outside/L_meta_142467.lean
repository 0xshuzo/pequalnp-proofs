import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142467 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072888504079 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [5, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
