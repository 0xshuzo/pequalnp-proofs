import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147467 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446733035458327796 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [4, 5]⟩, ⟨.not, [0]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 2]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
