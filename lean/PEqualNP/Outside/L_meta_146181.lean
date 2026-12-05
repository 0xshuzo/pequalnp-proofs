import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146181 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4042325760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.and, [4, 2]⟩, ⟨.not, [4]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [6, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
