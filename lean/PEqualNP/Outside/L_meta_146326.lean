import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146326 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71776183502438400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [3]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [8, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
