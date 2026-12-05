import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169993 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578393774650029043 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [9]⟩, ⟨.or, [11, 2]⟩, ⟨.and, [10, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
