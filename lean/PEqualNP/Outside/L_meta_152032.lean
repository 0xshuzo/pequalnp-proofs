import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152032 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15963289989113642922 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [5, 0]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [4, 1]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [12, 7]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
