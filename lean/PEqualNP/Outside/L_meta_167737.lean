import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167737 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57703465455780095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [1]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [11, 9]⟩, ⟨.not, [12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
