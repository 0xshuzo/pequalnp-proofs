import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166947 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446706471270875135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [8]⟩, ⟨.not, [0]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [11, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
