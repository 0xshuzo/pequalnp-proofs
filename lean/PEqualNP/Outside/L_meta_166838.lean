import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166838 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3675218548431781887 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [4, 1]⟩, ⟨.not, [5]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [8, 7]⟩, ⟨.not, [6]⟩, ⟨.and, [10, 9]⟩, ⟨.not, [11]⟩, ⟨.not, [12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
