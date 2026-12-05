import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165926 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744043644321784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [12, 8]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
