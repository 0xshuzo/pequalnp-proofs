import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150239 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446726275365072847 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [4, 1]⟩, ⟨.and, [0, 3]⟩, ⟨.not, [2]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [9, 6]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
