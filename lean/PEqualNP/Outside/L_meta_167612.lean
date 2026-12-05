import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167612 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446691296292424908 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [3, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [9, 1]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
