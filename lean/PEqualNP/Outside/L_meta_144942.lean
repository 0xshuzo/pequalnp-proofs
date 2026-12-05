import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144942 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446463285938094240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [2, 0]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [3]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
