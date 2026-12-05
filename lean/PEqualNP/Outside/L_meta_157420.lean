import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157420 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4611422132415447039 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [9, 3]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
