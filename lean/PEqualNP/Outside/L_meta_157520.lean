import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157520 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9991986372722469546 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [4, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [9, 0]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
