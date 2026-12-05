import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144502 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14738254667348215944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [3, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.not, [8]⟩, ⟨.not, [9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
