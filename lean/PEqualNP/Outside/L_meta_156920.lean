import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156920 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746994885677350911 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [3, 1]⟩, ⟨.not, [6]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
