import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150468 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17721946008510857215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [3, 0]⟩, ⟨.not, [0]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [4]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
