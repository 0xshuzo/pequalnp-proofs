import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151971 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742999967727445 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [5, 2]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [9, 4]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
