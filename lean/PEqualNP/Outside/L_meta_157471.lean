import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157471 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446726137926119343 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [3, 1]⟩, ⟨.not, [2]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [9, 4]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
