import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155318 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361644792558384115 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [5, 3]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 2]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
