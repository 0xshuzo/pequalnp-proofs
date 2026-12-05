import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169602 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14411738713266585600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [4, 5]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 3]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
