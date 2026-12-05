import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_140508 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446740762272922876 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [4, 5]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [9, 1]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
