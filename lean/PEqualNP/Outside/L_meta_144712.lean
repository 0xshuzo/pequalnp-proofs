import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144712 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446463625229959406 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [3, 1]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [3]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 4]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
