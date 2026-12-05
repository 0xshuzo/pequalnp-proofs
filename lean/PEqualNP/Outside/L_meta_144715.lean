import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144715 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11529390970613268480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [5, 4]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [9, 0]⟩, ⟨.and, [10, 7]⟩, ⟨.and, [11, 2]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
