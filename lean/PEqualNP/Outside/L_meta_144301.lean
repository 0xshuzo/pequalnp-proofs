import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144301 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835338433968537344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [1, 2]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [4]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [9, 3]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
