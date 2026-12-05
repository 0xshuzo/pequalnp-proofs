import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144931 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11719107997039853568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [8, 0]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
