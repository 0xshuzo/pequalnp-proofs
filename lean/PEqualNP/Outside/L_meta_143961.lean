import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143961 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374138987288595982 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [4, 2]⟩, ⟨.not, [2]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 6]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
