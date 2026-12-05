import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144443 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650250148953019 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [0, 4]⟩, ⟨.or, [5, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 8]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
