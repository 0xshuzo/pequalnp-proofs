import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144971 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18378344610675883788 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 3]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
