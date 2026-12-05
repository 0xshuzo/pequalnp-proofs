import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159229 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (210827059707839 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [2, 1]⟩, ⟨.not, [0]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [4, 8]⟩, ⟨.not, [9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
