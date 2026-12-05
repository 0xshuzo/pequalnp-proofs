import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153412 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961135731732206 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [9, 1]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
