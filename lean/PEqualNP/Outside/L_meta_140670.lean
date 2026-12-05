import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_140670 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742909773348864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [1, 0]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 4]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
