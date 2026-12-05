import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142642 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659530590260801535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [4, 3]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 0]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
