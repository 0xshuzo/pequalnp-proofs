import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153639 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (219272352688177931 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [2, 8]⟩, ⟨.not, [9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
