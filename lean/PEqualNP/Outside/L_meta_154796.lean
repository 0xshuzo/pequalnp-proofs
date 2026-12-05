import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154796 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446476673340607692 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [3, 2]⟩, ⟨.not, [1]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 4]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
