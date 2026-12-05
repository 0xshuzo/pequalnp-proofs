import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152448 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069431300607 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [1, 4]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 5]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
