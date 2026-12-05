import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141834 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (266017389474289 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [4]⟩, ⟨.and, [8, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
