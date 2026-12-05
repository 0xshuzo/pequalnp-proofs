import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165637 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18360892895827787470 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.not, [2]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [1, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
