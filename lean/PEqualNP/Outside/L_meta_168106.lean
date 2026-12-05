import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168106 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361376567539855360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [5, 3]⟩, ⟨.not, [5]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [9, 8]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
