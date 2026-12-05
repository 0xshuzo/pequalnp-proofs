import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141344 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365598756631675135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [2, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [8, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
