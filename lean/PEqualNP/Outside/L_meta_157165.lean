import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157165 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12250072459813912575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [2, 5]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [4]⟩, ⟨.or, [8, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
