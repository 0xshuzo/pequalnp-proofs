import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166611 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6172840432175742720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [0, 5]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 8]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
