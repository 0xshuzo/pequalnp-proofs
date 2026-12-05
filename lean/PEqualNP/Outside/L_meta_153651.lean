import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153651 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14620137398464752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [3, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [4, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
