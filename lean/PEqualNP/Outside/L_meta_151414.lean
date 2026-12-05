import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151414 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574251046114951168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [8, 4]⟩, ⟨.and, [9, 2]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
