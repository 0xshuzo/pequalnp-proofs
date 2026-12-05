import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151521 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727516357939280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [10, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
