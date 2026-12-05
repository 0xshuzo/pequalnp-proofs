import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154081 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17362204439681757424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [1, 3]⟩, ⟨.not, [2]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [2, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
