import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150013 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17221746209497009356 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [4]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
