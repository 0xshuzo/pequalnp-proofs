import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170179 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17173894806885494357 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.or, [0, 1]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [3]⟩, ⟨.not, [0]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [11, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
