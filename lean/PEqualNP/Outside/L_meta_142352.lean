import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142352 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (751619276975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [7, 9]⟩, ⟨.not, [10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
