import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154995 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249977903441182975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.and, [0, 3]⟩, ⟨.not, [1]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [3, 5]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 10]⟩, ⟨.not, [9]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
