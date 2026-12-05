import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165262 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3993029632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [5]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [3, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
