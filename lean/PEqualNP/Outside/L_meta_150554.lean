import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150554 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (570486476 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [1, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [8, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
