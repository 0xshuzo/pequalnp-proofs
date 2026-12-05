import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165436 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4289383560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [0, 4]⟩, ⟨.not, [5]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [9, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
