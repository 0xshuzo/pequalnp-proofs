import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167497 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (76843841169129488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [2, 3]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [9, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
