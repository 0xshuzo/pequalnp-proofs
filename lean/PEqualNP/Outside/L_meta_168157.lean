import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168157 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1084523081223700479 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [4]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [9]⟩, ⟨.not, [11]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
