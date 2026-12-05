import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153017 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395259826556108 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [0, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [5]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 1]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
