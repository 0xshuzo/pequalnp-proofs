import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168820 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069684133887 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [0, 1]⟩, ⟨.not, [4]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [9, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
