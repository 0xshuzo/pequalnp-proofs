import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157726 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71776119077950805 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [4, 5]⟩, ⟨.not, [3]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [9, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
