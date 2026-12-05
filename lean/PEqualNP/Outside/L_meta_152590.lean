import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152590 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757253969567566924 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [1, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
