import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152976 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2170205185142300190 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [1, 2]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [9, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
