import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157325 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297923206319959790 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [1, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [0, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
