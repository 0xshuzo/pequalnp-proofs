import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158356 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709507959 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [1, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [0]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [9, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
