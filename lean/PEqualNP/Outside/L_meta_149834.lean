import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149834 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709547763 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [4, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [4, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
