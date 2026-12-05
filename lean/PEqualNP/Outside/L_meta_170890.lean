import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170890 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281109904490240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [5]⟩, ⟨.not, [4]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [10, 12]⟩], 13⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
