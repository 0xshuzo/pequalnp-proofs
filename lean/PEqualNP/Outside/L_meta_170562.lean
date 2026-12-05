import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170562 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4290838272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [5]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [10, 12]⟩], 13⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
