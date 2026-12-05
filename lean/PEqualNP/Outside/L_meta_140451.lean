import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_140451 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15575093312181623 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [1, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.not, [10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
