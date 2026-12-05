import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157789 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446649520004508415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [3, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [4, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
