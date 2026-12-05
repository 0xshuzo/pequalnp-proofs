import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157737 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462601595453440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [8, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
