import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168847 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18420003884897464560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.and, [3, 5]⟩, ⟨.not, [3]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [4]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [9, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
