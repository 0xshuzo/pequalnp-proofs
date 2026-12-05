import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158153 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216398176885206252 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [9, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
