import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154150 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (48001009777805482 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [4]⟩, ⟨.not, [3]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [0, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
