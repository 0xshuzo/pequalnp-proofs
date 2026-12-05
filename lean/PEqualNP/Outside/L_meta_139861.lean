import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139861 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (211930866303168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.not, [2]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
