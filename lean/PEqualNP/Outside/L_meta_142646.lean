import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142646 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072631615487 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [0, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
