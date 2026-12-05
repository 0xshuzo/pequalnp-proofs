import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167188 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043208171072160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.and, [2, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [6, 11]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
