import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148876 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361711902256332800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [2, 4]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
