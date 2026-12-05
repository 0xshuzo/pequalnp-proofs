import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153334 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14766740958350016682 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.and, [1, 4]⟩, ⟨.not, [3]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [8, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
