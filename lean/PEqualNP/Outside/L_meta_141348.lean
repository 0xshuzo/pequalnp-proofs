import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141348 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742961313021692 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.and, [0, 3]⟩, ⟨.not, [5]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [8, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
