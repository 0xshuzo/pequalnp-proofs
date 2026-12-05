import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151861 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18438018216286552048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [3, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
