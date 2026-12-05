import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164770 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072362067215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [0, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [9, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
