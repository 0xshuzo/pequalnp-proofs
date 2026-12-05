import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158328 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085048727709994188 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [4]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [8, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
