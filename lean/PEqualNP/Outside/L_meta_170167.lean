import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170167 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (723401689557630975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [2]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [6, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
