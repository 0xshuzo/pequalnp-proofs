import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156190 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9836011671805003912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [9, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
