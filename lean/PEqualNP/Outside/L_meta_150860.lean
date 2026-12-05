import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150860 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14481545569287274496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨⟨[⟨.or, [1, 2]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [3]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [10, 12]⟩], 13⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
