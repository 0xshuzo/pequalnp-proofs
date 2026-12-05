import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164650 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379189735684898730 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.not, [4]⟩, ⟨.not, [0]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [2]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [10, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
