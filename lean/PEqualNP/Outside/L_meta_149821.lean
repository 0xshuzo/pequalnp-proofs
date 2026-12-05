import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149821 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8627621158209681339 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [0, 3]⟩, ⟨.not, [1]⟩, ⟨.and, [0, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [7, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
