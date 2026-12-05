import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158031 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17924600024625379520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [10, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
