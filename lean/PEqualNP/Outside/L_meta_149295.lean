import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149295 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3978705090867835699 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.or, [0, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [6, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
