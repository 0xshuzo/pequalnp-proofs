import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_140008 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12682048588402896895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.and, [2, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [2, 7]⟩], 8⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
