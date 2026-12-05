import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142985 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (149533581412352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.and, [1, 3]⟩, ⟨.not, [4]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [0, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
