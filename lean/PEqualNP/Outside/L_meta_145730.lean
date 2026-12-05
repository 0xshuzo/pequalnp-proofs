import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145730 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6144317044709195724 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.or, [1, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
