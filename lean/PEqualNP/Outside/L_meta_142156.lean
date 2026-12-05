import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142156 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744000695107583 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [8, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
