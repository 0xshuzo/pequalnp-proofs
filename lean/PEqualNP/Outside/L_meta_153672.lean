import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153672 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297866911897288703 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [0, 4]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [8, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
