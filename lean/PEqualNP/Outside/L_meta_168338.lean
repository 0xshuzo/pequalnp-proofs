import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168338 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521948485377501 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [4]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [8, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
