import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143854 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743867551121359 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.or, [1, 3]⟩, ⟨.not, [2]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [6, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
