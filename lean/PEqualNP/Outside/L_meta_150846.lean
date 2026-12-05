import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150846 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073698410335 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.or, [2, 4]⟩, ⟨.not, [3]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [6]⟩, ⟨.not, [8]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [9, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
