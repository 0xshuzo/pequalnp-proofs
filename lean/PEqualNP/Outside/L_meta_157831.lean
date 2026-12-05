import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157831 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742976892805120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [3, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [0]⟩, ⟨.or, [0, 10]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
