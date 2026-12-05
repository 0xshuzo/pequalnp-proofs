import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149492 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689353233404264447 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.or, [0, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
