import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156253 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249977946374144000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.or, [2, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [8, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
