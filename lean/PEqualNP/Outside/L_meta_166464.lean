import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166464 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12250071731268878165 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.and, [4, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
