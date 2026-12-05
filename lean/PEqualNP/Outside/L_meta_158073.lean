import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158073 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18375811503405137919 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.and, [2, 4]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
