import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158283 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3459041591556111360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.or, [1, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
