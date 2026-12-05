import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158076 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17362784303474606165 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.and, [2, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [0, 3]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
