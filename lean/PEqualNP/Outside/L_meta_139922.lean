import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139922 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158513701785698304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.or, [1, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [6, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
