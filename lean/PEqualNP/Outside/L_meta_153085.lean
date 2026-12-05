import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153085 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085094831565244416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [2]⟩, ⟨.and, [8, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
