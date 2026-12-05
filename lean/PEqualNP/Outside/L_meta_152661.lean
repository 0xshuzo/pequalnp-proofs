import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152661 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070846235648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [0]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [5, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
