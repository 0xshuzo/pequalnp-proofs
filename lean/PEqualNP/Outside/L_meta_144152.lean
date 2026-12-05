import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144152 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743592673214351 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [3, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
