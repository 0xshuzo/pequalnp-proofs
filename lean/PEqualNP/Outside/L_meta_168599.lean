import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168599 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838298827789478056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [4]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [0, 6]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
