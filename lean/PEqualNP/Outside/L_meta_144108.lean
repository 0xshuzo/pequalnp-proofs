import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144108 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838263725021759675 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [3, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [1, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
