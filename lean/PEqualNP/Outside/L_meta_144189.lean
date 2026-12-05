import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144189 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459715996482185898 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [1, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [0, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
