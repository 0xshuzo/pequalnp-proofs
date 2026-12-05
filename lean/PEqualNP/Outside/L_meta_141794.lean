import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141794 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1080877104708452352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.not, [2]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [3, 9]⟩], 10⟩
  refine ⟨c, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, c]
