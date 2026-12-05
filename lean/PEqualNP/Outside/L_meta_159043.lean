import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159043

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [5]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [3, 1]⟩, ⟨.not, [0]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [11, 8]⟩], 12⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (15987178197787598301 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_159043

theorem PEqualNP.Outside.L_meta_159043 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987178197787598301 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_159043.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_159043.witness],
    by decide,
    PEqualNP.Outside.L_meta_159043.witness_eval⟩
