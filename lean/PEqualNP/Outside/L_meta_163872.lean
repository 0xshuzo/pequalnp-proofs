import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_163872

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [4, 3]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [9, 1]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 9]⟩], 12⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (3617008633313899056 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_163872

theorem PEqualNP.Outside.L_meta_163872 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3617008633313899056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_163872.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_163872.witness],
    by decide,
    PEqualNP.Outside.L_meta_163872.witness_eval⟩
