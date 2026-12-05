import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149451

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (13895224159423021248 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_149451

theorem PEqualNP.Outside.L_meta_149451 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13895224159423021248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_149451.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_149451.witness],
    by decide,
    PEqualNP.Outside.L_meta_149451.witness_eval⟩
