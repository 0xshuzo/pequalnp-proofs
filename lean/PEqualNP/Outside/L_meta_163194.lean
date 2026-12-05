import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_163194

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [1]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [9, 5]⟩], 10⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (18446743777356808192 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_163194

theorem PEqualNP.Outside.L_meta_163194 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743777356808192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  ⟨PEqualNP.Outside.L_meta_163194.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_163194.witness],
    by decide,
    PEqualNP.Outside.L_meta_163194.witness_eval⟩
