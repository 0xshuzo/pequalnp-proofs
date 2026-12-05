import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150514

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [2, 1]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [7, 10]⟩, ⟨.not, [11]⟩], 12⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (73183489666842623 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_150514

theorem PEqualNP.Outside.L_meta_150514 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (73183489666842623 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_150514.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150514.witness],
    by decide,
    PEqualNP.Outside.L_meta_150514.witness_eval⟩
