import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153123

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [10]⟩, ⟨.or, [12, 11]⟩], 13⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (18432388626559030613 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_153123

theorem PEqualNP.Outside.L_meta_153123 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388626559030613 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  ⟨PEqualNP.Outside.L_meta_153123.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_153123.witness],
    by decide,
    PEqualNP.Outside.L_meta_153123.witness_eval⟩
