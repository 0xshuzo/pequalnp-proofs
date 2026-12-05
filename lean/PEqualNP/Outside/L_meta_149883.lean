import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149883

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [3, 5]⟩, ⟨.not, [2]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [3]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [9, 12]⟩], 13⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (18446650611194593535 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_149883

theorem PEqualNP.Outside.L_meta_149883 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650611194593535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  ⟨PEqualNP.Outside.L_meta_149883.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_149883.witness],
    by decide,
    PEqualNP.Outside.L_meta_149883.witness_eval⟩
