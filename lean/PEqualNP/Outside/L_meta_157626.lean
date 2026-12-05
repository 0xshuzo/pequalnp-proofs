import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157626

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [10, 4]⟩], 11⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (18446638670917115938 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_157626

theorem PEqualNP.Outside.L_meta_157626 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446638670917115938 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_157626.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157626.witness],
    by decide,
    PEqualNP.Outside.L_meta_157626.witness_eval⟩
