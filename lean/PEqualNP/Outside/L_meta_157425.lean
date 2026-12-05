import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157425

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [2, 0]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [10, 1]⟩], 11⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (18446744073172667596 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_157425

theorem PEqualNP.Outside.L_meta_157425 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073172667596 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_157425.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157425.witness],
    by decide,
    PEqualNP.Outside.L_meta_157425.witness_eval⟩
