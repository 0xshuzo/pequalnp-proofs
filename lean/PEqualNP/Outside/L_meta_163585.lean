import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_163585_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [1, 4]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [10, 11]⟩], 12⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (18446744073423194248 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_163585_aux

theorem PEqualNP.Outside.L_meta_163585 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073423194248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_163585_aux.witness, PEqualNP.Outside.L_meta_163585_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_163585_aux.witness_eval⟩
