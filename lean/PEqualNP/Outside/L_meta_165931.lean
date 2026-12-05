import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165931_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [1, 5]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.and, [10, 12]⟩], 13⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (18374963558883559424 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_165931_aux

theorem PEqualNP.Outside.L_meta_165931 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374963558883559424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  ⟨PEqualNP.Outside.L_meta_165931_aux.witness, PEqualNP.Outside.L_meta_165931_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_165931_aux.witness_eval⟩
