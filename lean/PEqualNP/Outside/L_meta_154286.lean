import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154286_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (7416978812722671342 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_154286_aux

theorem PEqualNP.Outside.L_meta_154286 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (7416978812722671342 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_154286_aux.witness, PEqualNP.Outside.L_meta_154286_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_154286_aux.witness_eval⟩
