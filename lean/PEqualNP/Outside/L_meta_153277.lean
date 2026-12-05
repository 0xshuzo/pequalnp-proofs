import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153277_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [10]⟩], 12⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (2207781620234 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_153277_aux

theorem PEqualNP.Outside.L_meta_153277 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2207781620234 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_153277_aux.witness, PEqualNP.Outside.L_meta_153277_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_153277_aux.witness_eval⟩
