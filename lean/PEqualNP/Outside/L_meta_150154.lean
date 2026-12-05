import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150154_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (12286007254494216191 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_150154_aux

theorem PEqualNP.Outside.L_meta_150154 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12286007254494216191 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  ⟨PEqualNP.Outside.L_meta_150154_aux.witness, PEqualNP.Outside.L_meta_150154_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_150154_aux.witness_eval⟩
