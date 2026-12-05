import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148511_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [4, 5]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [2, 10]⟩], 11⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (17361643688785277682 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_148511_aux

theorem PEqualNP.Outside.L_meta_148511 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361643688785277682 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_148511_aux.witness, PEqualNP.Outside.L_meta_148511_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_148511_aux.witness_eval⟩
