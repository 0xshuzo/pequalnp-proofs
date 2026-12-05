import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159411_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [3, 5]⟩,
    ⟨.not, [5]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.and, [9, 12]⟩], 13⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (2459565879357918412 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_159411_aux

theorem PEqualNP.Outside.L_meta_159411 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459565879357918412 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  ⟨PEqualNP.Outside.L_meta_159411_aux.witness, PEqualNP.Outside.L_meta_159411_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_159411_aux.witness_eval⟩
