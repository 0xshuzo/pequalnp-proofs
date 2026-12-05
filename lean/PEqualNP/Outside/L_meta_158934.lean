import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158934_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [3, 5]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.or, [10, 12]⟩], 13⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (18403677742565844582 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_158934_aux

theorem PEqualNP.Outside.L_meta_158934 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18403677742565844582 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  ⟨PEqualNP.Outside.L_meta_158934_aux.witness, PEqualNP.Outside.L_meta_158934_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_158934_aux.witness_eval⟩
