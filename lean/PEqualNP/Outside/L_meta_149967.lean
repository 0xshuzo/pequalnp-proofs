import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149967_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (18446742969902956282 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_149967_aux

theorem PEqualNP.Outside.L_meta_149967 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742969902956282 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  ⟨PEqualNP.Outside.L_meta_149967_aux.witness, PEqualNP.Outside.L_meta_149967_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_149967_aux.witness_eval⟩
