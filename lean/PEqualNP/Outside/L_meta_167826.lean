import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167826_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.not, [1]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 10]⟩], 11⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (3689348814944042879 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_167826_aux

theorem PEqualNP.Outside.L_meta_167826 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348814944042879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_167826_aux.witness, PEqualNP.Outside.L_meta_167826_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_167826_aux.witness_eval⟩
