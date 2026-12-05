import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169224_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [3, 5]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.and, [8, 10]⟩], 11⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (14757395258967837900 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_169224_aux

theorem PEqualNP.Outside.L_meta_169224 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395258967837900 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_169224_aux.witness, PEqualNP.Outside.L_meta_169224_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_169224_aux.witness_eval⟩
