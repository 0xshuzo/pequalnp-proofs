import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153923_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [4, 9]⟩], 10⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (8608349213887299584 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_153923_aux

theorem PEqualNP.Outside.L_meta_153923 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608349213887299584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  ⟨PEqualNP.Outside.L_meta_153923_aux.witness, PEqualNP.Outside.L_meta_153923_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_153923_aux.witness_eval⟩
