import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164564_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [7, 9]⟩], 10⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (18422631418634589610 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_164564_aux

theorem PEqualNP.Outside.L_meta_164564 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422631418634589610 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  ⟨PEqualNP.Outside.L_meta_164564_aux.witness, PEqualNP.Outside.L_meta_164564_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_164564_aux.witness_eval⟩
