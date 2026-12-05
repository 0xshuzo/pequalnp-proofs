import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153224_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [4]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (14700027346421873916 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_153224_aux

theorem PEqualNP.Outside.L_meta_153224 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14700027346421873916 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_153224_aux.witness, PEqualNP.Outside.L_meta_153224_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_153224_aux.witness_eval⟩
