import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164790_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [2, 3]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.or, [9, 10]⟩], 11⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (18446739731497614348 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_164790_aux

theorem PEqualNP.Outside.L_meta_164790 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446739731497614348 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_164790_aux.witness, PEqualNP.Outside.L_meta_164790_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_164790_aux.witness_eval⟩
