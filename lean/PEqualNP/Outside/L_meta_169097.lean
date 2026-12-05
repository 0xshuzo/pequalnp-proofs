import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169097_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [2]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.or, [8, 10]⟩], 11⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (18446689991481347791 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_169097_aux

theorem PEqualNP.Outside.L_meta_169097 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446689991481347791 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_169097_aux.witness, PEqualNP.Outside.L_meta_169097_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_169097_aux.witness_eval⟩
