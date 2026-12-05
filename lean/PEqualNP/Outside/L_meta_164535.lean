import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164535_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [2]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [4, 9]⟩], 10⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (12657929705541468160 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_164535_aux

theorem PEqualNP.Outside.L_meta_164535 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12657929705541468160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  ⟨PEqualNP.Outside.L_meta_164535_aux.witness, PEqualNP.Outside.L_meta_164535_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_164535_aux.witness_eval⟩
