import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165548_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.not, [11]⟩], 13⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (218146469960942351 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_165548_aux

theorem PEqualNP.Outside.L_meta_165548 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (218146469960942351 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  ⟨PEqualNP.Outside.L_meta_165548_aux.witness, PEqualNP.Outside.L_meta_165548_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_165548_aux.witness_eval⟩
