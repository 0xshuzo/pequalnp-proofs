import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150536

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [10, 9]⟩], 11⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (18374873400927563535 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_150536

theorem PEqualNP.Outside.L_meta_150536 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374873400927563535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_150536.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150536.witness],
    by decide,
    PEqualNP.Outside.L_meta_150536.witness_eval⟩
