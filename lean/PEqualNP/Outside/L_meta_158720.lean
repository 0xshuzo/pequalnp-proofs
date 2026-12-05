import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158720

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [2, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 9]⟩], 11⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (18085324688622612723 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_158720

theorem PEqualNP.Outside.L_meta_158720 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085324688622612723 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_158720.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_158720.witness],
    by decide,
    PEqualNP.Outside.L_meta_158720.witness_eval⟩
