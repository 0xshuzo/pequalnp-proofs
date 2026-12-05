import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149802

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [4]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (17578658687373852864 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_149802

theorem PEqualNP.Outside.L_meta_149802 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578658687373852864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_149802.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_149802.witness],
    by decide,
    PEqualNP.Outside.L_meta_149802.witness_eval⟩
