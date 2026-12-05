import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158063

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩, ⟨.not, [3]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [12, 10]⟩], 13⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (14770681963437097200 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_158063

theorem PEqualNP.Outside.L_meta_158063 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14770681963437097200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  ⟨PEqualNP.Outside.L_meta_158063.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_158063.witness],
    by decide,
    PEqualNP.Outside.L_meta_158063.witness_eval⟩
