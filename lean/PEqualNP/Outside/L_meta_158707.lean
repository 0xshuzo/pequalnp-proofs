import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158707

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [2, 0]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [8, 10]⟩, ⟨.not, [11]⟩], 12⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (3978930267426390015 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_158707

theorem PEqualNP.Outside.L_meta_158707 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3978930267426390015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_158707.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_158707.witness],
    by decide,
    PEqualNP.Outside.L_meta_158707.witness_eval⟩
