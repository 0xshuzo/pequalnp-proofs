import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166814

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [2]⟩, ⟨.not, [4]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [11, 7]⟩], 12⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (723666641795215600 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_166814

theorem PEqualNP.Outside.L_meta_166814 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (723666641795215600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_166814.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166814.witness],
    by decide,
    PEqualNP.Outside.L_meta_166814.witness_eval⟩
