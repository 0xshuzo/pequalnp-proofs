import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167754

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [4]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [10, 2]⟩], 11⟩

theorem witness_eval :
    ∀ x : Fin 6 → Bool,
      witness.eval (List.ofFn x) =
        (18229726866547736575 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_167754

theorem PEqualNP.Outside.L_meta_167754 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229726866547736575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_167754.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167754.witness],
    by decide,
    PEqualNP.Outside.L_meta_167754.witness_eval⟩
