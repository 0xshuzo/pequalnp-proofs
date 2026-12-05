import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170372

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.not, [4]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [11, 9]⟩], 12⟩

theorem witness_eval :
    ∀ x : Fin 6 → Bool,
      witness.eval (List.ofFn x) =
        (280375465123840 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_170372

theorem PEqualNP.Outside.L_meta_170372 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (280375465123840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_170372.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170372.witness],
    by decide,
    PEqualNP.Outside.L_meta_170372.witness_eval⟩
