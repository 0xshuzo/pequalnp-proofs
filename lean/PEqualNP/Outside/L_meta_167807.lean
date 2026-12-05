import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167807

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [3, 0]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [8, 1]⟩, ⟨.not, [9]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [11, 5]⟩], 12⟩

theorem witness_eval :
    ∀ x : Fin 6 → Bool,
      witness.eval (List.ofFn x) =
        (18446744070281376682 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_167807

theorem PEqualNP.Outside.L_meta_167807 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070281376682 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_167807.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167807.witness],
    by decide,
    PEqualNP.Outside.L_meta_167807.witness_eval⟩
