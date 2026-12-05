import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169160

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [3, 0]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [11]⟩], 12⟩

theorem witness_eval :
    ∀ x : Fin 6 → Bool,
      witness.eval (List.ofFn x) =
        (6192542878845129968 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_169160

theorem PEqualNP.Outside.L_meta_169160 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6192542878845129968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_169160.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_169160.witness],
    by decide,
    PEqualNP.Outside.L_meta_169160.witness_eval⟩
