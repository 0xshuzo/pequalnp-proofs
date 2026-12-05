import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151951

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [3, 0]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 9]⟩], 10⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (216739039192023040 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_151951

theorem PEqualNP.Outside.L_meta_151951 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (216739039192023040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  ⟨PEqualNP.Outside.L_meta_151951.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151951.witness],
    by decide,
    PEqualNP.Outside.L_meta_151951.witness_eval⟩
