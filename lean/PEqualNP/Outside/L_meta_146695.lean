import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146695_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def gates : List Gate := [
  ⟨.or, [2, 4]⟩,
  ⟨.or, [6, 5]⟩,
  ⟨.not, [7]⟩,
  ⟨.and, [8, 0]⟩,
  ⟨.and, [4, 3]⟩,
  ⟨.or, [10, 9]⟩
]

def C : Circuit := ⟨gates, 11⟩

theorem gateCount : C.size = 6 := by rfl

theorem fanInTwo : FanInTwo C := by
  unfold FanInTwo C gates
  simp

theorem checkAllRows :
    ∀ x : Fin 6 → Bool,
      C.eval (List.ofFn x) =
        (18374686483949816330 : Nat).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_146695_aux

theorem PEqualNP.Outside.L_meta_146695 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool =>
        (18374686483949816330 : Nat).testBit
          (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146695_aux.C,
    PEqualNP.Outside.L_meta_146695_aux.fanInTwo,
    by rw [PEqualNP.Outside.L_meta_146695_aux.gateCount],
    PEqualNP.Outside.L_meta_146695_aux.checkAllRows⟩
