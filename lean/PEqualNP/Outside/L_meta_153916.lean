import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153916

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.not, [3, 3]⟩, ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [6, 4]⟩, ⟨GateOp.not, [0, 0]⟩,
    ⟨GateOp.and, [7, 9]⟩, ⟨GateOp.and, [10, 8]⟩], 11⟩

theorem ok0 : FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem ev0 : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    C0.eval [b0, b1, b2, b3, b4, b5] =
      (6148821159733690436 : ℕ).testBit
        ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)) := by
  decide +kernel

theorem ofFn6 (x : Fin 6 → Bool) : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5] := by
  simp [List.ofFn_succ]

theorem idx6 (x : Fin 6 → Bool) :
    tableIndex x = (if x 0 then 1 else 0) +
          (if x 1 then 2 else 0) +
          (if x 2 then 4 else 0) +
          (if x 3 then 8 else 0) +
          (if x 4 then 16 else 0) +
          (if x 5 then 32 else 0) := by
  unfold tableIndex
  rw [Fin.sum_univ_six]
  simp

end PEqualNP.Outside.L_meta_153916

theorem PEqualNP.Outside.L_meta_153916 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148821159733690436 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_153916.C0, PEqualNP.Outside.L_meta_153916.ok0, by decide, fun x => by
    rw [PEqualNP.Outside.L_meta_153916.ofFn6]
    show PEqualNP.Outside.L_meta_153916.C0.eval [x 0, x 1, x 2, x 3, x 4, x 5] =
      (6148821159733690436 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
    rw [PEqualNP.Outside.L_meta_153916.idx6]
    exact PEqualNP.Outside.L_meta_153916.ev0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)⟩
