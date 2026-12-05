import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167455

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circ : Circuit :=
  { gates :=
      [ { op := GateOp.or,  inputs := [4, 1] }
      , { op := GateOp.or,  inputs := [6, 4] }
      , { op := GateOp.or,  inputs := [3, 2] }
      , { op := GateOp.or,  inputs := [0, 8] }
      , { op := GateOp.and, inputs := [9, 7] }
      , { op := GateOp.or,  inputs := [10, 1] }
      , { op := GateOp.and, inputs := [11, 7] }
      , { op := GateOp.or,  inputs := [12, 5] }
      ]
    output := 13 }

theorem circ_fanInTwo : FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem circ_size : circ.size ≤ 8 := by
  decide

theorem eval_aux : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    circ.eval [b0, b1, b2, b3, b4, b5] =
      (18446744073709472972 : ℕ).testBit
        ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
         (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)) := by
  decide

theorem tableIndex_eq (x : Fin 6 → Bool) :
    tableIndex x =
      (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) +
      (if x 3 then 8 else 0) + (if x 4 then 16 else 0) + (if x 5 then 32 else 0) := by
  simp [tableIndex, Fin.sum_univ_six, add_assoc]

theorem circ_eval (x : Fin 6 → Bool) :
    circ.eval (List.ofFn x) = (18446744073709472972 : ℕ).testBit (tableIndex x) := by
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ,
    List.ofFn_succ, List.ofFn_zero, tableIndex_eq]
  exact eval_aux (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

end PEqualNP.Outside.L_meta_167455

theorem PEqualNP.Outside.L_meta_167455 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709472972 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  ⟨PEqualNP.Outside.L_meta_167455.circ,
   PEqualNP.Outside.L_meta_167455.circ_fanInTwo,
   PEqualNP.Outside.L_meta_167455.circ_size,
   PEqualNP.Outside.L_meta_167455.circ_eval⟩
