import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150040

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circ : Circuit :=
  { gates :=
      [ { op := GateOp.not, inputs := [3] }
      , { op := GateOp.and, inputs := [6, 1] }
      , { op := GateOp.or,  inputs := [7, 0] }
      , { op := GateOp.and, inputs := [1, 2] }
      , { op := GateOp.and, inputs := [8, 9] }
      , { op := GateOp.not, inputs := [10] }
      ]
    output := 11 }

theorem circ_fanInTwo : FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem circ_size : circ.size ≤ 6 := by
  decide

theorem eval_aux : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    circ.eval [b0, b1, b2, b3, b4, b5] =
      (9169187277044154175 : ℕ).testBit
        ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
         (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)) := by
  decide

theorem tableIndex_eq (x : Fin 6 → Bool) :
    tableIndex x =
      (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) +
      (if x 3 then 8 else 0) + (if x 4 then 16 else 0) + (if x 5 then 32 else 0) := by
  simp [tableIndex, Fin.sum_univ_six, add_assoc]

theorem circ_eval (x : Fin 6 → Bool) :
    circ.eval (List.ofFn x) = (9169187277044154175 : ℕ).testBit (tableIndex x) := by
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ,
    List.ofFn_succ, List.ofFn_zero, tableIndex_eq]
  exact eval_aux (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

end PEqualNP.Outside.L_meta_150040

theorem PEqualNP.Outside.L_meta_150040 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9169187277044154175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_150040.circ,
   PEqualNP.Outside.L_meta_150040.circ_fanInTwo,
   PEqualNP.Outside.L_meta_150040.circ_size,
   PEqualNP.Outside.L_meta_150040.circ_eval⟩
