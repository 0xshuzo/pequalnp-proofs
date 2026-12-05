import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154127_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  { gates :=
      [ { op := GateOp.not, inputs := [2] }
      , { op := GateOp.and, inputs := [6, 1] }
      , { op := GateOp.and, inputs := [1, 4] }
      , { op := GateOp.or, inputs := [7, 8] }
      , { op := GateOp.or, inputs := [5, 9] }
      , { op := GateOp.or, inputs := [5, 0] }
      , { op := GateOp.and, inputs := [11, 10] } ]
    output := 12 }

theorem fanInTwo_circuit : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem size_circuit : circuit.size ≤ 7 := by
  decide

theorem eval_formula (b0 b1 b2 b3 b4 b5 : Bool) :
    circuit.eval [b0, b1, b2, b3, b4, b5] =
      ((b5 || b0) && (b5 || ((!b2 && b1) || (b1 && b4)))) := by
  simp [circuit, Circuit.eval, Circuit.wires, GateOp.eval]

theorem bits_match :
    ∀ b0 b1 b2 b3 b4 b5 : Bool,
      ((b5 || b0) && (b5 || ((!b2 && b1) || (b1 && b4)))) =
        (18446744071705200648 : ℕ).testBit
          ((if b0 = true then 1 else 0) +
           (if b1 = true then 2 else 0) +
           (if b2 = true then 4 else 0) +
           (if b3 = true then 8 else 0) +
           (if b4 = true then 16 else 0) +
           (if b5 = true then 32 else 0)) := by
  decide +kernel

theorem eval_circuit (x : Fin 6 → Bool) :
    circuit.eval (List.ofFn x) = (18446744071705200648 : ℕ).testBit (tableIndex x) := by
  have hof : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5] := by
    simp [List.ofFn_succ]
  have hidx : tableIndex x =
      (if x 0 = true then 1 else 0) +
      (if x 1 = true then 2 else 0) +
      (if x 2 = true then 4 else 0) +
      (if x 3 = true then 8 else 0) +
      (if x 4 = true then 16 else 0) +
      (if x 5 = true then 32 else 0) := by
    simp [tableIndex, Fin.sum_univ_six, add_assoc]
  rw [hof, hidx, eval_formula]
  exact bits_match (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

end PEqualNP.Outside.L_meta_154127_aux

theorem PEqualNP.Outside.L_meta_154127 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744071705200648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_154127_aux.circuit,
    PEqualNP.Outside.L_meta_154127_aux.fanInTwo_circuit,
    PEqualNP.Outside.L_meta_154127_aux.size_circuit,
    PEqualNP.Outside.L_meta_154127_aux.eval_circuit⟩
