import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168524_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  { gates :=
      [ { op := GateOp.and, inputs := [5, 4] }
      , { op := GateOp.or, inputs := [2, 6] }
      , { op := GateOp.or, inputs := [7, 1] }
      , { op := GateOp.and, inputs := [0, 8] }
      , { op := GateOp.not, inputs := [9] }
      , { op := GateOp.and, inputs := [10, 3] } ]
    output := 11 }

theorem fanInTwo_circuit : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem size_circuit : circuit.size ≤ 6 := by
  decide

theorem eval_formula (b0 b1 b2 b3 b4 b5 : Bool) :
    circuit.eval [b0, b1, b2, b3, b4, b5] =
      (!(b0 && ((b2 || (b5 && b4)) || b1)) && b3) := by
  simp [circuit, Circuit.eval, Circuit.wires, GateOp.eval]

theorem bits_match :
    ∀ b0 b1 b2 b3 b4 b5 : Bool,
      (!(b0 && ((b2 || (b5 && b4)) || b1)) && b3) =
        (6124991152195131136 : ℕ).testBit
          ((if b0 = true then 1 else 0) +
           (if b1 = true then 2 else 0) +
           (if b2 = true then 4 else 0) +
           (if b3 = true then 8 else 0) +
           (if b4 = true then 16 else 0) +
           (if b5 = true then 32 else 0)) := by
  decide +kernel

theorem eval_circuit (x : Fin 6 → Bool) :
    circuit.eval (List.ofFn x) = (6124991152195131136 : ℕ).testBit (tableIndex x) := by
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

end PEqualNP.Outside.L_meta_168524_aux

theorem PEqualNP.Outside.L_meta_168524 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6124991152195131136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_168524_aux.circuit,
    PEqualNP.Outside.L_meta_168524_aux.fanInTwo_circuit,
    PEqualNP.Outside.L_meta_168524_aux.size_circuit,
    PEqualNP.Outside.L_meta_168524_aux.eval_circuit⟩
