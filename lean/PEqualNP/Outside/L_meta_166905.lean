import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166905_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  { gates :=
      [ { op := GateOp.and, inputs := [1, 0] }
      , { op := GateOp.or, inputs := [6, 4] }
      , { op := GateOp.or, inputs := [7, 2] }
      , { op := GateOp.or, inputs := [0, 3] }
      , { op := GateOp.not, inputs := [9] }
      , { op := GateOp.or, inputs := [8, 10] } ]
    output := 11 }

theorem fanInTwo_circuit : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem size_circuit : circuit.size ≤ 6 := by
  decide

theorem eval_formula (b0 b1 b2 b3 b4 b5 : Bool) :
    circuit.eval [b0, b1, b2, b3, b4, b5] =
      ((((b1 && b0) || b4) || b2) || !(b0 || b3)) := by
  simp [circuit, Circuit.eval, Circuit.wires, GateOp.eval]

theorem bits_match :
    ∀ b0 b1 b2 b3 b4 b5 : Bool,
      ((((b1 && b0) || b4) || b2) || !(b0 || b3)) =
        (18446736368538220797 : ℕ).testBit
          ((if b0 = true then 1 else 0) +
           (if b1 = true then 2 else 0) +
           (if b2 = true then 4 else 0) +
           (if b3 = true then 8 else 0) +
           (if b4 = true then 16 else 0) +
           (if b5 = true then 32 else 0)) := by
  decide +kernel

theorem eval_circuit (x : Fin 6 → Bool) :
    circuit.eval (List.ofFn x) = (18446736368538220797 : ℕ).testBit (tableIndex x) := by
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

end PEqualNP.Outside.L_meta_166905_aux

theorem PEqualNP.Outside.L_meta_166905 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446736368538220797 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_166905_aux.circuit,
    PEqualNP.Outside.L_meta_166905_aux.fanInTwo_circuit,
    PEqualNP.Outside.L_meta_166905_aux.size_circuit,
    PEqualNP.Outside.L_meta_166905_aux.eval_circuit⟩
