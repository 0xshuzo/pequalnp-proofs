import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143442

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates :=
      [ { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [5, 2] }
      , { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [6, 1] }
      , { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [7, 6] }
      , { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [8, 4] }
      , { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [7, 9] }
      , { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [10] }
      , { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [11, 2] } ]
    output := 12 }

lemma fanInTwo_witness : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma eval_witness :
    ∀ x : Fin 6 → Bool,
      witness.eval (List.ofFn x) =
        (3472540230327791856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  intro x
  have hx :
      List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5] := by
    simp [List.ofFn_succ]
  have hti :
      PEqualNP.MetaComplexity.tableIndex x =
        (if x 0 = true then 1 else 0) +
        (if x 1 = true then 2 else 0) +
        (if x 2 = true then 4 else 0) +
        (if x 3 = true then 8 else 0) +
        (if x 4 = true then 16 else 0) +
        (if x 5 = true then 32 else 0) := by
    simp [PEqualNP.MetaComplexity.tableIndex, Fin.sum_univ_six, add_assoc]
  rw [hx, hti]
  generalize x 0 = b0
  generalize x 1 = b1
  generalize x 2 = b2
  generalize x 3 = b3
  generalize x 4 = b4
  generalize x 5 = b5
  revert b0 b1 b2 b3 b4 b5
  decide

end PEqualNP.Outside.L_meta_143442

theorem PEqualNP.Outside.L_meta_143442 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472540230327791856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_143442.witness,
    PEqualNP.Outside.L_meta_143442.fanInTwo_witness,
    by decide,
    PEqualNP.Outside.L_meta_143442.eval_witness⟩
