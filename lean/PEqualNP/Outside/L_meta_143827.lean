import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143827_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def C : Circuit :=
  ⟨[⟨GateOp.and, [1, 2]⟩,
    ⟨GateOp.and, [6, 2]⟩,
    ⟨GateOp.and, [7, 6]⟩,
    ⟨GateOp.or, [8, 3]⟩,
    ⟨GateOp.and, [9, 0]⟩], 10⟩

lemma C_fanInTwo : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

lemma C_size : C.size ≤ 5 := by
  decide

lemma check64 :
    ∀ b0 b1 b2 b3 b4 b5 : Bool,
      C.eval [b0, b1, b2, b3, b4, b5] =
        (12286007253059807872 : ℕ).testBit
          ((if b0 = true then 1 else 0) + (if b1 = true then 2 else 0) +
           (if b2 = true then 4 else 0) + (if b3 = true then 8 else 0) +
           (if b4 = true then 16 else 0) + (if b5 = true then 32 else 0)) := by
  decide +kernel

lemma eval_eq (x : Fin 6 → Bool) :
    C.eval (List.ofFn x) =
      (12286007253059807872 : ℕ).testBit (tableIndex x) := by
  have hof : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5] := by
    simp [List.ofFn_succ]
  have hti : tableIndex x =
      (if x 0 = true then 1 else 0) + (if x 1 = true then 2 else 0) +
      (if x 2 = true then 4 else 0) + (if x 3 = true then 8 else 0) +
      (if x 4 = true then 16 else 0) + (if x 5 = true then 32 else 0) := by
    simp [tableIndex, Fin.sum_univ_six]
  rw [hof, hti]
  exact check64 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

end PEqualNP.Outside.L_meta_143827_aux

theorem PEqualNP.Outside.L_meta_143827 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12286007253059807872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  ⟨PEqualNP.Outside.L_meta_143827_aux.C,
   PEqualNP.Outside.L_meta_143827_aux.C_fanInTwo,
   PEqualNP.Outside.L_meta_143827_aux.C_size,
   PEqualNP.Outside.L_meta_143827_aux.eval_eq⟩
