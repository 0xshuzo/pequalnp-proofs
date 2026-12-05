import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141748_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def C : Circuit :=
  ⟨[⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.or, [6, 1]⟩,
    ⟨GateOp.and, [7, 2]⟩,
    ⟨GateOp.and, [8, 5]⟩], 9⟩

lemma C_fanInTwo : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

lemma C_size : C.size ≤ 4 := by
  decide

lemma eval_simp (b0 b1 b2 b3 b4 b5 : Bool) :
    C.eval [b0, b1, b2, b3, b4, b5] = ((((b0 || b4) || b1) && b2) && b5) := by
  simp [C, Circuit.eval, Circuit.wires, GateOp.eval]

lemma check64 :
    ∀ b0 b1 b2 b3 b4 b5 : Bool,
      ((((b0 || b4) || b1) && b2) && b5) =
        (17361623816190558208 : ℕ).testBit
          ((if b0 = true then 1 else 0) + (if b1 = true then 2 else 0) +
           (if b2 = true then 4 else 0) + (if b3 = true then 8 else 0) +
           (if b4 = true then 16 else 0) + (if b5 = true then 32 else 0)) := by
  decide +kernel

lemma eval_eq (x : Fin 6 → Bool) :
    C.eval (List.ofFn x) =
      (17361623816190558208 : ℕ).testBit (tableIndex x) := by
  have hof : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5] := by
    simp [List.ofFn_succ]
  have hti : tableIndex x =
      (if x 0 = true then 1 else 0) + (if x 1 = true then 2 else 0) +
      (if x 2 = true then 4 else 0) + (if x 3 = true then 8 else 0) +
      (if x 4 = true then 16 else 0) + (if x 5 = true then 32 else 0) := by
    simp [tableIndex, Fin.sum_univ_six]
  rw [hof, hti, eval_simp]
  exact check64 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

end PEqualNP.Outside.L_meta_141748_aux

theorem PEqualNP.Outside.L_meta_141748 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361623816190558208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) :=
  ⟨PEqualNP.Outside.L_meta_141748_aux.C,
   PEqualNP.Outside.L_meta_141748_aux.C_fanInTwo,
   PEqualNP.Outside.L_meta_141748_aux.C_size,
   PEqualNP.Outside.L_meta_141748_aux.eval_eq⟩
