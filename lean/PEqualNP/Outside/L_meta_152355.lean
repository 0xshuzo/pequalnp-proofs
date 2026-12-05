import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152355

def C : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates :=
      [ { op := .and, inputs := [5, 2] }
      , { op := .or, inputs := [6, 0] }
      , { op := .not, inputs := [7] }
      , { op := .or, inputs := [1, 0] }
      , { op := .and, inputs := [3, 8] }
      , { op := .or, inputs := [9, 10] }
      , { op := .and, inputs := [11, 2] }
      ]
    output := 12 }

theorem fanInTwo_C : PEqualNP.MetaComplexity.FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem size_C : C.size ≤ 7 := by
  decide

theorem eval_C_aux (b0 b1 b2 b3 b4 b5 : Bool) :
    C.eval [b0, b1, b2, b3, b4, b5] =
      (16204198715997614304 : ℕ).testBit
        ((if b0 = true then 1 else 0) +
         (if b1 = true then 2 else 0) +
         (if b2 = true then 4 else 0) +
         (if b3 = true then 8 else 0) +
         (if b4 = true then 16 else 0) +
         (if b5 = true then 32 else 0)) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

theorem eval_C (x : Fin 6 → Bool) :
    C.eval (List.ofFn x) =
      (16204198715997614304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  have hx : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5] := by
    simp [List.ofFn_succ]
  have hidx : PEqualNP.MetaComplexity.tableIndex x =
      (if x 0 = true then 1 else 0) +
      (if x 1 = true then 2 else 0) +
      (if x 2 = true then 4 else 0) +
      (if x 3 = true then 8 else 0) +
      (if x 4 = true then 16 else 0) +
      (if x 5 = true then 32 else 0) := by
    simp [PEqualNP.MetaComplexity.tableIndex, Fin.sum_univ_six]
  rw [hx, hidx]
  exact eval_C_aux (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

end PEqualNP.Outside.L_meta_152355

theorem PEqualNP.Outside.L_meta_152355 :
    (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16204198715997614304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_152355.C,
   PEqualNP.Outside.L_meta_152355.fanInTwo_C,
   PEqualNP.Outside.L_meta_152355.size_C,
   PEqualNP.Outside.L_meta_152355.eval_C⟩
