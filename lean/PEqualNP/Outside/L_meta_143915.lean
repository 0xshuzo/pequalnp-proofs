import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143915

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circ : Circuit :=
  { gates := [⟨.or, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [9, 5]⟩], output := 10 }

theorem fan : FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

theorem sz : circ.size ≤ 5 := by
  decide

theorem eval_bits (b0 b1 b2 b3 b4 b5 : Bool) :
    circ.eval [b0, b1, b2, b3, b4, b5] =
      (18446744069481694208 : ℕ).testBit
        ((if b0 = true then 1 else 0) + (if b1 = true then 2 else 0) +
         (if b2 = true then 4 else 0) + (if b3 = true then 8 else 0) +
         (if b4 = true then 16 else 0) + (if b5 = true then 32 else 0)) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl

theorem tableIndex_eq (x : Fin 6 → Bool) :
    tableIndex x =
      (if x 0 = true then 1 else 0) + (if x 1 = true then 2 else 0) +
      (if x 2 = true then 4 else 0) + (if x 3 = true then 8 else 0) +
      (if x 4 = true then 16 else 0) + (if x 5 = true then 32 else 0) := by
  simp [tableIndex, Fin.sum_univ_six]

theorem ofFn_eq (x : Fin 6 → Bool) :
    List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5] := by
  simp [List.ofFn_succ]

theorem eval_ok (x : Fin 6 → Bool) :
    circ.eval (List.ofFn x) = (18446744069481694208 : ℕ).testBit (tableIndex x) := by
  rw [ofFn_eq, tableIndex_eq]
  exact eval_bits (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

end PEqualNP.Outside.L_meta_143915

theorem PEqualNP.Outside.L_meta_143915 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069481694208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_143915.circ, PEqualNP.Outside.L_meta_143915.fan,
    PEqualNP.Outside.L_meta_143915.sz, PEqualNP.Outside.L_meta_143915.eval_ok⟩
