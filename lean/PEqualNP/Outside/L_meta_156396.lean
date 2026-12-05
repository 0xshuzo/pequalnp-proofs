import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156396

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

-- A circuit of 7 gates for the table; its last gate, wire 12, is the output.
def circ : Circuit :=
  ⟨[⟨GateOp.and, [4, 0]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.and, [2, 5]⟩, ⟨GateOp.and, [1, 8]⟩, ⟨GateOp.or, [9, 7]⟩, ⟨GateOp.or, [11, 10]⟩], 12⟩

theorem circ_eval (b0 b1 b2 b3 b4 b5 : Bool) :
    circ.eval (List.ofFn ![b0, b1, b2, b3, b4, b5]) =
      (18302065935107620863 : ℕ).testBit (tableIndex ![b0, b1, b2, b3, b4, b5]) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

theorem circ_fan : FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem circ_size : circ.size ≤ 7 := by decide

end PEqualNP.Outside.L_meta_156396

theorem PEqualNP.Outside.L_meta_156396 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18302065935107620863 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_156396.circ, PEqualNP.Outside.L_meta_156396.circ_fan,
    PEqualNP.Outside.L_meta_156396.circ_size, ?_⟩
  intro x
  have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
    funext i
    fin_cases i <;> rfl
  rw [hx]
  exact PEqualNP.Outside.L_meta_156396.circ_eval _ _ _ _ _ _
