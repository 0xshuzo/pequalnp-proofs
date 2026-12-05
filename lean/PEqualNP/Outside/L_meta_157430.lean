import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157430

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

-- A circuit of 8 gates for the table; its last gate, wire 13, is the output.
def circ : Circuit :=
  ⟨[⟨GateOp.or, [5, 0]⟩, ⟨GateOp.and, [6, 2]⟩, ⟨GateOp.and, [3, 7]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.or, [10, 8]⟩, ⟨GateOp.or, [11, 10]⟩, ⟨GateOp.and, [12, 4]⟩], 13⟩

theorem circ_eval (b0 b1 b2 b3 b4 b5 : Bool) :
    circ.eval (List.ofFn ![b0, b1, b2, b3, b4, b5]) =
      (18378908607259279360 : ℕ).testBit (tableIndex ![b0, b1, b2, b3, b4, b5]) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

theorem circ_fan : FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem circ_size : circ.size ≤ 8 := by decide

end PEqualNP.Outside.L_meta_157430

theorem PEqualNP.Outside.L_meta_157430 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18378908607259279360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_157430.circ, PEqualNP.Outside.L_meta_157430.circ_fan,
    PEqualNP.Outside.L_meta_157430.circ_size, ?_⟩
  intro x
  have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
    funext i
    fin_cases i <;> rfl
  rw [hx]
  exact PEqualNP.Outside.L_meta_157430.circ_eval _ _ _ _ _ _
