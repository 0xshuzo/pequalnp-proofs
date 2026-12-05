import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167994_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.not, [3]⟩, ⟨GateOp.and, [6, 0]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.and, [9, 1]⟩, ⟨GateOp.or, [10, 2]⟩, ⟨GateOp.and, [11, 7]⟩], 12⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (47288483293167776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167994_aux

theorem PEqualNP.Outside.L_meta_167994 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (47288483293167776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  PEqualNP.Outside.L_meta_167994_aux.main
