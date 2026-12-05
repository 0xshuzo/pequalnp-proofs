import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156300_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.and, [1, 5]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.or, [8, 5]⟩, ⟨GateOp.and, [7, 9]⟩, ⟨GateOp.and, [10, 0]⟩], 11⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297791850353917952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156300_aux

theorem PEqualNP.Outside.L_meta_156300 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297791850353917952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  PEqualNP.Outside.L_meta_156300_aux.main
