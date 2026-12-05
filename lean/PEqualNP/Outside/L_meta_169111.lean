import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169111_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.not, [2]⟩, ⟨GateOp.and, [6, 1]⟩, ⟨GateOp.or, [7, 3]⟩, ⟨GateOp.not, [3]⟩, ⟨GateOp.or, [9, 2]⟩, ⟨GateOp.and, [10, 8]⟩], 11⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17297464207180886028 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169111_aux

theorem PEqualNP.Outside.L_meta_169111 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17297464207180886028 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  PEqualNP.Outside.L_meta_169111_aux.main
