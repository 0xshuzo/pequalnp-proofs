import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165727_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.and, [1, 0]⟩, ⟨GateOp.and, [6, 3]⟩, ⟨GateOp.or, [7, 5]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [4, 2]⟩, ⟨GateOp.and, [10, 8]⟩, ⟨GateOp.and, [11, 9]⟩, ⟨GateOp.and, [12, 9]⟩], 13⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229710307553476608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165727_aux

theorem PEqualNP.Outside.L_meta_165727 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229710307553476608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  PEqualNP.Outside.L_meta_165727_aux.main
