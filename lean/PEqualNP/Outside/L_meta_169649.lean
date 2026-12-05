import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169649_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.not, [5]⟩, ⟨GateOp.and, [6, 7]⟩, ⟨GateOp.and, [0, 1]⟩, ⟨GateOp.or, [9, 8]⟩], 10⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838263507982286840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169649_aux

theorem PEqualNP.Outside.L_meta_169649 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838263507982286840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  PEqualNP.Outside.L_meta_169649_aux.main
