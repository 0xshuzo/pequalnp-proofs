import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164774_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.or, [1, 3]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.not, [5]⟩, ⟨GateOp.and, [2, 0]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.and, [8, 10]⟩], 11⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2696126643 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164774_aux

theorem PEqualNP.Outside.L_meta_164774 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2696126643 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  PEqualNP.Outside.L_meta_164774_aux.main
