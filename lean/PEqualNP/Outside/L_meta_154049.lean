import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154049_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.or, [5, 0]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.and, [6, 7]⟩, ⟨GateOp.and, [3, 8]⟩, ⟨GateOp.not, [1]⟩, ⟨GateOp.or, [10, 9]⟩, ⟨GateOp.and, [11, 7]⟩], 12⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389322300948262960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154049_aux

theorem PEqualNP.Outside.L_meta_154049 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389322300948262960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  PEqualNP.Outside.L_meta_154049_aux.main
