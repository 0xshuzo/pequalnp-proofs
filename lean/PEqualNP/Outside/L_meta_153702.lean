import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153702_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.or, [5, 0]⟩, ⟨GateOp.not, [3]⟩, ⟨GateOp.and, [6, 7]⟩, ⟨GateOp.and, [8, 6]⟩, ⟨GateOp.or, [9, 1]⟩, ⟨GateOp.and, [10, 4]⟩], 11⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771525306236665856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153702_aux

theorem PEqualNP.Outside.L_meta_153702 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771525306236665856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  PEqualNP.Outside.L_meta_153702_aux.main
