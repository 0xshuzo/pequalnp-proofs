import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157703_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.or, [3, 0]⟩, ⟨GateOp.and, [6, 3]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [9, 5]⟩, ⟨GateOp.and, [11, 10]⟩], 12⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398892593481322245 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157703_aux

theorem PEqualNP.Outside.L_meta_157703 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398892593481322245 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  PEqualNP.Outside.L_meta_157703_aux.main
