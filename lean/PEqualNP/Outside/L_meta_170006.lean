import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170006_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.and, [3, 0]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.and, [10, 9]⟩, ⟨GateOp.and, [11, 1]⟩], 12⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868218361959188480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170006_aux

theorem PEqualNP.Outside.L_meta_170006 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868218361959188480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  PEqualNP.Outside.L_meta_170006_aux.main
