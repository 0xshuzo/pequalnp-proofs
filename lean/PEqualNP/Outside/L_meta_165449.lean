import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165449_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.and, [3, 4]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.or, [7, 1]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.not, [5]⟩, ⟨GateOp.and, [10, 8]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.and, [12, 8]⟩], 13⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14482163506851348479 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165449_aux

theorem PEqualNP.Outside.L_meta_165449 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14482163506851348479 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  PEqualNP.Outside.L_meta_165449_aux.main
