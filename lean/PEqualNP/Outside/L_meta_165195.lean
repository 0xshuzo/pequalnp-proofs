import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165195_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.and, [4, 2]⟩, ⟨GateOp.or, [3, 0]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.and, [7, 8]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.and, [11, 9]⟩, ⟨GateOp.not, [12]⟩], 13⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1672310193913855 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165195_aux

theorem PEqualNP.Outside.L_meta_165195 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1672310193913855 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  PEqualNP.Outside.L_meta_165195_aux.main
