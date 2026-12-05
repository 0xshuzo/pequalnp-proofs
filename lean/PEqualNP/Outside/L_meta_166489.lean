import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166489_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.and, [1, 3]⟩, ⟨GateOp.or, [6, 2]⟩, ⟨GateOp.or, [7, 3]⟩, ⟨GateOp.and, [8, 5]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.and, [10, 2]⟩, ⟨GateOp.or, [11, 5]⟩, ⟨GateOp.and, [12, 10]⟩], 13⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4222193117491440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166489_aux

theorem PEqualNP.Outside.L_meta_166489 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4222193117491440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  PEqualNP.Outside.L_meta_166489_aux.main
