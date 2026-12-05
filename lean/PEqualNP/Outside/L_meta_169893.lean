import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169893_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.or, [5, 4]⟩, ⟨GateOp.or, [6, 2]⟩, ⟨GateOp.and, [7, 0]⟩, ⟨GateOp.and, [8, 7]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.and, [1, 10]⟩, ⟨GateOp.and, [11, 3]⟩], 12⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4899991162510658560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169893_aux

theorem PEqualNP.Outside.L_meta_169893 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4899991162510658560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  PEqualNP.Outside.L_meta_169893_aux.main
