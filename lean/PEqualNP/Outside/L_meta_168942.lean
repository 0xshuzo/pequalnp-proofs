import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168942_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.not, [1]⟩, ⟨GateOp.and, [3, 4]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [7, 2]⟩, ⟨GateOp.and, [8, 9]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.or, [11, 10]⟩], 12⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443776998631634293 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168942_aux

theorem PEqualNP.Outside.L_meta_168942 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443776998631634293 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  PEqualNP.Outside.L_meta_168942_aux.main
