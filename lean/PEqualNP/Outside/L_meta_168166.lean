import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168166_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.and, [1, 3]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [8, 5]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.not, [11]⟩], 12⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4973457251277733888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168166_aux

theorem PEqualNP.Outside.L_meta_168166 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4973457251277733888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  PEqualNP.Outside.L_meta_168166_aux.main
