import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157246_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.or, [0, 4]⟩, ⟨GateOp.and, [5, 6]⟩, ⟨GateOp.and, [3, 7]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.and, [9, 3]⟩, ⟨GateOp.or, [10, 8]⟩], 11⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374878894458146560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157246_aux

theorem PEqualNP.Outside.L_meta_157246 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374878894458146560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  PEqualNP.Outside.L_meta_157246_aux.main
