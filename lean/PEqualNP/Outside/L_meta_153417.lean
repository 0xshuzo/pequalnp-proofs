import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153417_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.not, [5]⟩, ⟨GateOp.and, [6, 3]⟩, ⟨GateOp.and, [2, 7]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.and, [9, 10]⟩], 11⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3435970560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153417_aux

theorem PEqualNP.Outside.L_meta_153417 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3435970560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  PEqualNP.Outside.L_meta_153417_aux.main
