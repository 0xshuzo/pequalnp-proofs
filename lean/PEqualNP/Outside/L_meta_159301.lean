import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159301_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.not, [3]⟩, ⟨GateOp.or, [6, 4]⟩, ⟨GateOp.not, [1]⟩, ⟨GateOp.and, [0, 8]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.and, [10, 7]⟩], 11⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15986935205145149661 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159301_aux

theorem PEqualNP.Outside.L_meta_159301 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15986935205145149661 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  PEqualNP.Outside.L_meta_159301_aux.main
