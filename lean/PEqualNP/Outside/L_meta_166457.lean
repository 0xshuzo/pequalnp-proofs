import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166457_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.and, [5, 0]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.and, [7, 6]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.and, [10, 1]⟩], 11⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4919281870686143556 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166457_aux

theorem PEqualNP.Outside.L_meta_166457 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4919281870686143556 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  PEqualNP.Outside.L_meta_166457_aux.main
