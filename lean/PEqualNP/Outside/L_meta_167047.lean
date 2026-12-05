import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167047_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.or, [0, 5]⟩, ⟨GateOp.and, [6, 2]⟩, ⟨GateOp.and, [7, 4]⟩, ⟨GateOp.or, [8, 5]⟩, ⟨GateOp.and, [9, 1]⟩, ⟨GateOp.or, [10, 8]⟩], 11⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229670570929160192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167047_aux

theorem PEqualNP.Outside.L_meta_167047 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229670570929160192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  PEqualNP.Outside.L_meta_167047_aux.main
