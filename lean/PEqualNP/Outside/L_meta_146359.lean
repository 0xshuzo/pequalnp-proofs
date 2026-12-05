import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146359_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.not, [4]⟩, ⟨GateOp.or, [6, 1]⟩, ⟨GateOp.and, [5, 7]⟩, ⟨GateOp.or, [2, 1]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.not, [10]⟩], 11⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217017207094444803 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146359_aux

theorem PEqualNP.Outside.L_meta_146359 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217017207094444803 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  PEqualNP.Outside.L_meta_146359_aux.main
