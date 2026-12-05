import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169391_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.and, [4, 2]⟩, ⟨GateOp.and, [6, 0]⟩, ⟨GateOp.and, [4, 3]⟩, ⟨GateOp.or, [8, 7]⟩, ⟨GateOp.not, [1]⟩, ⟨GateOp.or, [10, 9]⟩], 11⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18425126798929113907 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169391_aux

theorem PEqualNP.Outside.L_meta_169391 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18425126798929113907 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  PEqualNP.Outside.L_meta_169391_aux.main
