import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159214_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159214_aux

theorem PEqualNP.Outside.L_meta_159214 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422255377067999146 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159214_aux.witness, PEqualNP.Outside.L_meta_159214_aux.basis, by decide, ?_⟩
  decide +kernel
