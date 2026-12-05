import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169577_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.and, [10, 3]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169577_aux

theorem PEqualNP.Outside.L_meta_169577 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158790778648850432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_169577_aux.witness, PEqualNP.Outside.L_meta_169577_aux.basis, by decide, ?_⟩
  decide +kernel
