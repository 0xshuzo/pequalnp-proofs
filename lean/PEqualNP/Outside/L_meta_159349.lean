import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159349_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.or, [10, 5]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159349_aux

theorem PEqualNP.Outside.L_meta_159349 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709481710 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159349_aux.witness, PEqualNP.Outside.L_meta_159349_aux.basis, by decide, ?_⟩
  decide +kernel
