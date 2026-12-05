import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140118_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [0, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140118_aux

theorem PEqualNP.Outside.L_meta_140118 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12298111222522030847 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_140118_aux.witness, PEqualNP.Outside.L_meta_140118_aux.basis, by decide, ?_⟩
  decide +kernel
