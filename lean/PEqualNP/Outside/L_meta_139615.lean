import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139615_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.and, [9, 4]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139615_aux

theorem PEqualNP.Outside.L_meta_139615 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67553998452817920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_139615_aux.witness, PEqualNP.Outside.L_meta_139615_aux.basis, by decide, ?_⟩
  decide +kernel
