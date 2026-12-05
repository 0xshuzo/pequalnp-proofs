import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170414_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170414_aux

theorem PEqualNP.Outside.L_meta_170414 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1099511562240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_170414_aux.witness, PEqualNP.Outside.L_meta_170414_aux.basis, by decide, ?_⟩
  decide +kernel
