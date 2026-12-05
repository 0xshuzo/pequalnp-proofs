import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168937_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [11, 7]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168937_aux

theorem PEqualNP.Outside.L_meta_168937 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14770681908676264176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_168937_aux.witness, PEqualNP.Outside.L_meta_168937_aux.basis, by decide, ?_⟩
  decide +kernel
