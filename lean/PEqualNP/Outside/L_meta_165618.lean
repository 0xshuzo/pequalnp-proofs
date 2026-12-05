import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165618_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [12, 11]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165618_aux

theorem PEqualNP.Outside.L_meta_165618 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389322298850161442 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_165618_aux.witness, PEqualNP.Outside.L_meta_165618_aux.basis, by decide, ?_⟩
  decide +kernel
