import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168972_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [11, 10]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168972_aux

theorem PEqualNP.Outside.L_meta_168972 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472891254771036208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_168972_aux.witness, PEqualNP.Outside.L_meta_168972_aux.basis, by decide, ?_⟩
  decide +kernel
