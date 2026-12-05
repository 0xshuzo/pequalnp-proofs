import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159355_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 5]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159355_aux

theorem PEqualNP.Outside.L_meta_159355 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744071427850239 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_159355_aux.witness, PEqualNP.Outside.L_meta_159355_aux.basis, by decide, ?_⟩
  decide +kernel
