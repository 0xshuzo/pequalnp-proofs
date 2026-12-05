import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140313_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 4]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [0, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140313_aux

theorem PEqualNP.Outside.L_meta_140313 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446669014861069243 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_140313_aux.witness, PEqualNP.Outside.L_meta_140313_aux.basis, by decide, ?_⟩
  decide +kernel
