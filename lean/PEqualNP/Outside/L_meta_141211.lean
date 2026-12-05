import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141211_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141211_aux

theorem PEqualNP.Outside.L_meta_141211 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281470692950015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_141211_aux.witness, PEqualNP.Outside.L_meta_141211_aux.basis, by decide, ?_⟩
  decide +kernel
