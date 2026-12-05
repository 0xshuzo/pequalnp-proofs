import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159465_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.or, [10, 2]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159465_aux

theorem PEqualNP.Outside.L_meta_159465 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578675245314931450 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159465_aux.witness, PEqualNP.Outside.L_meta_159465_aux.basis, by decide, ?_⟩
  decide +kernel
