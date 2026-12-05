import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158439_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.and, [11, 2]⟩,
    ⟨.and, [12, 7]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158439_aux

theorem PEqualNP.Outside.L_meta_158439 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17348129650655625216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_158439_aux.witness, PEqualNP.Outside.L_meta_158439_aux.basis, by decide, ?_⟩
  decide +kernel
