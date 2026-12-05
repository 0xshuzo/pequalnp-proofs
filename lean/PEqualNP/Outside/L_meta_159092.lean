import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159092_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [10, 2]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.not, [12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159092_aux

theorem PEqualNP.Outside.L_meta_159092 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974433575826350079 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_159092_aux.witness, PEqualNP.Outside.L_meta_159092_aux.basis, by decide, ?_⟩
  decide +kernel
