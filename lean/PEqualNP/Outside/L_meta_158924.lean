import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158924_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.and, [10, 1]⟩,
    ⟨.or, [8, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158924_aux

theorem PEqualNP.Outside.L_meta_158924 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13907115649320091647 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158924_aux.witness, PEqualNP.Outside.L_meta_158924_aux.basis, by decide, ?_⟩
  decide +kernel
