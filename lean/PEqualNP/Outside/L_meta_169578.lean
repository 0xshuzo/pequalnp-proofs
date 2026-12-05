import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169578_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.and, [11, 12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169578_aux

theorem PEqualNP.Outside.L_meta_169578 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18384538103839784959 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_169578_aux.witness, PEqualNP.Outside.L_meta_169578_aux.basis, by decide, ?_⟩
  decide +kernel
