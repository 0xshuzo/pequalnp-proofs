import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165990_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [10, 4]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165990_aux

theorem PEqualNP.Outside.L_meta_165990 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650250148948514 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165990_aux.C0, PEqualNP.Outside.L_meta_165990_aux.fan, by decide, by decide +kernel⟩
