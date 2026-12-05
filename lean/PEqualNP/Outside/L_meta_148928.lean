import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148928_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.not, [1]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [7, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148928_aux

theorem PEqualNP.Outside.L_meta_148928 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650246709641216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_148928_aux.C0, PEqualNP.Outside.L_meta_148928_aux.fan, by decide, by decide +kernel⟩
