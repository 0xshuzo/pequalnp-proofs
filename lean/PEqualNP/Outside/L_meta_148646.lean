import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148646_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [9, 7]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148646_aux

theorem PEqualNP.Outside.L_meta_148646 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446740556077661388 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_148646_aux.C0, PEqualNP.Outside.L_meta_148646_aux.fan, by decide, by decide +kernel⟩
