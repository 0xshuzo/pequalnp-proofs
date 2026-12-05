import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148228_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [8, 5]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148228_aux

theorem PEqualNP.Outside.L_meta_148228 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23926472532033535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_148228_aux.C0, PEqualNP.Outside.L_meta_148228_aux.fan, by decide, by decide +kernel⟩
