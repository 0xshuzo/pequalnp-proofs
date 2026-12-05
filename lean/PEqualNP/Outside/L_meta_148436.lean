import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148436_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148436_aux

theorem PEqualNP.Outside.L_meta_148436 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9621242987464197509 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_148436_aux.C0, PEqualNP.Outside.L_meta_148436_aux.fan, by decide, by decide +kernel⟩
