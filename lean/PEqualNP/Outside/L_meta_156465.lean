import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156465_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [3]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 4]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156465_aux

theorem PEqualNP.Outside.L_meta_156465 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446463685359501516 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_156465_aux.C0, PEqualNP.Outside.L_meta_156465_aux.fan, by decide, by decide +kernel⟩
