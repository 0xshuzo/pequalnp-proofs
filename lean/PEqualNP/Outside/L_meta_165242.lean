import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165242_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [4, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [10]⟩, ⟨.and, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165242_aux

theorem PEqualNP.Outside.L_meta_165242 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14356320090062847 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165242_aux.C0, PEqualNP.Outside.L_meta_165242_aux.fan, by decide, by decide +kernel⟩

