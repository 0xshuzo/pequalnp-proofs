import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165659_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165659_aux

theorem PEqualNP.Outside.L_meta_165659 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432387754679533482 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165659_aux.C0, PEqualNP.Outside.L_meta_165659_aux.fan, by decide, by decide +kernel⟩

