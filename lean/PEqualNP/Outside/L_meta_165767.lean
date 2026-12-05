import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165767_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [11, 1]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165767_aux

theorem PEqualNP.Outside.L_meta_165767 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445899635844185343 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165767_aux.C0, PEqualNP.Outside.L_meta_165767_aux.fan, by decide, by decide +kernel⟩
