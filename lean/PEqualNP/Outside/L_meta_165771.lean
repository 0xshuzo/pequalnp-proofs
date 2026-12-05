import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165771_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [5, 9]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [11, 8]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165771_aux

theorem PEqualNP.Outside.L_meta_165771 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757394929114152960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165771_aux.C0, PEqualNP.Outside.L_meta_165771_aux.fan, by decide, by decide +kernel⟩
