import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147408_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147408_aux

theorem PEqualNP.Outside.L_meta_147408 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961131654941696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_147408_aux.C0, PEqualNP.Outside.L_meta_147408_aux.fan, by decide, by decide +kernel⟩
