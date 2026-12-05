import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170639_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.or, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [10, 9]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170639_aux

theorem PEqualNP.Outside.L_meta_170639 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (432070686152848895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_170639_aux.C0, PEqualNP.Outside.L_meta_170639_aux.fan, by decide, by decide +kernel⟩
