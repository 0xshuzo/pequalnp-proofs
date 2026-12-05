import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167783_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [2]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [10]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167783_aux

theorem PEqualNP.Outside.L_meta_167783 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085097073538173440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_167783_aux.C0, PEqualNP.Outside.L_meta_167783_aux.fan, by decide, by decide +kernel⟩
