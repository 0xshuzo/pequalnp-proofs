import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167106_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 9]⟩, ⟨.not, [4]⟩, ⟨.and, [11, 10]⟩, ⟨.not, [12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167106_aux

theorem PEqualNP.Outside.L_meta_167106 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462946625126640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_167106_aux.C0, PEqualNP.Outside.L_meta_167106_aux.fan, by decide, by decide +kernel⟩
