import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164968_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [4, 8]⟩, ⟨.not, [0]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [11, 6]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164968_aux

theorem PEqualNP.Outside.L_meta_164968 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17723336823600906240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_164968_aux.C0, PEqualNP.Outside.L_meta_164968_aux.fan, by decide, by decide +kernel⟩

