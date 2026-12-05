import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167294_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.not, [5]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [0]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [8, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167294_aux

theorem PEqualNP.Outside.L_meta_167294 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281432026382325 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_167294_aux.C0, PEqualNP.Outside.L_meta_167294_aux.fan, by decide, by decide +kernel⟩
