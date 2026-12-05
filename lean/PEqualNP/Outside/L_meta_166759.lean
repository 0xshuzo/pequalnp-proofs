import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166759_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 5]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166759_aux

theorem PEqualNP.Outside.L_meta_166759 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361644844097781760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_166759_aux.C0, PEqualNP.Outside.L_meta_166759_aux.fan, by decide, by decide +kernel⟩
