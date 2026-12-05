import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158802_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [3]⟩, ⟨.not, [9]⟩, ⟨.and, [11, 8]⟩, ⟨.or, [12, 10]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158802_aux

theorem PEqualNP.Outside.L_meta_158802 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71881667899228415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_158802_aux.C0, PEqualNP.Outside.L_meta_158802_aux.fan, by decide, by decide +kernel⟩
