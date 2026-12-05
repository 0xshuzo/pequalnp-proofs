import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165626_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [9, 1]⟩, ⟨.not, [4]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165626_aux

theorem PEqualNP.Outside.L_meta_165626 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757451553959641087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165626_aux.C0, PEqualNP.Outside.L_meta_165626_aux.fan, by decide, by decide +kernel⟩
