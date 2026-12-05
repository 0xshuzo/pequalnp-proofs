import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166027_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [0, 3]⟩, ⟨.not, [9]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [11, 8]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166027_aux

theorem PEqualNP.Outside.L_meta_166027 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (22518002430836480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_166027_aux.C0, PEqualNP.Outside.L_meta_166027_aux.fan, by decide, by decide +kernel⟩
