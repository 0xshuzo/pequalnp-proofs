import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168631_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 1]⟩, ⟨.or, [11, 9]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168631_aux

theorem PEqualNP.Outside.L_meta_168631 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868082078149705728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_168631_aux.C0, PEqualNP.Outside.L_meta_168631_aux.fan, by decide, by decide +kernel⟩
