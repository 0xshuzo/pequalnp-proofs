import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146536_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.not, [1]⟩, ⟨.not, [5]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146536_aux

theorem PEqualNP.Outside.L_meta_146536 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889101254246583500 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146536_aux.C0, PEqualNP.Outside.L_meta_146536_aux.fan, by decide, by decide +kernel⟩
