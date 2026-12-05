import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146534_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [0]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 5]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146534_aux

theorem PEqualNP.Outside.L_meta_146534 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070829392964 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146534_aux.C0, PEqualNP.Outside.L_meta_146534_aux.fan, by decide, by decide +kernel⟩
