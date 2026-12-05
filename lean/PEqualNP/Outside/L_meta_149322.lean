import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149322_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [9, 0]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149322_aux

theorem PEqualNP.Outside.L_meta_149322 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1514639961251714309 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_149322_aux.C0, PEqualNP.Outside.L_meta_149322_aux.fan, by decide, by decide +kernel⟩
