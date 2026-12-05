import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147948_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [4, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147948_aux

theorem PEqualNP.Outside.L_meta_147948 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229670572529287167 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_147948_aux.C0, PEqualNP.Outside.L_meta_147948_aux.fan, by decide, by decide +kernel⟩
