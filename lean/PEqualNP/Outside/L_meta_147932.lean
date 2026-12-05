import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147932_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [8, 5]⟩, ⟨.not, [2]⟩, ⟨.or, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147932_aux

theorem PEqualNP.Outside.L_meta_147932 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073706393551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_147932_aux.C0, PEqualNP.Outside.L_meta_147932_aux.fan, by decide, by decide +kernel⟩
