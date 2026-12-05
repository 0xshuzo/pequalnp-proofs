import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169329_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [11, 2]⟩, ⟨.and, [12, 8]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169329_aux

theorem PEqualNP.Outside.L_meta_169329 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442505323239502048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_169329_aux.C0, PEqualNP.Outside.L_meta_169329_aux.fan, by decide, by decide +kernel⟩
