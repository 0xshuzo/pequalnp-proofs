import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166469_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [9, 7]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166469_aux

theorem PEqualNP.Outside.L_meta_166469 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18408406598616075332 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_166469_aux.C0, PEqualNP.Outside.L_meta_166469_aux.fan, by decide, by decide +kernel⟩
