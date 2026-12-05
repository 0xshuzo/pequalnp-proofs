import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169053_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 0]⟩, ⟨.not, [4]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [1, 11]⟩, ⟨.not, [12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169053_aux

theorem PEqualNP.Outside.L_meta_169053 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3708489114303542067 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_169053_aux.C0, PEqualNP.Outside.L_meta_169053_aux.fan, by decide, by decide +kernel⟩
