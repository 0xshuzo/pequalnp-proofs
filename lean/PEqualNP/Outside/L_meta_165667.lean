import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165667_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.not, [1]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165667_aux

theorem PEqualNP.Outside.L_meta_165667 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3674993371866214912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165667_aux.C0, PEqualNP.Outside.L_meta_165667_aux.fan, by decide, by decide +kernel⟩

