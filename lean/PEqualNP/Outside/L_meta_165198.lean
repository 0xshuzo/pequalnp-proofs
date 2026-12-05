import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165198_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [3]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [12, 10]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165198_aux

theorem PEqualNP.Outside.L_meta_165198 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445336677350830320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_165198_aux.C0, PEqualNP.Outside.L_meta_165198_aux.fan, by decide, by decide +kernel⟩

