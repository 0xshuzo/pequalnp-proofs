import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147693_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 4]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147693_aux

theorem PEqualNP.Outside.L_meta_147693 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17364191317323284480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_147693_aux.C0, PEqualNP.Outside.L_meta_147693_aux.fan, by decide, by decide +kernel⟩
