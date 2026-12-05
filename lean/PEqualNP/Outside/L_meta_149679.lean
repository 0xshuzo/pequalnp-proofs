import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149679_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [9, 1]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149679_aux

theorem PEqualNP.Outside.L_meta_149679 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14450019894080618496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_149679_aux.C0, PEqualNP.Outside.L_meta_149679_aux.fan, by decide, by decide +kernel⟩
