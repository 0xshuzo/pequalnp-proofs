import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165362_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [8, 3]⟩, ⟨.not, [4]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165362_aux

theorem PEqualNP.Outside.L_meta_165362 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818700681347071 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165362_aux.C0, PEqualNP.Outside.L_meta_165362_aux.fan, by decide, by decide +kernel⟩
