import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145517_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.and, [2, 0]⟩, ⟨.not, [5]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [7, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145517_aux

theorem PEqualNP.Outside.L_meta_145517 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11529390970623795360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_145517_aux.C0, PEqualNP.Outside.L_meta_145517_aux.fan, by decide, by decide +kernel⟩
