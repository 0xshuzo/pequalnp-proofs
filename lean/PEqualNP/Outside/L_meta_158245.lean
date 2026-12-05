import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158245_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [10, 1]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158245_aux

theorem PEqualNP.Outside.L_meta_158245 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (224884487653512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_158245_aux.C0, PEqualNP.Outside.L_meta_158245_aux.fan, by decide, by decide +kernel⟩
