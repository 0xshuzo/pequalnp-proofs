import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170970_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [8, 0]⟩, ⟨.not, [5]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [11, 7]⟩, ⟨.not, [12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170970_aux

theorem PEqualNP.Outside.L_meta_170970 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281470765958405 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_170970_aux.C0, PEqualNP.Outside.L_meta_170970_aux.fan, by decide, by decide +kernel⟩

