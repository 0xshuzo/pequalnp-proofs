import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165629_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [12, 9]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165629_aux

theorem PEqualNP.Outside.L_meta_165629 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818292661681312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_165629_aux.C0, PEqualNP.Outside.L_meta_165629_aux.fan, by decide, by decide +kernel⟩
