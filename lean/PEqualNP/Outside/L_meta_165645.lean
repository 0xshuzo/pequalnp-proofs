import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165645_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [8, 10]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165645_aux

theorem PEqualNP.Outside.L_meta_165645 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (508633045926901631 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165645_aux.C0, PEqualNP.Outside.L_meta_165645_aux.fan, by decide, by decide +kernel⟩

