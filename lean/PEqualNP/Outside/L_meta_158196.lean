import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158196_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [8, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158196_aux

theorem PEqualNP.Outside.L_meta_158196 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442505391757849587 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158196_aux.C0, PEqualNP.Outside.L_meta_158196_aux.fan, by decide, by decide +kernel⟩
