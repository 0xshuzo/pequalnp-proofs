import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145191_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [1]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 2]⟩, ⟨.and, [11, 7]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145191_aux

theorem PEqualNP.Outside.L_meta_145191 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787213826507157552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_145191_aux.C0, PEqualNP.Outside.L_meta_145191_aux.fan, by decide, by decide +kernel⟩
