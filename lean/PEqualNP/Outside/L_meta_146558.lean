import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146558_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [4, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [10, 8]⟩, ⟨.and, [11, 5]⟩, ⟨.not, [3]⟩, ⟨.and, [13, 12]⟩], 14⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146558_aux

theorem PEqualNP.Outside.L_meta_146558 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (824633720832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  exact ⟨PEqualNP.Outside.L_meta_146558_aux.C0, PEqualNP.Outside.L_meta_146558_aux.fan, by decide, by decide +kernel⟩
