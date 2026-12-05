import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157774_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.not, [3]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 5]⟩, ⟨.or, [12, 1]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157774_aux

theorem PEqualNP.Outside.L_meta_157774 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15982393122324532428 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_157774_aux.C0, PEqualNP.Outside.L_meta_157774_aux.fan, by decide, by decide +kernel⟩
