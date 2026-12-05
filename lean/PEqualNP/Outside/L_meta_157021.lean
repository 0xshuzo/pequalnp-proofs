import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157021_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [8]⟩, ⟨.not, [1]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157021_aux

theorem PEqualNP.Outside.L_meta_157021 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3473172734042779697 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_157021_aux.C0, PEqualNP.Outside.L_meta_157021_aux.fan, by decide, by decide +kernel⟩
