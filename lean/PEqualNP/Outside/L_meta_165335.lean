import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165335_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [12, 8]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165335_aux

theorem PEqualNP.Outside.L_meta_165335 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446639074644041728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_165335_aux.C0, PEqualNP.Outside.L_meta_165335_aux.fan, by decide, by decide +kernel⟩
