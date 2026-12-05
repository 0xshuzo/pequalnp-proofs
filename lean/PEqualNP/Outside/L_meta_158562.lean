import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158562_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [11, 2]⟩, ⟨.not, [12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158562_aux

theorem PEqualNP.Outside.L_meta_158562 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085366818959261695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_158562_aux.C0, PEqualNP.Outside.L_meta_158562_aux.fan, by decide, by decide +kernel⟩

