import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158292_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [6]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 5]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [12, 1]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158292_aux

theorem PEqualNP.Outside.L_meta_158292 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (289360693642955916 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_158292_aux.C0, PEqualNP.Outside.L_meta_158292_aux.fan, by decide, by decide +kernel⟩
