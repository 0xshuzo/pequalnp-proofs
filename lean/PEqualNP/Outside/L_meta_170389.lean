import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170389_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 0]⟩, ⟨.or, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [11, 3]⟩, ⟨.and, [12, 1]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170389_aux

theorem PEqualNP.Outside.L_meta_170389 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699973487536163904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_170389_aux.C0, PEqualNP.Outside.L_meta_170389_aux.fan, by decide, by decide +kernel⟩
