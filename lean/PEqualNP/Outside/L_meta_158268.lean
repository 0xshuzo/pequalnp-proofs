import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158268_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [0]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158268_aux

theorem PEqualNP.Outside.L_meta_158268 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15914824778697724112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_158268_aux.C0, PEqualNP.Outside.L_meta_158268_aux.fan, by decide, by decide +kernel⟩
