import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171246_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 6]⟩, ⟨.not, [0]⟩, ⟨.and, [10, 5]⟩, ⟨.or, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171246_aux

theorem PEqualNP.Outside.L_meta_171246 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15996598958587576575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_171246_aux.C0, PEqualNP.Outside.L_meta_171246_aux.fan, by decide, by decide +kernel⟩
