import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171190_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [1, 9]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171190_aux

theorem PEqualNP.Outside.L_meta_171190 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4919319256372137164 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_171190_aux.C0, PEqualNP.Outside.L_meta_171190_aux.fan, by decide, by decide +kernel⟩
