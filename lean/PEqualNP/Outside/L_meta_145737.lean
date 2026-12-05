import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145737_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [8, 4]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145737_aux

theorem PEqualNP.Outside.L_meta_145737 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6917529027641081855 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_145737_aux.C0, PEqualNP.Outside.L_meta_145737_aux.fan, by decide, by decide +kernel⟩
