import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166445_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [6, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166445_aux

theorem PEqualNP.Outside.L_meta_166445 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699973487535324979 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_166445_aux.C0, PEqualNP.Outside.L_meta_166445_aux.fan, by decide, by decide +kernel⟩
