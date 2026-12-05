import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152357_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [1, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152357_aux

theorem PEqualNP.Outside.L_meta_152357 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974415773186904014 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_152357_aux.C0, PEqualNP.Outside.L_meta_152357_aux.fan, by decide, by decide +kernel⟩
