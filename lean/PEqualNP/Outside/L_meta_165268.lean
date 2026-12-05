import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165268_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.not, [2]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165268_aux

theorem PEqualNP.Outside.L_meta_165268 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689295819140432640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_165268_aux.C0, PEqualNP.Outside.L_meta_165268_aux.fan, by decide, by decide +kernel⟩
