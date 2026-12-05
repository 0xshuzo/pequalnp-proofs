import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148925_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.not, [0]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [4, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148925_aux

theorem PEqualNP.Outside.L_meta_148925 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4971692513657028608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_148925_aux.C0, PEqualNP.Outside.L_meta_148925_aux.fan, by decide, by decide +kernel⟩
