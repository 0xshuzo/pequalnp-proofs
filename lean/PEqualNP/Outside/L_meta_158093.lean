import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158093_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [6, 10]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158093_aux

theorem PEqualNP.Outside.L_meta_158093 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23930892058952965 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158093_aux.C0, PEqualNP.Outside.L_meta_158093_aux.fan, by decide, by decide +kernel⟩
