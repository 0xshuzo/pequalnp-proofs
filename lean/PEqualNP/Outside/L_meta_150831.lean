import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150831_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150831_aux

theorem PEqualNP.Outside.L_meta_150831 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574392877742063871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_150831_aux.C0, PEqualNP.Outside.L_meta_150831_aux.fan, by decide, by decide +kernel⟩
