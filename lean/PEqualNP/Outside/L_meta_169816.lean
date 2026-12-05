import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169816_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [9, 1]⟩, ⟨.and, [8, 10]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169816_aux

theorem PEqualNP.Outside.L_meta_169816 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8589340269310343031 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_169816_aux.C0, PEqualNP.Outside.L_meta_169816_aux.fan, by decide, by decide +kernel⟩
