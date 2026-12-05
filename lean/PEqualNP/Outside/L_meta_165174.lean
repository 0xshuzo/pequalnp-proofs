import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165174_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 0]⟩, ⟨.not, [1]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165174_aux

theorem PEqualNP.Outside.L_meta_165174 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348741710623266 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165174_aux.C0, PEqualNP.Outside.L_meta_165174_aux.fan, by decide, by decide +kernel⟩

