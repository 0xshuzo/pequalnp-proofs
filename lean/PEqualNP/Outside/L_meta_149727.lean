import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149727_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.not, [0]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [10, 8]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149727_aux

theorem PEqualNP.Outside.L_meta_149727 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15408315526979798084 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_149727_aux.C0, PEqualNP.Outside.L_meta_149727_aux.fan, by decide, by decide +kernel⟩
