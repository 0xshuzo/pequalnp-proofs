import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145541_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [8, 0]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145541_aux

theorem PEqualNP.Outside.L_meta_145541 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2315026818062655648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_145541_aux.C0, PEqualNP.Outside.L_meta_145541_aux.fan, by decide, by decide +kernel⟩
