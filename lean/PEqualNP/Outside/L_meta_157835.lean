import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157835_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [0, 8]⟩, ⟨.not, [5]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [12, 10]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157835_aux

theorem PEqualNP.Outside.L_meta_157835 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2868554490 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_157835_aux.C0, PEqualNP.Outside.L_meta_157835_aux.fan, by decide, by decide +kernel⟩
