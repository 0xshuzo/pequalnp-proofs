import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140401_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [5]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [7, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140401_aux

theorem PEqualNP.Outside.L_meta_140401 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889101254852870144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_140401_aux.C0, PEqualNP.Outside.L_meta_140401_aux.fan, by decide, by decide +kernel⟩
