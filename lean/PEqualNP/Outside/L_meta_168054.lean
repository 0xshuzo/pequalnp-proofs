import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168054_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.not, [4]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [6]⟩, ⟨.and, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168054_aux

theorem PEqualNP.Outside.L_meta_168054 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (922129611809886207 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_168054_aux.C0, PEqualNP.Outside.L_meta_168054_aux.fan, by decide, by decide +kernel⟩
