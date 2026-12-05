import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155493_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.and, [2, 3]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [6, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155493_aux

theorem PEqualNP.Outside.L_meta_155493 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216978727648296686 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_155493_aux.C0, PEqualNP.Outside.L_meta_155493_aux.fan, by decide, by decide +kernel⟩
