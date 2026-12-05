import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170649_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [5, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170649_aux

theorem PEqualNP.Outside.L_meta_170649 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13871228139545296896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_170649_aux.C0, PEqualNP.Outside.L_meta_170649_aux.fan, by decide, by decide +kernel⟩
