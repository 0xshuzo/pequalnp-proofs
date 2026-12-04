import PEqualNP.Defs
namespace PEqualNP.Outside.Control136892
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def graph (x : Fin 10 → Bool) : Bool := (x 0 && x 1) || (x 0 && x 7) || (x 1 && x 8) || (x 2 && x 6) || (x 2 && x 7) || (x 3 && x 5) || (x 3 && x 9) || (x 4 && x 8) || (x 4 && x 9) || (x 5 && x 7) || (x 5 && x 9) || (x 6 && x 7) || (x 6 && x 8) || (x 8 && x 9)
def star : Circuit := ⟨[⟨.or,[1,7]⟩,⟨.and,[0,10]⟩,⟨.or,[1,4]⟩,⟨.or,[12,6]⟩,⟨.or,[13,9]⟩,⟨.and,[8,14]⟩,⟨.or,[6,7]⟩,⟨.and,[2,16]⟩,⟨.or,[5,9]⟩,⟨.and,[3,18]⟩,⟨.or,[4,5]⟩,⟨.and,[9,20]⟩,⟨.or,[5,6]⟩,⟨.and,[7,22]⟩,⟨.or,[11,15]⟩,⟨.or,[24,17]⟩,⟨.or,[25,19]⟩,⟨.or,[26,21]⟩,⟨.or,[27,23]⟩],28⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem upper : HasCircuitSize 10 graph 19 := by
 refine ⟨star,?_,by decide,?_⟩
 · intro g hg
   simp only [star,List.mem_cons,List.not_mem_nil,or_false] at hg
   rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals first | exact ⟨Or.inl rfl, by decide⟩ | exact ⟨Or.inr (Or.inl rfl), by decide⟩
 · exact (by decide +kernel : ∀ x : Fin 10 → Bool, star.eval (List.ofFn x) = graph x)
end PEqualNP.Outside.Control136892
