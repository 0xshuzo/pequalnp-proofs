import PEqualNP.Defs
namespace PEqualNP.Outside.Control136934
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def graph (x : Fin 10 → Bool) : Bool := (x 0 && x 4) || (x 0 && x 6) || (x 1 && x 4) || (x 1 && x 5) || (x 2 && x 7) || (x 2 && x 8) || (x 3 && x 8) || (x 3 && x 9) || (x 4 && x 7) || (x 5 && x 6) || (x 5 && x 9) || (x 6 && x 9) || (x 7 && x 8) || (x 8 && x 9)
def star : Circuit := ⟨[⟨.or,[4,6]⟩,⟨.and,[0,10]⟩,⟨.or,[4,5]⟩,⟨.and,[1,12]⟩,⟨.or,[2,4]⟩,⟨.or,[14,8]⟩,⟨.and,[7,15]⟩,⟨.or,[2,3]⟩,⟨.or,[17,9]⟩,⟨.and,[8,18]⟩,⟨.or,[3,6]⟩,⟨.and,[9,20]⟩,⟨.or,[6,9]⟩,⟨.and,[5,22]⟩,⟨.or,[11,13]⟩,⟨.or,[24,16]⟩,⟨.or,[25,19]⟩,⟨.or,[26,21]⟩,⟨.or,[27,23]⟩],28⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem upper : HasCircuitSize 10 graph 19 := by
 refine ⟨star,?_,by decide,?_⟩
 · intro g hg
   simp only [star,List.mem_cons,List.not_mem_nil,or_false] at hg
   rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals first | exact ⟨Or.inl rfl, by decide⟩ | exact ⟨Or.inr (Or.inl rfl), by decide⟩
 · exact (by decide +kernel : ∀ x : Fin 10 → Bool, star.eval (List.ofFn x) = graph x)
end PEqualNP.Outside.Control136934
