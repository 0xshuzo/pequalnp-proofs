import PEqualNP.Defs
namespace PEqualNP.Outside.Control137018
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def graph (x : Fin 10 → Bool) : Bool := (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 4) || (x 1 && x 7) || (x 2 && x 5) || (x 2 && x 8) || (x 3 && x 6) || (x 3 && x 9) || (x 4 && x 6) || (x 5 && x 8) || (x 6 && x 9) || (x 7 && x 8) || (x 7 && x 9) || (x 8 && x 9)
def star : Circuit := ⟨[⟨.or,[4,5]⟩,⟨.and,[0,10]⟩,⟨.or,[4,7]⟩,⟨.and,[1,12]⟩,⟨.or,[5,8]⟩,⟨.and,[2,14]⟩,⟨.or,[3,4]⟩,⟨.or,[16,9]⟩,⟨.and,[6,17]⟩,⟨.or,[3,7]⟩,⟨.and,[9,19]⟩,⟨.or,[5,7]⟩,⟨.or,[21,9]⟩,⟨.and,[8,22]⟩,⟨.or,[11,13]⟩,⟨.or,[24,15]⟩,⟨.or,[25,18]⟩,⟨.or,[26,20]⟩,⟨.or,[27,23]⟩],28⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem upper : HasCircuitSize 10 graph 19 := by
 refine ⟨star,?_,by decide,?_⟩
 · intro g hg
   simp only [star,List.mem_cons,List.not_mem_nil,or_false] at hg
   rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals first | exact ⟨Or.inl rfl, by decide⟩ | exact ⟨Or.inr (Or.inl rfl), by decide⟩
 · exact (by decide +kernel : ∀ x : Fin 10 → Bool, star.eval (List.ofFn x) = graph x)
end PEqualNP.Outside.Control137018
