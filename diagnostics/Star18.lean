import PEqualNP.Defs
namespace PEqualNP.Outside.Control136724
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def graph (x : Fin 10 → Bool) : Bool := (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 4) || (x 1 && x 9) || (x 2 && x 6) || (x 2 && x 8) || (x 3 && x 8) || (x 3 && x 9) || (x 4 && x 8) || (x 5 && x 7) || (x 5 && x 9) || (x 6 && x 7) || (x 6 && x 8) || (x 7 && x 9)
def star : Circuit := ⟨[⟨.or,[0,1]⟩,⟨.or,[10,8]⟩,⟨.and,[4,11]⟩,⟨.or,[0,7]⟩,⟨.or,[13,9]⟩,⟨.and,[5,14]⟩,⟨.or,[1,3]⟩,⟨.or,[16,7]⟩,⟨.and,[9,17]⟩,⟨.or,[2,7]⟩,⟨.or,[19,8]⟩,⟨.and,[6,20]⟩,⟨.or,[2,3]⟩,⟨.and,[8,22]⟩,⟨.or,[12,15]⟩,⟨.or,[24,18]⟩,⟨.or,[25,21]⟩,⟨.or,[26,23]⟩],27⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem upper : HasCircuitSize 10 graph 18 := by
 refine ⟨star,?_,by decide,?_⟩
 · intro g hg
   simp only [star,List.mem_cons,List.not_mem_nil,or_false] at hg
   rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals first | exact ⟨Or.inl rfl, by decide⟩ | exact ⟨Or.inr (Or.inl rfl), by decide⟩
 · exact (by decide +kernel : ∀ x : Fin 10 → Bool, star.eval (List.ofFn x) = graph x)
end PEqualNP.Outside.Control136724
