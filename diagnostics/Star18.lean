import PEqualNP.Defs
namespace PEqualNP.Outside.Control136596
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def graph (x : Fin 10 → Bool) : Bool := (x 0 && x 1) || (x 0 && x 5) || (x 1 && x 7) || (x 2 && x 3) || (x 2 && x 6) || (x 3 && x 9) || (x 4 && x 8) || (x 4 && x 9) || (x 5 && x 6) || (x 5 && x 8) || (x 6 && x 7) || (x 7 && x 9) || (x 8 && x 9)
def star : Circuit := ⟨[⟨.or,[1,5]⟩,⟨.and,[0,10]⟩,⟨.and,[1,7]⟩,⟨.or,[3,6]⟩,⟨.and,[2,13]⟩,⟨.or,[3,4]⟩,⟨.or,[15,7]⟩,⟨.and,[9,16]⟩,⟨.or,[4,5]⟩,⟨.or,[18,9]⟩,⟨.and,[8,19]⟩,⟨.or,[5,7]⟩,⟨.and,[6,21]⟩,⟨.or,[11,12]⟩,⟨.or,[23,14]⟩,⟨.or,[24,17]⟩,⟨.or,[25,20]⟩,⟨.or,[26,22]⟩],27⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem upper : HasCircuitSize 10 graph 18 := by
 refine ⟨star,?_,by decide,?_⟩
 · intro g hg
   simp only [star,List.mem_cons,List.not_mem_nil,or_false] at hg
   rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals first | exact ⟨Or.inl rfl, by decide⟩ | exact ⟨Or.inr (Or.inl rfl), by decide⟩
 · exact (by decide +kernel : ∀ x : Fin 10 → Bool, star.eval (List.ofFn x) = graph x)
end PEqualNP.Outside.Control136596
