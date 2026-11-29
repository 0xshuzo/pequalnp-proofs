import PEqualNP.Outside.L_meta_971
namespace LineDemand
open Finset PEqualNP.Outside.L_meta_971_aux
variable {n : Nat} {G : Fin n → Fin n → Prop} {D : Dag}

theorem exposure (graph : sem_Gr G) (strict : Strict n D) (sem : sem_Comp n G D)
    (B : Finset (Fin n)) (indep : ∀ u ∈ B, ∀ v ∈ B, ¬G u v) {x y : Fin n} (edge : G x y) :
    ∃ e ∈ sem_W n D x, ∀ a ∈ B, a ∈ supp n D (src D e) → G y a := by
  classical
  let T := B.filter (fun a => ¬G y a)
  let A := insert y T
  have valid : ∀ u ∈ A, ∀ v ∈ A, ¬G u v := by
    intro u hu v hv
    rcases mem_insert.mp hu with rfl | hu <;> rcases mem_insert.mp hv with rfl | hv
    · exact graph.2.1 _
    · exact (mem_filter.mp hv).2
    · exact fun g => (mem_filter.mp hu).2 (graph.1 _ _ g)
    · exact indep _ (mem_filter.mp hu).1 _ (mem_filter.mp hv).1
  obtain ⟨j,s,hj,_,hx,out,off⟩ := sem_exposure graph strict sem A valid x
    ⟨y,mem_insert_self _ _,edge⟩
  refine ⟨(j,s),sem_mem_W.mpr ⟨hj,hx,out⟩,?_⟩
  intro a ha on
  by_contra absent
  have inT : a ∈ T := mem_filter.mpr ⟨ha,absent⟩
  exact (Finset.disjoint_left.mp off) on (mem_insert_of_mem inT)

theorem outsideBank (graph : sem_Gr G) (strict : Strict n D) (sem : sem_Comp n G D)
    (B : Finset (Fin n)) (indep : ∀ u ∈ B, ∀ v ∈ B, ¬G u v)
    {x y : Fin n} (edge : G x y) (M : Finset (Nat × Bool))
    (alien : ∀ e ∈ M, ∃ a ∈ B, a ∈ supp n D (src D e) ∧ ¬G y a) :
    ∃ e ∈ sem_W n D x, e ∉ M ∧ ∀ a ∈ B, a ∈ supp n D (src D e) → G y a := by
  obtain ⟨e,he,cl⟩ := exposure graph strict sem B indep edge
  refine ⟨e,he,?_,cl⟩
  intro h
  obtain ⟨a,ha,on,off⟩ := alien e h
  exact off (cl a ha on)
end LineDemand
