import PEqualNP.Outside.L_meta_971
namespace DifferenceBound
open Finset PEqualNP.Outside.L_meta_971_aux
variable {n : Nat} {G : Fin n → Fin n → Prop} {D : Dag}

theorem separateExits (graph : sem_Gr G) (h : StrictLive n D) (sem : sem_Comp n G D)
    (b : Fin n → Nat) (hb : PureBranch n D b) {x y : Fin n}
    (hxy : x ≠ y) (eligible : x ∈ eligSet n D) {w : Nat}
    (joint : x ∈ supp n D w ∧ y ∈ supp n D w) :
    ((sem_W n D x).filter (fun e => y ∉ supp n D (src D e))).card ≤
      1 + ((residualUnits n D b).filter
        (fun u => x ∈ supp n D u.1 ∧ y ∉ supp n D u.1)).card := by
  classical
  obtain ⟨j,s,hj,ht,_,hy,hxs,hys,_⟩ := sem_first_joint h.1 hxy joint
  have sub : ((sem_W n D x).filter (fun e => y ∉ supp n D (src D e))) ⊆
      (exitArcs n D (carrierDiff n D x y)).erase (j,s) := by
    intro e he
    obtain ⟨hw,off⟩ := mem_filter.mp he
    refine mem_erase.mpr ⟨?_,sem_mem_exit_diff.mpr
      ⟨(sem_mem_W.mp hw).1,⟨(sem_mem_W.mp hw).2.1,off⟩,
      fun z => (sem_mem_W.mp hw).2.2 z.1⟩⟩
    intro eq
    have andOp := sem_W_and h.1 hw
    rw [eq,ht] at andOp
    exact Bool.false_ne_true andOp
  have lower := card_le_card sub
  have inside : (j,s) ∈ exitArcs n D (carrierDiff n D x y) :=
    sem_mem_exit_diff.mpr ⟨hj,⟨hxs,hys⟩,fun q => q.2 hy⟩
  rw [Finset.card_erase_of_mem inside] at lower
  have pos := Finset.card_pos.mpr ⟨(j,s),inside⟩
  have flow := carrier_flow_diff h x y hxy (by rw [sem_supp_out graph sem]; simp)
  rw [sem_surplus_diff h.1 b hb hxy eligible] at flow
  omega
end DifferenceBound
