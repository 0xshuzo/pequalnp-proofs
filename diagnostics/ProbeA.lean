import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_171441_aux.Probes

variable {V : Type*} [DecidableEq V]
private def flip (a b s : Finset V) := (s ∩ a) ∪ (b \ s)

private theorem flip_le (a b s : Finset V) : flip a b s ⊆ a ∪ b := by
  intro x hx
  simp only [flip,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff] at hx ⊢
  tauto

private theorem flip_flip {a b s : Finset V} (ab : Disjoint a b) (hs : s ⊆ a ∪ b) :
    flip a b (flip a b s) = s := by
  ext x
  have h : x ∈ a → x ∈ b → False := fun h k => Finset.disjoint_left.mp ab h k
  have sub : x ∈ s → x ∈ a ∨ x ∈ b := fun p => Finset.mem_union.mp (hs p)
  simp only [flip,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
  tauto

private theorem flip_card (a b s : Finset V) :
    (flip a b s).card + (s ∩ b).card = (s ∩ a).card + b.card := by
  have dis : Disjoint (s ∩ a) (b \ s) := by
    refine Finset.disjoint_left.mpr ?_
    intro x h k
    exact (Finset.mem_sdiff.mp k).2 (Finset.mem_inter.mp h).1
  have e := Finset.card_sdiff_add_card_inter b s
  unfold flip
  rw [Finset.card_union_of_disjoint dis]
  rw [Finset.inter_comm b s] at e
  omega

theorem collisions {a b : Finset V} (ab : Disjoint a b) :
    ((a ∪ b).powerset.filter (fun s => (s ∩ a).card = (s ∩ b).card)).card =
      (a ∪ b).card.choose b.card := by
  classical
  let X := (a ∪ b).powerset.filter (fun s => (s ∩ a).card = (s ∩ b).card)
  let Y := (a ∪ b).powersetCard b.card
  have fw {s : Finset V} (hs : s ∈ X) : flip a b s ∈ Y := by
    obtain ⟨_,h⟩ := Finset.mem_filter.mp hs
    apply Finset.mem_powersetCard.mpr
    refine ⟨flip_le _ _ _,?_⟩
    have hh := flip_card a b s
    omega
  have bw {s : Finset V} (hs : s ∈ Y) : flip a b s ∈ X := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (flip_le _ _ _),?_⟩
    have hh := flip_card a b (flip a b s)
    obtain ⟨ss,card⟩ := Finset.mem_powersetCard.mp hs
    rw [flip_flip ab ss] at hh
    omega
  let e : X ≃ Y := {
    toFun := fun s => ⟨_,fw s.property⟩
    invFun := fun s => ⟨_,bw s.property⟩
    left_inv := fun s => Subtype.ext (flip_flip ab (Finset.mem_powerset.mp (Finset.mem_filter.mp s.property).1))
    right_inv := fun s => Subtype.ext (flip_flip ab (Finset.mem_powersetCard.mp s.property).1) }
  have h := Fintype.card_congr e
  simpa only [X,Y,Fintype.card_coe,Finset.card_powersetCard] using h

theorem some_assignment {C : Type*} (q : Finset C) (nonempty : q.Nonempty)
    (cost : C → ℕ) (budget : ℕ) (total : (∑ c ∈ q, cost c) ≤ q.card * budget) :
    ∃ c ∈ q, cost c ≤ budget := by
  classical
  by_contra! bad
  have h : q.card * (budget + 1) ≤ ∑ c ∈ q, cost c := by
    calc q.card * (budget+1) = ∑ _c ∈ q, (budget+1) := by simp
         _ ≤ ∑ c ∈ q, cost c := Finset.sum_le_sum (fun c hc => bad c hc)
  have pos := Finset.card_pos.mpr nonempty
  rw [Nat.mul_add,Nat.mul_one] at h
  omega

end PEqualNP.Outside.L_meta_171441_aux.Probes
