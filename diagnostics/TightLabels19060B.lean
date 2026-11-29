import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_19060
open scoped BigOperators
abbrev Label := Finset (Fin 8)
def signature (p : Fin 16) : Label := Finset.univ.filter fun j : Fin 8 =>
  Nat.testBit p.val (j.val / 2) = decide (j.val % 2 = 1)
def codes : Finset Label := Finset.univ.image signature
theorem codes_card : codes.card=16 := by decide +kernel
theorem codes_width (p : Fin 16) : (signature p).card=4 := by
  have h : ∀ i : Fin 16, (signature i).card=4 := by decide +kernel
  exact h p
theorem capacity : ∀ a : Label, 2 ≤ a.card →
    (codes.filter (fun t => a⊆t)).card ≤ 4 := by decide +kernel

def Rich (a : Label) : Prop := 2≤a.card ∧ a.card<4
instance (a : Label) : Decidable (Rich a) := inferInstanceAs (Decidable (2≤a.card ∧ a.card<4))

def Generated (S : Finset Label) : Prop := ∀ t∈S, 2≤t.card →
  ∃ a∈S, ∃ b∈S, a⊂t ∧ b⊂t ∧ a∪b=t

theorem twoAuxiliaries (S : Finset Label) (hS : Generated S)
    (t : Label) (ht : t∈S) (cw : t.card=4) :
    ∃ a∈S, ∃ b∈S, a≠b ∧ Rich a ∧ Rich b ∧ a⊆t ∧ b⊆t := by
  obtain ⟨a,ha,b,hb,at',bt',eq⟩ := hS t ht (by omega)
  have ca := Finset.card_lt_card at'
  have cb := Finset.card_lt_card bt'
  have bound := Finset.card_union_le a b
  rw [eq] at bound
  have sub (x : Label) (mem : x∈S) (strict : x⊂t) (cx : x.card=3) :
      ∃ y∈S, x≠y ∧ Rich y ∧ y⊆t := by
    obtain ⟨u,hu,v,hv,ux,vx,union⟩ := hS x mem (by omega)
    have cu := Finset.card_lt_card ux
    have cv := Finset.card_lt_card vx
    have bound' := Finset.card_union_le u v
    rw [union] at bound'
    by_cases e : 2 ≤ u.card
    · exact ⟨u,hu,ne_of_gt (show x.card>u.card by omega) ∘ congrArg Finset.card,
        ⟨e,by omega⟩,ux.1.trans strict.1⟩
    · exact ⟨v,hv,ne_of_gt (show x.card>v.card by omega) ∘ congrArg Finset.card,
        ⟨by omega,by omega⟩,vx.1.trans strict.1⟩
  by_cases ea : 2≤a.card
  · by_cases eb : 2≤b.card
    · have ne : a≠b := by
        rintro rfl
        simp only [Finset.union_self] at eq
        exact at'.ne eq
      exact ⟨a,ha,b,hb,ne,⟨ea,by omega⟩,⟨eb,by omega⟩,at'.1,bt'.1⟩
    · obtain ⟨y,hy,ne,r,le⟩ := sub a ha at' (by omega)
      exact ⟨a,ha,y,hy,ne,⟨ea,by omega⟩,r,at'.1,le⟩
  · obtain ⟨y,hy,ne,r,le⟩ := sub b hb bt' (by omega)
    exact ⟨b,hb,y,hy,ne,⟨by omega,by omega⟩,r,bt'.1,le⟩

theorem generatedPrice (S : Finset Label) (hS : Generated S) (wanted : codes⊆S) :
    24 ≤ (S.filter fun t => 2≤t.card).card := by
  classical
  let aux := S.filter Rich
  have low (t : Label) (ht : t∈codes) : 2 ≤ (aux.filter fun a => a⊆t).card := by
    have width : t.card=4 := by
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ht
      exact codes_width p
    obtain ⟨a,ha,b,hb,ne,ra,rb,at',bt'⟩ := twoAuxiliaries S hS t (wanted ht) width
    exact Finset.one_lt_card.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha,ra⟩,at'⟩,
      b,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hb,rb⟩,bt'⟩,ne⟩
  have doubleCount : (∑ t∈codes, (aux.filter fun a => a⊆t).card)
        = ∑ a∈aux, (codes.filter fun t => a⊆t).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have lhs := Finset.sum_le_sum low
  have rhs := Finset.sum_le_sum (s:=aux) (g:=fun _ => 4) (fun a ha =>
    capacity a (Finset.mem_filter.mp ha).2.1)
  rw [doubleCount] at lhs
  simp only [Finset.sum_const,smul_eq_mul,codes_card] at lhs rhs
  have many : 8 ≤ aux.card := by omega
  have dis : Disjoint codes aux := by
    refine Finset.disjoint_left.mpr ?_
    intro t hc ha
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hc
    have r := (Finset.mem_filter.mp ha).2
    exact (Nat.not_lt_of_ge (codes_width p).ge) r.2
  have inc : codes∪aux ⊆ S.filter fun t => 2≤t.card := by
    intro t ht
    rcases Finset.mem_union.mp ht with h|h
    · refine Finset.mem_filter.mpr ⟨wanted h,?_⟩
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
      rw [codes_width]; decide
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2.1⟩
  have size := Finset.card_le_card inc
  rw [Finset.card_union_of_disjoint dis,codes_card] at size
  omega

theorem tightLabels (S : Finset Label) (hS : Generated S) (wanted : codes⊆S)
    (cut : (S.filter fun t => 2≤t.card).card ≤ 24) :
    let aux := S.filter Rich
    aux.card = 8 ∧ (∀ a∈aux, a.card=2 ∧ (codes.filter fun t=>a⊆t).card=4) ∧
      ∀ t∈codes, (aux.filter fun a=>a⊆t).card=2 := by
  classical
  let aux := S.filter Rich
  have low (t : Label) (ht : t∈codes) : 2 ≤ (aux.filter fun a => a⊆t).card := by
    have width : t.card=4 := by
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ht
      exact codes_width p
    obtain ⟨a,ha,b,hb,ne,ra,rb,at',bt'⟩ := twoAuxiliaries S hS t (wanted ht) width
    exact Finset.one_lt_card.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha,ra⟩,at'⟩,
      b,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hb,rb⟩,bt'⟩,ne⟩
  have doubleCount : (∑ t∈codes, (aux.filter fun a => a⊆t).card)
        = ∑ a∈aux, (codes.filter fun t => a⊆t).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have lhs := Finset.sum_le_sum low
  have rhs := Finset.sum_le_sum (s:=aux) (g:=fun _ => 4) (fun a ha =>
    capacity a (Finset.mem_filter.mp ha).2.1)
  rw [doubleCount] at lhs
  simp only [Finset.sum_const,smul_eq_mul,codes_card] at lhs rhs
  have many : 8 ≤ aux.card := by omega
  have dis : Disjoint codes aux := by
    refine Finset.disjoint_left.mpr ?_
    intro t hc ha
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hc
    have r := (Finset.mem_filter.mp ha).2
    exact (Nat.not_lt_of_ge (codes_width p).ge) r.2
  have inc : codes∪aux ⊆ S.filter fun t => 2≤t.card := by
    intro t ht
    rcases Finset.mem_union.mp ht with h|h
    · refine Finset.mem_filter.mpr ⟨wanted h,?_⟩
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
      rw [codes_width]; decide
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2.1⟩
  have size := Finset.card_le_card inc
  rw [Finset.card_union_of_disjoint dis,codes_card] at size
  have eight : aux.card=8 := by omega
  have total : (∑ a∈aux, (codes.filter fun t=>a⊆t).card) = 32 := by omega
  have cap (a : Label) (ha : a∈aux) : (codes.filter fun t => a⊆t).card ≤ 4 :=
    capacity a (Finset.mem_filter.mp ha).2.1
  refine ⟨eight,?_,?_⟩
  · intro a ha
    have ca := cap a ha
    have sat : (codes.filter fun t=>a⊆t).card=4 := by
      by_contra ne
      have h := Finset.sum_lt_sum cap ⟨a,ha,by omega⟩
      simp only [Finset.sum_const,smul_eq_mul,eight,total] at h
      omega
    refine ⟨?_,sat⟩
    have rich := (Finset.mem_filter.mp ha).2.1
    by_contra ne
    have tri : 3≤a.card := by omega
    have cap3 : ∀ a : Label, 3≤a.card → (codes.filter fun t=>a⊆t).card≤2 := by decide +kernel
    have bound := cap3 a tri
    omega
  · intro t ht
    change (aux.filter fun a=>a⊆t).card=2
    have base := low t ht
    by_contra ne
    have strict : 2 < (aux.filter fun a=>a⊆t).card := lt_of_le_of_ne base (Ne.symm ne)
    have h := Finset.sum_lt_sum low ⟨t,ht,strict⟩
    rw [doubleCount,total] at h
    simp only [Finset.sum_const,smul_eq_mul,codes_card] at h
    omega

end PEqualNP.Outside.L_meta_19060
