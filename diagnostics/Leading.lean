import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171437_aux.Leading

/-- A monomial keeps every occurrence of a graph input, including repetitions. -/
abbrev Term (n : ℕ) := List (Fin n)
def holds {n} (x : Finset (Fin n)) (t : Term n) : Prop := ∀i∈t,i∈x

/-- For a monotone graph promise whose first positive layer has uniform weight r,
the least-degree component is exact if each required monomial has a squarefree derivation. -/
theorem minimum_part {n r : ℕ} (terms : Finset (Term n)) (target : Finset (Fin n)→Prop)
    (increasing : ∀x y,x⊆y → target x → target y)
    (frontier : ∀x,target x → ∃u,u⊆x ∧ u.card=r ∧ target u)
    (zero : ∀u,u.card<r → ¬∃t∈terms,holds u t)
    (onLayer : ∀u,u.card=r → ((∃t∈terms,holds u t) ↔ target u))
    (parse : ∀u,u.card=r → target u → ∃t∈terms,t.Nodup ∧ holds u t) :
    (∀t∈terms,r≤t.length) ∧
    ∀x,target x ↔ ∃t∈terms,t.length=r ∧ holds x t := by
  classical
  have sup (t : Term n) : holds t.toFinset t := by intro i hi;simpa using hi
  have card (t : Term n) (ht : t∈terms) : r≤t.toFinset.card := by
    by_contra h
    exact zero t.toFinset (by omega) ⟨t,ht,sup t⟩
  have le (t : Term n) : t.toFinset.card≤t.length := List.toFinset_card_le _
  refine ⟨fun t ht=>(card t ht).trans (le t),?_⟩
  intro x
  constructor
  · intro good
    obtain ⟨u,sub,sz,yes⟩:=frontier x good
    obtain ⟨t,ht,nd,fits⟩:=parse u sz yes
    have below : t.toFinset⊆u := by intro i hi;exact fits i (by simpa using hi)
    have exactSz := Finset.card_le_card below
    have len : t.toFinset.card=t.length := List.toFinset_card_of_nodup nd
    exact ⟨t,ht,by have:=card t ht;omega,fun i hi=>sub (fits i hi)⟩
  · rintro ⟨t,ht,len,inside⟩
    have sz : t.toFinset.card=r := by have:=card t ht;have:=le t;omega
    apply increasing t.toFinset x _ ((onLayer t.toFinset sz).mp ⟨t,ht,sup t⟩)
    intro i hi
    exact inside i (by simpa using hi)

def Good (B a x : ℕ) (s : Bool) : Prop := a≤x ∧ (s=true ↔ a<B ∧ x=a)

theorem and_rule {B a b x y : ℕ} {u v : Bool} (left : Good B a x u) (right : Good B b y v) :
    Good B (min B (a+b)) (min B (x+y)) (if a+b<B then u && v else false) := by
  rcases left with ⟨ax,lu⟩
  rcases right with ⟨by',lv⟩
  unfold Good
  constructor
  · omega
  · by_cases s:a+b<B
    · simp [s,lu,lv];omega
    · simp [s];omega

theorem or_rule {B a b x y : ℕ} {u v : Bool} (left : Good B a x u) (right : Good B b y v) :
    Good B (min a b) (min x y) (if a<b then u else if b<a then v else u || v) := by
  rcases left with ⟨ax,lu⟩
  rcases right with ⟨by',lv⟩
  unfold Good
  constructor
  · omega
  · rcases lt_trichotomy a b with h|h|h
    · simp [h,lu];omega
    · subst b;simp [lu,lv];omega
    · simp [h,show ¬a<b by omega,lv];omega

end PEqualNP.Outside.L_meta_171437_aux.Leading
