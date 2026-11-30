import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9471.BoundedFamilies
open PEqualNP.ProofComplexity PEqualNP.Search

abbrev V := Fin 6 × Fin 5
abbrev C := Clause V
abbrev Xt := V → Bool
def Sat (x : Xt) (c : C) := ∃ l∈c, x l.1=l.2
def Twin (x : Xt) (p : Fin 6) (h : Fin 5) := ∃ q : Fin 6,q≠p ∧ x (q,h)=true
def Absent (x : Xt) (p : Fin 6) := ∀ h : Fin 5,x (p,h)≠true
def Both : List V → Xt → Prop
  | [], x => ∃ p, Absent x p
  | (p,h)::ch, x => Absent x p ∨ (x (p,h)=true ∧ (Twin x p h ∨ Both ch x))
def Thin (x : Xt) := ∀ p h k, x (p,h)=true → x (p,k)=true → h=k
def Extends (x y : Xt) :=
  (∀ p h, x (p,h)=true → y (p,h)=true) ∧ (∀ p, Absent x p → Absent y p)
def Simple (c : C) :=
  ∀ p h k, ((p,h),false)∈c → ((p,k),false)∈c → h=k

theorem capture_extends {x y : Xt} (ex : Extends x y) : ∀ ch, Both ch x → Both ch y := by
  intro ch
  induction ch with
  | nil => rintro ⟨p,gone⟩; exact ⟨p,ex.2 p gone⟩
  | cons v ch ih =>
    obtain ⟨p,h⟩ := v
    rintro (gone|⟨hit,(twin|next)⟩)
    · exact Or.inl (ex.2 p gone)
    · obtain ⟨q,diff,e⟩ := twin
      exact Or.inr ⟨ex.1 p h hit, Or.inl ⟨q,diff,ex.1 q h e⟩⟩
    · exact Or.inr ⟨ex.1 p h hit, Or.inr (ih next)⟩

theorem thin_miss {c : C} (sc : Simple c) {x : Xt} (miss : ¬Sat x c) :
    ∃ y, Thin y ∧ Extends y x ∧ ¬Sat y c := by
  classical
  let need (p : Fin 6) (h : Fin 5) := ((p,h),false)∈c
  let sel (p : Fin 6) : Fin 5 := if e : ∃ h, need p h then e.choose else
    if f : ∃ h,x (p,h)=true then f.choose else 0
  have forced {p h} (e : need p h) : x (p,h)=true := by
    cases eqn : x (p,h) with
    | false => exact (miss ⟨((p,h),false),e,eqn⟩).elim
    | true => rfl
  have kept {p h} (e : need p h) : sel p=h := by
    have has : ∃ k,need p k := ⟨h,e⟩
    simp only [sel,dif_pos has]
    exact sc _ _ _ has.choose_spec e
  have live {p : Fin 6} (someHit : ∃ h,x (p,h)=true) : x (p,sel p)=true := by
    by_cases has : ∃ h,need p h
    · simpa only [sel,dif_pos has] using forced has.choose_spec
    · simpa only [sel,dif_neg has,dif_pos someHit] using someHit.choose_spec
  let y : Xt := fun v => x v && decide (v.2=sel v.1)
  have hit {p h} : y (p,h)=true ↔ x (p,h)=true ∧ h=sel p := by simp [y]
  refine ⟨y,?_,⟨?_,?_⟩,?_⟩
  · intro p h k a b
    exact (hit.mp a).2.trans (hit.mp b).2.symm
  · intro p h a
    exact (hit.mp a).1
  · intro p absent h e
    exact absent (sel p) (hit.mpr ⟨live ⟨h,e⟩,rfl⟩)
  · rintro ⟨⟨⟨p,h⟩,b⟩,mem,eqn⟩
    cases b with
    | false =>
      have yhit := hit.mpr (And.intro (forced mem) (kept mem).symm)
      change y (p,h)=false at eqn
      rw [eqn] at yhit
      contradiction
    | true => exact miss ⟨((p,h),true),mem,(hit.mp eqn).1⟩

theorem first_sleep_equiv {c : C} (sc : Simple c) (ch : List V) :
    (∀ x : Xt, Thin x → ¬Sat x c → Both ch x) ↔
    (∀ x : Xt, ¬Sat x c → Both ch x) := by
  constructor
  · intro partialOwn x miss
    obtain ⟨y,thin,ex,ym⟩ := thin_miss sc miss
    exact capture_extends ex ch (partialOwn y thin ym)
  · intro full x _ miss
    exact full x miss

end PEqualNP.Outside.L_meta_9471.BoundedFamilies
