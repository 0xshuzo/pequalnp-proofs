import Mathlib
namespace ForcedStars
variable {P Q T : Type}
def sound (E : P → Q → Prop) (left : T → P → Prop) (right : T → Q → Prop) : Prop :=
  ∀ (x : P → Prop) (y : Q → Prop),
    (∀ t, (∃ a, x a ∧ left t a) ∨ (∃ b, y b ∧ right t b)) →
      ∃ a b, x a ∧ y b ∧ E a b
def full (E : P → Q → Prop) (left : T → P → Prop) (right : T → Q → Prop) (p : P) : Prop :=
  ∀ q, E p q → ∀ t, left t p ∨ right t q
theorem forced {E : P → Q → Prop} {left : T → P → Prop} {right : T → Q → Prop}
    (S : sound E left right) {p : P} (paid : full E left right p) :
    ∃ t, ¬ left t p ∧ (∀ q, right t q ↔ E p q) ∧
      ∀ z, full E left right z → (∃ q, E z q ∧ ¬ E p q) → left t z := by
  classical
  have h : ¬ (∀ t, left t p ∨ ∃ b, ¬ E p b ∧ right t b) := by
    intro allhit
    obtain ⟨a,b,ha,hb,hab⟩ := S (fun a => a = p) (fun b => ¬ E p b) (fun t => by
      rcases allhit t with row | col
      · exact Or.inl ⟨p,rfl,row⟩
      · exact Or.inr col)
    subst a
    exact hb hab
  push_neg at h
  obtain ⟨t,miss,clean⟩ := h
  have eqv : ∀ q, right t q ↔ E p q := by
    intro q
    constructor
    · intro yes
      by_contra bad
      exact clean q bad yes
    · intro edge
      exact (paid q edge t).resolve_left miss
  refine ⟨t,miss,eqv,?_⟩
  intro z hz ex
  obtain ⟨q,ez,nonedge⟩ := ex
  exact (hz q ez t).resolve_right (fun v => nonedge ((eqv q).mp v))
end ForcedStars
namespace TwoStarCNF
variable {P Q : Type}
def touch {X : Type} (s t : X → Prop) := ∃ a, s a ∧ t a

structure Frame (E : P → Q → Prop) (u v : P) where
  point : P → Prop
  line : Q → Prop
  gu : P → Prop
  gv : P → Prop
  pu : point u
  pv : point v
  crossU : gu v
  crossV : gv u
  ownU : ¬ gu u
  ownV : ¬ gv v
  inU : ∀ j, E u j → line j
  inV : ∀ j, E v j → line j
  safe : ∀ (x : P → Prop) (y : Q → Prop),
    touch x point → touch y line →
    (touch x gu ∨ touch y (E u)) →
    (touch x gv ∨ touch y (E v)) → ∃ a b, x a ∧ y b ∧ E a b

theorem canonical {E : P → Q → Prop} {u v : P} (uv : u ≠ v)
    (sep : ∀ a b c, a ≠ b → a ≠ c → ∃ j, E a j ∧ ¬ E b j ∧ ¬ E c j)
    (f : Frame E u v) :
    (∀ z, f.point z ↔ z = u ∨ z = v) ∧
    (∀ j, f.line j ↔ E u j ∨ E v j) ∧
    (∀ z, f.gu z ↔ z = v) ∧ (∀ z, f.gv z ↔ z = u) := by
  classical
  constructor
  · intro z
    constructor
    · intro yes
      by_contra! hn
      obtain ⟨j,uj,zj,_⟩ := sep u z z (Ne.symm hn.1) (Ne.symm hn.1)
      obtain ⟨k,vk,zk,_⟩ := sep v z z (Ne.symm hn.2) (Ne.symm hn.2)
      obtain ⟨a,b,ha,hb,e⟩ := f.safe (fun a => a = z) (fun b => ¬ E z b)
        ⟨z,rfl,yes⟩ ⟨j,zj,f.inU j uj⟩ (.inr ⟨j,zj,uj⟩) (.inr ⟨k,zk,vk⟩)
      subst a
      exact hb e
    · rintro (rfl | rfl)
      · exact f.pu
      · exact f.pv
  constructor
  · intro j
    constructor
    · intro yes
      obtain ⟨a,b,ha,hb,e⟩ := f.safe (fun a => a = u ∨ a = v) (fun b => b = j)
        ⟨u,.inl rfl,f.pu⟩ ⟨j,rfl,yes⟩ (.inl ⟨v,.inr rfl,f.crossU⟩)
        (.inl ⟨u,.inl rfl,f.crossV⟩)
      subst b
      rcases ha with rfl | rfl
      · exact .inl e
      · exact .inr e
    · rintro (h|h)
      · exact f.inU _ h
      · exact f.inV _ h
  constructor
  · intro z
    constructor
    · intro yes
      by_contra ne
      obtain ⟨j,vj,uj,zj⟩ := sep v u z (Ne.symm uv) (Ne.symm ne)
      obtain ⟨a,b,ha,hb,e⟩ := f.safe (fun a => a = u ∨ a = z) (fun b => b = j)
        ⟨u,.inl rfl,f.pu⟩ ⟨j,rfl,f.inV j vj⟩ (.inl ⟨z,.inr rfl,yes⟩)
        (.inl ⟨u,.inl rfl,f.crossV⟩)
      subst b
      rcases ha with rfl | rfl
      · exact uj e
      · exact zj e
    · rintro rfl
      exact f.crossU
  · intro z
    constructor
    · intro yes
      by_contra ne
      obtain ⟨j,uj,vj,zj⟩ := sep u v z uv (Ne.symm ne)
      obtain ⟨a,b,ha,hb,e⟩ := f.safe (fun a => a = v ∨ a = z) (fun b => b = j)
        ⟨v,.inl rfl,f.pv⟩ ⟨j,rfl,f.inU j uj⟩ (.inl ⟨v,.inl rfl,f.crossU⟩)
        (.inl ⟨z,.inr rfl,yes⟩)
      subst b
      rcases ha with rfl | rfl
      · exact vj e
      · exact zj e
    · rintro rfl
      exact f.crossV
end TwoStarCNF
namespace TwoStarCNF
open ForcedStars
theorem classify {P Q : Type} {E : P → Q → Prop} {u v : P} (uv : u ≠ v)
    (sep : ∀ a b c, a ≠ b → a ≠ c → ∃ j, E a j ∧ ¬ E b j ∧ ¬ E c j)
    {left : Fin 4 → P → Prop} {right : Fin 4 → Q → Prop}
    (S : ForcedStars.sound E left right) (fu : ForcedStars.full E left right u)
    (fv : ForcedStars.full E left right v) :
    ∃ a b c d : Fin 4, (∀ t, t=a ∨ t=b ∨ t=c ∨ t=d) ∧
      (∀ z, left a z ↔ z = u ∨ z = v) ∧ (∀ j, ¬ right a j) ∧
      (∀ z, ¬ left b z) ∧ (∀ j, right b j ↔ E u j ∨ E v j) ∧
      (∀ z, left c z ↔ z = v) ∧ (∀ j, right c j ↔ E u j) ∧
      (∀ z, left d z ↔ z = u) ∧ (∀ j, right d j ↔ E v j) := by
  classical
  obtain ⟨hu,uh,nh,_⟩ := sep u v v uv uv
  obtain ⟨hv,vh,mh,_⟩ := sep v u u (Ne.symm uv) (Ne.symm uv)
  obtain ⟨c,cu,rc,cvis⟩ := ForcedStars.forced S fu
  obtain ⟨d,dv,rd,dvis⟩ := ForcedStars.forced S fv
  have cv := cvis v fv ⟨hv,vh,mh⟩
  have du := dvis u fu ⟨hu,uh,nh⟩
  have ha : ∃ a, ∀ j, ¬ right a j := by
    by_contra! no
    obtain ⟨x,y,hx,_,_⟩ := S (fun _ => False) (fun _ => True) (fun t => by
      obtain ⟨y,hy⟩ := no t
      exact .inr ⟨y,trivial,hy⟩)
    exact hx
  have hb : ∃ b, ∀ z, ¬ left b z := by
    by_contra! no
    obtain ⟨x,y,_,hy,_⟩ := S (fun _ => True) (fun _ => False) (fun t => by
      obtain ⟨x,hx⟩ := no t
      exact .inl ⟨x,trivial,hx⟩)
    exact hy
  obtain ⟨a,ra⟩ := ha
  obtain ⟨b,lb⟩ := hb
  have au := (fu hu uh a).resolve_right (ra hu)
  have av := (fv hv vh a).resolve_right (ra hv)
  have bu : ∀ j, E u j → right b j := fun j e => (fu j e b).resolve_left (lb u)
  have bv : ∀ j, E v j → right b j := fun j e => (fv j e b).resolve_left (lb v)
  have ab : a ≠ b := fun h => by subst b; exact lb u au
  have ac : a ≠ c := fun h => by subst c; exact cu au
  have ad : a ≠ d := fun h => by subst d; exact dv av
  have bc : b ≠ c := fun h => by subst c; exact lb v cv
  have bd : b ≠ d := fun h => by subst d; exact lb u du
  have cd : c ≠ d := fun h => by subst d; exact dv cv
  have ex : ∀ t : Fin 4, t = a ∨ t = b ∨ t = c ∨ t = d := by
    have fin : ∀ a b c d : Fin 4, a≠b → a≠c → a≠d → b≠c → b≠d → c≠d →
        ∀ t : Fin 4, t=a ∨ t=b ∨ t=c ∨ t=d := by decide
    exact fin a b c d ab ac ad bc bd cd
  let f : Frame E u v := {
    point := left a, line := right b, gu := left c, gv := left d
    pu := au, pv := av, crossU := cv, crossV := du, ownU := cu, ownV := dv
    inU := bu, inV := bv
    safe := by
      intro x y hp hl gc gd
      apply S x y
      intro t
      rcases ex t with h|h|h|h
      · subst t
        exact Or.inl hp
      · subst t
        exact Or.inr hl
      · subst t
        rcases gc with h|⟨j,hj,ej⟩
        · exact Or.inl h
        · exact Or.inr ⟨j,hj,(rc j).2 ej⟩
      · subst t
        rcases gd with h|⟨j,hj,ej⟩
        · exact Or.inl h
        · exact Or.inr ⟨j,hj,(rd j).2 ej⟩ }
  obtain ⟨one,two,three,four⟩ := canonical uv sep f
  exact ⟨a,b,c,d,ex,one,ra,lb,two,three,rc,four,rd⟩
end TwoStarCNF
