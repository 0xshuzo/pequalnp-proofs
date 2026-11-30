import Mathlib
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
