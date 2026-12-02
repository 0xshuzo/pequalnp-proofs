import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9755.ClampEnvelope
variable {V : Type} [DecidableEq V]
abbrev Pred (V : Type) := Finset V → Prop
def Inc (a : Pred V) := ∀ ⦃x y : Finset V⦄, x⊆y → a x → a y
def along (a : Set (Finset V)) (x : Finset V) := ∃ p∈a, p ⊆ x
theorem up (a : Set (Finset V)) : Inc (along a) := by
  rintro x y sub ⟨p,h,px⟩
  exact ⟨p,h,px.trans sub⟩
def smallLow (keep : Set (Finset V)) (f : Pred V) (extra : Set (Finset V)) (x : Finset V) :=
  along keep x ∨ f x ∧ along extra x
def smallHigh (f : Pred V) (extra : Set (Finset V)) (x : Finset V) := f x ∨ along extra x

theorem required {lo hi h f : Pred V} (monoLo : Inc lo) (monoHigh : Inc hi) (monoH : Inc h)
    (correct : ∀ x, f x ↔ lo x ∨ hi x ∧ ¬h x) (order : ∀ x,lo x → hi x)
    (keep extra : Set (Finset V)) (onLo : ∀ p∈keep,lo p) (onHi : ∀ p∈extra,hi p ∧ ¬f p) :
    ∀ x, (smallLow keep f extra x → lo x) ∧ (smallHigh f extra x → hi x) ∧ (along extra x → h x) := by
  intro x
  have force (yes : along extra x) : h x := by
    obtain ⟨p,hp,px⟩ := yes
    obtain ⟨hit,falseF⟩ := onHi p hp
    apply monoH px
    by_contra no
    exact falseF ((correct p).mpr (Or.inr ⟨hit,no⟩))
  refine ⟨?_,?_,force⟩
  · rintro (⟨p,hp,px⟩|⟨fx,yes⟩)
    · exact monoLo px (onLo p hp)
    · exact ((correct x).mp fx).resolve_right (fun v => v.2 (force yes))
  · rintro (fx|⟨p,hp,px⟩)
    · exact ((correct x).mp fx).elim (order x) And.left
    · exact monoHigh px (onHi p hp).1

theorem attained {f : Pred V} (mf : Inc f) (keep extra : Set (Finset V))
    (valid : ∀ p∈keep,f p) :
    Inc (smallLow keep f extra) ∧ Inc (smallHigh f extra) ∧ Inc (along extra) ∧
    (∀ x,smallLow keep f extra x → smallHigh f extra x) ∧
    (∀ x,f x ↔ smallLow keep f extra x ∨ smallHigh f extra x ∧ ¬along extra x) := by
  classical
  have covered {x} (a : along keep x) : f x := by
    obtain ⟨p,hp,px⟩ := a
    exact mf px (valid p hp)
  refine ⟨?_,?_,up _,?_,?_⟩
  · rintro x y sub (a|⟨b,c⟩)
    · exact Or.inl (up _ sub a)
    · exact Or.inr ⟨mf sub b,up _ sub c⟩
  · rintro x y sub (a|b)
    · exact Or.inl (mf sub a)
    · exact Or.inr (up _ sub b)
  · rintro x (a|⟨fx,_⟩)
    · exact Or.inl (covered a)
    · exact Or.inl fx
  · intro x
    constructor
    · intro fx
      by_cases h : along extra x
      · exact Or.inl (Or.inr ⟨fx,h⟩)
      · exact Or.inr ⟨Or.inl fx,h⟩
    · rintro ((a|⟨fx,_⟩)|⟨z,none⟩)
      · exact covered a
      · exact fx
      · exact z.resolve_right none
end PEqualNP.Outside.L_meta_9755.ClampEnvelope
