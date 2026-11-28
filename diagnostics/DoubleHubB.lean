import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_10007.DoubleHub

variable {P T : Type*} (inc : P → T → Prop) (A B : P → Prop) (X Y : T → Prop)
variable (p : P) (Alegal : ∀ x t, A x → X t → ¬ inc x t)
  (Blegal : ∀ x t, B x → Y t → ¬ inc x t)
  (hub : ∀ t, ¬ inc p t → X t ∨ Y t)

/-- A line meeting both of the only boxes that cover the hub passes through it. -/
include Alegal Blegal hub in
theorem common {x y t} (ax : A x) (by_ : B y) (xt : inc x t) (yt : inc y t) : inc p t := by
  by_contra n
  rcases hub t n with hx|hy
  · exact Alegal x t ax hx xt
  · exact Blegal y t by_ hy yt

variable (away : ∀ x, x ≠ p → ∃ t, inc x t ∧ ¬ inc p t)
  (join : ∀ x y : P, x ≠ y → ∃ t, inc x t ∧ inc y t)
  (unique : ∀ {x : P} {s t : T}, x ≠ p → inc p s → inc x s → inc p t → inc x t → s=t)

include Alegal Blegal hub away in
theorem disjoint {x} (ax : A x) (bx : B x) : x=p := by
  by_contra h
  obtain ⟨t,xt,pt⟩ := away x h
  exact pt (common inc A B X Y p Alegal Blegal hub ax bx xt xt)

/-- With a non-hub point on each side, the two row shores lie on a single
line through the hub and have disjoint complements of the hub. -/
include Alegal Blegal hub away join unique in
theorem onOneLine (a b : P) (aa : A a) (bb : B b) (ap : a ≠ p) (bp : b ≠ p) :
    ∃ t, inc p t ∧ (∀ z, A z ∨ B z → inc z t) ∧ (∀ z, A z → B z → z=p) := by
  have sep : ∀ {x}, A x → B x → x=p := fun {x} ax bx => disjoint inc A B X Y p Alegal Blegal hub away ax bx
  have meet : ∀ {x y t}, A x → B y → inc x t → inc y t → inc p t := fun {x y t} ax by_ xt yt => common inc A B X Y p Alegal Blegal hub ax by_ xt yt
  have ne : a ≠ b := by
    rintro rfl
    exact ap (sep aa bb)
  obtain ⟨t,at_,bt⟩ := join a b ne
  have pt := meet aa bb at_ bt
  refine ⟨t,pt,?_,fun _ za zb => sep za zb⟩
  intro z h
  rcases h with za|zb
  · have diff : z ≠ b := by
      rintro rfl
      exact bp (sep za bb)
    obtain ⟨s,zs,bs⟩ := join z b diff
    have eq := unique bp (meet za bb zs bs) bs pt bt
    exact eq ▸ zs
  · have diff : a ≠ z := by
      rintro rfl
      exact ap (sep aa zb)
    obtain ⟨s,as_,zs⟩ := join a z diff
    have eq := unique ap (meet aa zb as_ zs) as_ pt at_
    exact eq ▸ zs

end PEqualNP.Outside.L_meta_10007.DoubleHub
