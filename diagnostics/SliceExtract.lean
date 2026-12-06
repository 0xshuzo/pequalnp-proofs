import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_171437_aux.Extract

/-- Clamping to zero a padding pool can be used as the fixed test profile,
provided the other pool can supply the remaining ones. -/
theorem lift_pool {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (g : Finset A→Finset B→Bool) (f : Finset A→Bool)
    (U : Finset B) (M : ℕ) (pfix : Finset B)
    (sep : Disjoint pfix U)
    (lev : ∀x y,x.card+y.card=M → g x y=f x)
    (ignore : ∀x (u : Finset B),u⊆U → g x (pfix∪u)=g x pfix) :
    ∀x,pfix.card+x.card≤M → M≤pfix.card+x.card+U.card → g x pfix=f x := by
  intro x lower upper
  have price : M-(pfix.card+x.card)≤U.card:=by omega
  obtain ⟨u,sub,num⟩:=Finset.exists_subset_card_eq price
  have dis : Disjoint pfix u := sep.mono_right sub
  rw [←ignore x u sub]
  apply lev
  rw [Finset.card_union_of_disjoint dis,num]
  omega

/-- It suffices to clamp exactly on the witness and counterexample frontiers
when the outer circuit agrees with the monotone answer on the shared band. -/
theorem frontier {A : Type*} [DecidableEq A]
    (g f : Finset A→Bool) (lo hi : ℕ)
    (band : ∀x,lo≤x.card → x.card≤hi → g x=f x)
    (gmono : ∀x y,x⊆y → g x=true → g y=true)
    (pos : ∀x,f x=true → ∃z,z⊆x ∧ f z=true ∧ lo≤z.card ∧ z.card≤hi)
    (neg : ∀x,f x=false → ∃z,x⊆z ∧ f z=false ∧ lo≤z.card ∧ z.card≤hi) :
    ∀x,g x=f x := by
  intro x
  cases c:f x with
  | false =>
    obtain ⟨z,xz,bad,lower,upper⟩:=neg x c
    by_contra no
    have yes:g x=true:=by cases h:g x <;> simp_all
    have cz:=gmono x z xz yes
    rw [band z lower upper,bad] at cz
    contradiction
  | true =>
    obtain ⟨z,zx,good,lower,upper⟩:=pos x c
    exact gmono z x zx ((band z lower upper).trans good)

/-- Counting alone settles the proposed factor two as long as the pad is
not longer than the graph plus the nominal padding deficit. -/
theorem factor_two {M P R c S : ℕ} (edgeReads : M+R≤S+1)
    (padReads : P+1≤R+c) (region : P≤M+c) : 2*(P-c)≤S := by omega

theorem needed_region {M P R h c S : ℕ}
    (edgeReads : M+R≤S+1) (padReads : P+1≤R+h)
    (ch : h≤c) (cM : c≤M) (cap : S<2*(P-c)) :
    M+2*c-h<P := by omega
end PEqualNP.Outside.L_meta_171437_aux.Extract
