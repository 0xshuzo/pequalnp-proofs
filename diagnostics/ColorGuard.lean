import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_554_aux.ColorGuard
variable {V K : Type} [DecidableEq V] [Fintype V] [DecidableEq K] [Fintype K]
abbrev Rule (V : Type) := Finset V→Bool
abbrev Rails (V : Type) := Finset V→Finset V→Bool

def pos (h : V→K) (J : Finset K) (x : Finset V) := x.filter (fun i=>h i∈J)
def neg (h : V→K) (J : Finset K) (x : Finset V) :=
  Finset.univ.filter (fun i=> h i∉J ∨ ∃j∈x,j≠i ∧ h j=h i)
def test (D : Rails V) (h : V→K) (J : Finset K) : Rule V := fun x => D (pos h J x) (neg h J x)

theorem mono_test {D : Rails V}
    (inc : ∀ {a b u v},a⊆b → u⊆v → D a u=true → D b v=true)
    (h : V→K) (J : Finset K) {x y : Finset V} (sub : x⊆y) :
    test D h J x=true → test D h J y=true := by
  apply inc
  · intro i hi
    have z:=Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨sub z.1,z.2⟩
  · intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases (Finset.mem_filter.mp hi).2 with absent|⟨j,hj,ne,eq⟩
    · exact Or.inl absent
    · exact Or.inr ⟨j,sub hj,ne,eq⟩

theorem positive {D : Rails V} {f : Rule V}
    (diag : ∀x,D x xᶜ=f x)
    (inc : ∀ {a t u},t⊆u → D a t=true → D a u=true)
    {x : Finset V} (yes : f x=true) (h : V→K) :
    test D h (x.image h) x=true := by
  have hp : pos h (x.image h) x=x := by
    ext i
    simp only [pos,Finset.mem_filter]
    exact ⟨And.left,fun m=>⟨m,Finset.mem_image_of_mem h m⟩⟩
  have hn : xᶜ⊆neg h (x.image h) x := by
    intro i hi
    have outside:=Finset.mem_compl.mp hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    by_cases m : h i∈x.image h
    · obtain ⟨j,hj,eq⟩:=Finset.mem_image.mp m
      exact Or.inr ⟨j,hj,fun e=>outside (e ▸ hj),eq⟩
    · exact Or.inl m
  unfold test
  rw [hp]
  exact inc hn ((diag x).trans yes)

theorem negative {D : Rails V} {f : Rule V}
    (diag : ∀x,D x xᶜ=f x)
    (inc : ∀ {a t u},t⊆u → D a t=true → D a u=true)
    (mono : ∀{a b},a⊆b → f a=true → f b=true)
    {y : Finset V} (no : f y=false) {h : V→K}
    (inj : Set.InjOn h (↑y : Set V)) (J : Finset K) :
    test D h J y=false := by
  have hn : neg h J y ⊆ (pos h J y)ᶜ := by
    intro i hi
    apply Finset.mem_compl.mpr
    intro pi
    have z:=Finset.mem_filter.mp pi
    rcases (Finset.mem_filter.mp hi).2 with absent|⟨j,hj,ne,eq⟩
    · exact absent z.2
    · exact ne (inj hj z.1 eq)
  cases eq : test D h J y with
  | false => rfl
  | true =>
    have z:=inc hn eq
    rw [diag] at z
    have bad:=mono (Finset.filter_subset _ y) z
    rw [no] at bad
    contradiction

def circuit (D : Rails V) (H : Finset (V→K)) : Rule V := fun x =>
  decide (∀h∈H,∃J∈(Finset.univ : Finset K).powerset,test D h J x=true)

theorem monotonic {D : Rails V} (H : Finset (V→K))
    (inc : ∀ {a b u v},a⊆b → u⊆v → D a u=true → D b v=true)
    {x y : Finset V} (sub : x⊆y) (hx : circuit D H x=true) : circuit D H y=true := by
  apply decide_eq_true
  intro h hh
  obtain ⟨J,hj,fit⟩:=of_decide_eq_true hx h hh
  exact ⟨J,hj,mono_test inc h J sub fit⟩

theorem sparse_agree {D : Rails V} {f : Rule V} (H : Finset (V→K)) (k : Nat)
    (diag : ∀x,D x xᶜ=f x)
    (inc : ∀ {a t u},t⊆u → D a t=true → D a u=true)
    (mono : ∀{a b},a⊆b → f a=true → f b=true)
    (perfect : ∀y : Finset V,y.card≤k → ∃h∈H,Set.InjOn h (↑y : Set V))
    {x : Finset V} (small : x.card≤k) : circuit D H x=f x := by
  cases ans : f x with
  | false =>
    apply decide_eq_false
    intro all
    obtain ⟨h,hh,hx⟩:=perfect x small
    obtain ⟨J,j,yes⟩:=all h hh
    rw [negative diag inc mono ans hx J] at yes
    contradiction
  | true =>
    apply decide_eq_true
    intro h hh
    exact ⟨x.image h,Finset.mem_powerset.mpr (Finset.subset_univ _),positive diag inc ans h⟩

end PEqualNP.Outside.L_clb_554_aux.ColorGuard
