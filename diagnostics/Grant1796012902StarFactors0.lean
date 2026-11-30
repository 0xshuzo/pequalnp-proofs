import PEqualNP.Defs

namespace Grant9792.StarFactors
variable {V : Type} (G : SimpleGraph V)
def Safe (A B T : V → Prop) := ∀ a b t, A a → B b → T t →
  G.Adj a b ∨ G.Adj a t ∨ G.Adj b t

/-- With the same two leaves in both remaining masks, the opposite mask
is forced to the unique common neighbour. -/
theorem singletonSide {A B T : V → Prop} (h : Safe G A B T) {c y z : V}
    (different : y ≠ z) (cy : G.Adj c y) (cz : G.Adj c z)
    (unique : ∀ x, G.Adj x y → G.Adj x z → x = c)
    (by_ : B y) (bz : B z) (ty : T y) (tz : T z) :
    ∀ x, A x → x = c := by
  intro x hx
  have one (v : V) (hv : B v) (tv : T v) : G.Adj x v := by
    rcases h x v v hx hv tv with hit|hit|loop
    · exact hit
    · exact hit
    · exact False.elim (G.loopless v loop)
  exact unique x (one y by_ ty) (one z bz tz)

/-- If the center is present in the first and third masks, all names of
the second are neighbours, and each nonedge between the first and third
must cover the entire second mask by its two neighbourhoods. -/
theorem twoCenters {A B T : V → Prop} (h : Safe G A B T) {c : V}
    (ha : A c) (ht : T c) :
    (∀ y, B y → G.Adj c y) ∧
    ∀ x t, A x → T t → ¬G.Adj x t →
      ∀ y, B y → G.Adj x y ∨ G.Adj t y := by
  constructor
  · intro y hy
    rcases h c y c ha hy ht with hit|loop|hit
    · exact hit
    · exact False.elim (G.loopless c loop)
    · exact hit.symm
  · intro x t hx ht' no y hy
    rcases h x y t hx hy ht' with hit|bad|hit
    · exact Or.inl hit
    · exact False.elim (no bad)
    · exact Or.inr hit.symm

/-- With a center singleton, the two exceptional parts form an original
biclique. This includes overlapping names: a loop is impossible. -/
theorem exceptional {A B T : V → Prop} (h : Safe G A B T) {c : V}
    (hc : A c) {b t : V} (hb : B b) (ht : T t)
    (eb : ¬G.Adj c b) (et : ¬G.Adj c t) : G.Adj b t :=
  ((h c b t hc hb ht).resolve_left eb).resolve_left et

theorem threeLeaves {A B T : V → Prop} (h : Safe G A B T) {x t : V}
    (hx : A x) (ht : T t) {i j k : V} (bi : B i) (bj : B j) (bk : B k)
    (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (ux : ∀ u v, B u → B v → G.Adj x u → G.Adj x v → u=v)
    (ut : ∀ u v, B u → B v → G.Adj t u → G.Adj t v → u=v) : G.Adj x t := by
  classical
  by_contra no
  have hit (y : V) (hy : B y) : G.Adj x y ∨ G.Adj t y := by
    rcases h x y t hx hy ht with a|b|d
    · exact Or.inl a
    · exact False.elim (no b)
    · exact Or.inr d.symm
  rcases hit i bi with xi|ti <;> rcases hit j bj with xj|tj <;>
    rcases hit k bk with xk|tk <;>
    first | exact ij (ux i j bi bj xi xj) | exact ij (ut i j bi bj ti tj)
          | exact ik (ux i k bi bk xi xk) | exact ik (ut i k bi bk ti tk)
          | exact jk (ux j k bj bk xj xk) | exact jk (ut j k bj bk tj tk)

end Grant9792.StarFactors
