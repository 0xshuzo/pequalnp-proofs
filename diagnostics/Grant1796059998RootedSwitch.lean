import PEqualNP.Defs
namespace RootedSwitch

def gauge (G : A → A → Bool) (color : A → Bool) (x y : A) :=
  (G x y ^^ color x) ^^ color y
def rooted (G : A → A → Bool) (p x y : A) := (G x y ^^ G x p) ^^ G p y

/-- Normalizing at one name removes an arbitrary per-name Boolean switch. -/
theorem normalize (G : A → A → Bool) (color : A → Bool) (p x y : A) :
    rooted (gauge G color) p x y = rooted G p x y := by
  unfold rooted gauge
  cases G x y <;> cases G x p <;> cases G p y <;>
    cases color p <;> cases color x <;> cases color y <;> decide

/-- On distinct names a switched disjoint union of cliques becomes a clique of
 universal vertices joined to a disjoint union of cliques after normalizing. -/
theorem cluster {A B : Type} [DecidableEq B] (f : A → B) (G : A → A → Bool)
    (color : A → Bool) (p x y : A)
    (xy : gauge G color x y = decide (f x = f y))
    (xp : gauge G color x p = decide (f x = f p))
    (py : gauge G color p y = decide (f p = f y)) :
    rooted G p x y = decide (f x=f y ∨ f x=f p ∨ f y=f p) := by
  rw [← normalize G color p x y]
  simp only [rooted,xy,xp,py]
  by_cases hx : f x = f p
  · by_cases hy : f y = f p <;> simp_all
  · by_cases hy : f y = f p <;> by_cases hxy : f x=f y <;> simp_all

/-- A symmetric alternating bilinear product turns the rooted graph into
 the original graph with the root translated to zero. -/
theorem shift (G : A → A → Bool) (add : A → A → A)
    (left : ∀ x y z, G (add x y) z = (G x z ^^ G y z))
    (right : ∀ x y z, G x (add y z) = (G x y ^^ G x z))
    (alt : ∀ x, G x x = false) (p x y : A) :
    G (add x p) (add y p) = rooted G p x y := by
  rw [left,right,right,alt]
  unfold rooted
  cases G x y <;> cases G x p <;> cases G p y <;> decide
end RootedSwitch
