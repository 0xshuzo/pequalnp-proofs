import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_239.CrossingPolar

variable {R : Type*} [CommRing R]

/-- A pure difference column divided by its own crossing gap has factor three. -/
theorem pure (c g d : R) :
    (c+d*g)^3-c^3=d*(3*c^2*g+d*(3*c*g^2+d*g^3)) := by ring

/-- Two actual low basis pairs with independently scaled gaps; either residue
of x,y is permitted to vanish after reducing by q. -/
theorem mixed_left (a b g h q x y : R) :
    (a+q*x*g)^2*(b+q*y*h)-a^2*b =
      q*(2*x*a*b*g+y*a^2*h+
        q*(x^2*g^2*b+2*x*y*a*g*h+q*x^2*y*g^2*h)) := by ring

theorem mixed_right (a b g h q x y : R) :
    (a+q*x*g)*(b+q*y*h)^2-a*b^2 =
      q*(x*b^2*g+2*y*a*b*h+
        q*(y^2*h^2*a+2*x*y*b*g*h+q*x*y^2*g*h^2)) := by ring

theorem coordinates (u v c d : R) :
    (u*c+v*d)^3 =
      u^3*c^3 + 3*u^2*v*(c^2*d) + 3*u*v^2*(c*d^2) + v^3*d^3 := by ring

/-- Projective homogeneity allows rational normalization of a one-dimensional
kernel before applying these three integral equations in the residue field. -/
theorem cube_equations (k u v : R) :
    (k*(3*u^2*v))^2 = 3*(k*u^3)*(k*(3*u*v^2)) ∧
    (k*(3*u*v^2))^2 = 3*(k*(3*u^2*v))*(k*v^3) ∧
    k*(3*u^2*v)*(k*(3*u*v^2)) = 9*(k*u^3)*(k*v^3) := by
  constructor
  · ring
  constructor <;> ring

end PEqualNP.Outside.L_gct_239.CrossingPolar
