import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_239.FacePencil

variable {R : Type*} [CommRing R]

def tri (a b c A B C : R) : R := (c-b)*A+(a-c)*B+(b-a)*C

theorem reconstruct (a b c d A B C D x y z w : R)
    (h0 : x+y+z+w=0) (h1 : a*x+b*y+c*z+d*w=0) :
    (b-a)*(x*A+y*B+z*C+w*D)=z*tri a b c A B C+w*tri a b d A B D := by
  unfold tri
  linear_combination (b*A-a*B)*h0+(B-A)*h1

theorem faces_c (a b c d A B C D : R) :
    (b-a)*tri a c d A C D =
      (a-d)*tri a b c A B C+(c-a)*tri a b d A B D := by
  unfold tri
  ring

theorem faces_d (a b c d A B C D : R) :
    (b-a)*tri b c d B C D =
      (b-d)*tri a b c A B C+(c-b)*tri a b d A B D := by
  unfold tri
  ring

-- The two mixed monomials are recovered from the other two binary cube directions.
theorem cubic_directions (A B u v r s t z : R) :
    (r*s*t*z*(r*z-s*t))*(u*A+v*B)^3 =
    (r*s*t*z*(r*z-s*t))*(u^3*A^3+v^3*B^3)
    + u*v*t*z*(u*z-v*t)*((r*A+s*B)^3-r^3*A^3-s^3*B^3)
    + u*v*r*s*(v*r-u*s)*((t*A+z*B)^3-t^3*A^3-z^3*B^3) := by
  ring

theorem determinant (a b c d : R) :
    (a-d)*(c-b) - (c-a)*(b-d) = (a-b)*(c-d) := by ring

end PEqualNP.Outside.L_gct_239.FacePencil
