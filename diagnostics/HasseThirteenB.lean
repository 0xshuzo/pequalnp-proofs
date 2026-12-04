import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_236.Hasse

/-- The remaining projective torus chart at 13 cannot vanish through Hasse degree 13.
The L variables are arbitrary first lift coefficients for the three binomials. -/
theorem exceptional {K : Type*} [Field K]
    (x y z A B L M N : K) (hp : (13:K)=0)
    (hthree : (3:K)≠0) (hseven : (7:K)≠0) (hx : x≠0)
    (h0 : 1+3*A*y^2=0) (h1 : 3*x+B*z^3=0)
    (h2 : 3*x^2+B=0) (h3 : x^3+3*A*y=0) (h6 : A+3*B*z=0) :
    A*(3*y+6*y^2+2*y^3)+B*(1+3*z+3*z^2+2*z^3)
      +3*(1+x)^2*L+3*A*(1+y)^2*M+3*B*(1+z)^2*N ≠ 0 := by
  have inv : x^3*y-1=0 := by linear_combination y*h3-h0
  have aeq : x^6+3*A=0 := by linear_combination x^3*h3-3*A*inv
  have ab : A-9*x^2*z=0 := by linear_combination h6-3*z*h2
  have t : x^2*(x^4+z)=0 := by
    linear_combination aeq-3*ab-2*x^2*z*hp
  have zz : z = -x^4 := by
    have := (mul_eq_zero.mp t).resolve_left (pow_ne_zero 2 hx)
    linear_combination this
  have v : (3*x)*(1-x*z^3)=0 := by linear_combination h1-z^3*h2
  have vv := (mul_eq_zero.mp v).resolve_left (mul_ne_zero hthree hx)
  rw [zz] at vv
  have px : x^13+1=0 := by linear_combination vv
  have p : (x+1)^13=0 := by
    linear_combination px + (x^12+6*x^11+22*x^10+55*x^9+99*x^8+132*x^7+
      132*x^6+99*x^5+55*x^4+22*x^3+6*x^2+x)*hp
  have xx : x = -1 := by
    have z0 : x+1=0 := by simpa using p
    linear_combination z0
  rw [xx] at inv zz h2
  have yy : y = -1 := by linear_combination -inv
  have z0 : z = -1 := by linear_combination zz
  have b0 : B = -3 := by linear_combination h2
  rw [yy] at h0
  have a0 : A=4 := by
    have aa : 3*(A-4)=0 := by linear_combination h0-hp
    have eq := (mul_eq_zero.mp aa).resolve_left hthree
    linear_combination eq
  rw [xx,yy,z0,a0,b0]
  intro zero
  apply hseven
  linear_combination zero

end PEqualNP.Outside.L_gct_236.Hasse
