import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_239_aux.Polar

def minor (a b c d e f g h i : ℝ) : ℝ :=
  a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)

theorem twoRows (a b c d e f u v w x y z : ℝ) :
    minor (a*u+d*x) (a*v+d*y) (a*w+d*z)
      (b*u+e*x) (b*v+e*y) (b*w+e*z)
      (c*u+f*x) (c*v+f*y) (c*w+f*z) = 0 := by
  unfold minor
  ring

def tensor {ι : Type*} (p q : ι → ℝ) (i j k : ι) : ℝ :=
  p i * p j * p k + q i * q j * q k

theorem repeatedCube {ι : Type*} (p q : ι → ℝ) (r s t a b c d e f : ι) :
    minor (tensor p q r a b) (tensor p q r c d) (tensor p q r e f)
      (tensor p q s a b) (tensor p q s c d) (tensor p q s e f)
      (tensor p q t a b) (tensor p q t c d) (tensor p q t e f) = 0 := by
  simpa only [tensor, mul_assoc] using
    twoRows (p r) (p s) (p t) (q r) (q s) (q t)
      (p a*p b) (p c*p d) (p e*p f) (q a*q b) (q c*q d) (q e*q f)

end PEqualNP.Outside.L_gct_239_aux.Polar
