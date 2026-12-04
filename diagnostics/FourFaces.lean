import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_236.FourFaces
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

variable {K : Type*} [CommRing K]
def dot (a b c x y z : K) := a*x+b*y+c*z
def m3 (a b c d e f g h i : K) := a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
def m4 (a b c d e f g h i j k l m n o p : K) :=
  a*m3 f g h j k l n o p - b*m3 e g h i k l m o p +
  c*m3 e f h i j l m n p - d*m3 e f g i j k m n o

private theorem factor3 (a1 a2 a3 b1 b2 b3 c1 c2 c3 x0 x1 x2 y0 y1 y2 z0 z1 z2 : K) :
    m3 (dot a1 b1 c1 x0 y0 z0) (dot a1 b1 c1 x1 y1 z1) (dot a1 b1 c1 x2 y2 z2) (dot a2 b2 c2 x0 y0 z0) (dot a2 b2 c2 x1 y1 z1) (dot a2 b2 c2 x2 y2 z2) (dot a3 b3 c3 x0 y0 z0) (dot a3 b3 c3 x1 y1 z1) (dot a3 b3 c3 x2 y2 z2) =
    m3 a1 b1 c1 a2 b2 c2 a3 b3 c3 * m3 x0 x1 x2 y0 y1 y2 z0 z1 z2 := by
  unfold m3 dot
  ring

theorem rankThree (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 : K) :
    m4 (dot a0 b0 c0 x0 y0 z0) (dot a0 b0 c0 x1 y1 z1) (dot a0 b0 c0 x2 y2 z2) (dot a0 b0 c0 x3 y3 z3) (dot a1 b1 c1 x0 y0 z0) (dot a1 b1 c1 x1 y1 z1) (dot a1 b1 c1 x2 y2 z2) (dot a1 b1 c1 x3 y3 z3) (dot a2 b2 c2 x0 y0 z0) (dot a2 b2 c2 x1 y1 z1) (dot a2 b2 c2 x2 y2 z2) (dot a2 b2 c2 x3 y3 z3) (dot a3 b3 c3 x0 y0 z0) (dot a3 b3 c3 x1 y1 z1) (dot a3 b3 c3 x2 y2 z2) (dot a3 b3 c3 x3 y3 z3) = 0 := by
  unfold m4
  simp only [factor3]
  unfold m3 dot
  ring

def tensor {ι : Type*} (p q r : ι → K) (i j k : ι) :=
  p i*p j*p k + q i*q j*q k + r i*r j*r k

theorem threeCubes {ι : Type*} (p q r : ι → K)
    (i0 i1 i2 i3 j0 j1 j2 j3 k0 k1 k2 k3 : ι) :
    m4 (tensor p q r i0 j0 k0) (tensor p q r i0 j1 k1) (tensor p q r i0 j2 k2) (tensor p q r i0 j3 k3) (tensor p q r i1 j0 k0) (tensor p q r i1 j1 k1) (tensor p q r i1 j2 k2) (tensor p q r i1 j3 k3) (tensor p q r i2 j0 k0) (tensor p q r i2 j1 k1) (tensor p q r i2 j2 k2) (tensor p q r i2 j3 k3) (tensor p q r i3 j0 k0) (tensor p q r i3 j1 k1) (tensor p q r i3 j2 k2) (tensor p q r i3 j3 k3) = 0 := by
  simpa only [tensor,dot,mul_assoc] using
    rankThree (p i0) (p i1) (p i2) (p i3) (q i0) (q i1) (q i2) (q i3) (r i0) (r i1) (r i2) (r i3) (p j0*p k0) (p j1*p k1) (p j2*p k2) (p j3*p k3) (q j0*q k0) (q j1*q k1) (q j2*q k2) (q j3*q k3) (r j0*r k0) (r j1*r k1) (r j2*r k2) (r j3*r k3)

def edge (s t : K) := 3*s^2*t
def mixed (a s t : K) := 6*a*s*t

theorem outerCorner (u v s t : K) :
    3 * edge v u * edge t s * (u^3+s^3) =
    edge u v ^ 2 * edge t s + edge s t ^ 2 * edge v u := by
  unfold edge
  ring

theorem twoWithCenter (a b u v s t : K) :
    4 * edge v u * edge t s * (3*a^2*u+3*b^2*s) =
    mixed a u v ^ 2 * edge t s + mixed b s t ^ 2 * edge v u := by
  unfold edge mixed
  ring

theorem oneWithCenter (a b u v s t : K) :
    2 * edge v u * edge t s * (3*a*u^2+3*b*s^2) =
    mixed a u v * edge u v * edge t s + mixed b s t * edge s t * edge v u := by
  unfold edge mixed
  ring

theorem centerFace (a u v : K) :
    24 * edge u v * edge v u * a^3 = mixed a u v ^ 3 := by
  unfold edge mixed
  ring

end PEqualNP.Outside.L_gct_236.FourFaces
