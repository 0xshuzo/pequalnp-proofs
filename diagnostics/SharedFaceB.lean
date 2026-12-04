import PEqualNP.Defs
namespace PEqualNP.Outside.L_gct_238.SharedFace

/-- After two opposite equal cubands meet in the residue field, divide the
signed sum by the cube of the third cuband's content. -/
theorem balanced {R : Type*} [CommRing R] (p q g d r z : R)
    (pq : p+q=d^3*r) (gz : g=d*z) :
    p^3+q^3+g^3=d^3*(r*(3*p^2-3*d^3*p*r+d^6*r^2)+z^3) := by
  have eq : q=d^3*r-p := by linear_combination pq
  rw [eq,gz]
  ring

theorem leading {R K : Type*} [CommRing R] [CommRing K] (f : R →+* K)
    (p d r z : R) (small : f d=0) :
    f (r*(3*p^2-3*d^3*p*r+d^6*r^2)+z^3)=3*(f p)^2*(f r)+(f z)^3 := by
  have three : f (3:R)=(3:K) := map_natCast f 3
  simp [small,three]
  ring

def A : List ℕ := [0,1,2,3]
def B : List ℕ := [0,1,2,4]
def G : List ℕ := [5,6,10,11]
def H : List ℕ := [0,1,2]
def D : List ℕ := [0,1,2,3,4]
def masks (l : List ℕ) := l.sublists.filter (fun t => !t.isEmpty)

def cube (l : List ℕ) : List ℕ := l.flatMap fun i => l.flatMap fun j =>
  if i≤j then l.filterMap fun k => if j≤k then some ((i+j+k)%19) else none else []

def squareLinear (h d : List ℕ) : List ℕ := h.flatMap fun i => h.flatMap fun j =>
  if i≤j then d.map fun k => (i+j+k)%19 else []

abbrev Bank := ℕ × ℕ
def bank (l : List ℕ) : Bank := l.foldl (fun (v : Bank) j =>
  let b := 2^j
  (if v.2.testBit j then v.1 &&& (524287-b) else v.1 ||| b, v.2 ||| b)) (0,0)

def unique (a b : ℕ) : Bool := (a &&& b) != a
def direct (x y z : Bank) : Bool := unique x.1 (y.2 ||| z.2) ||
  unique y.1 (x.2 ||| z.2) || unique z.1 (x.2 ||| y.2)

def layout : Bool :=
  let a := (masks A).map (fun h => bank (cube h))
  let b := (masks B).map (fun h => bank (cube h))
  let c := (masks G).map (fun h => bank (cube h))
  a.all (fun v => b.all (fun w => c.all (direct v w)))

def exceptional : Bool :=
  let c := (masks G).map (fun h => bank (cube h))
  let ds := masks D
  (masks H).all fun h => ds.all fun d =>
    let w := bank (squareLinear h d)
    c.all fun z => unique z.1 w.2 || unique w.1 z.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tables : layout=true ∧ exceptional=true := by decide +kernel

end PEqualNP.Outside.L_gct_238.SharedFace
