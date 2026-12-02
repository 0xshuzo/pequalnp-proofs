import Mathlib
import PEqualNP.Gct.Helpers.Sigma4Space

namespace PEqualNP.Outside.L_gct_229_aux.Klein
noncomputable section

abbrev A := Fin 4 → ℂ
abbrev E := Fin 4 × Fin 4 → ℂ

def quart (a b c d : ℂ) : ℂ := (a^2+b^2+c^2+d^2)^2+8*a*b*c*d
def Q (a : A) := quart (a 0) (a 1) (a 2) (a 3)

def idx (i j : Fin 4) : Fin 4 := (![![0,1,2,3],![1,0,3,2],![2,3,0,1],![3,2,1,0]] : Fin 4 → Fin 4 → Fin 4) i j
def sig (w i : Fin 4) : ℂ := (![![1,1,1,1],![1,-1,1,-1],![1,1,-1,-1],![1,-1,-1,1]] : Fin 4 → Fin 4 → ℂ) w i

def base (i j : Fin 4) : ℂ := if i=j then 2 else 1
def value (v : E) := Matrix.permanent (Matrix.of fun i j : Fin 4 => base i j+v (i,j))
def leading (v : E) := Matrix.permanent (Matrix.of fun i j : Fin 4 => v (i,j))

def embed (w : Fin 4) : A →ₗ[ℂ] E where
  toFun a p := sig w p.1*a (idx p.1 p.2)
  map_add' a b := by funext p; simp [mul_add]
  map_smul' z a := by funext p; simp [mul_left_comm]

theorem topEmbed (w : Fin 4) (a : A) : leading (embed w a)=Q a := by
  fin_cases w <;> simp [leading,PEqualNP.Gct.Helpers.Sigma4Space.permanent_four,embed,sig,idx,Q,quart] <;> ring

set_option maxHeartbeats 1500000 in
theorem leadingZero (L : Submodule ℂ E) (level : ∀ v∈L,value v=65) (v : E) (hv : v∈L) :
    leading v=0 := by
  have e (z : ℂ) := level (z • v) (L.smul_mem z hv)
  have e1 := e 1
  have e2 := e 2
  have en1 := e (-1)
  have en2 := e (-2)
  simp [value,leading,base,PEqualNP.Gct.Helpers.Sigma4Space.permanent_four] at e1 e2 en1 en2 ⊢
  linear_combination (e2+en2-4*e1-4*en1)/24

def band (L : Submodule ℂ E) (w : Fin 4) := L.comap (embed w)

theorem bandZero (L : Submodule ℂ E) (level : ∀ v∈L,value v=65) (w : Fin 4) (a : A) (ha : a∈band L w) : Q a=0 :=
  (topEmbed w a).symm.trans (leadingZero L level (embed w a) ha)

def elementary (d h k m z : ℂ) : ℂ :=
 (7+z*(4*d+2*h)+z^2*(d^2+h^2-2*k))^2+8*(2+z*d)*(1+z*h+z^2*k+z^3*m)

theorem trivialValue (a : A) (z : ℂ) :
 value (z • embed 0 a) = elementary (a 0) (a 1+a 2+a 3)
   (a 1*a 2+a 1*a 3+a 2*a 3) (a 1*a 2*a 3) z := by
  simp [value,PEqualNP.Gct.Helpers.Sigma4Space.permanent_four,base,embed,idx,sig,elementary]
  ring

theorem elementaryZero (d h k m : ℂ) (constant : ∀ z,elementary d h k m z=65) :
    d=0 ∧ h=0 ∧ k=0 ∧ m=0 := by
  unfold elementary at constant
  have e1 : 4*(16*d+11*h)=0 := by
    linear_combination (2/3)*constant (1)+(-2/3)*constant (-1)+(-1/12)*constant (2)+(1/12)*constant (-2)
  have e2 : 30*d^2 + 24*d*h + 18*h^2 - 12*k=0 := by
    linear_combination (2/3)*constant (1)+(2/3)*constant (-1)+(-1/24)*constant (2)+(-1/24)*constant (-2)
  have e3 : 8*d^3 + 4*d^2*h + 8*d*h^2 - 8*d*k + 4*h^3 - 8*h*k + 16*m=0 := by
    linear_combination (-1/6)*constant (1)+(1/6)*constant (-1)+(1/12)*constant (2)+(-1/12)*constant (-2)
  have e4 : d^4 + 2*d^2*h^2 - 4*d^2*k + 8*d*m + h^4 - 4*h^2*k + 4*k^2=0 := by
    linear_combination (-1/6)*constant (1)+(-1/6)*constant (-1)+(1/24)*constant (2)+(1/24)*constant (-2)

  have eh : h= -16*d/11 := by linear_combination e1/44
  rw [eh] at e2 e3 e4
  have ek : k=669*d^2/242 := by linear_combination -e2/12
  rw [ek] at e3 e4
  have em : m= -5607*d^3/5324 := by linear_combination e3/16
  rw [em] at e4
  have dz : d^4=0 := by linear_combination -14641*e4/38090
  have zero := (pow_eq_zero_iff (n:=4) (by decide)).mp dz
  exact ⟨zero,by simpa [zero] using eh,by simpa [zero] using ek,by simpa [zero] using em⟩

theorem trivialZero (L : Submodule ℂ E) (level : ∀ v∈L,value v=65) (a : A) (mem : a∈band L 0) : a=0 := by
  have eqn (z : ℂ) := (trivialValue a z).symm.trans (level _ (L.smul_mem z mem))
  obtain ⟨d,h,k,m⟩ := elementaryZero _ _ _ _ eqn
  have root (x : ℂ) (eq : x^3-(a 1+a 2+a 3)*x^2+(a 1*a 2+a 1*a 3+a 2*a 3)*x-a 1*a 2*a 3=0) : x=0 := by
    apply (pow_eq_zero_iff (n:=3) (by decide)).mp
    linear_combination eq+x^2*h-x*k+m
  funext i
  fin_cases i
  · exact d
  · exact root _ (by ring)
  · exact root _ (by ring)
  · exact root _ (by ring)
end
end PEqualNP.Outside.L_gct_229_aux.Klein
