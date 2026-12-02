import Mathlib
import PEqualNP.Gct.Helpers.Sigma4Space

namespace PEqualNP.Outside.L_gct_229_aux.Klein
noncomputable section

abbrev A := Fin 4 → ℂ
abbrev E := Fin 4 × Fin 4 → ℂ

def quart (a b c d : ℂ) : ℂ := (a^2+b^2+c^2+d^2)^2+8*a*b*c*d
def Q (a : A) := quart (a 0) (a 1) (a 2) (a 3)

theorem noChart (a b c d : ℂ) (h : ∀ x y, quart x y (a*x+b*y) (c*x+d*y)=0) : False := by
  have p : 1+a^2+c^2=0 := by
    apply (pow_eq_zero_iff (n:=2) (by decide)).mp
    unfold quart at h
    linear_combination h 1 0
  have q : 1+b^2+d^2=0 := by
    apply (pow_eq_zero_iff (n:=2) (by decide)).mp
    unfold quart at h
    linear_combination h 0 1
  have simpQ (x y : ℂ) : x^2+y^2+(a*x+b*y)^2+(c*x+d*y)^2 = 2*x*y*(a*b+c*d) := by
    linear_combination x^2*p+y^2*q
  have eqn (x y : ℂ) : (2*x*y*(a*b+c*d))^2+8*x*y*(a*x+b*y)*(c*x+d*y)=0 := by
    simpa only [quart,simpQ] using h x y
  have p1 : a*c=0 := by linear_combination ((6)*eqn 1 1 + (-2)*eqn 1 (-1) + (-1)*eqn 1 2)/48
  have p2 : b*d=0 := by linear_combination ((-3)*eqn 1 1 + (-1)*eqn 1 (-1) + (1)*eqn 1 2)/48
  have cross : (a*b+c*d)^2+2*(a*d+b*c)=0 := by linear_combination (eqn 1 1+eqn 1 (-1))/8
  rcases mul_eq_zero.mp p1 with ha|hc <;> rcases mul_eq_zero.mp p2 with hb|hd
  · subst a; subst b
    have hz : (c*d)^2=0 := by linear_combination cross
    rcases mul_eq_zero.mp ((pow_eq_zero_iff (n:=2) (by decide)).mp hz) with h|h
    · simp [h] at p
    · simp [h] at q
  · subst a; subst d
    have hz : b*c=0 := by linear_combination cross/2
    rcases mul_eq_zero.mp hz with h|h
    · simp [h] at q
    · simp [h] at p
  · subst c; subst b
    have hz : a*d=0 := by linear_combination cross/2
    rcases mul_eq_zero.mp hz with h|h
    · simp [h] at p
    · simp [h] at q
  · subst c; subst d
    have hz : (a*b)^2=0 := by linear_combination cross
    rcases mul_eq_zero.mp ((pow_eq_zero_iff (n:=2) (by decide)).mp hz) with h|h
    · simp [h] at p
    · simp [h] at q

theorem chartCoords (p q : A) (i j : Fin 4) (ne : i≠j)
    (hi : p i=1) (hj : p j=0) (qi : q i=0) (qj : q j=1)
    (h : ∀ x y : ℂ, Q (x • p+y • q)=0) : False := by
  have hs (x y : ℂ) := h x y
  simp only [Q,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hs
  fin_cases i <;> fin_cases j
  · exact ne rfl
  · apply noChart (p 2) (q 2) (p 3) (q 3)
    intro x y
    have e := hs x y
    change p 0=1 at hi
    change p 1=0 at hj
    change q 0=0 at qi
    change q 1=1 at qj
    simp only [hi,hj,qi,qj,mul_zero,mul_one,add_zero,zero_add] at e
    unfold quart at e ⊢
    linear_combination e
  · apply noChart (p 1) (q 1) (p 3) (q 3)
    intro x y
    have e := hs x y
    change p 0=1 at hi
    change p 2=0 at hj
    change q 0=0 at qi
    change q 2=1 at qj
    simp only [hi,hj,qi,qj,mul_zero,mul_one,add_zero,zero_add] at e
    unfold quart at e ⊢
    linear_combination e
  · apply noChart (p 1) (q 1) (p 2) (q 2)
    intro x y
    have e := hs x y
    change p 0=1 at hi
    change p 3=0 at hj
    change q 0=0 at qi
    change q 3=1 at qj
    simp only [hi,hj,qi,qj,mul_zero,mul_one,add_zero,zero_add] at e
    unfold quart at e ⊢
    linear_combination e
  · apply noChart (p 2) (q 2) (p 3) (q 3)
    intro x y
    have e := hs x y
    change p 1=1 at hi
    change p 0=0 at hj
    change q 1=0 at qi
    change q 0=1 at qj
    simp only [hi,hj,qi,qj,mul_zero,mul_one,add_zero,zero_add] at e
    unfold quart at e ⊢
    linear_combination e
  · exact ne rfl
  · apply noChart (p 0) (q 0) (p 3) (q 3)
    intro x y
    have e := hs x y
    change p 1=1 at hi
    change p 2=0 at hj
    change q 1=0 at qi
    change q 2=1 at qj
    simp only [hi,hj,qi,qj,mul_zero,mul_one,add_zero,zero_add] at e
    unfold quart at e ⊢
    linear_combination e
  · apply noChart (p 0) (q 0) (p 2) (q 2)
    intro x y
    have e := hs x y
    change p 1=1 at hi
    change p 3=0 at hj
    change q 1=0 at qi
    change q 3=1 at qj
    simp only [hi,hj,qi,qj,mul_zero,mul_one,add_zero,zero_add] at e
    unfold quart at e ⊢
    linear_combination e
  · apply noChart (p 1) (q 1) (p 3) (q 3)
    intro x y
    have e := hs x y
    change p 2=1 at hi
    change p 0=0 at hj
    change q 2=0 at qi
    change q 0=1 at qj
    simp only [hi,hj,qi,qj,mul_zero,mul_one,add_zero,zero_add] at e
    unfold quart at e ⊢
    linear_combination e
  · apply noChart (p 0) (q 0) (p 3) (q 3)
    intro x y
    have e := hs x y
    change p 2=1 at hi
    change p 1=0 at hj
    change q 2=0 at qi
    change q 1=1 at qj
    simp only [hi,hj,qi,qj,mul_zero,mul_one,add_zero,zero_add] at e
    unfold quart at e ⊢
    linear_combination e
  · exact ne rfl
  · apply noChart (p 0) (q 0) (p 1) (q 1)
    intro x y
    have e := hs x y
    change p 2=1 at hi
    change p 3=0 at hj
    change q 2=0 at qi
    change q 3=1 at qj
    simp only [hi,hj,qi,qj,mul_zero,mul_one,add_zero,zero_add] at e
    unfold quart at e ⊢
    linear_combination e
  · apply noChart (p 1) (q 1) (p 2) (q 2)
    intro x y
    have e := hs x y
    change p 3=1 at hi
    change p 0=0 at hj
    change q 3=0 at qi
    change q 0=1 at qj
    simp only [hi,hj,qi,qj,mul_zero,mul_one,add_zero,zero_add] at e
    unfold quart at e ⊢
    linear_combination e
  · apply noChart (p 0) (q 0) (p 2) (q 2)
    intro x y
    have e := hs x y
    change p 3=1 at hi
    change p 1=0 at hj
    change q 3=0 at qi
    change q 1=1 at qj
    simp only [hi,hj,qi,qj,mul_zero,mul_one,add_zero,zero_add] at e
    unfold quart at e ⊢
    linear_combination e
  · apply noChart (p 0) (q 0) (p 1) (q 1)
    intro x y
    have e := hs x y
    change p 3=1 at hi
    change p 2=0 at hj
    change q 3=0 at qi
    change q 2=1 at qj
    simp only [hi,hj,qi,qj,mul_zero,mul_one,add_zero,zero_add] at e
    unfold quart at e ⊢
    linear_combination e
  · exact ne rfl

theorem coordinateZero (W : Submodule ℂ A) (total : ∀ w∈W,Q w=0)
    (u : A) (hu : u∈W) (i : Fin 4) (nz : u i≠0) (v : A) (hv : v∈W) (zero : v i=0) : v=0 := by
  by_contra vn
  obtain ⟨j,hj⟩ : ∃ j,v j≠0 := by
    by_contra! h
    exact vn (funext h)
  have ij : i≠j := fun eq => hj (eq ▸ zero)
  let p := (1/u i) • u - (u j/(u i*v j)) • v
  let q := (1/v j) • v
  apply chartCoords p q i j ij
  · simp [p,zero,nz]
  · simp [p]; field_simp <;> ring
  · simp [q,zero]
  · simp [q,hj]
  · intro x y
    exact total _ (W.add_mem (W.smul_mem _ (W.sub_mem (W.smul_mem _ hu) (W.smul_mem _ hv)))
      (W.smul_mem _ (W.smul_mem _ hv)))

theorem oneCoordinate (W : Submodule ℂ A) (total : ∀ w∈W,Q w=0) :
    ∃ i : Fin 4, ∀ v∈W,v i=0 → v=0 := by
  by_cases ex : ∃ u∈W,∃ i : Fin 4,u i≠0
  · obtain ⟨u,hu,i,hi⟩ := ex
    exact ⟨i,coordinateZero W total u hu i hi⟩
  · push Not at ex
    exact ⟨0,fun v hv _ => funext (ex v hv)⟩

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
  · exact root (a 1) (by ring)
  · exact root (a 2) (by ring)
  · exact root (a 3) (by ring)

def translate (t : Fin 4) (v : E) : E := fun ij => v (idx ij.1 t,idx ij.2 t)
def extract (w : Fin 4) : E →ₗ[ℂ] A where
  toFun v k := (4 : ℂ)⁻¹*(sig w 0*v (0,idx 0 k)+sig w 1*v (1,idx 1 k)
    +sig w 2*v (2,idx 2 k)+sig w 3*v (3,idx 3 k))
  map_add' v t := by funext k; simp; ring
  map_smul' c v := by funext k; simp; ring

theorem projection (w : Fin 4) (v : E) :
  embed w (extract w v) = (4 : ℂ)⁻¹ •
    (sig w 0 • translate 0 v+sig w 1 • translate 1 v+sig w 2 • translate 2 v+sig w 3 • translate 3 v) := by
  funext ⟨i,j⟩
  fin_cases w <;> fin_cases i <;> fin_cases j <;> simp [embed,extract,translate,sig,idx] <;> ring

theorem decompose (v : E) : v=embed 0 (extract 0 v)+embed 1 (extract 1 v)
    +embed 2 (extract 2 v)+embed 3 (extract 3 v) := by
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp [embed,extract,idx,sig] <;> ring

theorem closedProjection (L : Submodule ℂ E) (closed : ∀ t v,v∈L → translate t v∈L)
    (w : Fin 4) (v : E) (hv : v∈L) : extract w v∈band L w := by
  change embed w (extract w v)∈L
  rw [projection]
  exact L.smul_mem _ (L.add_mem (L.add_mem (L.add_mem (L.smul_mem _ (closed 0 v hv))
     (L.smul_mem _ (closed 1 v hv))) (L.smul_mem _ (closed 2 v hv))) (L.smul_mem _ (closed 3 v hv)))

theorem invariantThree (L : Submodule ℂ E) (level : ∀ v∈L,value v=65)
    (closed : ∀ t v,v∈L → translate t v∈L) : Module.finrank ℂ L≤3 := by
  obtain ⟨i1,h1⟩ := oneCoordinate (band L 1) (bandZero L level 1)
  obtain ⟨i2,h2⟩ := oneCoordinate (band L 2) (bandZero L level 2)
  obtain ⟨i3,h3⟩ := oneCoordinate (band L 3) (bandZero L level 3)
  let pick : L →ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun v => ![extract 1 v.1 i1,extract 2 v.1 i2,extract 3 v.1 i3]
      map_add' := by intro x y; funext i; fin_cases i <;> simp
      map_smul' := by intro c x; funext i; fin_cases i <;> simp }
  have inj : Function.Injective pick := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have a1 : extract 1 v.1 i1=0 := congrFun hv 0
    have a2 : extract 2 v.1 i2=0 := congrFun hv 1
    have a3 : extract 3 v.1 i3=0 := congrFun hv 2
    have z0 := trivialZero L level _ (closedProjection L closed 0 v.1 v.2)
    have z1 := h1 _ (closedProjection L closed 1 v.1 v.2) a1
    have z2 := h2 _ (closedProjection L closed 2 v.1 v.2) a2
    have z3 := h3 _ (closedProjection L closed 3 v.1 v.2) a3
    apply Subtype.ext
    simpa [z0,z1,z2,z3] using decompose v.1
  simpa using LinearMap.finrank_le_finrank_of_injective inj
end
end PEqualNP.Outside.L_gct_229_aux.Klein
