import PEqualNP.Defs
namespace PEqualNP.Outside.Even239
open Polynomial
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def j2 (A P : ℚ) : ℚ := 7*A^2 - 2*P
def j3 (A P : ℚ) : ℚ := 64*A^3 - 51*A*P
def j4 (A P : ℚ) : ℚ := 65*A^4 - 96*A^2*P + 15*P^2
def det (a b c x y z : ℚ) := (b-c)*x+(c-a)*y+(a-b)*z
theorem interpolate (a b c p q r : ℚ) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (v2 : det a b c (j2 a p) (j2 b q) (j2 c r)=0)
    (v3 : det a b c (j3 a p) (j3 b q) (j3 c r)=0)
    (v4 : det a b c (j4 a p) (j4 b q) (j4 c r)=0) :
    let B:=a+b+c
    let C:=a*b+a*c+b*c
    let cond:=fun z t : ℚ => 31212*t = 109242*z^2-70074*B*z+110452*B^2-302583*C
    cond a p ∧ cond b q ∧ cond c r := by
  let U := p/((a-b)*(a-c))+q/((b-a)*(b-c))+r/((c-a)*(c-b))
  let V := -(b+c)*p/((a-b)*(a-c))-(a+c)*q/((b-a)*(b-c))-(a+b)*r/((c-a)*(c-b))
  let W := b*c*p/((a-b)*(a-c))+a*c*q/((b-a)*(b-c))+a*b*r/((c-a)*(c-b))
  have ab' := sub_ne_zero.mpr ab
  have ba' := sub_ne_zero.mpr (Ne.symm ab)
  have ac' := sub_ne_zero.mpr ac
  have ca' := sub_ne_zero.mpr (Ne.symm ac)
  have bc' := sub_ne_zero.mpr bc
  have cb' := sub_ne_zero.mpr (Ne.symm bc)
  have av : U*a^2+V*a+W=p := by dsimp [U,V,W]; field_simp [ab',ba',ac',ca',bc',cb'] <;> ring
  have bv : U*b^2+V*b+W=q := by dsimp [U,V,W]; field_simp [ab',ba',ac',ca',bc',cb'] <;> ring
  have cv : U*c^2+V*c+W=r := by dsimp [U,V,W]; field_simp [ab',ba',ac',ca',bc',cb'] <;> ring
  let B := a+b+c
  let C := a*b+a*c+b*c
  let D := a*b*c
  let M := (a-b)*(a-c)*(b-c)
  have nz : M≠0 := mul_ne_zero (mul_ne_zero ab' ac') bc'
  have h2 : 7 - 2*U=0 := by
    have identity : det a b c (j2 a (U*a^2+V*a+W)) (j2 b (U*b^2+V*b+W)) (j2 c (U*c^2+V*c+W)) = M*(7 - 2*U) := by
      dsimp only [det,j2,M,B,C,D]
      ring
    rw [av,bv,cv,v2] at identity
    exact (mul_eq_zero.mp identity.symm).resolve_left nz
  have h3 : -51*B*U + 64*B - 51*V=0 := by
    have identity : det a b c (j3 a (U*a^2+V*a+W)) (j3 b (U*b^2+V*b+W)) (j3 c (U*c^2+V*c+W)) = M*(-51*B*U + 64*B - 51*V) := by
      dsimp only [det,j3,M,B,C,D]
      ring
    rw [av,bv,cv,v3] at identity
    exact (mul_eq_zero.mp identity.symm).resolve_left nz
  have h4 : 15*B^2*U^2 - 96*B^2*U + 65*B^2 + 30*B*U*V - 96*B*V - 15*C*U^2 + 96*C*U - 65*C + 30*U*W + 15*V^2 - 96*W=0 := by
    have identity : det a b c (j4 a (U*a^2+V*a+W)) (j4 b (U*b^2+V*b+W)) (j4 c (U*c^2+V*c+W)) = M*(15*B^2*U^2 - 96*B^2*U + 65*B^2 + 30*B*U*V - 96*B*V - 15*C*U^2 + 96*C*U - 65*C + 30*U*W + 15*V^2 - 96*W) := by
      dsimp only [det,j4,M,B,C,D]
      ring
    rw [av,bv,cv,v4] at identity
    exact (mul_eq_zero.mp identity.symm).resolve_left nz
  have hu : U=7/2 := by linear_combination (-1/2)*h2
  rw [hu] at h3
  have hv : V= -229*B/102 := by linear_combination (-1/51)*h3
  rw [hu,hv] at h4
  have hw : W=27613*B^2/7803 - 349*C/36 := by linear_combination (1/9)*h4
  have equation (z t : ℚ) (h : U*z^2+V*z+W=t) :
      31212*t=109242*z^2-70074*B*z+110452*B^2-302583*C := by
    rw [← h,hu,hv,hw]
    ring
  exact ⟨equation a p av,equation b q bv,equation c r cv⟩

abbrev K := ZMod 19
def admissible (a p : K) : Bool :=
  match a.val with
  | 0 => (p.val == 0)
  | 1 => (p.val == 0) || (p.val == 4) || (p.val == 7)
  | 2 => (p.val == 1) || (p.val == 4) || (p.val == 11)
  | 3 => (p.val == 1) || (p.val == 7) || (p.val == 9)
  | 4 => (p.val == 0) || (p.val == 7) || (p.val == 17)
  | 5 => (p.val == 0) || (p.val == 4) || (p.val == 5)
  | 6 => (p.val == 0) || (p.val == 5) || (p.val == 11)
  | 7 => (p.val == 0) || (p.val == 1) || (p.val == 6)
  | 8 => (p.val == 5) || (p.val == 7) || (p.val == 16)
  | 9 => (p.val == 0) || (p.val == 1) || (p.val == 16)
  | 10 => (p.val == 5) || (p.val == 6) || (p.val == 9)
  | 11 => (p.val == 0) || (p.val == 9) || (p.val == 11)
  | 12 => (p.val == 11) || (p.val == 16) || (p.val == 17)
  | 13 => (p.val == 4) || (p.val == 9) || (p.val == 17)
  | 14 => (p.val == 6) || (p.val == 7) || (p.val == 11)
  | 15 => (p.val == 4) || (p.val == 6) || (p.val == 16)
  | 16 => (p.val == 0) || (p.val == 6) || (p.val == 17)
  | 17 => (p.val == 0) || (p.val == 9) || (p.val == 16)
  | 18 => (p.val == 1) || (p.val == 5) || (p.val == 17)
  | _ => false

theorem admissible_pair : ∀ x y : K, admissible (x^2+y^2) (x^2*y^2) = true := by decide +kernel

def predict (a b c : K) : K := 15*(11*a^2-2*(a+b+c)*a+5*(a+b+c)^2-8*(a*b+a*c+b*c))

theorem test : ∀ a b c : K,
    admissible a (predict a b c) = true →
    admissible b (predict b a c) = true →
    admissible c (predict c a b) = true → a=0 ∧ b=0 ∧ c=0 := by decide +kernel

theorem squares : ∀ x y : K, x^2+y^2=0 → x=0 ∧ y=0 := by decide +kernel

theorem predict_of_int (a b c p : ℤ)
    (eqn : 31212*p=109242*a^2-70074*(a+b+c)*a+110452*(a+b+c)^2-302583*(a*b+a*c+b*c)) :
    (p:K)=predict (a:K) (b:K) (c:K) := by
  have z := congrArg (fun t : ℤ => (t:K)) eqn
  push_cast at z
  have z1 : (31212:K)=14 := by decide +kernel
  have z2 : (109242:K)=11 := by decide +kernel
  have z3 : (70074:K)=2 := by decide +kernel
  have z4 : (110452:K)=5 := by decide +kernel
  have z5 : (302583:K)=8 := by decide +kernel
  rw [z1,z2,z3,z4,z5] at z
  have cancel : (15:K)*14=1 := by decide +kernel
  unfold predict
  rw [← z,← mul_assoc,cancel,one_mul]

def sumSq (x y : ℤ) := x^2+y^2
def prodSq (x y : ℤ) := x^2*y^2

theorem integer_frequencies (x y u v s t : ℤ)
    (ab : sumSq x y ≠ sumSq u v) (ac : sumSq x y ≠ sumSq s t) (bc : sumSq u v ≠ sumSq s t)
    (hjets :
      let a : ℚ := (sumSq x y : ℤ); let b : ℚ := (sumSq u v : ℤ); let c : ℚ := (sumSq s t : ℤ)
      let p : ℚ := (prodSq x y : ℤ); let q : ℚ := (prodSq u v : ℤ); let r : ℚ := (prodSq s t : ℤ)
      det a b c (j2 a p) (j2 b q) (j2 c r)=0 ∧
      det a b c (j3 a p) (j3 b q) (j3 c r)=0 ∧ det a b c (j4 a p) (j4 b q) (j4 c r)=0) :
    (19:ℤ) ∣ x ∧ (19:ℤ) ∣ y ∧ (19:ℤ) ∣ u ∧ (19:ℤ) ∣ v ∧ (19:ℤ) ∣ s ∧ (19:ℤ) ∣ t := by
  let a := sumSq x y
  let b := sumSq u v
  let c := sumSq s t
  let p := prodSq x y
  let q := prodSq u v
  let r := prodSq s t
  have AB : (a:ℚ)≠(b:ℚ) := by exact_mod_cast ab
  have AC : (a:ℚ)≠(c:ℚ) := by exact_mod_cast ac
  have BC : (b:ℚ)≠(c:ℚ) := by exact_mod_cast bc
  obtain ⟨v2,v3,v4⟩ := hjets
  obtain ⟨i0,i1,i2⟩ := interpolate (a:ℚ) (b:ℚ) (c:ℚ) (p:ℚ) (q:ℚ) (r:ℚ) AB AC BC v2 v3 v4
  have Q (m n o h : ℤ)
      (z : 31212*(h:ℚ)=109242*(m:ℚ)^2-70074*((m:ℚ)+n+o)*m+110452*((m:ℚ)+n+o)^2-
          302583*((m:ℚ)*n+(m:ℚ)*o+(n:ℚ)*o)) :
      (h:K)=predict m n o := predict_of_int _ _ _ _ (by exact_mod_cast z)
  have f0 := Q a b c p i0
  have f1 := Q b a c q (by convert i1 using 1 <;> ring)
  have f2 := Q c a b r (by convert i2 using 1 <;> ring)
  have adm (m n : ℤ) : admissible ((sumSq m n:ℤ):K) ((prodSq m n:ℤ):K)=true := by
    simpa [sumSq,prodSq] using admissible_pair (m:K) (n:K)
  have h0 := adm x y
  have h1 := adm u v
  have h2 := adm s t
  change admissible (a:K) (p:K)=true at h0
  change admissible (b:K) (q:K)=true at h1
  change admissible (c:K) (r:K)=true at h2
  rw [f0] at h0
  rw [f1] at h1
  rw [f2] at h2
  obtain ⟨aa,bb,cc⟩ := test (a:K) (b:K) (c:K) h0 h1 h2
  have pair_dvd (m n : ℤ) (z : ((sumSq m n:ℤ):K)=0) : (19:ℤ)∣m ∧ (19:ℤ)∣n := by
    obtain ⟨m0,n0⟩ := squares (m:K) (n:K) (by simpa [sumSq] using z)
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp m0,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp n0⟩
  exact ⟨(pair_dvd x y aa).1,(pair_dvd x y aa).2,(pair_dvd u v bb).1,(pair_dvd u v bb).2,pair_dvd s t cc⟩
end PEqualNP.Outside.Even239
