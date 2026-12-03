import PEqualNP.Defs
namespace PEqualNP.Outside.Mantissa32577

def d (r k : Nat) := max r (4*k)
def raw (M r k : Nat) := (M*(4*r))/d r k
def shift (K t : Nat) := if 4*K ≤ t then 2 else if 2*K ≤ t then 1 else 0
def update (K M r k : Nat) :=
  let t := raw M r k
  (t/(2^shift K t),shift K t)

theorem normalized {K t : Nat} (pos : 0<K) (lo : K≤t) (hi : t<8*K) :
    K ≤ t/2^shift K t ∧ t/2^shift K t < 2*K ∧ shift K t ≤ 2 := by
  unfold shift
  split <;> (try split) <;> norm_num <;> omega

theorem step {K M r k : Nat} (kp : 0<K) (ml : K≤M) (mh : M<2*K)
    (rp : 0<r) (kh : k≤r) :
    let v := update K M r k
    K≤v.1 ∧ v.1<2*K ∧ v.2≤2 ∧
    v.1*2^v.2*d r k ≤ M*(4*r) ∧ K*(M*(4*r)) ≤ (K+1)*(v.1*2^v.2*d r k) := by
  let D := d r k
  let N := M*(4*r)
  let t := N/D
  have d1 : r ≤ D := le_max_left _ _
  have d4 : D ≤ 4*r := max_le (by omega) (Nat.mul_le_mul_left _ kh)
  have dp : 0<D := by omega
  have tl : K≤t := (Nat.le_div_iff_mul_le dp).2 (Nat.mul_le_mul ml d4)
  have th : t<8*K := by
    apply (Nat.div_lt_iff_lt_mul dp).2
    calc N < (2*K)*(4*r) := Nat.mul_lt_mul_of_pos_right mh (by omega)
         _ = (8*K)*r := by ring
         _ ≤ (8*K)*D := Nat.mul_le_mul_left _ d1
  obtain ⟨xl,xh,sc⟩ := normalized kp tl th
  let s := 2^shift K t
  have sp : 0<s := by positivity
  let q := t/s
  have qdef : q=N/(D*s) := Nat.div_div_eq_div_mul _ _ _
  have bound := Nat.div_mul_le_self N (D*s)
  rw [←qdef] at bound
  have rest := Nat.mod_lt N (Nat.mul_pos dp sp)
  have law := Nat.div_add_mod N (D*s)
  rw [←qdef,Nat.mul_comm (D*s) q] at law
  have cut : N < q*(D*s)+(D*s) := by omega
  have scale := Nat.mul_le_mul_left K (Nat.le_of_lt cut)
  have weak := Nat.mul_le_mul_right (D*s) (show K≤q from xl)
  refine ⟨xl,xh,sc,?_,?_⟩
  · change q*s*D ≤ N
    simpa only [Nat.mul_assoc,Nat.mul_comm D s] using bound
  · change K*N ≤ (K+1)*(q*s*D)
    calc K*N ≤ K*(q*(D*s)+(D*s)) := scale
         _ = K*(q*s*D)+K*(D*s) := by ring
         _ ≤ K*(q*s*D)+q*(D*s) := Nat.add_le_add_left weak _
         _ = (K+1)*(q*s*D) := by ring

theorem loss (K x y : ℝ) (kp : 0<K) (xp : 0<x) (hi : y≤x) (lo : K*x≤(K+1)*y) :
    1-1/K ≤ y/x ∧ y/x ≤ 1 := by
  constructor
  · apply (le_div_iff₀ xp).2
    apply (mul_le_mul_iff_of_pos_left kp).mp
    have eq : K*((1-1/K)*x)=K*x-x := by field_simp
    rw [eq]; nlinarith
  · exact (div_le_one xp).2 hi

theorem rounded_factor (a c δ : ℝ) (hd : 0≤δ) (hc : 1-δ≤c) (hu : c≤1)
    (cp : 0≤c) (al : 1-8*δ ≤ a) (ah : a ≤ 1+8*δ) (ap : 0≤a) :
    1-9*δ≤a*c ∧ a*c≤1+9*δ := by
  constructor
  · have bound := mul_le_mul_of_nonneg_right al cp
    have refund := mul_le_mul_of_nonneg_left hu (show 0 ≤ 8*δ by positivity)
    nlinarith
  · have bound := mul_le_mul_of_nonneg_left hu ap
    linarith

end PEqualNP.Outside.Mantissa32577
