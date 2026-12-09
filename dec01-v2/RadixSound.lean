import Mathlib

namespace DyadicEnvelope

abbrev Poly := List ℤ

def eval : Poly → ℝ → ℝ
  | [], _ => 0
  | c::cs, x => c+x*eval cs x

def plus : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::plus p q

def times (c : ℤ) (p : Poly) : Poly := p.map (c*·)
def line (a b : ℤ) (p : Poly) := plus (times a p) (0::times b p)

theorem eval_plus (p q : Poly) (x : ℝ) : eval (plus p q) x=eval p x+eval q x := by
  induction p generalizing q with
  | nil => simp [plus,eval]
  | cons c p ih => cases q with
    | nil => simp [plus,eval]
    | cons d q => simp only [plus,eval,ih,Int.cast_add]; ring

theorem eval_times (a : ℤ) (p : Poly) (x : ℝ) : eval (times a p) x=a*eval p x := by
  induction p with
  | nil => simp [times,eval]
  | cons c p ih => change (↑(a*c) : ℝ)+x*eval (times a p) x = a*(c+x*eval p x)
                   rw [ih,Int.cast_mul]; ring

theorem eval_line (a b : ℤ) (p : Poly) (x : ℝ) :
    eval (line a b p) x=((a:ℝ)+b*x)*eval p x := by
  simp only [line,eval_plus,eval_times,eval,Int.cast_zero,zero_add]
  ring

/-- Scale and translate an interval using only exact integer arithmetic. -/
def shift (a b d : ℤ) : Poly → Poly
  | [] => []
  | c::p => plus [c*d^(p.length+1)] (line a b (shift a b d p))

theorem eval_shift (a b d : ℤ) (p : Poly) (x t : ℝ) (h : (a:ℝ)+b*x=d*t) :
    eval (shift a b d p) x=(d:ℝ)^p.length*eval p t := by
  induction p with
  | nil => simp [shift,eval]
  | cons c p ih =>
    simp only [shift,eval_plus,eval_line,h,ih,List.length_cons,eval,Int.cast_mul,Int.cast_pow,
      zero_mul,mul_zero,add_zero]
    rw [pow_succ]
    ring

def lower : Poly → ℤ
  | [] => 0
  | c::p => c+min 0 (lower p)

theorem lower_sound (p : Poly) (x : ℝ) (x0 : 0≤x) (x1 : x≤1) : (lower p:ℝ)≤eval p x := by
  induction p with
  | nil => simp [lower,eval]
  | cons c p ih =>
    simp only [lower,eval,Int.cast_add,add_le_add_iff_left]
    by_cases z : 0≤lower p
    · rw [min_eq_left z,Int.cast_zero]
      exact mul_nonneg x0 ((by exact_mod_cast z : (0:ℝ)≤lower p).trans ih)
    · rw [min_eq_right (by omega : lower p≤0)]
      have a : (lower p:ℝ)≤0 := by exact_mod_cast (show lower p≤0 by omega)
      nlinarith only [mul_nonneg x0 (sub_nonneg.mpr ih),mul_nonneg (sub_nonneg.mpr x1) (neg_nonneg.mpr a)]

inductive Cover where
  | leaf
  | fork (left right : Cover)
deriving Repr

def check (p : Poly) (start denom : ℕ) : Cover → Bool
  | .leaf => decide (0≤lower (shift (6*start) 6 denom p))
  | .fork l r => check p (2*start) (2*denom) l && check p (2*start+1) (2*denom) r

theorem check_sound (p : Poly) (c : Cover) (a d : ℕ) (d0 : 0<d) (checked : check p a d c=true)
    (t x : ℝ) (x0 : 0≤x) (x1 : x≤1) (location : 6*(a:ℝ)+6*x=d*t) : 0≤eval p t := by
  induction c generalizing a d x with
  | leaf =>
    have pos : 0≤lower (shift (6*a) 6 d p) := of_decide_eq_true checked
    have zero : (0:ℝ)≤(lower (shift (6*a) 6 d p):ℝ) := by exact_mod_cast pos
    have res := zero.trans (lower_sound _ x x0 x1)
    rw [eval_shift _ _ _ p x t (by push_cast; exact location)] at res
    exact nonneg_of_mul_nonneg_right res (pow_pos (by exact_mod_cast d0 : (0:ℝ)<d) _)
  | fork l r il ir =>
    obtain ⟨cl,cr⟩ := Bool.and_eq_true_iff.mp checked
    by_cases h : 2*x≤1
    · exact il (2*a) (2*d) (by omega) cl (2*x) (by linarith) h (by push_cast; linarith only [location])
    · exact ir (2*a+1) (2*d) (by omega) cr (2*x-1) (by linarith) (by linarith) (by push_cast; linarith only [location])

theorem interval (p : Poly) (tree : Cover) (ok : check p 0 1 tree=true)
    (t : ℝ) (lo : 0≤t) (hi : t≤6) : 0≤eval p t := by
  exact check_sound p tree 0 1 (by decide) ok t (t/6) (by linarith) (by linarith) (by push_cast; ring)

end DyadicEnvelope
namespace DyadicEnvelope

def evalZ : Poly → ℤ → ℤ
  | [], _ => 0
  | c::p, x => c+x*evalZ p x

def mag : Poly → ℤ
  | [] => 0
  | c::p => |c|+mag p

def digits (base bound value : ℤ) : ℕ → Bool
  | 0 => true
  | n+1 => decide (value%base≤bound) && digits base bound (value/base) n

private theorem mag_pos (p : Poly) : 0≤mag p := by
  induction p with
  | nil => rfl
  | cons c p ih => exact add_nonneg (abs_nonneg _) ih

private theorem digit_sound (p : Poly) (B M : ℤ) (n : ℕ) (N : p.length≤n)
    (hM : mag p≤M) (hB : 2*M<B) (ok : digits B M (evalZ p B) n=true) :
    ∀ c∈p, 0≤c := by
  induction p generalizing n with
  | nil => simp
  | cons c p ih =>
    cases n with
    | zero => simp at N
    | succ n =>
      obtain ⟨hmod,htail⟩ := Bool.and_eq_true_iff.mp ok
      have size := mag_pos p
      change |c|+mag p≤M at hM
      have abs := abs_le.mp (show |c|≤M by omega)
      have bpos : 0<B := by omega
      have modEq : (evalZ (c::p) B)%B=c%B := by simp [evalZ,Int.add_emod]
      have small := of_decide_eq_true hmod
      rw [modEq] at small
      have czero : 0≤c := by
        by_contra! neg
        have cp : (c+B)%B=c+B := Int.emod_eq_of_lt (by omega) (by omega)
        have same : (c+B)%B=c%B := by simp [Int.add_emod]
        omega
      have digit : c%B=c := Int.emod_eq_of_lt czero (by omega)
      have divEq : evalZ (c::p) B/B=evalZ p B := by
        have e := Int.emod_add_ediv (evalZ (c::p) B) B
        rw [modEq,digit] at e
        change c+B*(evalZ (c::p) B/B)=c+B*evalZ p B at e
        exact mul_left_cancel₀ (ne_of_gt bpos) (add_left_cancel e)
      rw [divEq] at htail
      intro v hv
      rcases List.mem_cons.mp hv with eq|mem
      · simpa [eq] using czero
      · exact ih n (by simpa using N) (by omega) htail v mem

private theorem nonneg_eval (p : Poly) (coeff : ∀ c∈p,0≤c) (s : ℝ) (hs : 0≤s) :
    0≤eval p s := by
  induction p with
  | nil => simp [eval]
  | cons c p ih =>
    exact add_nonneg (by exact_mod_cast coeff c (List.mem_cons_self ..))
      (mul_nonneg hs (ih (fun x hx => coeff x (List.mem_cons_of_mem _ hx))))
end DyadicEnvelope
namespace DyadicEnvelope
def homogeneous (x y : ℤ) : Poly → ℤ
  | [] => 0
  | c::p => c*x^(p.length+1)+y*homogeneous x y p

def packedCell (p : Poly) (a b d : ℤ) : Bool :=
  let N := p.length
  let H := (a+b+2*d+1)^N*mag p
  let B := 2*H+1
  decide (0≤homogeneous d b p) && digits B H (homogeneous (d+d*B) (a+b*B) p) (N+1)

def packed (p : Poly) (a d : ℕ) : Cover → Bool
  | .leaf => packedCell p (6*a) (6*(a+1)) d
  | .fork l r => packed p (2*a) (2*d) l && packed p (2*a+1) (2*d) r
end DyadicEnvelope
namespace DyadicEnvelope

private theorem evalZ_plus (p q : Poly) (z : ℤ) : evalZ (plus p q) z=evalZ p z+evalZ q z := by
  induction p generalizing q with
  | nil => simp [plus,evalZ]
  | cons c p ih => cases q with
    | nil => simp [plus,evalZ]
    | cons d q => simp only [plus,evalZ,ih];ring

private theorem evalZ_scale (c : ℤ) (p : Poly) (z : ℤ) : evalZ (times c p) z=c*evalZ p z := by
  induction p with
  | nil => simp [evalZ,times]
  | cons x p ih => change c*x+z*evalZ (times c p) z=c*(x+z*evalZ p z);rw [ih];ring

private theorem evalZ_line (a b : ℤ) (p : Poly) (z : ℤ) :
    evalZ (line a b p) z=(a+b*z)*evalZ p z := by simp only [line,evalZ_plus,evalZ,evalZ_scale];ring

private theorem mag_plus (p q : Poly) : mag (plus p q)≤mag p+mag q := by
  induction p generalizing q with
  | nil => simp [plus,mag]
  | cons c p ih => cases q with
    | nil => simp [plus,mag]
    | cons d q => simpa only [plus,mag] using (by linarith only [abs_add_le c d,ih q] :
        |c+d|+mag (plus p q)≤(|c|+mag p)+(|d|+mag q))

private theorem mag_scale (c : ℤ) (p : Poly) : mag (times c p)=|c|*mag p := by
  induction p with
  | nil => simp [times,mag]
  | cons x p ih => change |c*x|+mag (times c p)=|c|*(|x|+mag p);rw [ih,abs_mul];ring

private theorem mag_line (a b : ℤ) (p : Poly) : mag (line a b p)≤(|a|+|b|)*mag p := by
  have h := mag_plus (times a p) (0::times b p)
  simpa only [line,mag,mag_scale,abs_zero,zero_add,add_mul] using h

private theorem len_plus (p q : Poly) : (plus p q).length=max p.length q.length := by
  induction p generalizing q with
  | nil => simp [plus]
  | cons c p ih => cases q <;> simp [plus,ih] <;> omega
private theorem len_line (a b : ℤ) (p : Poly) : (line a b p).length=p.length+1 := by
  simp [line,len_plus,times]

def powerPoly (d : ℤ) : ℕ → Poly
  | 0 => [1]
  | j+1 => line d d (powerPoly d j)

def transport (a b d : ℤ) : Poly → Poly
  | [] => []
  | c::p => plus (times c (powerPoly d (p.length+1))) (line a b (transport a b d p))

private theorem pwrNorm (d : ℤ) (k : ℕ) : mag (powerPoly d k)≤(|d|+|d|)^k := by
  induction k with
  | zero => simp [powerPoly,mag]
  | succ k ih =>
    rw [powerPoly,pow_succ]
    exact (mag_line d d _).trans (by nlinarith only [mul_le_mul_of_nonneg_left ih (add_nonneg (abs_nonneg d) (abs_nonneg d))])
private theorem pwrLen (d : ℤ) (k : ℕ) : (powerPoly d k).length=k+1 := by
  induction k with
  | zero => rfl
  | succ j ih => rw [powerPoly,len_line,ih]
private theorem transferLen (a b d : ℤ) (p : Poly) : (transport a b d p).length≤p.length+1 := by
  induction p with
  | nil => decide
  | cons c p ih =>
    simp only [transport,len_plus,times,List.length_map,pwrLen,len_line,List.length_cons]
    omega

private theorem transferNorm (a b d : ℤ) (a0 : 0≤a) (b0 : 0≤b) (d0 : 0≤d) (p : Poly) :
    mag (transport a b d p)≤(a+b+2*d+1)^p.length*mag p := by
  let G := a+b+2*d+1
  have G0 : 0≤G := by dsimp [G];omega
  change mag (transport a b d p)≤G^p.length*mag p
  induction p with
  | nil => simp [transport,mag]
  | cons c p ih =>
    have C := mag_plus (times c (powerPoly d (p.length+1))) (line a b (transport a b d p))
    rw [mag_scale] at C
    have A := pwrNorm d (p.length+1)
    rw [abs_of_nonneg d0] at A
    have powBound : (d+d)^(p.length+1)≤G^(p.length+1) := by gcongr; dsimp [G];omega
    have left := mul_le_mul_of_nonneg_left (A.trans powBound) (abs_nonneg c)
    have L := mag_line a b (transport a b d p)
    rw [abs_of_nonneg a0,abs_of_nonneg b0] at L
    have right := L.trans (mul_le_mul_of_nonneg_left ih (add_nonneg a0 b0))
    have gB : a+b≤G := by dsimp [G];omega
    have bound := mul_le_mul_of_nonneg_right gB (mul_nonneg (pow_nonneg G0 _) (mag_pos p))
    change mag (plus _ _) ≤ G^(p.length+1)*(|c|+mag p)
    nlinarith only [C,left,right,bound,pow_succ G p.length]

private theorem powerInt (d z : ℤ) (k : ℕ) : evalZ (powerPoly d k) z=(d+d*z)^k := by
  induction k with
  | zero => simp [evalZ,powerPoly]
  | succ j ih => rw [powerPoly,evalZ_line,ih,pow_succ];ring
private theorem powerReal (d : ℤ) (z : ℝ) (k : ℕ) : eval (powerPoly d k) z=((d:ℝ)+d*z)^k := by
  induction k with
  | zero => simp [eval,powerPoly]
  | succ j ih => rw [powerPoly,eval_line,ih,pow_succ];ring

private theorem transportZ (a b d z : ℤ) (p : Poly) :
    evalZ (transport a b d p) z=homogeneous (d+d*z) (a+b*z) p := by
  induction p with
  | nil => rfl
  | cons c p ih => simp only [transport,evalZ_plus,evalZ_scale,evalZ_line,ih,powerInt,homogeneous]

private theorem transportR (a b d : ℤ) (z t : ℝ) (p : Poly) (rel : (a:ℝ)+b*z=((d:ℝ)+d*z)*t) :
    eval (transport a b d p) z=((d:ℝ)+d*z)^p.length*eval p t := by
  induction p with
  | nil => simp [transport,eval]
  | cons c p ih =>
    simp only [transport,eval_plus,eval_times,eval_line,ih,powerReal,rel,List.length_cons,eval,pow_succ];ring

private theorem homogeneousR (x y : ℤ) (p : Poly) (t : ℝ) (rel : (y:ℝ)=x*t) :
    (homogeneous x y p:ℝ)=(x:ℝ)^p.length*eval p t := by
  induction p with
  | nil => simp [homogeneous,eval]
  | cons c p ih =>
    simp only [homogeneous,Int.cast_add,Int.cast_mul,Int.cast_pow,ih,rel,List.length_cons,eval,pow_succ];ring

theorem packedCell_sound (p : Poly) (a b d : ℤ) (a0 : 0≤a) (b0 : 0≤b) (d0 : 0<d) (t : ℝ)
    (left : (a:ℝ)≤d*t) (right : (d:ℝ)*t≤b) (h : packedCell p a b d=true) : 0≤eval p t := by
  let H := (a+b+2*d+1)^p.length*mag p
  let B := 2*H+1
  have hz := Bool.and_eq_true_iff.mp h
  by_cases endpoint : (b:ℝ)=d*t
  · have pos : 0≤homogeneous d b p := of_decide_eq_true hz.1
    have cap : (0:ℝ)≤(homogeneous d b p:ℝ) := by exact_mod_cast pos
    rw [homogeneousR _ _ p t endpoint] at cap
    exact nonneg_of_mul_nonneg_right cap (pow_pos (by exact_mod_cast d0 : (0:ℝ)<d) _)
  have bpos : 0<(b:ℝ)-d*t := by linarith
  let z := (d*t-(a:ℝ))/((b:ℝ)-d*t)
  have z0 : 0≤z := div_nonneg (sub_nonneg.mpr left) bpos.le
  have zrel : (a:ℝ)+b*z=((d:ℝ)+d*z)*t := by
    dsimp [z];field_simp;ring
  have proof : digits B H (evalZ (transport a b d p) B) (p.length+1)=true := by
    rw [transportZ];exact hz.2
  have coeff := digit_sound (transport a b d p) B H (p.length+1) (transferLen _ _ _ _)
    (transferNorm a b d a0 b0 d0.le p) (by dsimp [B];omega) proof
  have nonneg := nonneg_eval _ coeff z z0
  rw [transportR _ _ _ _ t _ zrel] at nonneg
  have hd : (0:ℝ)<d := by exact_mod_cast d0
  exact nonneg_of_mul_nonneg_right nonneg (pow_pos (by positivity) _)
end DyadicEnvelope
