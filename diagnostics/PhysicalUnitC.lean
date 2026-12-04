import PEqualNP.Defs
namespace PEqualNP.Outside.L_gct_237_Chart
open scoped BigOperators
set_option maxHeartbeats 0

def moment (w e : Fin 3 → ℝ) (n : ℕ) : ℝ := ∑ i,w i*(e i)^n
def cubeJet (m : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n-i+1),
  (n.choose i : ℝ)*((n-i).choose j : ℝ)*m i*m j*m (n-i-j)

def unitJet (u : ℝ) : ℕ → ℝ
  | 4 => (48 * u + 36)
  | 5 => (120 * u^2 + 480 * u + 150)
  | 6 => (1800 * u^2 + 2880 * u + 540)
  | 7 => (15120 * u^2 + 11760 * u + 1806)
  | 8 => (78960 * u^2 + 17808 * u + 5796)
  | 9 => (71400 * u^2 - 262080 * u + 18150)
  | _ => 0

/-- A trinomial cannot supply the normalized correcting cube through degree nine for
the unit pair 1-u+uX and 1-2u/3+uX²-uX³/3. The correcting nodes can be arbitrary reals. -/
theorem incompatible (u : ℝ) (hu : u≠0) (w e : Fin 3 → ℝ)
    (h0 : moment w e 0=0) (h1 : moment w e 1=1)
    (rows : ∀ n : ℕ, 4≤n → n≤9 → cubeJet (moment w e) n=unitJet u n) : False := by
  have h2 : moment w e 2 = (4 / 3 * u + 1) := by
    have h := rows 4 (by decide) (by decide)
    norm_num [cubeJet,Finset.sum_range_succ,Nat.choose,unitJet,h0,h1] at h
    linear_combination (1 / 36 : ℝ)*h
  have h3 : moment w e 3 = (-2 / 3 * u^2 + 4 * u + 1) := by
    have h := rows 5 (by decide) (by decide)
    norm_num [cubeJet,Finset.sum_range_succ,Nat.choose,unitJet,h0,h1,h2] at h
    linear_combination (1 / 60 : ℝ)*h
  have h4 : moment w e 4 = (32 / 27 * u^3 - 4 * u^2 + 20 / 3 * u + 1) := by
    have h := rows 6 (by decide) (by decide)
    norm_num [cubeJet,Finset.sum_range_succ,Nat.choose,unitJet,h0,h1,h2,h3] at h
    linear_combination (1 / 90 : ℝ)*h
  have h5 : moment w e 5 = (-280 / 81 * u^4 + 320 / 27 * u^3 - 110 / 9 * u^2 - 20 / 3 * u + 1) := by
    have h := rows 7 (by decide) (by decide)
    norm_num [cubeJet,Finset.sum_range_succ,Nat.choose,unitJet,h0,h1,h2,h3,h4] at h
    linear_combination (1 / 126 : ℝ)*h
  have h6 : moment w e 6 = (1120 / 81 * u^5 - 1400 / 27 * u^4 + 1600 / 27 * u^3 + 20 / 3 * u^2 - 132 * u + 1) := by
    have h := rows 8 (by decide) (by decide)
    norm_num [cubeJet,Finset.sum_range_succ,Nat.choose,unitJet,h0,h1,h2,h3,h4,h5] at h
    linear_combination (1 / 168 : ℝ)*h
  have h7 : moment w e 7 = (-50960 / 729 * u^6 + 7840 / 27 * u^5 - 31360 / 81 * u^4 + 1120 / 27 * u^3 + 3794 / 9 * u^2 - 2548 / 3 * u + 1) := by
    have h := rows 9 (by decide) (by decide)
    norm_num [cubeJet,Finset.sum_range_succ,Nat.choose,unitJet,h0,h1,h2,h3,h4,h5,h6] at h
    linear_combination (1 / 216 : ℝ)*h
  let a := e 0+e 1+e 2
  let b := e 0*e 1+e 0*e 2+e 1*e 2
  let c := e 0*e 1*e 2
  have nodeRecurrence (n : ℕ) : moment w e (n+3)-a*moment w e (n+2)+b*moment w e (n+1)-c*moment w e n=0 := by
    simp only [moment,Fin.sum_univ_three,pow_add,a,b,c]
    ring
  have r0 := nodeRecurrence 0
  norm_num [h0,h1,h2,h3,h4,h5,h6,h7] at r0
  have r1 := nodeRecurrence 1
  norm_num [h0,h1,h2,h3,h4,h5,h6,h7] at r1
  have r2 := nodeRecurrence 2
  norm_num [h0,h1,h2,h3,h4,h5,h6,h7] at r2
  have r3 := nodeRecurrence 3
  norm_num [h0,h1,h2,h3,h4,h5,h6,h7] at r3
  have r4 := nodeRecurrence 4
  norm_num [h0,h1,h2,h3,h4,h5,h6,h7] at r4
  have zero : u^2=0 := by
    linear_combination (3734453470875369307 / 4341413914199536320 * u^12 - 120979918823095736219 / 26048483485197217920 * u^11 + 67679842274359624487 / 6512120871299304480 * u^10 + 18916287604345522729 / 3256060435649652240 * u^9 - 151501920423814273573 / 3256060435649652240 * u^8 + 61686149180101161757 / 2170706957099768160 * u^7 + 319501195989675983809 / 8682827828399072640 * u^6 - 35548417882508206201 / 964758647599896960 * u^5 + 6485761303113483151 / 964758647599896960 * u^4 + 11 / 144 * u^3 + 1 / 12 * u^2)*r0 +
      (-1404702681705414143 / 1085353478549884080 * u^11 + 17613843374328640043 / 4341413914199536320 * u^10 + 110172622931421004241 / 8682827828399072640 * u^9 - 454013398277370961613 / 5788551885599381760 * u^8 + 238563657061996808891 / 2315420754239752704 * u^7 + 3696597375658371169 / 5788551885599381760 * u^6 - 118017215892794821231 / 1929517295199793920 * u^5 + 15202592056413767807 / 192951729519979392 * u^4 - 186360810047462776213 / 1286344863466529280 * u^3 + 6705290424292917857 / 80396553966658080 * u^2 + 1 / 16 * u)*r1 +
      (376871451189257453 / 160793107933316160 * u^10 - 7344471575192108711 / 321586215866632320 * u^9 + 296197873286004724741 / 3859034590399587840 * u^8 - 790518498233646991183 / 7718069180799175680 * u^7 + 4737456955349071763 / 120594830949987120 * u^6 + 25222952480503912411 / 964758647599896960 * u^5 - 150562502713900698181 / 1286344863466529280 * u^4 + 34474762047935738597 / 151334689819591680 * u^3 - 28268143360340279689 / 214390810577754880 * u^2 - 1 / 16 * u)*r2 +
      (102783123051615669 / 26798851322219360 * u^9 - 42074882871985252309 / 1929517295199793920 * u^8 + 170515146566552990663 / 3859034590399587840 * u^7 - 64256404194051182033 / 1929517295199793920 * u^6 - 1115725527091043669 / 241189661899974240 * u^5 + 1372757989550774519 / 26798851322219360 * u^4 - 119372806539591554993 / 1286344863466529280 * u^3 + 743171238024058973 / 13399425661109680 * u^2)*r3 +
      (788003943395720129 / 1286344863466529280 * u^8 - 1466661901256324471 / 514537945386611712 * u^7 + 350730575234242187 / 80396553966658080 * u^6 - 552497564782760651 / 214390810577754880 * u^5 - 1299091174788132609 / 428781621155509760 * u^4 + 8590487425904059101 / 857563242311019520 * u^3 - 1485505011944298591 / 214390810577754880 * u^2)*r4
  exact (pow_ne_zero 2 hu) zero

end PEqualNP.Outside.L_gct_237_Chart

namespace PEqualNP.Outside.L_gct_237_Chart
namespace Sparse238
open Polynomial
variable {K : Type*} [Field K] [CharZero K]

noncomputable def kill (a : ℕ) (p : K[X]) : K[X] := X * derivative p - C (a : K) * p

theorem killCoeff (p : K[X]) (a j : ℕ) :
    (kill a p).coeff j = ((j:K) - (a:K))*p.coeff j := by
  cases j with
  | zero => simp [kill]
  | succ j =>
    simp only [kill,coeff_sub,coeff_X_mul,coeff_derivative,coeff_C_mul]
    push_cast
    ring

theorem step (p : K[X]) (x : K) (a k : ℕ)
    (h : (X-C x)^(k+1) ∣ p) : (X-C x)^k ∣ kill a p := by
  obtain ⟨q,rfl⟩ := h
  refine ⟨X*(C (((k+1:ℕ):K))*q + (X-C x)*derivative q) - C (a:K)*(X-C x)*q,?_⟩
  unfold kill
  rw [derivative_mul,derivative_pow]
  simp only [Nat.add_sub_cancel,derivative_sub,derivative_X,derivative_C,sub_zero,mul_one,pow_succ]
  ring

end Sparse238
namespace Euler238
open Polynomial
variable {K : Type*} [Field K] [CharZero K]

noncomputable def iter : ℕ → K[X] → K[X]
  | 0,p => p
  | k+1,p => iter k (Sparse238.kill 0 p)

theorem coefficient (k : ℕ) (p : K[X]) (j : ℕ) :
    (iter k p).coeff j = (j:K)^k*p.coeff j := by
  induction k generalizing p with
  | zero => simp [iter]
  | succ k ih => rw [iter,ih,Sparse238.killCoeff]; simp [pow_succ]; ring

theorem add (k : ℕ) (a b : K[X]) : iter k (a+b)=iter k a+iter k b := by
  ext i
  simp [coefficient,coeff_add,mul_add]

theorem fsum {I : Type*} (T : Finset I) (p : I → K[X]) (k : ℕ) :
    iter k (∑i∈T,p i)=∑i∈T,iter k (p i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp; ext j; simp [coefficient]
  | insert i T hi ih => simp [hi,add,ih]

theorem mon (t : K) (a k : ℕ) :
    iter k (C t*X^a)=C ((a:K)^k*t)*X^a := by
  ext j
  rw [coefficient,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
  by_cases h : j=a <;> simp [h]

theorem vanishing (p : K[X]) (x : K) (k : ℕ) (dv : (X-C x)^(k+1)∣p) : (iter k p).eval x=0 := by
  induction k generalizing p with
  | zero =>
    obtain ⟨f,h⟩ := dv
    simp [iter,h]
  | succ k ih =>
    exact ih _ (Sparse238.step p x 0 (k+1) dv)

theorem triple {I : Type*} (T : Finset I) (s : K) (w : I → K) (e : I → ℕ) :
    C s*(∑i∈T,C (w i)*X^(e i))^3 =
    ∑i∈T,∑j∈T,∑h∈T,C (s*w i*w j*w h)*X^(e i+e j+e h) := by
  simp only [pow_succ,pow_zero,one_mul,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro h hh
  simp [pow_add]
  ring

end Euler238
end PEqualNP.Outside.L_gct_237_Chart
namespace PEqualNP.Outside.L_gct_237_Chart
open Polynomial
open scoped BigOperators
noncomputable section

def atom {I : Type*} [Fintype I] (w a : I → ℝ) (n : ℕ) := ∑ i,w i*a i^n
def conv (f g : ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ)*f k*g (n-k)

theorem productMoments {I J : Type*} [Fintype I] [Fintype J]
    (w a : I → ℝ) (v b : J → ℝ) (n : ℕ) :
    conv (atom w a) (atom v b) n =
    atom (fun z : I × J => w z.1*v z.2) (fun z=>a z.1+b z.2) n := by
  classical
  calc
    _ = ∑ k ∈ Finset.range (n+1), ∑ i : I, ∑ j : J,
        (n.choose k : ℝ)*(w i*a i^k)*(v j*b j^(n-k)) := by
      simp only [atom,conv,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
    _ = ∑ i : I, ∑ j : J, ∑ k ∈ Finset.range (n+1),
        (n.choose k : ℝ)*(w i*a i^k)*(v j*b j^(n-k)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := by
      unfold atom
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [add_pow,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring

theorem cubeMom (w a : Fin 3 → ℝ) (n : ℕ) :
    cubeJet (moment w a) n =
    ∑ i,∑ j,∑ k,(w i*(w j*w k))*(a i+(a j+a k))^n := by
  have product := productMoments w a w a
  calc
    _ = conv (atom w a) (conv (atom w a) (atom w a)) n := by
      change cubeJet (moment w a) n = conv (moment w a) (conv (moment w a) (moment w a)) n
      simp only [cubeJet,conv,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = conv (atom w a)
        (atom (fun z : Fin 3 × Fin 3=>w z.1*w z.2) (fun z=>a z.1+a z.2)) n := by
      rw [show conv (atom w a) (atom w a) = _ from funext product]
    _ = _ := by
      rw [productMoments]
      simp only [atom,Fintype.sum_prod_type]

def arm (w : Fin 3 → ℝ) (e : Fin 3 → ℕ) : ℝ[X] :=
  ∑ i,C (w i)*X^(e i)

theorem armEval (s : ℝ) (w : Fin 3 → ℝ) (e : Fin 3 → ℕ) (n : ℕ) :
    (Euler238.iter n (C s*(arm w e)^3)).eval 1 =
    s*cubeJet (moment w (fun i=>(e i : ℝ))) n := by
  rw [arm,Euler238.triple,cubeMom]
  simp only [Euler238.fsum,Euler238.mon,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,
    one_pow,mul_one,Finset.mul_sum,Nat.cast_add,add_assoc]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

def leftWeights (u : ℝ) : Fin 3 → ℝ := ![1-u,u,0]
def rightWeights (u : ℝ) : Fin 3 → ℝ := ![1-2*u/3,u,-u/3]
def leftNodes : Fin 3 → ℕ := ![0,1,0]
def rightNodes : Fin 3 → ℕ := ![0,2,3]

theorem fixedJets (u : ℝ) (n : ℕ) (low : 4≤n) (high : n≤9) :
    cubeJet (moment (leftWeights u) (fun i=>(leftNodes i:ℝ))) n -
    cubeJet (moment (rightWeights u) (fun i=>(rightNodes i:ℝ))) n = u*unitJet u n := by
  rw [cubeMom,cubeMom]
  interval_cases n <;>
    norm_num [Fin.sum_univ_three,leftWeights,rightWeights,leftNodes,rightNodes,unitJet] <;> ring

/-- All three arms are actual sparse polynomials. -/
theorem physical (u : ℝ) (hu : u≠0) (w : Fin 3 → ℝ) (e : Fin 3 → ℕ)
    (value : moment w (fun i=>(e i:ℝ)) 0=0)
    (slope : moment w (fun i=>(e i:ℝ)) 1=1) :
    ¬ (X-C (1:ℝ))^10 ∣ C (1:ℝ)*(arm (leftWeights u) leftNodes)^3 +
      C (-1:ℝ)*(arm (rightWeights u) rightNodes)^3 + C (-u)*(arm w e)^3 := by
  intro dv
  apply incompatible u hu w (fun i=>(e i:ℝ)) value slope
  intro n hn hm
  have h := Euler238.vanishing _ (1:ℝ) n (dvd_trans (pow_dvd_pow (X-C (1:ℝ)) (by omega : n+1 ≤ 10)) dv)
  rw [Euler238.add,Euler238.add,eval_add,eval_add,armEval,armEval,armEval] at h
  have fixed := fixedJets u n hn hm
  apply (mul_left_cancel₀ hu)
  linear_combination fixed - h

end
end PEqualNP.Outside.L_gct_237_Chart
