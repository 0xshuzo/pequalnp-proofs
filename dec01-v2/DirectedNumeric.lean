import Mathlib
namespace ParityTree
def edgeBonus (k : ℕ) : ℕ :=
  if k=3 then 1 else
  if k=5 then 2 else
  if k=6 then 1 else
  if k=7 then 2 else
  if k=9 then 2 else
  if k=10 then 1 else
  if k=11 then 2 else
  if k=12 then 1 else
  if k=13 then 2 else
  if k=14 then 1 else
  if k=15 then 2 else 0


end ParityTree

namespace ParityTree


private theorem chooseCross (n k : ℕ) :
    (n+1).choose (k+1)*(k+1) = (n+1)*n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ k =>
      have z : (1:ℕ).choose (k+1+1)=0 := Nat.choose_eq_zero_of_lt (by omega)
      have w : (0:ℕ).choose (k+1)=0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [z,w]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have l := ih k
      have r := ih (k+1)
      have split := congrArg (fun u => (n+1)*u) (Nat.choose_succ_succ n k)
      calc
        _ = ((n+1).choose (k+1)+(n+1).choose (k+2))*(k+2) := by rw [Nat.choose_succ_succ]
        _ = _ := by nlinarith only [l,r,split]

private def chooseSmall (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => chooseSmall n k*(n-k)/(k+1)

private theorem chooseSmall_eq (n k : ℕ) (hk : k≤n) : chooseSmall n k = n.choose k := by
  induction k with
  | zero => simp [chooseSmall]
  | succ k ih =>
    have hkn : k≤n := by omega
    have h := chooseCross n k
    rw [Nat.choose_succ_succ] at h
    have m := congrArg (fun x => x*n.choose k) (Nat.sub_add_cancel hkn)
    have prod : n.choose k*(n-k) = n.choose (k+1)*(k+1) := by nlinarith only [h,m]
    rw [chooseSmall,ih hkn,prod,Nat.mul_div_cancel _ (Nat.succ_pos k)]

-- All data in this predicate are natural numbers. Finite sums have only 16 terms.
private def rawNum (n a q : ℕ) : ℕ :=
  ∑ j : Fin 16, edgeBonus j * chooseSmall n j * a^(j:ℕ) * q^(n-(j:ℕ))

private def numTest (n a q u v : ℕ) : Prop :=
  u*((a*n)^2+(a+q)^2)*(a+q)^n <
    v*((a*n)^2+(a*n)*q)*(a+q)^n + v*(a+q)^2*rawNum n a q

private instance (n a q u v : ℕ) : Decidable (numTest n a q u v) :=
  by unfold numTest; infer_instance

private theorem ratio_test (n a q u v : ℕ) (hn : 15≤n) (hd : 0<a+q) (hv : 0<v)
    (check : numTest n a q u v) :
    let p := (a:ℝ)/(a+q:ℕ)
    (u:ℝ)/v*((p*n)^2+1) <
      (p*n)^2+(p*n)*(1-p) +
        ∑ j : Fin 16, (edgeBonus j : ℝ)*(n.choose j : ℝ)*p^(j:ℕ)*(1-p)^(n-(j:ℕ)) := by
  let d : ℝ := (a+q:ℕ)
  let p := (a:ℝ)/d
  let s : ℝ := (rawNum n a q:ℕ)
  have dn : 0<d := by exact_mod_cast hd
  have vn : 0<(v:ℝ) := by exact_mod_cast hv
  have d0 : d≠0 := ne_of_gt dn
  have v0 : (v:ℝ)≠0 := ne_of_gt vn
  have e : 1-p=(q:ℝ)/d := by
    change 1-(a:ℝ)/d=(q:ℝ)/d
    field_simp
    dsimp [d]
    push_cast
    ring
  have term (j : Fin 16) :
      (edgeBonus j : ℝ)*(n.choose j : ℝ)*p^(j:ℕ)*(1-p)^(n-(j:ℕ)) =
      ((edgeBonus j * chooseSmall n j * a^(j:ℕ) * q^(n-(j:ℕ)) : ℕ):ℝ)/d^n := by
    have hj : (j:ℕ)≤n := by have := j.isLt; omega
    rw [chooseSmall_eq n j hj,e]
    simp only [p,div_pow,Nat.cast_mul,Nat.cast_pow]
    have power : d^(j:ℕ)*d^(n-(j:ℕ))=d^n := by rw [←pow_add,show (j:ℕ)+(n-(j:ℕ))=n by omega]
    rw [← power]
    field_simp [d0] <;> ring
  have tot :
      (∑ j : Fin 16, (edgeBonus j : ℝ)*(n.choose j : ℝ)*p^(j:ℕ)*(1-p)^(n-(j:ℕ))) = s/d^n := by
    simp_rw [term]
    rw [←Finset.sum_div]
    simp [s,rawNum]
  change (u:ℝ)/v*((p*n)^2+1) < (p*n)^2+(p*n)*(1-p)+_
  rw [tot,e]
  have ordered : (u:ℝ)*(((a:ℝ)*n)^2+d^2)*d^n <
       (v:ℝ)*(((a:ℝ)*n)^2+((a:ℝ)*n)*q)*d^n+(v:ℝ)*d^2*s := by
    dsimp only [s,d]
    exact_mod_cast check
  apply (mul_lt_mul_iff_of_pos_right (mul_pos (mul_pos vn (sq_pos_of_pos dn)) (pow_pos dn n))).mpr
  dsimp only [p]
  calc
    _ = (u:ℝ)*(((a:ℝ)*n)^2+d^2)*d^n := by field_simp [d0,v0] <;> ring
    _ < _ := ordered
    _ = _ := by field_simp [d0,v0] <;> ring

/-- A numeric certificate only, reusable apart from the large-width formula. -/
theorem directed_numeric :
    numTest 16384 3 20477 1262011651066 1000000000000 := by decide +kernel


end ParityTree
