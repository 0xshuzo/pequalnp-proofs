import Mathlib

namespace ParityTree.Binomial

/-- The alternating prefix of the binomial expansion of (1-p)^n. -/
private def prefixSum (n k : Nat) (p : ℝ) :=
  ∑ i∈Finset.range (k+1), (n.choose i : ℝ)*(-p)^i

private theorem step (n k : Nat) (p : ℝ) :
    prefixSum (n+1) (k+1) p=prefixSum n (k+1) p-p*prefixSum n k p := by
  have shift (m : Nat) (f : Nat → ℝ) :
      ∑ i∈Finset.range (m+1),f i=f 0+∑ i∈Finset.range m,f (i+1) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ,ih,Finset.sum_range_succ];ring
  unfold prefixSum
  rw [shift (k+1) (fun i => ((n+1).choose i : ℝ)*(-p)^i),shift (k+1) (fun i => (n.choose i : ℝ)*(-p)^i)]
  simp only [Nat.choose_zero_right,Nat.cast_one,pow_zero,mul_one]
  simp_rw [Nat.choose_succ_succ,Nat.cast_add,add_mul,pow_succ]
  rw [Finset.sum_add_distrib]
  simp_rw [← mul_assoc]
  rw [←Finset.sum_mul]
  ring

/-- The even truncations bound the probability from above and the odd truncations from below. -/
theorem bounds (n k : Nat) (p : ℝ) (hp : 0≤p) (h1 : p≤1) :
    (k%2=0 → (1-p)^n≤prefixSum n k p) ∧ (k%2=1 → prefixSum n k p≤(1-p)^n) := by
  induction n generalizing k with
  | zero =>
    have same : prefixSum 0 k p=1 := by
      unfold prefixSum
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b hb bn;rw [Nat.choose_eq_zero_of_lt (by omega : 0<b)];simp
      · simp
    simp [same]
  | succ n ih =>
    cases k with
    | zero =>
      have le : (1-p)^(n+1)≤1 := pow_le_one₀ (by linarith) (by linarith)
      simpa [prefixSum] using le
    | succ k =>
      rw [step,pow_succ]
      constructor
      · intro mod
        have e := (ih (k+1)).1 mod
        have o := (ih k).2 (by omega)
        nlinarith only [e,mul_nonneg hp (sub_nonneg.mpr o)]
      · intro mod
        have o := (ih (k+1)).2 mod
        have e := (ih k).1 (by omega)
        nlinarith only [o,mul_nonneg hp (sub_nonneg.mpr e)]

theorem odds (n : Nat) (p : ℝ) (hp : 0≤p) (h1 : p≤1) :
    (∑ i∈Finset.range 42,(n.choose i : ℝ)*(-p)^i)≤(1-p)^n := (bounds n 41 p hp h1).2 (by decide)
end ParityTree.Binomial


namespace ParityTree.HighRatio
def chooseSmall (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => chooseSmall n k*(n-k)/(k+1)

def fee (i : Nat) : Nat :=
  if i=3 then 1 else if i=5 then 3 else if i=6 then 4 else if i=7 then 3 else
  if i=9 then 2 else if i=10 then 1 else if i=11 then 2 else if i=12 then 1 else
  if i=13 then 2 else if i=14 then 1 else if i=15 then 2 else 0

def massNumer (n a q : Nat) : ℤ :=
  ∑ i∈Finset.range 42, (chooseSmall n i : ℤ)*(-(a:ℤ))^i*((a+q:Nat):ℤ)^(41-i)

def feeNumer (n a q : Nat) : Nat :=
  ∑ j : Fin 16,fee j*chooseSmall n j*a^j.val*q^(15-j.val)

def relation (n a q u v : Nat) : Prop :=
  let scale : ℤ := ((a+q:Nat):ℤ)^39*(q:ℤ)^15
  0 ≤ massNumer n a q ∧
    (u:ℤ)*(((a*n:Nat):ℤ)^2+((a+q:Nat):ℤ)^2)*scale <
      (v:ℤ)*(((a*n:Nat):ℤ)^2+((a*n*q:Nat):ℤ))*scale + (v:ℤ)*massNumer n a q*(feeNumer n a q:ℤ)

private instance (n a q u v : Nat) : Decidable (relation n a q u v) := by unfold relation;infer_instance

/-- The signed integer certificate clearing the 42-term Bonferroni bound and
    all parity fees up to width fifteen at the selected live probability. -/
theorem numerical : relation (2^40) 129321 (54975581388800000-129321) 1284004948892 1000000000000 := by decide +kernel
end ParityTree.HighRatio

namespace ParityTree.HighRatio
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


end ParityTree.HighRatio

namespace ParityTree.HighRatio
set_option maxHeartbeats 4000000 in
theorem ratio_bound (n a q u v : Nat) (hn : 41≤n) (hq : 0<q) (hv : 0<v)
    (cert : relation n a q u v) :
    let p := (a:ℝ)/(a+q:ℕ)
    (u:ℝ)/v*((p*n)^2+1) < (p*n)^2+(p*n)*(1-p) +
        ∑ j : Fin 16, (fee j : ℝ)*(n.choose j : ℝ)*p^(j:ℕ)*(1-p)^(n-(j:ℕ)) := by
  let d : ℝ := (a+q:Nat)
  let p : ℝ := (a:ℝ)/d
  let h : ℝ := 1-p
  let t : ℝ := (massNumer n a q : ℤ)
  let f : ℝ := (feeNumer n a q : ℕ)
  have hd : 0<d := by dsimp [d];exact_mod_cast (show 0<a+q by omega)
  have hQ : 0<(q:ℝ) := by exact_mod_cast hq
  have hV : 0<(v:ℝ) := by exact_mod_cast hv
  have d0 := ne_of_gt hd
  have q0 := ne_of_gt hQ
  have v0 := ne_of_gt hV
  have hEq : h=(q:ℝ)/d := by
    dsimp [h,p];field_simp [d0];dsimp [d];push_cast;ring
  have hp : 0≤p := div_nonneg (Nat.cast_nonneg _) hd.le
  have h1 : p≤1 := by have z:=div_nonneg hQ.le hd.le;dsimp only [h] at hEq;linarith
  have m1 (i : Nat) (hi : i∈Finset.range 42) :
      (n.choose i : ℝ)*(-p)^i*d^41 =
       ((chooseSmall n i : ℤ)*(-(a:ℤ))^i*((a+q:Nat):ℤ)^(41-i):ℤ) := by
    obtain ib := Finset.mem_range.mp hi
    rw [chooseSmall_eq n i (by omega)]
    have dex : d^41=d^i*d^(41-i) := by rw [←pow_add];congr 1;omega
    push_cast
    rw [show (a:ℝ)+(q:ℝ)=d from (Nat.cast_add a q).symm]
    change (n.choose i : ℝ)*(-((a:ℝ)/d))^i*d^41 = (n.choose i : ℝ)*(-(a:ℝ))^i*d^(41-i)
    rw [dex,←neg_div,div_pow];field_simp [d0] <;> ring
  have mass : t≤h^n*d^41 := by
    have w:=mul_le_mul_of_nonneg_right (Binomial.odds n p hp h1) (pow_nonneg hd.le 41)
    change _ ≤ h^n*d^41 at w
    rw [Finset.sum_mul] at w
    calc
      t = ∑ i∈Finset.range 42, (((chooseSmall n i : ℤ)*(-(a:ℤ))^i*((a+q:Nat):ℤ)^(41-i):ℤ):ℝ) := by
        simp only [t,massNumer,Int.cast_sum]
      _ = _ := (Finset.sum_congr rfl (fun i hi => m1 i hi)).symm
      _ ≤ _ := w
  have m2 (j : Fin 16) :
      (fee j : ℝ)*(n.choose j : ℝ)*p^j.val*h^(n-j.val)*(q:ℝ)^15 =
       h^n*((fee j*chooseSmall n j*a^j.val*q^(15-j.val):Nat):ℝ) := by
    have jb:=j.isLt
    rw [chooseSmall_eq n j (by omega)]
    have sp : h^n=h^j.val*h^(n-j.val) := by rw [←pow_add]; congr 1;omega
    have sq : (q:ℝ)^15=(q:ℝ)^j.val*(q:ℝ)^(15-j.val) := by rw [←pow_add];congr 1;omega
    rw [sp,sq]
    simp only [hEq,p,div_pow,Nat.cast_mul,Nat.cast_pow]
    field_simp [d0] <;> ring
  let S := ∑ j : Fin 16,(fee j : ℝ)*(n.choose j : ℝ)*p^j.val*h^(n-j.val)
  have sc : S*(q:ℝ)^15=h^n*f := by
    dsimp only [S,f,feeNumer]
    push_cast
    rw [Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by simpa only [Nat.cast_mul,Nat.cast_pow] using m2 j)
  have fq : 0≤f := Nat.cast_nonneg _
  have bound : t*f ≤ S*(d^41*(q:ℝ)^15) := by
    calc
      t*f ≤ h^n*d^41*f := mul_le_mul_of_nonneg_right mass fq
      _ = (h^n*f)*d^41 := by ring
      _ = _ := by rw [←sc];ring
  have ordered :
      (u:ℝ)*(((a:ℝ)*n)^2+d^2)*(d^39*(q:ℝ)^15) <
       (v:ℝ)*(((a:ℝ)*n)^2+(a:ℝ)*n*q)*(d^39*(q:ℝ)^15)+(v:ℝ)*t*f := by
    dsimp only [t,f,d]
    exact_mod_cast cert.2
  change (u:ℝ)/v*((p*n)^2+1)<(p*n)^2+(p*n)*h+S
  apply (mul_lt_mul_iff_of_pos_right (mul_pos (mul_pos hV (pow_pos hd 41)) (pow_pos hQ 15))).mp
  calc
    _ = (u:ℝ)*(((a:ℝ)*n)^2+d^2)*(d^39*(q:ℝ)^15) := by dsimp only [p];field_simp [d0,v0] <;> ring
    _ < _ := ordered
    _ ≤ (v:ℝ)*(((a:ℝ)*n)^2+(a:ℝ)*n*q)*(d^39*(q:ℝ)^15)+(v:ℝ)*(S*(d^41*(q:ℝ)^15)) := by
      linarith only [mul_le_mul_of_nonneg_left bound hV.le]
    _ = _ := by rw [hEq];dsimp only [p];field_simp [d0] <;> ring
end ParityTree.HighRatio
