import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25467

def delta (x y : Fin 3) : ℤ :=
  if x = y then 0 else if (y.val : ℤ) % 3 = (x.val + 1 : ℤ) % 3 then 1 else -1

theorem delta_ok (x y : Fin 3) (h : x ≠ y) :
    ((x.val : ℤ) + delta x y) % 3 = y.val ∧ (delta x y = 1 ∨ delta x y = -1) := by
  revert h
  fin_cases x <;> fin_cases y <;> decide

open PEqualNP.UniformTemplate

-- Boolean colouring equivalence from the checked outside row L-lib-24594.
def Proper (m : ℕ) (S : ℕ → Prop) (col : ℕ → Fin 3) : Prop :=
  ∀ u v, S u → S v → adj m u v = true → col u ≠ col v

lemma threeCol_iff (n m : ℕ) : threeCol n m = true ↔ ∃ col, Proper m (fun v => v < n) col := by
  unfold threeCol
  simp only [List.any_eq_true, List.mem_range, List.all_eq_true]
  constructor
  · rintro ⟨c, _, h⟩
    refine ⟨fun u => ⟨dig 3 c (u+1), Nat.mod_lt _ (by norm_num)⟩, fun u v hu hv ha he => ?_⟩
    have := h u hu v hv
    exact absurd (congrArg Fin.val he) (by simpa [ha] using this)
  · rintro ⟨col, h⟩
    set c := finFunctionFinEquiv (fun i : Fin n => col i.val) with hc
    have hd : ∀ u < n, dig 3 c.val (u+1) = (col u).val := by
      intro u hu
      have : ((finFunctionFinEquiv.symm c) ⟨u, hu⟩).val = c.val / 3 ^ u % 3 := rfl
      rw [hc, Equiv.symm_apply_apply] at this
      simp only [dig, Nat.add_sub_cancel]
      exact this.symm
    refine ⟨c.val, c.isLt, fun u hu v hv => ?_⟩
    rw [hd u hu, hd v hv]
    by_cases ha : adj m u v = true
    · have := h u v hu hv ha
      simp [ha, Fin.val_inj, this]
    · simp [ha]


def level (col : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ :=
  4 * (col 0 0).val + (∑ i ∈ Finset.range x, delta (col i 0) (col (i+1) 0)) +
    ∑ j ∈ Finset.range y, delta (col x j) (col x (j+1))

theorem level_y (col : ℕ → ℕ → Fin 3) (x y : ℕ) :
    level col x (y+1) = level col x y + delta (col x y) (col x (y+1)) := by
  simp [level,Finset.sum_range_succ,add_assoc]

theorem curl (p q r s : Fin 3) (h1 : p ≠ q) (h2 : q ≠ r) (h3 : r ≠ s) (h4 : s ≠ p) :
    delta p q + delta q r = delta p s + delta s r := by
  revert p q r s; decide


private def Edge (a b c u v : ℕ) :=
    (v / a = u / a ∧ v % a = (u % a + 1) % a) ∨
    (u / a + 1 < c ∧ v / a = u / a + 1 ∧ v % a = u % a) ∨
    (u / a + 1 = c ∧ v / a = 0 ∧ v % a = (u % a + (a - b)) % a)

private structure Grid (a b c : ℕ) (C : ℕ → ℕ → Fin 3) : Prop where
  hor : ∀ x y, C x y ≠ C (x+1) y
  ver : ∀ x y, C x y ≠ C x (y+1)
  per : ∀ x y, C (x+a) y = C x y
  twist : ∀ x y, C (x+b) (y+c) = C x y

private theorem cycle_ne {a x k : ℕ} (hx : x<a) (hk : 0<k) (hk' : k<a) : (x+k)%a ≠ x := by
  by_cases lt : x+k<a
  · rw [Nat.mod_eq_of_lt lt]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem quotient_model {a b c m : ℕ} (ha : 2≤a) (hc : 1≤c) (hb : b<a) (hbc : c=1 → b≠0)
    (graph : ∀ u v, u<a*c → v<a*c → (adj m u v = true ↔ u ≠ v ∧ (Edge a b c u v ∨ Edge a b c v u))) :
    threeCol (a*c) m = true ↔ ∃ C, Grid a b c C := by
  rw [threeCol_iff]
  have apos : 0<a := by omega
  constructor
  · rintro ⟨col, prop⟩
    let X := fun x y : ℕ => (x + y/c*(a-b))%a
    let L := fun x y : ℕ => X x y + a*(y%c)
    have xr (x y) : X x y < a := Nat.mod_lt _ apos
    have yr (y : ℕ) : y%c<c := Nat.mod_lt _ hc
    have row (x y) : L x y /a = y%c := by simp [L,Nat.add_mul_div_left _ _ apos,Nat.div_eq_of_lt (xr x y)]
    have coln (x y) : L x y %a = X x y := by simp [L, Nat.mod_eq_of_lt (xr x y)]
    have bound (x y) : L x y < a*c := (Nat.div_lt_iff_lt_mul apos).1 (by rw [row]; exact yr y) |> fun h => by simpa [Nat.mul_comm] using h
    have edge {x y z w} (hne : L x y ≠ L z w) (he : Edge a b c (L x y) (L z w)) :
        col (L x y) ≠ col (L z w) := prop _ _ (bound ..) (bound ..) ((graph _ _ (bound ..) (bound ..)).2 ⟨hne,Or.inl he⟩)
    refine ⟨fun x y => col (L x y), ?_⟩
    constructor
    · intro x y
      have nx : X (x+1) y = (X x y+1)%a := by
        unfold X
        rw [Nat.mod_add_mod]
        congr 1; omega
      apply edge
      · intro he
        have ce := congrArg (· %a) he
        simp only [coln,nx] at ce
        exact cycle_ne (xr x y) (by decide : 0<1) (by omega) ce.symm
      · exact Or.inl ⟨by simp only [row], by simp only [coln,nx]⟩
    · intro x y
      have yd := Nat.mod_add_div y c
      by_cases hy : y%c+1<c
      · have yy : y+1 = (y%c+1)+c*(y/c) := by omega
        have rd : (y+1)/c = y/c := by rw [yy,Nat.add_mul_div_left _ _ hc,Nat.div_eq_of_lt hy, Nat.zero_add]
        have rm : (y+1)%c = y%c+1 := by rw [yy,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hy]
        apply edge
        · intro he
          have eq := congrArg (· /a) he
          simp only [row,rm] at eq
          omega
        · exact Or.inr (Or.inl ⟨by rwa [row], by simp only [row,rm], by simp [coln,X,rd]⟩)
      · have top : y%c+1=c := by have := yr y; omega
        have yy : y+1 = c*(y/c+1) := by rw [Nat.mul_add_one]; omega
        have rd : (y+1)/c=y/c+1 := by simp [yy,Nat.mul_div_cancel_left _ hc]
        have rm : (y+1)%c=0 := by simp [yy]
        have nx : X x (y+1) = (X x y + (a-b))%a := by
          unfold X
          rw [rd,Nat.add_one_mul,Nat.mod_add_mod, Nat.add_assoc]
        apply edge
        · intro he
          have eq := congrArg (· /a) he
          simp only [row,rm] at eq
          have nz := hbc (by omega)
          have ce := congrArg (· %a) he
          simp only [coln,nx] at ce
          exact cycle_ne (xr x y) (by omega : 0<a-b) (by omega) ce.symm
        · exact Or.inr (Or.inr ⟨by rwa [row],by rw [row,rm],by simp only [coln,nx]⟩)
    · intro x y
      have eq : X (x+a) y = X x y := by
        unfold X
        rw [show x+a+y/c*(a-b)=x+y/c*(a-b)+a by omega, Nat.add_mod_right]
      simp only [L,eq]
    · intro x y
      have eq : X (x+b) (y+c) = X x y := by
        unfold X
        rw [Nat.add_div_right y hc, Nat.add_one_mul]
        rw [show x+b+(y/c*(a-b)+(a-b)) = x+y/c*(a-b)+a by omega, Nat.add_mod_right]
      simp only [L,eq,Nat.add_mod_right]
  · rintro ⟨C,g⟩
    have modx (x y : ℕ) : C (x%a) y = C x y := by
      induction x using Nat.strong_induction_on with
      | ind x ih =>
        by_cases hx : x<a
        · rw [Nat.mod_eq_of_lt hx]
        · rw [Nat.mod_eq_sub_mod (by omega),ih (x-a) (by omega)]
          simpa [Nat.sub_add_cancel (by omega : a≤x)] using (g.per (x-a) y).symm
    let col := fun u => C (u%a) (u/a)
    have directed {u v : ℕ} (e : Edge a b c u v) : col u ≠ col v := by
      rcases e with ⟨q,r⟩ | ⟨_,q,r⟩ | ⟨t,q,r⟩
      · change C (u%a) (u/a) ≠ C (v%a) (v/a)
        rw [r,q,modx (u%a+1)]
        exact g.hor _ _
      · simpa only [col,q,r] using g.ver (u%a) (u/a)
      · have pt := g.twist (u%a+(a-b)) 0
        rw [Nat.zero_add,show u%a+(a-b)+b=u%a+a by omega, g.per] at pt
        have ver := g.ver (u%a) (u/a)
        rw [t,pt] at ver
        change C (u%a) (u/a) ≠ C (v%a) (v/a)
        rw [q,r,modx (u%a+(a-b))]
        exact ver
    refine ⟨col, fun u v hu hv hadj => ?_⟩
    rcases ((graph u v hu hv).1 hadj).2 with h | h
    · exact directed h
    · exact (directed h).symm

private def Fits (a b c : ℕ) (p q : ℤ) :=
  p % 3 = 0 ∧ q % 3 = 0 ∧ (p-(a:ℤ))%2=0 ∧ (q-((b:ℤ)+(c:ℤ)))%2=0 ∧
    |p| ≤ (a:ℤ) ∧ |(a:ℤ)*q-(b:ℤ)*p| ≤ (a:ℤ)*(c:ℤ)

private theorem winding {a b c : ℕ} {C : ℕ → ℕ → Fin 3} (g : Grid a b c C) :
    ∃ p q, Fits a b c p q := by
  let H := level C
  have hy (x y) : H x (y+1) = H x y + delta (C x y) (C x (y+1)) := level_y .. 
  have hx (x y) : H (x+1) y = H x y + delta (C x y) (C (x+1) y) := by
    induction y with
    | zero => simp [H,level,Finset.sum_range_succ,add_assoc]
    | succ y ih =>
      have e := curl _ _ _ _ (g.hor x y) (g.ver (x+1) y) (g.hor x (y+1)).symm (g.ver x y).symm
      rw [hy,hy,ih]
      omega
  have dataH (x y) :
      H x y % 3 = (C x y).val ∧ (H x y - H 0 0 - (x:ℤ) - (y:ℤ)) % 2 = 0 := by
    induction y with
    | zero =>
      induction x with
      | zero => simp [H,level]; have := (C 0 0).isLt; omega
      | succ x ih =>
        have e := delta_ok _ _ (g.hor x 0)
        rw [hx, Nat.cast_succ]
        omega
    | succ y ih =>
      have e := delta_ok _ _ (g.ver x y)
      rw [hy, Nat.cast_succ]
      omega
  have translate (u v : ℕ) (period : ∀ x y, C (x+u) (y+v) = C x y) (x y : ℕ) :
      H (x+u) (y+v) = H x y + (H u v-H 0 0) := by
    induction y with
    | zero =>
      induction x with
      | zero => simp
      | succ x ih =>
        rw [show x+1+u=x+u+1 by omega, hx, ih, hx, ← show x+1+u=x+u+1 by omega, period,period] <;> omega
    | succ y ih =>
      rw [show y+1+v=y+v+1 by omega, hy, ih, hy, ← show y+1+v=y+v+1 by omega, period,period] <;> omega
  let p := H a 0-H 0 0
  let q := H b c-H 0 0
  have iter (u v : ℕ) (period : ∀ x y, C (x+u) (y+v) = C x y) (k : ℕ) :
      H (k*u) (k*v) = H 0 0 + (k:ℤ)*(H u v-H 0 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,Nat.succ_mul,translate u v period,ih,Nat.cast_succ]
      ring
  have bound (F : ℕ → ℤ) (s : ∀ k, F (k+1)-F k = 1 ∨ F (k+1)-F k = -1) (k : ℕ) :
      |F k-F 0| ≤ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := abs_le.mp ih
      have := s k
      rw [abs_le,Nat.cast_succ]
      omega
  have h0 := dataH 0 0
  have h1 := dataH a 0
  have h2 := dataH b c
  have pc : C a 0 = C 0 0 := by simpa using g.per 0 0
  have qc : C b c = C 0 0 := by simpa using g.twist 0 0
  rw [pc] at h1
  rw [qc] at h2
  refine ⟨p,q,?_,?_,?_,?_,?_,?_⟩
  · dsimp [p]; omega
  · dsimp [q]; omega
  · dsimp [p]; omega
  · dsimp [q]; omega
  · apply bound (fun x => H x 0) _ a
    intro k
    simp only [hx,add_sub_cancel_left]
    exact (delta_ok _ _ (g.hor k 0)).2
  · have B := bound (fun y => H (a*b) y) (fun k => by
        simp only [hy,add_sub_cancel_left]; exact (delta_ok _ _ (g.ver (a*b) k)).2) (a*c)
    have it1 := iter a 0 (fun x y => by simpa using g.per x y) b
    have it2 := iter b c g.twist a
    simp only [Nat.mul_zero,Nat.mul_comm b a] at it1
    rw [it2,it1,Nat.cast_mul] at B
    dsimp [p,q]
    convert B using 2 <;> ring


private theorem realize {a b c : ℕ} (ha : 2≤a) (hc : 1≤c) (p q : ℤ) (fit : Fits a b c p q) :
    ∃ C, Grid a b c C := by
  obtain ⟨p3,q3,p2,q2,bp,bq⟩ := fit
  obtain ⟨pl,pr⟩ := abs_le.mp bp
  obtain ⟨ql,qr⟩ := abs_le.mp bq
  let D := 2*(a:ℤ)*(c:ℤ)
  let A := ((a:ℤ)-p)*(c:ℤ)
  let B := (a:ℤ)*(c:ℤ)-((a:ℤ)*q-(b:ℤ)*p)
  have ap : 0 < (a:ℤ) := by exact_mod_cast (show 0<a by omega)
  have cp : 0 < (c:ℤ) := by exact_mod_cast hc
  have dp : 0<D := by dsimp [D]; positivity
  have ar : 0≤A ∧ A≤D := by
    dsimp [A,D]
    constructor
    · exact mul_nonneg (by omega) cp.le
    · nlinarith [mul_nonneg (show 0≤(a:ℤ)+p by omega) cp.le]
  have br : 0≤B ∧ B≤D := by dsimp [B,D]; constructor <;> linarith
  let K := fun x y : ℤ => A*x+B*y
  let H := fun x y : ℤ => x+y-2*(K x y / D)
  let paint := fun z : ℤ => (⟨(z%3).toNat, by omega⟩ : Fin 3)
  let C := fun x y : ℕ => paint (H x y)
  have step (k t : ℤ) (ht : 0≤t ∧ t≤D) :
      (k+t)/D = k/D ∨ (k+t)/D = k/D+1 := by
    have lo := Int.ediv_le_ediv dp (show k≤k+t by omega)
    have hi := Int.ediv_le_ediv dp (show k+t≤k+1*D by omega)
    rw [Int.add_mul_ediv_right _ _ dp.ne'] at hi
    omega
  have sep {z w : ℤ} (hw : w=z+1 ∨ w=z-1) : paint z ≠ paint w := by
    intro eq
    have e := congrArg Fin.val eq
    change (z%3).toNat = (w%3).toNat at e
    omega
  have displace (x y u v t : ℤ) (ht : A*u+B*v=t*D) :
      H (x+u) (y+v) = H x y + (u+v-2*t) := by
    have eq : K (x+u) (y+v)=K x y+t*D := by unfold K; rw [← ht]; ring
    dsimp only [H]
    rw [eq,Int.add_mul_ediv_right _ _ dp.ne']
    ring
  let r := ((a:ℤ)-p)/2
  let s := ((b:ℤ)+(c:ℤ)-q)/2
  have er : 2*r=(a:ℤ)-p := by dsimp [r]; omega
  have es : 2*s=(b:ℤ)+(c:ℤ)-q := by dsimp [s]; omega
  have t1 : A*(a:ℤ)+B*0=r*D := by
    dsimp [A,D]
    linear_combination -(a:ℤ)*(c:ℤ)*er
  have t2 : A*(b:ℤ)+B*(c:ℤ)=s*D := by
    dsimp [A,B,D]
    linear_combination -(a:ℤ)*(c:ℤ)*es
  refine ⟨C,?_,?_,?_,?_⟩
  · intro x y
    apply sep
    change H ((x+1:ℕ):ℤ) y = H x y + 1 ∨ H ((x+1:ℕ):ℤ) y = H x y - 1
    rw [Nat.cast_succ]
    have eq : K ((x:ℤ)+1) y=K x y+A := by unfold K; ring
    simp only [H,eq]
    rcases step (K x y) A ar with h | h <;> omega
  · intro x y
    apply sep
    change H x ((y+1:ℕ):ℤ) = H x y + 1 ∨ H x ((y+1:ℕ):ℤ) = H x y - 1
    rw [Nat.cast_succ]
    have eq : K x ((y:ℤ)+1)=K x y+B := by unfold K; ring
    simp only [H,eq]
    rcases step (K x y) B br with h | h <;> omega
  · intro x y
    apply Fin.ext
    have ds := displace x y a 0 r t1
    simp only [add_zero] at ds
    change (H ((x+a:ℕ):ℤ) y % 3).toNat = (H x y % 3).toNat
    rw [Nat.cast_add,ds]
    omega
  · intro x y
    apply Fin.ext
    have ds := displace x y b c s t2
    change (H ((x+b:ℕ):ℤ) ((y+c:ℕ):ℤ) % 3).toNat = (H x y % 3).toNat
    rw [Nat.cast_add,Nat.cast_add,ds]
    omega


private theorem main : ∀ a b c m : ℕ, 2 ≤ a → 1 ≤ c → b < a → (c = 1 → b ≠ 0) →
  let E : ℕ → ℕ → Prop := fun u v =>
    (v / a = u / a ∧ v % a = (u % a + 1) % a) ∨
    (u / a + 1 < c ∧ v / a = u / a + 1 ∧ v % a = u % a) ∨
    (u / a + 1 = c ∧ v / a = 0 ∧ v % a = (u % a + (a - b)) % a)
  (∀ u v : ℕ, u < a * c → v < a * c →
    (PEqualNP.UniformTemplate.adj m u v = true ↔ u ≠ v ∧ (E u v ∨ E v u))) →
  (PEqualNP.UniformTemplate.threeCol (a * c) m = true ↔
    ∃ w1 w2 : ℤ, w1 % 3 = 0 ∧ w2 % 3 = 0 ∧
      (w1 - (a : ℤ)) % 2 = 0 ∧ (w2 - ((b : ℤ) + (c : ℤ))) % 2 = 0 ∧
      |w1| ≤ (a : ℤ) ∧ |(a : ℤ) * w2 - (b : ℤ) * w1| ≤ (a : ℤ) * (c : ℤ)) := by
  intro a b c m ha hc hb hbc
  dsimp only
  intro graph
  rw [quotient_model ha hc hb hbc graph]
  constructor
  · rintro ⟨C,g⟩
    exact winding g
  · rintro ⟨p,q,fit⟩
    exact realize ha hc p q fit

end PEqualNP.Outside.L_lib_25467

theorem PEqualNP.Outside.L_lib_25467 : ∀ a b c m : ℕ, 2 ≤ a → 1 ≤ c → b < a → (c = 1 → b ≠ 0) →
  let E : ℕ → ℕ → Prop := fun u v =>
    (v / a = u / a ∧ v % a = (u % a + 1) % a) ∨
    (u / a + 1 < c ∧ v / a = u / a + 1 ∧ v % a = u % a) ∨
    (u / a + 1 = c ∧ v / a = 0 ∧ v % a = (u % a + (a - b)) % a)
  (∀ u v : ℕ, u < a * c → v < a * c →
    (PEqualNP.UniformTemplate.adj m u v = true ↔ u ≠ v ∧ (E u v ∨ E v u))) →
  (PEqualNP.UniformTemplate.threeCol (a * c) m = true ↔
    ∃ w1 w2 : ℤ, w1 % 3 = 0 ∧ w2 % 3 = 0 ∧
      (w1 - (a : ℤ)) % 2 = 0 ∧ (w2 - ((b : ℤ) + (c : ℤ))) % 2 = 0 ∧
      |w1| ≤ (a : ℤ) ∧ |(a : ℤ) * w2 - (b : ℤ) * w1| ≤ (a : ℤ) * (c : ℤ)) := PEqualNP.Outside.L_lib_25467.main
