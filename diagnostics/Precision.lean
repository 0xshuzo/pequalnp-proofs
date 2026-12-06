import PEqualNP.Defs

namespace PEqualNP.Outside.Advice171443
noncomputable section
private theorem finiteGap (s : Finset ℝ) (l u : ℝ) (h : l<u) :
    ∃ a b : ℝ, l≤a ∧ a<b ∧ b≤u ∧ b-a=(u-l)/(4*(s.card+1)) ∧
      ∀ y∈s, ∀ x∈Set.Icc a b, (b-a)/2 ≤ |x-y| := by
  classical
  let m := s.card
  let δ := (u-l)/(8*((m:ℝ)+1))
  have dm : 0<((m:ℝ)+1) := by positivity
  have pos : 0<δ := div_pos (sub_pos.mpr h) (by positivity)
  have mass : δ*(8*((m:ℝ)+1))=u-l := by
    unfold δ; field_simp
  let center (j : Fin (m+1)) : ℝ := l + (8*(j.val:ℝ)+4)*δ
  have separated {i j : Fin (m+1)} (w : i<j) : center i + 8*δ ≤ center j := by
    have w' : ((i.val:ℝ)+1) ≤ (j.val:ℝ) := by exact_mod_cast (show i.val+1≤j.val from w)
    dsimp [center]; nlinarith [mul_nonneg (sub_nonneg.mpr w') pos.le]
  let close (y : ℝ) (j : Fin (m+1)) := |center j-y| < 3*δ
  have unique {y i j} (a : close y i) (b : close y j) : i=j := by
    unfold close at a b
    obtain ⟨a₁,a₂⟩ := abs_lt.mp a
    obtain ⟨b₁,b₂⟩ := abs_lt.mp b
    rcases lt_trichotomy i j with w|w|w
    · linarith [separated w]
    · exact w
    · linarith [separated w]
  let owner (y : ℝ) : Fin (m+1) := if h : ∃ j, close y j then h.choose else 0
  have own {y j} (q : close y j) : owner y=j := by
    have ex := Exists.intro j q
    simpa only [owner,dif_pos ex] using unique ex.choose_spec q
  obtain ⟨j,hj⟩ : ∃ j : Fin (m+1), j∉s.image owner := by
    by_contra! all
    have univ : s.image owner=Finset.univ := Finset.eq_univ_iff_forall.mpr all
    have c := Finset.card_image_le (s:=s) (f:=owner)
    rw [univ,Finset.card_univ,Fintype.card_fin] at c
    dsimp [m] at c; omega
  have far {y} (hy : y∈s) : 3*δ ≤ |center j-y| := by
    by_contra! q; exact hj (Finset.mem_image.mpr ⟨y,hy,own q⟩)
  have jbound : (j.val:ℝ)≤m := by exact_mod_cast (show j.val≤m by omega)
  have m₁ := mul_nonneg (sub_nonneg.mpr jbound) pos.le
  refine ⟨center j-δ,center j+δ,?_,by linarith,?_,?_,?_⟩
  · dsimp [center]; nlinarith [mul_nonneg (show (0:ℝ)≤j.val by positivity) pos.le]
  · dsimp [center]; nlinarith
  · dsimp [δ,m]; field_simp <;> ring
  · intro y hy x hx
    obtain ⟨lo,hi⟩ := hx
    rcases le_or_gt y (center j) with w|w
    · have b := far hy; rw [abs_of_nonneg (sub_nonneg.mpr w)] at b
      linarith [le_abs_self (x-y)]
    · have b := far hy; rw [abs_of_nonpos (sub_nonpos.mpr w.le)] at b
      linarith [neg_le_abs (x-y)]

private structure Interval where
  lo : ℝ
  hi : ℝ
  proper : lo<hi

private noncomputable def next (s : Finset ℝ) (I : Interval) : Interval :=
  let q := finiteGap s I.lo I.hi I.proper
  ⟨q.choose,q.choose_spec.choose,q.choose_spec.choose_spec.2.1⟩

private theorem nextSpec (s : Finset ℝ) (I : Interval) :
    I.lo≤(next s I).lo ∧ (next s I).hi≤I.hi ∧
    (next s I).hi-(next s I).lo=(I.hi-I.lo)/(4*(s.card+1)) ∧
    ∀ y∈s, ∀ x∈Set.Icc (next s I).lo (next s I).hi, ((next s I).hi-(next s I).lo)/2≤|x-y| := by
  have h := (finiteGap s I.lo I.hi I.proper).choose_spec.choose_spec
  exact ⟨h.1,h.2.2.1,h.2.2.2⟩

private noncomputable def stage (s : Nat → Finset ℝ) : Nat → Interval
  | 0 => ⟨1/4,3/4,by norm_num⟩
  | n+1 => next (s n) (stage s n)

theorem simultaneous (s : Nat → Finset ℝ) :
    ∃ a : ℝ, a∈Set.Icc (1/4:ℝ) (3/4) ∧ ∀ n, ∀ y∈s n,
      1/(4*∏ i∈Finset.range (n+1), (4*((s i).card+1):ℝ)) ≤ |a-y| := by
  let a := sSup (Set.range (fun i => (stage s i).lo))
  have up : Monotone (fun i => (stage s i).lo) := monotone_nat_of_le_succ fun i => (nextSpec (s i) (stage s i)).1
  have down : Antitone (fun i => (stage s i).hi) := antitone_nat_of_succ_le fun i => (nextSpec (s i) (stage s i)).2.1
  have cross (i j : Nat) : (stage s i).lo≤(stage s j).hi := by
    rcases le_total i j with h|h
    · exact (up h).trans (stage s j).proper.le
    · exact (stage s i).proper.le.trans (down h)
  have bounded : BddAbove (Set.range (fun i => (stage s i).lo)) := ⟨(stage s 0).hi,by rintro _ ⟨i,rfl⟩; exact cross i 0⟩
  have inside (j : Nat) : a∈Set.Icc (stage s j).lo (stage s j).hi :=
    ⟨le_csSup bounded ⟨j,rfl⟩,csSup_le (Set.range_nonempty _) (by rintro _ ⟨i,rfl⟩; exact cross i j)⟩
  have width (n : Nat) : (stage s n).hi-(stage s n).lo=1/(2*∏ i∈Finset.range n,(4*((s i).card+1):ℝ)) := by
    induction n with
    | zero => norm_num [stage]
    | succ n ih =>
      rw [show stage s (n+1)=next (s n) (stage s n) by rfl,Finset.prod_range_succ,(nextSpec (s n) (stage s n)).2.2.1,ih]
      simp only [div_eq_mul_inv,mul_inv_rev]; ring
  refine ⟨a,inside 0,?_⟩
  intro n y hy
  have bound := (nextSpec (s n) (stage s n)).2.2.2 y hy a (inside (n+1))
  change ((stage s (n+1)).hi-(stage s (n+1)).lo)/2 ≤ |a-y| at bound
  rw [width] at bound
  convert bound using 1 <;> simp only [div_eq_mul_inv,mul_inv_rev] <;> ring
end
end PEqualNP.Outside.Advice171443
namespace PEqualNP.Outside.Precision171443
noncomputable section
private def ar (n : Nat) := n*(n-1)/2
private def bad (A : (n : Nat) → (Fin (ar n) → Bool) → ℝ) (n : Nat) : Finset ℝ := by
  classical
  exact Finset.univ.image fun p : (Fin (ar n) → Bool) × Fin (n+2) => (p.2.val:ℝ)-A n p.1
private theorem sizeBad (A : (n : Nat) → (Fin (ar n) → Bool) → ℝ) (n : Nat) :
    (bad A n).card≤2^(ar n)*(n+2) := by
  classical
  unfold bad
  exact Finset.card_image_le.trans_eq (by simp)
private theorem selfPow (x : Nat) : x≤2^x := by
  induction x with
  | zero => decide
  | succ x ih => rw [pow_succ]; have : 0<2^x := by positivity; omega
private theorem cost (A : (n : Nat) → (Fin (ar n) → Bool) → ℝ) (n : Nat) :
    4*(∏ i∈Finset.range (n+1),4*((bad A i).card+1))≤2^((n+5)^3) := by
  have cell {i : Nat} (hi : i≤n) : 4*((bad A i).card+1)≤2^((n+4)^2) := by
    have lim := sizeBad A i
    have own : 1≤2^(ar i)*(i+2) := by positivity
    have exp : ar i≤n*n := (Nat.div_le_self _ _).trans (Nat.mul_le_mul hi ((Nat.sub_le i 1).trans hi))
    calc
      _ ≤ 8*(2^(ar i)*(i+2)) := by omega
      _ ≤ 8*(2^(ar i)*2^(i+2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (selfPow _))
      _ = 2^(3+ar i+(i+2)) := by rw [pow_add,pow_add]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)
  have prod : (∏ i∈Finset.range (n+1),4*((bad A i).card+1)) ≤ (2^((n+4)^2))^(n+1) := by
    calc
      _ ≤ ∏ _i∈Finset.range (n+1), 2^((n+4)^2) :=
        Finset.prod_le_prod' fun i hi => cell (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      _ = _ := by simp
  calc
    _ ≤ 4*(2^((n+4)^2))^(n+1) := Nat.mul_le_mul_left _ prod
    _ = 2^(2+(n+4)^2*(n+1)) := by rw [pow_add,pow_mul]; norm_num
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith [sq_nonneg n])
theorem stableGraphShift (A : (n : Nat) → (Fin (ar n) → Bool) → ℝ) (upper : ∀ n x, A n x≤n) :
    ∃ s : ℝ, s∈Set.Icc (1/4:ℝ) (3/4) ∧ ∀ n x (t : Nat), 1/(2:ℝ)^((n+5)^3) ≤ |s-(t-A n x)| := by
  classical
  obtain ⟨s,range,avoid⟩ := Advice171443.simultaneous (bad A)
  refine ⟨s,range,?_⟩
  intro n x t
  by_cases h : t<n+2
  · have m : ((t:ℝ)-A n x)∈bad A n := Finset.mem_image.mpr ⟨(x,⟨t,h⟩),Finset.mem_univ _,rfl⟩
    apply le_trans _ (avoid n _ m)
    apply one_div_le_one_div_of_le
    · positivity
    · exact_mod_cast cost A n
  · have u := upper n x
    have t' : (n:ℝ)+2≤t := by exact_mod_cast (Nat.le_of_not_lt h)
    have den : (4:ℝ)≤2^((n+5)^3) := by
      exact_mod_cast (show 2^2≤2^((n+5)^3) from Nat.pow_le_pow_right (by decide) (by nlinarith))
    have e := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) den
    have sr := range.2
    linarith [neg_le_abs (s-((t:ℝ)-A n x))]
end
end PEqualNP.Outside.Precision171443
