import Mathlib

namespace MatchingRectangleFloor.HammingTilt

/-- Integer-indexed Hamming-ball polynomial evaluated at one. -/
def volume (n z : ℕ) : ℚ := ∑ j ∈ Finset.range (z+1), (n.choose j : ℚ)

private theorem weighted (n z : ℕ) (hz : z ≤ n) :
    (4/5:ℚ)^z * volume n z ≤ (9/5:ℚ)^n := by
  let r : ℚ := 4/5
  change r^z * (∑ j ∈ Finset.range (z+1), (n.choose j : ℚ)) ≤ _
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ j ∈ Finset.range (z+1), r^j * (n.choose j : ℚ) := by
      apply Finset.sum_le_sum
      intro j hj
      have jz : j ≤ z := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have powle : r^z ≤ r^j := by
        have e : z=j+(z-j) := by omega
        conv_lhs => rw [e, pow_add]
        exact mul_le_of_le_one_right (by dsimp [r];positivity)
          (pow_le_one₀ (by norm_num [r]) (by norm_num [r]))
      exact mul_le_mul_of_nonneg_right powle (by positivity)
    _ ≤ ∑ j ∈ Finset.range (n+1), r^j * (n.choose j : ℚ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      intro j _ _
      dsimp [r]; positivity
    _ = (r+1)^n := by rw [add_pow]; simp
    _ = _ := by norm_num [r]

private theorem tilt (l z h : ℕ) (hz : 10*z ≤ 9*l) (hh : 80*h ≤ l) :
    (2:ℚ)^h * ((9/10:ℚ)^(2*l) * (5/4:ℚ)^z) ≤ 1 := by
  let q : ℚ := (9/10:ℚ)^(2*l) * (5/4:ℚ)^z
  have q80 : q^80 ≤ (1/2:ℚ)^l := by
    dsimp [q]
    rw [mul_pow, ← pow_mul, ← pow_mul]
    have hp := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 5/4) (by omega : z*80 ≤ 72*l)
    calc
      _ ≤ (9/10:ℚ)^(160*l) * (5/4:ℚ)^(72*l) := by
        rw [show 2*l*80=160*l by omega]
        exact mul_le_mul_of_nonneg_left hp (by positivity)
      _ = ((9/10:ℚ)^160 * (5/4:ℚ)^72)^l := by simp only [mul_pow, ← pow_mul]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by norm_num) _
  have main : ((2:ℚ)^h*q)^80 ≤ 1 := by
    rw [mul_pow, ← pow_mul]
    have p := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (by omega : h*80 ≤ l)
    calc
      _ ≤ (2:ℚ)^l * (1/2:ℚ)^l := mul_le_mul p q80 (by dsimp [q]; positivity) (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
  by_contra ht
  have gt : 1<(2:ℚ)^h*q := lt_of_not_ge ht
  have large := pow_le_pow_right₀ gt.le (by decide : 1 ≤ 80)
  rw [pow_one] at large
  linarith

/-- At most 2^(-floor(l/80)) of the whole cube lies in this ball. -/
theorem ball (l : ℕ) : (2:ℚ)^(l/80)*volume (2*l) (9*l/10) ≤ (2:ℚ)^(2*l) := by
  let z := 9*l/10
  have w := weighted (2*l) z (by dsimp [z];omega)
  have b := tilt l z (l/80) (by dsimp [z];omega) (by omega)
  have s : (2:ℚ)^(l/80) * ((9/5:ℚ)^(2*l) * (5/4:ℚ)^z) ≤ (2:ℚ)^(2*l) := by
    have e : (9/5:ℚ)^(2*l) = (9/10:ℚ)^(2*l) * (2:ℚ)^(2*l) := by
      rw [← mul_pow];norm_num
    rw [e]
    calc
      _ = ((2:ℚ)^(l/80)*((9/10:ℚ)^(2*l)*(5/4:ℚ)^z))*(2:ℚ)^(2*l) := by ring
      _ ≤ 1*(2:ℚ)^(2*l) := mul_le_mul_of_nonneg_right b (by positivity)
      _ = _ := one_mul _
  have v : volume (2*l) z ≤ (9/5:ℚ)^(2*l)*(5/4:ℚ)^z := by
    have e : (4/5:ℚ)^z*(5/4:ℚ)^z=1 := by rw [← mul_pow];norm_num
    calc
      _ = ((4/5:ℚ)^z*volume (2*l) z)*(5/4:ℚ)^z := by rw [mul_right_comm,e,one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right w (by positivity)
  exact (mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ (2:ℚ)^(l/80))).trans s

/-- Final passage from the finite counting inequality to the proposed constants. -/
theorem finish (m d t : ℕ) (bound : m ≤ 2^d) (leaves : t ≤ 3*2^d)
    (corrupt : 16 ≤ m → 2^(m/16/80) ≤ 180*t*(2*(m/16)+1)) : m ≤ 3400*d+13000 := by
  by_cases small : m<16
  · omega
  have hh := corrupt (by omega)
  have fac : 2*(m/16)+1 ≤ 2^d := (by omega : 2*(m/16)+1 ≤ m).trans bound
  have prod := Nat.mul_le_mul (Nat.mul_le_mul_left 180 leaves) fac
  have strict : 180*(3*2^d)*2^d < 2^(2*d+10) := by
    rw [pow_add, show 2*d=d+d by omega, pow_add]
    have p : 0 < (2:ℕ)^d*(2:ℕ)^d := by positivity
    norm_num
    nlinarith
  have hd : m/16/80 < 2*d+10 := by
    by_contra bad
    have h := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2*d+10 ≤ m/16/80)
    omega
  omega

end MatchingRectangleFloor.HammingTilt

namespace MatchingRectangleFloor.DifferenceSets
open Finset

def errors {I : Type} [Fintype I] (v w : I → Bool) : Finset I :=
  univ.filter (fun i => v i ≠ w i)

/-- Encoding a word by its mismatches from any fixed center is injective. -/
theorem errors_inj {I : Type} [Fintype I] (v : I → Bool) : Function.Injective (errors v) := by
  intro a b eq
  funext i
  have same : (v i ≠ a i) ↔ (v i ≠ b i) := by
    have e : i∈errors v a ↔ i∈errors v b := by rw [eq]
    simpa [errors] using e
  cases h : v i <;> cases x : a i <;> cases y : b i <;> simp_all

/-- Finite ball counting as an injection into the union of the powerset layers. -/
theorem ball_size {I : Type} [Fintype I] [DecidableEq I]
    (s : Finset (I → Bool)) (v : I → Bool) (z : ℕ) :
    (s.filter (fun w => (errors v w).card ≤ z)).card ≤
      ∑ j ∈ range (z+1), (Fintype.card I).choose j := by
  classical
  let S := s.filter (fun w => (errors v w).card ≤ z)
  let U := (range (z+1)).biUnion (fun j => (univ : Finset I).powersetCard j)
  have sub : S.image (errors v) ⊆ U := by
    intro D h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    have sz : (errors v w).card≤z := (mem_filter.mp hw).2
    exact mem_biUnion.mpr ⟨_,mem_range.mpr (by omega : (errors v w).card<z+1),
      mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  have eq : (S.image (errors v)).card=S.card := card_image_of_injective S (errors_inj v)
  change S.card ≤ _
  calc
    _ = _ := eq.symm
    _ ≤ U.card := card_le_card sub
    _ ≤ ∑ j ∈ range (z+1), ((univ : Finset I).powersetCard j).card := card_biUnion_le
    _ = _ := by simp

/-- Central layer mass needed for turning full-cube tails into slice densities. -/
theorem central (l : ℕ) : 2^(2*l) ≤ (2*l+1)*(2*l).choose l := by
  rw [← Nat.sum_range_choose]
  calc
    _ ≤ ∑ _j ∈ range (2*l+1), (2*l).choose l := by
      apply sum_le_sum
      intro j _
      simpa only [show 2*l/2=l by omega] using Nat.choose_le_middle j (2*l)
    _ = _ := by simp

end MatchingRectangleFloor.DifferenceSets

namespace MatchingRectangleFloor.MajorityPool
open Finset

variable {X I : Type} [Fintype I] [DecidableEq I]

def ones (s : Finset X) (read : X → I → Bool) (i : I) :=
  ∑ x ∈ s, if read x i then 1 else 0

def zeros (s : Finset X) (read : X → I → Bool) (i : I) :=
  ∑ x ∈ s, if read x i then 0 else 1

def center (s : Finset X) (read : X → I → Bool) (i : I) :=
  decide (zeros s read i ≤ ones s read i)

def distance (a b : I → Bool) : Nat := ∑ i, if a i = b i then 0 else 1

/-- The majority-word average distance is the exact sum of minority counts. -/
theorem total_distance (s : Finset X) (read : X → I → Bool) :
    ∑ x ∈ s, distance (read x) (center s read) = ∑ i, min (ones s read i) (zeros s read i) := by
  unfold distance
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases h : zeros s read i ≤ ones s read i
  · rw [min_eq_right h]
    unfold zeros
    apply sum_congr rfl
    intro x _
    cases e : read x i <;> simp [center,h,e]
  · rw [min_eq_left (le_of_not_ge h)]
    unfold ones
    apply sum_congr rfl
    intro x _
    cases e : read x i <;> simp [center,h,e]

theorem weight_sum {l : Nat} (s : Finset X) (read : X → I → Bool)
    (wt : ∀ x∈s, (∑ i, if read x i then 1 else 0) = l) :
    ∑ i, ones s read i = l*s.card := by
  unfold ones
  rw [sum_comm]
  calc
    _ = ∑ _x ∈ s, l := sum_congr rfl wt
    _ = _ := by simp [Nat.mul_comm]

/-- In a uniform family of fixed-weight words, large average positive
coordinate bias forces concentration in a ball around the majority word. -/
theorem bias_or_ball {l : Nat} (hl : 0<l) (s : Finset X) (read : X → I → Bool)
    (wt : ∀ x∈s, (∑ i, if read x i then 1 else 0) = l) :
    5*(∑ i, (ones s read i - zeros s read i)) ≤ l*s.card ∨
    s.card ≤ 9*(s.filter (fun x => 10*distance (read x) (center s read) ≤ 9*l)).card := by
  classical
  let D := fun x => distance (read x) (center s read)
  let L := s.filter (fun x => 10*D x ≤ 9*l)
  let H := s.filter (fun x => ¬10*D x ≤ 9*l)
  have split : L.card+H.card=s.card := by
    exact card_filter_add_card_filter_not _
  have balance : (∑ i, (ones s read i - zeros s read i)) + (∑ x ∈ s, D x) = l*s.card := by
    rw [show (∑ x ∈ s, D x) = ∑ i, min (ones s read i) (zeros s read i) from total_distance s read,
        ← sum_add_distrib, ← weight_sum s read wt]
    apply sum_congr rfl
    intro i _
    omega
  by_cases good : 5*(∑ i, (ones s read i - zeros s read i)) ≤ l*s.card
  · exact Or.inl good
  right
  have low : 5*(∑ x ∈ s, D x) < 4*(l*s.card) := by omega
  have cost : 9*l*H.card ≤ 10*(∑ x ∈ s, D x) := by
    calc
      _ = ∑ _x ∈ H, 9*l := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ H, 10*D x := by
        apply sum_le_sum
        intro x hx
        exact Nat.le_of_lt (lt_of_not_ge (mem_filter.mp hx).2)
      _ ≤ ∑ x ∈ s, 10*D x := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros;omega)
      _ = _ := by rw [mul_sum]
  have hh : 9*H.card < 8*s.card := by
    by_contra reverse
    have big := Nat.mul_le_mul_left l (by omega : 8*s.card ≤ 9*H.card)
    nlinarith
  change s.card ≤ 9*L.card
  omega

end MatchingRectangleFloor.MajorityPool

namespace MatchingRectangleFloor.SliceDensity
open Finset

private theorem positive_count (a b : ℕ) (H : ℚ) (hh : 0 < H) :
    max ((a : ℚ)/H - (b : ℚ)/H) 0 = ((a-b : ℕ) : ℚ)/H := by
  rw [← sub_div]
  by_cases small : a ≤ b
  · rw [Nat.sub_eq_zero_of_le small,Nat.cast_zero,zero_div,max_eq_right]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast small)) hh.le
  · have le : b ≤ a := by omega
    rw [Nat.cast_sub le,max_eq_left]
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast le)) hh.le

/-- Average positive difference of local one/zero densities is the exact sum
of the positive count differences, divided by the slice normalization. -/
theorem conditional_mean {I : Type} [Fintype I] (a b : I → ℕ) (l C : ℚ)
    (hl : 0 < l) (hc : 0 < C) :
    (∑ i, max ((a i : ℚ)/(C/2) - (b i : ℚ)/(C/2)) 0)/(2*l) =
      ((∑ i, (a i-b i : ℕ) : ℕ):ℚ)/(l*C) := by
  simp_rw [positive_count _ _ (C/2) (by linarith)]
  rw [← sum_div,Nat.cast_sum]
  field_simp
  <;> ring

/-- Combining the actual fixed-weight majority dichotomy with the ball and
central-layer estimates bounds a single directional loss in rational units.
N is 2^(l/80), C the central layer size, and B the ball volume. -/
theorem local_loss (l C N B s z : ℕ) (hl : 0 < l) (hc : 0 < C) (hn : 0 < N)
    (all : z ≤ l*s) (shape : 5*z ≤ l*s ∨ s ≤ 9*B)
    (tail : N*B ≤ C*(2*l+1)) :
    (z:ℚ)/((l:ℚ)*C) ≤ (s:ℚ)/C/5 + 9*(2*(l:ℚ)+1)/N := by
  have lp : 0 < (l:ℚ) := by exact_mod_cast hl
  have cp : 0 < (C:ℚ) := by exact_mod_cast hc
  have np : 0 < (N:ℚ) := by exact_mod_cast hn
  rcases shape with small|few
  · have good : (z:ℚ)/((l:ℚ)*C) ≤ (s:ℚ)/C/5 := by
      apply (div_le_iff₀ (mul_pos lp cp)).mpr
      field_simp [cp.ne']
      have g : 5*(z:ℚ) ≤ (l:ℚ)*s := by exact_mod_cast small
      nlinarith
    exact good.trans (le_add_of_nonneg_right (by positivity))
  · have le : (z:ℚ)/((l:ℚ)*C) ≤ (s:ℚ)/C := by
      apply (div_le_div_iff₀ (mul_pos lp cp) cp).mpr
      have g : (z:ℚ) ≤ (l:ℚ)*s := by exact_mod_cast all
      nlinarith [mul_le_mul_of_nonneg_right g cp.le]
    have left := Nat.mul_le_mul_right N few
    have right := Nat.mul_le_mul_left 9 tail
    have bound : s*N ≤ (9*(2*l+1))*C := by
      calc
        s*N ≤ (9*B)*N := left
        _ = 9*(N*B) := by ring
        _ ≤ 9*(C*(2*l+1)) := right
        _ = _ := by ring
    have rare : (s:ℚ)/C ≤ 9*(2*(l:ℚ)+1)/N := by
      apply (div_le_div_iff₀ cp np).mpr
      exact_mod_cast bound
    exact le.trans (rare.trans (le_add_of_nonneg_left (by positivity)))

end MatchingRectangleFloor.SliceDensity

namespace MatchingRectangleFloor.LocalKernelGeneric
open Finset MajorityPool DifferenceSets

private theorem distance_card {I : Type} [Fintype I] [DecidableEq I] (v w : I → Bool) :
    (errors v w).card = distance w v := by
  unfold errors distance
  rw [card_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : v i = w i <;> simp [h,eq_comm]

/-- Every actual fixed-weight family on 2l coordinates has uniformly bounded
average positive conditional density loss when a coordinate is distinguished. -/
theorem local_kernel (I : Type) [Fintype I] [DecidableEq I] (l : ℕ) (hl : 0 < l) (sz : Fintype.card I=2*l) (s : Finset (I → Bool))
    (wt : ∀ w∈s, (∑ i, if w i then 1 else 0) = l) :
    let C : ℚ := (2*l).choose l
    (∑ i, max ((ones s id i:ℚ)/(C/2) - (zeros s id i:ℚ)/(C/2)) 0)/(2*l) ≤
      (s.card:ℚ)/C/5 + 9*(2*(l:ℚ)+1)/(2:ℚ)^(l/80) := by
  classical
  let C := (2*l).choose l
  let B : ℕ := ∑ j ∈ range (9*l/10+1), (2*l).choose j
  have hc : 0 < C := Nat.choose_pos (by omega)
  let A := ones s id
  let Z := zeros s id
  let d := ∑ i, (A i - Z i)
  have sw : ∑ i, A i = l*s.card := weight_sum s id wt
  have all : d ≤ l*s.card := by
    rw [← sw]
    exact sum_le_sum (fun i _ => Nat.sub_le _ _)
  have shape : 5*d ≤ l*s.card ∨ s.card ≤ 9*B := by
    rcases bias_or_ball hl s id wt with low|high
    · exact Or.inl low
    · right
      let v := center s id
      have sub : s.filter (fun w => 10*distance w v ≤ 9*l) ⊆
          s.filter (fun w => (errors v w).card ≤ 9*l/10) := by
        intro w h
        obtain ⟨hw,hz⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨hw,by rw [distance_card]; omega⟩
      have ball := ball_size s v (9*l/10)
      simp only [sz] at ball
      exact high.trans (Nat.mul_le_mul_left 9 ((card_le_card sub).trans ball))
  have tail : 2^(l/80)*B ≤ C*(2*l+1) := by
    have q : (2:ℚ)^(l/80)*(B:ℚ) ≤ (2:ℚ)^(2*l) := by
      simpa [B,HammingTilt.volume] using HammingTilt.ball l
    have n : (2:ℕ)^(l/80)*B ≤ 2^(2*l) := by exact_mod_cast q
    exact n.trans (by simpa [C,Nat.mul_comm] using central l)
  have sl := SliceDensity.local_loss l C (2^(l/80)) B s.card d hl hc (by positivity) all shape tail
  dsimp only
  rw [SliceDensity.conditional_mean _ _ (l:ℚ) (C:ℚ) (by exact_mod_cast hl) (by exact_mod_cast hc)]
  simpa [d,A,Z,C] using sl

end MatchingRectangleFloor.LocalKernelGeneric

namespace MatchingRectangleFloor.GeneralSlice
open Finset MajorityPool

/-- On the full middle layer exactly half the sets contain the specified
point. This justifies using C/2 as the denominator of each conditional law. -/
theorem equal_halves (I : Type) [Fintype I] [DecidableEq I] (l : ℕ) (ncard : Fintype.card I=2*l) (i : I) :
    let T := (univ : Finset (I)).powersetCard l
    2*(T.filter (fun a => i∈a)).card = (2*l).choose l ∧
    2*(T.filter (fun a => i∉a)).card = (2*l).choose l := by
  classical
  let T := (univ : Finset (I)).powersetCard l
  let A := T.filter (fun a => i∈a)
  let B := T.filter (fun a => i∉a)
  have size (a : Finset (I)) (ha : a∈T) : a.card = l := (mem_powersetCard.mp ha).2
  have swap (a : Finset (I)) (ha : a∈T) : aᶜ∈T := by
    apply mem_powersetCard.mpr
    refine ⟨subset_univ _,?_⟩
    rw [card_compl,size a ha,ncard]; omega
  have image : A.image (fun a => aᶜ) = B := by
    ext a
    constructor
    · intro h
      obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      obtain ⟨bt,bi⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨swap b bt,by simpa using bi⟩
    · intro h
      obtain ⟨at₁,ai⟩ := mem_filter.mp h
      exact mem_image.mpr ⟨aᶜ,mem_filter.mpr ⟨swap a at₁,by simpa using ai⟩,compl_compl a⟩
  have eq : A.card=B.card := by
    rw [← image,card_image_of_injective]
    intro a b h
    simpa using congrArg (fun a : Finset (I) => aᶜ) h
  have part : A.card+B.card=T.card := card_filter_add_card_filter_not _
  have cnt : T.card=(2*l).choose l := by simp [T,ncard]
  change 2*A.card = _ ∧ 2*B.card = _
  omega

def word {I : Type} [DecidableEq I] (s : Finset I) : I → Bool := fun i => decide (i∈s)
theorem word_injective {I : Type} [DecidableEq I] : Function.Injective (word (I:=I)) := by
  intro a b h
  ext i
  have eq := congrFun h i
  simpa [word] using eq

theorem word_weight {I : Type} [Fintype I] [DecidableEq I] (s : Finset I) :
    (∑ i, if word s i then 1 else 0) = s.card := by
  classical
  have e : (univ.filter (fun i => i∈s)) = s := by ext i; simp
  calc
    _ = (univ.filter (fun i => i∈s)).card := by rw [card_filter]; simp [word]
    _ = _ := congrArg Finset.card e

theorem counts {I : Type} [Fintype I] [DecidableEq I] (s : Finset (Finset I)) (i : I) :
    ones (s.image word) id i = (s.filter (fun t => i∈t)).card ∧
    zeros (s.image word) id i = (s.filter (fun t => i∉t)).card := by
  classical
  constructor <;> simp only [ones,zeros] <;> rw [sum_image] <;> try exact word_injective.injOn
  · rw [card_filter]
    apply sum_congr rfl
    intro t _
    by_cases h : i∈t <;> simp [id,word,h]
  · rw [card_filter]
    apply sum_congr rfl
    intro t _
    by_cases h : i∈t <;> simp [id,word,h]

/-- Directional corruption loss stated directly with counts of actual
subsets. No bias, distance, or finite-family concentration hypotheses. -/
theorem subset_loss (I : Type) [Fintype I] [DecidableEq I] (l : ℕ) (hl : 0 < l) (ncard : Fintype.card I=2*l) (s : Finset (Finset (I)))
    (wt : ∀ a∈s,a.card=l) :
    let C : ℚ := (2*l).choose l
    (∑ i, max (((s.filter (fun t => i∈t)).card:ℚ)/(C/2) -
      ((s.filter (fun t => i∉t)).card:ℚ)/(C/2)) 0)/(2*l) ≤
      (s.card:ℚ)/C/5 + 9*(2*(l:ℚ)+1)/(2:ℚ)^(l/80) := by
  classical
  have h := LocalKernelGeneric.local_kernel I l hl ncard (s.image word) (by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    exact (word_weight a).trans (wt a ha))
  simpa only [(fun i => (counts s i).1), (fun i => (counts s i).2), card_image_of_injective s word_injective] using h

end MatchingRectangleFloor.GeneralSlice

namespace MatchingRectangleFloor.GeneralSlice
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

theorem sum_absent (l : ℕ) (sz : Fintype.card I=2*l)
    (s : Finset (Finset I)) (wt : ∀ a∈s,a.card=l) :
    (∑ i, (s.filter (fun a => i∉a)).card) = l*s.card := by
  classical
  calc
    _ = ∑ a∈s, ∑ i, if i∉a then 1 else 0 := by simp only [card_filter]; rw [sum_comm]
    _ = ∑ _a∈s,l := by
      apply sum_congr rfl
      intro a ha
      have eq : univ.filter (fun i => i∉a)=aᶜ := by ext i; simp
      have sz' := congrArg card eq
      rw [card_filter,card_compl,sz,wt a ha] at sz'
      omega
    _ = _ := by simp [Nat.mul_comm]

/-- Row error as an unnormalized sum indexed by the removed point.
The comparison is against the actual row-zero densities on those same
distinguished-point rotations, in the form required by Conditioning. -/
theorem directional (l : ℕ) (hl : 0<l) (sz : Fintype.card I=2*l)
    (s : Finset (Finset I)) (wt : ∀ a∈s,a.card=l) :
    let C : ℚ := (2*l).choose l
    let pos := fun i : I => ((s.filter (fun a => i∈a)).card:ℚ)/(C/2)
    let neg := fun i : I => ((s.filter (fun a => i∉a)).card:ℚ)/(C/2)
    (∑ i, max (pos i-neg i) 0) ≤ (∑ i,neg i)/5+
      (Fintype.card I:ℚ)*(9*(2*(l:ℚ)+1)/(2:ℚ)^(l/80)) := by
  let C : ℚ := (2*l).choose l
  have cp : 0<C := by dsimp [C]; exact_mod_cast (Nat.choose_pos (by omega : l ≤ 2*l))
  have lp : 0<(l:ℚ) := by exact_mod_cast hl
  have half : (∑ i,((s.filter (fun a => i∉a)).card:ℚ)/(C/2)) =
      (s.card:ℚ)/C*(2*l) := by
    rw [← sum_div,← Nat.cast_sum,sum_absent l sz s wt]
    push_cast
    field_simp
    <;> ring
  have z := subset_loss I l hl sz s wt
  have m := (div_le_iff₀ (by positivity : 0<2*(l:ℚ))).mp z
  dsimp only
  rw [sz,Nat.cast_mul,Nat.cast_ofNat]
  change _ ≤ (∑ i,((s.filter (fun a => i∉a)).card:ℚ)/(C/2))/5+_
  rw [half]
  change _ ≤ (s.card/C/5+_)*(2*(l:ℚ)) at m
  linarith

end MatchingRectangleFloor.GeneralSlice

namespace MatchingRectangleFloor.PointedLayer
open Finset
variable {J : Type} [Fintype J] [DecidableEq J]

def embed : J ↪ Option J := ⟨some,Option.some_injective J⟩
def choose (a : Finset J) (v : Bool) : Finset (Option J) :=
  if v then insert none (aᶜ.map embed) else a.map embed

theorem member (a : Finset J) (v : Bool) (j : J) :
    some j ∈ choose a v ↔ if v then j∉a else j∈a := by
  cases v <;> simp [choose,embed,mem_map]

theorem root (a : Finset J) (v : Bool) : none ∈ choose a v ↔ v = true := by
  cases v <;> simp [choose,embed,mem_map]

theorem injective (v : Bool) : Function.Injective (fun a : Finset J => choose a v) := by
  intro a b h
  change choose a v=choose b v at h
  ext j
  have eq : some j∈choose a v ↔ some j∈choose b v := by rw [h]
  rw [member,member] at eq
  cases v <;> by_cases k : j∈a <;> by_cases t : j∈b <;> simp_all

theorem point_forget (Q : Finset (Option J)) :
    ((univ.filter (fun j => some j∈Q)).map embed) = Q.erase none := by
  ext u
  cases u <;> simp [embed,mem_map]

theorem image_layer (l : ℕ) (hj : Fintype.card J+1=2*l) (v : Bool) :
    ((univ : Finset J).powersetCard l).image (fun a => choose a v) =
      ((univ : Finset (Option J)).powersetCard l).filter (fun Q => decide (none∈Q)=v) := by
  classical
  ext Q
  constructor
  · intro hit
    obtain ⟨a,hal,rfl⟩ := mem_image.mp hit
    have ha := (mem_powersetCard.mp hal).2
    have n : none∉aᶜ.map embed := by simp [embed,mem_map]
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩
    · cases v <;> simp [choose,n,card_compl,ha] <;> omega
    · cases v <;> simp [root]
  · intro hit
    obtain ⟨ht,hv⟩ := mem_filter.mp hit
    have sz := (mem_powersetCard.mp ht).2
    let a := univ.filter (fun j => some j∈Q)
    have em : a.map embed=Q.erase none := point_forget Q
    have cnt : a.card=(Q.erase none).card := (card_map _).symm.trans (congrArg card em)
    cases v with
    | false =>
      have hn : none∉Q := by simpa using hv
      have eq : a.map embed=Q := em.trans (erase_eq_of_notMem hn)
      exact mem_image.mpr ⟨a,mem_powersetCard.mpr ⟨subset_univ _, by simpa [hn,sz] using cnt⟩,eq⟩
    | true =>
      have hn : none∈Q := by simpa using hv
      have size : (aᶜ).card=l := by
        rw [card_erase_of_mem hn,sz] at cnt
        rw [card_compl]
        omega
      refine mem_image.mpr ⟨aᶜ,mem_powersetCard.mpr ⟨subset_univ _,size⟩,?_⟩
      simp [choose,em,hn]

/-- Every local density numerator is a count of the actual conditional
slice. There is one preimage per choice; no multiplicities are dropped. -/
theorem conditional_count (l : ℕ) (hj : Fintype.card J+1=2*l) (v : Bool)
    (test : Finset (Option J) → Bool) :
    (((univ : Finset J).powersetCard l).filter (fun a => test (choose a v)=true)).card =
    ((((univ : Finset (Option J)).powersetCard l).filter (fun Q => decide (none∈Q)=v)).filter
      (fun Q => test Q=true)).card := by
  rw [← image_layer l hj v]
  let S := (univ : Finset J).powersetCard l
  let L := S.filter (fun a => test (choose a v)=true)
  have eq : L.image (fun a => choose a v) = (S.image (fun a => choose a v)).filter (fun Q => test Q=true) := by
    ext Q
    simp [L,mem_image]
    aesop
  exact (card_image_of_injective L (injective v)).symm.trans (congrArg card eq)

end MatchingRectangleFloor.PointedLayer

namespace MatchingRectangleFloor.PoolCoordinates
open Finset
variable {J : Type} [Fintype J] [DecidableEq J]

/-- On one pool, switching the distinguished coordinate sends the conditional
layer bijectively to the layer with the new distinguished bit. -/
theorem move_layer {I : Type} [Fintype I] [DecidableEq I] (e : Equiv.Perm I)
    (l : ℕ) (i : I) (v : Bool) :
    (((univ : Finset I).powersetCard l).filter (fun a => decide (i∈a)=v)).image
      (fun a => a.map e.toEmbedding) =
    ((univ : Finset I).powersetCard l).filter (fun b => decide (e i∈b)=v) := by
  classical
  ext b
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    obtain ⟨at₁,ai⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩
    · simpa only [card_map] using (mem_powersetCard.mp at₁).2
    · simpa using ai
  · intro h
    obtain ⟨ht,hi⟩ := mem_filter.mp h
    let a := b.map e.symm.toEmbedding
    have restore : a.map e.toEmbedding=b := by ext z; simp [a,mem_map]
    refine mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩,restore⟩
    · simpa [a] using (mem_powersetCard.mp ht).2
    · rw [← restore] at hi
      simpa using hi

theorem image_filter_count {A B : Type} [DecidableEq B]
    (s : Finset A) (f : A → B) (hf : Function.Injective f) (test : B → Bool) :
    (s.filter (fun a => test (f a)=true)).card =
    ((s.image f).filter (fun b => test b=true)).card := by
  classical
  let S := s.filter (fun a => test (f a)=true)
  have both : S.image f=(s.image f).filter (fun b => test b=true) := by
    ext b
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      obtain ⟨k,t⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_image.mpr ⟨a,k,rfl⟩,t⟩
    · intro h
      obtain ⟨m,t⟩ := mem_filter.mp h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp m
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,t⟩,rfl⟩
  exact (card_image_of_injective S hf).symm.trans (congrArg card both)

/-- Combine the pointed-layer parametrization with the actual rotation. For
each distinguished j the numerator is literally the # members of the fixed
physical family whose j-th bit equals v. -/
theorem physical_numerator (l : ℕ) (hj : Fintype.card J+1=2*l)
    (test : Finset (Option J) → Bool) (j : Option J) (v : Bool) :
    let e := Equiv.swap none j
    (((univ : Finset J).powersetCard l).filter (fun a =>
      test ((PointedLayer.choose a v).map e.toEmbedding) = true)).card =
    ((((univ : Finset (Option J)).powersetCard l).filter (fun a => test a=true)).filter
      (fun a => decide (j∈a)=v)).card := by
  classical
  let e := Equiv.swap none j
  let L := ((univ : Finset (Option J)).powersetCard l).filter (fun a => decide (none∈a)=v)
  have first := PointedLayer.conditional_count l hj v (fun a => test (a.map e.toEmbedding))
  have hinj : Function.Injective (fun a : Finset (Option J) => a.map e.toEmbedding) := by
    intro a b h
    change a.map e.toEmbedding = b.map e.toEmbedding at h
    ext z
    have iff : e z ∈ a.map e.toEmbedding ↔ e z ∈ b.map e.toEmbedding := by rw [h]
    simpa using iff
  have next := image_filter_count L (fun a => a.map e.toEmbedding) hinj test
  have mov := move_layer e l none v
  rw [Equiv.swap_apply_left] at mov
  calc
    _ = _ := first
    _ = _ := next
    _ = _ := by
      change ((L.image (fun a => a.map e.toEmbedding)).filter _).card = _
      rw [show L.image (fun a => a.map e.toEmbedding) = _ from mov]
      congr 1
      ext a
      simp only [mem_filter]
      tauto

end MatchingRectangleFloor.PoolCoordinates

namespace MatchingRectangleFloor.PoolLift
open Finset
variable {I V : Type} [DecidableEq I] [DecidableEq V]

theorem swap_emb (e : I ↪ V) (a b z : I) :
    Equiv.swap (e a) (e b) (e z) = e (Equiv.swap a b z) := by
  by_cases za : z=a
  · subst z; simp
  by_cases zb : z=b
  · subst z; simp
  have ea : e z ≠ e a := fun h => za (e.injective h)
  have eb : e z ≠ e b := fun h => zb (e.injective h)
  rw [Equiv.swap_apply_of_ne_of_ne ea eb,Equiv.swap_apply_of_ne_of_ne za zb]

theorem lift_mem (e : I ↪ V) (a b : I) (z : V) (Q : Finset I) :
    Equiv.swap (e a) (e b) z ∈ Q.map e ↔
      z ∈ (Q.map (Equiv.swap a b).toEmbedding).map e := by
  constructor
  · intro h
    obtain ⟨i,hi,eq⟩ := mem_map.mp h
    refine mem_map.mpr ⟨Equiv.swap a b i, mem_map.mpr ⟨i,hi,rfl⟩,?_⟩
    rw [← swap_emb,eq]
    simp
  · intro h
    obtain ⟨t,ht,eq⟩ := mem_map.mp h
    obtain ⟨i,hi,et⟩ := mem_map.mp ht
    subst t; subst z
    exact mem_map.mpr ⟨i,hi,by simp [swap_emb]⟩

variable {J : Type} [Fintype J] [DecidableEq J]

/-- Rotate only the local physical pool; after rotation its full-board
predicate is the same predicate on the appropriately permuted local set. -/
theorem predicate (e : Option J ↪ V) (U : (V → Bool) → Bool) (p : Equiv.Perm V)
    (Q : Finset (Option J)) (j : Option J) :
    U (fun z => decide (((p.trans (Equiv.swap (e none) (e j))) z)∈Q.map e)) =
      U (fun z => decide (p z∈(Q.map (Equiv.swap none j).toEmbedding).map e)) := by
  congr 1
  funext z
  change decide (Equiv.swap (e none) (e j) (p z) ∈ Q.map e) = _
  simp only [lift_mem]

/-- The numerator seen by the rotated public seed for a party with a
fixed bit-family U, before any division or averaging. -/
theorem physical_count (l : ℕ) (hj : Fintype.card J+1=2*l) (e : Option J ↪ V)
    (U : (V → Bool) → Bool) (p : Equiv.Perm V) (j : Option J) (v : Bool) :
    let rot := p.trans (Equiv.swap (e none) (e j))
    let S := (univ : Finset J).powersetCard l
    let T := ((univ : Finset (Option J)).powersetCard l).filter (fun Q =>
      U (fun z => decide (p z∈Q.map e))=true)
    (S.filter (fun a => U (fun z => decide (rot z∈(PointedLayer.choose a v).map e))=true)).card =
      (T.filter (fun Q => decide (j∈Q)=v)).card := by
  dsimp only
  simp_rw [predicate]
  exact PoolCoordinates.physical_numerator l hj (fun Q => U (fun z => decide (p z∈Q.map e))) j v

end MatchingRectangleFloor.PoolLift

namespace MatchingRectangleFloor.Conditioning
open Finset

/-- An orbit averaging operation preserves a finite uniform total. Rotations
may vary freely with the averaging index, e.g. swap that coordinate with
the distinguished point inside a fixed local pool. -/
theorem reshuffle {S J : Type} [Fintype S] [Fintype J] (rot : J → Equiv.Perm S)
    (f : S → ℚ) : (∑ s, ∑ j, f (rot j s)) = (Fintype.card J : ℚ)*(∑ s, f s) := by
  rw [sum_comm]
  simp only [Equiv.sum_comp, sum_const, card_univ,nsmul_eq_mul]

/-- Lift the per-pool directional Hamming bound to a rectangle bias bound
by a finite Fubini argument. Y and its column weight q stay fixed under
the choices of a distinguished index. -/
theorem weighted_loss {S J : Type} [Fintype S] [Fintype J] [Nonempty J]
    (rot : J → Equiv.Perm S) (p loss q : S → ℚ) (δ : ℚ)
    (qbounds : ∀ s, 0 ≤ q s ∧ q s ≤ 1) (δnonneg : 0 ≤ δ)
    (pres : ∀ j s, q (rot j s) = q s)
    (localBound : ∀ s, (∑ j, loss (rot j s)) ≤
      (∑ j, p (rot j s))/5 + Fintype.card J*δ) :
    (∑ s, loss s*q s) ≤ (∑ s,p s*q s)/5 + Fintype.card S*δ := by
  let c : ℚ := Fintype.card J
  have hc : 0 < c := by dsimp [c]; exact_mod_cast Fintype.card_pos
  have pt (s : S) : (∑ j, loss (rot j s)*q (rot j s)) ≤
      (∑ j, p (rot j s)*q (rot j s))/5 + c*δ := by
    simp only [pres,← sum_mul]
    have hb := mul_le_mul_of_nonneg_right (localBound s) (qbounds s).1
    have hu := mul_le_mul_of_nonneg_left (qbounds s).2 (mul_nonneg hc.le δnonneg)
    change (∑ j, loss (rot j s))*q s ≤ ((∑ j, p (rot j s))/5 + c*δ)*q s at hb
    nlinarith
  have both := sum_le_sum (s:=univ) (fun s _ => pt s)
  rw [sum_add_distrib,← sum_div] at both
  rw [reshuffle rot (fun s => loss s*q s), reshuffle rot (fun s => p s*q s)] at both
  simp only [sum_const,card_univ,nsmul_eq_mul] at both
  apply (le_of_mul_le_mul_left ?_ hc)
  change c * (∑ s, loss s*q s) ≤ c*((∑ s,p s*q s)/5 + Fintype.card S*δ)
  change c * (∑ s, loss s*q s) ≤ c*(∑ s,p s*q s)/5 + (Fintype.card S:ℚ)*(c*δ) at both
  linarith

end MatchingRectangleFloor.Conditioning

namespace MatchingRectangleFloor.RotationLoss
open Finset
variable {J V : Type} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]

def turn (e : Option J ↪ V) (j : Option J) : Equiv.Perm (Equiv.Perm V) :=
  { toFun := fun p => p.trans (Equiv.swap (e none) (e j))
    invFun := fun p => p.trans (Equiv.swap (e none) (e j))
    left_inv := by intro p; ext i; simp
    right_inv := by intro p; ext i; simp }

def countDensity (l : ℕ) (e : Option J ↪ V) (U : (V → Bool) → Bool)
    (v : Bool) (p : Equiv.Perm V) : ℚ :=
  let S := (univ : Finset J).powersetCard l
  ((S.filter (fun a => U (fun z => decide (p z∈(PointedLayer.choose a v).map e))=true)).card:ℚ)/S.card

theorem denom (l : ℕ) (hj : Fintype.card J+1=2*l) :
    (((univ : Finset J).powersetCard l).card:ℚ) = ((2*l).choose l:ℚ)/2 := by
  let S := (univ : Finset J).powersetCard l
  have ncard : Fintype.card (Option J)=2*l := by simpa using hj
  have halves := (GeneralSlice.equal_halves (Option J) l ncard none).2
  have map := PointedLayer.image_layer l hj false
  have eq := congrArg card map
  rw [card_image_of_injective _ (PointedLayer.injective false)] at eq
  simp only [decide_eq_false_iff_not] at eq
  rw [← eq] at halves
  have c : 2*(((univ : Finset J).powersetCard l).card:ℚ)=((2*l).choose l:ℚ) := by exact_mod_cast halves
  linarith

theorem physical_loss (l : ℕ) (hl : 0<l) (hj : Fintype.card J+1=2*l)
    (e : Option J ↪ V) (U : (V → Bool) → Bool) (w : Equiv.Perm V → ℚ)
    (qw : ∀ s, 0 ≤ w s ∧ w s ≤ 1) (fixed : ∀ j p, w (turn e j p)=w p) :
    (∑ p,max (countDensity l e U true p-countDensity l e U false p) 0*w p) ≤
      (∑ p,countDensity l e U false p*w p)/5 + Fintype.card (Equiv.Perm V)*(9*(2*(l:ℚ)+1)/(2:ℚ)^(l/80)) := by
  have ncard : Fintype.card (Option J)=2*l := by simpa using hj
  let δ : ℚ := 9*(2*(l:ℚ)+1)/(2:ℚ)^(l/80)
  apply Conditioning.weighted_loss (turn e) (countDensity l e U false)
    (fun p => max (countDensity l e U true p-countDensity l e U false p) 0) w δ qw (by dsimp [δ]; positivity) fixed
  intro p
  let T := ((univ : Finset (Option J)).powersetCard l).filter (fun a => U (fun z => decide (p z∈a.map e))=true)
  have size : ∀ a∈T,a.card=l := fun a ha => (mem_powersetCard.mp (mem_filter.mp ha).1).2
  have den := denom l hj
  have price (j : Option J) (v : Bool) :
      countDensity l e U v (turn e j p) =
      ((T.filter (fun Q => decide (j∈Q)=v)).card:ℚ)/(((2*l).choose l:ℚ)/2) := by
    unfold countDensity
    dsimp only
    rw [den]
    congr 1
    exact_mod_cast PoolLift.physical_count l hj e U p j v
  simp_rw [price]
  simpa only [decide_eq_true_eq,decide_eq_false_iff_not] using GeneralSlice.directional l hl ncard T size

end MatchingRectangleFloor.RotationLoss

namespace MatchingRectangleFloor.OrbitLaw
open Finset

/-- Two marked configurations with the same histogram differ by a relabeling
of their ground set.  A pair of subset indicators uses four marks. -/
theorem relabel {I K : Type} [Fintype I] [DecidableEq K] (a b : I → K)
    (same : ∀ k, Fintype.card {i // a i = k} = Fintype.card {i // b i = k}) :
    ∃ e : Equiv.Perm I, ∀ i, b (e i) = a i := by
  classical
  let f (k : K) : {i // a i = k} ≃ {i // b i = k} := Fintype.equivOfCardEq (same k)
  let e : Equiv.Perm I :=
    ((Equiv.sigmaFiberEquiv a).symm.trans (Equiv.sigmaCongrRight f)).trans
      (Equiv.sigmaFiberEquiv b)
  exact ⟨e,fun i => (f (a i) ⟨i,rfl⟩).property⟩

/-- Uniformly permuting a marked configuration gives the same law whenever
its mark histogram agrees. Test functions may depend on the whole board. -/
theorem orbit_law {I K : Type} [Fintype I] [DecidableEq I] [DecidableEq K]
    (a b : I → K) (test : (I → K) → ℚ)
    (same : ∀ k, Fintype.card {i // a i = k} = Fintype.card {i // b i = k}) :
    (∑ p : Equiv.Perm I, test (fun i => a (p i))) =
      ∑ p : Equiv.Perm I, test (fun i => b (p i)) := by
  classical
  obtain ⟨e,he⟩ := relabel a b same
  let rotate : Equiv.Perm (Equiv.Perm I) :=
    { toFun := fun p => p.trans e
      invFun := fun p => p.trans e.symm
      left_inv := by intro p; ext i; simp
      right_inv := by intro p; ext i; simp }
  let g : Equiv.Perm I → ℚ := fun p => test (fun i => b (p i))
  calc
    _ = ∑ p : Equiv.Perm I, g (rotate p) := by
      apply sum_congr rfl
      intro p _
      change test (fun i => a (p i)) = test (fun i => b (e (p i)))
      simp only [he]
    _ = _ := Equiv.sum_comp rotate g

/-- The four cardinalities of the joint binary labeling are fixed by the
two individual counts, their overlap, and the total size. -/
theorem marginals {total ar br both : ℕ} (a b : Bool → Bool → ℕ)
    (atot : a false false+a false true+a true false+a true true = total)
    (btot : b false false+b false true+b true false+b true true = total)
    (arow : a true false+a true true = ar) (brow : b true false+b true true = ar)
    (acol : a false true+a true true = br) (bcol : b false true+b true true = br)
    (aint : a true true = both) (bint : b true true = both) :
    ∀ x y, a x y = b x y := by
  intro x y
  cases x <;> cases y <;> omega

end MatchingRectangleFloor.OrbitLaw

namespace MatchingRectangleFloor.PairHistogram
open Finset
variable {I : Type} [Fintype I]

def cell (a b : I → Bool) (x y : Bool) : Finset I := univ.filter (fun i => a i = x ∧ b i = y)

theorem split (s : Finset I) (a : I → Bool) :
    (s.filter (fun i => a i = false)).card + (s.filter (fun i => a i = true)).card = s.card := by
  have hsplit : s.filter (fun i => ¬ a i = false) = s.filter (fun i => a i = true) := by
    ext i
    cases h : a i <;> simp [h]
  rw [← hsplit]
  exact card_filter_add_card_filter_not _

theorem row (a b : I → Bool) (x : Bool) :
    (cell a b x false).card + (cell a b x true).card = (univ.filter (fun i => a i = x)).card := by
  simpa only [cell,filter_filter] using split (univ.filter (fun i => a i = x)) b

theorem col (a b : I → Bool) (y : Bool) :
    (cell a b false y).card + (cell a b true y).card = (univ.filter (fun i => b i = y)).card := by
  simpa only [cell,filter_filter, and_comm] using split (univ.filter (fun i => b i = y)) a

theorem total (a b : I → Bool) :
    (cell a b false false).card+(cell a b false true).card+
      (cell a b true false).card+(cell a b true true).card = Fintype.card I := by
  have r := row a b false
  have s := row a b true
  have t := split (univ : Finset I) a
  rw [card_univ] at t
  omega

theorem fiber (a b : I → Bool) (x y : Bool) :
    Fintype.card {i // (a i,b i) = (x,y)} = (cell a b x y).card := by
  classical
  let e : {i // (a i,b i) = (x,y)} ≃ {i // i ∈ cell a b x y} :=
    Equiv.subtypeEquivRight (by intro i; simp [cell, Prod.mk.injEq])
  simpa only [Fintype.card_coe] using Fintype.card_congr e

/-- On an actual pair of bit strings, three statistics determine its entire
orbit under simultaneous ground relabeling: both weights, plus overlap. -/
theorem equal_fibers (a b c d : I → Bool)
    (r : (univ.filter (fun i => a i = true)).card = (univ.filter (fun i => c i = true)).card)
    (s : (univ.filter (fun i => b i = true)).card = (univ.filter (fun i => d i = true)).card)
    (k : (cell a b true true).card = (cell c d true true).card) :
    ∀ z : Bool × Bool, Fintype.card {i // (a i,b i) = z} = Fintype.card {i // (c i,d i) = z} := by
  have x := row a b true
  have y := row c d true
  have u := col a b true
  have v := col c d true
  have w := total a b
  have t := total c d
  rintro ⟨i,j⟩
  rw [fiber,fiber]
  cases i <;> cases j <;> omega

end MatchingRectangleFloor.PairHistogram

namespace MatchingRectangleFloor.SharedPoint
open Finset
variable {J : Type} [Fintype J] [DecidableEq J]
abbrev G (J : Type) := Option (J ⊕ J)

def leftEmb : J ↪ G J := ⟨fun j => some (.inl j), by intro _ _ h; simpa using h⟩
def rightEmb : J ↪ G J := ⟨fun j => some (.inr j), by intro _ _ h; simpa using h⟩
@[simp] theorem left_value (j : J) : leftEmb j = some (Sum.inl j) := rfl
@[simp] theorem right_value (j : J) : rightEmb j = some (Sum.inr j) := rfl
def localSet (e : J ↪ G J) (s : Finset J) (v : Bool) : Finset (G J) :=
  if v then insert none (sᶜ.map e) else s.map e

theorem local_card (e : J ↪ G J) (ne : ∀ i, e i ≠ none) (s : Finset J) (l : ℕ)
    (hj : Fintype.card J+1=2*l) (hs : s.card=l) (v : Bool) :
    (localSet e s v).card = l := by
  have n : none ∉ sᶜ.map e := by
    intro hi
    obtain ⟨i,_,he⟩ := mem_map.mp hi
    exact ne i he
  cases v <;> simp [localSet, n, card_compl,hs] <;> omega

theorem overlap (a b : Finset J) (x y : Bool) :
    localSet leftEmb a x ∩ localSet rightEmb b y =
      if x && y then {none} else ∅ := by
  ext i
  cases i with
  | none => cases x <;> cases y <;> simp [localSet,mem_map]
  | some i =>
    cases i <;> cases x <;> cases y <;> simp [localSet,mem_map]

noncomputable def testOrbit (f : (G J → Bool × Bool) → ℚ) (a b : Finset (G J)) : ℚ :=
  ∑ p : Equiv.Perm (G J), f (fun i => (decide (p i ∈ a),decide (p i ∈ b)))

/-- Every independently selected pair of local sets has the same orbit
average for any fixed intersection status. This gives the three disjoint
cross terms and the unique-intersection term without a protocol tree. -/
theorem common_law (l : ℕ) (hj : Fintype.card J+1=2*l)
    (a b c d : Finset J) (ha : a.card=l) (hb : b.card=l) (hc : c.card=l) (hd : d.card=l)
    (x y x' y' : Bool) (xy : (x && y) = (x' && y'))
    (f : (G J → Bool × Bool) → ℚ) :
    testOrbit f (localSet leftEmb a x) (localSet rightEmb b y) =
      testOrbit f (localSet leftEmb c x') (localSet rightEmb d y') := by
  classical
  have filt (s : Finset (G J)) : (univ.filter (fun i => decide (i∈s) = true)) = s := by
    ext i; simp
  let indicator (s : Finset (G J)) (i : G J) := decide (i∈s)
  let A := localSet leftEmb a x
  let B := localSet rightEmb b y
  let C := localSet leftEmb c x'
  let D := localSet rightEmb d y'
  refine OrbitLaw.orbit_law (fun i => (indicator A i, indicator B i)) (fun i => (indicator C i, indicator D i)) f
    (PairHistogram.equal_fibers (indicator A) (indicator B) (indicator C) (indicator D) ?_ ?_ ?_)
  all_goals dsimp only [indicator,A,B,C,D]
  · simp only [filt]
    exact (local_card leftEmb (by intro j; simp [leftEmb]) a l hj ha x).trans
      (local_card leftEmb (by intro j; simp [leftEmb]) c l hj hc x').symm
  · simp only [filt]
    exact (local_card rightEmb (by intro j; simp [rightEmb]) b l hj hb y).trans
      (local_card rightEmb (by intro j; simp [rightEmb]) d l hj hd y').symm
  · have eq (s t : Finset (G J)) : PairHistogram.cell (fun i => decide (i∈s))
        (fun i => decide (i∈t)) true true = s ∩ t := by
      ext i
      simp [PairHistogram.cell]
    rw [eq,eq,overlap,overlap,xy]

end MatchingRectangleFloor.SharedPoint

namespace MatchingRectangleFloor.RectangleMixture
open Finset SharedPoint

/-- Average row-choice and column-choice independently, then average the
single shared public permutation. This uses all four test distributions. -/
theorem mixture {P A B : Type} [Fintype P] (S : Finset A) (T : Finset B)
    (u : P → A → ℚ) (v : P → B → ℚ) (k : ℚ)
    (fiber : ∀ a∈S, ∀ b∈T, (∑ p,u p a*v p b) = k) :
    (∑ p, (∑ a∈S,u p a)*(∑ b∈T,v p b)) = (S.card:ℚ)*T.card*k := by
  calc
    _ = ∑ p, ∑ a∈S, ∑ b∈T, u p a*v p b := by
      apply sum_congr rfl
      intro p _
      simp only [sum_mul,mul_sum]
      rw [sum_comm]
    _ = ∑ a∈S, ∑ b∈T, ∑ p, u p a*v p b := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
    _ = ∑ a∈S, ∑ _b∈T, k := by
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro b hb
      exact fiber a ha b hb
    _ = _ := by simp; ring

variable {J : Type} [Fintype J] [DecidableEq J]
noncomputable def density (e : J ↪ G J) (S : Finset (Finset J)) (v : Bool)
    (U : (G J → Bool) → ℚ) (p : Equiv.Perm (G J)) : ℚ :=
  (∑ s∈S,U (fun i => decide (p i ∈ localSet e s v)))/S.card

theorem physical_mix (l : ℕ) (hj : Fintype.card J+1=2*l)
    (S : Finset (Finset J)) (nonempty : S.Nonempty) (weights : ∀ s∈S,s.card=l)
    (a b : Finset J) (ha : a.card=l) (hb : b.card=l)
    (x y x' y' : Bool) (xy : (x && y)=(x' && y'))
    (U W : (G J → Bool) → ℚ) :
    (∑ p, density leftEmb S x U p * density rightEmb S y W p) =
      testOrbit (fun w => U (fun i => (w i).1)*W (fun i => (w i).2))
        (localSet leftEmb a x') (localSet rightEmb b y') := by
  let k := testOrbit (fun w => U (fun i => (w i).1)*W (fun i => (w i).2))
        (localSet leftEmb a x') (localSet rightEmb b y')
  let u := fun (p : Equiv.Perm (G J)) (s : Finset J) =>
    U (fun i => decide (p i ∈ localSet leftEmb s x))
  let v := fun (p : Equiv.Perm (G J)) (s : Finset J) =>
    W (fun i => decide (p i ∈ localSet rightEmb s y))
  have mass := mixture S S u v k (fun s hs t ht => common_law l hj
    s t a b (weights s hs) (weights t ht) ha hb x y x' y' xy (fun w => U (fun i => (w i).1)*W (fun i => (w i).2)))
  have hc : (S.card:ℚ) ≠ 0 := by exact_mod_cast nonempty.card_pos.ne'
  change (∑ p,(∑ a∈S,u p a)/S.card*((∑ b∈S,v p b)/S.card)) = k
  simp only [div_mul_div_comm,← sum_div,mass]
  field_simp
  <;> ring

end MatchingRectangleFloor.RectangleMixture

namespace MatchingRectangleFloor.PortLaws
open Finset SharedPoint RotationLoss
variable {J V : Type} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]

def L : Option J ↪ G J where
  toFun := Option.map Sum.inl
  inj' := by rintro (a|a) (b|b) <;> simp
def R : Option J ↪ G J where
  toFun := Option.map Sum.inr
  inj' := by rintro (a|a) (b|b) <;> simp

@[simp] theorem lnone : (L : Option J ↪ G J) none = none := rfl
@[simp] theorem rnone : (R : Option J ↪ G J) none = none := rfl
@[simp] theorem lsome (j : J) : L (some j) = some (Sum.inl j) := rfl
@[simp] theorem rsome (j : J) : R (some j) = some (Sum.inr j) := rfl

theorem compatL (a : Finset J) (v : Bool) :
    (PointedLayer.choose a v).map L=localSet leftEmb a v := by
  cases v <;> simp only [PointedLayer.choose,localSet,Bool.false_eq_true,if_false,if_true,map_map,map_insert]
  <;> rfl

theorem compatR (a : Finset J) (v : Bool) :
    (PointedLayer.choose a v).map R=localSet rightEmb a v := by
  cases v <;> simp only [PointedLayer.choose,localSet,Bool.false_eq_true,if_false,if_true,map_map,map_insert]
  <;> rfl

def rat (x : Bool) : ℚ := if x then 1 else 0

theorem compatible (l : ℕ) (e : Option J ↪ G J) (f : J ↪ G J)
    (same : ∀ a v,(PointedLayer.choose a v).map e=localSet f a v)
    (U : (G J → Bool) → Bool) (v : Bool) (p : Equiv.Perm (G J)) :
    countDensity l e U v p = RectangleMixture.density f ((univ : Finset J).powersetCard l)
      v (fun z => rat (U z)) p := by
  unfold countDensity RectangleMixture.density
  simp only [same,card_filter,Nat.cast_sum,rat]
  congr 1
  apply sum_congr rfl
  intro a _
  cases U (fun i => decide (p i∈localSet f a v)) <;> simp

theorem bounds (l : ℕ) (e : Option J ↪ V) (U : (V → Bool) → Bool)
    (v : Bool) (p : Equiv.Perm V) :
    0 ≤ countDensity l e U v p ∧ countDensity l e U v p ≤ 1 := by
  unfold countDensity
  dsimp only
  constructor
  · positivity
  · apply div_le_one_of_le₀ _ (by positivity)
    exact_mod_cast card_le_card (filter_subset _ _)

theorem swap_miss (a b z : V) (Q : Finset V) (ha : a∉Q) (hb : b∉Q) :
    Equiv.swap a b z∈Q ↔ z∈Q := by
  by_cases za : z=a
  · simp [za,ha,hb]
  by_cases zb : z=b
  · simp [zb,ha,hb]
  rw [Equiv.swap_apply_of_ne_of_ne za zb]

theorem fixed_other (l : ℕ) (e t : Option J ↪ V)
    (apart : ∀ j k, e j ≠ t (some k)) (U : (V → Bool) → Bool) (j : Option J) (p : Equiv.Perm V) :
    countDensity l t U false (turn e j p)=countDensity l t U false p := by
  have miss (a : Finset J) (v : Option J) : e v∉(PointedLayer.choose a false).map t := by
    intro z
    obtain ⟨i,hi,eq⟩ := mem_map.mp z
    obtain ⟨k,_,ki⟩ := mem_map.mp (show i∈a.map PointedLayer.embed from hi)
    subst i
    exact apart v k eq.symm
  have pred (a : Finset J) :
      U (fun z => decide (turn e j p z∈(PointedLayer.choose a false).map t)) =
      U (fun z => decide (p z∈(PointedLayer.choose a false).map t)) := by
    congr 1
    funext z
    change decide (Equiv.swap (e none) (e j) (p z) ∈ (PointedLayer.choose a false).map t) = _
    simp only [swap_miss (e none) (e j) (p z) _ (miss a _) (miss a _)]
  simp only [countDensity,pred]

end MatchingRectangleFloor.PortLaws

namespace MatchingRectangleFloor.Covariance
open Finset

def avg {I : Type} [Fintype I] (w a : I → ℚ) : ℚ := ∑ x, w x*a x

/-- The covariance argument is an identity of ordinary finite rational sums. -/
theorem one_rectangle {I : Type} [Fintype I] (w p₀ p₁ q₀ q₁ : I → ℚ)
    (wpos : ∀ i, 0 ≤ w i) (pnonneg : ∀ i, 0 ≤ p₀ i ∧ 0 ≤ p₁ i)
    (qnonneg : ∀ i, 0 ≤ q₀ i ∧ 0 ≤ q₁ i) (a b delta : ℚ)
    (same : avg w (fun i => p₀ i*q₀ i)=a)
    (rowmix : avg w (fun i => p₁ i*q₀ i)=a)
    (colmix : avg w (fun i => p₀ i*q₁ i)=a)
    (diagonal : avg w (fun i => p₁ i*q₁ i)=b)
    (row : avg w (fun i => max (p₁ i-p₀ i) 0*q₀ i) ≤ a/5+delta)
    (col : avg w (fun i => p₀ i*max (q₁ i-q₀ i) 0) ≤ a/5+delta) : a-b ≤ 2*a/5+2*delta := by
  have at_i (i : I) : -(p₁ i-p₀ i)*(q₁ i-q₀ i) ≤
      max (p₁ i-p₀ i) 0*q₀ i + p₀ i*max (q₁ i-q₀ i) 0 := by
    obtain ⟨px,py⟩ := pnonneg i
    obtain ⟨qx,qy⟩ := qnonneg i
    have pq : 0 ≤ (p₁ i-p₀ i)*(q₁ i-q₀ i) ∨ (p₁ i ≤ p₀ i ∧ q₀ i ≤ q₁ i) ∨
        (p₀ i ≤ p₁ i ∧ q₁ i ≤ q₀ i) := by
      rcases le_total (p₁ i) (p₀ i) with h|h <;> rcases le_total (q₁ i) (q₀ i) with k|k
      · exact Or.inl (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
      · exact Or.inr (Or.inl ⟨h,k⟩)
      · exact Or.inr (Or.inr ⟨h,k⟩)
      · exact Or.inl (mul_nonneg (by linarith) (by linarith))
    rcases pq with h|⟨h,k⟩|⟨h,k⟩
    · have hp : 0 ≤ max (p₁ i-p₀ i) 0*q₀ i := mul_nonneg (le_max_right _ _) qx
      have hq : 0 ≤ p₀ i*max (q₁ i-q₀ i) 0 := mul_nonneg px (le_max_right _ _)
      nlinarith
    · rw [max_eq_right (by linarith : p₁ i-p₀ i ≤ 0), max_eq_left (by linarith : 0 ≤ q₁ i-q₀ i)]
      nlinarith [mul_nonneg py (sub_nonneg.mpr k)]
    · rw [max_eq_left (by linarith : 0 ≤ p₁ i-p₀ i), max_eq_right (by linarith : q₁ i-q₀ i ≤ 0)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) qy]
  have main := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (at_i i) (wpos i))
  have eq : (∑ i, w i * (-(p₁ i-p₀ i)*(q₁ i-q₀ i))) = a-b := by
    calc
      _ = ∑ i, ((w i*(p₁ i*q₀ i)+w i*(p₀ i*q₁ i))-w i*(p₀ i*q₀ i)-w i*(p₁ i*q₁ i)) := by
        apply sum_congr rfl; intro i _; ring
      _ = _ := by
        simp only [sum_sub_distrib,sum_add_distrib]
        unfold avg at same rowmix colmix diagonal
        linarith
  rw [eq] at main
  simp only [mul_add,sum_add_distrib] at main
  unfold avg at row col
  linarith

/-- Sum the disjoint-rectangle estimates, with no dependence on any
protocol-tree representation. r is the number of accepting rectangles. -/
theorem combine (r l h : ℕ) (u v : Fin r → ℚ)
    (disjoint : ∑ i, u i=1) (single : ∑ i, v i ≤ (1/2:ℚ))
    (loss : ∀ i, u i-v i ≤ 2*u i/5 + 2*(9*(2*(l:ℚ)+1)/(2:ℚ)^h)) :
    2^h ≤ 180*r*(2*l+1) := by
  have k := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => loss i)
  simp only [sum_sub_distrib,sum_add_distrib,disjoint,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at k
  rw [← sum_div, ← mul_sum, disjoint] at k
  have positive : (0:ℚ)<2^h := by positivity
  have hmass : (1/10:ℚ) ≤ (r:ℚ)*(18*(2*(l:ℚ)+1))/(2:ℚ)^h := by
    ring_nf at k ⊢
    linarith
  have q := (le_div_iff₀ positive).mp hmass
  have goal : (2:ℚ)^h ≤ 180*(r:ℚ)*(2*(l:ℚ)+1) := by linarith
  exact_mod_cast goal

end MatchingRectangleFloor.Covariance

namespace MatchingRectangleFloor.RectBudget
open Finset SharedPoint RotationLoss PortLaws
variable {J : Type} [Fintype J] [DecidableEq J]

noncomputable def mass (a : Finset J) (v : Bool) (U W : (G J → Bool) → Bool) : ℚ :=
  testOrbit (fun w => rat (U (fun i => (w i).1))*rat (W (fun i => (w i).2)))
    (localSet leftEmb a v) (localSet rightEmb a v)

theorem rectangle (l : ℕ) (hl : 0<l) (hj : Fintype.card J+1=2*l)
    (a : Finset J) (ha : a.card=l) (U W : (G J → Bool) → Bool) :
    mass a false U W - mass a true U W ≤ 2*mass a false U W/5 +
      2*(Fintype.card (Equiv.Perm (G J)):ℚ)*(9*(2*(l:ℚ)+1)/(2:ℚ)^(l/80)) := by
  let S := (univ : Finset J).powersetCard l
  let A := fun x => countDensity l L U x
  let B := fun y => countDensity l R W y
  let δ : ℚ := 9*(2*(l:ℚ)+1)/(2:ℚ)^(l/80)
  let N : ℚ := Fintype.card (Equiv.Perm (G J))
  have as : a∈S := mem_powersetCard.mpr ⟨subset_univ _,ha⟩
  have all : ∀ s∈S,s.card=l := fun s hs => (mem_powersetCard.mp hs).2
  have mix (x y v : Bool) (xy : (x && y)=(v && v)) :
      (∑ p,A x p*B y p)=mass a v U W := by
    have m := RectangleMixture.physical_mix l hj S ⟨a,as⟩ all a a ha ha x y v v xy
      (fun z => rat (U z)) (fun z => rat (W z))
    unfold A B
    simp_rw [compatible l L leftEmb compatL U,compatible l R rightEmb compatR W]
    exact m
  have p := physical_loss l hl hj L U (B false) (fun p => bounds l R W false p)
    (fun j p => fixed_other l L R (by intro j k; cases j <;> simp) W j p)
  have q := physical_loss l hl hj R W (A false) (fun p => bounds l L U false p)
    (fun j p => fixed_other l R L (by intro j k; cases j <;> simp) U j p)
  have px : (∑ i,max (A true i-A false i) 0*B false i) ≤ mass a false U W/5+N*δ := by
    rw [← mix false false false rfl]
    exact p
  have qx : (∑ i,A false i*max (B true i-B false i) 0) ≤ mass a false U W/5+N*δ := by
    rw [← mix false false false rfl]
    simpa only [A,B,N,δ,mul_comm] using q
  have z := Covariance.one_rectangle (fun _ => 1) (A false) (A true) (B false) (B true)
    (fun _ => by norm_num) (fun i => ⟨(bounds l L U false i).1,(bounds l L U true i).1⟩)
    (fun i => ⟨(bounds l R W false i).1,(bounds l R W true i).1⟩)
    (mass a false U W) (mass a true U W) (N*δ)
    (by simpa [Covariance.avg] using mix false false false rfl)
    (by simpa [Covariance.avg] using mix true false false rfl)
    (by simpa [Covariance.avg] using mix false true false rfl)
    (by simpa [Covariance.avg] using mix true true true rfl)
    (by simpa [Covariance.avg] using px) (by simpa [Covariance.avg] using qx)
  simpa only [N,δ,mul_assoc] using z

end MatchingRectangleFloor.RectBudget


namespace MatchingRectangleFloor.EdgeExchange

/-- For two disjoint uncovered edges of an involutive matching, there is
a ground relabeling interchanging the edges, commuting with the whole
matching and fixing the entire deleted-marker record. -/
theorem exchange {V : Type} [DecidableEq V] (f : Equiv.Perm V)
    (inv : ∀ z, f (f z) = z) (q : V → Bool) (a b c d : V)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (fab : f a = b) (fcd : f c = d)
    (qa : q a = false) (qb : q b = false) (qc : q c = false) (qd : q d = false) :
    ∃ h : Equiv.Perm V, h a = c ∧ h b = d ∧ h c = a ∧ h d = b ∧
      (∀ z, f (h z) = h (f z)) ∧ (∀ z, q (h z) = q z) := by
  let h := (Equiv.swap a c).trans (Equiv.swap b d)
  have fba : f b = a := fab ▸ inv a
  have fdc : f d = c := fcd ▸ inv c
  have ha : h a = c := by simp [h,Equiv.swap_apply_of_ne_of_ne (Ne.symm bc) cd]
  have hb : h b = d := by simp [h,Equiv.swap_apply_of_ne_of_ne (Ne.symm ab) bc]
  have hc : h c = a := by simp [h,Equiv.swap_apply_of_ne_of_ne ab ad]
  have hd : h d = b := by simp [h,Equiv.swap_apply_of_ne_of_ne (Ne.symm ad) (Ne.symm cd)]
  have fixed (z : V) (xa : z ≠ a) (xb : z ≠ b) (xc : z ≠ c) (xd : z ≠ d) : h z = z := by
    simp [h,Equiv.swap_apply_of_ne_of_ne xa xc,Equiv.swap_apply_of_ne_of_ne xb xd]
  refine ⟨h,ha,hb,hc,hd,?_,?_⟩
  · intro z
    by_cases za : z = a
    · simp [za,ha,hb,fab,fcd]
    by_cases zb : z = b
    · simp [zb,hb,ha,fba,fdc]
    by_cases zc : z = c
    · simp [zc,hc,hd,fab,fcd]
    by_cases zd : z = d
    · simp [zd,hd,hc,fba,fdc]
    have za' : f z ≠ a := fun e => zb (f.injective (e.trans fba.symm))
    have zb' : f z ≠ b := fun e => za (f.injective (e.trans fab.symm))
    have zc' : f z ≠ c := fun e => zd (f.injective (e.trans fdc.symm))
    have zd' : f z ≠ d := fun e => zc (f.injective (e.trans fcd.symm))
    rw [fixed z za zb zc zd, fixed (f z) za' zb' zc' zd']
  · intro z
    by_cases za : z = a
    · simp [za,ha,qa,qc]
    by_cases zb : z = b
    · simp [zb,hb,qb,qd]
    by_cases zc : z = c
    · simp [zc,hc,qa,qc]
    by_cases zd : z = d
    · simp [zd,hd,qb,qd]
    rw [fixed z za zb zc zd]

/-- If relabeling the equally likely seeds exchanges the two possible
returned-edge events, their counts agree, regardless of the selector. -/
theorem equal_hits {S : Type} [Fintype S] (p : S → Bool) (e : Equiv.Perm S)
    (flip : ∀ s, p (e s) = !(p s)) :
    2*(Finset.univ.filter (fun s => p s = true)).card = Fintype.card S := by
  let good := Finset.univ.filter (fun s => p s = true)
  let bad := Finset.univ.filter (fun s => ¬ p s = true)
  have cut : good.card+bad.card = Fintype.card S := by
    simpa [good,bad] using
      (Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun s => p s = true))
  let tr := Equiv.subtypeEquiv e (p:=fun s => p s = true) (q:=fun s => ¬p s = true)
    (by intro s; rw [flip]; cases p s <;> decide)
  have eq := Fintype.card_congr tr
  have gc : Fintype.card {s // p s = true} = good.card := by simp [good,Fintype.card_subtype]
  have bc : Fintype.card {s // ¬p s = true} = bad.card := by simp [bad,Fintype.card_subtype]
  rw [gc,bc] at eq
  change 2*good.card = _
  omega

end MatchingRectangleFloor.EdgeExchange

namespace MatchingRectangleFloor.SeedFiber

/-- Raw sockets are relabeled by s; the observations contain the physical matching
and the retained marker set. The erased raw marker itself is not recorded. -/
abbrev Compatible {I V : Type} (f₀ : Equiv.Perm I) (q₀ : I → Bool)
    (f : Equiv.Perm V) (q : V → Bool) (s : I ≃ V) :=
  (∀ i, s (f₀ i) = f (s i)) ∧ ∀ i, q (s i) = q₀ i

abbrev Fiber {I V : Type} (f₀ : Equiv.Perm I) (q₀ : I → Bool)
    (f : Equiv.Perm V) (q : V → Bool) :=
  {s : I ≃ V // Compatible f₀ q₀ f q s}

def matching {I V : Type} (f₀ : Equiv.Perm I) (s : I ≃ V) : Equiv.Perm V :=
  (s.symm.trans f₀).trans s

def retained {I V : Type} (q₀ : I → Bool) (s : I ≃ V) : V → Bool :=
  fun v => q₀ (s.symm v)

theorem observation {I V : Type} {f₀ : Equiv.Perm I} {q₀ : I → Bool}
    {f : Equiv.Perm V} {q : V → Bool} (s : Fiber f₀ q₀ f q) :
    matching f₀ s.val = f ∧ retained q₀ s.val = q := by
  constructor
  · ext v
    change s.val (f₀ (s.val.symm v)) = f v
    rw [s.property.1, s.val.apply_symm_apply]
  · funext v
    change q₀ (s.val.symm v) = q v
    rw [← s.property.2, s.val.apply_symm_apply]

private theorem post_mem {I V : Type} {f₀ : Equiv.Perm I} {q₀ : I → Bool}
    {f : Equiv.Perm V} {q : V → Bool} (h : Equiv.Perm V)
    (comm : ∀ v, f (h v) = h (f v)) (fixq : ∀ v, q (h v) = q v)
    (s : I ≃ V) :
    Compatible f₀ q₀ f q s ↔ Compatible f₀ q₀ f q (s.trans h) := by
  constructor
  · rintro ⟨cf,cq⟩
    constructor
    · intro i
      change h (s (f₀ i)) = f (h (s i))
      rw [cf, comm]
    · intro i
      change q (h (s i)) = q₀ i
      rw [fixq, cq]
  · rintro ⟨cf,cq⟩
    constructor
    · intro i
      apply h.injective
      exact (cf i).trans (comm (s i))
    · intro i
      exact (fixq (s i)).symm.trans (cq i)

/-- Reindex the *actual* finite fiber by postcomposition of public relabelings. -/
def fiberAction {I V : Type} {f₀ : Equiv.Perm I} {q₀ : I → Bool}
    {f : Equiv.Perm V} {q : V → Bool}
    (h : Equiv.Perm V) (comm : ∀ v, f (h v) = h (f v)) (fixq : ∀ v, q (h v) = q v) :
    Equiv.Perm (Fiber f₀ q₀ f q) :=
  Equiv.subtypeEquiv
    ({ toFun := fun s : I ≃ V => s.trans h
       invFun := fun s : I ≃ V => s.trans h.symm
       left_inv := by intro s; ext i; simp
       right_inv := by intro s; ext i; simp } : Equiv.Perm (I ≃ V))
    (p := Compatible f₀ q₀ f q) (q := Compatible f₀ q₀ f q)
    (post_mem h comm fixq)

theorem deleted_image {I V : Type} {f₀ : Equiv.Perm I} {q₀ : I → Bool}
    {f : Equiv.Perm V} {q : V → Bool}
    (h : Equiv.Perm V) (comm : ∀ v, f (h v) = h (f v)) (fixq : ∀ v, q (h v) = q v)
    (s : Fiber f₀ q₀ f q) (u : I) :
    ((fiberAction h comm fixq) s).val u = h (s.val u) := rfl

/-- The selected edge uses only the actual matching and retained markers. -/
def hit {I V : Type} [DecidableEq V] (pick : Equiv.Perm V → (V → Bool) → V)
    (f₀ : Equiv.Perm I) (q₀ : I → Bool) (u : I) (s : I ≃ V) : Bool :=
  let f := matching f₀ s
  let j := pick f (retained q₀ s)
  decide (s u = j ∨ s u = f j)

/-- In a fiber with exactly two possible uncovered real edges, a matched
erased marker hits the chosen one on exactly half the relabelings. -/
theorem conditional_half {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    (f₀ : Equiv.Perm I) (q₀ : I → Bool) (u : I)
    (f : Equiv.Perm V) (q : V → Bool) (inv : ∀ v, f (f v) = v)
    (pick : Equiv.Perm V → (V → Bool) → V) (a b c d : V)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (fab : f a = b) (fcd : f c = d) (chosen : pick f q = a)
    (qa : q a = false) (qb : q b = false) (qc : q c = false) (qd : q d = false)
    (paired : f₀ u ≠ u) (raw_free : q₀ u = false) (mate_free : q₀ (f₀ u) = false)
    (uncovered : ∀ v, f v ≠ v → q v = false → q (f v) = false →
       v = a ∨ v = b ∨ v = c ∨ v = d) :
    2 * (Finset.univ.filter (fun s : Fiber f₀ q₀ f q => hit pick f₀ q₀ u s.val = true)).card =
      Fintype.card (Fiber f₀ q₀ f q) := by
  obtain ⟨h, ha,hb,hc,hd,comm,fixq⟩ :=
    EdgeExchange.exchange f inv q a b c d ab ac ad bc bd cd fab fcd qa qb qc qd
  let e : Equiv.Perm (Fiber f₀ q₀ f q) := fiberAction h comm fixq
  have hit_eq (s : Fiber f₀ q₀ f q) :
      hit pick f₀ q₀ u s.val = decide (s.val u = a ∨ s.val u = b) := by
    obtain ⟨fm, qm⟩ := observation s
    simp only [hit, fm, qm, chosen, fab]
  apply EdgeExchange.equal_hits (fun s : Fiber f₀ q₀ f q => hit pick f₀ q₀ u s.val) e
  intro s
  rw [hit_eq, hit_eq]
  have lifted : (e s).val u = h (s.val u) := rfl
  rw [lifted]
  have moved : f (s.val u) ≠ s.val u := by
    rw [← s.property.1]
    exact fun eq => paired (s.val.injective eq)
  have both : q (f (s.val u)) = false := by
    rw [← s.property.1, s.property.2, mate_free]
  have whereU := uncovered (s.val u) moved ((s.property.2 u).trans raw_free) both
  rcases whereU with w | w | w | w <;>
    simp [w,ha,hb,hc,hd,(Ne.symm ac),(Ne.symm ad),(Ne.symm bc),(Ne.symm bd)]

end MatchingRectangleFloor.SeedFiber

namespace MatchingRectangleFloor.SeedFiber
open Finset

theorem compatible_iff_observed {I V : Type} (f₀ : Equiv.Perm I) (q₀ : I → Bool)
    (f : Equiv.Perm V) (q : V → Bool) (s : I ≃ V) :
    Compatible f₀ q₀ f q s ↔ (matching f₀ s, retained q₀ s) = (f,q) := by
  constructor
  · intro hs
    have result := observation (⟨s,hs⟩ : Fiber f₀ q₀ f q)
    exact Prod.ext result.1 result.2
  · intro hs
    have hf : matching f₀ s = f := congrArg Prod.fst hs
    have hq : retained q₀ s = q := congrArg Prod.snd hs
    constructor
    · intro i
      rw [← hf]
      simp [matching]
    · intro i
      rw [← hq]
      simp [retained]

/-- Summation over the actual observation image eliminates the conditioning.
Only inhabited fibers require a bound; a fixed raw bit-string pair and deletion
index correspond to fixed f₀,q₀ and u in this signature. -/
theorem sum_conditioned {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    (f₀ : Equiv.Perm I) (q₀ : I → Bool) (test : (I ≃ V) → Bool)
    (half : ∀ s₀ : I ≃ V,
      let F := Fiber f₀ q₀ (matching f₀ s₀) (retained q₀ s₀)
      2 * (Finset.univ.filter (fun t : F => test t.val = true)).card = Fintype.card F) :
    2 * (Finset.univ.filter (fun s : I ≃ V => test s = true)).card = Fintype.card (I ≃ V) := by
  classical
  let obs (s : I ≃ V) := (matching f₀ s, retained q₀ s)
  let all : Finset (I ≃ V) := univ
  let good := all.filter (fun s => test s = true)
  let visible := all.image obs
  have gsum := Finset.card_eq_sum_card_fiberwise (f := obs) (s := good) (t := visible)
    (fun s hs => Finset.mem_image_of_mem obs (Finset.mem_filter.mp hs).1)
  have asum := Finset.card_eq_sum_card_fiberwise (f := obs) (s := all) (t := visible)
    (fun s hs => Finset.mem_image_of_mem obs hs)
  change 2 * good.card = _
  calc
    2 * good.card = ∑ z ∈ visible, 2 * (good.filter (fun s => obs s = z)).card := by
      rw [gsum, Finset.mul_sum]
    _ = ∑ z ∈ visible, (all.filter (fun s => obs s = z)).card := by
      apply Finset.sum_congr rfl
      intro z hz
      obtain ⟨s₀,_,rfl⟩ := Finset.mem_image.mp hz
      let F := Fiber f₀ q₀ (matching f₀ s₀) (retained q₀ s₀)
      have same (s : I ≃ V) :
          Compatible f₀ q₀ (matching f₀ s₀) (retained q₀ s₀) s ↔ obs s = obs s₀ :=
        compatible_iff_observed .. 
      let totalEquiv : F ≃ {s : I ≃ V // obs s = obs s₀} :=
        Equiv.subtypeEquivRight same
      let acceptedEquiv : {t : F // test t.val = true} ≃
          {s : I ≃ V // test s = true ∧ obs s = obs s₀} :=
        { toFun := fun t => ⟨t.val.val, t.property,(same _).mp t.val.property⟩
          invFun := fun s => ⟨⟨s.val,(same _).mpr s.property.2⟩,s.property.1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hg := Fintype.card_congr acceptedEquiv
      simp only [Fintype.card_subtype] at hg
      have ha : Fintype.card F = (all.filter (fun s => obs s = obs s₀)).card :=
        (Fintype.card_congr totalEquiv).trans (Fintype.card_subtype _)
      have step := half s₀
      change 2 * (univ.filter (fun t : F => test t.val = true)).card = Fintype.card F at step
      rw [hg] at step
      simpa only [good, all, Finset.filter_filter] using step.trans ha
    _ = all.card := asum.symm
    _ = Fintype.card (I ≃ V) := Finset.card_univ

end MatchingRectangleFloor.SeedFiber

namespace MatchingRectangleFloor.SeedFiber
open Finset

/-- Fixed raw inputs and fixed matched deletion, summed over all relabelings.
The only geometry supplied here is on raw sockets: exactly two disjoint
edges are uncovered. The physical selector is arbitrary subject to validity. -/
theorem half_of_raw_edges {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    (f₀ : Equiv.Perm I) (q₀ : I → Bool) (inv₀ : ∀ i, f₀ (f₀ i) = i)
    (u A B C D : I)
    (ab₀ : A ≠ B) (ac₀ : A ≠ C) (ad₀ : A ≠ D)
    (bc₀ : B ≠ C) (bd₀ : B ≠ D) (cd₀ : C ≠ D)
    (abf : f₀ A = B) (cdf : f₀ C = D)
    (a₀ : q₀ A = false) (b₀ : q₀ B = false) (c₀ : q₀ C = false) (d₀ : q₀ D = false)
    (paired : f₀ u ≠ u) (raw_free : q₀ u = false) (mate_free : q₀ (f₀ u) = false)
    (raw_cover : ∀ i, f₀ i ≠ i → q₀ i = false → q₀ (f₀ i) = false →
        i = A ∨ i = B ∨ i = C ∨ i = D)
    (pick : Equiv.Perm V → (V → Bool) → V)
    (valid : ∀ s : I ≃ V, let f := matching f₀ s; let q := retained q₀ s
      let j := pick f q; f j ≠ j ∧ q j = false ∧ q (f j) = false) :
    2 * (univ.filter (fun s : I ≃ V => hit pick f₀ q₀ u s = true)).card = Fintype.card (I ≃ V) := by
  apply sum_conditioned f₀ q₀ (hit pick f₀ q₀ u)
  intro s
  let f := matching f₀ s
  let q := retained q₀ s
  have hs : Compatible f₀ q₀ f q s := (compatible_iff_observed f₀ q₀ f q s).mpr rfl
  have inv : ∀ v, f (f v) = v := by
    intro v
    obtain ⟨i,rfl⟩ := s.surjective v
    rw [← hs.1, ← hs.1, inv₀]
  have lift (i j : I) (h : f₀ i = j) : f (s i) = s j :=
    (hs.1 i).symm.trans (congrArg s h)
  have fab := lift A B abf
  have fba := lift B A (abf ▸ inv₀ A)
  have fcd := lift C D cdf
  have fdc := lift D C (cdf ▸ inv₀ C)
  have qa := (hs.2 A).trans a₀
  have qb := (hs.2 B).trans b₀
  have qc := (hs.2 C).trans c₀
  have qd := (hs.2 D).trans d₀
  have ab := fun e : s A = s B => ab₀ (s.injective e)
  have ac := fun e : s A = s C => ac₀ (s.injective e)
  have ad := fun e : s A = s D => ad₀ (s.injective e)
  have bc := fun e : s B = s C => bc₀ (s.injective e)
  have bd := fun e : s B = s D => bd₀ (s.injective e)
  have cd := fun e : s C = s D => cd₀ (s.injective e)
  have cover : ∀ v, f v ≠ v → q v = false → q (f v) = false →
      v = s A ∨ v = s B ∨ v = s C ∨ v = s D := by
    intro v hn hq hqf
    obtain ⟨i,rfl⟩ := s.surjective v
    have nd : f₀ i ≠ i := fun e => hn (lift i i e)
    have hi := raw_cover i nd ((hs.2 i).symm.trans hq)
      ((hs.2 (f₀ i)).symm.trans ((congrArg q (hs.1 i)).trans hqf))
    rcases hi with e | e | e | e
    · exact Or.inl (congrArg s e)
    · exact Or.inr (Or.inl (congrArg s e))
    · exact Or.inr (Or.inr (Or.inl (congrArg s e)))
    · exact Or.inr (Or.inr (Or.inr (congrArg s e)))
  obtain ⟨vj, qj, qfj⟩ := valid s
  rcases cover _ vj qj qfj with chosen | chosen | chosen | chosen
  · exact conditional_half f₀ q₀ u f q inv pick (s A) (s B) (s C) (s D)
      ab ac ad bc bd cd fab fcd chosen qa qb qc qd paired raw_free mate_free cover
  · apply conditional_half f₀ q₀ u f q inv pick (s B) (s A) (s C) (s D)
      (Ne.symm ab) bc bd ac ad cd fba fcd chosen qb qa qc qd paired raw_free mate_free
    intro v hn hv hw
    have h := cover v hn hv hw
    tauto
  · apply conditional_half f₀ q₀ u f q inv pick (s C) (s D) (s A) (s B)
      cd (Ne.symm ac) (Ne.symm bc) (Ne.symm ad) (Ne.symm bd) ab fcd fab chosen qc qd qa qb paired raw_free mate_free
    intro v hn hv hw
    have h := cover v hn hv hw
    tauto
  · apply conditional_half f₀ q₀ u f q inv pick (s D) (s C) (s A) (s B)
      (Ne.symm cd) (Ne.symm ad) (Ne.symm bd) (Ne.symm ac) (Ne.symm bc) ab fdc fab chosen qd qc qa qb paired raw_free mate_free
    intro v hn hv hw
    have h := cover v hn hv hw
    tauto

end MatchingRectangleFloor.SeedFiber


namespace MatchingRectangleFloor.TripleSockets

def alice (x : Bool) : Fin 3 := if x then 2 else 0
def bob (y : Bool) : Fin 3 := if y then 2 else 1
def mate (x : Bool) : Equiv.Perm (Fin 3) := if x then Equiv.swap 0 1 else Equiv.swap 1 2

theorem atoms : (∀ x t, mate x (mate x t) = t) ∧
    (∀ x t, mate x t = t ↔ t = alice x) ∧
    (∀ x y, alice x = bob y ↔ x = true ∧ y = true) ∧
    (∀ x y t, mate x t ≠ t → ((bob y = t ∨ bob y = mate x t) ↔ ¬ (x = true ∧ y = true))) := by
  decide

variable {K : Type} [DecidableEq K]

def matching (x : K → Bool) : Equiv.Perm (K × Fin 3) :=
  { toFun := fun p => (p.1,mate (x p.1) p.2)
    invFun := fun p => (p.1,mate (x p.1) p.2)
    left_inv := by rintro ⟨i,t⟩; exact Prod.ext rfl (atoms.1 _ _)
    right_inv := by rintro ⟨i,t⟩; exact Prod.ext rfl (atoms.1 _ _) }

def pool (y : K → Bool) (r : K) (p : K × Fin 3) := p.1 = r ∨ p.2 ≠ bob (y p.1)

theorem exposed (x y : K → Bool) (r : K) (p : K × Fin 3)
    (edge : matching x p ≠ p) (u : pool y r p) (v : pool y r (matching x p)) :
    p.1 = r ∨ x p.1 = true ∧ y p.1 = true := by
  rcases p with ⟨j,t⟩
  have act : mate (x j) t ≠ t := fun e => edge (Prod.ext rfl e)
  by_cases jr : j = r
  · exact Or.inl jr
  · right
    change j = r ∨ t ≠ bob (y j) at u
    change j = r ∨ mate (x j) t ≠ bob (y j) at v
    by_contra miss
    rcases (atoms.2.2.2 (x j) (y j) t act).mpr miss with a|b
    · exact (u.resolve_left jr) a.symm
    · exact (v.resolve_left jr) b.symm

/-- The deletion is accepted on an exposed edge exactly when that edge's
triple is the deleted one and the deleted triple is not a shared bit. -/
theorem accepts (x y : K → Bool) (r : K) (p : K × Fin 3) (edge : matching x p ≠ p) :
    ((r,bob (y r)) = p ∨ (r,bob (y r)) = matching x p) ↔
      p.1 = r ∧ ¬ (x r = true ∧ y r = true) := by
  rcases p with ⟨j,t⟩
  have act : mate (x j) t ≠ t := fun e => edge (Prod.ext rfl e)
  change (((r,bob (y r)) = (j,t)) ∨ ((r,bob (y r)) = (j,mate (x j) t))) ↔ _
  by_cases jr : j = r
  · subst j
    simpa [Prod.mk.injEq] using atoms.2.2.2 (x r) (y r) t act
  · simp [Prod.mk.injEq,jr,Ne.symm jr]

theorem disjoint_forces_accept (x y : K → Bool) (r : K) (p : K × Fin 3)
    (disj : ∀ i, ¬ (x i = true ∧ y i = true))
    (edge : matching x p ≠ p) (u : pool y r p) (v : pool y r (matching x p)) :
    (r,bob (y r)) = p ∨ (r,bob (y r)) = matching x p := by
  apply (accepts x y r p edge).mpr
  exact ⟨(exposed x y r p edge u v).resolve_right (disj _), disj _⟩

end MatchingRectangleFloor.TripleSockets

namespace MatchingRectangleFloor.RawEdges
open TripleSockets
variable {K : Type} [DecidableEq K]

def record (y : K → Bool) (r : K) (z : K × Fin 3) : Bool :=
  decide (z.1 ≠ r ∧ z.2 = bob (y z.1))

theorem free (y : K → Bool) (r : K) (z : K × Fin 3) :
    record y r z = false ↔ pool y r z := by
  by_cases a : z.1=r <;> by_cases b : z.2=bob (y z.1) <;> simp [record,pool,a,b]

/-- Every nontrivial edge in a triple consists of z and its mate, whatever
endpoint z is chosen. -/
theorem classified : ∀ x (z t : Fin 3), mate x z ≠ z → mate x t ≠ t →
    t = z ∨ t = mate x z := by decide

/-- On a unique-intersection input and a deletion away from the intersection,
supply the raw four-edge-endpoint inputs of SeedFiber.half_of_raw_edges. -/
theorem exactly_two (x y : K → Bool) (r s : K) (rs : r ≠ s)
    (one : ∀ i, (x i = true ∧ y i = true) ↔ i=s) :
    let f := matching x; let q := record y r; let u := (r,bob (y r))
    ∃ B C D : K × Fin 3, u ≠ B ∧ u ≠ C ∧ u ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D ∧
      f u = B ∧ f C = D ∧ q u = false ∧ q B = false ∧ q C = false ∧ q D = false ∧
      ∀ p, f p ≠ p → q p = false → q (f p) = false → p=u ∨ p=B ∨ p=C ∨ p=D := by
  let f := matching x
  let q := record y r
  let u := (r,bob (y r))
  let C := (s,(1:Fin 3))
  change ∃ B C' D, u ≠ B ∧ u ≠ C' ∧ u ≠ D ∧ B ≠ C' ∧ B ≠ D ∧ C' ≠ D ∧
    f u = B ∧ f C' = D ∧ q u = false ∧ q B = false ∧ q C' = false ∧ q D = false ∧ _
  have bad : ¬ (x r = true ∧ y r = true) := fun h => rs ((one r).mp h)
  obtain ⟨xs,ys⟩ := (one s).mpr rfl
  have actR : mate (x r) (bob (y r)) ≠ bob (y r) := by
    intro eq
    exact bad ((atoms.2.2.1 _ _).mp ((atoms.2.1 _ _).mp eq).symm)
  have actS : mate (x s) 1 ≠ 1 := by rw [xs]; decide
  have same (p : K × Fin 3) : (f p).1=p.1 := rfl
  refine ⟨f u,C,f C,?_,?_,?_,?_,?_,?_,rfl,rfl,?_,?_,?_,?_,?_⟩
  · intro h; exact actR (congrArg Prod.snd h).symm
  · intro h; exact rs (congrArg Prod.fst h)
  · intro h; exact rs (congrArg Prod.fst h)
  · intro h; exact rs (congrArg Prod.fst h)
  · intro h; exact rs (congrArg Prod.fst h)
  · intro h; exact actS (congrArg Prod.snd h).symm
  · exact (free y r _).mpr (Or.inl rfl)
  · exact (free y r _).mpr (Or.inl rfl)
  · apply (free y r _).mpr
    right
    change (1:Fin 3) ≠ bob (y s)
    rw [ys]; decide
  · apply (free y r _).mpr
    right
    change mate (x s) 1 ≠ bob (y s)
    rw [xs,ys]; decide
  · intro p active qa qb
    have e := exposed x y r p active ((free y r p).mp qa) ((free y r (f p)).mp qb)
    rcases p with ⟨j,t⟩
    have act : mate (x j) t ≠ t := fun h => active (Prod.ext rfl h)
    rcases e with jr | common
    · change j=r at jr
      subst j
      rcases classified (x r) (bob (y r)) t actR act with h|h
      · exact Or.inl (Prod.ext rfl h)
      · exact Or.inr (Or.inl (Prod.ext rfl h))
    · have eq := (one j).mp common
      subst j
      rcases classified (x s) 1 t actS act with h|h
      · exact Or.inr (Or.inr (Or.inl (Prod.ext rfl h)))
      · exact Or.inr (Or.inr (Or.inr (Prod.ext rfl h)))

end MatchingRectangleFloor.RawEdges

namespace MatchingRectangleFloor.UniqueInput
open Finset
variable {K V : Type} [Fintype K] [Fintype V] [DecidableEq K] [DecidableEq V]

abbrev Seed (K V : Type) := K × Fin 3 ≃ V

def accepts (x y : K → Bool) (pick : Equiv.Perm V → (V → Bool) → V)
    (r : K) (e : Seed K V) : Bool :=
  SeedFiber.hit pick (TripleSockets.matching x) (RawEdges.record y r)
    (r,TripleSockets.bob (y r)) e

abbrev Valid (x y : K → Bool) (pick : Equiv.Perm V → (V → Bool) → V) :=
  ∀ r (e : Seed K V), let f := SeedFiber.matching (TripleSockets.matching x) e
    let q := SeedFiber.retained (RawEdges.record y r) e
    let j := pick f q; f j ≠ j ∧ q j = false ∧ q (f j) = false

theorem away (x y : K → Bool) (pick : Equiv.Perm V → (V → Bool) → V) (valid : Valid x y pick)
    (r s : K) (rs : r ≠ s) (one : ∀ i, (x i = true ∧ y i = true) ↔ i=s) :
    2 * (univ.filter (fun e : Seed K V => accepts x y pick r e = true)).card =
      Fintype.card (Seed K V) := by
  let f := TripleSockets.matching x
  let q := RawEdges.record y r
  let u := (r,TripleSockets.bob (y r))
  have inv (i : K × Fin 3) : f (f i) = i := by
    rcases i with ⟨j,t⟩
    exact Prod.ext rfl (TripleSockets.atoms.1 (x j) t)
  obtain ⟨B,C,D,ab,ac,ad,bc,bd,cd,fab,fcd,qa,qb,qc,qd,cover⟩ :=
    RawEdges.exactly_two x y r s rs one
  change 2 * (univ.filter (fun e : Seed K V => SeedFiber.hit pick f q u e = true)).card = _
  apply SeedFiber.half_of_raw_edges f q inv u u B C D ab ac ad bc bd cd fab fcd qa qb qc qd
  · intro eq
    exact ab (eq.symm.trans fab)
  · exact qa
  · exact fab ▸ qb
  · exact cover
  · exact valid r

theorem at_intersection (x y : K → Bool) (pick : Equiv.Perm V → (V → Bool) → V)
    (valid : Valid x y pick) (s : K) (xs : x s = true) (ys : y s = true)
    (e : Seed K V) : accepts x y pick s e = false := by
  let f₀ := TripleSockets.matching x
  let q₀ := RawEdges.record y s
  let u := (s,TripleSockets.bob (y s))
  let f := SeedFiber.matching f₀ e
  let j := pick f (SeedFiber.retained q₀ e)
  have fixed : f₀ u = u := by
    change (s,TripleSockets.mate (x s) (TripleSockets.bob (y s))) = (s,TripleSockets.bob (y s))
    rw [xs,ys]
    exact congrArg (fun t : Fin 3 => (s,t)) (by decide : TripleSockets.mate true (TripleSockets.bob true) = TripleSockets.bob true)
  have fixed' : f (e u) = e u := by
    change e (f₀ (e.symm (e u))) = e u
    rw [e.symm_apply_apply, fixed]
  have active : f j ≠ j := (valid s e).1
  have no : ¬ (e u = j ∨ e u = f j) := by
    rintro (eq | eq)
    · exact active (by simpa only [eq] using fixed')
    · have h : e u = j := f.injective (fixed'.trans eq)
      exact active (by simpa only [h] using fixed')
  change decide (e u = j ∨ e u = f j) = false
  simp [no]

/-- At fixed input with its unique intersection s, the exact number of accepting
(index, relabeling) pairs, written as a sum over indices, is (k-1)|Seed|/2. -/
theorem one_intersection (x y : K → Bool) (pick : Equiv.Perm V → (V → Bool) → V)
    (valid : Valid x y pick) (s : K)
    (one : ∀ i, (x i = true ∧ y i = true) ↔ i=s) :
    2 * (∑ r : K, (univ.filter (fun e : Seed K V => accepts x y pick r e = true)).card) =
      (Fintype.card K-1) * Fintype.card (Seed K V) := by
  let tally (r : K) := (univ.filter (fun e : Seed K V => accepts x y pick r e = true)).card
  change 2 * (∑ r, tally r) = _
  obtain ⟨xs,ys⟩ := (one s).mpr rfl
  have zero : tally s = 0 := by simp [tally,at_intersection x y pick valid s xs ys]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ s), zero, Nat.add_zero, Finset.mul_sum]
  calc
    _ = ∑ _r ∈ (univ.erase s), Fintype.card (Seed K V) := by
      apply Finset.sum_congr rfl
      intro r hr
      exact away x y pick valid r s (Finset.ne_of_mem_erase hr) one
    _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ s)]

end MatchingRectangleFloor.UniqueInput

namespace MatchingRectangleFloor.UniqueInput
open Finset
variable {K V : Type} [Fintype K] [Fintype V] [DecidableEq K] [DecidableEq V]

theorem disjoint (x y : K → Bool) (pick : Equiv.Perm V → (V → Bool) → V)
    (valid : Valid x y pick) (disj : ∀ i, ¬ (x i = true ∧ y i = true))
    (r : K) (e : Seed K V) : accepts x y pick r e = true := by
  let f₀ := TripleSockets.matching x
  let q₀ := RawEdges.record y r
  let f := SeedFiber.matching f₀ e
  let q := SeedFiber.retained q₀ e
  let j := pick f q
  let p := e.symm j
  have ep : e p = j := e.apply_symm_apply j
  have mate : e (f₀ p) = f j := rfl
  obtain ⟨active, qj, qfj⟩ := valid r e
  have active₀ : f₀ p ≠ p := fun h => active (mate.symm.trans ((congrArg e h).trans ep))
  have free_p : q₀ p = false := qj
  have free_mate : q₀ (f₀ p) = false := by
    change q₀ (e.symm (e (f₀ p))) = false at qfj
    simpa only [e.symm_apply_apply] using qfj
  obtain h | h := TripleSockets.disjoint_forces_accept x y r p disj active₀
    ((RawEdges.free y r p).mp free_p) ((RawEdges.free y r (f₀ p)).mp free_mate)
  · change decide (_ ∨ _) = true
    exact decide_eq_true (Or.inl ((congrArg e h).trans ep))
  · change decide (_ ∨ _) = true
    exact decide_eq_true (Or.inr ((congrArg e h).trans mate))

theorem pair_count (x y : K → Bool) (pick : Equiv.Perm V → (V → Bool) → V)
    (valid : Valid x y pick) (s : K) (one : ∀ i, (x i = true ∧ y i = true) ↔ i=s) :
    2 * (univ.filter (fun z : K × Seed K V => accepts x y pick z.1 z.2 = true)).card =
      (Fintype.card K-1) * Fintype.card (Seed K V) := by
  simpa only [Finset.card_filter, Fintype.sum_prod_type] using one_intersection x y pick valid s one

end MatchingRectangleFloor.UniqueInput


namespace MatchingRectangleFloor.SeedAverage
open Finset

/-- Per-input exact counting for the matching reduction gives a single
public seed working simultaneously for the entire unique-input distribution. -/
theorem deterministic_seed {S X : Type} [Fintype S] [Nonempty S] (unique : Finset X)
    (accept : S → X → Bool)
    (half : ∀ x∈unique, 2*(univ.filter (fun s => accept s x = true)).card ≤ Fintype.card S) :
    ∃ s, 2*(unique.filter (fun x => accept s x = true)).card ≤ unique.card := by
  by_contra h
  push_neg at h
  have large : Fintype.card S*unique.card <
      ∑ s, 2*(unique.filter (fun x => accept s x = true)).card := by
    have := Finset.sum_lt_sum_of_nonempty (s:=univ) Finset.univ_nonempty (fun s _ => h s)
    simpa [Nat.mul_comm] using this
  have small : (∑ x∈unique,2*(univ.filter (fun s => accept s x = true)).card) ≤
      Fintype.card S*unique.card := by
    have := sum_le_sum (s:=unique) (fun x hx => half x hx)
    simpa [Nat.mul_comm] using this
  have same : (∑ s, 2*(unique.filter (fun x => accept s x = true)).card) =
      ∑ x∈unique, 2*(univ.filter (fun s => accept s x = true)).card := by
    simp only [card_filter,mul_sum]
    rw [sum_comm]
  omega

end MatchingRectangleFloor.SeedAverage

namespace MatchingRectangleFloor.UniqueInput
open Finset
variable {K V : Type} [Fintype K] [Fintype V] [DecidableEq K] [DecidableEq V]
  [Nonempty K] [Nonempty (Seed K V)]

/-- The test labels may represent distinct inputs or repeated copies of the same input.
One fixed seed accepts all disjoint boards on which the selector is valid, and
at most half the selected multiset of uniquely intersecting boards. -/
theorem one_seed {X : Type} (sample : Finset X) (left right : X → K → Bool)
    (pick : Equiv.Perm V → (V → Bool) → V)
    (valid : ∀ a ∈ sample, Valid (left a) (right a) pick)
    (one : ∀ a ∈ sample, ∃ s, ∀ i, (left a i = true ∧ right a i = true) ↔ i=s) :
    ∃ z : K × Seed K V,
      (∀ (x y : K → Bool), Valid x y pick → (∀ i, ¬ (x i = true ∧ y i = true)) →
          accepts x y pick z.1 z.2 = true) ∧
      2 * (sample.filter (fun a => accepts (left a) (right a) pick z.1 z.2 = true)).card ≤ sample.card := by
  let test (z : K × Seed K V) (a : X) := accepts (left a) (right a) pick z.1 z.2
  obtain ⟨z,hz⟩ := SeedAverage.deterministic_seed sample test (by
    intro a ha
    obtain ⟨s,hs⟩ := one a ha
    change 2 * (univ.filter (fun z : K × Seed K V => accepts (left a) (right a) pick z.1 z.2 = true)).card ≤ _
    rw [pair_count (left a) (right a) pick (valid a ha) s hs,Fintype.card_prod]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  exact ⟨z,fun x y hv hd => disjoint x y pick hv hd z.1 z.2,hz⟩

end MatchingRectangleFloor.UniqueInput

namespace MatchingRectangleFloor.MatchBoard
open Finset TripleSockets
variable {K : Type} [DecidableEq K] [Fintype K]

def retained (y : K → Bool) (r : K) : Finset (K × Fin 3) :=
  (univ.erase r).image (fun j => (j,bob (y j)))

theorem retained_card (y : K → Bool) (r : K) :
    (retained y r).card + 1 = Fintype.card K := by
  have inj : Function.Injective (fun j => (j,bob (y j))) := fun _ _ h => congrArg Prod.fst h
  have pos : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨r⟩
  rw [retained,card_image_of_injective _ inj,card_erase_of_mem (mem_univ _),card_univ]
  omega

theorem pool_mem (y : K → Bool) (r : K) (z : K × Fin 3) :
    z∈(retained y r)ᶜ ↔ pool y r z := by
  rcases z with ⟨j,t⟩
  by_cases jr : j = r <;> by_cases jt : t = bob (y j) <;>
    simp_all [pool,retained,Prod.mk.injEq,eq_comm]

theorem pool_card (y : K → Bool) (r : K) :
    ((retained y r)ᶜ).card = 2*Fintype.card K+1 := by
  have hr := retained_card y r
  rw [card_compl,Fintype.card_prod,Fintype.card_fin]
  omega

def fixed_equiv (x : K → Bool) : {p // matching x p = p} ≃ K where
  toFun p := p.val.1
  invFun j := ⟨(j,alice (x j)),Prod.ext rfl ((atoms.2.1 _ _).mpr rfl)⟩
  left_inv := by
    rintro ⟨⟨j,t⟩,h⟩
    apply Subtype.ext
    change (j,alice (x j)) = (j,t)
    exact Prod.ext rfl (((atoms.2.1 _ _).mp (congrArg Prod.snd h)).symm)
  right_inv := by intro j; rfl

/-- A raw involution and the same involution after a public relabeling
have equally many fixed points. Completion can thus be chosen as a function
of the physical f alone, avoiding a seed-dependent splitting of the fiber. -/
def fixed_transport {R V : Type} (e : R ≃ V) (m : Equiv.Perm R) (f : Equiv.Perm V)
    (commute : ∀ r, e (m r) = f (e r)) : {r // m r = r} ≃ {v // f v = v} where
  toFun r := ⟨e r, (commute r).symm.trans (congrArg e r.property)⟩
  invFun v := ⟨e.symm v, e.injective (by rw [commute,e.apply_symm_apply]; exact v.property)⟩
  left_inv := by intro r; apply Subtype.ext; simp
  right_inv := by intro v; apply Subtype.ext; simp

/-- Transport the exact crossing hypothesis and answer along an arbitrary
public ground equivalence, in particular from the padded board into Fin m. -/
theorem relabel_game {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {L : Type} (e : U ≃ V)
    (leaf : Equiv.Perm V → Finset V × Finset V → L) (ans : L → V)
    (rect : ∀ a b (p q : Finset V × Finset V), p.1.card+p.2.card=Fintype.card V+1 →
      q.1.card+q.2.card=Fintype.card V+1 → leaf a p=leaf b q → leaf a q=leaf a p)
    (answer : ∀ a (p : Finset V × Finset V), p.1.card+p.2.card=Fintype.card V+1 →
        ans (leaf a p)∈p.1 ∧ a (ans (leaf a p))∈p.2) :
    ∃ (l : Equiv.Perm U → Finset U × Finset U → L) (s : L → U),
      (∀ a b (p q : Finset U × Finset U), p.1.card+p.2.card=Fintype.card U+1 →
        q.1.card+q.2.card=Fintype.card U+1 → l a p=l b q → l a q=l a p) ∧
      (∀ a (p : Finset U × Finset U), p.1.card+p.2.card=Fintype.card U+1 →
        s (l a p)∈p.1 ∧ a (s (l a p))∈p.2) := by
  let c (p : Finset U × Finset U) := (p.1.map e.toEmbedding,p.2.map e.toEmbedding)
  let t (a : Equiv.Perm U) := (e.symm.trans a).trans e
  have hc (p : Finset U × Finset U) (v : p.1.card+p.2.card=Fintype.card U+1) :
      (c p).1.card+(c p).2.card=Fintype.card V+1 := by
    simpa [c,← Fintype.card_congr e] using v
  refine ⟨fun a p => leaf (t a) (c p),fun i => e.symm (ans i),?_,?_⟩
  · intro a b p q hp hq eq
    exact rect _ _ _ _ (hc p hp) (hc q hq) eq
  · intro a p hp
    obtain ⟨x,y⟩ := answer (t a) (c p) (hc p hp)
    obtain ⟨z,hz,he⟩ := mem_map.mp x
    have link : e.symm (ans (leaf (t a) (c p))) = z := by rw [← he]; simp
    change e.symm (ans (leaf (t a) (c p))) ∈ p.1 ∧ a (e.symm (ans (leaf (t a) (c p)))) ∈ p.2
    rw [link]
    refine ⟨hz,?_⟩
    obtain ⟨z',hz',e'⟩ := mem_map.mp y
    have eq : z' = a z := e.injective (by simpa [t,link] using e')
    exact eq ▸ hz'

end MatchingRectangleFloor.MatchBoard

namespace MatchingRectangleFloor.PhysicalPairing
open Finset
variable {R D P : Type} [DecidableEq R]
abbrev V (R D P : Type) := R ⊕ (D ⊕ P)

/-- Pair the fixed points of the real involution to the dummies, and keep
all padding points fixed. The choice of g can depend on the real matching alone. -/
def hop (f : Equiv.Perm R) (g : {z // f z = z} ≃ D) : V R D P → V R D P
  | .inl r => if h : f r = r then .inr (.inl (g ⟨r,h⟩)) else .inl (f r)
  | .inr (.inl d) => .inl (g.symm d).val
  | .inr (.inr p) => .inr (.inr p)

theorem twice (f : Equiv.Perm R) (hinv : ∀ r, f (f r) = r)
    (g : {z // f z = z} ≃ D) (z : V R D P) : hop f g (hop f g z) = z := by
  rcases z with r | d
  · by_cases eq : f r = r
    · simp [hop,eq]
    · have h : f (f r) ≠ f r := fun t => eq (f.injective t)
      simp [hop,eq,Ne.symm eq,hinv]
  · rcases d with d|p
    · simp [hop,(g.symm d).property]
    · rfl

def permutation (f : Equiv.Perm R) (hinv : ∀ r, f (f r) = r)
    (g : {z // f z = z} ≃ D) : Equiv.Perm (V R D P) :=
  { toFun := hop f g, invFun := hop f g, left_inv := twice f hinv g, right_inv := twice f hinv g }

/-- The actual two sets queried on the two shores. U is the real pool left
after removing the retained markers. -/
def left [Fintype P] (U : Finset R) (w : R) : Finset (V R D P) :=
  (U.erase w).disjSum ((∅ : Finset D).disjSum (univ : Finset P))
def right (U : Finset R) : Finset (V R D P) := U.disjSum (∅ : Finset (D ⊕ P))

theorem exact_shores [Fintype P] (U : Finset R) (w : R) (hw : w∈U)
    (k : ℕ) (u : U.card = 2*k+1) :
    (left (D:=D) (P:=P) U w).card + (right (D:=D) (P:=P) U).card =
      4*k+Fintype.card P+1 := by
  simp [left,right,Finset.card_erase_of_mem hw,u]
  <;> omega

/-- Every valid returned index and its mate are real uncovered points of a
nontrivial real edge. Dummy edges and padding fixed points cannot be returned. -/
theorem valid_edge [Fintype P] (f : Equiv.Perm R) (g : {z // f z = z} ≃ D)
    (U : Finset R) (w : R) (z : V R D P)
    (hz : z∈left U w) (hy : hop f g z∈right U) :
    ∃ r : R, z = Sum.inl r ∧ f r ≠ r ∧ r∈U ∧ f r∈U := by
  rcases z with r|d
  · have l : r∈U.erase w := by simpa [left] using hz
    by_cases h : f r = r
    · simp [hop,h,right] at hy
    · have y : f r∈U := by simpa [hop,h,right] using hy
      exact ⟨r,rfl,h,(mem_erase.mp l).2,y⟩
  · rcases d with d|p
    · simp [left] at hz
    · simp [hop,right] at hy

end MatchingRectangleFloor.PhysicalPairing

namespace MatchingRectangleFloor.PhysicalSelector
open Finset PhysicalPairing
variable {R D P : Type} [Fintype R] [DecidableEq R] [Nonempty R] [Fintype D] [Fintype P]
variable {L : Type}

noncomputable def row (f : Equiv.Perm R) : Equiv.Perm (V R D P) := by
  classical
  exact if h : (∀ r, f (f r)=r) ∧ Fintype.card {r // f r = r} = Fintype.card D then
    permutation f h.1 (Fintype.equivOfCardEq h.2) else Equiv.refl _

def pool (q : R → Bool) : Finset R := univ.filter (fun r => q r = false)

noncomputable def w (q : R → Bool) : R := by
  classical
  exact if h : (pool q).Nonempty then h.choose else Classical.choice inferInstance

theorem mem_w (q : R → Bool) (h : (pool q).Nonempty) : w q∈pool q := by
  simpa [w,h] using h.choose_spec

noncomputable def col (q : R → Bool) : Finset (V R D P) × Finset (V R D P) :=
  (left (pool q) (w q),right (pool q))

/-- The selected real endpoint is computed just from the physical real
matching and marker record. The original leaf map and ans are fixed.
The same selector therefore works on every labeling in a conditional fiber. -/
noncomputable def pick
    (leaf : Equiv.Perm (V R D P) → Finset (V R D P) × Finset (V R D P) → L)
    (ans : L → V R D P) (f : Equiv.Perm R) (q : R → Bool) : R :=
  match ans (leaf (row f) (col q)) with
  | .inl r => r
  | .inr _ => Classical.choice inferInstance

theorem valid
    (leaf : Equiv.Perm (V R D P) → Finset (V R D P) × Finset (V R D P) → L)
    (ans : L → V R D P) (f : Equiv.Perm R) (q : R → Bool)
    (inv : ∀ r, f (f r)=r) (gcard : Fintype.card {r // f r=r} = Fintype.card D)
    (k : ℕ) (u : (pool q).card=2*k+1)
    (answer : ∀ π (b : Finset (V R D P) × Finset (V R D P)),
      b.1.card+b.2.card = 4*k+Fintype.card P+1 →
      ans (leaf π b)∈b.1 ∧ π (ans (leaf π b))∈b.2) :
    let j := pick leaf ans f q
    (ans (leaf (row f) (col q)) = Sum.inl j) ∧ f j ≠ j ∧ q j = false ∧ q (f j)=false := by
  classical
  have nonempty : (pool q).Nonempty := card_pos.mp (by omega)
  have both := answer (row f) (col q)
    (exact_shores (D:=D) (P:=P) (pool q) (w q) (mem_w q nonempty) k u)
  let z := ans (leaf (row f) (col q))
  have hz : z∈left (pool q) (w q) := both.1
  let g : {r // f r=r} ≃ D := Fintype.equivOfCardEq gcard
  have hy : hop f g z ∈ right (pool q) := by
    have h := both.2
    change row f z∈right (pool q) at h
    simpa [row,show (∀ r, f (f r)=r) ∧ Fintype.card {r // f r=r} = Fintype.card D from ⟨inv,gcard⟩,
      permutation,g] using h
  obtain ⟨r,er,act,qr,qf⟩ := valid_edge f g (pool q) (w q) z hz hy
  have sel : pick leaf ans f q = r := by
    have eq : ans (leaf (row f) (col q)) = Sum.inl r := er
    simp [pick,eq]
  dsimp only
  rw [sel]
  exact ⟨er,act,(mem_filter.mp qr).2,(mem_filter.mp qf).2⟩

end MatchingRectangleFloor.PhysicalSelector

namespace MatchingRectangleFloor.BoardInput
open Finset
variable {K V P L : Type} [Fintype K] [DecidableEq K] [Fintype V] [DecidableEq V] [Nonempty V] [Fintype P]
abbrev Board (K V P : Type) := PhysicalPairing.V V K P

/-- An arbitrary valid answer function on the padded board yields the fixed
physical selector, valid on all original bit inputs and all public seeds. -/
theorem valid (leaf : Equiv.Perm (Board K V P) → Finset (Board K V P) × Finset (Board K V P) → L)
    (ans : L → Board K V P)
    (answer : ∀ π (b : Finset (Board K V P) × Finset (Board K V P)),
      b.1.card+b.2.card = 4*Fintype.card K+Fintype.card P+1 →
      ans (leaf π b)∈b.1 ∧ π (ans (leaf π b))∈b.2)
    (x y : K → Bool) (r : K) (e : K×Fin 3 ≃ V) :
    let f := (e.symm.trans (TripleSockets.matching x)).trans e
    let q := fun i => RawEdges.record y r (e.symm i)
    let j := PhysicalSelector.pick leaf ans f q
    (ans (leaf (PhysicalSelector.row f) (PhysicalSelector.col q))=Sum.inl j) ∧
      f j ≠ j ∧ q j = false ∧ q (f j)=false := by
  classical
  let m := TripleSockets.matching x
  let f := (e.symm.trans m).trans e
  let q := fun i => RawEdges.record y r (e.symm i)
  have tr (z : K×Fin 3) : e (m z)=f (e z) := by simp [f]
  have invol (z : K×Fin 3) : m (m z)=z := by
    rcases z with ⟨i,t⟩
    exact Prod.ext rfl (TripleSockets.atoms.1 _ _)
  have inv (v : V) : f (f v)=v := by
    obtain ⟨z,rfl⟩ := e.surjective v
    rw [← tr, ← tr,invol]
  have gcard : Fintype.card {v // f v=v}=Fintype.card K := by
    have card := Fintype.card_congr (MatchBoard.fixed_transport e m f tr)
    exact card.symm.trans (Fintype.card_congr (MatchBoard.fixed_equiv x))
  have eq : PhysicalSelector.pool q = ((MatchBoard.retained y r)ᶜ).map e.toEmbedding := by
    ext v
    obtain ⟨z,rfl⟩ := e.surjective v
    simp [q,PhysicalSelector.pool,RawEdges.free]
    simpa only [Finset.mem_compl] using (MatchBoard.pool_mem y r z).symm
  have u : (PhysicalSelector.pool q).card=2*Fintype.card K+1 := by
    rw [eq,card_map,MatchBoard.pool_card]
  exact PhysicalSelector.valid leaf ans f q inv gcard _ u answer

end MatchingRectangleFloor.BoardInput



namespace MatchingRectangleFloor.FixedSeed

/-- A fixed seed converts a leaf into at most three disjoint accepting
rectangles. Bob supplies a three-way label telling which marked point was
removed. Once fixed, testing whether it is an endpoint is Alice-local. -/
theorem pullback {X Y R C L V : Type} [DecidableEq L] [DecidableEq V]
    (row : X → R) (col : Y → C) (leaf : R → C → L) (label : Y → Fin 3)
    (removed : Fin 3 → V) (leftEnd : L → V) (rightEnd : R → L → V)
    (rect : ∀ a b c e, leaf a c = leaf b e → leaf a e = leaf a c) :
    ∃ (U : L × Fin 3 → Set X) (W : L × Fin 3 → Set Y),
      (∀ x y, (removed (label y) = leftEnd (leaf (row x) (col y)) ∨
        removed (label y) = rightEnd (row x) (leaf (row x) (col y))) ↔
        ∃ k, x∈U k ∧ y∈W k) ∧
      (∀ k j x y, x∈U k → y∈W k → x∈U j → y∈W j → k=j) := by
  let U := fun k : L × Fin 3 => { x : X | (∃ y, leaf (row x) (col y)=k.1) ∧
    (removed k.2 = leftEnd k.1 ∨ removed k.2 = rightEnd (row x) k.1) }
  let W := fun k : L × Fin 3 => { y : Y | (∃ x, leaf (row x) (col y)=k.1) ∧ label y=k.2 }
  have get {k : L × Fin 3} {x : X} {y : Y} (ux : x∈U k) (wy : y∈W k) :
      leaf (row x) (col y) = k.1 := by
    obtain ⟨⟨a,ha⟩,_⟩ := ux
    obtain ⟨⟨b,hb⟩,_⟩ := wy
    exact (rect _ _ _ _ (ha.trans hb.symm)).trans ha
  refine ⟨U,W,?_,?_⟩
  · intro x y
    constructor
    · intro ok
      exact ⟨(leaf (row x) (col y),label y), ⟨⟨y,rfl⟩,ok⟩, ⟨⟨x,rfl⟩,rfl⟩⟩
    · rintro ⟨k,ux,wy⟩
      have h := get ux wy
      rw [h,show label y=k.2 from wy.2]
      exact ux.2
  · intro k j x y uk wk uj wj
    exact Prod.ext ((get uk wk).symm.trans (get uj wj)) (wk.2.symm.trans wj.2)

/-- Conditional on the fixed matching and deleted marker pool, this involution
interchanges the returned edge's two endpoints with the other edge's endpoints.
This yields the exact one-half bound under uniform sampling of the four points. -/
theorem four_endpoints {V : Type} [DecidableEq V] (a b c d : V)
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d) :
    (([a,b,c,d].filter (fun u => decide (u=a ∨ u=b))).length = 2) ∧
    (([a,b,c,d].filter (fun u => decide (u=c ∨ u=d))).length = 2) := by
  simp [ab,ac,ad,bc,bd,cd,Ne.symm ab,Ne.symm ac,Ne.symm ad,Ne.symm bc,Ne.symm bd,Ne.symm cd]

end MatchingRectangleFloor.FixedSeed

namespace MatchingRectangleFloor.RectangleSeed
open Finset BoardInput
variable {K V P L : Type} [Fintype K] [DecidableEq K] [Nonempty K]
  [Fintype V] [DecidableEq V] [Nonempty V] [Fintype P]
  [Nonempty (UniqueInput.Seed K V)] [DecidableEq L]

theorem column_size (y : K → Bool) (r : K) (e : UniqueInput.Seed K V) :
    let q := SeedFiber.retained (RawEdges.record y r) e
    let b := PhysicalSelector.col (D:=K) (P:=P) q
    b.1.card+b.2.card = 4*Fintype.card K+Fintype.card P+1 := by
  classical
  let q := SeedFiber.retained (RawEdges.record y r) e
  have eq : PhysicalSelector.pool q = ((MatchBoard.retained y r)ᶜ).map e.toEmbedding := by
    ext v
    obtain ⟨z,rfl⟩ := e.surjective v
    simp [q,SeedFiber.retained,PhysicalSelector.pool,RawEdges.free]
    simpa only [Finset.mem_compl] using (MatchBoard.pool_mem y r z).symm
  have u : (PhysicalSelector.pool q).card=2*Fintype.card K+1 := by
    rw [eq,card_map,MatchBoard.pool_card]
  have ne : (PhysicalSelector.pool q).Nonempty := card_pos.mp (by omega)
  exact PhysicalPairing.exact_shores _ _ (PhysicalSelector.mem_w q ne) _ u

/-- On any finite sample of uniquely intersecting inputs, an arbitrary valid matching
leaf partition induces at most three pairwise disjoint accepting rectangles per leaf.
Every disjoint input is accepted, and at most half the unique sample is accepted. -/
theorem rectangles {X : Type} (sample : Finset X) (left right : X → K → Bool)
    (one : ∀ a ∈ sample, ∃ s, ∀ i, (left a i = true ∧ right a i = true) ↔ i=s)
    (leaf : Equiv.Perm (Board K V P) → Finset (Board K V P) × Finset (Board K V P) → L)
    (ans : L → Board K V P)
    (rect : ∀ a b (p q : Finset (Board K V P) × Finset (Board K V P)),
      p.1.card+p.2.card = 4*Fintype.card K+Fintype.card P+1 →
      q.1.card+q.2.card = 4*Fintype.card K+Fintype.card P+1 →
      leaf a p=leaf b q → leaf a q=leaf a p)
    (answer : ∀ π (b : Finset (Board K V P) × Finset (Board K V P)),
      b.1.card+b.2.card = 4*Fintype.card K+Fintype.card P+1 →
      ans (leaf π b)∈b.1 ∧ π (ans (leaf π b))∈b.2) :
    ∃ (hit : (K → Bool) → (K → Bool) → Bool) (U W : L × Fin 3 → Set (K → Bool)),
      (∀ x y, (∀ i, ¬ (x i = true ∧ y i = true)) → hit x y = true) ∧
      2 * (sample.filter (fun a => hit (left a) (right a) = true)).card ≤ sample.card ∧
      (∀ x y, hit x y = true ↔ ∃ k, x∈U k ∧ y∈W k) ∧
      (∀ k j x y, x∈U k → y∈W k → x∈U j → y∈W j → k=j) := by
  classical
  let pick := PhysicalSelector.pick leaf ans
  have valid (x y : K → Bool) : UniqueInput.Valid x y pick := fun r e =>
    (BoardInput.valid leaf ans answer x y r e).2
  obtain ⟨⟨r,e⟩,all,half⟩ := UniqueInput.one_seed sample left right pick (fun a _ => valid _ _) one
  let f (x : K → Bool) := SeedFiber.matching (TripleSockets.matching x) e
  let q (y : K → Bool) := SeedFiber.retained (RawEdges.record y r) e
  let board (y : K → Bool) := PhysicalSelector.col (D:=K) (P:=P) (q y)
  let ell (x y : K → Bool) := leaf (PhysicalSelector.row (f x)) (board y)
  let endpoint (l : L) : V := match ans l with
    | .inl v => v
    | .inr _ => Classical.choice inferInstance
  let erased (t : Fin 3) := e (r,t)
  let tag (y : K → Bool) := TripleSockets.bob (y r)
  have cross (a b c d : K → Bool) (h : ell a c = ell b d) : ell a d = ell a c :=
    rect _ _ _ _ (column_size (P:=P) c r e) (column_size (P:=P) d r e) h
  obtain ⟨U,W,hits,dj⟩ := FixedSeed.pullback (id : (K → Bool) → _) (id : (K → Bool) → _)
    ell tag erased endpoint (fun x l => f x (endpoint l)) cross
  refine ⟨fun x y => UniqueInput.accepts x y pick r e,U,W,fun x y h => all x y (valid x y) h,half,?_,dj⟩
  intro x y
  have ep : endpoint (ell x y) = pick (f x) (q y) := by
    have lift := (BoardInput.valid leaf ans answer x y r e).1
    change ans (ell x y) = Sum.inl (pick (f x) (q y)) at lift
    dsimp only [endpoint]
    rw [lift]
  simp only [UniqueInput.accepts,SeedFiber.hit,decide_eq_true_eq]
  have h := hits x y
  change (erased (tag y) = endpoint (ell x y) ∨ erased (tag y) = f x (endpoint (ell x y))) ↔ _ at h
  rw [ep] at h
  exact h

end MatchingRectangleFloor.RectangleSeed


namespace MatchingRectangleFloor.PartitionMass
open Finset

def count {P : Type} [Fintype P] (b : P → Bool) : ℕ := (univ.filter (fun p => b p=true)).card

theorem sum_count {P I : Type} [Fintype P] [Fintype I] (hit : P → I → Bool) :
    (∑ i, count (fun p => hit p i)) = ∑ p, count (hit p) := by
  simp only [count,card_filter]
  rw [sum_comm]

/-- A disjoint family of accepting rectangles has the same total mass as its
accepted predicate. Only pairwise disjointness and coverage are used. -/
theorem counted {P I : Type} [Fintype P] [Fintype I]
    (good : P → Bool) (hit : P → I → Bool)
    (cover : ∀ p, good p=true ↔ ∃ i, hit p i=true)
    (disj : ∀ p i j, hit p i=true → hit p j=true → i=j) :
    (∑ i, count (fun p => hit p i)) = count good := by
  classical
  rw [sum_count]
  unfold count
  rw [card_filter]
  apply sum_congr rfl
  intro p _
  by_cases gp : good p=true
  · obtain ⟨i,hi⟩ := (cover p).mp gp
    have eq : univ.filter (fun j => hit p j=true)={i} := by
      ext j
      constructor
      · intro h
        exact mem_singleton.mpr (disj p _ _ (mem_filter.mp h).2 hi)
      · intro h
        have := mem_singleton.mp h
        simpa [this] using hi
    simp [eq,gp]
  · have eq : univ.filter (fun j => hit p j=true)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j h
      exact gp ((cover p).mpr ⟨j,(mem_filter.mp h).2⟩)
    simp [eq,gp]

def prob {P : Type} [Fintype P] (b : P → Bool) : ℚ := count b/Fintype.card P

theorem normalized {P I : Type} [Fintype P] [Fintype I]
    (good : P → Bool) (hit : P → I → Bool)
    (cover : ∀ p, good p=true ↔ ∃ i, hit p i=true)
    (disj : ∀ p i j, hit p i=true → hit p j=true → i=j) :
    (∑ i, prob (fun p => hit p i)) = prob good := by
  unfold prob
  rw [← sum_div,← Nat.cast_sum,counted good hit cover disj]

end MatchingRectangleFloor.PartitionMass


namespace MatchingRectangleFloor

/-- A rectangle covering two forced-answer entries can be crossed in the
other column. This makes all m² ordered row/image pairs have distinct names. -/
theorem square (m d : ℕ)
    (leaf : Equiv.Perm (Fin m) → Finset (Fin m) × Finset (Fin m) → Fin (2 ^ d))
    (ans : Fin (2 ^ d) → Fin m)
    (rect : ∀ π₁ π₂ p₁ p₂, p₁.1.card + p₁.2.card = m + 1 →
      p₂.1.card + p₂.2.card = m + 1 → leaf π₁ p₁ = leaf π₂ p₂ →
      leaf π₁ p₂ = leaf π₁ p₁)
    (answer : ∀ π p, p.1.card + p.2.card = m + 1 →
      ans (leaf π p) ∈ p.1 ∧ π (ans (leaf π p)) ∈ p.2) : m * m ≤ 2 ^ d := by
  classical
  let col (c : Fin m) : Finset (Fin m) × Finset (Fin m) := (Finset.univ, {c})
  have good (c : Fin m) : (col c).1.card + (col c).2.card = m + 1 := by simp [col]
  let key := fun z : Fin m × Fin m => leaf (Equiv.swap z.1 z.2) (col z.2)
  have image_eq (π : Equiv.Perm (Fin m)) (c : Fin m) : π (ans (leaf π (col c))) = c := by
    exact Finset.mem_singleton.mp (answer π (col c) (good c)).2
  have ans_eq (r c : Fin m) : ans (key (r,c)) = r := by
    apply (Equiv.swap r c).injective
    change Equiv.swap r c (ans (leaf (Equiv.swap r c) (col c))) = Equiv.swap r c r
    rw [image_eq, Equiv.swap_apply_left]
  have inj : Function.Injective key := by
    rintro ⟨r,c⟩ ⟨s,e⟩ h
    have rs : r = s := (ans_eq r c).symm.trans ((congrArg ans h).trans (ans_eq s e))
    have cross := rect (Equiv.swap r c) (Equiv.swap s e) (col c) (col e) (good c) (good e) h
    have q := image_eq (Equiv.swap r c) e
    rw [cross, image_eq] at q
    exact Prod.ext rs q
  simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective key inj

/-- The proposed numerical inequality follows over this entire finite range.
The large-m, large-d regime requires an exponential rectangle lower bound. -/
theorem moderate (m d : ℕ) (sq : m*m ≤ 2^d) (range : m ≤ 128600 ∨ d ≤ 33) :
    m ≤ 3400*d + 13000 := by
  by_cases lo : d ≤ 26
  · have h : 2^d ≤ (2:ℕ)^26 := Nat.pow_le_pow_right (by decide) lo
    norm_num at h
    by_contra fail
    have t : 13000 < m := by omega
    have prod := Nat.mul_le_mul t.le t.le
    norm_num at prod
    omega
  by_cases mid : d ≤ 33
  · have h : 2^d ≤ (2:ℕ)^33 := Nat.pow_le_pow_right (by decide) mid
    norm_num at h
    by_contra fail
    have t : 104800 < m := by omega
    have prod := Nat.mul_le_mul t.le t.le
    norm_num at prod
    omega
  omega

end MatchingRectangleFloor


namespace MatchingRectangleFloor.Padding
open Finset

abbrev J (m : ℕ) := Fin (2*(m/16)-1)
abbrev K (m : ℕ) := Option (J m ⊕ J m)
abbrev R (m : ℕ) := K m × Fin 3
abbrev P (m : ℕ) := Fin (m-4*Fintype.card (K m))
abbrev Full (m : ℕ) := R m ⊕ (K m ⊕ P m)

theorem sizes (m : ℕ) (large : 16 ≤ m) :
    0 < m/16 ∧ Fintype.card (J m)+1=2*(m/16) ∧
    Fintype.card (K m)=4*(m/16)-1 ∧
    4*Fintype.card (K m)+Fintype.card (P m)=m ∧ Fintype.card (Full m)=m := by
  simp [J,K,R,P,Full,Fintype.card_sum,Fintype.card_prod]
  omega

noncomputable def board (m : ℕ) (large : 16 ≤ m) : Full m ≃ Fin m :=
  Fintype.equivOfCardEq ((sizes m large).2.2.2.2.trans (Fintype.card_fin m).symm)

theorem anchor (m : ℕ) (large : 16 ≤ m) : ∃ a : Finset (J m), a.card=m/16 := by
  have sz := (sizes m large).2.1
  obtain ⟨a,_,h⟩ := exists_subset_card_eq (s:=(univ : Finset (J m)))
    (by rw [card_univ]; omega : m/16 ≤ (univ : Finset (J m)).card)
  exact ⟨a,h⟩

end MatchingRectangleFloor.Padding


namespace MatchingRectangleFloor.OrbitBoard
open Finset SharedPoint PortLaws RectBudget PartitionMass
variable {J : Type} [Fintype J] [DecidableEq J]
abbrev Perm (J : Type) := Equiv.Perm (G J)

def xx (a : Finset J) (v : Bool) (p : Perm J) (i : G J) : Bool :=
  decide (p i∈localSet leftEmb a v)
def yy (a : Finset J) (v : Bool) (p : Perm J) (i : G J) : Bool :=
  decide (p i∈localSet rightEmb a v)

theorem disjoint (a : Finset J) (p : Perm J) (i : G J) :
    ¬ (xx a false p i=true ∧ yy a false p i=true) := by
  intro hit
  have h : p i∈localSet leftEmb a false ∩ localSet rightEmb a false :=
    mem_inter.mpr ⟨of_decide_eq_true hit.1,of_decide_eq_true hit.2⟩
  have no := overlap a a false false
  simp [no] at h

theorem single (a : Finset J) (p : Perm J) :
    ∃ s, ∀ i, (xx a true p i=true ∧ yy a true p i=true) ↔ i=s := by
  refine ⟨p.symm none,?_⟩
  intro i
  calc
    _ ↔ p i∈localSet leftEmb a true ∩ localSet rightEmb a true := by simp [xx,yy]
    _ ↔ p i=none := by rw [overlap]; simp
    _ ↔ i=p.symm none := by
      constructor
      · intro h
        simpa using congrArg p.symm h
      · intro h
        simp [h]


theorem mass_count (a : Finset J) (v : Bool) (U W : (G J → Bool) → Bool) :
    mass a v U W = (count (fun p => U (xx a v p) && W (yy a v p)) : ℚ) := by
  unfold mass testOrbit count
  rw [card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro p _
  change rat (U (xx a v p))*rat (W (yy a v p)) = _
  cases e : U (xx a v p) <;> cases f : W (yy a v p) <;> simp [e,f,rat]

/-- The scored losses of all rectangles are normalized by the number of
actual public ground permutations, including all orbit multiplicities. -/
theorem partition {I : Type} [Fintype I] (l : ℕ) (hl : 0<l)
    (hj : Fintype.card J+1=2*l) (a : Finset J) (ha : a.card=l)
    (U W : I → (G J → Bool) → Bool) (good : Bool → Perm J → Bool)
    (cover : ∀ v p, good v p=true ↔ ∃ j,U j (xx a v p)=true ∧ W j (yy a v p)=true)
    (disj : ∀ v p i j,U i (xx a v p)=true → W i (yy a v p)=true →
      U j (xx a v p)=true → W j (yy a v p)=true → i=j)
    (all : ∀ p,good false p=true)
    (half : 2*count (good true) ≤ Fintype.card (Perm J)) :
    2^(l/80) ≤ 180*Fintype.card I*(2*l+1) := by
  classical
  let N : ℚ := Fintype.card (Perm J)
  have np : 0<N := by dsimp [N]; exact_mod_cast (Fintype.card_pos : 0<Fintype.card (Perm J))
  let hit := fun v p j => U j (xx a v p) && W j (yy a v p)
  let μ := fun v j => prob (fun p => hit v p j)
  have sums (v : Bool) : (∑ j, μ v j)=prob (good v) := by
    apply normalized
    · intro p; simpa [hit] using cover v p
    · intro p i j hi hj'
      exact disj v p i j (Bool.and_eq_true_iff.mp hi).1 (Bool.and_eq_true_iff.mp hi).2
        (Bool.and_eq_true_iff.mp hj').1 (Bool.and_eq_true_iff.mp hj').2
  have yes : prob (good false)=1 := by
    have eq : good false=fun _ => true := funext all
    have eqcount : count (good false) = Fintype.card (Perm J) := by simp [count,eq]
    unfold prob; rw [eqcount]; exact div_self np.ne'
  have no : prob (good true) ≤ 1/2 := by
    apply (div_le_iff₀ np).mpr
    have bound : 2*(count (good true):ℚ) ≤ N := by dsimp only [N]; exact_mod_cast half
    linarith
  let e := (Fintype.equivFin I).symm
  have mass_eq (v : Bool) (j : I) : μ v j=mass a v (U j) (W j)/N := by
    rw [mass_count]; rfl
  apply Covariance.combine (Fintype.card I) l (l/80) (fun j => μ false (e j)) (fun j => μ true (e j))
  · exact (Equiv.sum_comp e (μ false)).trans ((sums false).trans yes)
  · exact (Equiv.sum_comp e (μ true)).le.trans ((sums true).le.trans no)
  · intro j
    rw [mass_eq,mass_eq,← sub_div]
    apply (div_le_iff₀ np).mpr
    let A := mass a false (U (e j)) (W (e j))
    let δ : ℚ := 9*(2*(l:ℚ)+1)/(2:ℚ)^(l/80)
    have loss := rectangle l hl hj a ha (U (e j)) (W (e j))
    change _ ≤ (2*(A/N)/5+2*δ)*N
    calc
      _ ≤ 2*A/5+2*N*δ := loss
      _ = _ := by field_simp <;> ring

end MatchingRectangleFloor.OrbitBoard



namespace MatchingRectangleFloor

/-- The fixed-size corruption estimate and the established linear theorem together give
asymptotic coefficient 1280, with only a logarithmic additive term. -/
theorem logarithmic_refinement (m d : ℕ) (coarse : m ≤ 3400*d+13000)
    (loss : 16 ≤ m → 2^(m/16/80) ≤ 540 * 2^d * (2*(m/16)+1)) :
    m ≤ 1280*d + 1280*Nat.log 2 (d+1) + 26879 := by
  by_cases small : m < 16
  · omega
  let k := Nat.log 2 (d+1)
  have width : 2*(m/16)+1 ≤ 1626*(d+1) := by omega
  have zoom : d+1 < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have p : 0 < (2:ℕ)^d := by positivity
  have room : (540*1626:ℕ)<2^20 := by decide
  have estimate : 2^(m/16/80) < 2^(d+k+21) := calc
    2^(m/16/80) ≤ 540 * 2^d * (2*(m/16)+1) := loss (by omega)
    _ ≤ 540 * 2^d * (1626*(d+1)) := Nat.mul_le_mul_left _ width
    _ = (540*1626) * (2^d*(d+1)) := by ring
    _ < 2^20 * (2^d*(d+1)) := Nat.mul_lt_mul_of_pos_right room (by positivity)
    _ ≤ 2^20 * (2^d*2^(k+1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ zoom.le)
    _ = 2^(d+k+21) := by rw [show d+k+21=20+(d+(k+1)) by omega, pow_add 2 20 (d+(k+1)), pow_add 2 d (k+1)]
  have limit : m/16/80 < d+k+21 := by
    by_contra reverse
    have ge := Nat.pow_le_pow_right (by decide : 0<2) (by omega : d+k+21 ≤ m/16/80)
    omega
  change m ≤ 1280*d + 1280*k + 26879
  omega

end MatchingRectangleFloor

theorem matching_kw_corruption : ∀ (m d : ℕ)
    (leaf : Equiv.Perm (Fin m) → Finset (Fin m) × Finset (Fin m) → Fin (2^d))
    (ans : Fin (2^d) → Fin m),
    (∀ π₁ π₂ (p₁ p₂ : Finset (Fin m) × Finset (Fin m)),p₁.1.card+p₁.2.card = m+1 → p₂.1.card+p₂.2.card = m+1 →
      leaf π₁ p₁ = leaf π₂ p₂ → leaf π₁ p₂ = leaf π₁ p₁) →
    (∀ π (p : Finset (Fin m) × Finset (Fin m)),p.1.card+p.2.card = m+1 →
      ans (leaf π p)∈p.1 ∧ π (ans (leaf π p))∈p.2) →
    16 ≤ m → 2^(m/16/80) ≤ 540*2^d*(2*(m/16)+1) := by
  classical
  intro m d leaf ans rect answer large
  let L := Fin (2^d) × Fin 3
  have cards : Fintype.card L = 3*2^d := by simp [L,Nat.mul_comm]
  suffices countBound : 2^(m/16/80) ≤ 180*Fintype.card L*(2*(m/16)+1) by
    calc
      _ ≤ _ := countBound
      _ = _ := by rw [cards]; ring
  let J := MatchingRectangleFloor.Padding.J m
  let K := MatchingRectangleFloor.Padding.K m
  let V := MatchingRectangleFloor.Padding.R m
  let P := MatchingRectangleFloor.Padding.P m
  have sizes := MatchingRectangleFloor.Padding.sizes m large
  obtain ⟨a,ha⟩ := MatchingRectangleFloor.Padding.anchor m large
  obtain ⟨ell,out,hr,ho⟩ := MatchingRectangleFloor.MatchBoard.relabel_game
    (MatchingRectangleFloor.Padding.board m large) leaf ans (by simpa using rect) (by simpa using answer)
  have dim : Fintype.card (MatchingRectangleFloor.Padding.Full m)=4*Fintype.card K+Fintype.card P :=
    sizes.2.2.2.2.trans sizes.2.2.2.1.symm
  rw [dim] at hr ho
  let XX := MatchingRectangleFloor.OrbitBoard.xx a
  let YY := MatchingRectangleFloor.OrbitBoard.yy a
  let univPerm := (Finset.univ : Finset (Equiv.Perm K))
  obtain ⟨hlt,U,W,yes,no,union,unique⟩ := MatchingRectangleFloor.RectangleSeed.rectangles
    (V:=V) (P:=P) univPerm (XX true) (YY true)
    (fun p _ => MatchingRectangleFloor.OrbitBoard.single a p) ell out hr ho
  let row := fun j x => decide (x∈U j)
  let col := fun j y => decide (y∈W j)
  let good := fun v p => hlt (XX v p) (YY v p)
  apply MatchingRectangleFloor.OrbitBoard.partition (m/16) sizes.1 sizes.2.1 a ha row col good
  · intro v p
    simpa [row,col,good,XX,YY] using union (XX v p) (YY v p)
  · intro v p i j xi yi xj yj
    exact unique i j _ _ (of_decide_eq_true xi) (of_decide_eq_true yi)
      (of_decide_eq_true xj) (of_decide_eq_true yj)
  · intro p
    exact yes _ _ (MatchingRectangleFloor.OrbitBoard.disjoint a p)
  · simpa only [univPerm,Finset.card_univ,MatchingRectangleFloor.PartitionMass.count] using no

theorem matching_kw_depth_logarithmic : ∀ (m d : ℕ)
    (leaf : Equiv.Perm (Fin m) → Finset (Fin m) × Finset (Fin m) → Fin (2^d))
    (ans : Fin (2^d) → Fin m),
    (∀ π₁ π₂ (p₁ p₂ : Finset (Fin m) × Finset (Fin m)),p₁.1.card+p₁.2.card = m+1 → p₂.1.card+p₂.2.card = m+1 →
      leaf π₁ p₁ = leaf π₂ p₂ → leaf π₁ p₂ = leaf π₁ p₁) →
    (∀ π (p : Finset (Fin m) × Finset (Fin m)),p.1.card+p.2.card = m+1 →
      ans (leaf π p)∈p.1 ∧ π (ans (leaf π p))∈p.2) →
    m ≤ 1280*d + 1280*Nat.log 2 (d+1) + 26879 := by
  classical
  intro m d leaf ans rect answer
  have loss := matching_kw_corruption m d leaf ans rect answer
  apply MatchingRectangleFloor.logarithmic_refinement m d _ loss
  refine MatchingRectangleFloor.HammingTilt.finish m d (3*2^d) ?_ (by omega) ?_
  · have square := MatchingRectangleFloor.square m d leaf ans rect answer
    by_cases zero : m=0
    · simp [zero]
    · exact (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero zero)).trans square
  · intro hm
    calc
      _ ≤ _ := loss hm
      _ = _ := by ring
