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
  exact decide_congr (lift_mem e none j (p z) Q)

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
