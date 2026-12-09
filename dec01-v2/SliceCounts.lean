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

namespace MatchingRectangleFloor.LocalKernel
open Finset MajorityPool DifferenceSets

private theorem distance_card (l : ℕ) (v w : Fin (2*l) → Bool) :
    (errors v w).card = distance w v := by
  unfold errors distance
  rw [card_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : v i = w i <;> simp [h,eq_comm]

/-- Every actual fixed-weight family on 2l coordinates has uniformly bounded
average positive conditional density loss when a coordinate is distinguished. -/
theorem local_kernel (l : ℕ) (hl : 0 < l) (s : Finset (Fin (2*l) → Bool))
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
      simp only [Fintype.card_fin] at ball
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

end MatchingRectangleFloor.LocalKernel

namespace MatchingRectangleFloor.SliceCounts
open Finset MajorityPool

/-- On the full middle layer exactly half the sets contain the specified
point. This justifies using C/2 as the denominator of each conditional law. -/
theorem equal_halves (l : ℕ) (i : Fin (2*l)) :
    let T := (univ : Finset (Fin (2*l))).powersetCard l
    2*(T.filter (fun a => i∈a)).card = (2*l).choose l ∧
    2*(T.filter (fun a => i∉a)).card = (2*l).choose l := by
  classical
  let T := (univ : Finset (Fin (2*l))).powersetCard l
  let A := T.filter (fun a => i∈a)
  let B := T.filter (fun a => i∉a)
  have size (a : Finset (Fin (2*l))) (ha : a∈T) : a.card = l := (mem_powersetCard.mp ha).2
  have swap (a : Finset (Fin (2*l))) (ha : a∈T) : aᶜ∈T := by
    apply mem_powersetCard.mpr
    refine ⟨subset_univ _,?_⟩
    rw [card_compl,size a ha,Fintype.card_fin]; omega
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
    simpa using congrArg (fun a : Finset (Fin (2*l)) => aᶜ) h
  have part : A.card+B.card=T.card := card_filter_add_card_filter_not _
  have cnt : T.card=(2*l).choose l := by simp [T]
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
theorem subset_loss (l : ℕ) (hl : 0 < l) (s : Finset (Finset (Fin (2*l))))
    (wt : ∀ a∈s,a.card=l) :
    let C : ℚ := (2*l).choose l
    (∑ i, max (((s.filter (fun t => i∈t)).card:ℚ)/(C/2) -
      ((s.filter (fun t => i∉t)).card:ℚ)/(C/2)) 0)/(2*l) ≤
      (s.card:ℚ)/C/5 + 9*(2*(l:ℚ)+1)/(2:ℚ)^(l/80) := by
  classical
  have h := LocalKernel.local_kernel l hl (s.image word) (by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    exact (word_weight a).trans (wt a ha))
  simpa only [(fun i => (counts s i).1), (fun i => (counts s i).2), card_image_of_injective s word_injective] using h

end MatchingRectangleFloor.SliceCounts
