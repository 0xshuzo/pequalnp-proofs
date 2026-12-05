import PEqualNP.Defs

namespace PEqualNP.Outside.Match3410
open scoped BigOperators

abbrev Edge (n : ℕ) := Fin n × Fin n

def pairs (n : ℕ) : List (Edge n) := (List.finRange n).flatMap fun i =>
  ((List.finRange n).filter fun j => decide (i < j)).map fun j => (i,j)

theorem mem_pairs {n : ℕ} (e : Edge n) : e ∈ (pairs n).toFinset ↔ e.1 < e.2 := by
  rcases e with ⟨i,j⟩
  simp [pairs]

def ends {n : ℕ} (e : Edge n) : Finset (Fin n) := {e.1,e.2}

structure Partial (n : ℕ) where
  chosen : Finset (Edge n)
  orientation : ∀ e ∈ chosen, e.1 < e.2
  separated : ∀ e ∈ chosen, ∀ f ∈ chosen, e ≠ f → Disjoint (ends e) (ends f)

def used {n : ℕ} (P : Partial n) := P.chosen.biUnion ends
def free {n : ℕ} (P : Partial n) := Finset.univ \ used P

theorem used_card {n : ℕ} (P : Partial n) : (used P).card = 2*P.chosen.card := by
  classical
  unfold used
  rw [Finset.card_biUnion (fun e he f hf ne => P.separated e he f hf ne)]
  calc
    _ = ∑ _e ∈ P.chosen, 2 := by
      apply Finset.sum_congr rfl
      intro e he
      simp [ends,ne_of_lt (P.orientation e he)]
    _ = _ := by simp [Nat.mul_comm]

theorem partition_card {n : ℕ} (P : Partial n) : (free P).card + 2*P.chosen.card = n := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (used P))
  simpa only [free,used_card,Finset.card_univ,Fintype.card_fin] using h

def blank (d : ℕ) : Partial d := ⟨∅,by simp,by simp⟩

structure Perfect (n d : ℕ) where
  orig : Partial n
  aux : Partial d
  cross : ↥(free orig) ≃ ↥(free aux)

theorem same_free {n d : ℕ} (P : Perfect n d) : (free P.orig).card = (free P.aux).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr P.cross

def count {n d : ℕ} (P : Perfect n d) :=
  P.orig.chosen.card + P.aux.chosen.card + (free P.orig).card

theorem total_edges {n t : ℕ} (ht : 2*t ≤ n) (P : Perfect n (n-2*t)) :
    count P = n-t := by
  have a := partition_card P.orig
  have b := partition_card P.aux
  have c := same_free P
  unfold count
  omega

def Legal {n : ℕ} (t : ℕ) (allowed : Edge n → Bool) (S : Finset (Edge n)) :=
  S ⊆ (pairs n).toFinset ∧ (∀ e ∈ S, allowed e=true) ∧
  (∀ e ∈ S, ∀ f ∈ S, e ≠ f → Disjoint (ends e) (ends f)) ∧ S.card=t

noncomputable def pad {n t : ℕ} (a : Edge n → Bool) {S : Finset (Edge n)} (h : Legal t a S) :
    Perfect n (n-2*t) := by
  classical
  let O : Partial n := ⟨S,fun e he => (mem_pairs e).mp (h.1 he),h.2.2.1⟩
  let A := blank (n-2*t)
  refine ⟨O,A,Fintype.equivOfCardEq ?_⟩
  simp only [Fintype.card_coe]
  have x := partition_card O
  have y := partition_card A
  have xo : O.chosen.card=t := h.2.2.2
  have ya : A.chosen.card=0 := rfl
  omega

@[simp] theorem pad_orig {n t : ℕ} (a : Edge n → Bool) {S : Finset (Edge n)} (h : Legal t a S) :
    (pad a h).orig.chosen = S := rfl

@[simp] theorem pad_aux {n t : ℕ} (a : Edge n → Bool) {S : Finset (Edge n)} (h : Legal t a S) :
    (pad a h).aux.chosen = ∅ := rfl

def penalties {n d : ℕ} (a : Edge n → Bool) (P : Perfect n d) :=
  (P.orig.chosen.filter fun e => a e = false).card + P.aux.chosen.card

theorem clean_iff {n t : ℕ} (ht : 2*t ≤ n) (a : Edge n → Bool) (P : Perfect n (n-2*t)) :
    penalties a P = 0 ↔ Legal t a P.orig.chosen ∧ P.aux.chosen=∅ := by
  have x := partition_card P.orig
  have y := partition_card P.aux
  have z := same_free P
  constructor
  · intro good
    obtain ⟨no,ad⟩ := Nat.add_eq_zero_iff.mp good
    have empty := Finset.card_eq_zero.mp no
    refine ⟨⟨fun e he => (mem_pairs e).mpr (P.orig.orientation e he),?_,P.orig.separated,by omega⟩,
      Finset.card_eq_zero.mp ad⟩
    intro e he
    cases v : a e with
    | true => rfl
    | false =>
      have member : e ∈ P.orig.chosen.filter (fun z => a z=false) := Finset.mem_filter.mpr ⟨he,v⟩
      rw [empty] at member
      exact False.elim (Finset.notMem_empty _ member)
  · rintro ⟨good,emp⟩
    have clear : (P.orig.chosen.filter fun z => a z=false) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨inc,no⟩ := Finset.mem_filter.mp he
      rw [good.2.1 e inc] at no
      contradiction
    simp [penalties,emp,clear]

def W {n : ℕ} (w : Edge n → ℕ) := (pairs n).toFinset.sum w
def B {n : ℕ} (w : Edge n → ℕ) := W w + 1

theorem reward_lt {n : ℕ} (w : Edge n → ℕ) (P : Partial n) : P.chosen.sum w < B w := by
  have sub : P.chosen ⊆ (pairs n).toFinset := fun e he => (mem_pairs e).mpr (P.orientation e he)
  exact Nat.lt_succ_of_le (Finset.sum_le_sum_of_subset_of_nonneg sub (fun e _ _ => Nat.zero_le (w e)))

def cost {n d : ℕ} (a : Edge n → Bool) (w : Edge n → ℕ) (P : Perfect n d) : ℤ :=
  (3*(B w : ℤ))*(count P : ℤ) + (B w : ℤ)*(penalties a P : ℤ) - (P.orig.chosen.sum w : ℤ)

theorem cheap_iff {n t : ℕ} (ht : 2*t ≤ n) (a : Edge n → Bool) (w : Edge n → ℕ) (h : ℕ)
    (P : Perfect n (n-2*t)) :
    cost a w P + h ≤ (3*(B w : ℤ))*((n-t : ℕ) : ℤ) ↔
      Legal t a P.orig.chosen ∧ P.aux.chosen=∅ ∧ h ≤ P.orig.chosen.sum w := by
  have bound : (P.orig.chosen.sum w : ℤ) < (B w : ℤ) := by exact_mod_cast reward_lt w P.orig
  rw [cost,total_edges ht P]
  constructor
  · intro small
    have zero : penalties a P=0 := by
      by_contra nz
      have one : (1 : ℤ) ≤ (penalties a P : ℤ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr nz
      have pos : (0 : ℤ) ≤ B w := by positivity
      have ge := mul_le_mul_of_nonneg_left one pos
      linarith
    obtain ⟨legal,empty⟩ := (clean_iff ht a P).mp zero
    refine ⟨legal,empty,?_⟩
    simp only [zero,Nat.cast_zero,mul_zero,add_zero] at small
    omega
  · rintro ⟨legal,empty,score⟩
    have zero := (clean_iff ht a P).mpr ⟨legal,empty⟩
    simp only [zero,Nat.cast_zero,mul_zero,add_zero]
    omega

theorem exactThreshold {n t : ℕ} (ht : 2*t ≤ n) (a : Edge n → Bool) (w : Edge n → ℕ) (h : ℕ) :
    (∃ S, Legal t a S ∧ h ≤ S.sum w) ↔
    ∃ P : Perfect n (n-2*t), cost a w P + h ≤ 3*(B w : ℤ)*((n-t : ℕ) : ℤ) := by
  constructor
  · rintro ⟨S,good,score⟩
    exact ⟨pad a good,(cheap_iff ht a w h _).mpr ⟨good,rfl,score⟩⟩
  · rintro ⟨P,cheap⟩
    obtain ⟨good,_,score⟩ := (cheap_iff ht a w h P).mp cheap
    exact ⟨_,good,score⟩

theorem tooMany {n t : ℕ} (a : Edge n → Bool) (h : n < 2*t) : ¬∃ S, Legal t a S := by
  rintro ⟨S,good⟩
  let O : Partial n := ⟨S,fun e he => (mem_pairs e).mp (good.1 he),good.2.2.1⟩
  have data := partition_card O
  have num : O.chosen.card=t := good.2.2.2
  omega

end PEqualNP.Outside.Match3410
namespace PEqualNP.Outside.Match3410
open scoped BigOperators

def oldLen {n : ℕ} (a : Edge n → Bool) (w : Edge n → ℕ) (e : Edge n) : ℤ :=
  3*(B w : ℤ) + (if a e = false then (B w : ℤ) else 0) - (w e : ℤ)

def dist {n d : ℕ} (a : Edge n → Bool) (w : Edge n → ℕ) :
    (Fin n ⊕ Fin d) → (Fin n ⊕ Fin d) → ℤ
  | Sum.inl i, Sum.inl j => if i=j then 0 else oldLen a w (min i j,max i j)
  | Sum.inl _, Sum.inr _ => 3*(B w : ℤ)
  | Sum.inr _, Sum.inl _ => 3*(B w : ℤ)
  | Sum.inr i, Sum.inr j => if i=j then 0 else 4*(B w : ℤ)

theorem old_bound {n : ℕ} (a : Edge n → Bool) (w : Edge n → ℕ) (e : Edge n) (he : e.1 < e.2) :
    2*(B w : ℤ) ≤ oldLen a w e ∧ oldLen a w e ≤ 4*(B w : ℤ) := by
  have m := (mem_pairs e).mpr he
  have low : w e ≤ W w := Finset.single_le_sum (fun i _ => Nat.zero_le (w i)) m
  have less : (w e : ℤ) < (B w : ℤ) := by exact_mod_cast Nat.lt_succ_of_le low
  unfold oldLen
  split <;> constructor <;> omega

theorem symm_dist {n d : ℕ} (a : Edge n → Bool) (w : Edge n → ℕ) (u v : Fin n ⊕ Fin d) :
    dist a w u v = dist a w v u := by
  cases u <;> cases v <;> simp [dist,eq_comm,min_comm,max_comm]

theorem diag {n d : ℕ} (a : Edge n → Bool) (w : Edge n → ℕ) (u : Fin n ⊕ Fin d) :
    dist a w u u = 0 := by cases u <;> simp [dist]

theorem off_bounds {n d : ℕ} (a : Edge n → Bool) (w : Edge n → ℕ) (u v : Fin n ⊕ Fin d)
    (ne : u≠v) : 2*(B w : ℤ) ≤ dist a w u v ∧ dist a w u v ≤ 4*(B w : ℤ) := by
  have b : (0 : ℤ) ≤ B w := by positivity
  cases u with
  | inl i =>
    cases v with
    | inl j =>
      have neq : i≠j := fun h => ne (congrArg Sum.inl h)
      rcases lt_or_gt_of_ne neq with lt|gt
      · simpa [dist,neq,min_eq_left (le_of_lt lt),max_eq_right (le_of_lt lt)] using old_bound a w (i,j) lt
      · simpa [dist,neq,min_eq_right (le_of_lt gt),max_eq_left (le_of_lt gt)] using old_bound a w (j,i) gt
    | inr j => change 2*_ ≤ 3*_ ∧ 3*_ ≤ 4*_; omega
  | inr i =>
    cases v with
    | inl j => change 2*_ ≤ 3*_ ∧ 3*_ ≤ 4*_; omega
    | inr j =>
      have neq : i≠j := fun h => ne (congrArg Sum.inr h)
      simp only [dist,if_neg neq]; omega

theorem metric {n d : ℕ} (a : Edge n → Bool) (w : Edge n → ℕ) (u v z : Fin n ⊕ Fin d) :
    dist a w u z ≤ dist a w u v + dist a w v z := by
  by_cases uv : u=v
  · subst v; simp [diag]
  by_cases vz : v=z
  · subst z; simp [diag]
  have left := off_bounds a w u v uv
  have right := off_bounds a w v z vz
  by_cases uz : u=z
  · subst z; rw [diag]; omega
  have out := off_bounds a w u z uz
  omega

def physicalCost {n d : ℕ} (a : Edge n → Bool) (w : Edge n → ℕ) (P : Perfect n d) : ℤ :=
  (∑ e ∈ P.orig.chosen, dist a w (Sum.inl e.1 : Fin n ⊕ Fin d) (Sum.inl e.2)) +
  (∑ e ∈ P.aux.chosen, dist a w (Sum.inr e.1 : Fin n ⊕ Fin d) (Sum.inr e.2)) +
  ∑ v : ↥(free P.orig), dist a w (Sum.inl v.val : Fin n ⊕ Fin d) (Sum.inr (P.cross v).val)

theorem physical_eq {n d : ℕ} (a : Edge n → Bool) (w : Edge n → ℕ) (P : Perfect n d) :
    physicalCost a w P = cost a w P := by
  classical
  have orig : (∑ e ∈ P.orig.chosen, dist a w (Sum.inl e.1 : Fin n ⊕ Fin d) (Sum.inl e.2)) =
      ∑ e ∈ P.orig.chosen, oldLen a w e := by
    apply Finset.sum_congr rfl
    intro e he
    have ord := P.orig.orientation e he
    simp [dist,ne_of_lt ord,min_eq_left ord.le,max_eq_right ord.le]
  have aux : (∑ e ∈ P.aux.chosen, dist a w (Sum.inr e.1 : Fin n ⊕ Fin d) (Sum.inr e.2)) =
      (P.aux.chosen.card : ℤ) * (4*(B w : ℤ)) := by
    calc
      _ = ∑ _e ∈ P.aux.chosen, (4*(B w : ℤ)) := by
        apply Finset.sum_congr rfl
        intro e he
        simp [dist,ne_of_lt (P.aux.orientation e he)]
      _ = _ := by simp [nsmul_eq_mul]
  have cross : (∑ v : ↥(free P.orig), dist a w (Sum.inl v.val : Fin n ⊕ Fin d) (Sum.inr (P.cross v).val)) =
      ((free P.orig).card : ℤ) * (3*(B w : ℤ)) := by simp [dist,nsmul_eq_mul]
  have fee : (∑ e ∈ P.orig.chosen, if a e=false then (B w : ℤ) else 0) =
      ((P.orig.chosen.filter fun e => a e=false).card : ℤ)*(B w : ℤ) := by
    rw [←Finset.sum_filter]
    simp [nsmul_eq_mul]
  rw [physicalCost,orig,aux,cross]
  simp only [oldLen,Finset.sum_sub_distrib,Finset.sum_add_distrib,fee]
  simp [cost,count,penalties,nsmul_eq_mul]
  <;> ring

theorem metricThreshold {n t : ℕ} (ht : 2*t ≤ n) (a : Edge n → Bool) (w : Edge n → ℕ) (h : ℕ) :
    (∃ S, Legal t a S ∧ h ≤ S.sum w) ↔
    ∃ P : Perfect n (n-2*t), physicalCost a w P + h ≤ 3*(B w : ℤ)*((n-t : ℕ) : ℤ) := by
  simp only [physical_eq]
  exact exactThreshold ht a w h

end PEqualNP.Outside.Match3410
