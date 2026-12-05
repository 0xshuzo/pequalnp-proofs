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
  (3*(B w : ℤ))*(count P : ℤ) + (B w : ℤ)*(penalties a P : ℤ) - ((P.orig.chosen.sum w : ℕ) : ℤ)

theorem cheap_iff {n t : ℕ} (ht : 2*t ≤ n) (a : Edge n → Bool) (w : Edge n → ℕ) (h : ℕ)
    (P : Perfect n (n-2*t)) :
    cost a w P + h ≤ (3*(B w : ℤ))*((n-t : ℕ) : ℤ) ↔
      Legal t a P.orig.chosen ∧ P.aux.chosen=∅ ∧ h ≤ P.orig.chosen.sum w := by
  have bound : ((P.orig.chosen.sum w : ℕ) : ℤ) < (B w : ℤ) := by exact_mod_cast reward_lt w P.orig
  rw [cost,total_edges ht P]
  constructor
  · intro small
    have zero : penalties a P=0 := by
      by_contra nz
      have one : (1 : ℤ) ≤ (penalties a P : ℤ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr nz
      have pos : (0 : ℤ) ≤ B w := by positivity
      have ge := mul_le_mul_of_nonneg_left one pos
      have hh : (0 : ℤ) ≤ h := by positivity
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

namespace PEqualNP.Outside.L_lib_3410_aux.Force
variable {E : Type} [DecidableEq E]

def ok (A : E → Prop) (C : E → E → Prop) (S : Finset E) :=
  (∀ e ∈ S, A e) ∧ (∀ e ∈ S, ∀ z ∈ S, e ≠ z → C e z)
def has (A : E → Prop) (C : E → E → Prop) (w : E → ℕ) (t h : ℕ) :=
  ∃ S : Finset E, ok A C S ∧ S.card=t ∧ h ≤ S.sum w
def rest (A : E → Prop) (C : E → E → Prop) (on off : Finset E) (e : E) :=
  A e ∧ e ∉ on ∧ e ∉ off ∧ ∀ z ∈ on, C e z

theorem residual (A : E → Prop) (C : E → E → Prop) (sym : ∀ a b, C a b → C b a)
    (w : E → ℕ) (t h : ℕ) (on off : Finset E) :
    (∃ S, ok A C S ∧ S.card=t ∧ h ≤ S.sum w ∧ on ⊆ S ∧ Disjoint S off) ↔
    ok A C on ∧ Disjoint on off ∧ on.card ≤ t ∧
      has (rest A C on off) C w (t-on.card) (h-on.sum w) := by
  classical
  constructor
  · rintro ⟨S,good,card,cost,sub,dis⟩
    let T := S \ on
    have d : Disjoint on T := Finset.disjoint_left.mpr fun e he ht => (Finset.mem_sdiff.mp ht).2 he
    have eq : on ∪ T = S := by
      ext e
      simp only [T,Finset.mem_union,Finset.mem_sdiff]
      constructor
      · intro v; exact v.elim (fun a => sub a) And.left
      · intro v; by_cases q : e ∈ on
        · exact Or.inl q
        · exact Or.inr ⟨v,q⟩
    have sc := congrArg Finset.card eq
    rw [Finset.card_union_of_disjoint d] at sc
    have sw := congrArg (fun M : Finset E => M.sum w) eq
    change (on ∪ T).sum w = S.sum w at sw
    rw [Finset.sum_union d] at sw
    change on.sum w + T.sum w = S.sum w at sw
    refine ⟨⟨fun e he => good.1 e (sub he),fun e he z hz ne => good.2 e (sub he) z (sub hz) ne⟩,
      Finset.disjoint_left.mpr (fun _ he hz => Finset.disjoint_left.mp dis (sub he) hz),by omega,T,?_,by omega,by omega⟩
    constructor
    · intro e he
      obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp he
      refine ⟨good.1 e hs,hn,fun hz => Finset.disjoint_left.mp dis hs hz,?_⟩
      intro z hz
      exact good.2 e hs z (sub hz) (fun ez => hn (ez ▸ hz))
    · intro e he z hz ne
      exact good.2 e (Finset.mem_sdiff.mp he).1 z (Finset.mem_sdiff.mp hz).1 ne
  · rintro ⟨fo,dis,le,T,gt,ct,wt⟩
    have d : Disjoint on T := Finset.disjoint_left.mpr fun e he ht => (gt.1 e ht).2.1 he
    refine ⟨on ∪ T,?_,?_,?_,Finset.subset_union_left,?_⟩
    · constructor
      · intro e he; rcases Finset.mem_union.mp he with q | q
        · exact fo.1 _ q
        · exact (gt.1 _ q).1
      · intro e he z hz ne
        rcases Finset.mem_union.mp he with p | p <;> rcases Finset.mem_union.mp hz with q | q
        · exact fo.2 _ p _ q ne
        · exact sym _ _ ((gt.1 _ q).2.2.2 _ p)
        · exact (gt.1 _ p).2.2.2 _ q
        · exact gt.2 _ p _ q ne
    · rw [Finset.card_union_of_disjoint d]; omega
    · rw [Finset.sum_union d]
      change h ≤ on.sum w + T.sum w
      omega
    · apply Finset.disjoint_left.mpr
      intro e he href
      rcases Finset.mem_union.mp he with p | p
      · exact Finset.disjoint_left.mp dis p href
      · exact (gt.1 _ p).2.2.1 href

def demands : List E → List Bool → Finset E × Finset E
  | e::es,b::bs =>
    let q := demands es bs
    if b then (insert e q.1,q.2) else (q.1,insert e q.2)
  | _,_ => (∅,∅)

theorem prefixDemand (es : List E) (p : List Bool) (S : Finset E) :
    (∃ q, es.map (fun e => decide (e∈S)) = p++q) ↔
    p.length ≤ es.length ∧ (demands es p).1 ⊆ S ∧ Disjoint S (demands es p).2 := by
  classical
  induction es generalizing p with
  | nil => cases p <;> simp [demands]
  | cons e es ih =>
    cases p with
    | nil => simp [demands]
    | cons b bs =>
      cases b
      · simp only [List.map_cons,List.cons_append,List.cons.injEq,decide_eq_false_iff_not,
          exists_and_left,List.length_cons,Nat.succ_le_succ_iff,demands,Bool.false_eq_true,if_false]
        rw [ih]
        simp only [Finset.disjoint_insert_right]
        tauto
      · simp only [List.map_cons,List.cons_append,List.cons.injEq,decide_eq_true_eq,
          exists_and_left,List.length_cons,Nat.succ_le_succ_iff,demands,if_true]
        rw [ih]
        simp only [Finset.insert_subset_iff]
        tauto

end PEqualNP.Outside.L_lib_3410_aux.Force
namespace PEqualNP.Outside.Match3410
open scoped BigOperators
open PEqualNP.Outside.L_lib_3410_aux

def available {n : ℕ} (a : Edge n → Bool) (e : Edge n) :=
  e ∈ (pairs n).toFinset ∧ a e = true

def compatible {n : ℕ} (e f : Edge n) := Disjoint (ends e) (ends f)

theorem ok_criterion {n t : ℕ} (a : Edge n → Bool) (S : Finset (Edge n)) :
    Legal t a S ↔ Force.ok (available a) compatible S ∧ S.card=t := by
  constructor
  · rintro ⟨sub,allow,sep,sz⟩
    exact ⟨⟨fun e he => ⟨sub he,allow e he⟩,sep⟩,sz⟩
  · rintro ⟨⟨all,sep⟩,sz⟩
    exact ⟨fun _ he => (all _ he).1,fun _ he => (all _ he).2,sep,sz⟩

noncomputable def surviving {n : ℕ} (a : Edge n → Bool) (on off : Finset (Edge n)) (e : Edge n) : Bool := by
  classical
  exact decide (Force.rest (available a) compatible on off e)

theorem surviving_iff {n : ℕ} (a : Edge n → Bool) (on off : Finset (Edge n)) (e : Edge n) :
    available (surviving a on off) e ↔ Force.rest (available a) compatible on off e := by
  classical
  simp only [available,surviving,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨h.1.1,h⟩⟩

theorem residual_problem {n r k : ℕ} (a : Edge n → Bool) (w : Edge n → ℕ) (on off : Finset (Edge n)) :
    Force.has (Force.rest (available a) compatible on off) compatible w r k ↔
    ∃ S, Legal r (surviving a on off) S ∧ k ≤ S.sum w := by
  constructor
  · rintro ⟨S,⟨live,sep⟩,sz,score⟩
    exact ⟨S,(ok_criterion _ _).mpr ⟨⟨fun e he => (surviving_iff _ _ _ _).mpr (live e he),sep⟩,sz⟩,score⟩
  · rintro ⟨S,good,score⟩
    obtain ⟨⟨live,sep⟩,sz⟩ := (ok_criterion _ _).mp good
    exact ⟨S,⟨fun e he => (surviving_iff _ _ _ _).mp (live e he),sep⟩,sz,score⟩

def PrefixQuery {n : ℕ} (a : Edge n → Bool) (w : Edge n → ℕ) (t h : ℕ) (p : List Bool) :=
  ∃ S, Legal t a S ∧ h ≤ S.sum w ∧ ∃ q, (pairs n).map (fun e => decide (e∈S))=p++q

theorem translated {n t h : ℕ} (a : Edge n → Bool) (w : Edge n → ℕ) (p : List Bool) :
    let on := (Force.demands (pairs n) p).1
    let off := (Force.demands (pairs n) p).2
    PrefixQuery a w t h p ↔
      p.length ≤ (pairs n).length ∧ Force.ok (available a) compatible on ∧
      Disjoint on off ∧ on.card ≤ t ∧ 2*(t-on.card) ≤ n ∧
      ∃ P : Perfect n (n-2*(t-on.card)),
        physicalCost (surviving a on off) w P + (h-on.sum w : ℕ) ≤ 3*(B w : ℤ)*((n-(t-on.card) : ℕ) : ℤ) := by
  classical
  let on := (Force.demands (pairs n) p).1
  let off := (Force.demands (pairs n) p).2
  have raw : PrefixQuery a w t h p ↔ p.length ≤ (pairs n).length ∧
      ∃ S, Force.ok (available a) compatible S ∧ S.card=t ∧ h ≤ S.sum w ∧ on⊆S ∧ Disjoint S off := by
    constructor
    · rintro ⟨S,good,price,pre⟩
      obtain ⟨len,inc,dis⟩ := (Force.prefixDemand _ _ _).mp pre
      obtain ⟨legal,sz⟩ := (ok_criterion _ _).mp good
      exact ⟨len,S,legal,sz,price,inc,dis⟩
    · rintro ⟨len,S,legal,sz,price,inc,dis⟩
      exact ⟨S,(ok_criterion _ _).mpr ⟨legal,sz⟩,price,(Force.prefixDemand _ _ _).mpr ⟨len,inc,dis⟩⟩
  have cut := Force.residual (available a) compatible (fun _ _ h => h.symm) w t h on off
  rw [raw,cut,residual_problem]
  constructor
  · rintro ⟨len,good,dis,sz,S,legal,price⟩
    have fits : 2*(t-on.card) ≤ n := by
      by_contra! impossible
      exact tooMany _ impossible ⟨S,legal⟩
    exact ⟨len,good,dis,sz,fits,(metricThreshold fits _ w _).mp ⟨S,legal,price⟩⟩
  · rintro ⟨len,good,dis,sz,fits,P,cheap⟩
    exact ⟨len,good,dis,sz,(metricThreshold fits _ w _).mpr ⟨P,cheap⟩⟩

end PEqualNP.Outside.Match3410
namespace PEqualNP.Outside.L_lib_3410_aux
open scoped BigOperators

theorem forcedPrice {E : Type*} [DecidableEq E] (S on : Finset E) (w : E → ℕ)
    (k B : ℕ) (bound : S.sum w < B) :
    k+B*on.card ≤ S.sum (fun e => w e + if e∈on then B else 0) ↔
      on ⊆ S ∧ k ≤ S.sum w := by
  have count : (∑ e ∈ S, if e∈on then B else 0) = B*(S∩on).card := by
    rw [← Finset.sum_filter]
    have eq : S.filter (fun e => e∈on) = S∩on := by ext; simp
    rw [eq,Finset.sum_const,nsmul_eq_mul,Nat.mul_comm]
    simp
  rw [Finset.sum_add_distrib,count]
  change k+B*on.card ≤ S.sum w+B*(S∩on).card ↔ on ⊆ S ∧ k ≤ S.sum w
  constructor
  · intro price
    by_cases sub : on ⊆ S
    · have eq : S∩on=on := Finset.inter_eq_right.mpr sub
      rw [eq] at price
      exact ⟨sub,by omega⟩
    · have small : (S∩on).card < on.card := by
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right,?_⟩
        intro eq
        have inc : S∩on ⊆ S := Finset.inter_subset_left
        rw [eq] at inc
        exact sub inc
      have quota := Nat.mul_le_mul_left B (show (S∩on).card+1 ≤ on.card by omega)
      rw [Nat.mul_add,Nat.mul_one] at quota
      omega
  · rintro ⟨sub,price⟩
    have eq : S∩on=on := Finset.inter_eq_right.mpr sub
    rw [eq]
    omega

theorem sameBoardQuery {E : Type*} [DecidableEq E] (legal : Finset E → Prop)
    (w : E → ℕ) (k B : ℕ) (on off : Finset E) (bound : ∀ S, legal S → S.sum w < B) :
    (∃ S, legal S ∧ on ⊆ S ∧ Disjoint S off ∧ k ≤ S.sum w) ↔
      ∃ S, (legal S ∧ Disjoint S off) ∧ k+B*on.card ≤ S.sum (fun e => w e + if e∈on then B else 0) := by
  constructor
  · rintro ⟨S,good,inc,dis,price⟩
    exact ⟨S,⟨good,dis⟩,(forcedPrice S on w k B (bound _ good)).mpr ⟨inc,price⟩⟩
  · rintro ⟨S,⟨good,dis⟩,price⟩
    obtain ⟨inc,ok⟩ := (forcedPrice S on w k B (bound _ good)).mp price
    exact ⟨S,good,inc,dis,ok⟩
end PEqualNP.Outside.L_lib_3410_aux
namespace PEqualNP.Outside.Match3410
open scoped BigOperators
open PEqualNP.Outside.L_lib_3410_aux

def permitBonus {n : ℕ} (a : Edge n → Bool) (off : Finset (Edge n)) (e : Edge n) :=
  a e && decide (e∉off)

def reweight {n : ℕ} (w : Edge n → ℕ) (on : Finset (Edge n)) (F : ℕ) (e : Edge n) :=
  w e + if e∈on then F else 0

theorem maskOK {n t : ℕ} (a : Edge n → Bool) (S off : Finset (Edge n)) :
    Legal t (permitBonus a off) S ↔ Legal t a S ∧ Disjoint S off := by
  constructor
  · rintro ⟨sub,perm,sep,sz⟩
    have parts (e) (he : e∈S) : a e=true ∧ e∉off := by simpa [permitBonus] using perm e he
    exact ⟨⟨sub,fun e he => (parts e he).1,sep,sz⟩,Finset.disjoint_left.mpr (fun e he => (parts _ he).2)⟩
  · rintro ⟨⟨sub,perm,sep,sz⟩,dis⟩
    refine ⟨sub,?_,sep,sz⟩
    intro e he
    simp [permitBonus,perm e he,Finset.disjoint_left.mp dis he]

def raised {n d : ℕ} (a : Edge n → Bool) (w : Edge n → ℕ) (β : ℕ) (P : Perfect n d) : ℤ :=
  3*(β : ℤ)*(count P : ℤ) + (β : ℤ)*(penalties a P : ℤ) - ((P.orig.chosen.sum w : ℕ) : ℤ)

theorem raised_iff {n t : ℕ} (ht : 2*t ≤ n) (a : Edge n → Bool) (w : Edge n → ℕ) (h β : ℕ)
    (price : B w ≤ β) (P : Perfect n (n-2*t)) :
    raised a w β P + h ≤ 3*(β : ℤ)*((n-t : ℕ) : ℤ) ↔
      Legal t a P.orig.chosen ∧ P.aux.chosen=∅ ∧ h ≤ P.orig.chosen.sum w := by
  have cap : ((P.orig.chosen.sum w : ℕ) : ℤ)<(β : ℤ) := by
    exact_mod_cast ((reward_lt w P.orig).trans_le price)
  rw [raised,total_edges ht P]
  have hn : (0:ℤ) ≤ h := by positivity
  constructor
  · intro small
    have no : penalties a P=0 := by
      by_contra nz
      have one : (1:ℤ) ≤ (penalties a P : ℤ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr nz
      have pos : (0:ℤ) ≤ β := by positivity
      have m := mul_le_mul_of_nonneg_left one pos
      linarith
    obtain ⟨good,empty⟩ := (clean_iff ht a P).mp no
    simp only [no,Nat.cast_zero,mul_zero,add_zero] at small
    exact ⟨good,empty,by omega⟩
  · rintro ⟨good,empty,hi⟩
    have no := (clean_iff ht a P).mpr ⟨good,empty⟩
    simp only [no,Nat.cast_zero,mul_zero,add_zero]
    omega

theorem writerCharge {n t h F β : ℕ} (ht : 2*t ≤ n) (a : Edge n → Bool) (w : Edge n → ℕ)
    (on off : Finset (Edge n)) (Fbig : W w < F) (βbig : B (reweight w on F) ≤ β) :
    (∃ S, Legal t a S ∧ on⊆S ∧ Disjoint S off ∧ h ≤ S.sum w) ↔
    ∃ P : Perfect n (n-2*t),
      raised (permitBonus a off) (reweight w on F) β P + (h+F*on.card : ℕ) ≤
        3*(β : ℤ)*((n-t : ℕ) : ℤ) := by
  have small (S) (good : Legal t a S) : S.sum w < F :=
    (Finset.sum_le_sum_of_subset_of_nonneg good.1 (fun e _ _ => Nat.zero_le (w e))).trans_lt Fbig
  constructor
  · rintro ⟨S,good,inc,dis,price⟩
    have g := (maskOK a S off).mpr ⟨good,dis⟩
    have score := (forcedPrice S on w h F (small S good)).mpr ⟨inc,price⟩
    exact ⟨pad _ g,(raised_iff ht _ _ _ _ βbig _).mpr ⟨g,rfl,score⟩⟩
  · rintro ⟨P,cheap⟩
    obtain ⟨legal,_,score⟩ := (raised_iff ht _ _ _ _ βbig P).mp cheap
    obtain ⟨good,dis⟩ := (maskOK a _ off).mp legal
    obtain ⟨inc,hi⟩ := (forcedPrice _ on w h F (small _ good)).mp score
    exact ⟨_,good,inc,dis,hi⟩

theorem polynomial_base {n : ℕ} (w : Edge n → ℕ) (on : Finset (Edge n)) (L : ℕ)
    (weight_bound : W w ≤ L) (edge_bound : (pairs n).toFinset.card ≤ L) :
    B (reweight w on (L+1)) ≤ (L+1)*(L+1) := by
  have point (e : Edge n) : reweight w on (L+1) e ≤ w e+(L+1) := by
    unfold reweight
    split <;> omega
  have comp := Finset.sum_le_sum (s:=(pairs n).toFinset) (fun e _ => point e)
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at comp
  change (pairs n).toFinset.sum w ≤ L at weight_bound
  have count := Nat.mul_le_mul_right (L+1) edge_bound
  change (pairs n).toFinset.sum _ + 1 ≤ _
  nlinarith

end PEqualNP.Outside.Match3410
