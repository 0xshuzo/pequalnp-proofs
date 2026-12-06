import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2440_aux

open Equiv

noncomputable def event {A : Type} [Fintype A] (P : A → Prop) : Finset A := by
  classical
  exact Finset.univ.filter P

noncomputable def probability {A : Type} [Fintype A] (P : A → Prop) : ℚ :=
  ((event P).card : ℚ)/ (Fintype.card A : ℚ)

lemma mem_event {A : Type} [Fintype A] {P : A → Prop} {a : A} :
    a∈event P ↔ P a := by simp [event]

lemma prob_pos {A : Type} [Fintype A] (P : A → Prop) : 0 ≤ probability P := by
  unfold probability
  positivity

lemma prob_mono {A : Type} [Fintype A] {P Q : A → Prop} (h : ∀ a, P a → Q a) :
    probability P ≤ probability Q := by
  unfold probability
  gcongr
  exact fun a ha => mem_event.mpr (h a (mem_event.mp ha))

lemma prob_congr {A : Type} [Fintype A] {P Q : A → Prop} (h : ∀ a, P a ↔ Q a) :
    probability P = probability Q := le_antisymm (prob_mono fun a => (h a).mp)
      (prob_mono fun a => (h a).mpr)

lemma prob_equiv {A B : Type} [Fintype A] [Fintype B] (e : A≃B) (P : B→Prop) :
    probability (fun a => P (e a)) = probability P := by
  have h : (event fun a => P (e a)).card = (event P).card := by
    refine Finset.card_bij' (fun a _ => e a) (fun b _ => e.symm b) ?_ ?_ ?_ ?_
    · intro a ha
      exact (mem_event (P := P)).mpr ((mem_event (P := fun x => P (e x))).mp ha)
    · intro b hb
      apply (mem_event (P := fun x => P (e x))).mpr
      rw [e.apply_symm_apply]
      exact mem_event.mp hb
    · simp
    · simp
  rw [probability,probability,h,Fintype.card_congr e]

lemma prob_union {A : Type} [Fintype A] (P Q : A→Prop) :
    probability (fun a => P a ∨ Q a) ≤ probability P + probability Q := by
  classical
  have h : event (fun a => P a ∨ Q a) = event P ∪ event Q := by
    ext a; simp only [mem_event,Finset.mem_union]
  unfold probability
  rw [h,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_union_le (event P) (event Q)

lemma prob_union_step {A : Type} [Fintype A] (P Q : A→Prop) (b : ℚ) (h : probability Q ≤ b) :
    probability (fun a => P a ∨ Q a) ≤ probability P + b :=
  (prob_union P Q).trans (add_le_add_right h _)

set_option maxHeartbeats 400000 in
lemma prob_finite_union {A I : Type} [Fintype A] [DecidableEq I] (S : Finset I) (P : I→A→Prop) :
    probability (fun a => ∃ i∈S, P i a) ≤ ∑ i∈S, probability (P i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have he : event (fun a => ∃ i∈(∅ : Finset I), P i a) = ∅ := by ext a; simp [mem_event]
    unfold probability
    rw [he]
    simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    have he (a : A) : (∃ j∈insert i S, P j a) ↔ (P i a ∨ ∃ j∈S, P j a) := by
      simp [Finset.exists_mem_insert]
    let Q (a : A) := ∃ j∈S, P j a
    have hp : probability (fun a => ∃ j∈insert i S, P j a) =
        probability (fun a => P i a ∨ Q a) := prob_congr he
    rw [hp]
    have hq : probability Q ≤ ∑ j∈S, probability (P j) := ih
    exact prob_union_step (P i) Q _ hq

lemma prob_not {A : Type} [Fintype A] [Nonempty A] (P : A→Prop) :
    probability (fun a => ¬P a) = 1 - probability P := by
  classical
  have dd : Disjoint (event P) (event fun a => ¬ P a) :=
    Finset.disjoint_left.mpr fun a ha hb => mem_event.mp hb (mem_event.mp ha)
  have hu : event P ∪ (event fun a => ¬ P a) = Finset.univ := by
    ext a
    simp only [Finset.mem_union,mem_event,Finset.mem_univ]
    exact iff_true_intro (em (P a))
  have h : ((event P).card : ℚ) + ((event fun a => ¬ P a).card : ℚ) = Fintype.card A := by
    exact_mod_cast (Finset.card_union_of_disjoint dd).symm.trans (congrArg Finset.card hu)
  have hp : (Fintype.card A : ℚ) ≠ 0 := by positivity
  unfold probability
  field_simp [hp]
  linarith

lemma card_event {A : Type} [Fintype A] (P : A→Prop) [Fintype {a // P a}] :
    (event P).card = Fintype.card {a // P a} := by
  classical
  rw [← Fintype.card_coe (event P)]
  exact Fintype.card_congr (Equiv.subtypeEquivRight (fun a => mem_event))

lemma prob_prod {A B : Type} [Fintype A] [Fintype B] (P : A→Prop) (Q : B→Prop) :
    probability (fun p : A×B => P p.1 ∧ Q p.2) = probability P * probability Q := by
  classical
  have same : event (fun p : A×B => P p.1 ∧ Q p.2) = event P ×ˢ event Q := by
    ext p
    simp only [Finset.mem_product,mem_event]
  rw [probability,probability,probability,same,Finset.card_product,Fintype.card_prod,
    Nat.cast_mul,Nat.cast_mul,mul_div_mul_comm]

section Factors

variable {I : Type} [Fintype I] [DecidableEq I] {A : I→Type}
  [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

def depends (P : (∀ i, A i)→Prop) (S : Finset I) : Prop :=
  ∀ f g, (∀ i∈S, f i=g i) → (P f ↔ P g)

lemma depends_mono {P : (∀ i, A i)→Prop} {S T : Finset I} (h : depends P S) (hst : S⊆T) :
    depends P T := fun f g he => h f g (fun i hi => he i (hst hi))

lemma depends_and {P Q : (∀ i,A i)→Prop} {S T : Finset I}
    (hp : depends P S) (hq : depends Q T) : depends (fun f => P f ∧ Q f) (S ∪ T) := by
  intro f g he
  exact and_congr (hp f g (fun i hi => he i (Finset.mem_union_left _ hi)))
    (hq f g (fun i hi => he i (Finset.mem_union_right _ hi)))

set_option maxHeartbeats 500000 in
lemma independent {P Q : (∀ i,A i)→Prop} {S T : Finset I}
    (hp : depends P S) (hq : depends Q T) (hST : Disjoint S T) :
    probability (fun p => P p ∧ Q p) = probability P * probability Q := by
  classical
  let p : I → Prop := fun i => i∈S
  let D := (∀ i : {i // p i}, A i.val)
  let E := (∀ i : {i // ¬ p i}, A i.val)
  let e : (∀ i, A i) ≃ D×E := Equiv.piEquivPiSubtypeProd p A
  let d₀ : D := fun _ => Classical.choice inferInstance
  let e₀ : E := fun _ => Classical.choice inferInstance
  let P' (f : D) := P (e.symm (f,e₀))
  let Q' (g : E) := Q (e.symm (d₀,g))
  have hP (f : ∀ i,A i) : P f ↔ P' (e f).1 :=
    hp _ _ fun i hi => by change f i = (if h : i∈S then f i else e₀ ⟨i,h⟩); simp [hi]
  have hQ (f : ∀ i,A i) : Q f ↔ Q' (e f).2 :=
    hq _ _ fun i hi => by
      have hn : i∉S := fun h => Finset.disjoint_left.mp hST h hi
      change f i = (if h : i∈S then d₀ ⟨i,h⟩ else f i)
      simp [hn]
  have oneD : probability (fun _ : D => True) = 1 := by
    unfold probability
    simp [event, (show (Fintype.card D : ℚ) ≠ 0 by positivity)]
  have oneE : probability (fun _ : E => True) = 1 := by
    unfold probability
    simp [event, (show (Fintype.card E : ℚ) ≠ 0 by positivity)]
  have p₁ : probability P=probability P' := by
    let p' (r : D×E) : Prop := P' r.1 ∧ True
    have e₁ : probability (fun f => p' (e f)) = probability p' := prob_equiv e p'
    have e₂ : probability p' = probability P' * probability (fun _ : E => True) :=
      prob_prod P' (fun _ : E => True)
    calc
      _ = probability (fun f => p' (e f)) :=
        prob_congr (fun f => ⟨fun h => ⟨(hP f).mp h,trivial⟩,fun h => (hP f).mpr h.1⟩)
      _ = probability p' := e₁
      _ = _ := e₂.trans (by rw [oneE,mul_one])
  have p₂ : probability Q=probability Q' := by
    let q' (r : D×E) : Prop := True ∧ Q' r.2
    have e₁ : probability (fun f => q' (e f)) = probability q' := prob_equiv e q'
    have e₂ : probability q' = probability (fun _ : D => True) * probability Q' :=
      prob_prod (fun _ : D => True) Q'
    calc
      _ = probability (fun f => q' (e f)) :=
        prob_congr (fun f => ⟨fun h => ⟨trivial,(hQ f).mp h⟩,fun h => (hQ f).mpr h.2⟩)
      _ = probability q' := e₁
      _ = _ := e₂.trans (by rw [oneD,one_mul])
  let both (r : D×E) : Prop := P' r.1 ∧ Q' r.2
  have e₁ : probability (fun f => both (e f)) = probability both := prob_equiv e both
  have e₂ : probability both = probability P' * probability Q' := prob_prod P' Q'
  rw [p₁,p₂]
  calc
    _ = probability (fun f => both (e f)) :=
      prob_congr (fun f => and_congr (hP f) (hQ f))
    _ = _ := e₁.trans e₂

lemma independent_family {J : Type} [DecidableEq J] (S : Finset J) (src : J→Finset I)
    (P : J→(∀ i,A i)→Prop) (hP : ∀ j∈S, depends (P j) (src j))
    (hD : (S : Set J).PairwiseDisjoint src) :
    probability (fun f => ∀ j∈S, P j f) = ∏ j∈S, probability (P j) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h : event (fun f => ∀ j∈(∅ : Finset J), P j f) = Finset.univ := by ext f; simp [mem_event]
    unfold probability
    rw [h,Finset.prod_empty,Finset.card_univ,div_self (by positivity)]
  | insert j S hj ih =>
    have hrest (k : J) (hk : k∈S) := hP k (Finset.mem_insert_of_mem hk)
    have hpd : depends (fun f => ∀ k∈S, P k f) (S.biUnion src) := by
      intro f g he
      constructor <;> intro h k hk
      · exact (hrest k hk f g (fun i hi => he i (Finset.mem_biUnion.mpr ⟨k,hk,hi⟩))).mp (h k hk)
      · exact (hrest k hk f g (fun i hi => he i (Finset.mem_biUnion.mpr ⟨k,hk,hi⟩))).mpr (h k hk)
    have dis : Disjoint (src j) (S.biUnion src) := by
      apply Finset.disjoint_left.mpr
      intro i hi hj'
      obtain ⟨k,hk,hik⟩ := Finset.mem_biUnion.mp hj'
      exact Finset.disjoint_left.mp (hD (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hk)
        (fun e => hj (e.symm ▸ hk))) hi hik
    have he (f : ∀ i,A i) : (∀ k∈insert j S, P k f) ↔ P j f ∧ ∀ k∈S, P k f := by
      simp [Finset.forall_mem_insert]
    rw [prob_congr he,independent (hP j (Finset.mem_insert_self _ _)) hpd dis,
      Finset.prod_insert hj,ih hrest]
    intro a ha b hb hab
    exact hD (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) hab

end Factors


lemma reciprocal_pascal (n k : ℕ) (h : k ≤ n) :
    (1:ℚ)/(n+1).choose k + 1/(n+1).choose (k+1) =
      ((n:ℚ)+2)/((n:ℚ)+1) * (1/(n.choose k)) := by
  have h₀ : (n.choose k : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.choose_pos h)
  have h₁ : ((n+1).choose k : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by omega))
  have h₂ : ((n+1).choose (k+1) : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hk : ((n:ℚ)+1-k) = (n+1-k : ℕ) := by
    rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
  have A : (n.choose k : ℚ)*(n+1) = ((n+1).choose k : ℚ)*(n+1-k) := by
    rw [hk]
    exact_mod_cast Nat.choose_mul_succ_eq n k
  have B : ((n:ℚ)+1)*(n.choose k) = ((n+1).choose (k+1) : ℚ)*((k:ℚ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  calc
    _ = ((n:ℚ)+1-k)/(((n:ℚ)+1)*(n.choose k)) + ((k:ℚ)+1)/(((n:ℚ)+1)*(n.choose k)) := by
      congr 1
      · field_simp [h₀,h₁] <;> linear_combination A
      · field_simp [h₀,h₂] <;> linear_combination B
    _ = _ := by field_simp [h₀] <;> ring

set_option maxHeartbeats 1300000 in
lemma lift_sum {A : Type} [DecidableEq A] (B : Finset A) (m k : ℕ) (h : k ≤ m) :
    (∑ U∈B.powerset, (1:ℚ)/(m+B.card).choose (k+U.card)) =
      ((m:ℚ)+B.card+1)/((m:ℚ)+1) * (1/(m.choose k)) := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [show ((m:ℚ)+1) ≠ 0 by positivity]
  | insert b B hb ih =>
    have no (U : Finset A) (hU : U∈B.powerset) : b∉U :=
      fun hh => hb ((Finset.mem_powerset.mp hU) hh)
    have dis : Disjoint B.powerset (B.powerset.image (insert b)) := by
      apply Finset.disjoint_left.mpr
      intro U hu hv
      obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hv
      exact no _ hu (Finset.mem_insert_self _ _)
    have inject : Set.InjOn (insert b) (B.powerset : Set (Finset A)) := by
      intro U hu V hv eq
      have e := congrArg (fun P : Finset A => P.erase b) eq
      simpa only [Finset.erase_insert (no U hu),Finset.erase_insert (no V hv)] using e
    rw [Finset.powerset_insert,Finset.card_insert_of_notMem hb]
    rw [Finset.sum_union dis,Finset.sum_image inject,← Finset.sum_add_distrib]
    have hs (U : Finset A) (hu : U∈B.powerset) :
        (1:ℚ)/(m+(B.card+1)).choose (k+U.card) +
        1/(m+(B.card+1)).choose (k+(insert b U).card) =
          ((m:ℚ)+B.card+2)/((m:ℚ)+B.card+1) * (1/(m+B.card).choose (k+U.card)) := by
      have h₁ := Finset.card_le_card (Finset.mem_powerset.mp hu)
      rw [Finset.card_insert_of_notMem (no _ hu)]
      push_cast
      simpa only [Nat.add_assoc,Nat.cast_add] using reciprocal_pascal (m+B.card) (k+U.card) (by omega)
    rw [Finset.sum_congr rfl hs,← Finset.mul_sum,ih]
    push_cast
    have hz : (m:ℚ)+B.card+1 ≠ 0 := by positivity
    field_simp
    ring

def preserves {V A : Type} (tag : V→A) (p : Perm V) : Prop := ∀ x, tag (p x)=tag x

lemma fiber_eval {V A : Type} (tag : V→A) (p : ∀ j, Perm {x // tag x=j})
    {j : A} (y : {x // tag x=j}) :
    (p (tag y.val) ⟨y.val,rfl⟩).val=(p j y).val := by
  rcases y with ⟨x,hx⟩
  subst j
  rfl

noncomputable def joinFibers {V A : Type} (tag : V→A)
    (p : ∀ j, Perm {x // tag x=j}) : Perm V where
  toFun x := (p (tag x) ⟨x,rfl⟩).val
  invFun x := ((p (tag x)).symm ⟨x,rfl⟩).val
  left_inv x := by
    let y := p (tag x) ⟨x,rfl⟩
    change ((p (tag y.val)).symm ⟨y.val,rfl⟩).val=x
    have h₁ := (p (tag x)).symm_apply_apply ⟨x,rfl⟩
    exact (fiber_eval tag (fun j => (p j).symm) y).trans (congrArg Subtype.val h₁)
  right_inv x := by
    let y := (p (tag x)).symm ⟨x,rfl⟩
    change (p (tag y.val) ⟨y.val,rfl⟩).val=x
    have h₁ := (p (tag x)).apply_symm_apply ⟨x,rfl⟩
    exact (fiber_eval tag p y).trans (congrArg Subtype.val h₁)

lemma join_preserves {V A : Type} (tag : V→A) (p : ∀ j, Perm {x // tag x=j}) :
    preserves tag (joinFibers tag p) := fun x => (p _ ⟨x,rfl⟩).property

noncomputable def fiberPermEquiv {V A : Type} (tag : V→A) :
    {p : Perm V // preserves tag p} ≃ (∀ j, Perm {x // tag x=j}) where
  toFun p j := p.val.subtypePerm (fun x => by rw [p.property x])
  invFun p := ⟨joinFibers tag p,join_preserves tag p⟩
  left_inv p := Subtype.ext (Equiv.ext fun x => rfl)
  right_inv p := by
    funext j
    ext x
    obtain ⟨x,hx⟩ := x
    change (p (tag x) ⟨x,rfl⟩).val=(p j ⟨x,hx⟩).val
    subst j
    rfl

def preservesSet {A : Type} (p : Perm A) (S : Finset A) : Prop :=
  ∀ x, p x∈S ↔ x∈S

lemma preservesSet_eq {A : Type} [DecidableEq A] (p : Perm A) (S : Finset A) :
    preservesSet p S ↔ preserves (fun a => decide (a∈S)) p := by
  unfold preservesSet preserves
  refine forall_congr' (fun i => ?_)
  simp

set_option maxHeartbeats 1300000 in
lemma set_invariance_prob {A : Type} [Fintype A] [DecidableEq A] (S : Finset A) :
    probability (fun p : Perm A => preservesSet p S) = (1:ℚ)/(Fintype.card A).choose S.card := by
  classical
  let tag (x : A) : Bool := decide (x∈S)
  rw [prob_congr (fun p => preservesSet_eq p S)]
  change probability (fun p : Perm A => preserves tag p) = _
  have i (b : Bool) : Fintype {x // tag x=b} := Fintype.ofFinite _
  letI : ∀ b, Fintype {x // tag x=b} := i
  have hT : Fintype.card {x // tag x=true} = S.card := by
    rw [← Fintype.card_coe S]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (by intro x; simp [tag]))
  have hF : Fintype.card {x // tag x=false} = Fintype.card A - S.card := by
    have h : (Finset.univ \ S).card=Fintype.card A - S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),Finset.card_univ]
    rw [← h,← Fintype.card_coe]
    refine Fintype.card_congr (Equiv.subtypeEquivRight (fun x => ?_))
    simp [tag]
  have hc :
      (event fun p : Perm A => preserves tag p).card =
        S.card.factorial * (Fintype.card A-S.card).factorial := by
    rw [card_event, Fintype.card_congr (fiberPermEquiv tag),Fintype.card_pi,
      Fintype.prod_bool]
    simp [Fintype.card_perm,hT,hF,mul_comm]
  unfold probability
  have le : S.card ≤ Fintype.card A := by simpa using Finset.card_le_card (Finset.subset_univ S)
  rw [hc,Fintype.card_perm,Nat.cast_mul,Nat.cast_choose ℚ le]
  have h₁ : ((S.card.factorial : ℕ) : ℚ) ≠ 0 := by positivity
  have h₂ : ((((Fintype.card A-S.card).factorial) : ℕ) : ℚ) ≠ 0 := by positivity
  have h₃ : (((Fintype.card A).factorial : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp

set_option maxHeartbeats 1400000 in
lemma trace_bound {A : Type} [Fintype A] [DecidableEq A] (P S : Finset A) (hS : S ⊆ P) :
    probability (fun p : Perm A => ∃ U : Finset A, U ∩ P = S ∧ preservesSet p U) ≤
      ((Fintype.card A : ℚ)+1)/((P.card : ℚ)+1) *
        (1/(P.card.choose S.card)) := by
  classical
  let B : Finset A := Finset.univ \ P
  have cover : P.card+B.card=Fintype.card A := by
    have h := Finset.card_le_card (Finset.subset_univ P)
    simp only [Finset.card_univ] at h
    simp [B,Finset.card_sdiff_of_subset,Nat.add_sub_of_le h]
  have incl (p : Perm A) (hp : ∃ U, U ∩ P = S ∧ preservesSet p U) :
      ∃ U∈B.powerset, preservesSet p (S ∪ U) := by
    obtain ⟨U,he,hp⟩ := hp
    refine ⟨U \ P,Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl),?_⟩
    rw [← he]
    have eq : (U ∩ P) ∪ (U \ P) = U := by ext x; simp <;> tauto
    exact eq.symm ▸ hp
  refine (prob_mono incl).trans ((prob_finite_union _ _).trans_eq ?_)
  simp only [set_invariance_prob]
  have same (U : Finset A) (hU : U ∈ B.powerset) :
      (S ∪ U).card = S.card+U.card := by
    apply Finset.card_union_of_disjoint
    exact Finset.disjoint_left.mpr fun x hx hy =>
      (Finset.mem_sdiff.mp ((Finset.mem_powerset.mp hU) hy)).2 (hS hx)
  rw [Finset.sum_congr rfl (fun U hU => by rw [same U hU,← cover]),
    lift_sum B _ _ (Finset.card_le_card hS), ← Nat.cast_add, cover]

abbrev Sheets (d t : ℕ) := Fin d × Fin t
abbrev Coord (h u : ℕ) := Fin h × Fin u

abbrev Fiber {h d t u : ℕ} (part : Fin h → Fin d → Fin u) (k : Coord h u) :=
  { x : Sheets d t // part k.1 x.1 = k.2 }

abbrev Choices {h d u : ℕ} (t : ℕ) (part : Fin h → Fin d → Fin u) :=
  ∀ k : Coord h u, Perm (Fiber (t := t) part k)

abbrev BlockValid {h d t u : ℕ} (part : Fin h → Fin d → Fin u)
    (w : Fin h → Perm (Sheets d t)) := ∀ j x, part j (w j x).1=part j x.1

noncomputable def choicesEquiv {h d t u : ℕ} (part : Fin h → Fin d → Fin u) :
    {w // BlockValid (t := t) part w} ≃ Choices t part where
  toFun w k := (fiberPermEquiv (fun x : Sheets d t => part k.1 x.1)
    ⟨w.val k.1,w.property k.1⟩) k.2
  invFun c := ⟨fun j => joinFibers (fun x : Sheets d t => part j x.1) (fun p => c (j,p)),
    fun j => join_preserves (fun x : Sheets d t => part j x.1) (fun p => c (j,p))⟩
  left_inv w := by
    apply Subtype.ext
    funext j
    exact congrArg Subtype.val ((fiberPermEquiv (fun x : Sheets d t => part j x.1)).symm_apply_apply
      ⟨w.val j,w.property j⟩)
  right_inv c := by
    funext k
    rcases k with ⟨j,p⟩
    exact congrFun ((fiberPermEquiv (fun x : Sheets d t => part j x.1)).apply_symm_apply
      (fun y => c (j,y))) p

noncomputable def moves {h d t u : ℕ} {part : Fin h → Fin d → Fin u}
    (c : Choices t part) (j : Fin h) (x : Sheets d t) : Sheets d t :=
  (c (j,part j x.1) ⟨x,rfl⟩).val

lemma moves_inv {h d t u : ℕ} (part : Fin h → Fin d → Fin u) (c : Choices t part) (j : Fin h)
    (x : Sheets d t) : ((choicesEquiv part).symm c).val j x = moves c j x := rfl

def siteBlock {h d u : ℕ} (part : Fin h → Fin d → Fin u) (i : Fin d) (j : Fin h) : Coord h u :=
  (j,part j i)

def siteBlocks {h d u : ℕ} (part : Fin h → Fin d → Fin u) (i : Fin d) : Finset (Coord h u) :=
  Finset.univ.image (siteBlock part i)

def typeNear {h d u : ℕ} (part : Fin h → Fin d → Fin u) (i k : Fin d) : Prop :=
  ∃ j, part j i=part j k

lemma disjoint_sites {h d u : ℕ} (part : Fin h → Fin d → Fin u) {i k : Fin d}
    (he : ¬ typeNear part i k) : Disjoint (siteBlocks part i) (siteBlocks part k) := by
  apply Finset.disjoint_left.mpr
  intro s hs hs'
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨j',_,heq⟩ := Finset.mem_image.mp hs'
  have h := congrArg Prod.fst heq
  change j'=j at h
  subst j'
  exact he ⟨j,(congrArg Prod.snd heq).symm⟩

noncomputable def blockTypes {h d u : ℕ} (part : Fin h → Fin d → Fin u) (k : Coord h u) :=
  (Finset.univ : Finset (Fin d)).filter (fun i => part k.1 i=k.2)

lemma fiber_card {h d t u : ℕ} (part : Fin h → Fin d → Fin u) (k : Coord h u) :
    Fintype.card (Fiber (t := t) part k)=(blockTypes part k).card*t := by
  classical
  let e : Fiber (t := t) part k ≃ ↥(blockTypes part k) × Fin t :=
    { toFun := fun x => (⟨x.val.1,by simp [blockTypes,x.property]⟩,x.val.2)
      invFun := fun a => ⟨(a.1.val,a.2),(Finset.mem_filter.mp a.1.property).2⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := by intro x; cases x; rfl }
  rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin]

lemma site_card {h d t u D : ℕ} (part : Fin h → Fin d → Fin u)
    (hD : ∀ j i, ((Finset.univ : Finset (Fin d)).filter (fun k => part j k=part j i)).card ≤ D)
    (i : Fin d) (j : Fin h) :
    t ≤ Fintype.card (Fiber (t := t) part (siteBlock part i j)) ∧
       Fintype.card (Fiber (t := t) part (siteBlock part i j)) ≤ D*t := by
  rw [fiber_card]
  constructor
  · have hi : i∈blockTypes part (siteBlock part i j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    simpa using Nat.mul_le_mul_right t (Finset.card_pos.mpr ⟨i,hi⟩)
  · exact Nat.mul_le_mul_right t (hD j i)

lemma marginal {A I : Type} [Fintype I] [DecidableEq I] {B : I→Type}
    [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] (i : I) (P : B i→Prop) :
    probability (fun w : ∀ j,B j => P (w i)) = probability P := by
  classical
  let E := (∀ j : {j // j≠i}, B j.val)
  let e : (∀ j, B j) ≃ B i × E := Equiv.piSplitAt i B
  have he : probability (fun w : E => True) = 1 := by
    unfold probability
    simp [event, show (Fintype.card E : ℚ) ≠ 0 by positivity]
  calc
    _ = probability (fun w => (fun x : B i × E => P x.1 ∧ True) (e w)) :=
      prob_congr fun w => ⟨fun h => ⟨h,trivial⟩,And.left⟩
    _ = probability (fun x : B i × E => P x.1 ∧ True) :=
      prob_equiv e (fun x : B i × E => P x.1 ∧ True)
    _ = _ := (prob_prod P (fun _ : E => True)).trans (by rw [he,mul_one])

noncomputable def pin {h d t u : ℕ} (part : Fin h → Fin d → Fin u) (k : Coord h u) (I : Finset (Fin d)) :
    Finset (Fiber (t := t) part k) := event (fun x => x.val.1∈I)

noncomputable def liftTo {h d t u : ℕ} (part : Fin h → Fin d → Fin u) (k : Coord h u)
    (S : Finset (Sheets d t)) :
    Finset (Fiber (t := t) part k) := event (fun x => x.val∈S)

lemma pin_card {h d t u : ℕ} (part : Fin h → Fin d → Fin u) (k : Coord h u) (I : Finset (Fin d))
    (hI : ∀ i∈I, part k.1 i=k.2) :
    (pin (t := t) part k I).card=I.card*t := by
  classical
  let P := pin (t := t) part k I
  let e : ↥P ≃ ↥I × Fin t :=
    { toFun := fun x => (⟨x.val.val.1,(mem_event (P := fun x : Fiber (t := t) part k => x.val.1∈I)).mp x.property⟩,x.val.val.2)
      invFun := fun y => ⟨⟨(y.1.val,y.2),hI _ y.1.property⟩,
        (mem_event (P := fun x : Fiber (t := t) part k => x.val.1∈I)).mpr y.1.property⟩
      left_inv := fun x => Subtype.ext (Subtype.ext rfl)
      right_inv := by intro y; cases y; rfl }
  rw [← Fintype.card_coe P,Fintype.card_congr e,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin]

lemma lift_card {h d t u : ℕ} (part : Fin h → Fin d → Fin u) (k : Coord h u)
    (S : Finset (Sheets d t)) (hS : ∀ x∈S, part k.1 x.1=k.2) :
    (liftTo part k S).card=S.card := by
  classical
  refine Finset.card_bij' (fun x _ => x.val) (fun x h => ⟨x,hS x h⟩) ?_ ?_ ?_ ?_
  · intro x hx; exact (mem_event (P := fun x : Fiber (t := t) part k => x.val∈S)).mp hx
  · intro x hx; exact (mem_event (P := fun x : Fiber (t := t) part k => x.val∈S)).mpr hx
  · intro x hx; exact Subtype.ext rfl
  · intro x hx; rfl

def traceAt {h d t u : ℕ} (part : Fin h → Fin d → Fin u) (k : Coord h u)
    (I : Finset (Fin d)) (S : Finset (Sheets d t)) (c : Choices t part) : Prop :=
  ∃ U : Finset (Fiber (t := t) part k), U ∩ pin part k I=liftTo part k S ∧ preservesSet (c k) U

lemma trace_dep {h d t u : ℕ} (part : Fin h → Fin d → Fin u) (k : Coord h u)
    (I : Finset (Fin d)) (S : Finset (Sheets d t)) :
    depends (traceAt part k I S) ({k} : Finset (Coord h u)) := by
  intro f g he
  unfold traceAt
  rw [he k (Finset.mem_singleton_self _)]

noncomputable def typeSheets {d t : ℕ} (I : Finset (Fin d)) : Finset (Sheets d t) :=
  I.product Finset.univ

lemma typeSheets_card {d t : ℕ} (I : Finset (Fin d)) :
    (typeSheets (t := t) I).card=I.card*t := by simp [typeSheets]

lemma restrict_trace {h d t u : ℕ} (part : Fin h → Fin d → Fin u)
    (c : Choices t part) (U : Finset (Sheets d t))
    (hU : ∀ j x, moves c j x∈U ↔ x∈U) (k : Coord h u)
    (I : Finset (Fin d)) (S : Finset (Sheets d t))
    (hT : U ∩ typeSheets I=S) :
    traceAt part k I S c := by
  refine ⟨liftTo part k U,?_,?_⟩
  · ext x
    rw [Finset.mem_inter,show x∈liftTo part k U ↔ x.val∈U from mem_event,
      show x∈pin part k I ↔ x.val.1∈I from mem_event,
      show x∈liftTo part k S ↔ x.val∈S from mem_event,← hT]
    simp [typeSheets]
  · rintro ⟨x,hx⟩
    have he := hU k.1 x
    unfold moves at he
    rcases k with ⟨j,p⟩
    dsimp at hx
    subst p
    simpa only [liftTo,mem_event] using he

lemma trace_probability {h d t u : ℕ} (part : Fin h → Fin d → Fin u)
    (k : Coord h u) (I : Finset (Fin d)) (S : Finset (Sheets d t))
    (hI : ∀ i∈I, part k.1 i=k.2) (hS : S ⊆ typeSheets I) :
    probability (traceAt part k I S) ≤
      ((Fintype.card (Fiber (t := t) part k) : ℚ)+1)/((I.card*t : ℕ)+1:ℚ) *
        (1/((I.card*t).choose S.card : ℚ)) := by
  let P (p : Perm (Fiber (t := t) part k)) :=
    ∃ U, U ∩ pin part k I = liftTo part k S ∧ preservesSet p U
  change probability (fun c : Choices t part => P (c k)) ≤ _
  refine (marginal (A := Coord h u) (B := fun k => Perm (Fiber (t := t) part k)) k P).le.trans ?_
  have he : ∀ x∈S, part k.1 x.1=k.2 := fun x hx =>
    hI _ (Finset.mem_product.mp (hS hx)).1
  have hss : liftTo part k S ⊆ pin part k I := by
    intro x hx
    have h := (mem_event (P := fun x : Fiber (t := t) part k => x.val∈S)).mp hx
    exact (mem_event (P := fun x : Fiber (t := t) part k => x.val.1∈I)).mpr
      (Finset.mem_product.mp (hS h)).1
  simpa only [pin_card part k I hI,lift_card part k S he] using
    trace_bound (pin part k I) (liftTo part k S) hss

lemma prob_disjoint_or {A : Type} [Fintype A] (P Q : A→Prop)
    (h : ∀ a, P a → Q a → False) :
    probability (fun a => P a ∨ Q a) = probability P + probability Q := by
  classical
  have dis : Disjoint (event P) (event Q) := Finset.disjoint_left.mpr fun a hp hq =>
    h a (mem_event.mp hp) (mem_event.mp hq)
  have hu : event (fun a => P a ∨ Q a) = event P ∪ event Q := by
    ext a
    simp only [mem_event,Finset.mem_union]
  simp only [probability,hu,Finset.card_union_of_disjoint dis,Nat.cast_add,add_div]

lemma prob_disjoint_many {A I : Type} [Fintype A] [DecidableEq I] (S : Finset I) (P : I→A→Prop)
    (h : ∀ i∈S, ∀ j∈S, i≠j → ∀ a, P i a → P j a → False) :
    probability (fun a => ∃ i∈S, P i a) = ∑ i∈S, probability (P i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h : event (fun a => ∃ i∈(∅ : Finset I), P i a) = ∅ := by ext a; simp [mem_event]
    unfold probability
    rw [h]
    simp
  | insert i S hi ih =>
    have hr (a : A) : (∃ j∈insert i S, P j a) ↔ (P i a ∨ ∃ j∈S, P j a) := by
      simp [Finset.exists_mem_insert]
    rw [prob_congr hr,prob_disjoint_or,Finset.sum_insert hi,ih]
    · intro j hj k hk hne
      exact h j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hne
    · intro a ha hq
      obtain ⟨j,hj,hj'⟩ := hq
      exact h i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) (fun e => hi (e.symm ▸ hj))
        a ha hj'

lemma probability_diff {A : Type} [Fintype A] (P Q : A→Prop) :
    probability (fun a => P a ∧ ¬Q a) = probability P - probability (fun a => P a ∧ Q a) := by
  classical
  have h := prob_disjoint_or (fun a => P a ∧ ¬Q a) (fun a => P a ∧ Q a)
    (fun a ha hb => ha.2 hb.2)
  have he (a : A) : (P a ∧ ¬Q a) ∨ (P a ∧ Q a) ↔ P a := by tauto
  rw [prob_congr he] at h
  linarith

lemma bounded_not_power (q : ℚ) (hq : 0 ≤ q) (h1 : q ≤ 1) (m : ℕ) :
    (1-q)^m * (1+(m:ℚ)*q) ≤ 1 := by
  induction m with
  | zero => simp
  | succ n ih =>
    have hx : (1-q)^n ≥ 0 := pow_nonneg (by linarith) _
    have hq' : (1-q)*(1+((n:ℚ)+1)*q) ≤ 1+(n:ℚ)*q := by
      have h := mul_nonneg (by positivity : 0 ≤ (n:ℚ)+1) (sq_nonneg q)
      nlinarith
    rw [pow_succ,Nat.cast_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hq' hx).trans ih

lemma cutoff_multiplier (M d m : ℕ) (p : ℚ) (hM : d ≤ M*(m+2))
    (hp : 0 < p) (hp' : p ≤ 1) :
    (d:ℚ)*(1-p)^m ≤ (3:ℚ)*M/p := by
  have h := bounded_not_power p hp.le hp' m
  have ha : (0:ℚ) ≤ (1-p)^m := pow_nonneg (sub_nonneg.mpr hp') _
  have he : (d:ℚ) ≤ M*((m:ℚ)+2) := by exact_mod_cast hM
  rw [le_div_iff₀ hp]
  calc
    _ = (1-p)^m * ((d:ℚ)*p) := by ring
    _ ≤ (1-p)^m * ((M:ℚ)*((m:ℚ)+2)*p) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hp.le) ha
    _ ≤ (1-p)^m * (((3:ℚ)*M)*(1+(m:ℚ)*p)) := by
      apply mul_le_mul_of_nonneg_left _ ha
      have m0 : (0:ℚ) ≤ (m:ℚ)*p := by positivity
      have mm : (0:ℚ) ≤ M := by positivity
      have hq : ((m:ℚ)+2)*p ≤ 3*(1+(m:ℚ)*p) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hq mm]
    _ ≤ _ := by
      rw [show (1-p)^m * (3*↑M*(1+↑m*p)) = (3*↑M)*((1-p)^m*(1+↑m*p)) by ring]
      exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (mul_one _)

lemma choose_central_lower {n r k : ℕ} (h₁ : r ≤ k) (h₂ : r ≤ n-k) (h₃ : k ≤ n) :
    n.choose r ≤ n.choose k := by
  have H {a b : ℕ} (le : a ≤ b) (hv : 2*b ≤ n) : n.choose a ≤ n.choose b := by
    induction b with
    | zero =>
      have he : a=0 := by omega
      simp [he]
    | succ b ih =>
      by_cases e : a=b+1
      · simp [e]
      · have step : n.choose b ≤ n.choose (b+1) := by
          have hl : b+1 ≤ n-b := by omega
          have hp := Nat.choose_succ_right_eq n b
          have hc := Nat.mul_le_mul_left (n.choose b) hl
          rw [← hp] at hc
          exact Nat.le_of_mul_le_mul_right hc (by omega)
        exact (ih (by omega) (by omega)).trans step
  by_cases h : 2*k ≤ n
  · exact H h₁ h
  · rw [← Nat.choose_symm h₃]
    exact H h₂ (by omega)

lemma lower_choose_pow (n k : ℕ) (h : 2*k ≤ n) :
    ((n:ℚ)/2)^k/(k.factorial:ℚ) ≤ (n.choose k:ℚ) := by
  have hsub : (n:ℚ)/2 ≤ ((n+1-k : ℕ) : ℚ) := by
    rw [div_le_iff₀ (by norm_num : (0:ℚ) < 2),mul_comm]
    exact_mod_cast (by omega : n ≤ 2*(n+1-k))
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsub _) (by positivity)).trans
    (Nat.pow_le_choose k n)

lemma pow_recip_mono {a b : ℚ} (h : 0 < a) (hle : a ≤ b) (m : ℕ) :
    (1/b)^m ≤ (1/a)^m :=
  pow_le_pow_left₀ (by have hb := h.trans_le hle; positivity) (one_div_le_one_div_of_le h hle) _

lemma fix_one_prob {A : Type} [Fintype A] [DecidableEq A] (x : A) :
    probability (fun p : Perm A => p x=x) = (1:ℚ)/(Fintype.card A) := by
  classical
  have h (p : Perm A) : p x=x ↔ preservesSet p {x} := by
    constructor
    · intro hp a
      simp only [Finset.mem_singleton]
      constructor
      · intro he
        exact p.injective (he.trans hp.symm)
      · rintro rfl
        exact hp
    · intro e
      simpa using (e x).2 (Finset.mem_singleton_self x)
  rw [prob_congr h,set_invariance_prob]
  simp

lemma fix_pair_bound {A : Type} [Fintype A] [DecidableEq A] (x y : A) (hne : x≠y) (t : ℕ)
    (ht : 2 ≤ t) (hT : t ≤ Fintype.card A) :
    probability (fun p : Perm A => p x=x ∧ p y=y) ≤
      (2:ℚ)/((t:ℚ)-1) * (1/(Fintype.card A)) := by
  classical
  have hp (p : Perm A) (h : p x=x ∧ p y=y) : preservesSet p {x,y} := by
    intro a
    have X : p a=x ↔ a=x := ⟨fun e => p.injective (e.trans h.1.symm),fun e => e.symm ▸ h.1⟩
    have Y : p a=y ↔ a=y := ⟨fun e => p.injective (e.trans h.2.symm),fun e => e.symm ▸ h.2⟩
    simp [X,Y]
  refine (prob_mono hp).trans ?_
  rw [set_invariance_prob,Finset.card_insert_of_notMem (by simpa using hne),Finset.card_singleton]
  let n := Fintype.card A
  have hn : (1:ℚ) < n := by exact_mod_cast (show 1 < n by omega)
  have ht' : (1:ℚ) < t := by exact_mod_cast (show 1 < t by omega)
  have hT' : (t:ℚ) ≤ n := by exact_mod_cast hT
  change (1:ℚ)/((n.choose 2):ℚ) ≤ _
  rw [Nat.cast_choose_two]
  have expr : (1:ℚ)/(↑n*(↑n-1)/2) = (2:ℚ)/(↑n-1)*(1/↑n) := by
    field_simp [ne_of_gt (by linarith : (0:ℚ) < n),ne_of_gt (by linarith : (0:ℚ)<↑n-1)] <;> ring
  rw [expr]
  gcongr

def rowFix {h d t u : ℕ} (part : Fin h → Fin d → Fin u) (i : Fin d) (a : Fin t)
    (j : Fin h) (c : Choices t part) : Prop :=
  c (siteBlock part i j) ⟨(i,a),rfl⟩ = ⟨(i,a),rfl⟩

def fixedSheet {h d t u : ℕ} (part : Fin h → Fin d → Fin u) (i : Fin d) (a : Fin t)
    (c : Choices t part) : Prop := ∀ j, rowFix part i a j c

def fixedType {h d t u : ℕ} (part : Fin h → Fin d → Fin u) (i : Fin d)
    (c : Choices t part) : Prop := ∃ a : Fin t, fixedSheet part i a c

lemma fixedType_dep {h d t u : ℕ} (part : Fin h → Fin d → Fin u) (i : Fin d) :
    depends (fixedType (t := t) part i) (siteBlocks part i) := by
  intro f g he
  unfold fixedType fixedSheet rowFix
  refine exists_congr (fun a => forall_congr' (fun j => ?_))
  rw [he _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)]

lemma fixedSheet_eq {h d t u : ℕ} (part : Fin h → Fin d → Fin u) (i : Fin d) (a : Fin t)
    (c : Choices t part) : fixedSheet part i a c ↔ ∀ j, moves c j (i,a)=(i,a) := by
  unfold fixedSheet rowFix moves
  exact forall_congr' (fun j => ⟨congrArg Subtype.val,fun h => Subtype.ext h⟩)

set_option maxHeartbeats 430000 in
lemma injective_factors {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A : I→Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (F : J↪I) (P : ∀ j, A (F j)→Prop) :
    probability (fun c : ∀ i, A i => ∀ j, P j (c (F j))) =
      ∏ j, probability (P j) := by
  classical
  have dp (j : J) (hj : j∈(Finset.univ : Finset J)) :
      depends (fun c : ∀ i, A i => P j (c (F j))) {F j} := by
    intro f g he
    change P j (f (F j)) ↔ P j (g (F j))
    rw [he _ (Finset.mem_singleton_self _)]
  have ds : ((Finset.univ : Finset J) : Set J).PairwiseDisjoint
      (fun j => ({F j} : Finset I)) := by
    intro j _ k _ hn
    simp only [Finset.disjoint_singleton]
    exact fun e => hn (F.injective e)
  have hr := independent_family (A := A)
    Finset.univ (fun j => {F j}) (fun j c => P j (c (F j))) dp ds
  simp only [Finset.mem_univ,true_implies] at hr
  calc
    _ = ∏ j, probability (fun c : ∀ i, A i => P j (c (F j))) := hr
    _ = _ := Finset.prod_congr rfl (fun j _ => marginal (A := I) (B := A) (F j) (P j))

lemma row_factors {h d t u : ℕ} (part : Fin h → Fin d → Fin u) (i : Fin d)
    (P : ∀ j : Fin h, Perm (Fiber (t := t) part (siteBlock part i j))→Prop) :
    probability (fun c : Choices t part => ∀ j, P j (c (siteBlock part i j))) =
      ∏ j, probability (P j) := by
  let F : Fin h↪Coord h u := ⟨siteBlock part i,fun _ _ e => congrArg Prod.fst e⟩
  exact injective_factors (A := fun k => Perm (Fiber (t := t) part k)) F P

set_option maxHeartbeats 450000 in
lemma fixedType_bound {h d t u D : ℕ} (part : Fin h → Fin d → Fin u)
    (hD : ∀ j i, ((Finset.univ : Finset (Fin d)).filter (fun k => part j k=part j i)).card ≤ D)
    (hd : 1 ≤ D) (hh : 2 ≤ h) (ht : 2^h*2+1 ≤ t) (i : Fin d) :
    (1:ℚ)/(2*(D:ℚ)^h*(t:ℚ)^(h-1)) ≤ probability (fixedType (t := t) part i) := by
  classical
  let N (j : Fin h) := Fintype.card (Fiber (t := t) part (siteBlock part i j))
  let P : ℚ := ∏ j, 1/(N j : ℚ)
  have posT : 2 ≤ t := by have h := Nat.one_le_pow h 2 (by decide); omega
  have ppos : 0 ≤ P := Finset.prod_nonneg fun _ _ => by positivity
  have each (a : Fin t) : probability (fixedSheet part i a)=P := by
    let p (j : Fin h) (w : Perm (Fiber (t := t) part (siteBlock part i j))) := w ⟨(i,a),rfl⟩=⟨(i,a),rfl⟩
    change probability (fun c : Choices t part => ∀ j, p j (c (siteBlock part i j))) = _
    rw [row_factors part i p]
    exact Finset.prod_congr rfl (fun j _ => fix_one_prob _)
  have two (a b : Fin t) (hne : a≠b) :
      probability (fun c : Choices t part => fixedSheet part i a c ∧ fixedSheet part i b c) ≤
      ((2:ℚ)/((t:ℚ)-1))^h * P := by
    let p (j : Fin h) (w : Perm (Fiber (t := t) part (siteBlock part i j))) :=
      w ⟨(i,a),rfl⟩=⟨(i,a),rfl⟩ ∧ w ⟨(i,b),rfl⟩=⟨(i,b),rfl⟩
    have he (c : Choices t part) : fixedSheet part i a c ∧ fixedSheet part i b c ↔
        ∀ j, p j (c (siteBlock part i j)) := forall_and.symm
    rw [prob_congr he,row_factors part i p]
    have q : (((2:ℚ)/((t:ℚ)-1))^h) = ∏ _ : Fin h, ((2:ℚ)/((t:ℚ)-1)) := by
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    rw [q,show P=∏ j : Fin h, 1/(N j:ℚ) from rfl,← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ => prob_pos _) ?_
    intro j hj
    exact fix_pair_bound _ _ (fun e => hne (congrArg (fun x => x.val.2) e))
      t posT (site_card part hD i j).1
  let iso (a : Fin t) (c : Choices t part) := fixedSheet part i a c ∧ ∀ b≠a, ¬fixedSheet part i b c
  have frac : ((t:ℚ)-1)*(((2:ℚ)/((t:ℚ)-1))^h) ≤ 1/2 := by
    have ht' : (1:ℚ) < t := by exact_mod_cast (show 1 < t by omega)
    have he : (2:ℚ)^h * 2 ≤ (t:ℚ)-1 := by
      have he : (2:ℚ)^h * 2 + 1 ≤ t := by exact_mod_cast ht
      linarith
    have hp : (t:ℚ)-1 ≤ ((t:ℚ)-1)^(h-1) := by
      have h2 : (2:ℚ) ≤ t := by exact_mod_cast posT
      have e := pow_le_pow_right₀ (show (1:ℚ) ≤ (t:ℚ)-1 by linarith) (by omega : 1 ≤ h-1)
      simpa only [pow_one] using e
    rw [div_pow,← mul_div_assoc,div_le_iff₀ (pow_pos (by linarith : (0:ℚ) < (t:ℚ)-1) _)]
    have w : ((t:ℚ)-1)^h = ((t:ℚ)-1)^(h-1)*((t:ℚ)-1) := by
      calc _ = ((t:ℚ)-1)^((h-1)+1) := congrArg (fun m => ((t:ℚ)-1)^m) (by omega)
           _ = _ := pow_succ _ _
    rw [w]
    have h' := mul_le_mul_of_nonneg_right (he.trans hp) (show (0:ℚ) ≤ (t:ℚ)-1 by linarith)
    nlinarith
  have iso_bound (a : Fin t) : P/2 ≤ probability (iso a) := by
    let Q (c : Choices t part) := ∃ b∈(Finset.univ.erase a), fixedSheet part i b c
    have hI : probability (iso a) = P - probability (fun c => fixedSheet part i a c ∧ Q c) := by
      have he (c : Choices t part) : iso a c ↔ fixedSheet part i a c ∧ ¬Q c := by
        simp [iso,Q,not_exists]
      rw [prob_congr he,probability_diff,each]
    have hf : probability (fun c : Choices t part => fixedSheet part i a c ∧ Q c) ≤
        P/2 := by
      calc
        _ ≤ probability (fun c : Choices t part => ∃ b∈Finset.univ.erase a,
              fixedSheet part i a c ∧ fixedSheet part i b c) := by
          apply prob_mono
          rintro c ⟨ha,b,hb,hf⟩
          exact ⟨b,hb,ha,hf⟩
        _ ≤ ∑ b∈Finset.univ.erase a, probability
              (fun c : Choices t part => fixedSheet part i a c ∧ fixedSheet part i b c) :=
          prob_finite_union _ _
        _ ≤ ∑ _ ∈ Finset.univ.erase a, ((2:ℚ)/((t:ℚ)-1))^h * P :=
          Finset.sum_le_sum fun b hb => two a b (Ne.symm (Finset.mem_erase.mp hb).1)
        _ ≤ _ := by
          rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ a),Finset.card_univ,Fintype.card_fin]
          simp only [nsmul_eq_mul,Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_one,← mul_assoc]
          linarith [mul_le_mul_of_nonneg_right frac ppos]
    rw [hI]
    linarith
  have cnt : (t:ℚ)*(P/2) ≤ probability (fixedType (t := t) part i) := by
    have dis (a : Fin t) (_ : a∈(Finset.univ : Finset (Fin t)))
        (b : Fin t) (_ : b∈(Finset.univ : Finset (Fin t))) (hn : a≠b) (c : Choices t part)
        (ha : iso a c) (hb : iso b c) : False := ha.2 b (Ne.symm hn) hb.1
    calc
      _ = ∑ a : Fin t, P/2 := by simp
      _ ≤ ∑ a : Fin t, probability (iso a) := Finset.sum_le_sum fun a _ => iso_bound a
      _ = probability (fun c => ∃ a∈(Finset.univ : Finset (Fin t)), iso a c) :=
        (prob_disjoint_many _ iso dis).symm
      _ ≤ probability (fixedType (t := t) part i) := prob_mono fun _ ⟨a,_,ha⟩ => ⟨a,ha.1⟩
  have lp : (1/((D:ℚ)*(t:ℚ)))^h ≤ P := by
    have q : (1/((D:ℚ)*(t:ℚ)))^h = ∏ _ : Fin h, (1/((D:ℚ)*(t:ℚ))) := by simp
    rw [q]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) ?_
    intro j _
    have hpos : (0:ℚ) < N j := by
      have he : t ≤ N j := (site_card (t := t) part hD i j).1
      exact_mod_cast (show 0 < N j by omega)
    apply one_div_le_one_div_of_le hpos
    exact_mod_cast (site_card part hD i j).2
  refine le_trans ?_ cnt
  calc
    _ = (t:ℚ) * ((1/((D:ℚ)*(t:ℚ)))^h/2) := by
      have w : (t:ℚ)^h = (t:ℚ)^(h-1)*(t:ℚ) := by
        calc _ = (t:ℚ)^((h-1)+1) := congrArg (fun m => (t:ℚ)^m) (by omega)
             _ = _ := pow_succ _ _
      rw [div_pow,mul_pow,w]
      field_simp [ne_of_gt (by positivity : (0:ℚ) < D),ne_of_gt (by exact_mod_cast (show 0 < t by omega) : (0:ℚ) < t)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right lp (by norm_num)) (by positivity)

lemma trace_easy {h d t u D : ℕ} (part : Fin h → Fin d → Fin u)
    (k : Coord h u) (I : Finset (Fin d)) (S : Finset (Sheets d t))
    (hD : 1 ≤ D) (hB : Fintype.card (Fiber (t := t) part k) ≤ D*t) (hN : I.Nonempty)
    (hI : ∀ i∈I, part k.1 i=k.2) (hS : S ⊆ typeSheets I) :
    probability (traceAt part k I S) ≤
      (D:ℚ) * (1/((I.card*t).choose S.card : ℚ)) := by
  refine (trace_probability part k I S hI hS).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hi : 1 ≤ I.card := Finset.card_pos.mpr hN
  have hB' : (Fintype.card (Fiber (t := t) part k) : ℚ) ≤ (D:ℚ)*(t:ℚ) := by exact_mod_cast hB
  have hD' : (1:ℚ) ≤ D := by exact_mod_cast hD
  have hI' : (1:ℚ) ≤ I.card := by exact_mod_cast hi
  push_cast
  apply (div_le_iff₀ (by positivity)).2
  have hm := mul_le_mul_of_nonneg_right hI' (show (0:ℚ) ≤ (D:ℚ)*(t:ℚ) by positivity)
  nlinarith

def rowCoords (h u : ℕ) (j : Fin h) : Finset (Coord h u) :=
  Finset.univ.filter (fun k : Coord h u => k.1=j)

lemma row_coords_disjoint {h u : ℕ} {a b : Fin h} (hn : a≠b) :
    Disjoint (rowCoords h u a) (rowCoords h u b) := by
  apply Finset.disjoint_left.mpr
  intro k ha hb
  exact hn ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)

lemma by_rows {h d t u : ℕ} (part : Fin h → Fin d → Fin u) (P : Fin h → Choices t part → Prop)
    (hp : ∀ j, depends (P j) (rowCoords h u j)) :
    probability (fun w => ∀ j, P j w) = ∏ j, probability (P j) := by
  classical
  have he := independent_family (A := fun k : Coord h u => Perm (Fiber (t := t) part k))
    Finset.univ (rowCoords h u) P (fun j _ => hp j)
      (fun a _ b _ hn => row_coords_disjoint hn)
  simpa only [Finset.mem_univ,true_implies] using he

def singleTrace {h d t u : ℕ} (part : Fin h → Fin d → Fin u) (i : Fin d)
    (S : Finset (Sheets d t)) (c : Choices t part) : Prop :=
  ∀ j, traceAt part (siteBlock part i j) {i} S c

lemma single_dep {h d t u : ℕ} (part : Fin h → Fin d → Fin u) (i : Fin d)
    (S : Finset (Sheets d t)) : depends (singleTrace part i S) (siteBlocks part i) := by
  intro f g h
  unfold singleTrace
  refine forall_congr' (fun j => trace_dep part _ _ _ f g ?_)
  intro k hk
  have he := Finset.mem_singleton.mp hk
  exact h k (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,he.symm⟩)

lemma single_bound {h d t u D : ℕ} (part : Fin h → Fin d → Fin u)
    (hD : 1 ≤ D)
    (hs : ∀ j i, ((Finset.univ : Finset (Fin d)).filter (fun k => part j k=part j i)).card ≤ D)
    (i : Fin d) (S : Finset (Sheets d t)) (hS : S⊆typeSheets {i}) :
    probability (singleTrace part i S) ≤ ((D:ℚ)*(1/(t.choose S.card : ℚ)))^h := by
  unfold singleTrace
  rw [by_rows part]
  · have q : ((D:ℚ)*(1/(t.choose S.card : ℚ)))^h =
        ∏ _ : Fin h, ((D:ℚ)*(1/(t.choose S.card : ℚ))) := by
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    rw [q]
    apply Finset.prod_le_prod₀ (fun _ _ => prob_pos _)
    intro j _
    simpa only [Finset.card_singleton,one_mul] using trace_easy part
      (siteBlock part i j) {i} S hD (site_card part hs i j).2
      ⟨i,Finset.mem_singleton_self _⟩ (by simp [siteBlock]) hS
  · intro j
    apply depends_mono (trace_dep part _ _ _)
    simp [rowCoords,siteBlock]

def pairTrace {h d t u : ℕ} (part : Fin h → Fin d → Fin u) (i k : Fin d) (a b : Fin t)
    (j : Fin h) (c : Choices t part) : Prop :=
  if part j i=part j k then traceAt part (siteBlock part i j) {i,k} {(i,a),(k,b)} c
  else traceAt part (siteBlock part i j) {i} {(i,a)} c ∧
    traceAt part (siteBlock part k j) {k} {(k,b)} c

lemma pair_dep {h d t u : ℕ} (part : Fin h → Fin d → Fin u) (i k : Fin d) (a b : Fin t) (j : Fin h) :
    depends (pairTrace part i k a b j)
      (({siteBlock part i j,siteBlock part k j} : Finset (Coord h u))) := by
  unfold pairTrace
  split
  · exact depends_mono (trace_dep part _ _ _) (by simp)
  · apply depends_mono (depends_and (trace_dep part _ _ _) (trace_dep part _ _ _))
    intro e he
    simpa [Finset.mem_union] using he

set_option maxHeartbeats 1300000 in
lemma pair_row_bound {h d t u D : ℕ} (part : Fin h → Fin d → Fin u)
    (hD : 1 ≤ D) (ht : 1 ≤ t)
    (hs : ∀ j i, ((Finset.univ : Finset (Fin d)).filter (fun k => part j k=part j i)).card ≤ D)
    (i k : Fin d) (hik : i≠k) (a b : Fin t) (j : Fin h) :
    probability (pairTrace part i k a b j) ≤ ((D:ℚ)/(t:ℚ))^2 := by
  classical
  have hT : (1:ℚ) ≤ t := by exact_mod_cast ht
  have hD' : (1:ℚ) ≤ D := by exact_mod_cast hD
  have aS : ({(i,a)} : Finset (Sheets d t)) ⊆ typeSheets {i} := by simp [typeSheets]
  have bS : ({(k,b)} : Finset (Sheets d t)) ⊆ typeSheets {k} := by simp [typeSheets]
  by_cases hp : part j i=part j k
  · have eq (w : Choices t part) : pairTrace part i k a b j w ↔
        traceAt part (siteBlock part i j) {i,k} {(i,a),(k,b)} w := by simp [pairTrace,hp]
    rw [prob_congr eq]
    have hsub : ({(i,a),(k,b)} : Finset (Sheets d t)) ⊆ typeSheets {i,k} := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · simp [typeSheets]
      · rw [Finset.mem_singleton.mp hx]
        simp [typeSheets]
    have hpin (v : Fin d) (hv : v∈({i,k} : Finset (Fin d))) :
        part j v=part j i := by
      rcases Finset.mem_insert.mp hv with rfl|h
      · rfl
      · obtain rfl := Finset.mem_singleton.mp h
        exact hp.symm
    have hB := trace_easy part (siteBlock part i j) _ _ hD (site_card part hs i j).2
      ⟨i,Finset.mem_insert_self _ _⟩ hpin hsub
    have h₁ : ({i,k} : Finset (Fin d)).card=2 := by simp [hik]
    have hne : (i,a)≠(k,b) := fun e => hik (congrArg Prod.fst e)
    have h₂ : ({(i,a),(k,b)} : Finset (Sheets d t)).card=2 := by simp [hne]
    refine hB.trans ?_
    rw [h₁,h₂,Nat.cast_choose_two,Nat.cast_mul,Nat.cast_ofNat]
    have hcmp : (t:ℚ)^2 ≤ ((2:ℚ)*(t:ℚ))*((2:ℚ)*(t:ℚ)-1)/2 := by
      nlinarith [sq_nonneg ((t:ℚ)-1),show (t:ℚ) ≤ (t:ℚ)^2 by nlinarith]
    calc
      _ ≤ (D:ℚ) * (1/(t:ℚ)^2) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hcmp) (by positivity)
      _ ≤ (D:ℚ)^2 * (1/(t:ℚ)^2) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = _ := by ring
  · have eq (w : Choices t part) : pairTrace part i k a b j w ↔
        traceAt part (siteBlock part i j) {i} {(i,a)} w ∧
        traceAt part (siteBlock part k j) {k} {(k,b)} w := by simp [pairTrace,hp]
    rw [prob_congr eq]
    have dis : Disjoint ({siteBlock part i j} : Finset (Coord h u)) {siteBlock part k j} := by
      simp [siteBlock,hp]
    rw [independent (trace_dep part _ _ _) (trace_dep part _ _ _) dis]
    have Ha := trace_easy part (siteBlock part i j) {i} {(i,a)} hD
      (site_card part hs i j).2 ⟨i,Finset.mem_singleton_self _⟩ (by simp [siteBlock]) aS
    have Hb := trace_easy part (siteBlock part k j) {k} {(k,b)} hD
      (site_card part hs k j).2 ⟨k,Finset.mem_singleton_self _⟩ (by simp [siteBlock]) bS
    rw [pow_two]
    exact mul_le_mul (by simpa [div_eq_mul_inv] using Ha) (by simpa [div_eq_mul_inv] using Hb)
      (prob_pos _) (by positivity)

def lowPair {h d t u : ℕ} (part : Fin h → Fin d → Fin u) (i k : Fin d)
    (c : Choices t part) : Prop := ∃ a b : Fin t, ∀ j, pairTrace part i k a b j c

lemma low_dep {h d t u : ℕ} (part : Fin h → Fin d → Fin u) (i k : Fin d) :
    depends (lowPair (t := t) part i k) (siteBlocks part i ∪ siteBlocks part k) := by
  intro f g h
  unfold lowPair
  refine exists_congr (fun a => exists_congr (fun b => forall_congr' (fun j => pair_dep part i k a b j f g ?_)))
  intro w hw
  apply h w
  rcases Finset.mem_insert.mp hw with rfl|he
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  · obtain rfl := Finset.mem_singleton.mp he
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)

lemma low_bound {h d t u D : ℕ} (part : Fin h → Fin d → Fin u)
    (hD : 1 ≤ D) (ht : 1 ≤ t) (hh : 1 ≤ h)
    (hs : ∀ j i, ((Finset.univ : Finset (Fin d)).filter (fun k => part j k=part j i)).card ≤ D)
    (i k : Fin d) (hik : i≠k) :
    probability (lowPair (t := t) part i k) ≤ ((D:ℚ)^2)^h / (t:ℚ)^(2*(h-1)) := by
  classical
  have fixed (a b : Fin t) : probability (fun c => ∀ j, pairTrace part i k a b j c) ≤
      (((D:ℚ)/(t:ℚ))^2)^h := by
    rw [by_rows part]
    · have q : (((D:ℚ)/(t:ℚ))^2)^h = ∏ _ : Fin h, (((D:ℚ)/(t:ℚ))^2) := by
        simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      rw [q]
      exact Finset.prod_le_prod₀ (fun _ _ => prob_pos _) (fun j _ => pair_row_bound part hD ht hs i k hik a b j)
    · intro j
      apply depends_mono (pair_dep part i k a b j)
      simp [rowCoords,siteBlock,Finset.insert_subset_iff]
  let B (a : Fin t × Fin t) (c : Choices t part) := ∀ j, pairTrace part i k a.1 a.2 j c
  have eq (c : Choices t part) : lowPair part i k c ↔ ∃ a∈(Finset.univ : Finset (Fin t × Fin t)), B a c := by
    simp [lowPair,B]
  rw [prob_congr eq]
  refine (prob_finite_union _ _).trans ((Finset.sum_le_sum (fun a _ => fixed a.1 a.2)).trans_eq ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul]
  rw [div_pow,div_pow]
  have hE : ((t:ℚ)^2)^h = (t:ℚ)^(2*(h-1))*(t:ℚ)^2 := by
    rw [← pow_mul,show 2*h=2*(h-1)+2 by omega,pow_add]
  rw [hE]
  have pos : (0:ℚ) < t := by exact_mod_cast (show 0 < t by omega)
  field_simp <;> ring

abbrev middleCount (t k : ℕ) : Prop := 2 ≤ k ∧ k ≤ t-2

noncomputable def midChoices {d t : ℕ} (i : Fin d) : Finset (Finset (Sheets d t)) :=
  (typeSheets ({i} : Finset (Fin d))).powerset.filter (fun S => decide (2 ≤ S.card) && decide (S.card ≤ t-2))

def middleEvent {h d t u : ℕ} (part : Fin h → Fin d → Fin u) (i : Fin d)
    (c : Choices t part) : Prop := ∃ S∈midChoices i, singleTrace part i S c

lemma mem_mid {d t : ℕ} {i : Fin d} {S : Finset (Sheets d t)} :
    S∈midChoices i ↔ S⊆typeSheets {i} ∧ middleCount t S.card := by
  simp [midChoices,middleCount]

lemma mid_dep {h d t u : ℕ} (part : Fin h → Fin d → Fin u) (i : Fin d) :
    depends (middleEvent (t := t) part i) (siteBlocks part i) := by
  intro f g he
  exact exists_congr (fun S => and_congr Iff.rfl (single_dep part i S f g he))

lemma reciprocal_sum_small {t q : ℕ} (ht : 6 ≤ t) (hq : 1 ≤ q) :
    (∑ k ∈ Finset.range (t+1), if middleCount t k then (1/(t.choose k : ℚ))^q else 0) ≤
      (2*(8:ℚ)^q+2*(48:ℚ)^q)/(t:ℚ)^(2*q) := by
  classical
  let S := Finset.range (t+1)
  let A := S.filter (fun k => k=2 ∨ k=t-2)
  let B := S.filter (fun k => ¬(k=2 ∨ k=t-2))
  let f (k : ℕ) : ℚ := if middleCount t k then (1/(t.choose k : ℚ))^q else 0
  have eqSum : (∑ k ∈ S, f k) = (∑ k ∈ A, f k) + ∑ k ∈ B, f k := by
    change _ = (∑ k∈S.filter _, _) + _
    rw [← Finset.sum_union (Finset.disjoint_filter_filter_not S _ _),
      Finset.filter_union_filter_not_eq]
  have h₈ : (t:ℚ)^2/8 ≤ (t.choose 2 : ℚ) := by
    have he := lower_choose_pow t 2 (by omega)
    convert he using 1 <;> norm_num <;> ring
  have h₄₈ : (t:ℚ)^3/48 ≤ (t.choose 3 : ℚ) := by
    have he := lower_choose_pow t 3 (by omega)
    convert he using 1 <;> norm_num <;> ring
  have pos : (0:ℚ) < t := by exact_mod_cast (show 0 < t by omega)
  have r (k : ℕ) (he : k=2 ∨ k=t-2) : f k ≤ (8/(t:ℚ)^2)^q := by
    rcases he with rfl | rfl
    · have hm : middleCount t 2 := ⟨by omega,by omega⟩
      simp only [f,if_pos hm]
      have h := pow_recip_mono (by positivity : (0:ℚ) < (t:ℚ)^2/8) h₈ q
      simpa [one_div_div] using h
    · have hm : middleCount t (t-2) := ⟨by omega,by omega⟩
      simp only [f,if_pos hm,Nat.choose_symm (by omega : 2 ≤ t)]
      have h := pow_recip_mono (by positivity : (0:ℚ) < (t:ℚ)^2/8) h₈ q
      simpa [one_div_div] using h
  have ro (k : ℕ) (he : ¬(k=2 ∨ k=t-2)) : f k ≤ (48/(t:ℚ)^3)^q := by
    by_cases hm : middleCount t k
    · have a := hm.1
      have b := hm.2
      have hl : 3 ≤ k := by omega
      have hr : 3 ≤ t-k := by omega
      have hc : (t.choose 3 : ℚ) ≤ t.choose k := by
        exact_mod_cast choose_central_lower hl hr (by omega)
      have h := pow_recip_mono (by positivity : (0:ℚ) < (t:ℚ)^3/48) (h₄₈.trans hc) q
      rw [show f k = (1/(t.choose k : ℚ))^q from if_pos hm]
      simpa [one_div_div] using h
    · simpa [f,hm] using show (0:ℚ) ≤ (48/(t:ℚ)^3)^q by positivity
  have cardA : A.card ≤ 2 := by
    have sub : A⊆({2,t-2} : Finset ℕ) := fun k hk => by
      simpa using (Finset.mem_filter.mp hk).2
    exact (Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans (by simp))
  have cardB : B.card ≤ 2*t := by
    have hs := Finset.card_le_card (Finset.filter_subset (fun k : ℕ => ¬(k=2 ∨ k=t-2)) S)
    change B.card ≤ S.card at hs
    rw [Finset.card_range] at hs
    omega
  have ha : (∑ k∈A, f k) ≤ 2*(8/(t:ℚ)^2)^q := by
    calc
      _ ≤ ∑ _ ∈ A, (8/(t:ℚ)^2)^q := Finset.sum_le_sum (fun k hk => r k (Finset.mem_filter.mp hk).2)
      _ ≤ _ := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        gcongr
        exact_mod_cast cardA
  have hb : (∑ k∈B, f k) ≤ 2*(48:ℚ)^q/(t:ℚ)^(2*q) := by
    calc
      _ ≤ ∑ _ ∈ B, (48/(t:ℚ)^3)^q := Finset.sum_le_sum (fun k hk => ro k (Finset.mem_filter.mp hk).2)
      _ ≤ (2*(t:ℚ))*(48/(t:ℚ)^3)^q := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        gcongr
        exact_mod_cast cardB
      _ = (2*(48:ℚ)^q/(t:ℚ)^(2*q))*((t:ℚ)/(t:ℚ)^q) := by
        rw [div_pow,← pow_mul,show 3*q=2*q+q by ring,pow_add]
        field_simp <;> ring
      _ ≤ _ := by
        apply mul_le_of_le_one_right (by positivity)
        apply (div_le_iff₀ (by positivity)).mpr
        rw [one_mul]
        have p : (t:ℚ)^1 ≤ (t:ℚ)^q :=
          pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ t by omega)) hq
        simpa only [pow_one] using p
  change (∑ k ∈ S, f k) ≤ _
  rw [eqSum]
  refine (add_le_add ha hb).trans_eq ?_
  rw [div_pow,← pow_mul,← mul_div_assoc,← add_div]

set_option maxHeartbeats 1700000 in
lemma mid_bound {h d t u D : ℕ} (part : Fin h → Fin d → Fin u)
    (hD : 1 ≤ D) (ht : 6 ≤ t) (hh : 2 ≤ h)
    (hs : ∀ j i, ((Finset.univ : Finset (Fin d)).filter (fun k => part j k=part j i)).card ≤ D)
    (i : Fin d) :
    probability (middleEvent (t := t) part i) ≤
      (D:ℚ)^h*(2*(8:ℚ)^(h-1)+2*(48:ℚ)^(h-1))/(t:ℚ)^(2*(h-1)) := by
  classical
  let W := typeSheets (t := t) {i}
  have wc : W.card=t := by simp [W,typeSheets_card]
  unfold middleEvent
  refine (prob_finite_union _ _).trans ((Finset.sum_le_sum
    (fun S hS => single_bound part hD hs i S (mem_mid.mp hS).1)).trans ?_)
  let f (k : ℕ) : ℚ := if middleCount t k then ((D:ℚ)*(1/(t.choose k : ℚ)))^h else 0
  have eqSum : (∑ S ∈ midChoices (t := t) i, ((D:ℚ)*(1/(t.choose S.card : ℚ)))^h) =
      ∑ S∈W.powerset, f S.card := by
    have he : midChoices i = W.powerset.filter (fun S => middleCount t S.card) := by
      ext S
      simp [mem_mid,W]
    rw [he,Finset.sum_filter]
  rw [eqSum,Finset.sum_powerset_apply_card,wc]
  have each (k : ℕ) (_ : k∈Finset.range (t+1)) :
      (t.choose k) • f k = (D:ℚ)^h *
        (if middleCount t k then (1/(t.choose k : ℚ))^(h-1) else 0) := by
    by_cases hk : middleCount t k
    · have ha := hk.2
      have nz : (t.choose k : ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by omega))
      simp only [f,if_pos hk,nsmul_eq_mul,mul_pow,one_div]
      have hp : ((t.choose k : ℚ)⁻¹)^h =
          ((t.choose k : ℚ)⁻¹)^(h-1)*(t.choose k : ℚ)⁻¹ := by
        calc _ = ((t.choose k : ℚ)⁻¹)^((h-1)+1) := congrArg (fun r : ℕ => ((t.choose k : ℚ)⁻¹)^r) (by omega)
             _ = _ := pow_succ _ _
      rw [hp]
      field_simp [nz]
    · simp [f,hk]
  rw [Finset.sum_congr rfl each,← Finset.mul_sum]
  have h := mul_le_mul_of_nonneg_left (reciprocal_sum_small (t := t) (q := h-1) ht (by omega))
    (show (0:ℚ) ≤ (D:ℚ)^h by positivity)
  simpa [mul_div_assoc] using h

noncomputable def highTrace {d t : ℕ} (i : Fin d) :
    Option (Fin t) → Finset (Sheets d t)
  | none => typeSheets {i}
  | some a => (typeSheets {i}).erase (i,a)

def lowTrace {d t : ℕ} (i : Fin d) :
    Option (Fin t) → Finset (Sheets d t)
  | none => ∅
  | some a => {(i,a)}

def skewOne {h d t u : ℕ} (part : Fin h → Fin d → Fin u) (i k : Fin d)
    (j : Fin h) (a b : Option (Fin t)) (c : Choices t part) : Prop :=
  part j i=part j k ∧ traceAt part (siteBlock part i j) {i,k} (highTrace i a ∪ lowTrace k b) c

def skewEvent {h d t u : ℕ} (part : Fin h → Fin d → Fin u) (i k : Fin d) (c : Choices t part) : Prop :=
  ∃ (j : Fin h) (a b : Option (Fin t)), skewOne part i k j a b c

lemma skew_dep {h d t u : ℕ} (part : Fin h → Fin d → Fin u) (i k : Fin d) :
    depends (skewEvent (t := t) part i k) (siteBlocks part i ∪ siteBlocks part k) := by
  intro f g he
  refine exists_congr (fun j => exists_congr (fun a => exists_congr (fun b => and_congr Iff.rfl ?_)))
  apply trace_dep part _ _ _
  intro e hel
  have e' := Finset.mem_singleton.mp hel
  exact he e (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,e'.symm⟩))

lemma traces_bounds {d t : ℕ} (i : Fin d) (v : Option (Fin t)) :
    highTrace i v ⊆ typeSheets {i} ∧ t-1 ≤ (highTrace i v).card ∧ (highTrace i v).card ≤ t ∧
      lowTrace i v ⊆ typeSheets {i} ∧ (lowTrace i v).card ≤ 1 := by
  have he : (typeSheets (t := t) {i}).card=t := by simp [typeSheets_card]
  cases v with
  | none => simp [highTrace,lowTrace,he]
  | some x =>
    have h : (i,x)∈typeSheets (t := t) {i} := by simp [typeSheets]
    have he' := Finset.card_erase_of_mem h
    simp only [highTrace,lowTrace,he,he',Finset.card_singleton,le_refl,true_and,and_true]
    exact ⟨Finset.erase_subset _ _,Nat.sub_le _ _,by simp [typeSheets]⟩

set_option maxHeartbeats 1800000 in
lemma skew_bound {h d t u D : ℕ} (part : Fin h → Fin d → Fin u)
    (hD : 1 ≤ D) (ht : 2*h+1 ≤ t) (hh : 2 ≤ h)
    (hs : ∀ j i, ((Finset.univ : Finset (Fin d)).filter (fun k => part j k=part j i)).card ≤ D)
    (i k : Fin d) (hik : i≠k) :
    probability (skewEvent (t := t) part i k) ≤
      (4:ℚ)*h*D*((2*h).factorial:ℚ)/(t:ℚ)^(2*(h-1)) := by
  classical
  have ht' : (1:ℚ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have pos : (0:ℚ) < t := by linarith
  let C : ℚ := (D:ℚ)*((2*h).factorial:ℚ)/(t:ℚ)^(2*h)
  have bound (j : Fin h) (a b : Option (Fin t)) : probability (skewOne part i k j a b) ≤ C := by
    by_cases he : part j i=part j k
    · have eq (c : Choices t part) : skewOne part i k j a b c ↔
          traceAt part (siteBlock part i j) {i,k} (highTrace i a ∪ lowTrace k b) c := by simp [skewOne,he]
      rw [prob_congr eq]
      let U := highTrace i a ∪ lowTrace k b
      have sub : U⊆typeSheets {i,k} := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx|hx
        · have hm := Finset.mem_singleton.mp (Finset.mem_product.mp ((traces_bounds i a).1 hx)).1
          exact Finset.mem_product.mpr ⟨hm.symm ▸ Finset.mem_insert_self i {k},Finset.mem_univ _⟩
        · have he := (Finset.mem_product.mp ((traces_bounds k b).2.2.2.1 hx)).1
          exact Finset.mem_product.mpr ⟨Finset.mem_insert_of_mem he,Finset.mem_univ _⟩
      have hpin (v : Fin d) (hv : v∈({i,k} : Finset (Fin d))) :
          part j v=part j i := by
        rcases Finset.mem_insert.mp hv with rfl|hp
        · rfl
        · obtain rfl := Finset.mem_singleton.mp hp
          exact he.symm
      have hb := trace_easy part (siteBlock part i j) _ _ hD (site_card part hs i j).2
        ⟨i,Finset.mem_insert_self _ _⟩ hpin sub
      have hIc : ({i,k} : Finset (Fin d)).card=2 := by simp [hik]
      rw [hIc] at hb
      refine hb.trans ?_
      have hlo : t-1 ≤ U.card := (traces_bounds i a).2.1.trans
        (Finset.card_le_card Finset.subset_union_left)
      have hhi : U.card ≤ t+1 := (Finset.card_union_le _ _).trans
        (Nat.add_le_add (traces_bounds i a).2.2.1 (traces_bounds k b).2.2.2.2)
      have hC : (2*t).choose (2*h) ≤ (2*t).choose U.card :=
        choose_central_lower (by omega) (by omega) (by omega)
      have hPow := lower_choose_pow (2*t) (2*h) (by omega)
      have h' : (t:ℚ)^(2*h)/(↑(2*h).factorial:ℚ) ≤ ((2*t).choose U.card : ℚ) := by
        apply le_trans _ (show ((2*t).choose (2*h) : ℚ) ≤ ↑((2*t).choose U.card) by exact_mod_cast hC)
        simpa only [Nat.cast_mul,Nat.cast_ofNat, mul_div_cancel_left₀ _ (by decide : (2:ℚ)≠0)] using hPow
      have := one_div_le_one_div_of_le (show 0 < (t:ℚ)^(2*h)/(↑(2*h).factorial:ℚ) by positivity) h'
      simpa [C,one_div_div,mul_div_assoc] using mul_le_mul_of_nonneg_left this (show (0:ℚ) ≤ D by positivity)
    · have eq (c : Choices t part) : skewOne part i k j a b c ↔ False := by simp [skewOne,he]
      rw [prob_congr eq]
      have e : probability (fun _ : Choices t part => False) = 0 := by simp [probability,event]
      rw [e]
      dsimp [C]
      positivity
  let F (x : Fin h × Option (Fin t) × Option (Fin t)) := skewOne part i k x.1 x.2.1 x.2.2
  have he (c : Choices t part) : skewEvent part i k c ↔ ∃ x∈(Finset.univ : Finset
      (Fin h × Option (Fin t) × Option (Fin t))), F x c := by simp [skewEvent,F]
  rw [prob_congr he]
  refine (prob_finite_union _ _).trans ((Finset.sum_le_sum (fun x _ => bound x.1 x.2.1 x.2.2)).trans ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ ((h:ℚ)*(2*(t:ℚ))*(2*(t:ℚ)))*C := by
      have p : (t:ℚ)+1 ≤ 2*(t:ℚ) := by linarith
      have Cpos : 0 ≤ C := by dsimp [C]; positivity
      exact mul_le_mul_of_nonneg_right (by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul p p (by positivity) (by positivity)) Cpos
    _ = _ := by
      unfold C
      rw [show 2*h=2*(h-1)+2 by omega,pow_add]
      field_simp <;> ring

open Relation

def sheetEdge {h d t u : ℕ} {part : Fin h → Fin d → Fin u} (c : Choices t part)
    (x y : Sheets d t) : Prop := ∃ j, moves c j x=y ∨ moves c j y=x

abbrev joins {h d t u : ℕ} {part : Fin h → Fin d → Fin u} (c : Choices t part) :=
  ReflTransGen (sheetEdge c)

noncomputable def orbitSet {h d t u : ℕ} {part : Fin h → Fin d → Fin u}
    (c : Choices t part) (x : Sheets d t) := event (joins c x)

lemma joins_symm {h d t u : ℕ} {part : Fin h → Fin d → Fin u} {c : Choices t part} {x y : Sheets d t}
    (e : joins c x y) : joins c y x := by
  induction e with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨j,hj⟩ := h
    exact ih.head ⟨j,hj.symm⟩

lemma invariant_orbit {h d t u : ℕ} {part : Fin h → Fin d → Fin u} (c : Choices t part)
    (x : Sheets d t) (j : Fin h) (y : Sheets d t) :
    moves c j y ∈ orbitSet c x ↔ y ∈ orbitSet c x := by
  simp only [orbitSet,mem_event]
  exact ⟨fun h => h.tail ⟨j,Or.inr rfl⟩,fun h => h.tail ⟨j,Or.inl rfl⟩⟩

noncomputable def sliceAt {d t : ℕ} (U : Finset (Sheets d t)) (i : Fin d) := U ∩ typeSheets {i}

lemma slice_mem {d t : ℕ} (U : Finset (Sheets d t)) (i : Fin d) (x : Sheets d t) :
    x∈sliceAt U i ↔ x∈U ∧ x.1=i := by
  change x∈U ∩ ({i} ×ˢ Finset.univ) ↔ _
  simp only [Finset.mem_inter,Finset.mem_product,Finset.mem_singleton,Finset.mem_univ,and_true]

lemma slice_eq {d t : ℕ} (U : Finset (Sheets d t)) (i k : Fin d) :
    U ∩ typeSheets {i,k} = sliceAt U i ∪ sliceAt U k := by
  ext x
  change x∈U ∩ ({i,k} ×ˢ Finset.univ) ↔ _
  simp only [Finset.mem_inter,Finset.mem_product,Finset.mem_insert,Finset.mem_singleton,
    Finset.mem_univ,and_true,Finset.mem_union,slice_mem,and_or_left]

lemma slice_upper {d t : ℕ} (U : Finset (Sheets d t)) (i : Fin d) :
    (sliceAt U i).card ≤ t := by
  have h := Finset.card_le_card (Finset.inter_subset_right : sliceAt U i⊆typeSheets {i})
  rw [typeSheets_card,Finset.card_singleton,one_mul] at h
  exact h

lemma big_slice {d t : ℕ} (U : Finset (Sheets d t)) (i : Fin d)
    (h : t-1 ≤ (sliceAt U i).card) :
    ∃ a : Option (Fin t), highTrace i a = sliceAt U i := by
  classical
  let W := typeSheets (t := t) {i}
  let Q := sliceAt U i
  have sub : Q⊆W := Finset.inter_subset_right
  have wc : W.card=t := by simp [W,typeSheets_card]
  have hd : (W \ Q).card ≤ 1 := by
    change t-1 ≤ Q.card at h
    rw [Finset.card_sdiff_of_subset sub,wc]
    omega
  by_cases he : Q=W
  · exact ⟨none, he.symm⟩
  have hp : 0 < (W \ Q).card := by
    apply Finset.card_pos.mpr
    by_contra hn
    exact he (sub.antisymm (Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hn)))
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (le_antisymm hd hp)
  have hm : x∈W := (Finset.mem_sdiff.mp (hx.symm ▸ Finset.mem_singleton_self x)).1
  have hx' : x.1=i := Finset.mem_singleton.mp (Finset.mem_product.mp hm).1
  have ex : x=(i,x.2) := Prod.ext hx' rfl
  refine ⟨some x.2,?_⟩
  change W.erase (i,x.2)=Q
  rw [← ex]
  ext y
  by_cases hy : y∈W
  · have he : y≠x ↔ y∈Q := by
      constructor
      · intro hy'
        by_contra hn
        exact hy' (Finset.mem_singleton.mp (hx ▸ Finset.mem_sdiff.mpr ⟨hy,hn⟩))
      · intro hq hEq
        have hdiff : y∈W \ Q := hx.symm ▸ Finset.mem_singleton.mpr hEq
        exact (Finset.mem_sdiff.mp hdiff).2 hq
    simp [he,hy]
  · have hn : y∉Q := fun h => hy (sub h)
    simp [hy,hn]

lemma small_slice {d t : ℕ} (U : Finset (Sheets d t)) (i : Fin d)
    (h : (sliceAt U i).card ≤ 1) :
    ∃ a : Option (Fin t), lowTrace i a = sliceAt U i := by
  by_cases he : (sliceAt U i).Nonempty
  · obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (le_antisymm h (Finset.card_pos.mpr he))
    have hm : x.1=i := (slice_mem U i x).mp (hx.symm ▸ Finset.mem_singleton_self x) |>.2
    refine ⟨some x.2,?_⟩
    change {(i,x.2)}=sliceAt U i
    rw [hx,show (i,x.2)=x from Prod.ext hm.symm rfl]
  · exact ⟨none,(Finset.not_nonempty_iff_eq_empty.mp he).symm⟩

lemma pick_slice {d t : ℕ} (U : Finset (Sheets d t)) (x : Sheets d t) (hx : x∈U)
    (h : (sliceAt U x.1).card ≤ 1) : sliceAt U x.1={x} := by
  have hm : x∈sliceAt U x.1 := (slice_mem U _ _).mpr ⟨hx,rfl⟩
  exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hm) (by simpa using h)).symm

lemma witness_pair {h d t u : ℕ} (part : Fin h → Fin d → Fin u)
    (c : Choices t part) (U : Finset (Sheets d t))
    (inv : ∀ j x, moves c j x∈U ↔ x∈U)
    (i k : Fin d) (a b : Fin t)
    (ha : sliceAt U i={(i,a)}) (hb : sliceAt U k={(k,b)}) :
    lowPair part i k c := by
  refine ⟨a,b,fun j => ?_⟩
  by_cases he : part j i=part j k
  · simp only [pairTrace,if_pos he]
    apply restrict_trace part c U inv
    rw [slice_eq U i k,ha,hb]
    ext z; simp
  · simp only [pairTrace,if_neg he]
    exact ⟨restrict_trace part c U inv _ _ _ ha, restrict_trace part c U inv _ _ _ hb⟩

set_option maxHeartbeats 1400000 in
lemma witness_orbit {h d t u : ℕ} (part : Fin h → Fin d → Fin u)
    (hT : 4 ≤ t)
    (hc : ∀ x y : Fin d, ReflTransGen (typeNear part) x y)
    (c : Choices t part) (hn : ∀ x, ∃ j, moves c j x≠x)
    (hd : ¬∀ x y : Sheets d t, joins c x y) :
    (∃ i : Fin d, middleEvent part i c) ∨
      (∃ i k : Fin d, i≠k ∧ typeNear part i k ∧ (lowPair part i k c ∨ skewEvent part i k c)) := by
  classical
  by_cases hm : ∃ i : Fin d, middleEvent part i c
  · exact Or.inl hm
  by_cases hs : ∃ i k : Fin d, i≠k ∧ typeNear part i k ∧ skewEvent part i k c
  · obtain ⟨i,k,hne,hn,h⟩ := hs
    exact Or.inr ⟨i,k,hne,hn,Or.inr h⟩
  have scale (x : Sheets d t) (i : Fin d) :
      (sliceAt (orbitSet c x) i).card ≤ 1 ∨ t-1 ≤ (sliceAt (orbitSet c x) i).card := by
    by_contra h
    have H : middleCount t (sliceAt (orbitSet c x) i).card := by
      unfold middleCount
      omega
    apply hm
    refine ⟨i,sliceAt (orbitSet c x) i,mem_mid.mpr ⟨Finset.inter_subset_right,H⟩,fun j => ?_⟩
    exact restrict_trace part c (orbitSet c x) (invariant_orbit c x) _ _ _ rfl
  have unif (x : Sheets d t) {i k : Fin d} (hp : typeNear part i k)
      (hb : t-1 ≤ (sliceAt (orbitSet c x) i).card) :
      t-1 ≤ (sliceAt (orbitSet c x) k).card := by
    by_cases he : i=k
    · simpa [he] using hb
    rcases scale x k with hk|hk
    · obtain ⟨a,ha⟩ := big_slice _ _ hb
      obtain ⟨b,hb'⟩ := small_slice _ _ hk
      obtain ⟨j,hj⟩ := hp
      exfalso
      refine hs ⟨i,k,he,⟨j,hj⟩,j,a,b,hj,?_⟩
      apply restrict_trace part c (orbitSet c x) (invariant_orbit c x)
      rw [slice_eq,ha,hb']
    · exact hk
  have across (x : Sheets d t) {i k : Fin d}
      (e : ReflTransGen (typeNear part) i k) (hb : t-1 ≤ (sliceAt (orbitSet c x) i).card) :
      t-1 ≤ (sliceAt (orbitSet c x) k).card := by
    induction e with
    | refl => exact hb
    | tail _ he ih => exact unif x he ih
  have hh : ∃ x y : Sheets d t, ¬joins c x y := by
    push_neg at hd
    exact hd
  obtain ⟨x,y,hxy⟩ := hh
  have both : ∃ z : Sheets d t, ∀ i : Fin d, (sliceAt (orbitSet c z) i).card ≤ 1 := by
    let i := x.1
    have one (x : Sheets d t) (h : (sliceAt (orbitSet c x) i).card ≤ 1) :
        ∀ k : Fin d, (sliceAt (orbitSet c x) k).card ≤ 1 := by
      intro k
      rcases scale x k with he|he
      · exact he
      · have hh := across x (hc k i) he
        omega
    rcases scale x i with hx|hx
    · exact ⟨x,one x hx⟩
    rcases scale y i with hy|hy
    · exact ⟨y,one y hy⟩
    have dis : Disjoint (sliceAt (orbitSet c x) i) (sliceAt (orbitSet c y) i) := by
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      have a := mem_event.mp ((slice_mem _ _ _).mp hz).1
      have b := mem_event.mp ((slice_mem _ _ _).mp hz').1
      exact hxy (a.trans (joins_symm b))
    have sub : sliceAt (orbitSet c x) i ∪ sliceAt (orbitSet c y) i ⊆ typeSheets {i} :=
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have hcard := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint dis,typeSheets_card,Finset.card_singleton,one_mul] at hcard
    omega
  obtain ⟨z,hz⟩ := both
  obtain ⟨j,hj⟩ := hn z
  let y := moves c j z
  let U := orbitSet c z
  have zm : z∈U := mem_event.mpr .refl
  have ym : y∈U := (invariant_orbit c z j z).mpr zm
  have hs0 : sliceAt U z.1={z} := pick_slice U z zm (hz z.1)
  have hs1 : sliceAt U y.1={y} := pick_slice U y ym (hz y.1)
  have ne : z.1≠y.1 := by
    intro he
    rw [← he,hs0] at hs1
    exact hj (Finset.singleton_injective hs1).symm
  have near : typeNear part z.1 y.1 :=
    ⟨j,((c (j,part j z.1) ⟨z,rfl⟩).property).symm⟩
  exact Or.inr ⟨z.1,y.1,ne,near,Or.inl
    (witness_pair part c U (invariant_orbit c z) z.1 y.1 z.2 y.2 hs0 hs1)⟩

noncomputable def neighbors {h d u : ℕ} (part : Fin h → Fin d → Fin u) (i : Fin d) :=
  event (typeNear part i)

lemma neighbors_bound {h d u D : ℕ} (part : Fin h → Fin d → Fin u)
    (hD : ∀ j i, ((Finset.univ : Finset (Fin d)).filter (fun k => part j k=part j i)).card ≤ D)
    (i : Fin d) : (neighbors part i).card ≤ h*D := by
  classical
  let A (j : Fin h) := blockTypes part (siteBlock part i j)
  have e : neighbors part i = (Finset.univ : Finset (Fin h)).biUnion A := by
    ext k
    simp [neighbors,mem_event,Finset.mem_biUnion,typeNear,A,blockTypes,siteBlock,eq_comm]
  rw [e]
  calc
    _ ≤ ∑ j : Fin h, (A j).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin h, D := Finset.sum_le_sum fun j _ => hD j i
    _ = _ := by simp

def separatedSites {h d u : ℕ} (part : Fin h → Fin d → Fin u)
    (I C : Finset (Fin d)) : Prop :=
  (∀ i∈C, ∀ j∈I, ¬typeNear part i j) ∧
  ∀ i∈C, ∀ j∈C, i≠j → ¬typeNear part i j

lemma near_comm {h d u : ℕ} (part : Fin h → Fin d → Fin u) (i j : Fin d) :
    typeNear part i j ↔ typeNear part j i :=
  ⟨fun ⟨k,h⟩ => ⟨k,h.symm⟩,fun ⟨k,h⟩ => ⟨k,h.symm⟩⟩

set_option maxHeartbeats 1400000 in
lemma many_centers {h d u D : ℕ} (part : Fin h → Fin d → Fin u) (hh : 1 ≤ h)
    (hD : ∀ j i, ((Finset.univ : Finset (Fin d)).filter (fun k => part j k=part j i)).card ≤ D)
    (I : Finset (Fin d)) (hi : I.card ≤ 2) :
    ∃ C, separatedSites part I C ∧ d ≤ (h*D)*(C.card+2) := by
  classical
  let F := (Finset.univ : Finset (Finset (Fin d))).filter (separatedSites part I)
  have hn : F.Nonempty := ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [separatedSites]⟩⟩
  obtain ⟨C,hC,maxim⟩ := Finset.exists_max_image F Finset.card hn
  have hc := (Finset.mem_filter.mp hC).2
  refine ⟨C,hc,?_⟩
  let S := C ∪ I
  have cover : (Finset.univ : Finset (Fin d)) ⊆ S.biUnion (neighbors part) := by
    intro i _
    by_contra h
    have away (j : Fin d) (hj : j∈S) : ¬typeNear part i j := by
      intro he
      exact h (Finset.mem_biUnion.mpr ⟨j,hj,mem_event.mpr ((near_comm part i j).mp he)⟩)
    have ni : i∉C := fun h => away i (Finset.mem_union_left _ h) ⟨⟨0,hh⟩,rfl⟩
    have H : separatedSites part I (insert i C) := by
      constructor
      · intro j hj k hk
        rcases Finset.mem_insert.mp hj with he|hj
        · subst j
          exact away k (Finset.mem_union_right _ hk)
        · exact hc.1 j hj k hk
      · intro j hj k hk hne
        rcases Finset.mem_insert.mp hj with he|hj
        · subst j
          rcases Finset.mem_insert.mp hk with he|hk
          · exact (hne he.symm).elim
          · exact away k (Finset.mem_union_left _ hk)
        · rcases Finset.mem_insert.mp hk with he|hk
          · subst k
            exact fun h => away j (Finset.mem_union_left _ hj) ((near_comm part _ _).mp h)
          · exact hc.2 j hj k hk hne
    have hmax := maxim (insert i C) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩)
    rw [Finset.card_insert_of_notMem ni] at hmax
    omega
  have hS : S.card ≤ C.card+2 := (Finset.card_union_le _ _).trans (Nat.add_le_add_left hi _)
  calc
    d = (Finset.univ : Finset (Fin d)).card := by simp
    _ ≤ (S.biUnion (neighbors part)).card := Finset.card_le_card cover
    _ ≤ ∑ i∈S, (neighbors part i).card := Finset.card_biUnion_le
    _ ≤ ∑ _∈S, (h*D) := Finset.sum_le_sum fun i _ => neighbors_bound part hD i
    _ ≤ _ := by simp only [Finset.sum_const,nsmul_eq_mul]; rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hS

def noneFixed {h d t u : ℕ} (part : Fin h → Fin d → Fin u) (c : Choices t part) : Prop :=
  ∀ x : Sheets d t, ∃ j, moves c j x≠x

lemma none_type {h d t u : ℕ} (part : Fin h → Fin d → Fin u) (c : Choices t part)
    (hn : noneFixed part c) (i : Fin d) : ¬ fixedType part i c := by
  rintro ⟨a,ha⟩
  obtain ⟨j,hj⟩ := hn (i,a)
  exact hj ((fixedSheet_eq part i a c).mp ha j)

set_option maxHeartbeats 470000 in
lemma cap_witness {h d t u D : ℕ} (part : Fin h → Fin d → Fin u)
    (hD : ∀ j i, ((Finset.univ : Finset (Fin d)).filter (fun k => part j k=part j i)).card ≤ D)
    (hd : 0 < d) (hD' : 1 ≤ D) (hh : 2 ≤ h) (ht : 2^h*2+1 ≤ t)
    (E : Choices t part→Prop) (I : Finset (Fin d)) (hi : I.card ≤ 2)
    (dep : depends E (I.biUnion (siteBlocks part))) (K : ℚ) (hK : 0 ≤ K)
    (hW : probability E ≤ K/(t:ℚ)^(2*(h-1))) :
    (d:ℚ)*probability (fun c => noneFixed part c ∧ E c) ≤
      ((6*(h:ℚ)*(D:ℚ)*(D:ℚ)^h)*K)*((min d (t^(h-1)) : ℕ) : ℚ)/(t:ℚ)^(2*(h-1)) := by
  classical
  let q := h-1
  let N : ℚ := (t:ℚ)^q
  let R : ℚ := (t:ℚ)^(2*q)
  let J : ℚ := 6*(h:ℚ)*(D:ℚ)*(D:ℚ)^h
  let V := probability (fun c => noneFixed part c ∧ E c)
  let p : ℚ := 1/(2*(D:ℚ)^h*N)
  have ht₀ : 1 ≤ t := by omega
  have t₀ : (1:ℚ) ≤ t := by exact_mod_cast ht₀
  have d₀ : (0:ℚ) < d := by exact_mod_cast hd
  have h₀ : (1:ℚ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have D₀ : (1:ℚ) ≤ D := by exact_mod_cast hD'
  have n₀ : 1 ≤ N := one_le_pow₀ t₀
  have r₀ : 0 < R := by dsimp [R]; positivity
  have j₀ : 1 ≤ J :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) h₀) D₀)
      (one_le_pow₀ D₀)
  have p₀ : 0 < p := by dsimp [p]; positivity
  have p₁ : p ≤ 1 := by
    dsimp only [p]
    apply (div_le_iff₀ (by positivity)).2
    rw [one_mul]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ D₀)) n₀
  obtain ⟨C,hsep,hcount⟩ := many_centers part (by omega) hD I hi
  let S := I.biUnion (siteBlocks part)
  let T := C.biUnion (siteBlocks part)
  have dis : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨i,hi,ha⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨k,hk,hb⟩ := Finset.mem_biUnion.mp hb
    exact Finset.disjoint_left.mp (disjoint_sites part (hsep.1 k hk i hi)) hb ha
  let Q (c : Choices t part) : Prop := ∀ i∈C, ¬ fixedType part i c
  have Qdep : depends Q T := by
    intro f g he
    have same {i : Fin d} (hi : i∈C) := not_congr (fixedType_dep part i f g
      (fun j hj => he j (Finset.mem_biUnion.mpr ⟨i,hi,hj⟩)))
    exact ⟨fun h i hi => (same hi).mp (h i hi),fun h i hi => (same hi).mpr (h i hi)⟩
  have split : probability Q = ∏ i∈C, (1-probability (fixedType (t := t) part i)) := by
    rw [show probability Q = ∏ i∈C, probability (fun c : Choices t part => ¬fixedType part i c) from
      independent_family C (siteBlocks part) (fun i c => ¬fixedType part i c)
        (fun i _ f g he => not_congr (fixedType_dep part i f g he))
        (fun i hi j hj hn => disjoint_sites part (hsep.2 i hi j hj hn))]
    exact Finset.prod_congr rfl (fun i _ => prob_not _)
  have hProb : probability Q ≤ (1-p)^C.card := by
    rw [split, ← Finset.prod_const (s := C)]
    apply Finset.prod_le_prod₀
    · intro i _
      rw [← prob_not]
      exact prob_pos _
    · intro i _
      exact sub_le_sub_left (fixedType_bound part hD hD' hh ht i) 1
  have V₁ : V ≤ probability E := prob_mono fun _ h => h.2
  have V₂ : V ≤ probability E * (1-p)^C.card := by
    have incl : V ≤ probability (fun c => E c ∧ Q c) :=
      prob_mono fun c h => ⟨h.2,fun i _ => none_type part c h.1 i⟩
    rw [independent dep Qdep dis] at incl
    exact incl.trans (mul_le_mul_of_nonneg_left hProb (prob_pos _))
  have hcap : (d:ℚ)*(1-p)^C.card ≤ J*N := by
    have he := cutoff_multiplier (h*D) d C.card p hcount p₀ p₁
    apply he.trans_eq
    dsimp [p,J]
    push_cast
    field_simp <;> ring
  change (d:ℚ)*V ≤ J*K*((min d (t^q) : ℕ):ℚ)/R
  by_cases hd' : d ≤ t^q
  · rw [min_eq_left hd']
    calc
      _ ≤ (d:ℚ)*(K/R) := mul_le_mul_of_nonneg_left (V₁.trans hW) d₀.le
      _ ≤ _ := by
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ r₀.le
        have le := mul_le_mul_of_nonneg_right j₀ (show 0 ≤ K*(d:ℚ) by positivity)
        nlinarith
  · rw [min_eq_right (by omega : t^q ≤ d),Nat.cast_pow]
    calc
      _ ≤ (d:ℚ)*((K/R)*(1-p)^C.card) := mul_le_mul_of_nonneg_left
        (V₂.trans (mul_le_mul_of_nonneg_right hW (pow_nonneg (sub_nonneg.mpr p₁) _))) d₀.le
      _ = (K/R)*((d:ℚ)*(1-p)^C.card) := by ring
      _ ≤ (K/R)*(J*N) := mul_le_mul_of_nonneg_left hcap (by positivity)
      _ = _ := by dsimp only [N]; ring

def badChoice {h d t u : ℕ} (part : Fin h → Fin d → Fin u) (c : Choices t part) : Prop :=
  noneFixed part c ∧ ¬∀ x y : Sheets d t, joins c x y

set_option maxHeartbeats 2200000 in
lemma all_orbits {h D : ℕ} (hh : 2 ≤ h) (hD : 1 ≤ D) :
    ∃ K T : ℕ, 2 ≤ T ∧ ∀ {t d u : ℕ}, T ≤ t → 0 < d →
      ∀ (part : Fin h → Fin d → Fin u),
      (∀ j i, ((Finset.univ : Finset (Fin d)).filter (fun k => part j k=part j i)).card ≤ D) →
      (∀ x y : Fin d, ReflTransGen (typeNear part) x y) →
      probability (badChoice (t := t) part) ≤ (K:ℚ)*((min d (t^(h-1)) : ℕ) : ℚ)/(t:ℚ)^(2*(h-1)) := by
  classical
  let q := h-1
  let J := 6*h*D*D^h
  let A := D^h*(2*8^q+2*48^q)
  let B := (D^2)^h + 4*h*D*(2*h).factorial
  let K := J*(A+(h*D)*B)
  let L := 2^h*2+2*h+8
  refine ⟨K,L,by dsimp [L]; omega,?_⟩
  intro t d u hL hd part hs hc
  have hf : 2^h*2+1 ≤ t := by dsimp [L] at hL; omega
  have ht : 6 ≤ t := by dsimp [L] at hL; omega
  have hsk : 2*h+1 ≤ t := by dsimp [L] at hL; omega
  let R : ℚ := (t:ℚ)^(2*q)
  let Q : ℚ := ((min d (t^q) : ℕ):ℚ)
  let Mi (i : Fin d) (c : Choices t part) := noneFixed part c ∧ middleEvent part i c
  let Pa (e : Fin d × Fin d) (c : Choices t part) :=
    noneFixed part c ∧ (lowPair part e.1 e.2 c ∨ skewEvent part e.1 e.2 c)
  let pairs : Finset (Fin d × Fin d) := Finset.univ.biUnion
    (fun i : Fin d => ((neighbors part i).erase i).map ⟨fun j => (i,j),fun _ _ e => congrArg Prod.snd e⟩)
  have pair_iff (e : Fin d × Fin d) : e∈pairs ↔ e.1≠e.2 ∧ typeNear part e.1 e.2 := by
    rcases e with ⟨i,j⟩
    constructor
    · intro he
      obtain ⟨k,_,hp⟩ := Finset.mem_biUnion.mp he
      obtain ⟨v,hv,e⟩ := Finset.mem_map.mp hp
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      obtain ⟨hn,hh⟩ := Finset.mem_erase.mp hv
      exact ⟨Ne.symm hn,mem_event.mp hh⟩
    · rintro ⟨hij,h⟩
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_map.mpr
        ⟨j,Finset.mem_erase.mpr ⟨Ne.symm hij,mem_event.mpr h⟩,rfl⟩⟩
  have pn : pairs.card ≤ d*(h*D) := by
    calc
      _ ≤ ∑ i : Fin d,
          (((neighbors part i).erase i).map
            (⟨fun j => (i,j),fun _ _ e => congrArg Prod.snd e⟩ : Fin d ↪ _)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _ : Fin d, h*D := by
        apply Finset.sum_le_sum
        intro i _
        rw [Finset.card_map]
        exact (Finset.card_le_card (Finset.erase_subset _ _)).trans (neighbors_bound part hs i)
      _ = _ := by simp
  have incl : probability (badChoice (t := t) part) ≤
        (∑ i : Fin d, probability (Mi i)) + ∑ e∈pairs, probability (Pa e) := by
    calc
      _ ≤ probability (fun c => (∃ i∈(Finset.univ : Finset (Fin d)), Mi i c) ∨ ∃ e∈pairs, Pa e c) := by
        apply prob_mono
        intro c hb
        rcases witness_orbit part (by omega) hc c hb.1 hb.2 with ⟨i,h⟩|⟨i,j,hne,hn,h⟩
        · exact Or.inl ⟨i,Finset.mem_univ _,hb.1,h⟩
        · exact Or.inr ⟨(i,j),(pair_iff _).mpr ⟨hne,hn⟩,hb.1,h⟩
      _ ≤ _ := (prob_union _ _).trans (add_le_add (prob_finite_union _ _) (prob_finite_union _ _))
  have mi (i : Fin d) : (d:ℚ)*probability (Mi i) ≤ (J:ℚ)*(A:ℚ)*Q/R := by
    have ib : ({i} : Finset (Fin d)).card ≤ 2 := by simp
    have dep : depends (middleEvent (t := t) part i) (({i} : Finset (Fin d)).biUnion (siteBlocks part)) := by
      simpa using mid_dep (t := t) part i
    have ha : probability (middleEvent (t := t) part i) ≤ (A:ℚ)/R := by
      simpa [A,q,R] using mid_bound part hD ht hh hs i
    have he := cap_witness part hs hd hD hh hf _ {i} ib dep (A:ℚ) (by positivity) ha
    simpa [J,Q,R,q] using he
  have pa (e : Fin d × Fin d) (he : e∈pairs) : (d:ℚ)*probability (Pa e) ≤ (J:ℚ)*(B:ℚ)*Q/R := by
    have eb : ({e.1,e.2} : Finset (Fin d)).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    have dep : depends (fun c : Choices t part => lowPair part e.1 e.2 c ∨ skewEvent part e.1 e.2 c)
        (({e.1,e.2} : Finset (Fin d)).biUnion (siteBlocks part)) := by
      intro x y hx
      have h' (i : Coord h u) (hi : i∈siteBlocks part e.1 ∪ siteBlocks part e.2) : x i=y i := by
        apply hx
        rcases Finset.mem_union.mp hi with h|h
        · exact Finset.mem_biUnion.mpr ⟨e.1,Finset.mem_insert_self _ _,h⟩
        · exact Finset.mem_biUnion.mpr ⟨e.2,Finset.mem_insert_of_mem (Finset.mem_singleton_self _),h⟩
      exact or_congr (low_dep part e.1 e.2 x y h') (skew_dep part e.1 e.2 x y h')
    have ub := low_bound (t := t) part hD (by omega) (by omega) hs e.1 e.2 (pair_iff e |>.mp he).1
    have sb := skew_bound (t := t) part hD hsk hh hs e.1 e.2 (pair_iff e |>.mp he).1
    have hb : probability (fun c : Choices t part => lowPair part e.1 e.2 c ∨ skewEvent part e.1 e.2 c)
        ≤ (B:ℚ)/R := by
      refine (prob_union _ _).trans ((add_le_add ub sb).trans_eq ?_)
      push_cast [B]
      dsimp only [R,q]
      rw [add_div]
    have he := cap_witness part hs hd hD hh hf _ {e.1,e.2} eb dep (B:ℚ) (by positivity) hb
    simpa [J,Q,R,q] using he
  have posd : (0:ℚ) < d := by exact_mod_cast hd
  change probability (badChoice (t := t) part) ≤ (K:ℚ)*Q/R
  apply le_of_mul_le_mul_left _ posd
  calc
    _ ≤ (d:ℚ)*((∑ i : Fin d, probability (Mi i)) + ∑ e∈pairs, probability (Pa e)) :=
      mul_le_mul_of_nonneg_left incl posd.le
    _ = (∑ i : Fin d, (d:ℚ)*probability (Mi i)) + ∑ e∈pairs, (d:ℚ)*probability (Pa e) := by
      rw [mul_add,Finset.mul_sum,Finset.mul_sum]
    _ ≤ (∑ _ : Fin d, (J:ℚ)*(A:ℚ)*Q/R) + ∑ _∈pairs, (J:ℚ)*(B:ℚ)*Q/R := by
      exact add_le_add (Finset.sum_le_sum (fun i _ => mi i)) (Finset.sum_le_sum pa)
    _ ≤ (d:ℚ)*((J:ℚ)*(A:ℚ)*Q/R) + ((d:ℚ)*(h*D:ℚ))*((J:ℚ)*(B:ℚ)*Q/R) := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast pn
    _ = _ := by push_cast [K]; ring

end PEqualNP.Outside.L_lib_2440_aux

theorem PEqualNP.Outside.L_lib_2440 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (h D : Nat), 2 ≤ h → 1 ≤ D →
  ∃ (K T : Nat), 2 ≤ T ∧ ∀ (t d u : Nat), T ≤ t → 0 < d →
  ∀ (part : Fin h → Fin d → Fin u),
  (∀ j i, (Finset.univ.filter (fun k : Fin d => part j k = part j i)).card ≤ D) →
  (∀ x y, Relation.ReflTransGen (fun i k => ∃ j, part j i = part j k) x y) →
  let S := Fin d × Fin t
  let all := Finset.univ.filter (fun w : Fin h → Equiv.Perm S =>
    ∀ j x, part j (w j x).1 = part j x.1)
  let bad := all.filter (fun w =>
    (∀ x, ∃ j, w j x ≠ x) ∧
    ¬ ∀ x y, Relation.ReflTransGen (fun v z => ∃ j, w j v = z ∨ w j z = v) x y)
  bad.card * t^(2*(h-1)) ≤ K * min d (t^(h-1)) * all.card := by
  classical
  dsimp only
  intro h D hh hD
  obtain ⟨K,T,hT,H⟩ := PEqualNP.Outside.L_lib_2440_aux.all_orbits hh hD
  refine ⟨K,T,hT,?_⟩
  intro t d u ht hd part hs hc
  try dsimp only
  let M := Fin h → Equiv.Perm (Fin d × Fin t)
  let U : Finset M := Finset.univ.filter (PEqualNP.Outside.L_lib_2440_aux.BlockValid part)
  let C := PEqualNP.Outside.L_lib_2440_aux.Choices t part
  let e : {w : M // PEqualNP.Outside.L_lib_2440_aux.BlockValid part w} ≃ C :=
    PEqualNP.Outside.L_lib_2440_aux.choicesEquiv part
  have hs' (j : Fin h) (i : Fin d) :
      ((Finset.univ : Finset (Fin d)).filter (fun k => part j k=part j i)).card ≤ D := by
    let pred := fun k : Fin d => part j k=part j i
    have eq : ∀ a b : DecidablePred pred, @Finset.filter _ pred a Finset.univ =
        @Finset.filter _ pred b Finset.univ := fun a b =>
      congrArg (fun x => @Finset.filter _ pred x Finset.univ) (Subsingleton.elim a b)
    have h := hs j i
    rw [eq _ (inferInstance : DecidablePred pred)] at h
    exact h
  have hbnd := H ht hd part hs' hc
  -- Count the allowed and bad tuples through their coordinate permutations.
  let μ (w : M) := PEqualNP.Outside.L_lib_2440_aux.BlockValid part w
  let ρ (w : M) := (∀ x, ∃ j, w j x≠x) ∧
    ¬∀ x y, Relation.ReflTransGen (fun v z => ∃ j, w j v=z ∨ w j z=v) x y
  have badiff (w : {w : M // μ w}) :
      PEqualNP.Outside.L_lib_2440_aux.badChoice part (e w) ↔ ρ w.val := by
    have hx (j : Fin h) (x : Fin d × Fin t) :
        PEqualNP.Outside.L_lib_2440_aux.moves (e w) j x = w.val j x := by
      rw [← PEqualNP.Outside.L_lib_2440_aux.moves_inv part,e.symm_apply_apply]
    change (∀ x, ∃ j, PEqualNP.Outside.L_lib_2440_aux.moves (e w) j x ≠ x) ∧
      ¬(∀ x y, Relation.ReflTransGen (fun v z => ∃ j,
        PEqualNP.Outside.L_lib_2440_aux.moves (e w) j v=z ∨
        PEqualNP.Outside.L_lib_2440_aux.moves (e w) j z=v) x y) ↔ _
    simp only [hx,ρ]
  have hCount : (PEqualNP.Outside.L_lib_2440_aux.event
        (PEqualNP.Outside.L_lib_2440_aux.badChoice (t := t) part)).card =
      (U.filter ρ).card := by
    refine Finset.card_bij' (fun c _ => (e.symm c).val) (fun w hw => e ⟨w,(Finset.mem_filter.mp
      (Finset.mem_filter.mp hw).1).2⟩) ?_ ?_ ?_ ?_
    · intro c hC
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(e.symm c).property⟩,?_⟩
      exact (badiff (e.symm c)).mp (by simpa using PEqualNP.Outside.L_lib_2440_aux.mem_event.mp hC)
    · intro w hw
      exact PEqualNP.Outside.L_lib_2440_aux.mem_event.mpr ((badiff _).mpr (Finset.mem_filter.mp hw).2)
    · simp
    · simp
  have hAll : Fintype.card C=U.card := by
    rw [← Fintype.card_congr e,← Fintype.card_coe U]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun w => by simp [U]))
  have pos : (0:ℚ)<U.card := by rw [← hAll]; positivity
  have tt : (0:ℚ)<(t:ℚ)^(2*(h-1)) := by
    have ht' : (0:ℚ)<t := by exact_mod_cast (show 0<t by omega)
    positivity
  unfold PEqualNP.Outside.L_lib_2440_aux.probability at hbnd
  rw [hCount,hAll,div_le_div_iff₀ pos tt] at hbnd
  have final : (U.filter ρ).card*t^(2*(h-1)) ≤ K*min d (t^(h-1))*U.card := by exact_mod_cast hbnd
  convert final using 2 <;> first
  | exact Subsingleton.elim _ _
  | apply congrArg Finset.card; ext w; simp [U,ρ,PEqualNP.Outside.L_lib_2440_aux.BlockValid]
