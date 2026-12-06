import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2035_aux

def key {α : Type} [LinearOrder α] (u v : α) : α × α := (min u v, max u v)

theorem key_order {α : Type} [LinearOrder α] {u v : α} (h : u ≤ v) : key u v = (u, v) := by
  simp [key, min_eq_left h, max_eq_right h]

theorem key_comm {α : Type} [LinearOrder α] (u v : α) : key u v = key v u := by
  simp [key, min_comm, max_comm]

theorem key_cases {α : Type} [LinearOrder α] (u v : α) : key u v = (u,v) ∨ key u v = (v,u) := by
  rcases le_total u v with h | h
  · exact Or.inl (key_order h)
  · exact Or.inr ((key_comm u v).trans (key_order h))

theorem key_eq {α : Type} [LinearOrder α] {u v a b : α} (h : key u v = key a b) :
    (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  rcases key_cases u v with he | he <;>
    rcases key_cases a b with hf | hf <;> rw [he, hf, Prod.mk.injEq] at h <;> tauto

abbrev Reach {α : Type} (r : α → α → Prop) := Relation.ReflTransGen r

theorem reaches_once {α : Type} {r : α → α → Prop} {u i j : α}
    (one : ∀ a b c, r a b → r a c → b = c)
    (hi : ∀ a, ¬ r i a) (hj : ∀ a, ¬ r j a)
    (p : Reach r u i) (q : Reach r u j) : i = j := by
  revert q
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro q
    rcases q.cases_head with h | ⟨v, hv, _⟩
    · exact h
    · exact False.elim (hi v hv)
  | @head u v huv _ ih =>
    intro q
    rcases q.cases_head with h | ⟨a, ha, hreach⟩
    · exact False.elim (hj v (h ▸ huv))
    · have e := one u v a huv ha
      exact ih (e.symm ▸ hreach)

theorem reaches_cross {α : Type} {r : α → α → Prop} {u i : α} (A : α → Prop) (p : Reach r u i)
    (h : ¬ (A u ↔ A i)) :
    ∃ a b, r a b ∧ Reach r a i ∧ ((A a ∧ ¬ A b) ∨ (A b ∧ ¬ A a)) := by
  classical
  revert h
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => simp
  | @head a b hab hb ih =>
    intro h
    by_cases hs : A a ↔ A b
    · exact ih (fun e => h (hs.trans e))
    · exact ⟨a, b, hab, hb.head hab, by tauto⟩

def Shape {α : Type} [LinearOrder α] (E : Finset (α × α)) (U : Finset α) (F : Finset (α × α)) : Prop :=
  F ⊆ E.filter (fun e => e.1 ∈ U ∧ e.2 ∈ U) ∧ F.card + 1 = U.card ∧
    ∀ A : Finset α, A ⊆ U → A.Nonempty → A ≠ U →
      ∃ e ∈ F, (e.1 ∈ A ∧ e.2 ∉ A) ∨ (e.2 ∈ A ∧ e.1 ∉ A)

open SimpleGraph

def crossing (a b : Bool) (w : ℕ) : ℕ := if a = b then 0 else w

theorem crossing_difference :
    ∀ (a b c d : Bool), crossing (a && !c) (b && !d) 1 +
      crossing (c && !a) (d && !b) 1 ≤ crossing a b 1 + crossing c d 1 := by
  decide

theorem crossing_weight (a b : Bool) (w : ℕ) :
    crossing a b w = w * crossing a b 1 := by by_cases h : a = b <;> simp [crossing,h]

def Cut {V I : Type} [DecidableEq V] (E : Finset I) (ends : I → V × V) (w : I → ℕ) (S : Finset V) : ℕ :=
  ∑ e ∈ E, crossing (decide ((ends e).1 ∈ S)) (decide ((ends e).2 ∈ S)) (w e)

theorem diff_cut {V I : Type} [DecidableEq V]
    (E : Finset I) (ends : I → V×V) (w : I → ℕ) (A B : Finset V) :
    Cut E ends w (A \ B) + Cut E ends w (B \ A) ≤ Cut E ends w A + Cut E ends w B := by
  unfold Cut
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  let a := (ends e).1
  let b := (ends e).2
  have h₁ (x : V) (A B : Finset V) : decide (x ∈ A \ B) = (decide (x ∈ A) && !(decide (x ∈ B))) := by
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [Finset.mem_sdiff,ha,hb]
  change crossing (decide (a ∈ A \ B)) (decide (b ∈ A \ B)) (w e) +
    crossing (decide (a ∈ B \ A)) (decide (b ∈ B \ A)) (w e) ≤
      crossing (decide (a ∈ A)) (decide (b ∈ A)) (w e) +
      crossing (decide (a ∈ B)) (decide (b ∈ B)) (w e)
  rw [h₁,h₁,h₁,h₁]
  exact calc
    _ = w e * (crossing (decide (a ∈ A) && !(decide (a ∈ B))) (decide (b ∈ A) && !(decide (b ∈ B))) 1 +
      crossing (decide (a ∈ B) && !(decide (a ∈ A))) (decide (b ∈ B) && !(decide (b ∈ A))) 1) := by
        rw [crossing_weight,crossing_weight (w := w e),Nat.mul_add]
    _ ≤ w e * (crossing (decide (a ∈ A)) (decide (b ∈ A)) 1 +
        crossing (decide (a ∈ B)) (decide (b ∈ B)) 1) :=
      Nat.mul_le_mul_left _ (crossing_difference _ _ _ _)
    _ = _ := by rw [Nat.mul_add,← crossing_weight,← crossing_weight]

def Allowed {V : Type} (W T : Finset V) (u : V) (A : Finset V) : Prop :=
  A ⊆ W ∧ u ∈ A ∧ ∀ v ∈ A, v ∈ T → v = u

def Best {V : Type} (W T : Finset V) (u : V) (cost : Finset V → ℕ) (A : Finset V) : Prop :=
  Allowed W T u A ∧ ∀ B, Allowed W T u B → cost A ≤ cost B ∧ (cost B = cost A → A.card ≤ B.card)

theorem best_exists {V : Type} [Fintype V] [DecidableEq V] (W T : Finset V) (u : V) (hu : u ∈ W)
    (cost : Finset V → ℕ) : ∃ A, Best W T u cost A := by
  classical
  let viable := W.powerset.filter (Allowed W T u)
  have member (A : Finset V) : A ∈ viable ↔ Allowed W T u A := by
    simp only [viable,Finset.mem_filter,Finset.mem_powerset]
    exact ⟨And.right,fun h=>⟨h.1,h⟩⟩
  have hs : Allowed W T u {u} := by
    refine ⟨Finset.singleton_subset_iff.mpr hu, by simp, fun v hv _ => ?_⟩
    exact Finset.mem_singleton.mp hv
  let B := W.card+1
  let score (A : Finset V) := cost A * B + A.card
  obtain ⟨A,hA,hmin⟩ := Finset.exists_min_image viable score ⟨{u},(member _).mpr hs⟩
  refine ⟨A,(member _).mp hA,fun C hC => ?_⟩
  have hm := hmin C ((member _).mpr hC)
  change cost A * B + A.card ≤ cost C * B + C.card at hm
  refine ⟨?_,?_⟩
  · by_contra! h
    have hc := Finset.card_le_card hC.1
    have hh := Nat.mul_le_mul_right B (show cost C + 1 ≤ cost A by omega)
    rw [Nat.add_mul,one_mul] at hh
    change cost C * B + W.card+1 ≤ cost A * B at hh
    omega
  · intro h
    rw [h] at hm
    omega

theorem best_disjoint {V I : Type} [DecidableEq V] {W T : Finset V} {u v : V}
    (hu : u ∈ T) (hv : v ∈ T) (hne : u ≠ v)
    (E : Finset I) (ends : I → V×V) (w : I → ℕ) {A B : Finset V}
    (hA : Best W T u (Cut E ends w) A) (hB : Best W T v (Cut E ends w) B) :
    Disjoint A B := by
  have u_not_B : u ∉ B := fun h => hne (hB.1.2.2 u h hu)
  have v_not_A : v ∉ A := fun h => hne (hA.1.2.2 v h hv).symm
  have ha : Allowed W T u (A \ B) := ⟨Finset.sdiff_subset.trans hA.1.1,
    Finset.mem_sdiff.mpr ⟨hA.1.2.1,u_not_B⟩,fun _ hm => hA.1.2.2 _ (Finset.mem_sdiff.mp hm).1⟩
  have hb : Allowed W T v (B \ A) := ⟨Finset.sdiff_subset.trans hB.1.1,
    Finset.mem_sdiff.mpr ⟨hB.1.2.1,v_not_A⟩,fun _ hm => hB.1.2.2 _ (Finset.mem_sdiff.mp hm).1⟩
  have lea := (hA.2 _ ha).1
  have leb := (hB.2 _ hb).1
  have hs := diff_cut E ends w A B
  have he : Cut E ends w (A \ B) = Cut E ends w A := by omega
  have subeq := Finset.eq_of_subset_of_card_le (Finset.sdiff_subset : A \ B ⊆ A) ((hA.2 _ ha).2 he)
  exact Finset.sdiff_eq_self_iff_disjoint.mp subeq

open symmDiff

abbrev Edge (V : Type) := V × V
abbrev Sheet (V : Type) := Finset (Edge V)
abbrev Lift (V : Type) := V × Sheet V

section Cover

variable {V : Type} [Fintype V] [DecidableEq V]

def stage (J : Sheet V) (s : Sheet V) (e : Edge V) : Sheet V :=
  if e ∈ J then s ∆ {e} else s

def translate (d : Sheet V) (x : Lift V) : Lift V := (x.1,x.2 ∆ d)

theorem translate_inv (d : Sheet V) : Function.Involutive (translate d) := by
  intro x
  refine Prod.ext rfl ?_
  change (x.2 ∆ d) ∆ d = x.2
  ext a
  simp only [Finset.mem_symmDiff]
  tauto

theorem translate_zero (d : Sheet V) (u : V) : translate d (u, ∅) = (u,d) := by
  refine Prod.ext rfl ?_
  change (∅ : Sheet V) ∆ d = d
  ext a
  simp [Finset.mem_symmDiff]

theorem translate_match (s t : Sheet V) (a : V) : translate (s ∆ t) (a,s) = (a,t) := by
  refine Prod.ext rfl ?_
  change s ∆ (s ∆ t) = t
  ext e
  simp only [Finset.mem_symmDiff]
  tauto

theorem stage_comm (J : Sheet V) (s d : Sheet V) (e : Edge V) :
    stage J (s ∆ d) e = stage J s e ∆ d := by
  by_cases he : e ∈ J
  · simp only [stage,ite_eq_left he]
    ext a
    simp only [Finset.mem_symmDiff]
    tauto
  · simp [stage,he]

theorem stage_sheet (J s : Sheet V) (hs : s ⊆ J) (e : Edge V) : stage J s e ⊆ J := by
  by_cases he : e ∈ J
  · simp only [stage,ite_eq_left he]
    exact Finset.symmDiff_subset_union.trans (Finset.union_subset hs (Finset.singleton_subset_iff.mpr he))
  · simpa [stage,he] using hs

theorem stage_inv (J s : Sheet V) (e : Edge V) : stage J (stage J s e) e = s := by
  by_cases he : e ∈ J
  · simp only [stage,ite_eq_left he]
    exact congrArg Prod.snd (translate_inv ({e} : Sheet V) (e.1,s))
  · simp [stage,he]

theorem trans_sheet {J s d : Sheet V} (hs : s ∈ J.powerset) (hd : d ∈ J.powerset) : s ∆ d ∈ J.powerset :=
  Finset.mem_powerset.mpr (Finset.symmDiff_subset_union.trans
    (Finset.union_subset (Finset.mem_powerset.mp hs) (Finset.mem_powerset.mp hd)))

def liftEnds (J : Sheet V) (e : Edge V × Sheet V) : Lift V × Lift V :=
  ((e.1.1,e.2),(e.1.2,stage J e.2 e.1))

def coverCost (E J : Sheet V) (w : Edge V → ℕ) (A : Finset (Lift V)) : ℕ :=
  Cut (E ×ˢ J.powerset) (liftEnds J) (fun b => w b.1) A

def coverVerts (J : Sheet V) : Finset (Lift V) := Finset.univ ×ˢ J.powerset
def coverTerms (J : Sheet V) (C : Finset V) : Finset (Lift V) := C ×ˢ J.powerset

theorem mem_image_trans (Z : Finset (Lift V)) (d : Sheet V) (x : Lift V) :
    x ∈ Z.image (translate d) ↔ translate d x ∈ Z := by
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    rwa [translate_inv]
  · intro hx
    exact Finset.mem_image.mpr ⟨translate d x,hx,translate_inv d x⟩

theorem coverCost_image (E J : Sheet V) (w : Edge V → ℕ) (A : Finset (Lift V))
    (d : Sheet V) (hd : d ∈ J.powerset) : coverCost E J w (A.image (translate d)) = coverCost E J w A := by
  unfold coverCost Cut
  simp only [Finset.sum_product]
  refine Finset.sum_congr rfl fun e _ => ?_
  refine Finset.sum_bij (fun s _ => s ∆ d) (fun s hs => trans_sheet hs hd) ?_ ?_ ?_
  · intro s _ t _ he
    apply congrArg Prod.snd ((translate_inv d).injective (show translate d (e.1,s) = translate d (e.1,t) from Prod.ext rfl he))
  · intro s hs
    exact ⟨s ∆ d,trans_sheet hs hd,congrArg Prod.snd (translate_inv d (e.1,s))⟩
  · intro s _
    simp only [liftEnds,mem_image_trans,translate,stage_comm]

theorem coverVerts_map {J d : Sheet V} (hd : d ∈ J.powerset) {x : Lift V} (hx : x ∈ coverVerts J) :
    translate d x ∈ coverVerts J :=
  Finset.mem_product.mpr ⟨Finset.mem_univ _,trans_sheet (Finset.mem_product.mp hx).2 hd⟩

theorem coverTerms_map {J d : Sheet V} {C : Finset V} (hd : d ∈ J.powerset)
    {x : Lift V} (hx : x ∈ coverTerms J C) : translate d x ∈ coverTerms J C :=
  Finset.mem_product.mpr ⟨(Finset.mem_product.mp hx).1,trans_sheet (Finset.mem_product.mp hx).2 hd⟩

theorem allow_trans {J d : Sheet V} {C : Finset V} (hd : d ∈ J.powerset)
    {u : Lift V} {A : Finset (Lift V)} (h : Allowed (coverVerts J) (coverTerms J C) u A) :
    Allowed (coverVerts J) (coverTerms J C) (translate d u) (A.image (translate d)) := by
  refine ⟨?_,Finset.mem_image_of_mem _ h.2.1,?_⟩
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    exact coverVerts_map hd (h.1 hv)
  · intro x hx ht
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    have ht' := coverTerms_map hd ht
    rw [translate_inv] at ht'
    exact congrArg (translate d) (h.2.2 v hv ht')

theorem best_trans {E J d : Sheet V} {C : Finset V} (hd : d ∈ J.powerset) (w : Edge V → ℕ)
    {u : Lift V} {A : Finset (Lift V)} (h : Best (coverVerts J) (coverTerms J C) u (coverCost E J w) A) :
    Best (coverVerts J) (coverTerms J C) (translate d u) (coverCost E J w) (A.image (translate d)) := by
  refine ⟨allow_trans hd h.1,fun B hB => ?_⟩
  have hB' := allow_trans hd hB
  rw [translate_inv] at hB'
  have he := h.2 _ hB'
  rw [coverCost_image _ _ w _ _ hd,Finset.card_image_of_injective _ (translate_inv d).injective] at he
  rw [coverCost_image _ _ w _ _ hd,Finset.card_image_of_injective _ (translate_inv d).injective]
  exact he

theorem projections_ne {E J : Sheet V} {C : Finset V} {i j : V} (hi : i ∈ C) (hj : j ∈ C)
    (w : Edge V → ℕ) {A B : Finset (Lift V)}
    (hA : Best (coverVerts J) (coverTerms J C) (i,∅) (coverCost E J w) A)
    (hB : Best (coverVerts J) (coverTerms J C) (j,∅) (coverCost E J w) B)
    {a : V} {s t : Sheet V} (sa : (a,s) ∈ A) (tb : (a,t) ∈ B) : i = j ∧ s = t := by
  have hS := (Finset.mem_product.mp (hA.1.1 sa)).2
  have hT := (Finset.mem_product.mp (hB.1.1 tb)).2
  let d := t ∆ s
  have hd : d ∈ J.powerset := trans_sheet hT hS
  have hBt := best_trans hd w hB
  rw [translate_zero] at hBt
  have hsame : (i,(∅ : Sheet V)) = (j,d) := by
    by_contra hne
    have hdA : (i,(∅ : Sheet V)) ∈ coverTerms J C :=
      Finset.mem_product.mpr ⟨hi,Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
    have hdB : (j,d) ∈ coverTerms J C := Finset.mem_product.mpr ⟨hj,hd⟩
    have hh := best_disjoint hdA hdB hne (E ×ˢ J.powerset) (liftEnds J)
      (fun ab => w ab.1) hA hBt
    apply Finset.disjoint_left.mp hh sa
    rw [← translate_match t s a]
    exact Finset.mem_image_of_mem _ tb
  refine ⟨congrArg Prod.fst hsame,?_⟩
  have hd0 := congrArg Prod.snd hsame
  exact (Finset.symmDiff_eq_empty.mp hd0.symm).symm

def LiftAdj (E J : Sheet V) (A : Finset (Lift V)) (u v : Lift V) : Prop :=
  u ∈ A ∧ v ∈ A ∧ ∃ e ∈ E ×ˢ J.powerset,
    (u = (liftEnds J e).1 ∧ v = (liftEnds J e).2) ∨ (v = (liftEnds J e).1 ∧ u = (liftEnds J e).2)

theorem best_reach {E J : Sheet V} {C : Finset V} (w : Edge V → ℕ)
    {a : Lift V} {D : Finset (Lift V)}
    (hD : Best (coverVerts J) (coverTerms J C) a (coverCost E J w) D) :
    ∀ u ∈ D, Relation.ReflTransGen (LiftAdj E J D) u a := by
  classical
  let W := D.filter (fun u => Relation.ReflTransGen (LiftAdj E J D) u a)
  have memW (u : Lift V) : u ∈ W ↔ u ∈ D ∧ Relation.ReflTransGen (LiftAdj E J D) u a := Finset.mem_filter
  have hSub : W ⊆ D := Finset.filter_subset _ _
  have hc : Allowed (coverVerts J) (coverTerms J C) a W :=
    ⟨hSub.trans hD.1.1,(memW _).mpr ⟨hD.1.2.1,.refl⟩,fun x hx => hD.1.2.2 x (hSub hx)⟩
  have hLe : coverCost E J w W ≤ coverCost E J w D := by
    unfold coverCost Cut
    refine Finset.sum_le_sum fun e he => ?_
    let p := (liftEnds J e).1
    let q := (liftEnds J e).2
    change crossing (decide (p ∈ W)) (decide (q ∈ W)) (w e.1) ≤
      crossing (decide (p ∈ D)) (decide (q ∈ D)) (w e.1)
    by_cases hp : p ∈ W <;> by_cases hq : q ∈ W
    · simp [crossing,hp,hq]
    · have hqD : q ∉ D := by
        intro h
        have hStep : LiftAdj E J D q p := ⟨h,hSub hp,e,he,Or.inr ⟨rfl,rfl⟩⟩
        exact hq ((memW _).mpr ⟨h,((memW _).mp hp).2.head hStep⟩)
      simp [crossing,hp,hq,hSub hp,hqD]
    · have hpD : p ∉ D := by
        intro h
        have hStep : LiftAdj E J D p q := ⟨h,hSub hq,e,he,Or.inl ⟨rfl,rfl⟩⟩
        exact hp ((memW _).mpr ⟨h,((memW _).mp hq).2.head hStep⟩)
      simp [crossing,hp,hq,hpD,hSub hq]
    · simp [crossing,hp,hq]
  have hA := hD.2 W hc
  have hCard := hA.2 (le_antisymm hLe hA.1)
  have hEq := Finset.eq_of_subset_of_card_le hSub hCard
  intro u hu
  exact ((memW u).mp (hEq.symm ▸ hu)).2

theorem label_projection {E J : Sheet V} {C : Finset V} (w : Edge V → ℕ) {i : V} (hi : i ∈ C)
    {D : Finset (Lift V)}
    (hD : Best (coverVerts J) (coverTerms J C) (i,∅) (coverCost E J w) D) :
    ∃ f : V → Sheet V, (∀ u, f u ∈ J.powerset) ∧
      ∀ u s, (u,s) ∈ D ↔ u ∈ D.image Prod.fst ∧ s = f u := by
  classical
  let has (u : V) := ∃ s, (u,s) ∈ D
  let f (u : V) := if h : has u then h.choose else ∅
  have hF (u : V) (h : has u) : (u,f u) ∈ D := by simp only [f,dite_eq_left h]; exact h.choose_spec
  refine ⟨f,?_ ,?_⟩
  · intro u
    by_cases hu : has u
    · exact (Finset.mem_product.mp (hD.1.1 (hF u hu))).2
    · simp [f,hu]
  · intro u s
    constructor
    · intro h
      exact ⟨Finset.mem_image_of_mem _ h,(projections_ne hi hi w hD hD h (hF _ ⟨_,h⟩)).2⟩
    · rintro ⟨hu,rfl⟩
      obtain ⟨⟨a,s⟩,ha,rfl⟩ := Finset.mem_image.mp hu
      exact hF _ ⟨s,ha⟩

def attachedEdges (E J : Sheet V) (U : Finset V) (f : V → Sheet V) : Sheet V :=
  E.filter (fun e => e.1 ∈ U ∧ e.2 ∈ U ∧ stage J (f e.1) e = f e.2)

def Toll (E : Sheet V) (w : Edge V → ℕ) (U : Finset V) (F : Sheet V) : ℕ :=
  ∑ e ∈ E, if e ∈ F then 0 else
    w e * ((if e.1 ∈ U then 1 else 0) + (if e.2 ∈ U then 1 else 0))

theorem cover_cost_toll (E J : Sheet V) (w : Edge V → ℕ) (D : Finset (Lift V)) (U : Finset V) (f : V → Sheet V)
    (hs : ∀ u, f u ∈ J.powerset) (hf : ∀ u s, (u,s) ∈ D ↔ u ∈ U ∧ s = f u) :
    coverCost E J w D = Toll E w U (attachedEdges E J U f) := by
  unfold coverCost Cut Toll
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun e he => ?_
  have hmem : e ∈ attachedEdges E J U f ↔ e.1 ∈ U ∧ e.2 ∈ U ∧ stage J (f e.1) e = f e.2 :=
    (Finset.mem_filter.trans (and_iff_right he))
  by_cases hE : e ∈ attachedEdges E J U f
  · obtain ⟨hU,hV,hE'⟩ := hmem.mp hE
    simp only [hE,ite_true]
    refine Finset.sum_eq_zero fun s _ => ?_
    have eq : (e.1,s) ∈ D ↔ (e.2,stage J s e) ∈ D := by
      rw [hf,hf,and_iff_right hU,and_iff_right hV]
      constructor
      · intro h
        simpa [h] using hE'
      · intro h
        have h' := congrArg (fun z => stage J z e) (h.trans hE'.symm)
        simpa only [stage_inv] using h'
    unfold liftEnds crossing
    simp [eq]
  · simp only [hE,ite_false]
    have left : (∑ s ∈ J.powerset, if (e.1,s) ∈ D then (1 : ℕ) else 0) = if e.1 ∈ U then 1 else 0 := by
      by_cases h : e.1 ∈ U <;> simp [hf,h,hs]
    have right : (∑ s ∈ J.powerset, if (e.2,stage J s e) ∈ D then (1 : ℕ) else 0) =
        if e.2 ∈ U then 1 else 0 := by
      have hm (s : Sheet V) : (e.2,stage J s e) ∈ D ↔ e.2 ∈ U ∧ s = stage J (f e.2) e := by
        rw [hf]
        refine and_congr_right fun _ => ?_
        constructor <;> intro h
        · simpa only [stage_inv] using congrArg (fun z => stage J z e) h
        · simp [h,stage_inv]
      have hh := Finset.mem_powerset.mpr (stage_sheet J (f e.2) (Finset.mem_powerset.mp (hs e.2)) e)
      by_cases h : e.2 ∈ U <;> simp [hm,h,hh]
    calc
      _ = ∑ s ∈ J.powerset, w e * ((if (e.1,s) ∈ D then 1 else 0) +
          (if (e.2,stage J s e) ∈ D then 1 else 0)) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases h₁ : (e.1,s) ∈ D <;> by_cases h₂ : (e.2,stage J s e) ∈ D
        · obtain ⟨ha,rfl⟩ := (hf _ _).mp h₁
          obtain ⟨hb,hb'⟩ := (hf _ _).mp h₂
          exact False.elim (hE (hmem.mpr ⟨ha,hb,hb'⟩))
        all_goals simp [liftEnds,crossing,h₁,h₂]
      _ = _ := by rw [← Finset.mul_sum,Finset.sum_add_distrib,left,right]

def BaseGraph [LinearOrder V] (U : Finset V) (F : Sheet V) (hF : ∀ e ∈ F, e.1 < e.2) :
      SimpleGraph ↥U where
  Adj u v := key u.val v.val ∈ F
  symm := ⟨by intro u v h; exact (key_comm u.val v.val) ▸ h⟩
  loopless := ⟨fun u h => (hF (u.val,u.val) (by simpa [key] using h)).false⟩

theorem card_base [LinearOrder V] (U : Finset V) (F : Sheet V)
      (hF : ∀ e ∈ F, e.1 < e.2 ∧ e.1 ∈ U ∧ e.2 ∈ U) :
      F.card = Nat.card (BaseGraph U F (fun e h => (hF e h).1)).edgeSet := by
  classical
  let H := BaseGraph U F (fun e h => (hF e h).1)
  let toEdge (e : Edge V) (he : e ∈ F) : Sym2 ↥U :=
      s(⟨e.1,(hF e he).2.1⟩, ⟨e.2,(hF e he).2.2⟩)
  have hcard : F.card = H.edgeFinset.card := by
      refine Finset.card_bij toEdge ?_ ?_ ?_
      · intro e he
        apply H.mem_edgeFinset.mpr
        change key e.1 e.2 ∈ F
        rwa [key_order (hF e he).1.le]
      · intro a ha b hb h
        have he := Sym2.eq_iff.mp h
        rcases he with h | h
        · exact Prod.ext (congrArg Subtype.val h.1) (congrArg Subtype.val h.2)
        · have h₁ : a.1 = b.2 := congrArg Subtype.val h.1
          have h₂ : a.2 = b.1 := congrArg Subtype.val h.2
          have hlt := (hF a ha).1
          rw [h₁,h₂] at hlt
          exact False.elim ((hF b hb).1.asymm hlt)
      · intro e he
        induction e using Sym2.ind with
        | h u v =>
          have he' : key u.val v.val ∈ F := H.mem_edgeFinset.mp he
          refine ⟨key u.val v.val,he',?_⟩
          apply Sym2.eq_iff.mpr
          rcases key_cases u.val v.val with h|h
          · exact Or.inl ⟨Subtype.ext (congrArg Prod.fst h),Subtype.ext (congrArg Prod.snd h)⟩
          · exact Or.inr ⟨Subtype.ext (congrArg Prod.fst h),Subtype.ext (congrArg Prod.snd h)⟩
  simpa [H,SimpleGraph.edgeFinset_card,Nat.card_eq_fintype_card] using hcard

theorem attached_acyclic [LinearOrder V] (T : SimpleGraph V) (hT : T.IsTree)
      (E J : Sheet V) (U : Finset V) (f : V → Sheet V)
      (hOrd : ∀ e ∈ E, e.1 < e.2)
      (hJ : ∀ e ∈ E, e ∉ J → T.Adj e.1 e.2) :
      (BaseGraph U (attachedEdges E J U f) (fun e h => hOrd e (Finset.mem_filter.mp h).1)).IsAcyclic := by
  classical
  let F := attachedEdges E J U f
  let H := BaseGraph U F (fun e h => hOrd e (Finset.mem_filter.mp h).1)
  let val : ↥U → V := Subtype.val
  have eh (u v : ↥U) (h : H.Adj u v) :
        f v.val = stage J (f u.val) (key u.val v.val) := by
      obtain ⟨hE,_,_,he⟩ := Finset.mem_filter.mp h
      rcases key_cases u.val v.val with hs | hs
      · simpa only [hs] using he.symm
      · simp only [hs] at he ⊢
        simpa only [stage_inv] using congrArg (fun s => stage J s (v.val,u.val)) he
  have adjF {u v : ↥U} (h : H.Adj u v) : key u.val v.val ∈ F := h
  have sym_eq (a : Edge V) (ha : a.1 < a.2) (u v : ↥U) :
        s(a.1,a.2) = Sym2.map val s(u,v) ↔ key u.val v.val = a := by
      change s(a.1,a.2) = s(u.val,v.val) ↔ _
      rw [Sym2.eq_iff]
      constructor
      · rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩)
        · rw [← h₁, ← h₂, key_order ha.le]
        · rw [← h₁, ← h₂, key_comm a.2 a.1, key_order ha.le]
      · intro h
        rcases key_cases u.val v.val with hb | hb <;> rw [hb] at h
        · exact Or.inl ⟨(congrArg Prod.fst h).symm,(congrArg Prod.snd h).symm⟩
        · exact Or.inr ⟨(congrArg Prod.fst h).symm,(congrArg Prod.snd h).symm⟩
  have remains (a : Edge V) (ha : a ∈ J) (ho : a.1 < a.2) {u v : ↥U} (p : H.Walk u v)
        (hp : p.IsTrail) :
        ((a ∈ f u.val) ↔ (a ∈ f v.val)) ↔ s(a.1,a.2) ∉ (p.edges.map (Sym2.map val)) := by
      have hinj : Function.Injective (Sym2.map val) := by
        intro x y he
        induction x using Sym2.ind with
        | h a b =>
          induction y using Sym2.ind with
          | h c d =>
            have h : s(a.val,b.val) = s(c.val,d.val) := he
            apply Sym2.eq_iff.mpr
            rcases Sym2.eq_iff.mp h with h|h
            · exact Or.inl ⟨Subtype.ext h.1,Subtype.ext h.2⟩
            · exact Or.inr ⟨Subtype.ext h.1,Subtype.ext h.2⟩
      have hd : (p.edges.map (Sym2.map val)).Nodup := hp.edges_nodup.map hinj
      clear hp
      induction p with
      | nil => simp
      | @cons u v z huv p ih =>
        simp only [SimpleGraph.Walk.edges_cons,List.map_cons,List.nodup_cons] at hd
        have he := ih hd.2
        rw [eh u v huv] at he
        simp only [SimpleGraph.Walk.edges_cons,List.map_cons,List.mem_cons]
        by_cases hk : key u.val v.val = a
        · have hsym := (sym_eq a ho u v).mpr hk
          have htail : s(a.1,a.2) ∉ p.edges.map (Sym2.map val) := hsym.symm ▸ hd.1
          have hneg : (¬ a ∈ f u.val) ↔ a ∈ f z.val := by
            have ht := he.mpr htail
            simpa [stage,hk,ha,Finset.mem_symmDiff] using ht
          tauto
        · have neq : s(a.1,a.2) ≠ Sym2.map val s(u,v) := fun h => hk ((sym_eq a ho u v).mp h)
          have hm : a ∈ stage J (f u.val) (key u.val v.val) ↔ a ∈ f u.val := by
            by_cases h : key u.val v.val ∈ J <;> simp [stage,h,Finset.mem_symmDiff,Ne.symm hk]
          rw [hm] at he
          simpa only [neq,false_or] using he
  intro u p hp
  have hNo {e : Sym2 ↥U} (he : e ∈ p.edges) : Sym2.map val e ∈ T.edgeSet := by
      induction e using Sym2.ind with
      | h x y =>
        have hadj : H.Adj x y := H.mem_edgeSet.mp (p.edges_subset_edgeSet he)
        let a := key x.val y.val
        have hE : a ∈ E := (Finset.mem_filter.mp (adjF hadj)).1
        have hn : a ∉ J := by
          intro ha
          have hn' := (remains a ha (hOrd a hE) p hp.isTrail).mp Iff.rfl
          exact hn' (List.mem_map.mpr ⟨_,he,((sym_eq a (hOrd a hE) x y).mpr rfl).symm⟩)
        have ht := hJ a hE hn
        rcases key_cases x.val y.val with hk | hk
        · change s(x.val,y.val) ∈ T.edgeSet
          apply T.mem_edgeSet.mpr
          simpa only [a,hk] using ht
        · change s(x.val,y.val) ∈ T.edgeSet
          apply T.mem_edgeSet.mpr
          exact (show T.Adj y.val x.val by simpa only [a,hk] using ht).symm
  let TG := T.comap val
  have hp' : ∀ e ∈ p.edges, e ∈ TG.edgeSet := by
      intro e he
      exact (by
        induction e using Sym2.ind with
        | h x y => exact TG.mem_edgeSet.mpr (T.mem_edgeSet.mp (hNo he)))
  have hcyc := hp.transfer (H := TG) hp'
  let hom : TG →g T := ⟨val,fun h => h⟩
  have hinj : Function.Injective hom := fun _ _ h => Subtype.ext h
  exact hT.isAcyclic _ (hcyc.map hinj)

theorem connected_as_shape [LinearOrder V] (U : Finset V) (F E : Sheet V)
    (hf : F ⊆ E.filter (fun e => e.1 ∈ U ∧ e.2 ∈ U))
    (hOrd : ∀ e ∈ E, e.1 < e.2) :
    let H := BaseGraph U F (fun e h => hOrd e (Finset.mem_filter.mp (hf h)).1)
    (H.Connected → ∀ A : Finset V, A ⊆ U → A.Nonempty → A ≠ U →
      ∃ e ∈ F, (e.1 ∈ A ∧ e.2 ∉ A) ∨ (e.2 ∈ A ∧ e.1 ∉ A)) ∧
    (Shape E U F → ∀ i ∈ U, H.Connected) := by
  intro H
  constructor
  · intro hC A hAU hA hne
    obtain ⟨a,ha⟩ := hA
    have hN : ¬ U ⊆ A := fun h => hne (Finset.Subset.antisymm hAU h)
    obtain ⟨b,hb,hbA⟩ := Finset.not_subset.mp hN
    have h := (SimpleGraph.reachable_iff_reflTransGen (G := H) ⟨a,hAU ha⟩ ⟨b,hb⟩).mp (hC ⟨a,hAU ha⟩ ⟨b,hb⟩)
    obtain ⟨u,v,huv,_,hcross⟩ := reaches_cross (fun z : ↥U => z.val ∈ A) h (by simp [ha,hbA])
    refine ⟨key u.val v.val,huv,?_⟩
    rcases key_cases u.val v.val with hh|hh
    · rw [hh]
      exact hcross
    · rw [hh]
      exact hcross.elim Or.inr Or.inl
  · intro hShape i hi
    classical
    let root : ↥U := ⟨i,hi⟩
    let A := U.attach.filter (fun a => H.Reachable a root) |>.image Subtype.val
    have hA (a : ↥U) : a.val ∈ A ↔ H.Reachable a root := by
      simp only [A,Finset.mem_image,Finset.mem_filter,Finset.mem_attach,true_and]
      exact ⟨fun ⟨b,hb,h⟩ => (Subtype.ext h) ▸ hb,fun h => ⟨a,h,rfl⟩⟩
    have hSub : A ⊆ U := by
      intro a ha
      obtain ⟨b,_,h⟩ := Finset.mem_image.mp ha
      exact h ▸ b.property
    have hEq : A = U := by
      by_contra hne
      obtain ⟨e,he,hsep⟩ := hShape.2.2 A hSub ⟨i,(hA root).mpr .rfl⟩ hne
      obtain ⟨heE,hu,hv⟩ := Finset.mem_filter.mp (hf he)
      let u : ↥U := ⟨e.1,hu⟩
      let v : ↥U := ⟨e.2,hv⟩
      have ha : H.Adj u v := by
        change key e.1 e.2 ∈ F
        rwa [key_order (hOrd e heE).le]
      rcases hsep with ⟨h₁,h₂⟩|⟨h₂,h₁⟩
      · exact h₂ ((hA v).mpr (ha.symm.reachable.trans ((hA u).mp h₁)))
      · exact h₁ ((hA u).mpr (ha.reachable.trans ((hA v).mp h₂)))
    have all (a : ↥U) : H.Reachable a root := (hA a).mp (hEq.symm ▸ a.property)
    letI : Nonempty ↥U := ⟨root⟩
    exact ⟨fun a b => (all a).trans (all b).symm⟩

theorem project_best [LinearOrder V] (T : SimpleGraph V) (hT : T.IsTree)
    (E J : Sheet V) (w : Edge V → ℕ) (C : Finset V)
    (hOrd : ∀ e ∈ E, e.1 < e.2) (hJ : ∀ e ∈ E, e ∉ J → T.Adj e.1 e.2)
    (i : V) (hi : i ∈ C) (D : Finset (Lift V))
    (hD : Best (coverVerts J) (coverTerms J C) (i,∅) (coverCost E J w) D) :
    ∃ F, let U := D.image Prod.fst
      i ∈ U ∧ Disjoint U (C.erase i) ∧ Shape E U F ∧ Toll E w U F = coverCost E J w D := by
  classical
  let U := D.image Prod.fst
  obtain ⟨f,hSheet,hF⟩ := label_projection w hi hD
  let F := attachedEdges E J U f
  have hSub : F ⊆ E.filter (fun e => e.1 ∈ U ∧ e.2 ∈ U) := by
    intro e he
    obtain ⟨h₁,h₂,h₃,_⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨h₁,h₂,h₃⟩
  have hi' : i ∈ U := Finset.mem_image_of_mem _ hD.1.2.1
  let H := BaseGraph U F (fun e h => hOrd e (Finset.mem_filter.mp (hSub h)).1)
  have hLift (x y : Lift V) (h : LiftAdj E J D x y) :
      H.Adj ⟨x.1,Finset.mem_image_of_mem _ h.1⟩ ⟨y.1,Finset.mem_image_of_mem _ h.2.1⟩ := by
    obtain ⟨hx,hy,⟨e,s⟩,he,hxy⟩ := h
    have he' := (Finset.mem_product.mp he).1
    have hk : key e.1 e.2 = e := by exact key_order (hOrd e he').le
    have move : (e.1,s) ∈ D → (e.2,stage J s e) ∈ D → e ∈ F := by
      intro h₁ h₂
      obtain ⟨h₁,e₁⟩ := (hF _ _).mp h₁
      obtain ⟨h₂,e₂⟩ := (hF _ _).mp h₂
      exact Finset.mem_filter.mpr ⟨he',h₁,h₂,e₁ ▸ e₂⟩
    rcases hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · change key e.1 e.2 ∈ F
      rw [hk]
      exact move hx hy
    · change key e.2 e.1 ∈ F
      rw [key_comm e.2 e.1,hk]
      exact move hy hx
  have hConnected : H.Connected := by
    let root : ↥U := ⟨i,hi'⟩
    have inD (a : ↥U) : (a.val,f a.val) ∈ D := (hF _ _).mpr ⟨a.property,rfl⟩
    have edge_ind {x y : Lift V} (h : Relation.ReflTransGen (LiftAdj E J D) x y)
        (hx : x ∈ D) (hy : y ∈ D) :
        H.Reachable ⟨x.1,Finset.mem_image_of_mem _ hx⟩ ⟨y.1,Finset.mem_image_of_mem _ hy⟩ := by
      induction h with
      | refl => exact .rfl
      | tail _ hstep ih => exact (ih hstep.1).trans (hLift _ _ hstep).reachable
    have reach (a : ↥U) : H.Reachable a root :=
      edge_ind (best_reach w hD _ (inD a)) (inD a) hD.1.2.1
    letI : Nonempty ↥U := ⟨root⟩
    exact ⟨fun a b => (reach a).trans (reach b).symm⟩
  have hAcyc : H.IsAcyclic := attached_acyclic T hT E J U f hOrd hJ
  have hh : H.IsTree := ⟨hConnected,hAcyc⟩
  have hfcard := card_base U F (fun e h => by
    obtain ⟨he,hu,hv⟩ := Finset.mem_filter.mp (hSub h)
    exact ⟨hOrd e he,hu,hv⟩)
  have hUCard : Nat.card ↥U = U.card := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  have hec := hh.ncard_edgeSet_add_one
  rw [hUCard] at hec
  have heF : F.card+1 = U.card := (congrArg (· + 1) hfcard).trans hec
  change ∃ F, i ∈ U ∧ Disjoint U (C.erase i) ∧ Shape E U F ∧ Toll E w U F = coverCost E J w D
  refine ⟨F,hi',?_,⟨?_,heF,(connected_as_shape U F E hSub hOrd).1 hConnected⟩,
    (cover_cost_toll E J w D U f hSheet hF).symm⟩
  · refine Finset.disjoint_left.mpr fun j hj hc => ?_
    obtain ⟨hn,hjC⟩ := Finset.mem_erase.mp hc
    have eq := hD.1.2.2 (j,f j) ((hF _ _).mpr ⟨hj,rfl⟩) (Finset.mem_product.mpr ⟨hjC,hSheet j⟩)
    exact hn (congrArg Prod.fst eq)
  · intro e he
    have hm := hSub he
    simp only [Finset.mem_filter] at hm ⊢
    exact hm

theorem lift_shape [LinearOrder V] (E J : Sheet V) (w : Edge V → ℕ) (C : Finset V)
    (hOrd : ∀ e ∈ E, e.1 < e.2) {i : V} {U : Finset V} {F : Sheet V}
    (hi : i ∈ U) (hc : Disjoint U (C.erase i)) (hShape : Shape E U F) :
    ∃ D, Allowed (coverVerts J) (coverTerms J C) (i,∅) D ∧ coverCost E J w D ≤ Toll E w U F := by
  classical
  have hSub : F ⊆ E.filter (fun e => e.1 ∈ U ∧ e.2 ∈ U) := by
    intro e he
    have h := hShape.1 he
    simpa only [Finset.mem_filter] using h
  have hEdge (e : Edge V) (he : e ∈ F) : e ∈ E ∧ e.1 ∈ U ∧ e.2 ∈ U :=
    Finset.mem_filter.mp (hSub he)
  let H := BaseGraph U F (fun e h => hOrd e (hEdge e h).1)
  let root : ↥U := ⟨i,hi⟩
  have hC : H.Connected := (connected_as_shape U F E hSub hOrd).2 hShape i hi
  have hTree : H.IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hC,?_⟩
    have hF := card_base U F (fun e h => ⟨hOrd _ (hEdge _ h).1,(hEdge _ h).2⟩)
    have hUCard : Nat.card ↥U = U.card := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    rw [hUCard,← hF]
    exact hShape.2.1
  have reaches_side {u v z a : ↥U} (q : H.Walk z a)
      (ha : (H.deleteEdges {s(u,v)}).Reachable a u ∨ (H.deleteEdges {s(u,v)}).Reachable a v) :
      (H.deleteEdges {s(u,v)}).Reachable z u ∨ (H.deleteEdges {s(u,v)}).Reachable z v := by
    induction q with
    | nil => exact ha
    | @cons a b c hab q ih =>
      by_cases h : s(a,b) = s(u,v)
      · rcases Sym2.eq_iff.mp h with h|h
        · exact Or.inl (h.1.symm ▸ SimpleGraph.Reachable.rfl)
        · exact Or.inr (h.1.symm ▸ SimpleGraph.Reachable.rfl)
      · have ha : (H.deleteEdges {s(u,v)}).Adj a b :=
          SimpleGraph.deleteEdges_adj.mpr ⟨hab,by simpa using h⟩
        exact (ih ‹_ ∨ _›).elim (fun h => Or.inl (ha.reachable.trans h)) (fun h => Or.inr (ha.reachable.trans h))
  let pick (e : Edge V) (j : Bool) : ↥U :=
    if he : e ∈ F then (if j then ⟨e.1,(hEdge e he).2.1⟩ else ⟨e.2,(hEdge e he).2.2⟩) else root
  let side (e : Edge V) (u : ↥U) : Prop :=
    ¬ (H.deleteEdges {s(pick e true,pick e false)}).Reachable root u
  let f₀ (u : ↥U) := (J ∩ F).filter (fun e => side e u)
  let f (u : V) := if hu : u ∈ U then f₀ ⟨u,hu⟩ else ∅
  have hs (u : V) : f u ∈ J.powerset := by
    apply Finset.mem_powerset.mpr
    by_cases hu : u∈U
    · rw [show f u = f₀ ⟨u,hu⟩ by simp [f,hu]]
      exact (Finset.filter_subset _ _).trans Finset.inter_subset_left
    · simp [f,hu]
  have root_zero : f i = ∅ := by
    ext a
    have h : f i = f₀ root := by simp [f,root,hi]
    rw [h]
    simp [f₀,side]
  have hv (u : V) (hu : u ∈ U) : f u = f₀ ⟨u,hu⟩ := by simp [f,hu]
  have coupled (e : Edge V) (he : e ∈ F) : stage J (f e.1) e = f e.2 := by
    obtain ⟨heE,hu,hv'⟩ := hEdge e he
    let u : ↥U := ⟨e.1,hu⟩
    let v : ↥U := ⟨e.2,hv'⟩
    have heAdj : H.Adj u v := by
      change key e.1 e.2 ∈ F
      rwa [key_order (hOrd _ heE).le]
    rw [hv _ hu,hv _ hv']
    change stage J (f₀ u) e = f₀ v
    ext a
    have distinctEdges (ha : a ∈ F) (hNe : a ≠ e) : s(u,v) ≠ s(pick a true,pick a false) := by
      have heA := (hEdge a ha).1
      have p₁ : (pick a true).val = a.1 := by simp [pick,ha]
      have p₂ : (pick a false).val = a.2 := by simp [pick,ha]
      intro hh
      rcases Sym2.eq_iff.mp hh with h | h
      · exact hNe (Prod.ext ((congrArg Subtype.val h.1).trans p₁).symm
          ((congrArg Subtype.val h.2).trans p₂).symm)
      · have h₁ := (congrArg Subtype.val h.1).trans p₂
        have h₂ := (congrArg Subtype.val h.2).trans p₁
        have ho := hOrd _ heE
        change e.1 = a.2 at h₁
        change e.2 = a.1 at h₂
        rw [h₁,h₂] at ho
        exact (hOrd _ heA).asymm ho
    have same (hne : a ≠ e) : a ∈ f₀ u ↔ a ∈ f₀ v := by
      simp only [f₀,Finset.mem_filter,Finset.mem_inter]
      refine and_congr_right fun h => ?_
      have hh : (H.deleteEdges {s(pick a true,pick a false)}).Adj u v := by
        refine SimpleGraph.deleteEdges_adj.mpr ⟨heAdj,?_⟩
        simpa using distinctEdges h.2 hne
      exact not_congr ⟨fun hu => hu.trans hh.reachable,fun hV => hV.trans hh.symm.reachable⟩
    by_cases heJ : e ∈ J
    · by_cases hae : a=e
      · subst a
        have p₁ : pick e true = u := by simp [pick,he,u]
        have p₂ : pick e false = v := by simp [pick,he,v]
        have hb := (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hTree.isAcyclic) heAdj
        have no : ¬ (H.deleteEdges {s(u,v)}).Reachable u v := hb
        have hpre := hC root u
        obtain ⟨path⟩ := hpre
        by_cases hReach : (H.deleteEdges {s(u,v)}).Reachable root u
        · have nh : ¬ (H.deleteEdges {s(u,v)}).Reachable root v :=
            fun hv => no (hReach.symm.trans hv)
          simp [stage,heJ,he,f₀,side,p₁,p₂,Finset.mem_symmDiff,hReach,nh]
        · have hReachV : (H.deleteEdges {s(u,v)}).Reachable root v := by
            exact (reaches_side (v := v) path (Or.inl .rfl)).resolve_left hReach
          simp [stage,heJ,he,f₀,side,p₁,p₂,Finset.mem_symmDiff,hReach,hReachV]
      · simp [stage,heJ,Finset.mem_symmDiff,hae,same hae]
    · by_cases hae : a=e
      · subst a
        simp [stage,heJ,f₀]
      · simpa [stage,heJ] using same hae
  let D := U.attach.image (fun u => (u.val,f u.val))
  have hD (u : V) (s : Sheet V) : (u,s) ∈ D ↔ u ∈ U ∧ s = f u := by
    constructor
    · intro h
      obtain ⟨a,_,he⟩ := Finset.mem_image.mp h
      have p : a.val = u := congrArg Prod.fst he
      have q : f a.val = s := congrArg Prod.snd he
      exact ⟨p ▸ a.property,by exact q.symm.trans (congrArg f p)⟩
    · rintro ⟨hu,rfl⟩
      exact Finset.mem_image.mpr ⟨⟨u,hu⟩,Finset.mem_attach _ _,rfl⟩
  refine ⟨D,⟨?_,(hD _ _).mpr ⟨hi,root_zero.symm⟩,?_⟩,?_⟩
  · rintro ⟨u,s⟩ hm
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,((hD _ _).mp hm).2.symm ▸ hs u⟩
  · rintro ⟨u,s⟩ hu hh
    obtain ⟨huU,he⟩ := (hD _ _).mp hu
    have huC := (Finset.mem_product.mp hh).1
    have eq : u=i := by
      by_contra hn
      exact Finset.disjoint_left.mp hc huU (Finset.mem_erase.mpr ⟨hn,huC⟩)
    subst u
    exact Prod.ext rfl (he.trans root_zero)
  · rw [cover_cost_toll E J w D U f hs hD]
    refine Finset.sum_le_sum fun e he => ?_
    by_cases h : e ∈ F
    · have hh := hEdge e h
      have ha : e ∈ attachedEdges E J U f :=
        Finset.mem_filter.mpr ⟨he,hh.2.1,hh.2.2,coupled e h⟩
      simp [h,ha]
    · by_cases ha : e ∈ attachedEdges E J U f <;> simp [h,ha]

end Cover

end PEqualNP.Outside.L_lib_2035_aux

theorem PEqualNP.Outside.L_lib_2035 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : Nat), 3 ≤ n → ∀ (G : SimpleGraph (Fin n)), G.Connected →
  let E := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)
  let degree := fun u : Fin n => (Finset.univ.filter (fun v => G.Adj u v)).card
  let L := Finset.univ.filter (fun u => degree u = 1)
  ∀ (w : Fin n × Fin n → Nat), (∀ e ∈ E, 0 < w e) →
    let internal := fun (U : Finset (Fin n)) => E.filter (fun e => e.1 ∈ U ∧ e.2 ∈ U)
    let shape := fun (U : Finset (Fin n)) (F : Finset (Fin n × Fin n)) =>
      F ⊆ internal U ∧ F.card + 1 = U.card ∧
      ∀ (A : Finset (Fin n)), A ⊆ U → A.Nonempty → A ≠ U →
        ∃ e ∈ F, (e.1 ∈ A ∧ e.2 ∉ A) ∨ (e.2 ∈ A ∧ e.1 ∉ A)
    let toll := fun (U : Finset (Fin n)) (F : Finset (Fin n × Fin n)) =>
      ∑ e ∈ E, if e ∈ F then 0 else
        w e * ((if e.1 ∈ U then 1 else 0) + (if e.2 ∈ U then 1 else 0))
    ∀ (T : SimpleGraph (Fin n)), T ≤ G → T.IsTree →
      let chords := E.filter (fun e => ¬ T.Adj e.1 e.2)
      let sheets := chords.powerset
      let step := fun (s : Finset (Fin n × Fin n)) (e : Fin n × Fin n) =>
        if e ∈ chords then (if e ∈ s then s.erase e else insert e s) else s
      ∀ (C : Finset (Fin n)), C ⊆ L →
        let cut := fun (D : Finset (Fin n × Finset (Fin n × Fin n))) =>
          ∑ e ∈ E, ∑ s ∈ sheets, if ((e.1,s) ∈ D ↔ (e.2,step s e) ∈ D) then 0 else w e
        let lift := fun i : Fin n => sInf {z : Nat | ∃ D : Finset (Fin n × Finset (Fin n × Fin n)),
          D ⊆ Finset.univ ×ˢ sheets ∧ (i,∅) ∈ D ∧
          (∀ j ∈ C, ∀ s ∈ sheets, (j,s) ∈ D → j = i ∧ s = ∅) ∧ cut D = z}
        let iso := fun i : Fin n => sInf {z : Nat | ∃ U F,
          i ∈ U ∧ Disjoint U (C.erase i) ∧ shape U F ∧ toll U F = z}
        (∀ i ∈ C, lift i = iso i) ∧
        ∃ (U : Fin n → Finset (Fin n)) (F : Fin n → Finset (Fin n × Fin n)),
          (∀ i ∈ C, i ∈ U i ∧ Disjoint (U i) (C.erase i) ∧ shape (U i) (F i) ∧
            toll (U i) (F i) = lift i) ∧
          ∀ i ∈ C, ∀ j ∈ C, i ≠ j → Disjoint (U i) (U j) := by
  intro n _ G _ E degree L w _ internal shape toll T _ hT chords sheets step C _ cut lift iso
  classical
  let J := chords
  let cost := L_lib_2035_aux.coverCost E J w
  let V := L_lib_2035_aux.coverVerts J
  let Term := L_lib_2035_aux.coverTerms J C
  let P (i : Fin n) : Fin n × Finset (Fin n × Fin n) := (i,∅)
  let erased (i : Fin n) := @Finset.erase (Fin n) (fun _ _ => Classical.propDecidable _) C i
  have hEr (i : Fin n) : (C.erase i) = erased i := by
    ext x
    simp only [erased,Finset.mem_erase]
  have mE (e : Fin n × Fin n) : e ∈ E ↔ e.1 < e.2 ∧ G.Adj e.1 e.2 := by
    simp only [E,Finset.mem_filter,Finset.mem_univ,true_and]
  have ord (e : Fin n × Fin n) (he : e ∈ E) := ((mE e).mp he).1
  have tree (e : Fin n × Fin n) (he : e ∈ E) (hj : e ∉ J) : T.Adj e.1 e.2 := by
    by_contra nh
    apply hj
    simpa only [J,chords,Finset.mem_filter] using And.intro he nh
  have hs (s : Finset (Fin n × Fin n)) (e : Fin n × Fin n) :
      step s e = L_lib_2035_aux.stage J s e := by
    dsimp only [step, L_lib_2035_aux.stage]
    by_cases h : e ∈ chords
    · simp only [h,show e ∈ J from h,ite_true]
      ext a
      simp only [Finset.mem_symmDiff,Finset.mem_singleton]
      by_cases he : e ∈ s <;> by_cases ha : a = e
      · subst a
        simp [he]
      · simp [he,ha,Ne.symm ha]
      · subst a
        simp [he]
      · simp [he,ha,Ne.symm ha]
    · simp [h,show e ∉ J from h]
  have hc (D : Finset (Fin n × Finset (Fin n × Fin n))) : cut D = cost D := by
    dsimp only [cost,cut,L_lib_2035_aux.coverCost,L_lib_2035_aux.Cut]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun s _ => ?_
    rw [hs,L_lib_2035_aux.liftEnds,L_lib_2035_aux.crossing]
    by_cases h₁ : (e.1,s) ∈ D <;>
      by_cases h₂ : (e.2,L_lib_2035_aux.stage J s e) ∈ D <;> simp [h₁,h₂]
  have allowed (i : Fin n) (D : Finset (Fin n × Finset (Fin n × Fin n))) :
      L_lib_2035_aux.Allowed V Term (P i) D ↔
        D ⊆ Finset.univ ×ˢ sheets ∧ (i,∅) ∈ D ∧
          ∀ j ∈ C, ∀ s ∈ sheets, (j,s) ∈ D → j = i ∧ s = ∅ := by
    constructor
    · rintro ⟨h₁,h₂,h₃⟩
      refine ⟨h₁,h₂,fun j hj s hs hd => ?_⟩
      have he := h₃ (j,s) hd (Finset.mem_product.mpr ⟨hj,hs⟩)
      exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
    · rintro ⟨h₁,h₂,h₃⟩
      refine ⟨h₁,h₂,?_⟩
      rintro ⟨j,s⟩ hD hT
      obtain ⟨hj,hs⟩ := Finset.mem_product.mp hT
      obtain ⟨e₁,e₂⟩ := h₃ j hj s hs hD
      exact Prod.ext e₁ e₂
  have sh (U : Finset (Fin n)) (F : Finset (Fin n × Fin n)) :
      shape U F ↔ L_lib_2035_aux.Shape E U F := by
    have he : internal U = E.filter (fun e => e.1 ∈ U ∧ e.2 ∈ U) := by
      ext e
      simp only [internal,Finset.mem_filter]
    simp only [shape,L_lib_2035_aux.Shape,he]
  have htoll (U : Finset (Fin n)) (F : Finset (Fin n × Fin n)) :
      toll U F = L_lib_2035_aux.Toll E w U F := by
    apply Finset.sum_congr rfl
    intro e _
    by_cases h₁ : e ∈ F <;> by_cases h₂ : e.1 ∈ U <;> by_cases h₃ : e.2 ∈ U <;> simp [h₁,h₂,h₃]
  have best (i : Fin n) : ∃ D, L_lib_2035_aux.Best V Term (P i) cost D := by
    apply L_lib_2035_aux.best_exists V Term (P i)
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  choose D hD using best
  have eqLift (i : Fin n) : lift i = cost (D i) := by
    apply le_antisymm
    · have h := (allowed i (D i)).mp (hD i).1
      apply Nat.sInf_le
      exact ⟨D i,h.1,h.2.1,h.2.2,hc _⟩
    · have hn : {z : ℕ | ∃ D : Finset (Fin n × Finset (Fin n × Fin n)),
        D ⊆ Finset.univ ×ˢ sheets ∧ (i,∅) ∈ D ∧
          (∀ j ∈ C, ∀ s ∈ sheets, (j,s) ∈ D → j=i ∧ s=∅) ∧ cut D=z}.Nonempty := by
        have h := (allowed i (D i)).mp (hD i).1
        exact ⟨cut (D i),D i,h.1,h.2.1,h.2.2,rfl⟩
      obtain ⟨A,ha,hb,hc',he⟩ := Nat.sInf_mem hn
      have h := ((hD i).2 A ((allowed i A).mpr ⟨ha,hb,hc'⟩)).1
      rw [← hc A,he] at h
      exact h
  let U (i : Fin n) := (D i).image Prod.fst
  have each (i : ↥C) := L_lib_2035_aux.project_best T hT E J w C ord tree i.val i.property (D i.val) (hD i.val)
  choose FF hF using each
  let F (i : Fin n) := if hi : i ∈ C then FF ⟨i,hi⟩ else ∅
  have cert {i : Fin n} (hi : i ∈ C) :
      i ∈ U i ∧ Disjoint (U i) (erased i) ∧ shape (U i) (F i) ∧ toll (U i) (F i) = lift i := by
    have h := hF ⟨i,hi⟩
    simp only [U,F,dite_eq_left hi] at *
    exact ⟨h.1, (hEr i) ▸ h.2.1, (sh _ _).mpr h.2.2.1,
      (htoll _ _).trans (h.2.2.2.trans (eqLift i).symm)⟩
  refine ⟨?_,U,F,fun i hi => cert hi,?_⟩
  · intro i hi
    have h := cert hi
    have hn : {z : ℕ | ∃ U F, i ∈ U ∧ Disjoint U (erased i) ∧ shape U F ∧ toll U F = z}.Nonempty :=
      ⟨lift i,U i,F i,h⟩
    apply le_antisymm
    · obtain ⟨A,B,ha,hb,hC,hE⟩ := Nat.sInf_mem hn
      obtain ⟨Q,hQ,hcQ⟩ := L_lib_2035_aux.lift_shape E J w C ord ha
        ((hEr i).symm ▸ hb) ((sh _ _).mp hC)
      have h₀ := ((hD i).2 Q hQ).1
      have hcost : L_lib_2035_aux.Toll E w A B = iso i := (htoll _ _).symm.trans hE
      exact (eqLift i).le.trans (h₀.trans (hcQ.trans hcost.le))
    · exact Nat.sInf_le ⟨U i,F i,h⟩
  · intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨⟨x,s⟩,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨⟨y,t⟩,hy,h⟩ := Finset.mem_image.mp hb
    change y=x at h
    subst y
    exact hne (L_lib_2035_aux.projections_ne hi hj w (hD i) (hD j) hx hy).1
