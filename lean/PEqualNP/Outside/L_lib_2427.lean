import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2427_aux

noncomputable section

open Equiv

variable {α β J G : Type}

def Respects (q : J → α → G) (w : J → Perm α) : Prop :=
  ∀ j x, q j (w j x) = q j x

def Step (w : J → Perm α) (x y : α) : Prop :=
  ∃ j, w j x = y ∨ w j y = x

abbrev Reach (w : J → Perm α) := Relation.ReflTransGen (Step w)

def TransitiveTuple (w : J → Perm α) : Prop := ∀ x y, Reach w x y

abbrev All (q : J → α → G) := {w : J → Perm α // Respects q w}

abbrev Conn (q : J → α → G) :=
  {w : J → Perm α // Respects q w ∧ TransitiveTuple w}

theorem stepSymm {w : J → Perm α} {x y} : Step w x y → Step w y x := by
  rintro ⟨j, hj⟩
  exact ⟨j, hj.symm⟩

theorem reachSymm {w : J → Perm α} {x y} (h : Reach w x y) : Reach w y x := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact (Relation.ReflTransGen.single (stepSymm hs)).trans ih

theorem reachPreserves (w : J → Perm α) (o : α) (j : J) (x : α) :
    Reach w o (w j x) ↔ Reach w o x :=
  ⟨fun h => h.tail ⟨j, Or.inr rfl⟩, fun h => h.tail ⟨j, Or.inl rfl⟩⟩

def restrict (w : J → Perm α) (s : Set α)
    (hs : ∀ j x, w j x ∈ s ↔ x ∈ s) (j : J) : Perm s :=
  (w j).subtypePerm (hs j)

theorem restrictStep {w : J → Perm α} {s : Set α}
    (hs : ∀ j x, w j x ∈ s ↔ x ∈ s) (x y : s) :
    Step (restrict w s hs) x y ↔ Step w x.val y.val := by
  simp only [Step, restrict, Subtype.ext_iff, Equiv.Perm.subtypePerm_apply]

theorem restrictReach {w : J → Perm α} {s : Set α}
    (hs : ∀ j x, w j x ∈ s ↔ x ∈ s) (x : s) {y : α}
    (h : Reach w x.val y) (hy : y ∈ s) :
    Reach (restrict w s hs) x (⟨y, hy⟩ : s) := by
  induction h with
  | refl => exact .refl
  | @tail y z _ he ih =>
    have hy' : y ∈ s := by
      obtain ⟨j, h | h⟩ := he
      · exact (hs j y).mp (h ▸ hy)
      · exact h ▸ (hs j z).mpr hy
    exact (ih hy').tail ((restrictStep hs ⟨y, hy'⟩ ⟨z, hy⟩).mpr he)

def gluePerm (s : Set α) (p : Perm s) (q : Perm (sᶜ : Set α)) : Perm α := by
  classical
  exact (Equiv.Set.sumCompl s).permCongr (Equiv.sumCongr p q)

theorem gluePerm_mem (s : Set α) (p : Perm s) (q : Perm (sᶜ : Set α)) (x : s) :
    gluePerm s p q x.val = (p x).val := by
  classical
  simp [gluePerm, Equiv.permCongr_apply]

theorem gluePerm_notMem (s : Set α) (p : Perm s) (q : Perm (sᶜ : Set α))
    (x : (sᶜ : Set α)) : gluePerm s p q x.val = (q x).val := by
  classical
  simp [gluePerm, Equiv.permCongr_apply]

theorem gluePreserves (s : Set α) (p : Perm s) (q : Perm (sᶜ : Set α)) (x : α) :
    gluePerm s p q x ∈ s ↔ x ∈ s := by
  by_cases hx : x ∈ s
  · rw [gluePerm_mem s p q ⟨x, hx⟩]
    exact iff_of_true (p ⟨x, hx⟩).2 hx
  · rw [gluePerm_notMem s p q ⟨x, hx⟩]
    exact iff_of_false (q ⟨x, hx⟩).2 hx

def orbitEquiv (q : J → α → G) (o : α) :
    All q ≃ Σ s : {s : Set α // o ∈ s},
      Conn (fun j (x : s.val) => q j x.val) ×
      All (fun j (x : (s.valᶜ : Set α)) => q j x.val) where
  toFun a := by
    let s : Set α := {x | Reach a.val o x}
    have hs : ∀ j x, a.val j x ∈ s ↔ x ∈ s := reachPreserves a.val o
    have ht : ∀ j x, a.val j x ∈ sᶜ ↔ x ∈ sᶜ := fun j x => not_congr (hs j x)
    refine ⟨⟨s, .refl⟩, ⟨⟨restrict a.val s hs, ?_, ?_⟩, ⟨restrict a.val sᶜ ht, ?_⟩⟩⟩
    · exact fun j x => a.property j x.val
    · intro x y
      exact restrictReach hs x ((reachSymm x.property).trans y.property) y.property
    · exact fun j x => a.property j x.val
  invFun a := by
    obtain ⟨⟨s, _⟩, p, t⟩ := a
    refine ⟨fun j => gluePerm s (p.val j) (t.val j), ?_⟩
    intro j x
    by_cases hx : x ∈ s
    · rw [gluePerm_mem s (p.val j) (t.val j) ⟨x, hx⟩]
      exact p.property.1 j ⟨x, hx⟩
    · rw [gluePerm_notMem s (p.val j) (t.val j) ⟨x, hx⟩]
      exact t.property j ⟨x, hx⟩
  left_inv a := by
    apply Subtype.ext
    funext j
    apply Equiv.ext
    intro x
    dsimp only
    by_cases hx : Reach a.val o x
    · exact gluePerm_mem {y | Reach a.val o y} _ _ ⟨x, hx⟩
    · exact gluePerm_notMem {y | Reach a.val o y} _ _ ⟨x, hx⟩
  right_inv a := by
    obtain ⟨⟨s, ho⟩, p, t⟩ := a
    let w : J → Perm α := fun j => gluePerm s (p.val j) (t.val j)
    have hw : ∀ j x, w j x ∈ s ↔ x ∈ s := fun j => gluePreserves s (p.val j) (t.val j)
    have hs : {x | Reach w o x} = s := by
      ext x
      constructor
      · intro h
        change Reach w o x at h
        induction h with
        | refl => exact ho
        | @tail y z _ he ih =>
          obtain ⟨j, h | h⟩ := he
          · exact h ▸ (hw j y).mpr ih
          · exact (hw j z).mp (h ▸ ih)
      · intro hx
        change Reach w o x
        refine Relation.ReflTransGen.lift (fun y : s => y.val) ?_ ⟨o, ho⟩ ⟨x, hx⟩
          (p.property.2 ⟨o, ho⟩ ⟨x, hx⟩)
        rintro y z ⟨j, h | h⟩
        · exact ⟨j, Or.inl ((gluePerm_mem s _ _ y).trans (congrArg Subtype.val h))⟩
        · exact ⟨j, Or.inr ((gluePerm_mem s _ _ z).trans (congrArg Subtype.val h))⟩
    dsimp only
    apply Sigma.ext (Subtype.ext hs)
    have key : ∀ (s' : Set α) (ho' : o ∈ s') (h : s' = s)
        (hw' : ∀ j x, w j x ∈ s' ↔ x ∈ s') (hwt' : ∀ j x, w j x ∈ s'ᶜ ↔ x ∈ s'ᶜ)
        (L : Conn (fun j (x : s') => q j x.val))
        (R : All (fun j (x : (s'ᶜ : Set α)) => q j x.val)),
        L.val = restrict w s' hw' → R.val = restrict w s'ᶜ hwt' → HEq (L, R) (p, t) := by
      intro s' _ h hw' hwt' L R hL hR
      subst s'
      apply heq_of_eq
      apply Prod.ext
      · apply Subtype.ext
        rw [hL]
        funext j
        apply Equiv.ext
        intro x
        apply Subtype.ext
        exact gluePerm_mem s _ _ x
      · apply Subtype.ext
        rw [hR]
        funext j
        apply Equiv.ext
        intro x
        apply Subtype.ext
        exact gluePerm_notMem s _ _ x
    exact key _ Relation.ReflTransGen.refl hs (reachPreserves w o)
      (fun j x => not_congr (reachPreserves w o j x)) _ _ rfl rfl

def fiberPerms (f : α → G) :
    {p : Perm α // ∀ x, f (p x) = f x} ≃
      (∀ g : G, Perm {x // f x = g}) where
  toFun p g := p.val.subtypePerm (fun x => by rw [p.property x])
  invFun v := ⟨(Equiv.sigmaFiberEquiv f).permCongr (Equiv.sigmaCongrRight v), by
    intro x
    exact (v (f x) ⟨x, rfl⟩).property⟩
  left_inv p := by
    apply Subtype.ext
    exact Equiv.ext fun x => rfl
  right_inv v := by
    funext g
    apply Equiv.ext
    intro x
    apply Subtype.ext
    obtain ⟨x, hx⟩ := x
    subst g
    rfl

theorem cardPerm [Finite α] :
    Nat.card (Perm α) = (Nat.card α).factorial := by
  classical
  let := Fintype.ofFinite α
  simp [Nat.card_eq_fintype_card, Fintype.card_perm]

theorem cardAll [Fintype J] [Fintype G] [Finite α] (q : J → α → G) :
    Nat.card (All q) = ∏ j : J, ∏ g : G, (Nat.card {x : α // q j x = g}).factorial := by
  change Nat.card {w : J → Perm α // ∀ j x, q j (w j x) = q j x} = _
  rw [Nat.card_congr (@Equiv.subtypePiEquivPi J (fun _ => Perm α)
    (fun j p => ∀ x, q j (p x) = q j x)), Nat.card_pi]
  apply Finset.prod_congr rfl
  intro j _
  rw [Nat.card_congr (fiberPerms (q j)), Nat.card_pi]
  simp_rw [cardPerm]

def relabelAll (e : α ≃ β) (q : J → α → G) :
    All q ≃ All (fun j y => q j (e.symm y)) where
  toFun a := ⟨fun j => e.permCongr (a.val j), fun j y => by
    simpa [Equiv.permCongr_apply] using a.property j (e.symm y)⟩
  invFun b := ⟨fun j => e.symm.permCongr (b.val j), fun j x => by
    simpa [Equiv.permCongr_apply] using b.property j (e x)⟩
  left_inv a := by
    apply Subtype.ext
    funext j
    ext x
    simp [Equiv.permCongr_apply]
  right_inv b := by
    apply Subtype.ext
    funext j
    ext x
    simp [Equiv.permCongr_apply]

theorem relabelReach (e : α ≃ β) (w : J → Perm α) {x y : α} :
    Reach (fun j => e.permCongr (w j)) (e x) (e y) ↔ Reach w x y := by
  constructor
  · intro h
    have hh := Relation.ReflTransGen.lift e.symm
      (fun a b (c : Step (fun j => e.permCongr (w j)) a b) => show Step w (e.symm a) (e.symm b) by
        obtain ⟨j, c | c⟩ := c
        · exact ⟨j, Or.inl (by simpa [Equiv.permCongr_apply] using congrArg e.symm c)⟩
        · exact ⟨j, Or.inr (by simpa [Equiv.permCongr_apply] using congrArg e.symm c)⟩) _ _ h
    simpa [Function.onFun] using hh
  · intro h
    refine Relation.ReflTransGen.lift e ?_ _ _ h
    rintro a b ⟨j, h | h⟩
    · exact ⟨j, Or.inl (by simp [Equiv.permCongr_apply, h])⟩
    · exact ⟨j, Or.inr (by simp [Equiv.permCongr_apply, h])⟩

def relabelConn (e : α ≃ β) (q : J → α → G) :
    Conn q ≃ Conn (fun j y => q j (e.symm y)) where
  toFun a := by
    refine ⟨(relabelAll e q ⟨a.val, a.property.1⟩).val,
      (relabelAll e q ⟨a.val, a.property.1⟩).property, ?_⟩
    intro x y
    change Reach (fun j => e.permCongr (a.val j)) x y
    simpa using (relabelReach e a.val).mpr (a.property.2 (e.symm x) (e.symm y))
  invFun b := by
    refine ⟨((relabelAll e q).symm ⟨b.val, b.property.1⟩).val,
      ((relabelAll e q).symm ⟨b.val, b.property.1⟩).property, ?_⟩
    intro x y
    change Reach (fun j => e.symm.permCongr (b.val j)) x y
    simpa using (relabelReach e.symm b.val).mpr (b.property.2 (e x) (e y))
  left_inv a := by
    have h := (relabelAll e q).left_inv ⟨a.val, a.property.1⟩
    exact Subtype.ext (congrArg (fun x : All q => x.val) h)
  right_inv b := by
    have h := (relabelAll e q).right_inv ⟨b.val, b.property.1⟩
    exact Subtype.ext (congrArg (fun x : All _ => x.val) h)

abbrev Sheet {d : ℕ} (v : Fin d → ℕ) := (i : Fin d) × Fin (v i)

abbrev labels {d h u : ℕ} (part : Fin h → Fin d → Fin u) (v : Fin d → ℕ) :
    Fin h → Sheet v → Fin u := fun j x => part j x.1

def total {d h u : ℕ} (part : Fin h → Fin d → Fin u) (v : Fin d → ℕ) : ℕ :=
  ∏ j : Fin h, ∏ g : Fin u, Nat.factorial (∑ i : Fin d, if part j i = g then v i else 0)

theorem cardLabel {d h u : ℕ} (part : Fin h → Fin d → Fin u) (v : Fin d → ℕ)
    (j : Fin h) (g : Fin u) :
    Nat.card {x : Sheet v // part j x.1 = g} =
      ∑ i : Fin d, if part j i = g then v i else 0 := by
  let e : {x : Sheet v // part j x.1 = g} ≃ (i : Fin d) × {a : Fin (v i) // part j i = g} :=
    ⟨fun x => ⟨x.val.1, x.val.2, x.property⟩, fun x => ⟨⟨x.1, x.2.val⟩, x.2.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : part j i = g
  · simpa only [hi, ite_true, Nat.card_fin] using
      Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ : Fin (v i) => hi))
  · let _ : IsEmpty {a : Fin (v i) // part j i = g} := ⟨fun x => hi x.property⟩
    simp [hi]

theorem cardTotal {d h u : ℕ} (part : Fin h → Fin d → Fin u) (v : Fin d → ℕ) :
    Nat.card (All (labels part v)) = total part v := by
  rw [cardAll, total]
  simp_rw [labels, cardLabel]

theorem cardConn {d h u : ℕ} (part : Fin h → Fin d → Fin u) (v : Fin d → ℕ)
    (dc : ∀ q : Prop, Decidable q) :
    Nat.card (Conn (labels part v)) =
      (@Finset.filter (Fin h → Perm (Sheet v))
        (fun w => (∀ j x, part j (w j x).1 = part j x.1) ∧
          ∀ x y, Relation.ReflTransGen (fun s t => ∃ j, w j s = t ∨ w j t = s) x y)
        (fun _ => dc _) Finset.univ).card := by
  apply Nat.subtype_card
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact fun _ => Iff.rfl

def slice {d : ℕ} {n : Fin d → ℕ} (s : Set (Sheet n)) (i : Fin d) : Set (Fin (n i)) :=
  {x | Sigma.mk i x ∈ s}

def sliceEquiv {d : ℕ} {n : Fin d → ℕ} (s : Set (Sheet n)) :
    ((i : Fin d) × slice s i) ≃ s :=
  ⟨fun x => ⟨⟨x.1, x.2.val⟩, x.2.property⟩, fun x => ⟨x.val.1, x.val.2, x.property⟩,
    fun _ => rfl, fun _ => rfl⟩

def packSlices {d : ℕ} {n : Fin d → ℕ} (s : Set (Sheet n))
    (v : Fin d → ℕ) (hv : ∀ i, (slice s i).ncard = v i) : Sheet v ≃ s := by
  classical
  exact (Equiv.sigmaCongrRight (fun i => ((Fintype.equivOfCardEq (by
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, hv i, Fintype.card_fin] :
      Fintype.card (slice s i) = Fintype.card (Fin (v i))))).symm)).trans (sliceEquiv s)

theorem cardConnSlice {d h u : ℕ} {n : Fin d → ℕ} (part : Fin h → Fin d → Fin u)
    (s : Set (Sheet n)) (v : Fin d → ℕ) (hv : ∀ i, (slice s i).ncard = v i) :
    Nat.card (Conn (fun j (x : s) => part j x.val.1)) = Nat.card (Conn (labels part v)) := by
  symm
  exact Nat.card_congr (relabelConn (packSlices s v hv) (labels part v))

theorem cardTotalSlice {d h u : ℕ} {n : Fin d → ℕ} (part : Fin h → Fin d → Fin u)
    (s : Set (Sheet n)) (v : Fin d → ℕ) (hv : ∀ i, (slice s i).ncard = v i) :
    Nat.card (All (fun j (x : s) => part j x.val.1)) = total part v := by
  rw [← cardTotal]
  exact (Nat.card_congr (relabelAll (packSlices s v hv) (labels part v))).symm

abbrev Sizes {d : ℕ} (n : Fin d → ℕ) := (i : Fin d) → Fin (n i + 1)

def sizes {d : ℕ} {n : Fin d → ℕ} (s : Set (Sheet n)) : Sizes n :=
  fun i => ⟨(slice s i).ncard, Nat.lt_succ_of_le (by simpa using Set.ncard_le_card (slice s i))⟩

theorem complSlice {d : ℕ} {n : Fin d → ℕ} (s : Set (Sheet n)) (i : Fin d) :
    (slice sᶜ i).ncard = n i - (sizes s i).val := by
  change ((slice s i)ᶜ).ncard = n i - (slice s i).ncard
  rw [Set.ncard_compl, Nat.card_fin]

theorem countWithRequired [Fintype α] (t : Set α) (k : ℕ) (ht : t.ncard ≤ k) :
    Nat.card {s : Set α // s.ncard = k ∧ t ⊆ s} =
      Nat.choose (Fintype.card α - t.ncard) (k - t.ncard) := by
  classical
  let t' := t.toFinite.toFinset
  have hc : t'.card = t.ncard := (Set.ncard_eq_toFinset_card t).symm
  let e : {s : Set α // s.ncard = k ∧ t ⊆ s} ≃ ↥(t'ᶜ.powersetCard (k - t'.card)) := {
    toFun s := ⟨(s.val \ t).toFinite.toFinset, by
      apply Finset.mem_powersetCard.mpr
      constructor
      · intro a ha
        have haa : a ∈ s.val \ t := (s.val \ t).toFinite.mem_toFinset.mp ha
        simpa [t'] using (show a ∉ t from haa.2)
      · rw [← Set.ncard_eq_toFinset_card, Set.ncard_sdiff s.property.2, s.property.1, hc]⟩
    invFun a := ⟨(a.val : Set α) ∪ t, by
      obtain ⟨ha, hk⟩ := Finset.mem_powersetCard.mp a.property
      constructor
      · rw [Set.ncard_union_eq, Set.ncard_coe_finset, hk, hc, Nat.sub_add_cancel ht]
        exact Set.disjoint_left.mpr (fun x hx hxt => by simpa [t', hxt] using ha hx)
      · exact Set.subset_union_right⟩
    left_inv s := by
      apply Subtype.ext
      change ((s.val \ t).toFinite.toFinset : Set α) ∪ t = s.val
      rw [Set.Finite.coe_toFinset, Set.sdiff_union_of_subset s.property.2]
    right_inv a := by
      apply Subtype.ext
      have ha := (Finset.mem_powersetCard.mp a.property).1
      ext x
      have hdis : x ∈ a.val → x ∉ t := fun hx => by simpa [t'] using ha hx
      simp only [Set.Finite.mem_toFinset, Set.mem_sdiff, Set.mem_union, Finset.mem_coe]
      tauto
  }
  rw [Nat.card_congr e, Nat.card_eq_finsetCard, Finset.card_powersetCard, Finset.card_compl, hc]

def required {d : ℕ} {n : Fin d → ℕ} (o : Sheet n) (i : Fin d) : Set (Fin (n i)) :=
  {x | Sigma.mk i x = o}

theorem requiredCard {d : ℕ} {n : Fin d → ℕ} (o : Sheet n) (i : Fin d) :
    (required o i).ncard = if i = o.1 then 1 else 0 := by
  obtain ⟨j, a⟩ := o
  change (required (⟨j, a⟩ : Sheet n) i).ncard = (if i = j then 1 else 0)
  by_cases hij : i = j
  · subst j
    have hr : required (⟨i, a⟩ : Sheet n) i = {a} := by
      ext x
      change (⟨i, x⟩ : Sheet n) = ⟨i, a⟩ ↔ x = a
      simp
    simp [hr]
  · have hr : required (⟨j, a⟩ : Sheet n) i = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hij (congrArg Sigma.fst hx)
    simp [hr, hij]

abbrev RootSets {d : ℕ} {n : Fin d → ℕ} (o : Sheet n) := {s : Set (Sheet n) // o ∈ s}

abbrev SizeFiber {d : ℕ} {n : Fin d → ℕ} (o : Sheet n) (k : Sizes n) :=
  {s : RootSets o // sizes s.val = k}

def selectionEquiv {d : ℕ} {n : Fin d → ℕ} (o : Sheet n) (k : Sizes n) :
    SizeFiber o k ≃
      ∀ i : Fin d, {a : Set (Fin (n i)) // a.ncard = (k i).val ∧ required o i ⊆ a} where
  toFun s i := ⟨slice s.val.val i, congrArg (fun f : Sizes n => (f i).val) s.property,
    fun _ hx => show _ from (hx.symm ▸ s.val.property)⟩
  invFun a := by
    let s : Set (Sheet n) := {x | x.2 ∈ (a x.1).val}
    have ho : o ∈ s := (a o.1).property.2 (show Sigma.mk o.1 o.2 = o by rfl)
    refine ⟨⟨s, ho⟩, ?_⟩
    funext i
    apply Fin.ext
    exact (a i).property.1
  left_inv s := by
    apply Subtype.ext
    apply Subtype.ext
    ext x
    cases x
    exact Iff.rfl
  right_inv a := by
    funext i
    apply Subtype.ext
    rfl

theorem cardSelections {d : ℕ} {n : Fin d → ℕ} (o : Sheet n) (k : Sizes n) :
    Nat.card (SizeFiber o k) = if 0 < (k o.1).val then
      ∏ i : Fin d, Nat.choose (n i - (if i = o.1 then 1 else 0))
        ((k i).val - (if i = o.1 then 1 else 0)) else 0 := by
  rw [Nat.card_congr (selectionEquiv o k)]
  split_ifs with hk
  · rw [Nat.card_pi]
    apply Finset.prod_congr rfl
    intro i _
    have hi : (required o i).ncard ≤ (k i).val := by
      rw [requiredCard]
      by_cases h : i = o.1
      · subst i
        simpa only [ite_true, eq_self] using Nat.succ_le_of_lt hk
      · simp [h]
    rw [countWithRequired _ _ hi, requiredCard, Fintype.card_fin]
  · let _ : IsEmpty (∀ i : Fin d,
        {a : Set (Fin (n i)) // a.ncard = (k i).val ∧ required o i ⊆ a}) :=
      ⟨fun f => hk (by
        have hm : o.2 ∈ (f o.1).val :=
          (f o.1).property.2 (show o.2 ∈ required o o.1 from rfl)
        exact (f o.1).property.1 ▸ (Set.ncard_pos (Set.toFinite _)).mpr ⟨o.2, hm⟩)⟩
    exact Nat.card_of_isEmpty

theorem groupSum [Fintype α] [Fintype β] (f : α → β) (g : β → ℕ) :
    ∑ x, g (f x) = ∑ y, Nat.card {x // f x = y} * g y := by
  classical
  simpa [Nat.card_eq_fintype_card] using (Fintype.sum_fiberwise' f g).symm

theorem recurrence {d h u : ℕ} (part : Fin h → Fin d → Fin u)
    (n : Fin d → ℕ) (o : Sheet n) :
    total part n = ∑ k : Sizes n, if 0 < (k o.1).val then
      (∏ i : Fin d, Nat.choose (n i - (if i = o.1 then 1 else 0))
        ((k i).val - (if i = o.1 then 1 else 0))) *
      Nat.card (Conn (labels part (fun i => (k i).val))) *
        total part (fun i => n i - (k i).val)
    else 0 := by
  classical
  let := Fintype.ofFinite (RootSets o)
  let outcome (k : Sizes n) :=
    Nat.card (Conn (labels part (fun i => (k i).val))) * total part (fun i => n i - (k i).val)
  rw [← cardTotal, Nat.card_congr (orbitEquiv (labels part n) o), Nat.card_sigma]
  calc
    _ = ∑ s : RootSets o, outcome (sizes s.val) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [Nat.card_prod, cardConnSlice part _ _ (fun _ => rfl),
        cardTotalSlice part _ _ (complSlice s.val)]
      rfl
    _ = ∑ k : Sizes n, Nat.card (SizeFiber o k) * outcome k :=
      groupSum (fun s : RootSets o => sizes s.val) outcome
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [cardSelections]
      split_ifs <;> simp [outcome, Nat.mul_assoc]

end

end PEqualNP.Outside.L_lib_2427_aux

theorem PEqualNP.Outside.L_lib_2427 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (d h u : Nat) (part : Fin h → Fin d → Fin u),
  let total := fun (v : Fin d → Nat) =>
    ∏ j : Fin h, ∏ g : Fin u, Nat.factorial (∑ i : Fin d, if part j i = g then v i else 0)
  let connected := fun (v : Fin d → Nat) =>
    let S := (i : Fin d) × Fin (v i)
    (Finset.univ.filter (fun w : Fin h → Equiv.Perm S =>
      (∀ j x, part j (w j x).1 = part j x.1) ∧
      ∀ x y, Relation.ReflTransGen (fun s t => ∃ j, w j s = t ∨ w j t = s) x y)).card
  ∀ (n : Fin d → Nat) (root : Fin d), 0 < n root →
    total n = ∑ k : ((i : Fin d) → Fin (n i + 1)),
      if 0 < (k root).val then
        (∏ i : Fin d, Nat.choose (n i - (if i = root then 1 else 0))
          ((k i).val - (if i = root then 1 else 0))) *
        connected (fun i => (k i).val) * total (fun i => n i - (k i).val)
      else 0 := by
  dsimp only
  intro d h u part n root hr
  have hh := L_lib_2427_aux.recurrence part n (⟨root, ⟨0, hr⟩⟩ : L_lib_2427_aux.Sheet n)
  simp only [L_lib_2427_aux.cardConn _ _ Classical.propDecidable, L_lib_2427_aux.total] at hh
  convert hh using 1 <;> congr!
