import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_33669.Padding

variable {V D : Type} [DecidableEq V]

def leftover (p : V → V) := {x : V // p x = x}

def extend (p : V → V) (b : leftover p ≃ D) : V ⊕ D → V ⊕ D
  | .inl x => if h : p x = x then .inr (b ⟨x,h⟩) else .inl (p x)
  | .inr d => .inl (b.symm d).1

theorem extendInv {p : V → V} (inv : Function.Involutive p) (b : leftover p ≃ D) :
    Function.Involutive (extend p b) := by
  rintro (x | d)
  · by_cases h : p x = x
    · simp [extend,h]
      exact congrArg (fun z : leftover p => z.val) (b.symm_apply_apply ⟨x,h⟩)
    · have hh : p (p x) ≠ p x := fun eq => h (inv.injective eq)
      simp [extend,h,hh,Ne.symm h,inv x]
  · simp only [extend]
    rw [dif_pos (b.symm d).property]
    exact congrArg Sum.inr (b.apply_symm_apply d)

def augmented (A : V → V → Prop) : V ⊕ D → V ⊕ D → Prop
  | .inl x,.inl y => x ≠ y ∧ A x y
  | .inr _,.inr _ => False
  | _,_ => True

theorem extendLegal {p : V → V} (A : V → V → Prop)
    (h : ∀ x, p x ≠ x → A x (p x)) (b : leftover p ≃ D) :
    ∀ u, augmented A u (extend p b u) := by
  rintro (x | d)
  · by_cases eq : p x = x
    · simp [extend,eq,augmented]
    · simpa [extend,eq,augmented] using And.intro (Ne.symm eq) (h x eq)
  · trivial

def project (q : V ⊕ D → V ⊕ D) (x : V) : V :=
  match q (.inl x) with
  | .inl y => y
  | .inr _ => x

theorem roundTrip (p : V → V) (b : leftover p ≃ D) : project (extend p b) = p := by
  funext x
  by_cases h : p x = x <;> simp [project,extend,h]

theorem projectInv {q : V ⊕ D → V ⊕ D} (inv : Function.Involutive q) :
    Function.Involutive (project q) := by
  intro x
  cases eq : q (.inl x) with
  | inl y =>
    have back : q (.inl y) = .inl x := eq ▸ inv (.inl x)
    simp [project,eq,back]
  | inr d => simp [project,eq]

theorem projectLegal {q : V ⊕ D → V ⊕ D} {A : V → V → Prop}
    (h : ∀ u, augmented A u (q u)) : ∀ x, project q x ≠ x → A x (project q x) := by
  intro x hx
  have hh := h (.inl x)
  cases eq : q (.inl x) with
  | inl y =>
    rw [eq] at hh
    simpa [project,eq] using hh.2
  | inr d => exact False.elim (hx (by simp [project,eq]))

theorem fix_iff {q : V ⊕ D → V ⊕ D} {A : V → V → Prop}
    (h : ∀ u, augmented A u (q u)) (x : V) :
    project q x = x ↔ ∃ d, q (.inl x) = .inr d := by
  have hh := h (.inl x)
  cases eq : q (.inl x) with
  | inl y =>
    rw [eq] at hh
    simp [project,eq,Ne.symm hh.1]
  | inr d => simp [project,eq]

noncomputable def dummyEquiv {q : V ⊕ D → V ⊕ D} {A : V → V → Prop}
    (inv : Function.Involutive q) (h : ∀ u, augmented A u (q u)) :
    leftover (project q) ≃ D := by
  classical
  let f : leftover (project q) → D := fun x => Classical.choose ((fix_iff h x.val).1 x.property)
  have eqf (x : leftover (project q)) : q (.inl x.val) = .inr (f x) :=
    Classical.choose_spec ((fix_iff h x.val).1 x.property)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y hxy
    apply Subtype.ext
    apply Sum.inl.inj
    apply inv.injective
    rw [eqf,eqf,hxy]
  · intro d
    have hd := h (.inr d)
    cases eq : q (.inr d) with
    | inr d' =>
      rw [eq] at hd
      exact False.elim hd
    | inl x =>
      have back : q (.inl x) = .inr d := by simpa only [eq] using inv (.inr d)
      let v : leftover (project q) := ⟨x,(fix_iff h x).2 ⟨d,back⟩⟩
      refine ⟨v,@Sum.inr.inj V D (f v) d ?_⟩
      exact (eqf v).symm.trans back

theorem realizeScore (A : V → V → Prop) (value : (V → V) → Int) (v : Int) :
    (∃ p : V → V, Function.Involutive p ∧ (∀ x, p x ≠ x → A x (p x)) ∧
      Nonempty (leftover p ≃ D) ∧ value p = v) ↔
    (∃ q : V ⊕ D → V ⊕ D, Function.Involutive q ∧
      (∀ u, augmented A u (q u)) ∧ value (project q) = v) := by
  constructor
  · rintro ⟨p,hi,hp,⟨b⟩,hv⟩
    exact ⟨extend p b,extendInv hi b,extendLegal A hp b,by simpa only [roundTrip] using hv⟩
  · rintro ⟨q,hi,hq,hv⟩
    exact ⟨project q,projectInv hi,projectLegal hq,⟨dummyEquiv hi hq⟩,hv⟩

section Count
open Finset
variable {n : Nat}

def pairCount (p : Fin n → Fin n) : Nat := (univ.filter fun x => x < p x).card

theorem unmatched_add_twice {p : Fin n → Fin n} (hi : Function.Involutive p) :
    Nat.card (leftover p) + 2 * pairCount p = n := by
  classical
  let lo := univ.filter fun x : Fin n => x < p x
  let up := univ.filter fun x : Fin n => p x < x
  let fixed := univ.filter fun x : Fin n => p x = x
  have ie : lo.image p = up := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      simpa [lo,up,hi y] using hy
    · intro hx
      refine mem_image.mpr ⟨p x,?_,hi x⟩
      simpa [lo,up,hi x] using hx
  have eqcard : up.card = lo.card := by rw [← ie,card_image_of_injective _ hi.injective]
  have d1 : Disjoint lo up := by
    apply disjoint_left.mpr
    intro x h1 h2
    exact (not_lt_of_ge (le_of_lt (mem_filter.mp h1).2)) (mem_filter.mp h2).2
  have d2 : Disjoint (lo ∪ up) fixed := by
    apply disjoint_left.mpr
    intro x h1 h2
    have h : p x = x := (mem_filter.mp h2).2
    rcases mem_union.mp h1 with ha|hb
    · have hh : x < p x := (mem_filter.mp ha).2
      omega
    · have hh : p x < x := (mem_filter.mp hb).2
      omega
  have all : (lo ∪ up) ∪ fixed = univ := by
    ext x
    simp only [lo,up,fixed,mem_union,mem_filter,mem_univ,true_and,iff_true]
    rcases lt_trichotomy x (p x) with h|h|h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h.symm
    · exact Or.inl (Or.inr h)
  have cc := congrArg Finset.card all
  rw [card_union_of_disjoint d2,card_union_of_disjoint d1,eqcard] at cc
  have cv : Nat.card (leftover p) = fixed.card := by
    change Nat.card {x : Fin n // p x = x} = _
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [cv]
  change fixed.card + 2*lo.card = n
  simpa only [card_univ,Fintype.card_fin] using (show fixed.card + 2 * lo.card = (univ : Finset (Fin n)).card by omega)

theorem fixedSize (p : Fin n → Fin n) (hi : Function.Involutive p) (s : Nat) (hs : 2*s ≤ n) :
    Nonempty (leftover p ≃ Fin (n-2*s)) ↔ pairCount p = s := by
  classical
  have h := unmatched_add_twice hi
  constructor
  · rintro ⟨e⟩
    have k := Nat.card_congr e
    rw [Nat.card_fin] at k
    omega
  · intro hh
    letI : Fintype (leftover p) := inferInstanceAs (Fintype {x : Fin n // p x = x})
    apply Fintype.card_eq.mp
    rw [← Nat.card_eq_fintype_card,Fintype.card_fin]
    omega

end Count

section Weights
open Finset
variable {n : Nat}

def weight (w : Fin n → Fin n → Int) (p : Fin n → Fin n) : Int :=
  ∑ x : Fin n, if x < p x then w x (p x) else 0

-- Only an edge between two real vertices can have nonzero weight.
def paddedWeight {D : Type} (w : Fin n → Fin n → Int) (q : Fin n ⊕ D → Fin n ⊕ D) : Int :=
  ∑ x : Fin n, match q (.inl x) with
    | .inl y => if x < y then w x y else 0
    | .inr _ => 0

theorem projectWeight {D : Type} (w : Fin n → Fin n → Int) (q : Fin n ⊕ D → Fin n ⊕ D) :
    weight w (project q) = paddedWeight w q := by
  apply Finset.sum_congr rfl
  intro x _
  cases eq : q (.inl x) with
  | inl y => simp [project,eq]
  | inr d => simp [project,eq]

theorem exactSizeWeight (A : Fin n → Fin n → Prop) (w : Fin n → Fin n → Int)
    (s : Nat) (hs : 2*s ≤ n) (v : Int) :
    (∃ p : Fin n → Fin n, Function.Involutive p ∧ (∀ x, p x ≠ x → A x (p x)) ∧
      pairCount p = s ∧ weight w p = v) ↔
    (∃ q : Fin n ⊕ Fin (n-2*s) → Fin n ⊕ Fin (n-2*s), Function.Involutive q ∧
      (∀ u, augmented A u (q u)) ∧ paddedWeight w q = v) := by
  constructor
  · rintro ⟨p,hp,ha,hc,hw⟩
    obtain ⟨q,hq,he,hh⟩ := (realizeScore (D:=Fin (n-2*s)) A (weight w) v).1
      ⟨p,hp,ha,(fixedSize p hp s hs).2 hc,hw⟩
    exact ⟨q,hq,he,(projectWeight w q).symm.trans hh⟩
  · rintro ⟨q,hq,he,hh⟩
    have hp := projectInv hq
    exact ⟨project q,hp,projectLegal he,(fixedSize (project q) hp s hs).1 ⟨dummyEquiv hq he⟩,
      (projectWeight w q).trans hh⟩

theorem maximizeFixed (A : Fin n → Fin n → Prop) (w : Fin n → Fin n → Int)
    (s : Nat) (hs : 2*s ≤ n) (q : Fin n ⊕ Fin (n-2*s) → Fin n ⊕ Fin (n-2*s))
    (hq : Function.Involutive q) (he : ∀ u, augmented A u (q u))
    (best : ∀ r : Fin n ⊕ Fin (n-2*s) → Fin n ⊕ Fin (n-2*s), Function.Involutive r →
      (∀ u, augmented A u (r u)) → paddedWeight w r ≤ paddedWeight w q) :
    Function.Involutive (project q) ∧ (∀ x, project q x ≠ x → A x (project q x)) ∧
      pairCount (project q) = s ∧ ∀ p : Fin n → Fin n, Function.Involutive p →
      (∀ x, p x ≠ x → A x (p x)) → pairCount p = s → weight w p ≤ weight w (project q) := by
  refine ⟨projectInv hq,projectLegal he,(fixedSize (project q) (projectInv hq) s hs).1
    ⟨dummyEquiv hq he⟩,?_⟩
  intro p hp ha hh
  obtain ⟨r,hr,he',hw⟩ := (exactSizeWeight A w s hs (weight w p)).1 ⟨p,hp,ha,hh,rfl⟩
  rw [← hw,projectWeight]
  exact best r hr he'

end Weights

end PEqualNP.Outside.L_meta_33669.Padding
