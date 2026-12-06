import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1773

open PEqualNP.CircuitLowerBounds

inductive Ex where
  | var (i : ℕ)
  | tt
  | ff
  | and (a b : Ex)
  | or (a b : Ex)

def Ex.ev (env : ℕ → Bool) : Ex → Bool
  | .var i => env i
  | .tt => true
  | .ff => false
  | .and a b => a.ev env && b.ev env
  | .or a b => a.ev env || b.ev env

def Ex.cost : Ex → ℕ
  | .var _ => 0
  | .tt => 1
  | .ff => 1
  | .and a b => a.cost + b.cost + 1
  | .or a b => a.cost + b.cost + 1

def Ex.ok (m : ℕ) : Ex → Prop
  | .var i => i < m
  | .tt => True
  | .ff => True
  | .and a b => a.ok m ∧ b.ok m
  | .or a b => a.ok m ∧ b.ok m

def comp (m : ℕ) : List Gate → Ex → List Gate × ℕ
  | gs, .var i => (gs, i)
  | gs, .tt => (gs ++ [⟨GateOp.and, []⟩], m + gs.length)
  | gs, .ff => (gs ++ [⟨GateOp.or, []⟩], m + gs.length)
  | gs, .and a b =>
      let p := comp m gs a
      let q := comp m p.1 b
      (q.1 ++ [⟨GateOp.and, [p.2, q.2]⟩], m + q.1.length)
  | gs, .or a b =>
      let p := comp m gs a
      let q := comp m p.1 b
      (q.1 ++ [⟨GateOp.or, [p.2, q.2]⟩], m + q.1.length)

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Wr (x : List Bool) (gs : List Gate) : List Bool := gs.foldl step x

theorem Wr_snoc (x : List Bool) (gs : List Gate) (g : Gate) :
    Wr x (gs ++ [g]) = Wr x gs ++ [g.op.eval (g.inputs.map fun i => (Wr x gs).getD i false)] := by
  simp [Wr, List.foldl_append, step]

theorem foldl_ext (hs : List Gate) : ∀ w : List Bool, ∃ t, hs.foldl step w = w ++ t := by
  induction hs with
  | nil => intro w; exact ⟨[], by simp⟩
  | cons h hs ih =>
    intro w
    obtain ⟨t, ht⟩ := ih (step w h)
    refine ⟨[h.op.eval (h.inputs.map fun i => w.getD i false)] ++ t, ?_⟩
    rw [List.foldl_cons, ht, step, List.append_assoc]

theorem Wr_len (x : List Bool) (gs : List Gate) : (Wr x gs).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Wr]
  | append_singleton gs g ih => rw [Wr_snoc]; simp [ih]; omega

theorem Wr_prefix (x : List Bool) (gs hs : List Gate) (i : ℕ) (hi : i < x.length + gs.length) :
    (Wr x (gs ++ hs)).getD i false = (Wr x gs).getD i false := by
  obtain ⟨t, ht⟩ := foldl_ext hs (Wr x gs)
  have : Wr x (gs ++ hs) = Wr x gs ++ t := by
    rw [Wr, List.foldl_append]; exact ht
  rw [this, List.getD_append]
  rw [Wr_len]; exact hi

theorem Wr_input (x : List Bool) (gs : List Gate) (i : ℕ) (hi : i < x.length) :
    (Wr x gs).getD i false = x.getD i false := by
  have := Wr_prefix x [] gs i (by simpa using hi)
  simpa [Wr] using this

theorem Wr_last (x : List Bool) (gs : List Gate) (g : Gate) :
    (Wr x (gs ++ [g])).getD (x.length + gs.length) false =
      g.op.eval (g.inputs.map fun i => (Wr x gs).getD i false) := by
  rw [Wr_snoc, List.getD_append_right _ _ _ _ (by rw [Wr_len])]
  simp [Wr_len]

def RB (m : ℕ) (gs : List Gate) : Prop :=
  ∀ k < gs.length, ∀ i ∈ (gs.getD k ⟨GateOp.or, []⟩).inputs, i < m + k

def MG (gs : List Gate) : Prop :=
  ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem RB_snoc (m : ℕ) (gs : List Gate) (g : Gate) (h : RB m gs)
    (hg : ∀ i ∈ g.inputs, i < m + gs.length) : RB m (gs ++ [g]) := by
  intro k hk i hi
  simp only [List.length_append, List.length_singleton] at hk
  rcases Nat.lt_or_ge k gs.length with h1 | h1
  · rw [List.getD_append _ _ _ _ h1] at hi
    exact h k h1 i hi
  · have : k = gs.length := by omega
    subst this
    rw [List.getD_append_right _ _ _ _ le_rfl] at hi
    simp at hi
    exact hg i hi

theorem MG_snoc (gs : List Gate) (g : Gate) (h : MG gs)
    (hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) : MG (gs ++ [g]) := by
  intro g' hg'
  rw [List.mem_append, List.mem_singleton] at hg'
  rcases hg' with h1 | h1
  · exact h g' h1
  · subst h1; exact hg

theorem comp_spec (m : ℕ) (e : Ex) : ∀ gs : List Gate, e.ok m → RB m gs → MG gs →
    ∃ hs, (comp m gs e).1 = gs ++ hs ∧ hs.length = e.cost ∧ RB m (comp m gs e).1 ∧ MG (comp m gs e).1 ∧
      (comp m gs e).2 < m + (comp m gs e).1.length ∧
      ∀ x : List Bool, x.length = m →
        (Wr x (comp m gs e).1).getD (comp m gs e).2 false = e.ev (fun i => x.getD i false) := by
  induction e with
  | var i =>
    intro gs hok hrb hmg
    refine ⟨[], by simp [comp], rfl, hrb, hmg, ?_, ?_⟩
    · simp only [comp]; exact Nat.lt_of_lt_of_le hok (Nat.le_add_right _ _)
    · intro x hx; simp only [comp, Ex.ev]; exact Wr_input x gs i (hx ▸ hok)
  | tt =>
    intro gs _ hrb hmg
    refine ⟨[_], rfl, rfl, RB_snoc m gs _ hrb (by simp), MG_snoc gs _ hmg (by simp), by simp [comp], ?_⟩
    intro x hx; simp only [comp, Ex.ev]; rw [← hx, Wr_last]; rfl
  | ff =>
    intro gs _ hrb hmg
    refine ⟨[_], rfl, rfl, RB_snoc m gs _ hrb (by simp), MG_snoc gs _ hmg (by simp), by simp [comp], ?_⟩
    intro x hx; simp only [comp, Ex.ev]; rw [← hx, Wr_last]; rfl
  | and a b iha ihb =>
    intro gs hok hrb hmg
    obtain ⟨h1, e1, l1, rb1, mg1, lt1, v1⟩ := iha gs hok.1 hrb hmg
    obtain ⟨h2, e2, l2, rb2, mg2, lt2, v2⟩ := ihb _ hok.2 rb1 mg1
    refine ⟨h1 ++ h2 ++ [⟨GateOp.and, [(comp m gs a).2, (comp m (comp m gs a).1 b).2]⟩], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [comp]; rw [e2, e1]; simp
    · simp [l1, l2, Ex.cost]; omega
    · simp only [comp]; apply RB_snoc m _ _ rb2
      intro i hi; simp at hi
      rcases hi with rfl | rfl
      · rw [e2, List.length_append]; omega
      · exact lt2
    · simp only [comp]; exact MG_snoc _ _ mg2 (by simp)
    · simp [comp]
    · intro x hx
      simp only [comp, Ex.ev]
      subst hx
      rw [Wr_last]
      simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id, Bool.and_true]
      congr 1
      · rw [e2, Wr_prefix x _ _ _ lt1]; exact v1 x rfl
      · exact v2 x rfl
  | or a b iha ihb =>
    intro gs hok hrb hmg
    obtain ⟨h1, e1, l1, rb1, mg1, lt1, v1⟩ := iha gs hok.1 hrb hmg
    obtain ⟨h2, e2, l2, rb2, mg2, lt2, v2⟩ := ihb _ hok.2 rb1 mg1
    refine ⟨h1 ++ h2 ++ [⟨GateOp.or, [(comp m gs a).2, (comp m (comp m gs a).1 b).2]⟩], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [comp]; rw [e2, e1]; simp
    · simp [l1, l2, Ex.cost]; omega
    · simp only [comp]; apply RB_snoc m _ _ rb2
      intro i hi; simp at hi
      rcases hi with rfl | rfl
      · rw [e2, List.length_append]; omega
      · exact lt2
    · simp only [comp]; exact MG_snoc _ _ mg2 (by simp)
    · simp [comp]
    · intro x hx
      simp only [comp, Ex.ev]
      subst hx
      rw [Wr_last]
      simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id, Bool.or_false]
      congr 1
      · rw [e2, Wr_prefix x _ _ _ lt1]; exact v1 x rfl
      · exact v2 x rfl

def compAll (m : ℕ) : List Gate → List Ex → List Gate
  | gs, [] => gs
  | gs, e :: es => compAll m (comp m gs e).1 es

theorem compAll_spec (m : ℕ) (es : List Ex) : ∀ gs : List Gate, (∀ e ∈ es, e.ok m) → RB m gs → MG gs →
    ∃ hs, compAll m gs es = gs ++ hs ∧ hs.length = (es.map Ex.cost).sum ∧ RB m (compAll m gs es) ∧
      MG (compAll m gs es) ∧ ∀ e ∈ es, ∃ j < m + (compAll m gs es).length, ∀ x : List Bool, x.length = m →
        (Wr x (compAll m gs es)).getD j false = e.ev (fun i => x.getD i false) := by
  induction es with
  | nil => intro gs _ hrb hmg; exact ⟨[], by simp [compAll], rfl, hrb, hmg, by simp⟩
  | cons e es ih =>
    intro gs hok hrb hmg
    obtain ⟨h1, e1, l1, rb1, mg1, lt1, v1⟩ := comp_spec m e gs (hok e (by simp)) hrb hmg
    obtain ⟨h2, e2, l2, rb2, mg2, v2⟩ := ih _ (fun e' he' => hok e' (by simp [he'])) rb1 mg1
    refine ⟨h1 ++ h2, ?_, ?_, rb2, mg2, ?_⟩
    · simp only [compAll]; rw [e2, e1]; simp
    · simp [l1, l2]
    · intro e' he'
      simp only [List.mem_cons] at he'
      rcases he' with rfl | he'
      · refine ⟨(comp m gs e').2, ?_, ?_⟩
        · simp only [compAll]; rw [e2, List.length_append]; omega
        · intro x hx
          simp only [compAll]; rw [e2, Wr_prefix x _ _ _ (by rw [hx]; exact lt1)]; exact v1 x hx
      · exact v2 e' he'

theorem build (m : ℕ) (hm : 0 < m) (es : List Ex) (hok : ∀ e ∈ es, e.ok m) :
    ∃ C : Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack m C ∧
      C.output < m + C.size ∧ C.size = (es.map Ex.cost).sum ∧
      ∀ e ∈ es, ∃ j < m + C.size, ∀ x : List Bool, x.length = m →
        (C.wires x).getD j false = e.ev (fun i => x.getD i false) := by
  obtain ⟨hs, e1, l1, rb, mg, v⟩ := compAll_spec m es [] hok (by intro k hk; simp at hk) (by intro g hg; simp at hg)
  refine ⟨⟨compAll m [] es, 0⟩, mg, ?_, ?_, ?_, ?_⟩
  · intro j hj i hi
    exact rb j hj i hi
  · simp [Circuit.size]; omega
  · simp [Circuit.size, e1, l1]
  · intro e he
    obtain ⟨j, hj, hv⟩ := v e he
    exact ⟨j, by simpa [Circuit.size] using hj, fun x hx => hv x hx⟩

theorem envGet {X : Type} (L : List (X → Bool)) (x : X) (i : ℕ) :
    (L.map (fun g => g x)).getD i false = (L.getD i (fun _ => false)) x := by
  have := List.getD_map (l := L) (n := i) (d := fun _ => false) (fun g => g x)
  simpa using this

noncomputable def ix {X : Type} (L : List (X → Bool)) (g : X → Bool) : ℕ :=
  haveI := Classical.propDecidable
  if h : ∃ i, i < L.length ∧ L.getD i (fun _ => false) = g then Classical.choose h else 0

theorem ix_spec {X : Type} (L : List (X → Bool)) (g : X → Bool) (hg : g ∈ L) :
    ix L g < L.length ∧ ∀ x, (L.map (fun h => h x)).getD (ix L g) false = g x := by
  have h : ∃ i, i < L.length ∧ L.getD i (fun _ => false) = g := by
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hg
    exact ⟨i, hi, by rw [List.getD_eq_getElem _ _ hi, e]⟩
  have s := Classical.choose_spec h
  unfold ix; rw [dite_eq_left_of_eq_true (eq_true h)]
  refine ⟨s.1, fun x => ?_⟩
  rw [envGet, s.2]

theorem canOf {X : Type} (A : Finset X) (L : List (X → Bool)) (hL : 0 < L.length)
    (goals : Finset (X → Bool)) (es : List Ex) (hok : ∀ e ∈ es, e.ok L.length)
    (hcov : ∀ f ∈ goals, ∃ e ∈ es, ∀ x ∈ A, e.ev (fun i => (L.map (fun g => g x)).getD i false) = f x) :
    ∃ C : Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length + C.size ∧ C.size ≤ (es.map Ex.cost).sum ∧ ∀ f ∈ goals, ∃ j < L.length + C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x := by
  obtain ⟨C, m2, rb, out, sz, v⟩ := build L.length hL es hok
  refine ⟨C, m2, rb, out, sz.le, ?_⟩
  intro f hf
  obtain ⟨e, he, hv⟩ := hcov f hf
  obtain ⟨j, hj, hw⟩ := v e he
  exact ⟨j, hj, fun x hx => by rw [hw _ (by simp), hv x hx]⟩

def bigAnd (l : List ℕ) : Ex := l.foldr (fun i acc => Ex.and (Ex.var i) acc) Ex.tt

def bigOr (l : List Ex) : Ex := l.foldr Ex.or Ex.ff

theorem bigAnd_ev (env : ℕ → Bool) (l : List ℕ) : (bigAnd l).ev env = l.all env := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [bigAnd, List.foldr_cons, Ex.ev, List.all_cons] at *; rw [ih]

theorem bigOr_ev (env : ℕ → Bool) (l : List Ex) : (bigOr l).ev env = l.any (fun e => e.ev env) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [bigOr, List.foldr_cons, Ex.ev, List.any_cons] at *; rw [ih]

theorem bigAnd_ok (m : ℕ) (l : List ℕ) (h : ∀ i ∈ l, i < m) : (bigAnd l).ok m := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    simp only [bigAnd, List.foldr_cons, Ex.ok] at *
    exact ⟨h i (by simp), ih (fun k hk => h k (by simp [hk]))⟩

theorem bigOr_ok (m : ℕ) (l : List Ex) (h : ∀ e ∈ l, e.ok m) : (bigOr l).ok m := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    simp only [bigOr, List.foldr_cons, Ex.ok] at *
    exact ⟨h i (by simp), ih (fun k hk => h k (by simp [hk]))⟩

noncomputable def conj {X : Type} (L : List (X → Bool)) (y : X) : Ex :=
  bigAnd ((List.range L.length).filter (fun i => L.getD i (fun _ => false) y))

noncomputable def dnf {X : Type} (L : List (X → Bool)) (A : Finset X) (f : X → Bool) : Ex :=
  bigOr ((A.toList.filter (fun y => f y)).map (conj L))

theorem dnf_ok {X : Type} (L : List (X → Bool)) (A : Finset X) (f : X → Bool) : (dnf L A f).ok L.length := by
  apply bigOr_ok
  intro e he
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp he
  apply bigAnd_ok
  intro i hi
  exact List.mem_range.mp (List.mem_filter.mp hi).1

theorem dnf_ev {X : Type} (L : List (X → Bool)) (A : Finset X)
    (hA : ∀ x ∈ A, ∀ y ∈ A, (∀ g ∈ L, g y = true → g x = true) → y = x)
    (f : X → Bool) (x : X) (hx : x ∈ A) :
    (dnf L A f).ev (fun i => (L.map (fun g => g x)).getD i false) = f x := by
  unfold dnf
  rw [bigOr_ev]
  have key : ∀ y, (conj L y).ev (fun i => (L.map (fun g => g x)).getD i false) = true ↔
      ∀ g ∈ L, g y = true → g x = true := by
    intro y
    unfold conj
    rw [bigAnd_ev, List.all_eq_true]
    constructor
    · intro h g hg hy
      obtain ⟨i, hi, e⟩ := List.getElem_of_mem hg
      have hgi : L.getD i (fun _ => false) = g := by rw [List.getD_eq_getElem _ _ hi, e]
      have := h i (List.mem_filter.mpr ⟨List.mem_range.mpr hi, by rw [hgi]; exact hy⟩)
      rw [envGet, hgi] at this; exact this
    · intro h i hi
      obtain ⟨hr, hy⟩ := List.mem_filter.mp hi
      have hr := List.mem_range.mp hr
      rw [envGet]
      apply h _ (by rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr)
      simpa using hy
  cases hfx : f x
  · rw [Bool.eq_false_iff]
    intro h
    rw [List.any_eq_true] at h
    obtain ⟨e, he, hev⟩ := h
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
    obtain ⟨hyA, hfy⟩ := List.mem_filter.mp hy
    have := hA x hx y (Finset.mem_toList.mp hyA) ((key y).mp hev)
    subst this
    rw [hfx] at hfy; exact absurd hfy (by simp)
  · rw [List.any_eq_true]
    refine ⟨conj L x, List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨Finset.mem_toList.mpr hx, by simp [hfx]⟩, rfl⟩, ?_⟩
    exact (key x).mpr (fun g _ h => h)

theorem forest {X Y ι : Type} [DecidableEq Y] [DecidableEq ι] (A : Finset X) (φ : X → Y)
    (mark : X → Finset ι) (L : Finset ι)
    (h : ∀ k ∈ L, ∃ a ∈ A, ∃ b ∈ A, φ a = φ b ∧ k ∉ mark a ∧ mark b = insert k (mark a)) :
    (A.image φ).card + L.card ≤ A.card := by
  have main : ∀ s ⊆ L, (A.image φ).card + s.card ≤ (A.image (fun z => (φ z, mark z ∩ s))).card := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      have : A.image (fun z => (φ z, mark z ∩ ∅)) = (A.image φ).image (fun y => (y, (∅ : Finset ι))) := by
        rw [Finset.image_image]; congr 1; funext z; simp
      rw [this, Finset.card_image_of_injective (s := A.image φ) (f := fun y => (y, (∅ : Finset ι))) (fun a b e => by simpa using e)]
      simp
    | @insert k s hks ih =>
      intro hs
      have ih := ih (fun i hi => hs (Finset.mem_insert_of_mem hi))
      obtain ⟨a, ha, b, hb, hab, hka, hmk⟩ := h k (hs (Finset.mem_insert_self k s))
      let cut := fun p : Y × Finset ι => (p.1, p.2 ∩ s)
      let big := A.image (fun z => (φ z, mark z ∩ insert k s))
      have himg : big.image cut = A.image (fun z => (φ z, mark z ∩ s)) := by
        rw [Finset.image_image]
        congr 1
        funext z
        simp only [cut, Function.comp_apply, Prod.mk.injEq, true_and]
        ext i
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, Or.inr h2⟩, h2⟩
      have hlt : (big.image cut).card < big.card := by
        apply lt_of_le_of_ne Finset.card_image_le
        intro heq
        have inj := Finset.card_image_iff.mp heq
        have ma : (φ a, mark a ∩ insert k s) ∈ big := Finset.mem_image_of_mem _ ha
        have mb : (φ b, mark b ∩ insert k s) ∈ big := Finset.mem_image_of_mem _ hb
        have ceq : cut (φ a, mark a ∩ insert k s) = cut (φ b, mark b ∩ insert k s) := by
          simp only [cut, Prod.mk.injEq]
          refine ⟨hab, ?_⟩
          rw [hmk]
          ext i
          simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨⟨Or.inr h1, Or.inr h2⟩, h2⟩
          · rintro ⟨⟨h1 | h1, _⟩, h2⟩
            · subst h1; exact absurd h2 hks
            · exact ⟨⟨h1, Or.inr h2⟩, h2⟩
        have e := inj ma mb ceq
        have e2 : k ∈ mark a ∩ insert k s := by
          have e3 := congrArg (fun p : Y × Finset ι => k ∈ p.2) e
          simp only at e3
          rw [e3, hmk]; simp
        exact hka (Finset.mem_inter.mp e2).1
      rw [himg] at hlt
      have hb : big.card = (A.image (fun z => (φ z, mark z ∩ insert k s))).card := rfl
      rw [Finset.card_insert_of_notMem hks]
      omega
  have := main L le_rfl
  exact this.trans Finset.card_image_le

theorem sumCard {α β : Type*} [DecidableEq β] (D : Finset α) (G : Finset β) (T : α → Finset β) (B : ℕ)
    (hT : ∀ a ∈ D, T a ⊆ G) (hB : ∀ g ∈ G, (D.filter (fun a => g ∈ T a)).card ≤ B) :
    ∑ a ∈ D, (T a).card ≤ G.card * B := by
  classical
  have h1 : ∀ a ∈ D, (T a).card = ∑ g ∈ G, if g ∈ T a then 1 else 0 := by
    intro a ha
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext g; simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨hT a ha h, h⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  calc ∑ g ∈ G, ∑ a ∈ D, (if g ∈ T a then 1 else 0) ≤ ∑ g ∈ G, B := by
        apply Finset.sum_le_sum
        intro g hg
        rw [Finset.sum_boole, Nat.cast_id]
        exact hB g hg
    _ = G.card * B := by simp

theorem binomPart {β : Type*} (G : Finset β) (d : ℕ) (hG : G.card ≤ d) (t : ℝ) (ht : 0 ≤ t) :
    ∑ s ∈ G.powerset, t ^ (d - s.card) ≤ (1 + t) ^ d := by
  rw [Finset.sum_powerset_apply_card (fun k => t ^ (d - k)), add_pow]
  calc ∑ k ∈ Finset.range (G.card + 1), (G.card.choose k) • t ^ (d - k)
      ≤ ∑ k ∈ Finset.range (G.card + 1), 1 ^ k * t ^ (d - k) * (d.choose k : ℝ) := by
        apply Finset.sum_le_sum
        intro k _
        rw [nsmul_eq_mul, one_pow, one_mul, mul_comm]
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht _)
        exact_mod_cast Nat.choose_le_choose k hG
    _ ≤ ∑ k ∈ Finset.range (d + 1), 1 ^ k * t ^ (d - k) * (d.choose k : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k; simp only [Finset.mem_range]; omega
        · intro k _ _; positivity

theorem ineq {α β : Type*} [DecidableEq β] (d B : ℕ) (D : Finset α) (G : Finset β) (T : α → Finset β)
    (hG : G.card ≤ d) (hT : ∀ a ∈ D, T a ⊆ G) (hne : ∀ a ∈ D, (T a).Nonempty)
    (hinj : Set.InjOn T D) (hB : ∀ g ∈ G, (D.filter (fun a => g ∈ T a)).card ≤ B)
    (hpos : 0 < D.card) (t : ℝ) (ht : 1 ≤ t) :
    (D.card : ℝ) * t ^ ((d : ℝ) * (1 - (B : ℝ) / (D.card : ℝ))) + t ^ d ≤ (1 + t) ^ d := by
  classical
  have t0 : 0 < t := by linarith
  have hsc : ∀ a ∈ D, (T a).card ≤ d := fun a ha => (Finset.card_le_card (hT a ha)).trans hG

  have step1 : ∑ a ∈ D, t ^ (d - (T a).card) + t ^ d ≤ (1 + t) ^ d := by
    have himg : ∑ a ∈ D, t ^ (d - (T a).card) = ∑ s ∈ D.image T, t ^ (d - s.card) := by
      rw [Finset.sum_image]; intro x hx y hy h; exact hinj hx hy h
    have hnot : (∅ : Finset β) ∉ D.image T := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro a ha h; exact (hne a ha).ne_empty h
    have hsub : insert ∅ (D.image T) ⊆ G.powerset := by
      intro s hs
      rw [Finset.mem_insert] at hs
      rw [Finset.mem_powerset]
      rcases hs with h | h
      · rw [h]; exact Finset.empty_subset _
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h; exact hT a ha
    calc ∑ a ∈ D, t ^ (d - (T a).card) + t ^ d
        = ∑ s ∈ insert ∅ (D.image T), t ^ (d - s.card) := by
          rw [Finset.sum_insert hnot, himg]; simp [add_comm]
      _ ≤ ∑ s ∈ G.powerset, t ^ (d - s.card) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro _ _ _; positivity
      _ ≤ (1 + t) ^ d := binomPart G d hG t t0.le

  have N0 : (0 : ℝ) < D.card := by exact_mod_cast hpos
  have hsum : ((∑ a ∈ D, (T a).card : ℕ) : ℝ) ≤ (d : ℝ) * B := by
    have := sumCard D G T B hT hB
    have h2 : G.card * B ≤ d * B := Nat.mul_le_mul_right _ hG
    exact_mod_cast this.trans h2
  have step2 : (D.card : ℝ) * t ^ ((d : ℝ) * (1 - (B : ℝ) / (D.card : ℝ))) ≤ ∑ a ∈ D, t ^ (d - (T a).card) := by
    have amgm := Real.geom_mean_le_arith_mean_weighted D (fun _ => 1 / (D.card : ℝ))
      (fun a => t ^ (d - (T a).card)) (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp) (fun _ _ => by positivity)
    have lhs : ∏ a ∈ D, (t ^ (d - (T a).card)) ^ (1 / (D.card : ℝ))
        = t ^ (∑ a ∈ D, ((d : ℝ) - (T a).card) * (1 / (D.card : ℝ))) := by
      rw [Real.rpow_sum_of_pos t0]
      apply Finset.prod_congr rfl
      intro a ha
      rw [Real.rpow_mul t0.le, ← Real.rpow_natCast, Nat.cast_sub (hsc a ha)]
    rw [lhs, ← Finset.mul_sum] at amgm
    have expo : (d : ℝ) * (1 - (B : ℝ) / (D.card : ℝ)) ≤ ∑ a ∈ D, ((d : ℝ) - (T a).card) * (1 / (D.card : ℝ)) := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      push_cast at hsum
      rw [mul_one_div, le_div_iff₀ N0]
      have : (d : ℝ) * (1 - (B : ℝ) / (D.card : ℝ)) * (D.card : ℝ) = D.card * d - d * B := by
        field_simp
      rw [this]; linarith
    have := Real.rpow_le_rpow_of_exponent_le ht expo
    calc (D.card : ℝ) * t ^ ((d : ℝ) * (1 - (B : ℝ) / (D.card : ℝ)))
        ≤ (D.card : ℝ) * (1 / (D.card : ℝ) * ∑ a ∈ D, t ^ (d - (T a).card)) := by
          apply mul_le_mul_of_nonneg_left (this.trans amgm) N0.le
      _ = ∑ a ∈ D, t ^ (d - (T a).card) := by field_simp
  linarith

theorem mem_filter' {α : Type} {p : α → Prop} (inst : DecidablePred p) {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a := Finset.mem_filter

def selA {α : Type} (k : Fin 3) (u v : α) : α := if k = 1 then u else v

def selB {α : Type} (k : Fin 3) (u v : α) : α := if k = 2 then u else v

end PEqualNP.Outside.L_lib_1773

open PEqualNP.Outside.L_lib_1773

theorem PEqualNP.Outside.L_lib_1773 :
∀ (n c d B : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c),
  (∀ e ∈ E, e.1 < e.2) → Function.Surjective color →
  (∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
    ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z)) →
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let same := fun (e : Fin n × Fin n) (x : W) => bit e.1 x == bit e.2 x
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit ∪
    E.image same ∪ E.image (fun e x => !(same e x))
  let need := Finset.univ.image neg ∪ E.image (fun e x => neg e.1 x && neg e.2 x) ∪
    E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ j, ∃ i ∈ S, color i = j) ∧ n+3*E.card-S.card ≤ p
  (∃ A : Finset W, A.card ≤ c+1+d ∧ keeps A) →
  ∀ (j : Fin c) (F : Finset (Fin n × Fin n)), F ⊆ E → (∀ e ∈ F, color e.1=j) →
  (∀ x : W, (F.filter fun e => same e x = false).card ≤ B) →
  0 < F.card → ∀ t : ℝ, 1 ≤ t →
  let N : ℝ := 2*(F.card : ℝ)
  N * t^((d : ℝ)*(1-(B : ℝ)/N)) + t^d ≤ (1+t)^d := by
  intro n c d B E color hlt hsurj hconn W bit neg same raw need keeps hA j F hFE hFj hcut hFpos t ht N
  obtain ⟨A, hAc, hk⟩ := hA
  have ecol : ∀ e ∈ E, color e.2 = color e.1 := by
    intro e he
    have := ((hconn (Finset.univ.filter (fun i => color i = color e.1))).mpr (by intro i j h; simp [h])) e he
    simpa using this.symm
  have b1 : ∀ i x, bit i x = true ↔ i ∈ x := by intro i x; simp [bit]
  have b2 : ∀ i x, neg i x = true ↔ i ∉ x := by intro i x; simp [neg, bit]
  have b3 : ∀ e x, same e x = true ↔ (e.1 ∈ x ↔ e.2 ∈ x) := by intro e x; simp [same, bit]
  have rawF : (fun _ => false) ∈ raw := by simp [raw]
  have rawBit : ∀ i, bit i ∈ raw := by intro i; simp [raw]
  have rawSame : ∀ e ∈ E, same e ∈ raw := by
    intro e he; simp only [raw, Finset.mem_union, Finset.mem_image]; exact Or.inl (Or.inr ⟨e, he, rfl⟩)
  have rawNs : ∀ e ∈ E, (fun x => !(same e x)) ∈ raw := by
    intro e he; simp only [raw, Finset.mem_union, Finset.mem_image]; exact Or.inr ⟨e, he, rfl⟩
  let fa : (Fin n × Fin n) × Fin 3 → W → Bool := fun q => selA q.2 (bit q.1.1) (neg q.1.1)
  let fb : (Fin n × Fin n) × Fin 3 → W → Bool := fun q => selB q.2 (bit q.1.2) (neg q.1.2)
  let cell : (Fin n × Fin n) × Fin 3 → W → Bool := fun q x => fa q x && fb q x
  have needCases : ∀ f ∈ need, (∃ i, f = neg i) ∨ ∃ q ∈ E ×ˢ (Finset.univ : Finset (Fin 3)), f = cell q := by
    intro f hf
    simp only [need, Finset.mem_union, Finset.mem_image] at hf
    rcases hf with ((⟨i, _, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨(e, 0), by simp [he], by funext x; simp [cell, fa, fb, selA, selB]⟩
    · exact Or.inr ⟨(e, 1), by simp [he], by funext x; simp [cell, fa, fb, selA, selB]⟩
    · exact Or.inr ⟨(e, 2), by simp [he], by funext x; simp [cell, fa, fb, selA, selB]⟩

  have pair : ∀ k : Fin c, ∃ a ∈ A, ∃ b ∈ A,
      (∀ i, color i ≠ k → (i ∈ a ↔ i ∈ b)) ∧ (∀ i, color i = k → i ∉ a ∧ i ∈ b) := by
    intro k
    letI inst : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    by_contra hno
    let S : W := Finset.univ.filter (fun i => color i ≠ k)
    let L := (raw ∪ S.image neg).toList
    have memL : ∀ g, g ∈ raw ∪ S.image neg → g ∈ L := fun g hg => Finset.mem_toList.mpr hg
    have hL : 0 < L.length := List.length_pos_of_mem (memL _ (Finset.mem_union_left _ rawF))
    have order : ∀ x ∈ A, ∀ y ∈ A, (∀ g ∈ L, g y = true → g x = true) → y = x := by
      intro x hx y hy hord
      have hsub : ∀ i, i ∈ y → i ∈ x := fun i hi =>
        (b1 i x).mp (hord (bit i) (memL _ (Finset.mem_union_left _ (rawBit i))) ((b1 i y).mpr hi))
      have hneg : ∀ i, color i ≠ k → i ∉ y → i ∉ x := by
        intro i hi hiy
        have hm : neg i ∈ raw ∪ S.image neg :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, by simp [S, hi], rfl⟩)
        exact (b2 i x).mp (hord (neg i) (memL _ hm) ((b2 i y).mpr hiy))
      have hsame : ∀ e ∈ E, ((e.1 ∈ x ↔ e.2 ∈ x) ↔ (e.1 ∈ y ↔ e.2 ∈ y)) := by
        intro e he
        have h1 := hord (same e) (memL _ (Finset.mem_union_left _ (rawSame e he)))
        have h2 := hord (fun x => !(same e x)) (memL _ (Finset.mem_union_left _ (rawNs e he)))
        rw [← b3, ← b3]
        cases hy' : same e y <;> cases hx' : same e x <;> simp_all
      by_contra hne
      have hi0 : ∃ i0, i0 ∈ x ∧ i0 ∉ y := by
        by_contra hh
        push_neg at hh
        apply hne
        ext i
        exact ⟨hsub i, hh i⟩
      obtain ⟨i0, hi0x, hi0y⟩ := hi0
      have hc0 : color i0 = k := by
        by_contra h
        exact hneg i0 h hi0y hi0x
      let Z : Finset (Fin n) := Finset.univ.filter (fun i => (i ∈ x ↔ i ∈ y))
      have hZ : ∀ i, i ∈ Z ↔ (i ∈ x ↔ i ∈ y) := by intro i; simp [Z]
      have hcl : ∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z := by
        intro e he
        rw [hZ, hZ]
        have := hsame e he
        tauto
      have hcc := (hconn Z).mp hcl
      apply hno
      refine ⟨y, hy, x, hx, ?_, ?_⟩
      · intro i hi
        exact ⟨hsub i, fun h => by by_contra h'; exact hneg i hi h' h⟩
      · intro i hi
        have h1 := hcc i i0 (hi.trans hc0.symm)
        rw [hZ, hZ] at h1
        have h2 := hsub i
        constructor
        · intro hiy; exact hi0y ((h1.mp ⟨fun _ => hiy, fun _ => h2 hiy⟩).mp hi0x)
        · by_contra hix
          exact hi0y ((h1.mp ⟨fun h => absurd h hix, fun h => absurd (h2 h) hix⟩).mp hi0x)
    have hkS := hk S ((need.toList.map (dnf L A)).map Ex.cost).sum
    have res := hkS.mp (by
      exact canOf A L hL need (need.toList.map (dnf L A))
        (fun e he => by obtain ⟨f, _, rfl⟩ := List.mem_map.mp he; exact dnf_ok L A f)
        (fun f hf => ⟨dnf L A f, List.mem_map_of_mem (Finset.mem_toList.mpr hf),
          fun x hx => dnf_ev L A order f x hx⟩))
    obtain ⟨i, hi, hci⟩ := res.1 k
    rw [Finset.mem_filter] at hi
    exact hi.2 hci
  have Epos : 0 < E.card := lt_of_lt_of_le hFpos (Finset.card_le_card hFE)
  have arith : ∀ m b : ℕ, 0 < b → m + 3 * b - m ≤ b * 3 - 1 → False := by intro m b h1 h2; omega
  have redund : ∀ q0 ∈ E ×ˢ (Finset.univ : Finset (Fin 3)), ∀ h : W → Bool,
      ((h ∈ raw ∨ ∃ i, h = neg i) ∨ ∃ q1 ∈ E ×ˢ (Finset.univ : Finset (Fin 3)), q1 ≠ q0 ∧ h = cell q1) →
      (∀ x ∈ A, cell q0 x = h x) → False := by
    intro q0 hq0 h hh hagree
    letI inst : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    let L1 := (raw ∪ (Finset.univ : Finset (Fin n)).image neg).toList
    have memRaw : ∀ g ∈ raw, g ∈ L1 := fun g hg => Finset.mem_toList.mpr (Finset.mem_union_left _ hg)
    have memNeg : ∀ i, neg i ∈ L1 := fun i =>
      Finset.mem_toList.mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    have hL : 0 < L1.length := List.length_pos_of_mem (memRaw _ rawF)
    have faL : ∀ q, fa q ∈ L1 := by
      intro q; simp only [fa, selA]; split
      · exact memRaw _ (rawBit _)
      · exact memNeg _
    have fbL : ∀ q, fb q ∈ L1 := by
      intro q; simp only [fb, selB]; split
      · exact memRaw _ (rawBit _)
      · exact memNeg _
    let cellEx : (Fin n × Fin n) × Fin 3 → Ex := fun q => Ex.and (Ex.var (ix L1 (fa q))) (Ex.var (ix L1 (fb q)))
    let Q := (E ×ˢ (Finset.univ : Finset (Fin 3))).erase q0
    let es := Q.toList.map cellEx ++ (List.range L1.length).map Ex.var
    have hcost : (es.map Ex.cost).sum = Q.card := by
      simp only [es, List.map_append, List.map_map, List.sum_append]
      have h1 : (Q.toList.map (Ex.cost ∘ cellEx)) = Q.toList.map (fun _ => 1) := by
        apply List.map_congr_left; intro q _; rfl
      have h2 : ((List.range L1.length).map (Ex.cost ∘ Ex.var)) = (List.range L1.length).map (fun _ => 0) := by
        apply List.map_congr_left; intro q _; rfl
      rw [h1, h2]
      simp
    have cellEv : ∀ q x, (cellEx q).ev (fun i => (L1.map (fun g => g x)).getD i false) = cell q x := by
      intro q x
      simp only [cellEx, Ex.ev]
      rw [(ix_spec L1 _ (faL q)).2, (ix_spec L1 _ (fbL q)).2]
    have varIn : ∀ g ∈ L1, Ex.var (ix L1 g) ∈ es := by
      intro g hg
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_range.mpr (ix_spec L1 g hg).1, rfl⟩)
    have varEv : ∀ g ∈ L1, ∀ x, (Ex.var (ix L1 g)).ev (fun i => (L1.map (fun g => g x)).getD i false) = g x := by
      intro g hg x
      exact (ix_spec L1 g hg).2 x
    have cellIn : ∀ q ∈ Q, cellEx q ∈ es := by
      intro q hq
      exact List.mem_append_left _ (List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hq, rfl⟩)
    have hkU := hk Finset.univ Q.card
    have res := hkU.mp (by
      obtain ⟨C, m2, rb, out, sz, v⟩ := canOf A L1 hL need es (by
          intro e he
          rcases List.mem_append.mp he with he | he
          · obtain ⟨q, _, rfl⟩ := List.mem_map.mp he
            exact ⟨(ix_spec L1 _ (faL q)).1, (ix_spec L1 _ (fbL q)).1⟩
          · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
            exact List.mem_range.mp hi)
        (by
          intro f hf
          rcases needCases f hf with ⟨i, rfl⟩ | ⟨q, hq, rfl⟩
          · exact ⟨_, varIn _ (memNeg i), fun x _ => varEv _ (memNeg i) x⟩
          · by_cases hq0 : q = q0
            · subst hq0
              rcases hh with (hh | ⟨i, rfl⟩) | ⟨q1, hq1, hne, rfl⟩
              · exact ⟨_, varIn _ (memRaw _ hh), fun x hx => by rw [varEv _ (memRaw _ hh), hagree x hx]⟩
              · exact ⟨_, varIn _ (memNeg i), fun x hx => by rw [varEv _ (memNeg i), hagree x hx]⟩
              · exact ⟨cellEx q1, cellIn _ (Finset.mem_erase.mpr ⟨hne, hq1⟩),
                  fun x hx => by rw [cellEv, hagree x hx]⟩
            · exact ⟨cellEx q, cellIn _ (Finset.mem_erase.mpr ⟨hq0, hq⟩), fun x _ => cellEv q x⟩)
      exact ⟨C, m2, rb, out, sz.trans hcost.le, v⟩)
    have hQ : Q.card = E.card * 3 - 1 := by
      simp only [Q]
      rw [Finset.card_erase_of_mem hq0, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have h2 := res.2
    rw [hQ, Finset.card_univ, Fintype.card_fin] at h2
    exact arith n E.card Epos h2
  have K1 : ∀ q ∈ E ×ˢ (Finset.univ : Finset (Fin 3)), ∃ z ∈ A, cell q z = true := by
    intro q hq
    by_contra hno
    exact redund q hq (fun _ => false) (Or.inl (Or.inl rawF)) (fun x hx => by
      cases h : cell q x
      · rfl
      · exact absurd ⟨x, hx, h⟩ hno)
  have K2 : ∀ q ∈ E ×ˢ (Finset.univ : Finset (Fin 3)), ∀ q' ∈ E ×ˢ (Finset.univ : Finset (Fin 3)),
      q ≠ q' → ∃ z ∈ A, cell q z ≠ cell q' z := by
    intro q hq q' hq' hne
    by_contra hno
    exact redund q hq (cell q') (Or.inr ⟨q', hq', fun h => hne h.symm, rfl⟩)
      (fun x hx => by by_contra h; exact hno ⟨x, hx, h⟩)
  have Fcol : ∀ e ∈ F, color e.1 = j ∧ color e.2 = j :=
    fun e he => ⟨hFj e he, (ecol e (hFE he)).trans (hFj e he)⟩
  let φ : W → Finset (Fin n × Fin n) × Finset (Fin n × Fin n) := fun z =>
    (F.filter (fun e => e.1 ∈ z ∧ e.2 ∉ z), F.filter (fun e => e.1 ∉ z ∧ e.2 ∈ z))
  let v : Fin c → Fin n := fun l => Classical.choose (hsurj l)
  have hv : ∀ l, color (v l) = l := fun l => Classical.choose_spec (hsurj l)
  let mark : W → Finset (Fin c) := fun z => Finset.univ.filter (fun l => v l ∈ z)
  have hfor := forest A φ mark Finset.univ (by
    intro k _
    obtain ⟨a, ha, b, hb, h1, h2⟩ := pair k
    refine ⟨a, ha, b, hb, ?_, ?_, ?_⟩
    · by_cases hkj : k = j
      · subst hkj
        simp only [φ, Prod.mk.injEq]
        constructor
        · apply Finset.filter_congr
          intro e he
          have := h2 _ (Fcol e he).1; have := h2 _ (Fcol e he).2; tauto
        · apply Finset.filter_congr
          intro e he
          have := h2 _ (Fcol e he).1; have := h2 _ (Fcol e he).2; tauto
      · have c1 : ∀ e ∈ F, (e.1 ∈ a ↔ e.1 ∈ b) := fun e he => h1 _ (by rw [(Fcol e he).1]; exact Ne.symm hkj)
        have c2 : ∀ e ∈ F, (e.2 ∈ a ↔ e.2 ∈ b) := fun e he => h1 _ (by rw [(Fcol e he).2]; exact Ne.symm hkj)
        simp only [φ, Prod.mk.injEq]
        constructor
        · apply Finset.filter_congr
          intro e he
          have := c1 e he; have := c2 e he; tauto
        · apply Finset.filter_congr
          intro e he
          have := c1 e he; have := c2 e he; tauto
    · simp only [mark, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (h2 _ (hv k)).1
    · ext l
      simp only [mark, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hl : l = k
      · subst hl; simp [(h2 _ (hv l)).2]
      · have := h1 (v l) (by rw [hv]; exact hl)
        constructor
        · intro h; exact Or.inr (this.mpr h)
        · rintro (h | h)
          · exact absurd h hl
          · exact this.mp h)
  have hcardφ : (A.image φ).card + c ≤ A.card := by simpa using hfor
  have zeroIn : ((∅ : Finset (Fin n × Fin n)), (∅ : Finset (Fin n × Fin n))) ∈ A.image φ := by
    obtain ⟨a, ha, b, hb, h1, h2⟩ := pair j
    refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
    simp only [φ, Prod.mk.injEq]
    constructor
    · rw [Finset.filter_eq_empty_iff]; intro e he; have := (h2 _ (Fcol e he).1).1; tauto
    · rw [Finset.filter_eq_empty_iff]; intro e he; have := (h2 _ (Fcol e he).2).1; tauto
  let G := (A.image φ).erase (∅, ∅)
  have hG : G.card ≤ d := by
    have := Finset.card_erase_of_mem zeroIn
    simp only [G]; omega
  let D := F ×ˢ ({1, 2} : Finset (Fin 3))
  have hDE : ∀ q ∈ D, q ∈ E ×ˢ (Finset.univ : Finset (Fin 3)) := by
    intro q hq; rw [Finset.mem_product] at hq ⊢; exact ⟨hFE hq.1, Finset.mem_univ _⟩
  let sel : (Fin n × Fin n) × Fin 3 → Finset (Fin n × Fin n) × Finset (Fin n × Fin n) →
      Finset (Fin n × Fin n) := fun q w => selA q.2 w.1 w.2
  let T : (Fin n × Fin n) × Fin 3 → Finset (Finset (Fin n × Fin n) × Finset (Fin n × Fin n)) :=
    fun q => G.filter (fun w => q.1 ∈ sel q w)
  have dir : ∀ q ∈ D, ∀ z, cell q z = true ↔ (q.2 = 1 ∧ q.1.1 ∈ z ∧ q.1.2 ∉ z) ∨ (q.2 = 2 ∧ q.1.1 ∉ z ∧ q.1.2 ∈ z) := by
    intro q hq z
    obtain ⟨_, hq2⟩ := Finset.mem_product.mp hq
    rcases Finset.mem_insert.mp hq2 with h | h
    · simp [cell, fa, fb, selA, selB, h, b1, b2]
    · rw [Finset.mem_singleton] at h
      simp [cell, fa, fb, selA, selB, h, b1, b2]
  have cellSel : ∀ q ∈ D, ∀ z, cell q z = true ↔ q.1 ∈ sel q (φ z) := by
    intro q hq z
    obtain ⟨hqF, hq2⟩ := Finset.mem_product.mp hq
    rw [dir q hq z]
    rcases Finset.mem_insert.mp hq2 with h | h
    · simp [sel, selA, φ, h, hqF]
    · rw [Finset.mem_singleton] at h
      simp [sel, selA, φ, h, hqF]
  have key : ∀ q ∈ D, ∀ z ∈ A, cell q z = true ↔ φ z ∈ T q := by
    intro q hq z hz
    rw [cellSel q hq z]
    simp only [T, G, Finset.mem_filter, Finset.mem_erase]
    constructor
    · intro h
      refine ⟨⟨?_, Finset.mem_image_of_mem _ hz⟩, h⟩
      intro h0
      rw [h0] at h
      simp only [sel, selA] at h
      split at h <;> simp at h
    · exact fun h => h.2
  have hDcard : D.card = F.card * 2 := by
    simp only [D]; rw [Finset.card_product]; rfl
  have main := ineq d B D G T hG (fun q _ => Finset.filter_subset _ _)
    (fun q hq => by
      obtain ⟨z, hz, hc⟩ := K1 q (hDE q hq)
      exact ⟨φ z, (key q hq z hz).mp hc⟩)
    (by
      intro q hq q' hq' heq
      by_contra hne
      obtain ⟨z, hz, hz'⟩ := K2 q (hDE q hq) q' (hDE q' hq') hne
      apply hz'
      have h1 := key q hq z hz
      have h2 := key q' hq' z hz
      have heq' : T q = T q' := heq
      rw [heq'] at h1
      exact Bool.eq_iff_iff.mpr (h1.trans h2.symm))
    (by
      intro g hg
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hg)
      refine le_trans (Finset.card_le_card_of_injOn Prod.fst ?_ ?_) (hcut z)
      · intro q hq
        have hq' := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
        have hc := (key q hq'.1 z hz).mpr hq'.2
        rw [dir q hq'.1 z] at hc
        rw [Finset.mem_coe, mem_filter' _]
        refine ⟨(Finset.mem_product.mp hq'.1).1, ?_⟩
        rw [Bool.eq_false_iff]
        intro hs
        rw [b3] at hs
        rcases hc with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> tauto
      · intro q hq q' hq' he
        have a1 := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
        have a2 := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
        have c1 := (key q a1.1 z hz).mpr a1.2
        have c2 := (key q' a2.1 z hz).mpr a2.2
        rw [dir q a1.1 z] at c1
        rw [dir q' a2.1 z] at c2
        apply Prod.ext he
        rw [he] at c1
        rcases c1 with ⟨e1, h1, h2⟩ | ⟨e1, h1, h2⟩ <;> rcases c2 with ⟨e2, h3, h4⟩ | ⟨e2, h3, h4⟩
        · rw [e1, e2]
        · exact absurd h1 h3
        · exact absurd h3 h1
        · rw [e1, e2])
    (by rw [hDcard]; exact Nat.mul_pos hFpos (by norm_num)) t ht
  have hDN : (D.card : ℝ) = N := by
    simp only [N]; rw [hDcard]; push_cast; ring
  rw [← hDN]
  exact main
