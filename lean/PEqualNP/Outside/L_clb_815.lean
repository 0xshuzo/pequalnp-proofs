import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_815

open PEqualNP.CircuitLowerBounds

abbrev Lit (n : ℕ) := Fin n × Bool
abbrev Term (n : ℕ) := List (Lit n)
abbrev DNF (n : ℕ) := List (Term n)
abbrev Restr (n : ℕ) := Fin n → Option Bool

def evalLit {n : ℕ} (x : Fin n → Bool) (p : Lit n) : Bool :=
  x p.1 == p.2

def evalTerm {n : ℕ} (x : Fin n → Bool) (T : Term n) : Bool :=
  T.all (evalLit x)

def evalDNF {n : ℕ} (x : Fin n → Bool) (F : DNF n) : Bool :=
  F.any (evalTerm x)

def Term.Valid {n : ℕ} (w : ℕ) (T : Term n) : Prop :=
  T.length ≤ w ∧ (T.map Prod.fst).Nodup

def DNF.Valid {n : ℕ} (w : ℕ) (F : DNF n) : Prop :=
  ∀ T ∈ F, T.Valid w

def freeSet {n : ℕ} (ρ : Restr n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => ρ i = none)

def trueSet {n : ℕ} (ρ : Restr n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => ρ i = some true)

def falseSet {n : ℕ} (ρ : Restr n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => ρ i = some false)

def freeCount {n : ℕ} (ρ : Restr n) : ℕ := (freeSet ρ).card
def trueCount {n : ℕ} (ρ : Restr n) : ℕ := (trueSet ρ).card
def falseCount {n : ℕ} (ρ : Restr n) : ℕ := (falseSet ρ).card

def R (n l a b : ℕ) : Finset (Restr n) :=
  Finset.univ.filter (fun ρ => freeCount ρ = l ∧ trueCount ρ = a ∧ falseCount ρ = b)

def Agrees {n : ℕ} (ρ : Restr n) (x : Fin n → Bool) : Prop :=
  ∀ i b, ρ i = some b → x i = b

def plug {n l : ℕ} (ρ : Restr n) (e : {i : Fin n // ρ i = none} ≃ Fin l)
    (y : Fin l → Bool) (i : Fin n) : Bool :=
  if h : ρ i = none then y (e ⟨i, h⟩) else (ρ i).getD false

lemma plug_some {n l : ℕ} (ρ : Restr n) (e : {i : Fin n // ρ i = none} ≃ Fin l)
    (y : Fin l → Bool) (i : Fin n) (b : Bool) (h : ρ i = some b) :
    plug ρ e y i = b := by
  unfold plug
  split_ifs with h'
  · rw [h] at h'; simp at h'
  · rw [h]; rfl

lemma plug_none {n l : ℕ} (ρ : Restr n) (e : {i : Fin n // ρ i = none} ≃ Fin l)
    (y : Fin l → Bool) (i : Fin n) (h : ρ i = none) :
    plug ρ e y i = y (e ⟨i, h⟩) := by
  unfold plug
  simp [h]

lemma plug_agrees {n l : ℕ} (ρ : Restr n) (e : {i : Fin n // ρ i = none} ≃ Fin l)
    (y : Fin l → Bool) : Agrees ρ (plug ρ e y) :=
  fun i b h => plug_some ρ e y i b h

lemma plug_card_true {n l : ℕ} (ρ : Restr n) (e : {i : Fin n // ρ i = none} ≃ Fin l)
    (y : Fin l → Bool) :
    (Finset.univ.filter (fun i : Fin n => plug ρ e y i = true)).card =
      trueCount ρ + (Finset.univ.filter (fun j : Fin l => y j = true)).card := by
  have hpart :
      Finset.univ.filter (fun i : Fin n => plug ρ e y i = true) =
        trueSet ρ ∪ (freeSet ρ).filter (fun i => plug ρ e y i = true) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, trueSet, freeSet]
    cases h : ρ i with
    | none => simp
    | some b =>
      rw [plug_some ρ e y i b h]
      cases b <;> simp
  have hdisj : Disjoint (trueSet ρ) ((freeSet ρ).filter (fun i => plug ρ e y i = true)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [trueSet, freeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    rw [hi1] at hi2
    simp at hi2
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  congr 1
  apply Finset.card_bij (fun i hi => e ⟨i, (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2⟩)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hplug := hi.2
    rw [plug_none ρ e y i hi.1] at hplug
    exact hplug
  · intro i₁ _ i₂ _ heq
    exact congrArg Subtype.val (e.injective heq)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨(e.symm j).1, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨(e.symm j).2, ?_⟩
      rw [plug_none ρ e y (e.symm j).1 (e.symm j).2]
      simp [hj]
    · simp

def termFalsified {n : ℕ} (T : Term n) (ρ : Restr n) : Bool :=
  T.any (fun p => ρ p.1 == some (!p.2))

lemma termFalsified_iff {n : ℕ} (T : Term n) (ρ : Restr n) :
    termFalsified T ρ = true ↔ ∃ p ∈ T, ρ p.1 = some (!p.2) := by
  simp [termFalsified]

lemma evalTerm_false_of_falsified {n : ℕ} (T : Term n) (ρ : Restr n) (x : Fin n → Bool)
    (hagr : Agrees ρ x) (hf : termFalsified T ρ = true) :
    evalTerm x T = false := by
  rw [termFalsified_iff] at hf
  rcases hf with ⟨⟨v, b⟩, hmem, hρ⟩
  have hxv : x v = !b := hagr v (!b) hρ
  simp only [evalTerm, List.all_eq_false]
  refine ⟨(v, b), hmem, ?_⟩
  simp [evalLit, hxv]

lemma evalTerm_true_of_no_free {n : ℕ} (T : Term n) (ρ : Restr n) (x : Fin n → Bool)
    (hagr : Agrees ρ x) (hnf : termFalsified T ρ = false)
    (hfree : T.filter (fun p => (ρ p.1).isNone) = []) :
    evalTerm x T = true := by
  simp only [evalTerm, List.all_eq_true]
  intro ⟨v, b⟩ hmem
  cases hρ : ρ v with
  | none =>
    have : (v, b) ∈ T.filter (fun p => (ρ p.1).isNone) := by
      simp [List.mem_filter, hmem, hρ]
    rw [hfree] at this
    exact False.elim (List.not_mem_nil this)
  | some c =>
    have hc : c = b := by
      by_contra hne
      have hcb : c = !b := by cases c <;> cases b <;> first | rfl | exact absurd rfl hne
      have hf : termFalsified T ρ = true := by
        rw [termFalsified_iff]
        exact ⟨(v, b), hmem, by rw [hρ, hcb]⟩
      rw [hf] at hnf
      exact Bool.noConfusion hnf
    have hxv : x v = b := hagr v b (by rw [hρ, hc])
    simp [evalLit, hxv]

def restrictTerm {n l : ℕ} (ρ : Restr n) (e : {i : Fin n // ρ i = none} ≃ Fin l)
    (T : Term n) : Term l :=
  T.filterMap (fun p => if h : ρ p.1 = none then some (e ⟨p.1, h⟩, p.2) else none)

def restrictDNF {n l : ℕ} (ρ : Restr n) (e : {i : Fin n // ρ i = none} ≃ Fin l)
    (F : DNF n) : DNF l :=
  (F.filter (fun T => !termFalsified T ρ)).map (restrictTerm ρ e)

lemma restrictTerm_valid {n l w : ℕ} (ρ : Restr n) (e : {i : Fin n // ρ i = none} ≃ Fin l)
    (T : Term n) (hT : T.Valid w) :
    (restrictTerm ρ e T).Valid w := by
  rcases hT with ⟨hlen, hnodup⟩
  constructor
  · exact le_trans (List.length_filterMap_le _ _) hlen
  · clear hlen
    induction T with
    | nil => simp [restrictTerm]
    | cons p ps ih =>
      simp only [List.map_cons, List.nodup_cons] at hnodup
      rcases hnodup with ⟨hnotmem, hnodup_ps⟩
      simp only [restrictTerm, List.filterMap_cons]
      by_cases hρ : ρ p.1 = none
      · simp only [hρ, ↓reduceDIte, List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnodup_ps⟩
        intro hmem
        simp only [List.mem_map, List.mem_filterMap] at hmem
        rcases hmem with ⟨q, ⟨r, hr, hr_eq⟩, hq_eq⟩
        by_cases hρr : ρ r.1 = none
        · simp only [hρr, ↓reduceDIte, Option.some.injEq] at hr_eq
          subst hr_eq
          simp only at hq_eq
          have hval : r.1 = p.1 := congrArg Subtype.val (e.injective hq_eq)
          exact hnotmem (List.mem_map.mpr ⟨r, hr, hval⟩)
        · simp only [hρr, ↓reduceDIte] at hr_eq
          simp at hr_eq
      · simp only [hρ, ↓reduceDIte]
        exact ih hnodup_ps

lemma restrictDNF_valid {n l w : ℕ} (ρ : Restr n) (e : {i : Fin n // ρ i = none} ≃ Fin l)
    (F : DNF n) (hF : F.Valid w) :
    (restrictDNF ρ e F).Valid w := by
  intro T' hT'
  simp only [restrictDNF, List.mem_map, List.mem_filter] at hT'
  rcases hT' with ⟨T, ⟨hTF, _⟩, rfl⟩
  exact restrictTerm_valid ρ e T (hF T hTF)

lemma evalTerm_restrictTerm {n l : ℕ} (ρ : Restr n) (e : {i : Fin n // ρ i = none} ≃ Fin l)
    (T : Term n) (hnf : termFalsified T ρ = false) (y : Fin l → Bool) :
    evalTerm y (restrictTerm ρ e T) = evalTerm (plug ρ e y) T := by
  apply Bool.eq_iff_iff.mpr
  simp only [evalTerm, List.all_eq_true, restrictTerm, List.mem_filterMap]
  constructor
  · intro h ⟨v, b⟩ hmem
    cases hρ : ρ v with
    | none =>
      have h1 := h (e ⟨v, hρ⟩, b) ⟨(v, b), hmem, by simp [hρ]⟩
      simpa [evalLit, plug_none ρ e y v hρ] using h1
    | some c =>
      have hc : c = b := by
        by_contra hne
        have hcb : c = !b := by cases c <;> cases b <;> first | rfl | exact absurd rfl hne
        have hf : termFalsified T ρ = true := by
          rw [termFalsified_iff]
          exact ⟨(v, b), hmem, by rw [hρ, hcb]⟩
        rw [hf] at hnf
        exact Bool.noConfusion hnf
      rw [evalLit, plug_some ρ e y v c hρ, hc]
      simp
  · intro h q ⟨⟨v, b⟩, hmem, hq⟩
    by_cases hρ : ρ v = none
    · simp only [hρ, ↓reduceDIte, Option.some.injEq] at hq
      subst hq
      have h1 := h (v, b) hmem
      simpa [evalLit, plug_none ρ e y v hρ] using h1
    · simp only [hρ, ↓reduceDIte] at hq
      simp at hq

lemma evalDNF_restrictDNF {n l : ℕ} (ρ : Restr n) (e : {i : Fin n // ρ i = none} ≃ Fin l)
    (F : DNF n) (y : Fin l → Bool) :
    evalDNF y (restrictDNF ρ e F) = evalDNF (plug ρ e y) F := by
  apply Bool.eq_iff_iff.mpr
  simp only [evalDNF, List.any_eq_true, restrictDNF, List.mem_map, List.mem_filter, Bool.not_eq_true']
  constructor
  · rintro ⟨T', ⟨T, ⟨hTF, hnf⟩, rfl⟩, heval⟩
    rw [evalTerm_restrictTerm ρ e T hnf y] at heval
    exact ⟨T, hTF, heval⟩
  · rintro ⟨T, hTF, heval⟩
    have hnf : termFalsified T ρ = false := by
      by_contra h
      have hf : termFalsified T ρ = true := by cases h' : termFalsified T ρ <;> simp_all
      have hfalse := evalTerm_false_of_falsified T ρ (plug ρ e y) (plug_agrees ρ e y) hf
      rw [hfalse] at heval
      exact Bool.noConfusion heval
    refine ⟨restrictTerm ρ e T, ⟨T, ⟨hTF, hnf⟩, rfl⟩, ?_⟩
    rw [evalTerm_restrictTerm ρ e T hnf y]
    exact heval

inductive DTree (n : ℕ) where
  | leaf (val : Bool)
  | branch (var : Fin n) (tTrue tFalse : DTree n)

def DTree.eval {n : ℕ} : DTree n → (Fin n → Bool) → Bool
  | DTree.leaf b, _ => b
  | DTree.branch v t1 t0, x => if x v then t1.eval x else t0.eval x

def DTree.depth {n : ℕ} : DTree n → ℕ
  | DTree.leaf _ => 0
  | DTree.branch _ t1 t0 => 1 + max t1.depth t0.depth

def DTree.negate {n : ℕ} : DTree n → DTree n
  | DTree.leaf b => DTree.leaf (!b)
  | DTree.branch v t1 t0 => DTree.branch v t1.negate t0.negate

def DTree.UsesOnly {n : ℕ} (P : Fin n → Prop) : DTree n → Prop
  | DTree.leaf _ => True
  | DTree.branch v t1 t0 => P v ∧ t1.UsesOnly P ∧ t0.UsesOnly P

def DTree.NoRepeat {n : ℕ} : DTree n → Prop
  | DTree.leaf _ => True
  | DTree.branch v t1 t0 =>
    t1.UsesOnly (fun u => u ≠ v) ∧ t0.UsesOnly (fun u => u ≠ v) ∧ t1.NoRepeat ∧ t0.NoRepeat

lemma DTree.eval_negate {n : ℕ} (dt : DTree n) (x : Fin n → Bool) :
    dt.negate.eval x = !(dt.eval x) := by
  induction dt with
  | leaf b => rfl
  | branch v t1 t0 ih1 ih0 =>
    simp only [DTree.negate, DTree.eval]
    split <;> simp [ih1, ih0]

lemma DTree.depth_negate {n : ℕ} (dt : DTree n) : dt.negate.depth = dt.depth := by
  induction dt with
  | leaf b => rfl
  | branch v t1 t0 ih1 ih0 => simp [DTree.negate, DTree.depth, ih1, ih0]

lemma DTree.usesOnly_negate {n : ℕ} {P : Fin n → Prop} (dt : DTree n) :
    dt.negate.UsesOnly P ↔ dt.UsesOnly P := by
  induction dt with
  | leaf b => rfl
  | branch v t1 t0 ih1 ih0 => simp [DTree.negate, DTree.UsesOnly, ih1, ih0]

lemma DTree.noRepeat_negate {n : ℕ} (dt : DTree n) (h : dt.NoRepeat) : dt.negate.NoRepeat := by
  induction dt with
  | leaf b => trivial
  | branch v t1 t0 ih1 ih0 =>
    rcases h with ⟨hu1, hu0, hn1, hn0⟩
    exact ⟨(DTree.usesOnly_negate t1).mpr hu1, (DTree.usesOnly_negate t0).mpr hu0, ih1 hn1, ih0 hn0⟩

def DTree.toDNF {n : ℕ} : DTree n → DNF n
  | DTree.leaf true => [[]]
  | DTree.leaf false => []
  | DTree.branch v t1 t0 =>
    t1.toDNF.map (fun T => (v, true) :: T) ++ t0.toDNF.map (fun T => (v, false) :: T)

lemma DTree.eval_toDNF {n : ℕ} (dt : DTree n) (x : Fin n → Bool) :
    evalDNF x dt.toDNF = dt.eval x := by
  induction dt with
  | leaf b => cases b <;> simp [DTree.toDNF, evalDNF, evalTerm, DTree.eval]
  | branch v t1 t0 ih1 ih0 =>
    simp only [DTree.toDNF, DTree.eval, evalDNF, List.any_append, List.any_map]
    cases hv : x v
    · have h1 : t1.toDNF.any (evalTerm x ∘ fun T => (v, true) :: T) = false := by
        simp [List.any_eq_false, Function.comp_def, evalTerm, evalLit, hv]
      have h0 : t0.toDNF.any (evalTerm x ∘ fun T => (v, false) :: T) = evalDNF x t0.toDNF := by
        simp [evalDNF, Function.comp_def, evalTerm, evalLit, hv]
        rfl
      simp [h1, h0, ih0]
    · have h1 : t1.toDNF.any (evalTerm x ∘ fun T => (v, true) :: T) = evalDNF x t1.toDNF := by
        simp [evalDNF, Function.comp_def, evalTerm, evalLit, hv]
        rfl
      have h0 : t0.toDNF.any (evalTerm x ∘ fun T => (v, false) :: T) = false := by
        simp [List.any_eq_false, Function.comp_def, evalTerm, evalLit, hv]
      simp [h1, h0, ih1]

lemma DTree.toDNF_vars {n : ℕ} {P : Fin n → Prop} (dt : DTree n) (h : dt.UsesOnly P) :
    ∀ T ∈ dt.toDNF, ∀ p ∈ T, P p.1 := by
  induction dt with
  | leaf b => cases b <;> simp [DTree.toDNF]
  | branch v t1 t0 ih1 ih0 =>
    rcases h with ⟨hv, h1, h0⟩
    intro T hT
    simp only [DTree.toDNF, List.mem_append, List.mem_map] at hT
    rcases hT with ⟨T1, hT1, rfl⟩ | ⟨T0, hT0, rfl⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hv
      · exact ih1 h1 T1 hT1 p hp'
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hv
      · exact ih0 h0 T0 hT0 p hp'

lemma DTree.toDNF_valid {n : ℕ} (dt : DTree n) (hnr : dt.NoRepeat) :
    dt.toDNF.Valid dt.depth := by
  induction dt with
  | leaf b => cases b <;> simp [DTree.toDNF, DNF.Valid, Term.Valid, DTree.depth]
  | branch v t1 t0 ih1 ih0 =>
    rcases hnr with ⟨hu1, hu0, hn1, hn0⟩
    intro T hT
    simp only [DTree.toDNF, List.mem_append, List.mem_map] at hT
    rcases hT with ⟨T1, hT1, rfl⟩ | ⟨T0, hT0, rfl⟩
    · have ⟨hlen, hnd⟩ := ih1 hn1 T1 hT1
      refine ⟨?_, ?_⟩
      · simp only [List.length_cons, DTree.depth]
        omega
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, hnd⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨p, hp, hpv⟩
        exact DTree.toDNF_vars t1 hu1 T1 hT1 p hp hpv
    · have ⟨hlen, hnd⟩ := ih0 hn0 T0 hT0
      refine ⟨?_, ?_⟩
      · simp only [List.length_cons, DTree.depth]
        omega
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, hnd⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨p, hp, hpv⟩
        exact DTree.toDNF_vars t0 hu0 T0 hT0 p hp hpv

def DTree.reindex {n l : ℕ} (ρ : Restr n) (e : {i : Fin n // ρ i = none} ≃ Fin l) :
    (dt : DTree n) → dt.UsesOnly (fun i => ρ i = none) → DTree l
  | DTree.leaf b, _ => DTree.leaf b
  | DTree.branch v t1 t0, ⟨hv, h1, h0⟩ =>
    DTree.branch (e ⟨v, hv⟩) (t1.reindex ρ e h1) (t0.reindex ρ e h0)

lemma DTree.eval_reindex {n l : ℕ} (ρ : Restr n) (e : {i : Fin n // ρ i = none} ≃ Fin l)
    (dt : DTree n) (h : dt.UsesOnly (fun i => ρ i = none)) (y : Fin l → Bool) :
    (dt.reindex ρ e h).eval y = dt.eval (plug ρ e y) := by
  induction dt with
  | leaf b => rfl
  | branch v t1 t0 ih1 ih0 =>
    rcases h with ⟨hv, h1, h0⟩
    simp only [DTree.reindex, DTree.eval, plug_none ρ e y v hv]
    split <;> simp [ih1 h1, ih0 h0]

lemma DTree.depth_reindex {n l : ℕ} (ρ : Restr n) (e : {i : Fin n // ρ i = none} ≃ Fin l)
    (dt : DTree n) (h : dt.UsesOnly (fun i => ρ i = none)) :
    (dt.reindex ρ e h).depth = dt.depth := by
  induction dt with
  | leaf b => rfl
  | branch v t1 t0 ih1 ih0 =>
    rcases h with ⟨hv, h1, h0⟩
    simp [DTree.reindex, DTree.depth, ih1 h1, ih0 h0]

lemma DTree.usesOnly_reindex {n l : ℕ} (ρ : Restr n) (e : {i : Fin n // ρ i = none} ≃ Fin l)
    {P : Fin l → Prop} (dt : DTree n) (h : dt.UsesOnly (fun i => ρ i = none))
    (hP : dt.UsesOnly (fun i => ∀ hi : ρ i = none, P (e ⟨i, hi⟩))) :
    (dt.reindex ρ e h).UsesOnly P := by
  induction dt with
  | leaf b => trivial
  | branch v t1 t0 ih1 ih0 =>
    rcases h with ⟨hv, h1, h0⟩
    rcases hP with ⟨hvP, h1P, h0P⟩
    exact ⟨hvP hv, ih1 h1 h1P, ih0 h0 h0P⟩

lemma DTree.usesOnly_mono {n : ℕ} {P Q : Fin n → Prop} (hPQ : ∀ i, P i → Q i)
    (dt : DTree n) (h : dt.UsesOnly P) : dt.UsesOnly Q := by
  induction dt with
  | leaf b => trivial
  | branch v t1 t0 ih1 ih0 =>
    rcases h with ⟨hv, h1, h0⟩
    exact ⟨hPQ v hv, ih1 h1, ih0 h0⟩

lemma DTree.noRepeat_reindex {n l : ℕ} (ρ : Restr n) (e : {i : Fin n // ρ i = none} ≃ Fin l)
    (dt : DTree n) (h : dt.UsesOnly (fun i => ρ i = none)) (hnr : dt.NoRepeat) :
    (dt.reindex ρ e h).NoRepeat := by
  induction dt with
  | leaf b => trivial
  | branch v t1 t0 ih1 ih0 =>
    rcases h with ⟨hv, h1, h0⟩
    rcases hnr with ⟨hu1, hu0, hn1, hn0⟩
    refine ⟨?_, ?_, ih1 h1 hn1, ih0 h0 hn0⟩
    · apply DTree.usesOnly_reindex ρ e t1 h1
      exact DTree.usesOnly_mono (fun u hu hu' heq => hu (congrArg Subtype.val (e.injective heq))) t1 hu1
    · apply DTree.usesOnly_reindex ρ e t0 h0
      exact DTree.usesOnly_mono (fun u hu hu' heq => hu (congrArg Subtype.val (e.injective heq))) t0 hu0

def branchList {n : ℕ} : List (Fin n) → (Restr n → DTree n) → Restr n → DTree n
  | [], cont, ρ => cont ρ
  | v :: vs, cont, ρ =>
    DTree.branch v
      (branchList vs cont (Function.update ρ v (some true)))
      (branchList vs cont (Function.update ρ v (some false)))

def cdtAux {n : ℕ} (F : DNF n) : ℕ → Restr n → DTree n
  | 0, ρ =>
    match F.find? (fun T => !termFalsified T ρ) with
    | none => DTree.leaf false
    | some _ => DTree.leaf true
  | fuel + 1, ρ =>
    match F.find? (fun T => !termFalsified T ρ) with
    | none => DTree.leaf false
    | some T =>
      let vs := (T.filter (fun p => (ρ p.1).isNone)).map Prod.fst
      match vs with
      | [] => DTree.leaf true
      | _ :: _ => branchList vs (fun ρ' => cdtAux F fuel ρ') ρ

def cdt {n : ℕ} (F : DNF n) (ρ : Restr n) : DTree n :=
  cdtAux F (freeCount ρ) ρ

lemma agrees_update {n : ℕ} {ρ : Restr n} {x : Fin n → Bool} {v : Fin n}
    (hagr : Agrees ρ x) : Agrees (Function.update ρ v (some (x v))) x := by
  intro i b h
  by_cases hiv : i = v
  · rw [hiv, Function.update_self] at h
    injection h with hb
    rw [hiv, hb]
  · rw [Function.update_of_ne hiv] at h
    exact hagr i b h

lemma branchList_eval {n : ℕ} (F : DNF n) (vs : List (Fin n)) (cont : Restr n → DTree n)
    (ρ : Restr n) (x : Fin n → Bool) (hagr : Agrees ρ x)
    (hcont : ∀ ρ', Agrees ρ' x → (∀ i, ρ i ≠ none → ρ' i ≠ none) →
      (∀ v ∈ vs, ρ' v ≠ none) → (cont ρ').eval x = evalDNF x F) :
    (branchList vs cont ρ).eval x = evalDNF x F := by
  induction vs generalizing ρ with
  | nil => exact hcont ρ hagr (fun _ h => h) (by simp)
  | cons v vs ih =>
    simp only [branchList, DTree.eval]
    cases hv : x v
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply ih (Function.update ρ v (some false))
      · rw [← hv]; exact agrees_update hagr
      · intro ρ' hagr' hext hvs'
        apply hcont ρ' hagr'
        · intro i hi
          by_cases hiv : i = v
          · rw [hiv]; exact hext v (by simp)
          · exact hext i (by simpa [Function.update_of_ne hiv] using hi)
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact hext u (by simp)
          · exact hvs' u hu'
    · simp only [↓reduceIte]
      apply ih (Function.update ρ v (some true))
      · rw [← hv]; exact agrees_update hagr
      · intro ρ' hagr' hext hvs'
        apply hcont ρ' hagr'
        · intro i hi
          by_cases hiv : i = v
          · rw [hiv]; exact hext v (by simp)
          · exact hext i (by simpa [Function.update_of_ne hiv] using hi)
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact hext u (by simp)
          · exact hvs' u hu'

lemma cdtAux_eval {n : ℕ} (F : DNF n) (fuel : ℕ) (ρ : Restr n) (x : Fin n → Bool)
    (hfuel : freeCount ρ ≤ fuel) (hagr : Agrees ρ x) :
    (cdtAux F fuel ρ).eval x = evalDNF x F := by
  induction fuel generalizing ρ with
  | zero =>
    have hfc0 : freeCount ρ = 0 := Nat.eq_zero_of_le_zero hfuel
    have hnone : ∀ i : Fin n, ρ i ≠ none := by
      intro i hi
      have hmem : i ∈ freeSet ρ := by simp [freeSet, hi]
      have hpos : 0 < freeCount ρ := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    simp only [cdtAux]
    cases hfind : F.find? (fun T => !termFalsified T ρ) with
    | none =>
      simp only [DTree.eval, evalDNF]
      symm
      rw [List.any_eq_false]
      intro T hTF
      have hnot := List.find?_eq_none.mp hfind T hTF
      have hf : termFalsified T ρ = true := by cases h' : termFalsified T ρ <;> simp_all
      rw [evalTerm_false_of_falsified T ρ x hagr hf]
      simp
    | some T =>
      simp only [DTree.eval, evalDNF]
      symm
      rw [List.any_eq_true]
      have hTF : T ∈ F := List.mem_of_find?_eq_some hfind
      have hnf : termFalsified T ρ = false := by
        have h1 := List.find?_some hfind
        cases h' : termFalsified T ρ <;> simp_all
      have hfilter : T.filter (fun p => (ρ p.1).isNone) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p _
        cases hρ : ρ p.1 with
        | none => exact absurd hρ (hnone p.1)
        | some _ => simp
      exact ⟨T, hTF, evalTerm_true_of_no_free T ρ x hagr hnf hfilter⟩
  | succ fuel ih =>
    simp only [cdtAux]
    cases hfind : F.find? (fun T => !termFalsified T ρ) with
    | none =>
      simp only [DTree.eval, evalDNF]
      symm
      rw [List.any_eq_false]
      intro T hTF
      have hnot := List.find?_eq_none.mp hfind T hTF
      have hf : termFalsified T ρ = true := by cases h' : termFalsified T ρ <;> simp_all
      rw [evalTerm_false_of_falsified T ρ x hagr hf]
      simp
    | some T =>
      simp only
      have hTF : T ∈ F := List.mem_of_find?_eq_some hfind
      have hnf : termFalsified T ρ = false := by
        have h1 := List.find?_some hfind
        cases h' : termFalsified T ρ <;> simp_all
      cases hvs : (T.filter (fun p => (ρ p.1).isNone)).map Prod.fst with
      | nil =>
        have hfilter : T.filter (fun p => (ρ p.1).isNone) = [] := by
          cases hf : T.filter (fun p => (ρ p.1).isNone) with
          | nil => rfl
          | cons a as => simp [hf] at hvs
        simp only [DTree.eval, evalDNF]
        symm
        rw [List.any_eq_true]
        exact ⟨T, hTF, evalTerm_true_of_no_free T ρ x hagr hnf hfilter⟩
      | cons v vs' =>
        have hv_none : ρ v = none := by
          have hv_mem : v ∈ (T.filter (fun p => (ρ p.1).isNone)).map Prod.fst := by
            rw [hvs]; simp
          rcases List.mem_map.mp hv_mem with ⟨p, hp, rfl⟩
          rw [List.mem_filter] at hp
          exact Option.isNone_iff_eq_none.mp hp.2
        simp only
        apply branchList_eval F (v :: vs') (fun ρ' => cdtAux F fuel ρ') ρ x hagr
        intro ρ' hagr' hext hvs'
        apply ih ρ' _ hagr'
        have hsub : freeSet ρ' ⊆ (freeSet ρ).erase v := by
          intro i hi
          simp only [freeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hi ⊢
          refine ⟨?_, ?_⟩
          · intro hiv
            rw [hiv] at hi
            exact hvs' v (by simp) hi
          · by_contra hne
            exact hext i hne hi
        have hle1 : freeCount ρ' ≤ ((freeSet ρ).erase v).card := Finset.card_le_card hsub
        have hmem : v ∈ freeSet ρ := by simp [freeSet, hv_none]
        have hcard := Finset.card_erase_add_one hmem
        unfold freeCount at hfuel hle1 ⊢
        omega

lemma branchList_usesOnly {n : ℕ} (vs : List (Fin n)) (cont : Restr n → DTree n)
    (ρ : Restr n) (P : Fin n → Prop)
    (hvs : ∀ v ∈ vs, P v)
    (hcont : ∀ ρ', (∀ i, ρ i ≠ none → ρ' i ≠ none) → (∀ v ∈ vs, ρ' v ≠ none) →
      (cont ρ').UsesOnly P) :
    (branchList vs cont ρ).UsesOnly P := by
  induction vs generalizing ρ with
  | nil => exact hcont ρ (fun _ h => h) (by simp)
  | cons v vs ih =>
    refine ⟨hvs v (by simp), ?_, ?_⟩
    · apply ih (Function.update ρ v (some true)) (fun u hu => hvs u (List.mem_cons_of_mem _ hu))
      intro ρ' hext hvs'
      apply hcont ρ'
      · intro i hi
        by_cases hiv : i = v
        · rw [hiv]; exact hext v (by simp)
        · exact hext i (by simpa [Function.update_of_ne hiv] using hi)
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hext u (by simp)
        · exact hvs' u hu'
    · apply ih (Function.update ρ v (some false)) (fun u hu => hvs u (List.mem_cons_of_mem _ hu))
      intro ρ' hext hvs'
      apply hcont ρ'
      · intro i hi
        by_cases hiv : i = v
        · rw [hiv]; exact hext v (by simp)
        · exact hext i (by simpa [Function.update_of_ne hiv] using hi)
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hext u (by simp)
        · exact hvs' u hu'

lemma cdtAux_usesOnly {n : ℕ} (F : DNF n) (fuel : ℕ) (ρ : Restr n) :
    (cdtAux F fuel ρ).UsesOnly (fun i => ρ i = none) := by
  induction fuel generalizing ρ with
  | zero =>
    simp only [cdtAux]
    cases F.find? (fun T => !termFalsified T ρ) <;> trivial
  | succ fuel ih =>
    simp only [cdtAux]
    cases hfind : F.find? (fun T => !termFalsified T ρ) with
    | none => trivial
    | some T =>
      simp only
      cases hvs : (T.filter (fun p => (ρ p.1).isNone)).map Prod.fst with
      | nil => simp only; trivial
      | cons v vs' =>
        simp only
        apply branchList_usesOnly (v :: vs') (fun ρ' => cdtAux F fuel ρ') ρ
        · intro u hu
          rw [← hvs] at hu
          rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩
          rw [List.mem_filter] at hp
          exact Option.isNone_iff_eq_none.mp hp.2
        · intro ρ' hext _
          apply DTree.usesOnly_mono _ (cdtAux F fuel ρ') (ih ρ')
          intro i hi
          by_contra hne
          exact hext i hne hi

lemma branchList_noRepeat {n : ℕ} (vs : List (Fin n)) (cont : Restr n → DTree n)
    (ρ : Restr n) (hnd : vs.Nodup)
    (hcont_u : ∀ ρ', (∀ i, ρ i ≠ none → ρ' i ≠ none) → (∀ v ∈ vs, ρ' v ≠ none) →
      (cont ρ').UsesOnly (fun i => ρ' i = none))
    (hcont_nr : ∀ ρ', (∀ i, ρ i ≠ none → ρ' i ≠ none) → (∀ v ∈ vs, ρ' v ≠ none) →
      (cont ρ').NoRepeat) :
    (branchList vs cont ρ).NoRepeat := by
  induction vs generalizing ρ with
  | nil => exact hcont_nr ρ (fun _ h => h) (by simp)
  | cons v vs ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hv_notmem, hnd_vs⟩
    have h1 : ∀ b : Bool,
        (branchList vs cont (Function.update ρ v (some b))).UsesOnly (fun u => u ≠ v) := by
      intro b
      apply branchList_usesOnly vs cont (Function.update ρ v (some b))
      · intro u hu heq; rw [heq] at hu; exact hv_notmem hu
      · intro ρ' hext hvs'
        apply DTree.usesOnly_mono (P := fun i => ρ' i = none)
        · intro u hu heq; rw [heq] at hu; exact hext v (by simp) hu
        · apply hcont_u ρ'
          · intro i hi
            by_cases hiv : i = v
            · rw [hiv]; exact hext v (by simp)
            · exact hext i (by simpa [Function.update_of_ne hiv] using hi)
          · intro u hu
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact hext u (by simp)
            · exact hvs' u hu'
    have h2 : ∀ b : Bool, (branchList vs cont (Function.update ρ v (some b))).NoRepeat := by
      intro b
      apply ih (Function.update ρ v (some b)) hnd_vs
      · intro ρ' hext hvs'
        apply hcont_u ρ'
        · intro i hi
          by_cases hiv : i = v
          · rw [hiv]; exact hext v (by simp)
          · exact hext i (by simpa [Function.update_of_ne hiv] using hi)
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact hext u (by simp)
          · exact hvs' u hu'
      · intro ρ' hext hvs'
        apply hcont_nr ρ'
        · intro i hi
          by_cases hiv : i = v
          · rw [hiv]; exact hext v (by simp)
          · exact hext i (by simpa [Function.update_of_ne hiv] using hi)
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact hext u (by simp)
          · exact hvs' u hu'
    exact ⟨h1 true, h1 false, h2 true, h2 false⟩

lemma cdtAux_noRepeat {n w : ℕ} (F : DNF n) (hF : F.Valid w) (fuel : ℕ) (ρ : Restr n) :
    (cdtAux F fuel ρ).NoRepeat := by
  induction fuel generalizing ρ with
  | zero =>
    simp only [cdtAux]
    cases F.find? (fun T => !termFalsified T ρ) <;> trivial
  | succ fuel ih =>
    simp only [cdtAux]
    cases hfind : F.find? (fun T => !termFalsified T ρ) with
    | none => trivial
    | some T =>
      have hTF : T ∈ F := List.mem_of_find?_eq_some hfind
      have hTnd : (T.map Prod.fst).Nodup := (hF T hTF).2
      simp only
      cases hvs : (T.filter (fun p => (ρ p.1).isNone)).map Prod.fst with
      | nil => simp only; trivial
      | cons v vs' =>
        simp only
        have hnd : (v :: vs').Nodup := by
          rw [← hvs]
          exact hTnd.sublist ((List.filter_sublist).map Prod.fst)
        exact branchList_noRepeat (v :: vs') (fun ρ' => cdtAux F fuel ρ') ρ hnd
          (fun ρ' _ _ => cdtAux_usesOnly F fuel ρ')
          (fun ρ' _ _ => ih ρ')

lemma R_card_eq_choose (n l a b : ℕ) (hsum : l + a + b = n) :
    (R n l a b).card = n.choose l * (n - l).choose a := by
  let S := ((Finset.univ : Finset (Fin n)).powersetCard l).sigma
    (fun A => Aᶜ.powersetCard a)
  have hS : S.card = n.choose l * (n - l).choose a := by
    rw [Finset.card_sigma]
    have hconst : ∀ A ∈ (Finset.univ : Finset (Fin n)).powersetCard l,
        (Aᶜ.powersetCard a).card = (n - l).choose a := by
      intro A hA
      rw [Finset.mem_powersetCard] at hA
      rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin, hA.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← hS]
  apply Finset.card_bij (fun ρ _ => ⟨freeSet ρ, trueSet ρ⟩)
  · intro ρ hρ
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
    rcases hρ with ⟨hl, ha, _⟩
    simp only [S, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    refine ⟨hl, ?_, ha⟩
    intro i hi
    simp only [trueSet, freeSet, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [hi]
    simp
  · intro ρ₁ hρ₁ ρ₂ hρ₂ heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨hfree, htrue⟩
    funext i
    have h1 : ρ₁ i = none ↔ ρ₂ i = none := by
      have := Finset.ext_iff.mp hfree i
      simpa [freeSet] using this
    have h2 : ρ₁ i = some true ↔ ρ₂ i = some true := by
      have := Finset.ext_iff.mp htrue i
      simpa [trueSet] using this
    cases hρ₁i : ρ₁ i with
    | none => exact (h1.mp hρ₁i).symm
    | some b1 =>
      cases b1
      · cases hρ₂i : ρ₂ i with
        | none => exact absurd (h1.mpr hρ₂i) (by simp [hρ₁i])
        | some b2 =>
          cases b2
          · rfl
          · exact absurd (h2.mpr hρ₂i) (by simp [hρ₁i])
      · exact (h2.mp hρ₁i).symm
  · intro ⟨A, B⟩ hAB
    simp only [S, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hAB
    rcases hAB with ⟨hAl, hBA, hBa⟩
    let ρ : Restr n := fun i => if i ∈ A then none else if i ∈ B then some true else some false
    have hfree : freeSet ρ = A := by
      ext i
      simp only [freeSet, Finset.mem_filter, Finset.mem_univ, true_and, ρ]
      split_ifs <;> simp_all
    have htrue : trueSet ρ = B := by
      ext i
      simp only [trueSet, Finset.mem_filter, Finset.mem_univ, true_and, ρ]
      by_cases hiA : i ∈ A
      · have hiB : i ∉ B := fun h => by
          have := Finset.mem_compl.mp (hBA h)
          exact this hiA
        simp [hiA, hiB]
      · simp only [hiA, ↓reduceIte]
        split_ifs with hiB
        · simp [hiB]
        · simp [hiB]
    have hfalse : falseSet ρ = (A ∪ B)ᶜ := by
      ext i
      simp only [falseSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
        Finset.mem_union, not_or, ρ]
      split_ifs <;> simp_all
    have hdisjAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro i hiA hiB
      exact (Finset.mem_compl.mp (hBA hiB)) hiA
    have hb : falseCount ρ = b := by
      unfold falseCount
      rw [hfalse, Finset.card_compl, Finset.card_union_of_disjoint hdisjAB,
        Fintype.card_fin, hAl, hBa]
      omega
    refine ⟨ρ, ?_, ?_⟩
    · simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by unfold freeCount; rw [hfree, hAl], by unfold trueCount; rw [htrue, hBa], hb⟩
    · simp [hfree, htrue]

lemma R_card_mul_fact (n l a b : ℕ) (hsum : l + a + b = n) :
    (R n l a b).card * l.factorial * a.factorial * b.factorial = n.factorial := by
  rw [R_card_eq_choose n l a b hsum]
  have h1 : n.choose l * l.factorial * (n - l).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have h2 : (n - l).choose a * a.factorial * b.factorial = (n - l).factorial := by
    have hb : n - l - a = b := by omega
    rw [← hb]
    exact Nat.choose_mul_factorial_mul_factorial (by omega)
  calc
    n.choose l * (n - l).choose a * l.factorial * a.factorial * b.factorial
        = n.choose l * l.factorial * ((n - l).choose a * a.factorial * b.factorial) := by ring
    _ = n.choose l * l.factorial * (n - l).factorial := by rw [h2]
    _ = n.factorial := h1

lemma R_card_pos (n l a b : ℕ) (hsum : l + a + b = n) : 0 < (R n l a b).card := by
  by_contra h
  have h0 : (R n l a b).card = 0 := Nat.eq_zero_of_not_pos h
  have hmul := R_card_mul_fact n l a b hsum
  rw [h0] at hmul
  simp only [zero_mul] at hmul
  exact (Nat.factorial_pos n).ne hmul

lemma fact_le_pow_mul_fact_sub (l k : ℕ) (hk : k ≤ l) :
    l.factorial ≤ l ^ k * (l - k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : l - k = (l - (k + 1)) + 1 := by omega
    have h2 : (l - k).factorial = (l - k) * (l - (k + 1)).factorial := by
      conv_lhs => rw [h1, Nat.factorial_succ]
      rw [← h1]
    calc
      l.factorial ≤ l ^ k * (l - k).factorial := ih (by omega)
      _ = l ^ k * ((l - k) * (l - (k + 1)).factorial) := by rw [h2]
      _ ≤ l ^ k * (l * (l - (k + 1)).factorial) := by
          gcongr
          omega
      _ = l ^ (k + 1) * (l - (k + 1)).factorial := by ring

lemma pow_mul_fact_le_fact_add (M a c : ℕ) (hMa : M ≤ a) :
    M ^ c * a.factorial ≤ (a + c).factorial := by
  induction c with
  | zero => simp
  | succ c ih =>
    calc
      M ^ (c + 1) * a.factorial = M * (M ^ c * a.factorial) := by ring
      _ ≤ (a + c + 1) * (a + c).factorial := Nat.mul_le_mul (by omega) ih
      _ = (a + (c + 1)).factorial := by rw [← add_assoc, Nat.factorial_succ]

lemma R_card_step (n l a b k c : ℕ) (hsum : l + a + b = n) (hk : k ≤ l) (hc : c ≤ k) :
    (min a b) ^ k * (R n (l - k) (a + c) (b + (k - c))).card ≤ l ^ k * (R n l a b).card := by
  set M := min a b
  have hMa : M ≤ a := min_le_left a b
  have hMb : M ≤ b := min_le_right a b
  have hsum' : (l - k) + (a + c) + (b + (k - c)) = n := by omega
  have hF1 := R_card_mul_fact n l a b hsum
  have hF2 := R_card_mul_fact n (l - k) (a + c) (b + (k - c)) hsum'
  have hpos : 0 < l.factorial * a.factorial * b.factorial *
      ((l - k).factorial * (a + c).factorial * (b + (k - c)).factorial) := by positivity
  apply Nat.le_of_mul_le_mul_right _ hpos
  have hA := fact_le_pow_mul_fact_sub l k hk
  have hB := pow_mul_fact_le_fact_add M a c hMa
  have hC := pow_mul_fact_le_fact_add M b (k - c) hMb
  have hprod :
      M ^ c * M ^ (k - c) * (l.factorial * a.factorial * b.factorial) ≤
        l ^ k * ((l - k).factorial * (a + c).factorial * (b + (k - c)).factorial) := by
    calc
      M ^ c * M ^ (k - c) * (l.factorial * a.factorial * b.factorial)
          = l.factorial * (M ^ c * a.factorial) * (M ^ (k - c) * b.factorial) := by ring
      _ ≤ (l ^ k * (l - k).factorial) * (a + c).factorial * (b + (k - c)).factorial := by
          exact Nat.mul_le_mul (Nat.mul_le_mul hA hB) hC
      _ = l ^ k * ((l - k).factorial * (a + c).factorial * (b + (k - c)).factorial) := by ring
  have hMk : M ^ c * M ^ (k - c) = M ^ k := by
    rw [← pow_add, Nat.add_sub_of_le hc]
  rw [hMk] at hprod
  calc
    M ^ k * (R n (l - k) (a + c) (b + (k - c))).card *
        (l.factorial * a.factorial * b.factorial *
          ((l - k).factorial * (a + c).factorial * (b + (k - c)).factorial))
        = (R n (l - k) (a + c) (b + (k - c))).card * (l - k).factorial * (a + c).factorial *
            (b + (k - c)).factorial * (M ^ k * (l.factorial * a.factorial * b.factorial)) := by ring
    _ = n.factorial * (M ^ k * (l.factorial * a.factorial * b.factorial)) := by rw [hF2]
    _ ≤ n.factorial * (l ^ k * ((l - k).factorial * (a + c).factorial * (b + (k - c)).factorial)) :=
        Nat.mul_le_mul_left _ hprod
    _ = (R n l a b).card * l.factorial * a.factorial * b.factorial *
          (l ^ k * ((l - k).factorial * (a + c).factorial * (b + (k - c)).factorial)) := by rw [← hF1]
    _ = l ^ k * (R n l a b).card *
          (l.factorial * a.factorial * b.factorial *
            ((l - k).factorial * (a + c).factorial * (b + (k - c)).factorial)) := by ring

def applyList {n : ℕ} (ρ : Restr n) : List (Fin n × Bool) → Restr n
  | [] => ρ
  | (v, b) :: rest => applyList (Function.update ρ v (some b)) rest

lemma applyList_append {n : ℕ} (ρ : Restr n) (L1 L2 : List (Fin n × Bool)) :
    applyList ρ (L1 ++ L2) = applyList (applyList ρ L1) L2 := by
  induction L1 generalizing ρ with
  | nil => rfl
  | cons p ps ih => exact ih (Function.update ρ p.1 (some p.2))

lemma applyList_not_mem {n : ℕ} (ρ : Restr n) (L : List (Fin n × Bool)) (i : Fin n)
    (hi : i ∉ L.map Prod.fst) : applyList ρ L i = ρ i := by
  induction L generalizing ρ with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hi
    rw [applyList, ih _ hi.2, Function.update_of_ne hi.1]

lemma applyList_mem {n : ℕ} (ρ : Restr n) (L : List (Fin n × Bool))
    (hnd : (L.map Prod.fst).Nodup) (v : Fin n) (b : Bool) (hmem : (v, b) ∈ L) :
    applyList ρ L v = some b := by
  induction L generalizing ρ with
  | nil => simp at hmem
  | cons p ps ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [applyList, applyList_not_mem _ ps v hnd.1, Function.update_self]
    · exact ih _ hnd.2 hmem'

lemma applyList_counts {n : ℕ} (ρ : Restr n) (L : List (Fin n × Bool))
    (hnd : (L.map Prod.fst).Nodup) (hfree : ∀ p ∈ L, ρ p.1 = none) :
    freeCount (applyList ρ L) + L.length = freeCount ρ ∧
    trueCount (applyList ρ L) = trueCount ρ + (L.map Prod.snd).count true ∧
    falseCount (applyList ρ L) = falseCount ρ + (L.map Prod.snd).count false := by
  induction L generalizing ρ with
  | nil => simp [applyList]
  | cons p ps ih =>
    rcases p with ⟨v, b⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hv : ρ v = none := hfree (v, b) (by simp)
    have hfree' : ∀ q ∈ ps, Function.update ρ v (some b) q.1 = none := by
      intro q hq
      have hne : q.1 ≠ v := fun heq => hnd.1 (List.mem_map.mpr ⟨q, hq, heq⟩)
      rw [Function.update_of_ne hne]
      exact hfree q (List.mem_cons_of_mem _ hq)
    have ⟨hf, ht, hfa⟩ := ih (Function.update ρ v (some b)) hnd.2 hfree'
    have hfc1 : freeCount (Function.update ρ v (some b)) + 1 = freeCount ρ := by
      have hsub : freeSet (Function.update ρ v (some b)) = (freeSet ρ).erase v := by
        ext i
        simp only [freeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hiv : i = v
        · rw [hiv]; simp
        · simp [hiv]
      unfold freeCount
      rw [hsub]
      exact Finset.card_erase_add_one (by simp [freeSet, hv])
    have htc1 : trueCount (Function.update ρ v (some b)) =
        trueCount ρ + if b = true then 1 else 0 := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        unfold trueCount
        congr 1
        ext i
        simp only [trueSet, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hiv : i = v
        · rw [hiv, Function.update_self, hv]; simp
        · rw [Function.update_of_ne hiv]
      · simp only [↓reduceIte]
        have hsub : trueSet (Function.update ρ v (some true)) = insert v (trueSet ρ) := by
          ext i
          simp only [trueSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hiv : i = v
          · rw [hiv]; simp
          · simp [hiv]
        have hnotmem : v ∉ trueSet ρ := by simp [trueSet, hv]
        unfold trueCount
        rw [hsub, Finset.card_insert_of_notMem hnotmem]
    have hfac1 : falseCount (Function.update ρ v (some b)) =
        falseCount ρ + if b = false then 1 else 0 := by
      cases b
      · simp only [↓reduceIte]
        have hsub : falseSet (Function.update ρ v (some false)) = insert v (falseSet ρ) := by
          ext i
          simp only [falseSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hiv : i = v
          · rw [hiv]; simp
          · simp [hiv]
        have hnotmem : v ∉ falseSet ρ := by simp [falseSet, hv]
        unfold falseCount
        rw [hsub, Finset.card_insert_of_notMem hnotmem]
      · simp only [Bool.true_eq_false, ↓reduceIte, add_zero]
        unfold falseCount
        congr 1
        ext i
        simp only [falseSet, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hiv : i = v
        · rw [hiv, Function.update_self, hv]; simp
        · rw [Function.update_of_ne hiv]
    simp only [applyList, List.length_cons, List.map_cons, List.count_cons]
    cases b <;> simp at htc1 hfac1 ⊢ <;> omega

lemma applyList_overwrite_left {n : ℕ} (ρ : Restr n)
    (L1 L1' L2 : List (Fin n × Bool))
    (hnd1' : (L1'.map Prod.fst).Nodup)
    (hnd2 : (L2.map Prod.fst).Nodup)
    (hsame : L1'.map Prod.fst = L1.map Prod.fst)
    (hdisj : ∀ v ∈ L1.map Prod.fst, v ∉ L2.map Prod.fst) :
    applyList (applyList ρ (L1 ++ L2)) L1' = applyList (applyList ρ L1') L2 := by
  funext i
  by_cases hi1 : i ∈ L1.map Prod.fst
  · have hi1' : i ∈ L1'.map Prod.fst := by rwa [hsame]
    rcases List.mem_map.mp hi1' with ⟨⟨v, b⟩, hmem, rfl⟩
    have hi2 : v ∉ L2.map Prod.fst := hdisj v hi1
    rw [applyList_mem _ L1' hnd1' v b hmem,
      applyList_not_mem _ L2 v hi2,
      applyList_mem _ L1' hnd1' v b hmem]
  · have hi1' : i ∉ L1'.map Prod.fst := by rwa [hsame]
    rw [applyList_not_mem _ L1' i hi1', applyList_append]
    by_cases hi2 : i ∈ L2.map Prod.fst
    · rcases List.mem_map.mp hi2 with ⟨⟨v, b⟩, hmem, rfl⟩
      rw [applyList_mem _ L2 hnd2 v b hmem, applyList_mem _ L2 hnd2 v b hmem]
    · rw [applyList_not_mem _ L2 i hi2, applyList_not_mem _ L2 i hi2,
        applyList_not_mem _ L1 i hi1, applyList_not_mem _ L1' i hi1']

lemma branchList_le_depth {n : ℕ} (vs : List (Fin n)) (cont : Restr n → DTree n)
    (ρ : Restr n) (k : ℕ) (hgt : vs.length < k) (hdepth : k ≤ (branchList vs cont ρ).depth) :
    ∃ βs : List Bool, βs.length = vs.length ∧
      k - vs.length ≤ (cont (applyList ρ (vs.zip βs))).depth := by
  induction vs generalizing ρ k with
  | nil => exact ⟨[], rfl, by simpa [branchList, applyList] using hdepth⟩
  | cons v vs ih =>
    simp only [branchList, DTree.depth, List.length_cons] at hdepth hgt ⊢
    have hmax : k - 1 ≤ max (branchList vs cont (Function.update ρ v (some true))).depth
        (branchList vs cont (Function.update ρ v (some false))).depth := by omega
    rcases le_max_iff.mp hmax with h1 | h0
    · obtain ⟨βs, hlen, hd⟩ := ih (Function.update ρ v (some true)) (k - 1) (by omega) h1
      refine ⟨true :: βs, by simp [hlen], ?_⟩
      simpa [applyList, Nat.sub_sub, add_comm] using hd
    · obtain ⟨βs, hlen, hd⟩ := ih (Function.update ρ v (some false)) (k - 1) (by omega) h0
      refine ⟨false :: βs, by simp [hlen], ?_⟩
      simpa [applyList, Nat.sub_sub, add_comm] using hd

structure Stage (n : ℕ) where
  term : Term n
  chosen : List (Fin n × Bool × Bool)

def allEntries {n : ℕ} (stages : List (Stage n)) : List (Fin n × Bool × Bool) :=
  stages.flatMap Stage.chosen

inductive ValidTrace {n : ℕ} (F : DNF n) : ℕ → Restr n → List (Stage n) → Prop
  | nil (ρ : Restr n) : ValidTrace F 0 ρ []
  | final (k : ℕ) (ρ : Restr n) (T : Term n) (chosen : List (Fin n × Bool × Bool))
      (hk : 0 < k)
      (hfind : F.find? (fun T' => !termFalsified T' ρ) = some T)
      (hle : k ≤ (T.filter (fun p => (ρ p.1).isNone)).length)
      (hmap : chosen.map (fun e => (e.1, e.2.1)) = (T.filter (fun p => (ρ p.1).isNone)).take k) :
      ValidTrace F k ρ [⟨T, chosen⟩]
  | step (k : ℕ) (ρ : Restr n) (T : Term n) (chosen : List (Fin n × Bool × Bool))
      (rest : List (Stage n))
      (hfind : F.find? (fun T' => !termFalsified T' ρ) = some T)
      (hpos : 0 < (T.filter (fun p => (ρ p.1).isNone)).length)
      (hlt : (T.filter (fun p => (ρ p.1).isNone)).length < k)
      (hmap : chosen.map (fun e => (e.1, e.2.1)) = T.filter (fun p => (ρ p.1).isNone))
      (hrest : ValidTrace F (k - (T.filter (fun p => (ρ p.1).isNone)).length)
        (applyList ρ (chosen.map (fun e => (e.1, e.2.2)))) rest) :
      ValidTrace F k ρ (⟨T, chosen⟩ :: rest)

lemma exists_validTrace_of_le_depth {n : ℕ} (F : DNF n) (fuel : ℕ) (ρ : Restr n) (k : ℕ)
    (hfuel : freeCount ρ ≤ fuel) (hd : k ≤ (cdtAux F fuel ρ).depth) :
    ∃ stages : List (Stage n), ValidTrace F k ρ stages := by
  induction fuel generalizing ρ k with
  | zero =>
    cases k with
    | zero => exact ⟨[], ValidTrace.nil ρ⟩
    | succ k =>
      simp only [cdtAux] at hd
      cases hfind : F.find? (fun T => !termFalsified T ρ) <;>
        simp [hfind, DTree.depth] at hd
  | succ fuel ih =>
    cases k with
    | zero => exact ⟨[], ValidTrace.nil ρ⟩
    | succ k =>
      simp only [cdtAux] at hd
      cases hfind : F.find? (fun T => !termFalsified T ρ) with
      | none => simp [hfind, DTree.depth] at hd
      | some T =>
        rw [hfind] at hd
        simp only at hd
        set fl := T.filter (fun p => (ρ p.1).isNone)
        cases hvs : fl.map Prod.fst with
        | nil =>
          rw [hvs] at hd
          simp [DTree.depth] at hd
        | cons v vs' =>
          rw [hvs] at hd
          simp only at hd
          have hfl_len : fl.length = (v :: vs').length := by
            rw [← hvs, List.length_map]
          have hfl_pos : 0 < fl.length := by rw [hfl_len]; simp
          by_cases hle : k + 1 ≤ fl.length
          · refine ⟨[⟨T, (fl.take (k + 1)).map (fun p => (p.1, p.2, false))⟩], ?_⟩
            apply ValidTrace.final (k + 1) ρ T _ (Nat.succ_pos k) hfind hle
            simp [List.map_map, Function.comp_def, fl]
          · have hlt : (v :: vs').length < k + 1 := by omega
            have hfl_lt : fl.length < k + 1 := by omega
            obtain ⟨βs, hβlen, hd'⟩ :=
              branchList_le_depth (v :: vs') (fun ρ' => cdtAux F fuel ρ') ρ (k + 1) hlt hd
            set chosen : List (Fin n × Bool × Bool) :=
              List.zipWith (fun p b => (p.1, p.2, b)) fl βs
            have hfl_β : fl.length = βs.length := by omega
            have hmap1 : chosen.map (fun e => (e.1, e.2.1)) = fl := by
              have haux : ∀ (as : List (Lit n)) (bs : List Bool), as.length = bs.length →
                  (List.zipWith (fun p b => (p.1, p.2, b)) as bs).map (fun e => (e.1, e.2.1)) = as := by
                intro as
                induction as with
                | nil => intro bs hbs; cases bs <;> simp at hbs ⊢
                | cons p ps ihp =>
                  intro bs hbs
                  cases bs with
                  | nil => simp at hbs
                  | cons b bs =>
                    simp only [List.zipWith_cons_cons, List.map_cons]
                    congr 1
                    exact ihp bs (by simpa using hbs)
              exact haux fl βs hfl_β
            have hmap2 : chosen.map (fun e => (e.1, e.2.2)) = (fl.map Prod.fst).zip βs := by
              have haux : ∀ (as : List (Lit n)) (bs : List Bool), as.length = bs.length →
                  (List.zipWith (fun p b => (p.1, p.2, b)) as bs).map (fun e => (e.1, e.2.2)) =
                    (as.map Prod.fst).zip bs := by
                intro as
                induction as with
                | nil => intro bs hbs; cases bs <;> simp at hbs ⊢
                | cons p ps ihp =>
                  intro bs hbs
                  cases bs with
                  | nil => simp at hbs
                  | cons b bs =>
                    simp only [List.zipWith_cons_cons, List.map_cons, List.zip_cons_cons]
                    congr 1
                    exact ihp bs (by simpa using hbs)
              exact haux fl βs hfl_β
            have hρ'eq : applyList ρ (chosen.map (fun e => (e.1, e.2.2))) =
                applyList ρ ((v :: vs').zip βs) := by
              rw [hmap2, hvs]
            have hv_none : ρ v = none := by
              have hv_mem : v ∈ fl.map Prod.fst := by rw [hvs]; simp
              rcases List.mem_map.mp hv_mem with ⟨p, hp, rfl⟩
              rw [List.mem_filter] at hp
              exact Option.isNone_iff_eq_none.mp hp.2
            have hv_in_zip : v ∈ ((v :: vs').zip βs).map Prod.fst := by
              cases βs with
              | nil => simp at hβlen
              | cons b bs => simp
            have hfc' : freeCount (applyList ρ ((v :: vs').zip βs)) ≤ fuel := by
              have hsub : freeSet (applyList ρ ((v :: vs').zip βs)) ⊆ (freeSet ρ).erase v := by
                intro i hi
                simp only [freeSet, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_erase] at hi ⊢
                refine ⟨?_, ?_⟩
                · intro hiv
                  rw [hiv] at hi
                  have hne : ∀ L : List (Fin n × Bool), v ∈ L.map Prod.fst →
                      ∀ ρ0 : Restr n, applyList ρ0 L v ≠ none := by
                    intro L hL
                    induction L with
                    | nil => simp at hL
                    | cons q qs ihq =>
                      intro ρ0
                      simp only [List.map_cons, List.mem_cons] at hL
                      rcases hL with hvq | hL'
                      · by_cases hq' : v ∈ qs.map Prod.fst
                        · exact ihq hq' _
                        · rw [applyList, applyList_not_mem _ qs v hq', hvq, Function.update_self]
                          simp
                      · exact ihq hL' _
                  exact hne ((v :: vs').zip βs) hv_in_zip ρ hi
                · by_contra hne
                  have hnot : ∀ L : List (Fin n × Bool), ∀ ρ0 : Restr n,
                      ρ0 i ≠ none → applyList ρ0 L i ≠ none := by
                    intro L
                    induction L with
                    | nil => intro ρ0 h0; exact h0
                    | cons q qs ihq =>
                      intro ρ0 h0
                      apply ihq
                      by_cases hiq : i = q.1
                      · rw [hiq, Function.update_self]; simp
                      · rw [Function.update_of_ne hiq]; exact h0
                  exact hnot ((v :: vs').zip βs) ρ hne hi
              have hle1 : freeCount (applyList ρ ((v :: vs').zip βs)) ≤ ((freeSet ρ).erase v).card :=
                Finset.card_le_card hsub
              have hcard := Finset.card_erase_add_one (by simp [freeSet, hv_none] : v ∈ freeSet ρ)
              unfold freeCount at hfuel hle1 ⊢
              omega
            obtain ⟨rest, hrest⟩ := ih (applyList ρ ((v :: vs').zip βs)) (k + 1 - fl.length)
              hfc' (by rwa [hfl_len])
            rw [← hρ'eq] at hrest
            exact ⟨⟨T, chosen⟩ :: rest,
              ValidTrace.step (k + 1) ρ T chosen rest hfind hfl_pos hfl_lt hmap1 hrest⟩

lemma validTrace_props {n w : ℕ} (F : DNF n) (hF : F.Valid w) {k : ℕ} {ρ : Restr n}
    {stages : List (Stage n)} (htr : ValidTrace F k ρ stages) :
    (allEntries stages).length = k ∧
    stages.length ≤ k ∧
    (∀ e ∈ allEntries stages, ρ e.1 = none) ∧
    ((allEntries stages).map Prod.fst).Nodup ∧
    (∀ st ∈ stages, st.term.Valid w ∧ st.chosen ≠ [] ∧
      ∀ e ∈ st.chosen, (e.1, e.2.1) ∈ st.term) := by
  induction htr with
  | nil ρ => simp [allEntries]
  | final k ρ T chosen hk hfind hle hmap =>
    have hTF : T ∈ F := List.mem_of_find?_eq_some hfind
    have hTvalid : T.Valid w := hF T hTF
    have hlen : chosen.length = k := by
      have := congrArg List.length hmap
      simp only [List.length_map, List.length_take] at this
      omega
    have hmem_fl : ∀ e ∈ chosen, (e.1, e.2.1) ∈ T.filter (fun p => (ρ p.1).isNone) := by
      intro e he
      have : (e.1, e.2.1) ∈ (T.filter (fun p => (ρ p.1).isNone)).take k := by
        rw [← hmap]; exact List.mem_map.mpr ⟨e, he, rfl⟩
      exact List.mem_of_mem_take this
    refine ⟨by simpa [allEntries] using hlen, by simp; omega, ?_, ?_, ?_⟩
    · intro e he
      simp only [allEntries, List.flatMap_cons, List.flatMap_nil, List.append_nil] at he
      have hf := (List.mem_filter.mp (hmem_fl e he)).2
      exact Option.isNone_iff_eq_none.mp hf
    · simp only [allEntries, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hsub : chosen.map Prod.fst = ((T.filter (fun p => (ρ p.1).isNone)).take k).map Prod.fst := by
        rw [← hmap, List.map_map]
        rfl
      rw [hsub]
      exact hTvalid.2.sublist (((List.take_sublist _ _).trans List.filter_sublist).map Prod.fst)
    · intro st hst
      simp only [List.mem_singleton] at hst
      subst hst
      refine ⟨hTvalid, ?_, fun e he => (List.mem_filter.mp (hmem_fl e he)).1⟩
      intro hnil
      simp only at hnil
      rw [hnil] at hlen
      simp at hlen
      omega
  | step k ρ T chosen rest hfind hpos hlt hmap hrest ih =>
    rcases ih with ⟨ih_len, ih_slen, ih_free, ih_nd, ih_st⟩
    have hTF : T ∈ F := List.mem_of_find?_eq_some hfind
    have hTvalid : T.Valid w := hF T hTF
    set fl := T.filter (fun p => (ρ p.1).isNone)
    have hclen : chosen.length = fl.length := by
      have := congrArg List.length hmap
      simpa using this
    have hc_nd : (chosen.map Prod.fst).Nodup := by
      have hsub : chosen.map Prod.fst = fl.map Prod.fst := by
        rw [← hmap, List.map_map]; rfl
      rw [hsub]
      exact hTvalid.2.sublist (List.filter_sublist.map Prod.fst)
    have hc_free : ∀ e ∈ chosen, ρ e.1 = none := by
      intro e he
      have : (e.1, e.2.1) ∈ fl := by rw [← hmap]; exact List.mem_map.mpr ⟨e, he, rfl⟩
      exact Option.isNone_iff_eq_none.mp (List.mem_filter.mp this).2
    have hdisj : ∀ v ∈ chosen.map Prod.fst, v ∉ (allEntries rest).map Prod.fst := by
      intro v hv hvr
      rcases List.mem_map.mp hv with ⟨e1, he1, rfl⟩
      rcases List.mem_map.mp hvr with ⟨e2, he2, heq⟩
      have hnone := ih_free e2 he2
      rw [heq] at hnone
      have hnd_pb : ((chosen.map (fun e => (e.1, e.2.2))).map Prod.fst).Nodup := by
        rw [List.map_map]; exact hc_nd
      have hsome := applyList_mem ρ (chosen.map (fun e => (e.1, e.2.2))) hnd_pb e1.1 e1.2.2
        (List.mem_map.mpr ⟨e1, he1, rfl⟩)
      rw [hsome] at hnone
      simp at hnone
    have hrest_free : ∀ e ∈ allEntries rest, ρ e.1 = none := by
      intro e he
      have hnone := ih_free e he
      have hnot : e.1 ∉ (chosen.map (fun e => (e.1, e.2.2))).map Prod.fst := by
        rw [List.map_map]
        intro hmem
        exact hdisj e.1 hmem (List.mem_map.mpr ⟨e, he, rfl⟩)
      rwa [applyList_not_mem _ _ e.1 hnot] at hnone
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [allEntries, List.flatMap_cons, List.length_append]
      change chosen.length + (allEntries rest).length = k
      omega
    · simp only [List.length_cons]
      omega
    · intro e he
      simp only [allEntries, List.flatMap_cons, List.mem_append] at he
      rcases he with he | he
      · exact hc_free e he
      · exact hrest_free e he
    · simp only [allEntries, List.flatMap_cons, List.map_append]
      exact List.nodup_append.mpr ⟨hc_nd, ih_nd, fun a ha b hb heq =>
        hdisj a ha (heq ▸ hb)⟩
    · intro st hst
      rcases List.mem_cons.mp hst with rfl | hst'
      · refine ⟨hTvalid, ?_, fun e he => ?_⟩
        · intro hnil; simp only at hnil; rw [hnil] at hclen; simp at hclen; omega
        · have : (e.1, e.2.1) ∈ fl := by rw [← hmap]; exact List.mem_map.mpr ⟨e, he, rfl⟩
          exact (List.mem_filter.mp this).1
      · exact ih_st st hst'

def encodeRestr {n : ℕ} (ρ : Restr n) (stages : List (Stage n)) : Restr n :=
  applyList ρ ((allEntries stages).map (fun e => (e.1, e.2.1)))

def encodeStageAux {n : ℕ} (w : ℕ) (T : Term n) (hT : T.length ≤ w) :
    (L : List (Fin n × Bool × Bool)) → (∀ e ∈ L, (e.1, e.2.1) ∈ T) → List (Fin w × Bool × Bool)
  | [], _ => []
  | [e], h =>
    have hmem : (e.1, e.2.1) ∈ T := h e (by simp)
    have hidx : T.idxOf (e.1, e.2.1) < w :=
      lt_of_lt_of_le (List.idxOf_lt_length_of_mem hmem) hT
    [(⟨T.idxOf (e.1, e.2.1), hidx⟩, true, e.2.2)]
  | e :: e2 :: rest, h =>
    have hmem : (e.1, e.2.1) ∈ T := h e (by simp)
    have hidx : T.idxOf (e.1, e.2.1) < w :=
      lt_of_lt_of_le (List.idxOf_lt_length_of_mem hmem) hT
    (⟨T.idxOf (e.1, e.2.1), hidx⟩, false, e.2.2) ::
      encodeStageAux w T hT (e2 :: rest) (fun x hx => h x (List.mem_cons_of_mem _ hx))

lemma encodeStageAux_length {n : ℕ} (w : ℕ) (T : Term n) (hT : T.length ≤ w)
    (L : List (Fin n × Bool × Bool)) (h : ∀ e ∈ L, (e.1, e.2.1) ∈ T) :
    (encodeStageAux w T hT L h).length = L.length := by
  induction L with
  | nil => rfl
  | cons e rest ih =>
    cases rest with
    | nil => rfl
    | cons e2 rest2 =>
      simp only [encodeStageAux, List.length_cons]
      rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
      rfl

def encodeAux {n : ℕ} (w : ℕ) :
    (stages : List (Stage n)) →
    (∀ st ∈ stages, st.term.Valid w ∧ st.chosen ≠ [] ∧ ∀ e ∈ st.chosen, (e.1, e.2.1) ∈ st.term) →
    List (Fin w × Bool × Bool)
  | [], _ => []
  | st :: rest, h =>
    have hst := h st (by simp)
    encodeStageAux w st.term hst.1.1 st.chosen hst.2.2 ++
      encodeAux w rest (fun s hs => h s (List.mem_cons_of_mem _ hs))

lemma encodeAux_length {n : ℕ} (w : ℕ) (stages : List (Stage n))
    (h : ∀ st ∈ stages, st.term.Valid w ∧ st.chosen ≠ [] ∧ ∀ e ∈ st.chosen, (e.1, e.2.1) ∈ st.term) :
    (encodeAux w stages h).length = (allEntries stages).length := by
  induction stages with
  | nil => rfl
  | cons st rest ih =>
    simp only [encodeAux, allEntries, List.flatMap_cons, List.length_append,
      encodeStageAux_length]
    rw [ih (fun s hs => h s (List.mem_cons_of_mem _ hs))]
    rfl

def decodeStage {n w : ℕ} (T : Term n) (τ : Restr n) :
    List (Fin w × Bool × Bool) → List (Fin n) × Restr n × List (Fin w × Bool × Bool)
  | [] => ([], τ, [])
  | (p, isEnd, b) :: rest =>
    match T[p.val]? with
    | none => ([], τ, [])
    | some (v, _) =>
      let τ' := Function.update τ v (some b)
      if isEnd then ([v], τ', rest)
      else
        let r := decodeStage T τ' rest
        (v :: r.1, r.2.1, r.2.2)

def decodeVars {n w : ℕ} (F : DNF n) :
    ℕ → Restr n → List (Fin w × Bool × Bool) → List (Fin n)
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | fuel + 1, τ, a :: rest =>
    match F.find? (fun T => !termFalsified T τ) with
    | none => []
    | some T =>
      let r := decodeStage T τ (a :: rest)
      r.1 ++ decodeVars F fuel r.2.1 r.2.2

def resetVars {n : ℕ} (ρ' : Restr n) (vs : List (Fin n)) : Restr n :=
  fun i => if i ∈ vs then none else ρ' i

lemma decodeStage_encodeStageAux {n w : ℕ} (T : Term n) (hT : T.length ≤ w)
    (L : List (Fin n × Bool × Bool)) (hL : L ≠ []) (h : ∀ e ∈ L, (e.1, e.2.1) ∈ T)
    (τ : Restr n) (rem : List (Fin w × Bool × Bool)) :
    decodeStage T τ (encodeStageAux w T hT L h ++ rem) =
      (L.map Prod.fst, applyList τ (L.map (fun e => (e.1, e.2.2))), rem) := by
  induction L generalizing τ with
  | nil => exact absurd rfl hL
  | cons e rest ih =>
    have hmem : (e.1, e.2.1) ∈ T := h e (by simp)
    have hlt : T.idxOf (e.1, e.2.1) < T.length := List.idxOf_lt_length_of_mem hmem
    have hget : T[T.idxOf (e.1, e.2.1)]? = some (e.1, e.2.1) := by
      rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]
    cases rest with
    | nil =>
      simp [encodeStageAux, decodeStage, hget, applyList]
    | cons e2 rest2 =>
      simp only [encodeStageAux, List.cons_append, decodeStage, hget, Bool.false_eq_true,
        ↓reduceIte, List.map_cons, applyList]
      rw [ih (by simp) (fun x hx => h x (List.mem_cons_of_mem _ hx))
        (Function.update τ e.1 (some e.2.2))]
      simp [applyList]

lemma find_eq_of_encodeRestr {n w : ℕ} (F : DNF n) (hF : F.Valid w) {k : ℕ} {ρ : Restr n}
    {st : Stage n} {rest : List (Stage n)}
    (htr : ValidTrace F k ρ (st :: rest)) :
    F.find? (fun T => !termFalsified T (encodeRestr ρ (st :: rest))) = some st.term := by
  have hprops := validTrace_props F hF htr
  have hall_free : ∀ e ∈ allEntries (st :: rest), ρ e.1 = none := hprops.2.2.1
  have hall_nd : ((allEntries (st :: rest)).map Prod.fst).Nodup := hprops.2.2.2.1
  have hfind_ρ : F.find? (fun T => !termFalsified T ρ) = some st.term := by
    cases htr with
    | final _ _ _ _ _ hf _ _ => exact hf
    | step _ _ _ _ _ hf _ _ _ _ => exact hf
  have hst_not_fals_τ : termFalsified st.term (encodeRestr ρ (st :: rest)) = false := by
    by_contra h
    have hf : termFalsified st.term (encodeRestr ρ (st :: rest)) = true := by
      cases h' : termFalsified st.term (encodeRestr ρ (st :: rest)) <;> simp_all
    rw [termFalsified_iff] at hf
    rcases hf with ⟨⟨v, b⟩, hv_mem, hτv⟩
    have hnf_ρ : termFalsified st.term ρ = false := by
      have h1 := List.find?_some hfind_ρ
      cases h' : termFalsified st.term ρ <;> simp_all
    have hTnd : (st.term.map Prod.fst).Nodup := (hF st.term (List.mem_of_find?_eq_some hfind_ρ)).2
    have hLnd : (((allEntries (st :: rest)).map (fun e => (e.1, e.2.1))).map Prod.fst).Nodup := by
      rw [List.map_map]; exact hall_nd
    by_cases hv_in : v ∈ (allEntries (st :: rest)).map Prod.fst
    · rcases List.mem_map.mp hv_in with ⟨e, he, rfl⟩
      have he_eq : encodeRestr ρ (st :: rest) e.1 = some e.2.1 := by
        unfold encodeRestr
        exact applyList_mem ρ ((allEntries (st :: rest)).map (fun e => (e.1, e.2.1))) hLnd e.1 e.2.1
          (List.mem_map.mpr ⟨e, he, rfl⟩)
      rw [he_eq] at hτv
      injection hτv with hbe
      have hρe : ρ e.1 = none := hall_free e he
      have he_in_st : (e.1, e.2.1) ∈ st.term := by
        cases htr with
        | final _ _ T chosen _ _ _ hmap =>
          simp only [allEntries, List.flatMap_cons, List.flatMap_nil, List.append_nil] at he
          have : (e.1, e.2.1) ∈ (List.filter (fun p => (ρ p.1).isNone) T).take k := by
            rw [← hmap]; exact List.mem_map.mpr ⟨e, he, rfl⟩
          exact (List.mem_filter.mp (List.mem_of_mem_take this)).1
        | step _ _ T chosen _ _ _ _ hmap _ =>
          simp only [allEntries, List.flatMap_cons, List.mem_append] at he
          rcases he with he1 | he2
          · have : (e.1, e.2.1) ∈ List.filter (fun p => (ρ p.1).isNone) T := by
              rw [← hmap]; exact List.mem_map.mpr ⟨e, he1, rfl⟩
            exact (List.mem_filter.mp this).1
          · exfalso
            have hv_fl : (e.1, b) ∈ List.filter (fun p => (ρ p.1).isNone) T := by
              simp [List.mem_filter, hv_mem, hρe]
            rw [← hmap] at hv_fl
            rcases List.mem_map.mp hv_fl with ⟨e1, he1, he1eq⟩
            have he1v : e1.1 = e.1 := (Prod.mk.inj he1eq).1
            simp only [allEntries, List.flatMap_cons, List.map_append] at hall_nd
            have hdisj := (List.nodup_append.mp hall_nd).2.2
            exact hdisj e1.1 (List.mem_map.mpr ⟨e1, he1, rfl⟩) e.1
              (List.mem_map.mpr ⟨e, he2, rfl⟩) he1v
      have hpair : (e.1, e.2.1) = (e.1, b) := by
        have huniq : ∀ L : Term n, (L.map Prod.fst).Nodup → ∀ p q, p ∈ L → q ∈ L → p.1 = q.1 → p = q := by
          intro L hndL
          induction L with
          | nil => intro _ _ hp; simp at hp
          | cons a as iha =>
            simp only [List.map_cons, List.nodup_cons] at hndL
            intro p q hp hq hpq
            rcases List.mem_cons.mp hp with rfl | hp'
            · rcases List.mem_cons.mp hq with rfl | hq'
              · rfl
              · exact absurd (List.mem_map.mpr ⟨q, hq', hpq.symm⟩) hndL.1
            · rcases List.mem_cons.mp hq with rfl | hq'
              · exact absurd (List.mem_map.mpr ⟨p, hp', hpq⟩) hndL.1
              · exact iha hndL.2 p q hp' hq' hpq
        exact huniq st.term hTnd (e.1, e.2.1) (e.1, b) he_in_st hv_mem rfl
      have : e.2.1 = b := congrArg Prod.snd hpair
      rw [this] at hbe
      cases b <;> simp at hbe
    · have hnot : v ∉ ((allEntries (st :: rest)).map (fun e => (e.1, e.2.1))).map Prod.fst := by
        rw [List.map_map]; exact hv_in
      rw [encodeRestr, applyList_not_mem _ _ v hnot] at hτv
      have hfρ : termFalsified st.term ρ = true := by
        rw [termFalsified_iff]; exact ⟨(v, b), hv_mem, hτv⟩
      rw [hfρ] at hnf_ρ
      exact Bool.noConfusion hnf_ρ
  have hfind_ext : ∀ (G : DNF n) (T0 : Term n),
      G.find? (fun T => !termFalsified T ρ) = some T0 →
      termFalsified T0 (encodeRestr ρ (st :: rest)) = false →
      G.find? (fun T => !termFalsified T (encodeRestr ρ (st :: rest))) = some T0 := by
    intro G
    induction G with
    | nil => intro T0 h; simp at h
    | cons T Gs ihG =>
      intro T0 hfG hnfT0
      simp only [List.find?_cons] at hfG ⊢
      cases hTρ : termFalsified T ρ with
      | false =>
        simp only [hTρ, Bool.not_false, Option.some.injEq] at hfG
        subst hfG
        simp [hnfT0]
      | true =>
        simp only [hTρ, Bool.not_true] at hfG
        have hTτ : termFalsified T (encodeRestr ρ (st :: rest)) = true := by
          rw [termFalsified_iff] at hTρ ⊢
          rcases hTρ with ⟨⟨v, b⟩, hv_mem, hρv⟩
          refine ⟨(v, b), hv_mem, ?_⟩
          have hnot : v ∉ ((allEntries (st :: rest)).map (fun e => (e.1, e.2.1))).map Prod.fst := by
            rw [List.map_map]
            intro hmem
            rcases List.mem_map.mp hmem with ⟨e, he, heq⟩
            simp only [Function.comp_apply] at heq
            have h1 := hall_free e he
            rw [heq] at h1
            simp only at hρv
            rw [hρv] at h1
            simp at h1
          rw [encodeRestr, applyList_not_mem _ _ v hnot, hρv]
        simp only [hTτ, Bool.not_true]
        exact ihG T0 hfG hnfT0
  exact hfind_ext F st.term hfind_ρ hst_not_fals_τ

lemma decodeVars_encodeAux {n w : ℕ} (F : DNF n) (hF : F.Valid w) {k : ℕ} {ρ : Restr n}
    {stages : List (Stage n)} (htr : ValidTrace F k ρ stages) (fuel : ℕ)
    (hfuel : stages.length ≤ fuel)
    (hvalid : ∀ st ∈ stages, st.term.Valid w ∧ st.chosen ≠ [] ∧
      ∀ e ∈ st.chosen, (e.1, e.2.1) ∈ st.term) :
    decodeVars F fuel (encodeRestr ρ stages) (encodeAux w stages hvalid) =
      (allEntries stages).map Prod.fst := by
  induction htr generalizing fuel with
  | nil ρ =>
    cases fuel <;> simp [encodeAux, decodeVars, allEntries]
  | final k ρ T chosen hk hfind hle hmap =>
    cases fuel with
    | zero => simp at hfuel
    | succ fuel =>
      have hfindτ := find_eq_of_encodeRestr F hF
        (ValidTrace.final k ρ T chosen hk hfind hle hmap)
      have hst := hvalid ⟨T, chosen⟩ (by simp)
      have hne : encodeStageAux w T hst.1.1 chosen hst.2.2 ≠ [] := by
        intro hnil
        have := congrArg List.length hnil
        rw [encodeStageAux_length] at this
        exact hst.2.1 (List.eq_nil_of_length_eq_zero this)
      cases henc : encodeStageAux w T hst.1.1 chosen hst.2.2 with
      | nil => exact absurd henc hne
      | cons a as =>
        simp only [encodeAux, List.append_nil, henc, decodeVars, hfindτ]
        have hdec := decodeStage_encodeStageAux T hst.1.1 chosen hst.2.1 hst.2.2
          (encodeRestr ρ [⟨T, chosen⟩]) []
        rw [List.append_nil, henc] at hdec
        rw [hdec]
        cases fuel <;> simp [decodeVars, allEntries]
  | step k ρ T chosen rest hfind hpos hlt hmap hrest ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ fuel =>
      have htr_full := ValidTrace.step k ρ T chosen rest hfind hpos hlt hmap hrest
      have hfindτ := find_eq_of_encodeRestr F hF htr_full
      have hst := hvalid ⟨T, chosen⟩ (by simp)
      have hrest_v : ∀ s ∈ rest, s.term.Valid w ∧ s.chosen ≠ [] ∧
          ∀ e ∈ s.chosen, (e.1, e.2.1) ∈ s.term :=
        fun s hs => hvalid s (List.mem_cons_of_mem _ hs)
      have hne : encodeStageAux w T hst.1.1 chosen hst.2.2 ≠ [] := by
        intro hnil
        have := congrArg List.length hnil
        rw [encodeStageAux_length] at this
        exact hst.2.1 (List.eq_nil_of_length_eq_zero this)
      cases henc : encodeStageAux w T hst.1.1 chosen hst.2.2 with
      | nil => exact absurd henc hne
      | cons a as =>
        simp only [encodeAux, henc, List.cons_append, decodeVars, hfindτ]
        have hdec := decodeStage_encodeStageAux T hst.1.1 chosen hst.2.1 hst.2.2
          (encodeRestr ρ (⟨T, chosen⟩ :: rest)) (encodeAux w rest hrest_v)
        rw [henc, List.cons_append] at hdec
        rw [hdec]
        simp only
        have hprops := validTrace_props F hF htr_full
        have hall_nd := hprops.2.2.2.1
        simp only [allEntries, List.flatMap_cons, List.map_append] at hall_nd
        have ⟨hc_nd, hr_nd, hdisj⟩ := List.nodup_append.mp hall_nd
        have hτ'eq :
            applyList (encodeRestr ρ (⟨T, chosen⟩ :: rest))
              (chosen.map (fun e => (e.1, e.2.2))) =
            encodeRestr (applyList ρ (chosen.map (fun e => (e.1, e.2.2)))) rest := by
          unfold encodeRestr
          simp only [allEntries, List.flatMap_cons, List.map_append]
          apply applyList_overwrite_left ρ
            (chosen.map (fun e => (e.1, e.2.1)))
            (chosen.map (fun e => (e.1, e.2.2)))
            ((allEntries rest).map (fun e => (e.1, e.2.1)))
          · rw [List.map_map]; exact hc_nd
          · rw [List.map_map]; exact hr_nd
          · simp [List.map_map, Function.comp_def]
          · intro v hv1 hv2
            rw [List.map_map] at hv1 hv2
            exact hdisj v hv1 v hv2 rfl
        rw [hτ'eq]
        have hfuel' : rest.length ≤ fuel := by simp at hfuel; omega
        rw [ih fuel hfuel' hrest_v]
        simp [allEntries]

lemma resetVars_encodeRestr {n w : ℕ} (F : DNF n) (hF : F.Valid w) {k : ℕ} {ρ : Restr n}
    {stages : List (Stage n)} (htr : ValidTrace F k ρ stages) :
    resetVars (encodeRestr ρ stages) ((allEntries stages).map Prod.fst) = ρ := by
  have hprops := validTrace_props F hF htr
  have hall_free := hprops.2.2.1
  funext i
  unfold resetVars
  split_ifs with hi
  · rcases List.mem_map.mp hi with ⟨e, he, rfl⟩
    exact (hall_free e he).symm
  · have hnot : i ∉ ((allEntries stages).map (fun e => (e.1, e.2.1))).map Prod.fst := by
      rw [List.map_map]; exact hi
    rw [encodeRestr, applyList_not_mem _ _ i hnot]

lemma switching_bad_card {n l a b w k : ℕ} (F : DNF n) (hF : F.Valid w)
    (hsum : l + a + b = n) (hk : k ≤ l) :
    (min a b) ^ k * ((R n l a b).filter (fun ρ => k ≤ (cdt F ρ).depth)).card ≤
      (k + 1) * (4 * w * l) ^ k * (R n l a b).card := by
  classical
  set Bad := (R n l a b).filter (fun ρ => k ≤ (cdt F ρ).depth)
  let Target : Finset ((c : Fin (k + 1)) × Restr n × (Fin k → Fin w × Bool × Bool)) :=
    (Finset.univ : Finset (Fin (k + 1))).sigma (fun c =>
      R n (l - k) (a + c.val) (b + (k - c.val)) ×ˢ
        (Finset.univ : Finset (Fin k → Fin w × Bool × Bool)))
  have hbad_le : Bad.card ≤ Target.card := by
    have hex : ∀ ρ ∈ Bad,
        ∃ stages : List (Stage n), ValidTrace F k ρ stages := by
      intro ρ hρ
      simp only [Bad, Finset.mem_filter] at hρ
      exact exists_validTrace_of_le_depth F (freeCount ρ) ρ k le_rfl hρ.2
    let getStages : (ρ : Restr n) → ρ ∈ Bad → List (Stage n) :=
      fun ρ hρ => Classical.choose (hex ρ hρ)
    have hgetStages : ∀ ρ (hρ : ρ ∈ Bad), ValidTrace F k ρ (getStages ρ hρ) :=
      fun ρ hρ => Classical.choose_spec (hex ρ hρ)
    let enc : {ρ : Restr n // ρ ∈ Bad} →
        (c : Fin (k + 1)) × Restr n × (Fin k → Fin w × Bool × Bool) :=
      fun ⟨ρ, hρ⟩ =>
        let stages := getStages ρ hρ
        let htr := hgetStages ρ hρ
        let hprops := validTrace_props F hF htr
        let satVals := (allEntries stages).map (fun e => e.2.1)
        let c : ℕ := satVals.count true
        have hc : c < k + 1 := by
          have h1 : satVals.count true ≤ satVals.length := List.count_le_length
          have h2 : satVals.length = k := by
            simp only [satVals, List.length_map]
            exact hprops.1
          omega
        let auxList := encodeAux w stages hprops.2.2.2.2
        have haux_len : auxList.length = k := by
          rw [encodeAux_length]
          exact hprops.1
        ⟨⟨c, hc⟩, encodeRestr ρ stages, fun idx => auxList[idx.val]'(by omega)⟩
    rw [← Finset.card_attach (s := Bad)]
    apply Finset.card_le_card_of_injOn enc
    · intro ⟨ρ, hρ⟩ _
      have hρR : ρ ∈ R n l a b := (Finset.mem_filter.mp hρ).1
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hρR
      rcases hρR with ⟨hfl, hta, hfb⟩
      set stages := getStages ρ hρ
      have htr := hgetStages ρ hρ
      have hprops := validTrace_props F hF htr
      set L := (allEntries stages).map (fun e => (e.1, e.2.1))
      have hLlen : L.length = k := by
        simp only [L, List.length_map]
        exact hprops.1
      have hLnd : (L.map Prod.fst).Nodup := by
        rw [List.map_map]; exact hprops.2.2.2.1
      have hLfree : ∀ p ∈ L, ρ p.1 = none := by
        intro p hp
        rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
        exact hprops.2.2.1 e he
      have ⟨hfc, htc, hfac⟩ := applyList_counts ρ L hLnd hLfree
      have hLsnd : L.map Prod.snd = (allEntries stages).map (fun e => e.2.1) := by
        simp [L, List.map_map, Function.comp_def]
      have hbool_sum :
          (L.map Prod.snd).count true + (L.map Prod.snd).count false = k := by
        have hsum_b : ∀ bs : List Bool, bs.count true + bs.count false = bs.length := by
          intro bs
          induction bs with
          | nil => simp
          | cons b bs ihb => cases b <;> simp <;> omega
        rw [hsum_b, List.length_map, hLlen]
      rw [Finset.mem_coe]
      simp only [Target, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product,
        and_true, R, Finset.mem_filter, enc]
      refine ⟨?_, ?_, ?_⟩
      · unfold encodeRestr
        change freeCount (applyList ρ L) = l - k
        omega
      · unfold encodeRestr
        change trueCount (applyList ρ L) = a + ((allEntries stages).map (fun e => e.2.1)).count true
        rw [htc, hta, hLsnd]
      · unfold encodeRestr
        change falseCount (applyList ρ L) = b + (k - ((allEntries stages).map (fun e => e.2.1)).count true)
        rw [hfac, hfb, ← hLsnd]
        omega
    · intro ⟨ρ₁, hρ₁⟩ _ ⟨ρ₂, hρ₂⟩ _ heq
      apply Subtype.ext
      dsimp only
      set st₁ := getStages ρ₁ hρ₁
      set st₂ := getStages ρ₂ hρ₂
      have htr₁ := hgetStages ρ₁ hρ₁
      have htr₂ := hgetStages ρ₂ hρ₂
      have hp₁ := validTrace_props F hF htr₁
      have hp₂ := validTrace_props F hF htr₂
      have henc_r : encodeRestr ρ₁ st₁ = encodeRestr ρ₂ st₂ := by
        have := congrArg (fun x => x.2.1) heq
        exact this
      have henc_a :
          encodeAux w st₁ hp₁.2.2.2.2 = encodeAux w st₂ hp₂.2.2.2.2 := by
        have hfun :
            (fun idx : Fin k => (encodeAux w st₁ hp₁.2.2.2.2)[idx.val]'(by rw [encodeAux_length, hp₁.1]; exact idx.isLt)) =
            (fun idx : Fin k => (encodeAux w st₂ hp₂.2.2.2.2)[idx.val]'(by rw [encodeAux_length, hp₂.1]; exact idx.isLt)) := by
          have := congrArg (fun x => x.2.2) heq
          exact this
        apply List.ext_getElem
        · rw [encodeAux_length, hp₁.1, encodeAux_length, hp₂.1]
        · intro i h1 h2
          have hi : i < k := by rw [encodeAux_length, hp₁.1] at h1; exact h1
          exact congrFun hfun ⟨i, hi⟩
      have hdec₁ := decodeVars_encodeAux F hF htr₁ k hp₁.2.1 hp₁.2.2.2.2
      have hdec₂ := decodeVars_encodeAux F hF htr₂ k hp₂.2.1 hp₂.2.2.2.2
      have hvars : (allEntries st₁).map Prod.fst = (allEntries st₂).map Prod.fst := by
        rw [← hdec₁, ← hdec₂, henc_r, henc_a]
      rw [← resetVars_encodeRestr F hF htr₁, ← resetVars_encodeRestr F hF htr₂, henc_r, hvars]
  have hTarget : Target.card =
      ∑ c : Fin (k + 1), (R n (l - k) (a + c.val) (b + (k - c.val))).card * (4 * w) ^ k := by
    rw [Finset.card_sigma]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool]
    congr 1
    ring
  calc
    (min a b) ^ k * Bad.card ≤ (min a b) ^ k * Target.card :=
      Nat.mul_le_mul_left _ hbad_le
    _ = ∑ c : Fin (k + 1),
          (min a b) ^ k * (R n (l - k) (a + c.val) (b + (k - c.val))).card * (4 * w) ^ k := by
      rw [hTarget, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ ≤ ∑ _c : Fin (k + 1), l ^ k * (R n l a b).card * (4 * w) ^ k := by
      apply Finset.sum_le_sum
      intro c _
      exact Nat.mul_le_mul_right _ (R_card_step n l a b k c.val hsum hk (Nat.le_of_lt_succ c.isLt))
    _ = (k + 1) * (4 * w * l) ^ k * (R n l a b).card := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hpow : (4 * w * l) ^ k = l ^ k * (4 * w) ^ k := by
        rw [mul_pow, mul_comm (l ^ k)]
      rw [hpow]
      ring

lemma add_two_le_two_pow_succ (W : ℕ) (hW : 1 ≤ W) : W + 2 ≤ 2 ^ (W + 1) := by
  induction W with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ m =>
      have h1 := ih (by omega)
      have h2 : 1 ≤ 2 ^ (m + 2) := Nat.one_le_two_pow
      have h3 : 2 ^ (m + 3) = 2 ^ (m + 2) * 2 := pow_succ 2 (m + 2)
      omega

lemma exists_good_restriction {n l a b w W s : ℕ} (Fs : Fin s → DNF n)
    (hFs : ∀ i, (Fs i).Valid w)
    (hsum : l + a + b = n) (hw : 1 ≤ w) (hW : 1 ≤ W) (hl : W + 1 ≤ l)
    (hmin : 16 * w * l ≤ min a b) (hs : s < 2 ^ (W + 1)) :
    ∃ ρ ∈ R n l a b, ∀ i : Fin s, (cdt (Fs i) ρ).depth ≤ W := by
  classical
  set k := W + 1
  set AllBad := (Finset.univ : Finset (Fin s)).biUnion
    (fun i => (R n l a b).filter (fun ρ => k ≤ (cdt (Fs i) ρ).depth))
  have hsub : AllBad ⊆ R n l a b := by
    intro ρ hρ
    simp only [AllBad, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter] at hρ
    rcases hρ with ⟨_, hR, _⟩
    exact hR
  have hbad_each : ∀ i : Fin s,
      4 ^ k * ((R n l a b).filter (fun ρ => k ≤ (cdt (Fs i) ρ).depth)).card ≤
        (k + 1) * (R n l a b).card := by
    intro i
    have hsw := switching_bad_card (Fs i) (hFs i) hsum hl (a := a) (b := b)
    have h16 : (16 * w * l) ^ k * ((R n l a b).filter (fun ρ => k ≤ (cdt (Fs i) ρ).depth)).card ≤
        (min a b) ^ k * ((R n l a b).filter (fun ρ => k ≤ (cdt (Fs i) ρ).depth)).card :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hmin k)
    have hcomb := le_trans h16 hsw
    have h16eq : (16 * w * l) ^ k = (4 * w * l) ^ k * 4 ^ k := by
      rw [← mul_pow]
      congr 1
      ring
    have hpos : 0 < (4 * w * l) ^ k := by
      apply pow_pos
      have : 0 < l := by omega
      positivity
    apply Nat.le_of_mul_le_mul_left _ hpos
    calc
      (4 * w * l) ^ k * (4 ^ k * ((R n l a b).filter (fun ρ => k ≤ (cdt (Fs i) ρ).depth)).card)
          = (16 * w * l) ^ k * ((R n l a b).filter (fun ρ => k ≤ (cdt (Fs i) ρ).depth)).card := by
        rw [h16eq]; ring
      _ ≤ (k + 1) * (4 * w * l) ^ k * (R n l a b).card := hcomb
      _ = (4 * w * l) ^ k * ((k + 1) * (R n l a b).card) := by ring
  have hcard_all : 4 ^ k * AllBad.card ≤ s * (k + 1) * (R n l a b).card := by
    calc
      4 ^ k * AllBad.card
          ≤ 4 ^ k * ∑ i : Fin s,
              ((R n l a b).filter (fun ρ => k ≤ (cdt (Fs i) ρ).depth)).card :=
        Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ i : Fin s,
            4 ^ k * ((R n l a b).filter (fun ρ => k ≤ (cdt (Fs i) ρ).depth)).card :=
        Finset.mul_sum _ _ _
      _ ≤ ∑ _i : Fin s, (k + 1) * (R n l a b).card :=
        Finset.sum_le_sum (fun i _ => hbad_each i)
      _ = s * (k + 1) * (R n l a b).card := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
  have hRpos : 0 < (R n l a b).card := R_card_pos n l a b hsum
  have hk_le : k + 1 ≤ 2 ^ k := by
    exact add_two_le_two_pow_succ W hW
  have hstrict : s * (k + 1) < 4 ^ k := by
    have h4 : 4 ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
    rw [h4]
    calc
      s * (k + 1) ≤ s * 2 ^ k := Nat.mul_le_mul_left s hk_le
      _ < 2 ^ k * 2 ^ k := Nat.mul_lt_mul_of_pos_right hs (by positivity)
  have hlt : AllBad.card < (R n l a b).card := by
    apply Nat.lt_of_mul_lt_mul_left (a := 4 ^ k)
    calc
      4 ^ k * AllBad.card ≤ s * (k + 1) * (R n l a b).card := hcard_all
      _ < 4 ^ k * (R n l a b).card := Nat.mul_lt_mul_of_pos_right hstrict hRpos
  have hne : (R n l a b \ AllBad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hle : (R n l a b).card ≤ AllBad.card := by
      have hsub' : R n l a b ⊆ AllBad := Finset.sdiff_eq_empty_iff_subset.mp hemp
      exact Finset.card_le_card hsub'
    omega
  rcases hne with ⟨ρ, hρ⟩
  rw [Finset.mem_sdiff] at hρ
  refine ⟨ρ, hρ.1, fun i => ?_⟩
  by_contra hgt
  have hge : k ≤ (cdt (Fs i) ρ).depth := by omega
  apply hρ.2
  simp only [AllBad, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
  exact ⟨i, hρ.1, hge⟩

lemma DNF.Valid.mono {n w₁ w₂ : ℕ} {F : DNF n} (hF : F.Valid w₁) (hw : w₁ ≤ w₂) :
    F.Valid w₂ :=
  fun T hT => ⟨le_trans (hF T hT).1 hw, (hF T hT).2⟩

lemma dnf_not_threshold {W : ℕ} (F : DNF (2 * (W + 1))) (hF : F.Valid W) :
    ¬ (∀ x : Fin (2 * (W + 1)) → Bool,
      evalDNF x F = true ↔ W + 1 ≤ (Finset.univ.filter (fun i => x i = true)).card) := by
  intro hthr
  let x : Fin (2 * (W + 1)) → Bool := fun i => decide (i.val < W + 1)
  have hx_card : (Finset.univ.filter (fun i : Fin (2 * (W + 1)) => x i = true)).card = W + 1 := by
    have hbij : (Finset.univ.filter (fun i : Fin (2 * (W + 1)) => x i = true)).card =
        (Finset.univ : Finset (Fin (W + 1))).card := by
      apply Finset.card_bij (fun i hi =>
        ⟨i.val, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, x, decide_eq_true_eq] at hi
          exact hi⟩)
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ heq
        exact Fin.ext (Fin.mk.inj heq)
      · intro j _
        refine ⟨⟨j.val, by omega⟩, ?_, by simp⟩
        have hj := j.isLt
        simp [x]
        omega
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hFx : evalDNF x F = true := (hthr x).mpr (by omega)
  simp only [evalDNF, List.any_eq_true] at hFx
  rcases hFx with ⟨T, hTF, hTx⟩
  set S := Finset.univ.filter (fun i : Fin (2 * (W + 1)) => x i = true)
  set V := (T.map Prod.fst).toFinset
  have hV_le : V.card ≤ W := by
    calc
      V.card ≤ (T.map Prod.fst).length := List.toFinset_card_le _
      _ = T.length := List.length_map _
      _ ≤ W := (hF T hTF).1
  have hlt : V.card < S.card := by omega
  obtain ⟨i0, hi0S, hi0V⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  let x' : Fin (2 * (W + 1)) → Bool := Function.update x i0 false
  have hTx' : evalTerm x' T = true := by
    simp only [evalTerm, List.all_eq_true] at hTx ⊢
    intro p hp
    have hne : p.1 ≠ i0 := by
      intro heq
      apply hi0V
      simp only [V, List.mem_toFinset, List.mem_map]
      exact ⟨p, hp, heq⟩
    have h1 := hTx p hp
    simpa [evalLit, x', Function.update_of_ne hne] using h1
  have hFx' : evalDNF x' F = true := by
    simp only [evalDNF, List.any_eq_true]
    exact ⟨T, hTF, hTx'⟩
  have hge' : W + 1 ≤ (Finset.univ.filter (fun i => x' i = true)).card := (hthr x').mp hFx'
  have hsub : Finset.univ.filter (fun i => x' i = true) = S.erase i0 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, S, x']
    by_cases hi : i = i0
    · rw [hi]; simp
    · simp [hi]
  have hcard' : (Finset.univ.filter (fun i => x' i = true)).card = W := by
    rw [hsub]
    have := Finset.card_erase_add_one hi0S
    omega
  omega

lemma cnf_not_threshold {W : ℕ} (F : DNF (2 * (W + 1))) (hF : F.Valid W) :
    ¬ (∀ x : Fin (2 * (W + 1)) → Bool,
      (!evalDNF x F) = true ↔ W + 1 ≤ (Finset.univ.filter (fun i => x i = true)).card) := by
  intro hthr
  let x : Fin (2 * (W + 1)) → Bool := fun i => decide (i.val < W)
  have hx_card : (Finset.univ.filter (fun i : Fin (2 * (W + 1)) => x i = true)).card = W := by
    have hbij : (Finset.univ.filter (fun i : Fin (2 * (W + 1)) => x i = true)).card =
        (Finset.univ : Finset (Fin W)).card := by
      apply Finset.card_bij (fun i hi =>
        ⟨i.val, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, x, decide_eq_true_eq] at hi
          exact hi⟩)
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ heq
        exact Fin.ext (Fin.mk.inj heq)
      · intro j _
        refine ⟨⟨j.val, by omega⟩, ?_, by simp⟩
        simp [x, j.isLt]
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hFx : evalDNF x F = true := by
    by_contra h
    have hf : evalDNF x F = false := by cases h' : evalDNF x F <;> simp_all
    have hge : W + 1 ≤ (Finset.univ.filter (fun i => x i = true)).card :=
      (hthr x).mp (by simp [hf])
    omega
  simp only [evalDNF, List.any_eq_true] at hFx
  rcases hFx with ⟨T, hTF, hTx⟩
  set S := Finset.univ.filter (fun i : Fin (2 * (W + 1)) => x i = false)
  set ST := Finset.univ.filter (fun i : Fin (2 * (W + 1)) => x i = true)
  have hS_card : S.card = W + 2 := by
    have hcompl : S = STᶜ := by
      ext i
      simp only [S, ST, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
      cases x i <;> simp
    rw [hcompl, Finset.card_compl, Fintype.card_fin]
    change 2 * (W + 1) - (Finset.univ.filter (fun i : Fin (2 * (W + 1)) => x i = true)).card = W + 2
    rw [hx_card]
    omega
  set V := (T.map Prod.fst).toFinset
  have hV_le : V.card ≤ W := by
    calc
      V.card ≤ (T.map Prod.fst).length := List.toFinset_card_le _
      _ = T.length := List.length_map _
      _ ≤ W := (hF T hTF).1
  have hlt : V.card < S.card := by omega
  obtain ⟨i0, hi0S, hi0V⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  let x' : Fin (2 * (W + 1)) → Bool := Function.update x i0 true
  have hTx' : evalTerm x' T = true := by
    simp only [evalTerm, List.all_eq_true] at hTx ⊢
    intro p hp
    have hne : p.1 ≠ i0 := by
      intro heq
      apply hi0V
      simp only [V, List.mem_toFinset, List.mem_map]
      exact ⟨p, hp, heq⟩
    have h1 := hTx p hp
    simpa [evalLit, x', Function.update_of_ne hne] using h1
  have hFx' : evalDNF x' F = true := by
    simp only [evalDNF, List.any_eq_true]
    exact ⟨T, hTF, hTx'⟩
  have hsub : Finset.univ.filter (fun i => x' i = true) = insert i0 ST := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, ST, x']
    by_cases hi : i = i0
    · rw [hi]; simp
    · simp [hi]
  have hi0_not_ST : i0 ∉ ST := by
    simp only [S, ST, Finset.mem_filter, Finset.mem_univ, true_and] at hi0S ⊢
    rw [hi0S]; simp
  have hcard' : (Finset.univ.filter (fun i => x' i = true)).card = W + 1 := by
    rw [hsub, Finset.card_insert_of_notMem hi0_not_ST]
    exact congrArg (· + 1) hx_card
  have hneg_true : (!evalDNF x' F) = true := (hthr x').mpr (by omega)
  rw [hFx'] at hneg_true
  simp at hneg_true

lemma foldl_append_singleton_length {α β : Type} (f : List α → β → α)
    (gs : List β) (init : List α) :
    (gs.foldl (fun acc g => acc ++ [f acc g]) init).length = init.length + gs.length := by
  induction gs generalizing init with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (init ++ [f init g]), List.length_append, List.length_singleton]
    omega

lemma foldl_append_singleton_getD_lt {α β : Type} (f : List α → β → α)
    (gs : List β) (init : List α) (d : α) (u : ℕ) (hu : u < init.length) :
    (gs.foldl (fun acc g => acc ++ [f acc g]) init).getD u d = init.getD u d := by
  induction gs generalizing init with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hu' : u < (init ++ [f init g]).length := by simp; omega
    rw [ih (init ++ [f init g]) hu']
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hu]

lemma foldl_append_singleton_getD_add {α β : Type} (f : List α → β → α)
    (gs : List β) (init : List α) (d : α) (j : ℕ) (hj : j < gs.length) :
    (gs.foldl (fun acc g => acc ++ [f acc g]) init).getD (init.length + j) d =
      f ((gs.take j).foldl (fun acc g => acc ++ [f acc g]) init) (gs[j]'hj) := by
  induction gs generalizing init j with
  | nil => simp at hj
  | cons g gs ih =>
    cases j with
    | zero =>
      simp only [List.foldl_cons, add_zero, List.take_zero, List.foldl_nil, List.getElem_cons_zero]
      have hu : init.length < (init ++ [f init g]).length := by simp
      rw [foldl_append_singleton_getD_lt f gs (init ++ [f init g]) d init.length hu]
      simp [List.getD_eq_getElem?_getD]
    | succ j =>
      simp only [List.foldl_cons, List.take_succ_cons, List.getElem_cons_succ]
      have hj' : j < gs.length := Nat.lt_of_succ_lt_succ hj
      have hlen : (init ++ [f init g]).length + j = init.length + (j + 1) := by simp; omega
      rw [← hlen]
      exact ih (init ++ [f init g]) j hj'

def inputBits {m : ℕ} (x : Fin m → Bool) : List Bool :=
  List.ofFn x ++ (List.ofFn x).map (fun b => !b)

lemma inputBits_length {m : ℕ} (x : Fin m → Bool) : (inputBits x).length = 2 * m := by
  simp [inputBits]
  omega

def wireVal (C : Circuit) (m : ℕ) (u : ℕ) (x : Fin m → Bool) : Bool :=
  (C.wires (inputBits x)).getD u false

def wireDepth (C : Circuit) (m : ℕ) (u : ℕ) : ℕ :=
  (C.depths (2 * m)).getD u 0

lemma wireDepth_input {C : Circuit} {m u : ℕ} (hu : u < 2 * m) :
    wireDepth C m u = 0 := by
  unfold wireDepth Circuit.depths
  have hlen : u < (List.replicate (2 * m) 0).length := by simp [hu]
  rw [foldl_append_singleton_getD_lt _ C.gates (List.replicate (2 * m) 0) 0 u hlen]
  simp [List.getD_eq_getElem?_getD, hu]

lemma wireDepth_oob {C : Circuit} {m u : ℕ} (hu : 2 * m + C.size ≤ u) :
    wireDepth C m u = 0 := by
  unfold wireDepth Circuit.depths
  have hlen : (C.depths (2 * m)).length = 2 * m + C.size := by
    unfold Circuit.depths Circuit.size
    rw [foldl_append_singleton_length]
    simp
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by unfold Circuit.depths at hlen; omega)]
  rfl

lemma wireVal_input_pos {C : Circuit} {m u : ℕ} (hu : u < m) (x : Fin m → Bool) :
    wireVal C m u x = x ⟨u, hu⟩ := by
  unfold wireVal Circuit.wires
  have hlen : u < (inputBits x).length := by rw [inputBits_length]; omega
  rw [foldl_append_singleton_getD_lt _ C.gates (inputBits x) false u hlen]
  have hu' : u < (List.ofFn x).length := by simp [hu]
  simp only [inputBits, List.getD_eq_getElem?_getD, List.getElem?_append_left hu',
    List.getElem?_eq_getElem hu', List.getElem_ofFn, Option.getD_some]

lemma wireVal_input_neg {C : Circuit} {m u : ℕ} (hm : m ≤ u) (hu : u < 2 * m) (x : Fin m → Bool) :
    wireVal C m u x = !(x ⟨u - m, by omega⟩) := by
  unfold wireVal Circuit.wires
  have hlen : u < (inputBits x).length := by rw [inputBits_length]; omega
  rw [foldl_append_singleton_getD_lt _ C.gates (inputBits x) false u hlen]
  have hge : (List.ofFn x).length ≤ u := by simp [hm]
  simp only [inputBits, List.getD_eq_getElem?_getD, List.getElem?_append_right hge,
    List.length_ofFn]
  rw [List.getElem?_eq_getElem (by simp; omega)]
  simp

lemma wireVal_oob {C : Circuit} {m u : ℕ} (hu : 2 * m + C.size ≤ u) (x : Fin m → Bool) :
    wireVal C m u x = false := by
  unfold wireVal Circuit.wires
  have hlen : (C.wires (inputBits x)).length = 2 * m + C.size := by
    unfold Circuit.wires Circuit.size
    rw [foldl_append_singleton_length, inputBits_length]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by unfold Circuit.wires at hlen; omega)]
  rfl

lemma wireDepth_gate {C : Circuit} {m j : ℕ} (hj : j < C.size) :
    wireDepth C m (2 * m + j) =
      (((C.gates[j]'hj).inputs.map fun u =>
        if u < 2 * m + j then wireDepth C m u else 0).foldr max 0) + 1 := by
  have hj' : j < C.gates.length := hj
  have hstep := foldl_append_singleton_getD_add
    (fun (d : List ℕ) (g : Gate) => (g.inputs.map fun i => d.getD i 0).foldr max 0 + 1)
    C.gates (List.replicate (2 * m) 0) 0 j hj'
  rw [List.length_replicate] at hstep
  unfold wireDepth Circuit.depths
  rw [hstep]
  congr 1
  congr 1
  apply List.map_congr_left
  intro u _
  set acc := (C.gates.take j).foldl
    (fun d g => d ++ [(g.inputs.map fun i => d.getD i 0).foldr max 0 + 1])
    (List.replicate (2 * m) 0)
  have hacc_len : acc.length = 2 * m + j := by
    simp only [acc, foldl_append_singleton_length, List.length_replicate, List.length_take]
    have : j ≤ C.gates.length := le_of_lt hj'
    omega
  by_cases hu : u < 2 * m + j
  · simp only [hu, ↓reduceIte]
    have hsplit : C.gates = C.gates.take j ++ C.gates.drop j := (List.take_append_drop j C.gates).symm
    have hfold :
        C.gates.foldl (fun d g => d ++ [(g.inputs.map fun i => d.getD i 0).foldr max 0 + 1])
          (List.replicate (2 * m) 0) =
        (C.gates.drop j).foldl
          (fun d g => d ++ [(g.inputs.map fun i => d.getD i 0).foldr max 0 + 1]) acc := by
      conv_lhs => rw [hsplit]
      rw [List.foldl_append]
    rw [hfold, foldl_append_singleton_getD_lt _ (C.gates.drop j) acc 0 u (by omega)]
  · simp only [hu, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

lemma wireDepth_lt_of_input {C : Circuit} {m j u : ℕ} (hj : j < C.size)
    (hu_in : u ∈ (C.gates[j]'hj).inputs) (hu_lt : u < 2 * m + j) :
    wireDepth C m u < wireDepth C m (2 * m + j) := by
  rw [wireDepth_gate hj]
  have hle : ∀ (L : List ℕ) (a : ℕ), a ∈ L → a ≤ L.foldr max 0 := by
    intro L a ha
    induction L with
    | nil => simp at ha
    | cons x xs ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact le_max_left _ _
      · exact le_trans (ih ha') (le_max_right _ _)
  have hmem : wireDepth C m u ∈ ((C.gates[j]'hj).inputs.map fun i =>
      if i < 2 * m + j then wireDepth C m i else 0) := by
    refine List.mem_map.mpr ⟨u, hu_in, ?_⟩
    simp [hu_lt]
  have := hle _ _ hmem
  omega

lemma wireVal_gate {C : Circuit} {m j : ℕ} (hj : j < C.size) (x : Fin m → Bool) :
    wireVal C m (2 * m + j) x =
      (C.gates[j]'hj).op.eval ((C.gates[j]'hj).inputs.map fun u =>
        if u < 2 * m + j then wireVal C m u x else false) := by
  have hj' : j < C.gates.length := hj
  have hstep := foldl_append_singleton_getD_add
    (fun (w : List Bool) (g : Gate) => g.op.eval (g.inputs.map fun i => w.getD i false))
    C.gates (inputBits x) false j hj'
  rw [inputBits_length] at hstep
  unfold wireVal Circuit.wires
  rw [hstep]
  congr 1
  apply List.map_congr_left
  intro u _
  set acc := (C.gates.take j).foldl
    (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    (inputBits x)
  have hacc_len : acc.length = 2 * m + j := by
    simp only [acc, foldl_append_singleton_length, inputBits_length, List.length_take]
    have : j ≤ C.gates.length := le_of_lt hj'
    omega
  by_cases hu : u < 2 * m + j
  · simp only [hu, ↓reduceIte]
    have hsplit : C.gates = C.gates.take j ++ C.gates.drop j := (List.take_append_drop j C.gates).symm
    have hfold :
        C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
          (inputBits x) =
        (C.gates.drop j).foldl
          (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) acc := by
      conv_lhs => rw [hsplit]
      rw [List.foldl_append]
    rw [hfold, foldl_append_singleton_getD_lt _ (C.gates.drop j) acc false u (by omega)]
  · simp only [hu, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

def IsDNF {n : ℕ} (w : ℕ) (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ F : DNF n, F.Valid w ∧ ∀ x, f x = evalDNF x F

def IsCNF {n : ℕ} (w : ℕ) (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ F : DNF n, F.Valid w ∧ ∀ x, f x = !(evalDNF x F)

def IsBoth {n : ℕ} (w : ℕ) (f : (Fin n → Bool) → Bool) : Prop :=
  IsDNF w f ∧ IsCNF w f

lemma IsDNF.mono {n w₁ w₂ : ℕ} {f : (Fin n → Bool) → Bool} (h : IsDNF w₁ f) (hw : w₁ ≤ w₂) :
    IsDNF w₂ f := by
  rcases h with ⟨F, hF, heq⟩
  exact ⟨F, hF.mono hw, heq⟩

lemma IsCNF.mono {n w₁ w₂ : ℕ} {f : (Fin n → Bool) → Bool} (h : IsCNF w₁ f) (hw : w₁ ≤ w₂) :
    IsCNF w₂ f := by
  rcases h with ⟨F, hF, heq⟩
  exact ⟨F, hF.mono hw, heq⟩

lemma IsBoth.mono {n w₁ w₂ : ℕ} {f : (Fin n → Bool) → Bool} (h : IsBoth w₁ f) (hw : w₁ ≤ w₂) :
    IsBoth w₂ f :=
  ⟨h.1.mono hw, h.2.mono hw⟩

lemma isBoth_const {n w : ℕ} (b : Bool) : IsBoth w (fun _ : Fin n → Bool => b) := by
  cases b
  · exact ⟨⟨[], by simp [DNF.Valid], fun _ => rfl⟩,
           ⟨[[]], by simp [DNF.Valid, Term.Valid], fun _ => by simp [evalDNF, evalTerm]⟩⟩
  · exact ⟨⟨[[]], by simp [DNF.Valid, Term.Valid], fun _ => by simp [evalDNF, evalTerm]⟩,
           ⟨[], by simp [DNF.Valid], fun _ => rfl⟩⟩

lemma isBoth_var {n w : ℕ} (hw : 1 ≤ w) (i : Fin n) : IsBoth w (fun x : Fin n → Bool => x i) := by
  refine ⟨⟨[[(i, true)]], ?_, fun x => ?_⟩, ⟨[[(i, false)]], ?_, fun x => ?_⟩⟩
  · intro T hT; simp at hT; subst hT; exact ⟨hw, by simp⟩
  · simp [evalDNF, evalTerm, evalLit]
  · intro T hT; simp at hT; subst hT; exact ⟨hw, by simp⟩
  · cases hx : x i <;> simp [evalDNF, evalTerm, evalLit, hx]

lemma isBoth_neg_var {n w : ℕ} (hw : 1 ≤ w) (i : Fin n) :
    IsBoth w (fun x : Fin n → Bool => !(x i)) := by
  refine ⟨⟨[[(i, false)]], ?_, fun x => ?_⟩, ⟨[[(i, true)]], ?_, fun x => ?_⟩⟩
  · intro T hT; simp at hT; subst hT; exact ⟨hw, by simp⟩
  · cases hx : x i <;> simp [evalDNF, evalTerm, evalLit, hx]
  · intro T hT; simp at hT; subst hT; exact ⟨hw, by simp⟩
  · cases hx : x i <;> simp [evalDNF, evalTerm, evalLit, hx]

lemma isBoth_restrict {n l w : ℕ} (ρ : Restr n) (e : {i : Fin n // ρ i = none} ≃ Fin l)
    {f : (Fin n → Bool) → Bool} (hf : IsBoth w f) :
    IsBoth w (fun y => f (plug ρ e y)) := by
  rcases hf with ⟨⟨F1, hF1, heq1⟩, ⟨F2, hF2, heq2⟩⟩
  refine ⟨⟨restrictDNF ρ e F1, restrictDNF_valid ρ e F1 hF1, fun y => ?_⟩,
          ⟨restrictDNF ρ e F2, restrictDNF_valid ρ e F2 hF2, fun y => ?_⟩⟩
  · dsimp only; rw [heq1, evalDNF_restrictDNF]
  · dsimp only; rw [heq2, evalDNF_restrictDNF]

lemma isBoth_of_cdt_depth_le {n l w W : ℕ} (F : DNF n) (hF : F.Valid w)
    (ρ : Restr n) (e : {i : Fin n // ρ i = none} ≃ Fin l)
    (hd : (cdt F ρ).depth ≤ W) :
    IsBoth W (fun y => evalDNF (plug ρ e y) F) ∧
    IsBoth W (fun y => !(evalDNF (plug ρ e y) F)) := by
  have hu : (cdt F ρ).UsesOnly (fun i => ρ i = none) := cdtAux_usesOnly F (freeCount ρ) ρ
  have hnr : (cdt F ρ).NoRepeat := cdtAux_noRepeat F hF (freeCount ρ) ρ
  set dt' : DTree l := (cdt F ρ).reindex ρ e hu
  have hdt'_nr : dt'.NoRepeat := DTree.noRepeat_reindex ρ e (cdt F ρ) hu hnr
  have hdt'_d : dt'.depth ≤ W := by rw [DTree.depth_reindex]; exact hd
  have hdt'_eval : ∀ y, dt'.eval y = evalDNF (plug ρ e y) F := by
    intro y
    rw [DTree.eval_reindex]
    exact cdtAux_eval F (freeCount ρ) ρ (plug ρ e y) le_rfl (plug_agrees ρ e y)
  have hdnf1 : IsDNF W (fun y => evalDNF (plug ρ e y) F) := by
    refine ⟨dt'.toDNF, (dt'.toDNF_valid hdt'_nr).mono hdt'_d, fun y => ?_⟩
    rw [DTree.eval_toDNF, hdt'_eval]
  have hdnf2 : IsDNF W (fun y => !(evalDNF (plug ρ e y) F)) := by
    refine ⟨dt'.negate.toDNF,
      (dt'.negate.toDNF_valid (DTree.noRepeat_negate dt' hdt'_nr)).mono
        (by rw [DTree.depth_negate]; exact hdt'_d),
      fun y => ?_⟩
    rw [DTree.eval_toDNF, DTree.eval_negate, hdt'_eval]
  rcases hdnf1 with ⟨G1, hG1, heq1⟩
  rcases hdnf2 with ⟨G2, hG2, heq2⟩
  refine ⟨⟨⟨G1, hG1, heq1⟩, ⟨G2, hG2, fun y => ?_⟩⟩,
          ⟨⟨G2, hG2, heq2⟩, ⟨G1, hG1, fun y => ?_⟩⟩⟩
  · rw [← heq2 y, Bool.not_not]
  · rw [← heq1 y]

lemma isDNF_any_list {n w : ℕ} (fs : List ((Fin n → Bool) → Bool))
    (hfs : ∀ f ∈ fs, IsDNF w f) :
    IsDNF w (fun x => (fs.map (fun f => f x)).any id) := by
  induction fs with
  | nil => exact ⟨[], by simp [DNF.Valid], fun _ => rfl⟩
  | cons f fs ih =>
    obtain ⟨F, hF, heqF⟩ := hfs f (by simp)
    obtain ⟨G, hG, heqG⟩ := ih (fun g hg => hfs g (List.mem_cons_of_mem _ hg))
    refine ⟨F ++ G, ?_, fun x => ?_⟩
    · intro T hT
      rcases List.mem_append.mp hT with h1 | h2
      · exact hF T h1
      · exact hG T h2
    · simp only [List.map_cons, List.any_cons, id_eq, evalDNF, List.any_append]
      dsimp only at heqG
      rw [heqF x, heqG x]
      rfl

lemma isCNF_all_list {n w : ℕ} (fs : List ((Fin n → Bool) → Bool))
    (hfs : ∀ f ∈ fs, IsCNF w f) :
    IsCNF w (fun x => (fs.map (fun f => f x)).all id) := by
  induction fs with
  | nil => exact ⟨[], by simp [DNF.Valid], fun _ => rfl⟩
  | cons f fs ih =>
    obtain ⟨F, hF, heqF⟩ := hfs f (by simp)
    obtain ⟨G, hG, heqG⟩ := ih (fun g hg => hfs g (List.mem_cons_of_mem _ hg))
    refine ⟨F ++ G, ?_, fun x => ?_⟩
    · intro T hT
      rcases List.mem_append.mp hT with h1 | h2
      · exact hF T h1
      · exact hG T h2
    · simp only [List.map_cons, List.all_cons, id_eq, evalDNF, List.any_append]
      dsimp only at heqG
      rw [heqF x, heqG x]
      change (!evalDNF x F && !evalDNF x G) = !(evalDNF x F || evalDNF x G)
      cases evalDNF x F <;> cases evalDNF x G <;> rfl

lemma gate_isDNF_or_isCNF {n m w r : ℕ} (C : Circuit)
    (hAndOr : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or)
    (evalMap : (Fin n → Bool) → (Fin m → Bool))
    (hwires : ∀ u : ℕ, wireDepth C m u ≤ r → IsBoth w (fun x => wireVal C m u (evalMap x)))
    (j : ℕ) (hj : j < C.size) (hd : wireDepth C m (2 * m + j) ≤ r + 1) :
    IsDNF w (fun x => wireVal C m (2 * m + j) (evalMap x)) ∨
    IsCNF w (fun x => wireVal C m (2 * m + j) (evalMap x)) := by
  set g := C.gates[j]'hj
  have hg_mem : g ∈ C.gates := List.getElem_mem hj
  let fs : List ((Fin n → Bool) → Bool) :=
    g.inputs.map (fun u x => if u < 2 * m + j then wireVal C m u (evalMap x) else false)
  have hfs_both : ∀ f ∈ fs, IsBoth w f := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨u, hu_in, rfl⟩
    by_cases hu : u < 2 * m + j
    · simp only [hu, ↓reduceIte]
      have hult : wireDepth C m u < wireDepth C m (2 * m + j) :=
        wireDepth_lt_of_input hj hu_in hu
      exact hwires u (by omega)
    · simp only [hu, ↓reduceIte]
      exact isBoth_const false
  have hmap_eq : ∀ x, fs.map (fun f => f x) =
      g.inputs.map (fun u => if u < 2 * m + j then wireVal C m u (evalMap x) else false) := by
    intro x
    simp [fs, List.map_map, Function.comp_def]
  rcases hAndOr g hg_mem with hand | hor
  · right
    have hcnf := isCNF_all_list fs (fun f hf => (hfs_both f hf).2)
    rcases hcnf with ⟨F, hF, heq⟩
    refine ⟨F, hF, fun x => ?_⟩
    dsimp only
    rw [wireVal_gate hj, hand]
    simp only [GateOp.eval]
    rw [← hmap_eq x]
    exact heq x
  · left
    have hdnf := isDNF_any_list fs (fun f hf => (hfs_both f hf).1)
    rcases hdnf with ⟨F, hF, heq⟩
    refine ⟨F, hF, fun x => ?_⟩
    dsimp only
    rw [wireVal_gate hj, hor]
    simp only [GateOp.eval]
    rw [← hmap_eq x]
    exact heq x

lemma switching_round {n m l T1 T0 T1' T0' w W r : ℕ} (C : Circuit)
    (hAndOr : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or)
    (hw : 1 ≤ w) (hW : 1 ≤ W) (hwW : w ≤ W)
    (hs : C.size < 2 ^ (W + 1))
    (hsum : T1 + T0 = n) (hsum' : T1' + T0' = l)
    (hT1 : T1' ≤ T1) (hT0 : T0' ≤ T0) (hl : W + 1 ≤ l)
    (hmin : 16 * w * l ≤ min (T1 - T1') (T0 - T0'))
    (evalMap : (Fin n → Bool) → (Fin m → Bool))
    (hthr : ∀ x : Fin n → Bool,
      wireVal C m C.output (evalMap x) = true ↔
        T1 ≤ (Finset.univ.filter (fun i => x i = true)).card)
    (hwires : ∀ u : ℕ, wireDepth C m u ≤ r → IsBoth w (fun x => wireVal C m u (evalMap x))) :
    ∃ evalMap' : (Fin l → Bool) → (Fin m → Bool),
      (∀ y : Fin l → Bool,
        wireVal C m C.output (evalMap' y) = true ↔
          T1' ≤ (Finset.univ.filter (fun j => y j = true)).card) ∧
      (∀ u : ℕ, wireDepth C m u ≤ r + 1 → IsBoth W (fun y => wireVal C m u (evalMap' y))) := by
  classical
  have hgate_spec : ∀ j : Fin C.size,
      ∃ (F : DNF n), F.Valid w ∧
        (wireDepth C m (2 * m + j.val) ≤ r + 1 →
          (∀ x, wireVal C m (2 * m + j.val) (evalMap x) = evalDNF x F) ∨
          (∀ x, wireVal C m (2 * m + j.val) (evalMap x) = !(evalDNF x F))) := by
    intro j
    by_cases hd : wireDepth C m (2 * m + j.val) ≤ r + 1
    · rcases gate_isDNF_or_isCNF C hAndOr evalMap hwires j.val j.isLt hd with
        ⟨F, hF, heq⟩ | ⟨F, hF, heq⟩
      · exact ⟨F, hF, fun _ => Or.inl heq⟩
      · exact ⟨F, hF, fun _ => Or.inr heq⟩
    · exact ⟨[], by simp [DNF.Valid], fun h => absurd h hd⟩
  let Fs : Fin C.size → DNF n := fun j => Classical.choose (hgate_spec j)
  have hFs : ∀ j : Fin C.size, (Fs j).Valid w :=
    fun j => (Classical.choose_spec (hgate_spec j)).1
  have hFs_eq : ∀ j : Fin C.size, wireDepth C m (2 * m + j.val) ≤ r + 1 →
      (∀ x, wireVal C m (2 * m + j.val) (evalMap x) = evalDNF x (Fs j)) ∨
      (∀ x, wireVal C m (2 * m + j.val) (evalMap x) = !(evalDNF x (Fs j))) :=
    fun j => (Classical.choose_spec (hgate_spec j)).2
  have hlab : l + (T1 - T1') + (T0 - T0') = n := by omega
  obtain ⟨ρ, hρR, hρgood⟩ :=
    exists_good_restriction Fs hFs hlab hw hW hl hmin hs
  simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hρR
  rcases hρR with ⟨hfree_l, htrue_a, _⟩
  have hcard_sub : Fintype.card {i : Fin n // ρ i = none} = l := by
    rw [Fintype.card_subtype]
    exact hfree_l
  let e : {i : Fin n // ρ i = none} ≃ Fin l := Fintype.equivFinOfCardEq hcard_sub
  refine ⟨fun y => evalMap (plug ρ e y), ?_, ?_⟩
  · intro y
    rw [hthr (plug ρ e y), plug_card_true ρ e y, htrue_a]
    omega
  · intro u hu
    by_cases hu1 : u < 2 * m
    · have h0 : wireDepth C m u ≤ r := by rw [wireDepth_input hu1]; omega
      exact isBoth_restrict ρ e ((hwires u h0).mono hwW)
    · by_cases hu2 : 2 * m + C.size ≤ u
      · have h0 : wireDepth C m u ≤ r := by rw [wireDepth_oob hu2]; omega
        exact isBoth_restrict ρ e ((hwires u h0).mono hwW)
      · have hj : u - 2 * m < C.size := by omega
        have hu_eq : 2 * m + (u - 2 * m) = u := by omega
        let j : Fin C.size := ⟨u - 2 * m, hj⟩
        have hdj : wireDepth C m (2 * m + j.val) ≤ r + 1 := by simpa [j, hu_eq] using hu
        have hboth := isBoth_of_cdt_depth_le (Fs j) (hFs j) ρ e (hρgood j)
        rcases hFs_eq j hdj with heq | heq
        · have hfun : (fun y => wireVal C m u (evalMap (plug ρ e y))) =
              (fun y => evalDNF (plug ρ e y) (Fs j)) := by
            funext y; rw [← hu_eq]; exact heq (plug ρ e y)
          rw [hfun]; exact hboth.1
        · have hfun : (fun y => wireVal C m u (evalMap (plug ρ e y))) =
              (fun y => !(evalDNF (plug ρ e y) (Fs j))) := by
            funext y; rw [← hu_eq]; exact heq (plug ρ e y)
          rw [hfun]; exact hboth.2

lemma switching_rounds_iter {m W : ℕ} (C : Circuit)
    (hAndOr : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or)
    (hW : 1 ≤ W) (hs : C.size < 2 ^ (W + 1)) :
    ∀ (k r : ℕ)
      (evalMap : (Fin (2 * ((W + 1) * (32 * W + 1) ^ k)) → Bool) → (Fin m → Bool)),
      (∀ x, wireVal C m C.output (evalMap x) = true ↔
        (W + 1) * (32 * W + 1) ^ k ≤ (Finset.univ.filter (fun i => x i = true)).card) →
      (∀ u : ℕ, wireDepth C m u ≤ r → IsBoth W (fun x => wireVal C m u (evalMap x))) →
      ∃ evalMap' : (Fin (2 * (W + 1)) → Bool) → (Fin m → Bool),
        (∀ y, wireVal C m C.output (evalMap' y) = true ↔
          W + 1 ≤ (Finset.univ.filter (fun j => y j = true)).card) ∧
        (∀ u : ℕ, wireDepth C m u ≤ r + k → IsBoth W (fun y => wireVal C m u (evalMap' y))) := by
  intro k
  induction k with
  | zero =>
    intro r evalMap hthr hwires
    let e : Fin (2 * ((W + 1) * (32 * W + 1) ^ 0)) ≃ Fin (2 * (W + 1)) := finCongr (by simp)
    let ρ0 : Restr (2 * ((W + 1) * (32 * W + 1) ^ 0)) := fun _ => none
    let e0 : {i : Fin (2 * ((W + 1) * (32 * W + 1) ^ 0)) // ρ0 i = none} ≃ Fin (2 * (W + 1)) :=
      { toFun := fun i => e i.1
        invFun := fun j => ⟨e.symm j, rfl⟩
        left_inv := fun ⟨i, _⟩ => Subtype.ext (e.symm_apply_apply i)
        right_inv := fun j => e.apply_symm_apply j }
    refine ⟨fun y => evalMap (plug ρ0 e0 y), ?_, ?_⟩
    · intro y
      have h1 := hthr (plug ρ0 e0 y)
      simp only [pow_zero, mul_one] at h1
      rw [h1, plug_card_true ρ0 e0 y]
      have htc : trueCount ρ0 = 0 := by
        unfold trueCount trueSet ρ0
        simp only [reduceCtorEq, Finset.filter_false, Finset.card_empty]
      rw [htc, zero_add]
    · intro u hu
      exact isBoth_restrict ρ0 e0 (hwires u (by omega))
  | succ k ih =>
    intro r evalMap hthr hwires
    let T_next := (W + 1) * (32 * W + 1) ^ k
    let T_cur := (W + 1) * (32 * W + 1) ^ (k + 1)
    have hT_eq : T_cur = T_next * (32 * W + 1) := by
      simp only [T_cur, T_next, pow_succ, mul_assoc]
    have hT_le : T_next ≤ T_cur := by
      rw [hT_eq]
      exact Nat.le_mul_of_pos_right T_next (by omega)
    have hdiff : T_cur - T_next = 32 * W * T_next := by
      rw [hT_eq]
      have : T_next * (32 * W + 1) = 32 * W * T_next + T_next := by ring
      omega
    have h1pow : 1 ≤ (32 * W + 1) ^ k := Nat.one_le_pow k (32 * W + 1) (by omega)
    have hT_ge : W + 1 ≤ T_next := by
      calc
        W + 1 = (W + 1) * 1 := (mul_one _).symm
        _ ≤ (W + 1) * (32 * W + 1) ^ k := Nat.mul_le_mul_left _ h1pow
    have hmin_eq : 16 * W * (2 * T_next) ≤ min (T_cur - T_next) (T_cur - T_next) := by
      rw [hdiff, min_self]
      have : 16 * W * (2 * T_next) = 32 * W * T_next := by ring
      omega
    obtain ⟨evalMap1, hthr1, hwires1⟩ :=
      switching_round (n := 2 * T_cur) (l := 2 * T_next)
        (T1 := T_cur) (T0 := T_cur) (T1' := T_next) (T0' := T_next)
        (w := W) (W := W) (r := r) C hAndOr hW hW le_rfl hs
        (by omega) (by omega) hT_le hT_le (by omega) hmin_eq
        evalMap hthr hwires
    obtain ⟨evalMap', hthr', hwires'⟩ := ih (r + 1) evalMap1 hthr1 hwires1
    refine ⟨evalMap', hthr', fun u hu => hwires' u (by omega)⟩

lemma count_true_ofFn {m : ℕ} (x : Fin m → Bool) :
    (List.ofFn x).count true = (Finset.univ.filter (fun i : Fin m => x i = true)).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.count_cons, Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter]
    rw [ih (fun i => x i.succ)]
    cases x 0 <;> simp [add_comm]

lemma main_proof (d m t : ℕ) (C : Circuit) (hd : 2 ≤ d)
    (hAndOr : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or)
    (hdepth : C.depth (2 * m) ≤ d)
    (heval : ∀ x : List Bool, x.length = m →
      (C.eval (x ++ x.map (fun b => !b)) = true ↔ t ≤ x.count true)) :
    min t (m - t) < 33 * (max 1 (Nat.log 2 C.size) + 1) *
      (32 * max 1 (Nat.log 2 C.size) + 1) ^ (d - 2) := by
  by_contra hlt
  have hge : 33 * (max 1 (Nat.log 2 C.size) + 1) *
      (32 * max 1 (Nat.log 2 C.size) + 1) ^ (d - 2) ≤ min t (m - t) := le_of_not_gt hlt
  set W := max 1 (Nat.log 2 C.size)
  have hW : 1 ≤ W := le_max_left 1 _
  have hs : C.size < 2 ^ (W + 1) := by
    by_cases hs0 : C.size = 0
    · rw [hs0]; positivity
    · have h1 : C.size < 2 ^ (Nat.log 2 C.size + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) C.size
      have h2 : Nat.log 2 C.size + 1 ≤ W + 1 := Nat.add_le_add_right (le_max_right 1 _) 1
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2)
  set T1_after := (W + 1) * (32 * W + 1) ^ (d - 2)
  have ht_ge : 33 * T1_after ≤ t := by
    have := le_trans hge (min_le_left t (m - t))
    simpa [T1_after, mul_assoc] using this
  have hmt_ge : 33 * T1_after ≤ m - t := by
    have := le_trans hge (min_le_right t (m - t))
    simpa [T1_after, mul_assoc] using this
  have htm : t ≤ m := by
    have hpos : 0 < 33 * T1_after := by positivity
    omega
  have hthr0 : ∀ x : Fin m → Bool,
      wireVal C m C.output x = true ↔
        t ≤ (Finset.univ.filter (fun i : Fin m => x i = true)).card := by
    intro x
    have h1 := heval (List.ofFn x) (List.length_ofFn)
    rw [count_true_ofFn] at h1
    exact h1
  have hwires0 : ∀ u : ℕ, wireDepth C m u ≤ 0 → IsBoth 1 (fun x : Fin m → Bool => wireVal C m u x) := by
    intro u hu
    by_cases hu1 : u < m
    · have hfun : (fun x : Fin m → Bool => wireVal C m u x) = fun x => x ⟨u, hu1⟩ := by
        funext x; exact wireVal_input_pos hu1 x
      rw [hfun]; exact isBoth_var le_rfl ⟨u, hu1⟩
    · by_cases hu2 : u < 2 * m
      · have hfun : (fun x : Fin m → Bool => wireVal C m u x) = fun x => !(x ⟨u - m, by omega⟩) := by
          funext x; exact wireVal_input_neg (by omega) hu2 x
        rw [hfun]; exact isBoth_neg_var le_rfl ⟨u - m, by omega⟩
      · by_cases hu3 : 2 * m + C.size ≤ u
        · have hfun : (fun x : Fin m → Bool => wireVal C m u x) = fun _ => false := by
            funext x; exact wireVal_oob hu3 x
          rw [hfun]; exact isBoth_const false
        · exfalso
          have hj : u - 2 * m < C.size := by omega
          have hu_eq : 2 * m + (u - 2 * m) = u := by omega
          have hpos : 1 ≤ wireDepth C m u := by
            rw [← hu_eq, wireDepth_gate hj]
            omega
          omega
  have h1pow : 1 ≤ (32 * W + 1) ^ (d - 2) := Nat.one_le_pow (d - 2) (32 * W + 1) (by omega)
  have hT_ge : W + 1 ≤ T1_after := by
    calc
      W + 1 = (W + 1) * 1 := (mul_one _).symm
      _ ≤ (W + 1) * (32 * W + 1) ^ (d - 2) := Nat.mul_le_mul_left _ h1pow
  obtain ⟨evalMap1, hthr1, hwires1⟩ :=
    switching_round (n := m) (l := 2 * T1_after)
      (T1 := t) (T0 := m - t) (T1' := T1_after) (T0' := T1_after)
      (w := 1) (W := W) (r := 0) C hAndOr le_rfl hW hW hs
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by
        have h1 : 32 * T1_after ≤ t - T1_after := by omega
        have h2 : 32 * T1_after ≤ (m - t) - T1_after := by omega
        have h3 : 16 * 1 * (2 * T1_after) = 32 * T1_after := by ring
        rw [h3]
        exact le_min h1 h2)
      id hthr0 hwires0
  obtain ⟨evalMapF, hthrF, hwiresF⟩ :=
    switching_rounds_iter C hAndOr hW hs (d - 2) 1 evalMap1 hthr1 hwires1
  have hdepth_out : wireDepth C m C.output ≤ d := hdepth
  have h1d : 1 + (d - 2) = d - 1 := by omega
  rw [h1d] at hwiresF
  have hout_dnf_or_cnf :
      IsDNF W (fun y => wireVal C m C.output (evalMapF y)) ∨
      IsCNF W (fun y => wireVal C m C.output (evalMapF y)) := by
    by_cases h1 : C.output < 2 * m
    · left
      exact (hwiresF C.output (by rw [wireDepth_input h1]; omega)).1
    · by_cases h2 : 2 * m + C.size ≤ C.output
      · left
        exact (hwiresF C.output (by rw [wireDepth_oob h2]; omega)).1
      · have hj : C.output - 2 * m < C.size := by omega
        have heq : 2 * m + (C.output - 2 * m) = C.output := by omega
        have hd' : wireDepth C m (2 * m + (C.output - 2 * m)) ≤ (d - 1) + 1 := by
          rw [heq]; omega
        have hres := gate_isDNF_or_isCNF C hAndOr evalMapF hwiresF (C.output - 2 * m) hj hd'
        rwa [heq] at hres
  rcases hout_dnf_or_cnf with ⟨F, hF, hFeq⟩ | ⟨F, hF, hFeq⟩
  · apply dnf_not_threshold F hF
    intro y
    have h1 := hFeq y
    dsimp only at h1
    rw [← h1]
    exact hthrF y
  · apply cnf_not_threshold F hF
    intro y
    have h1 := hFeq y
    dsimp only at h1
    rw [← h1]
    exact hthrF y

end PEqualNP.Outside.L_clb_815

theorem PEqualNP.Outside.L_clb_815 : (
  ∀ (d m t : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 2 ≤ d →
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
    C.depth (2 * m) ≤ d →
    (∀ x : List Bool, x.length = m → (C.eval (x ++ x.map (fun b => !b)) = true ↔ t ≤ x.count true)) →
    min t (m - t) < 33 * (max 1 (Nat.log 2 C.size) + 1) * (32 * max 1 (Nat.log 2 C.size) + 1) ^ (d - 2)
  ) := by
  intro d m t C hd hAndOr hdepth heval
  exact PEqualNP.Outside.L_clb_815.main_proof d m t C hd hAndOr hdepth heval
