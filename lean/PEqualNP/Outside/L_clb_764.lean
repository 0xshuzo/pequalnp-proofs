import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_764
open PEqualNP.CircuitLowerBounds
open Finset

section Abs
variable {m : ℕ}

def LitF (g : Finset (Fin m) → Bool) : Prop :=
  (∃ i, ∀ z, g z = decide (i ∈ z)) ∨ (∀ a b : Finset (Fin m), a ⊆ b → g b = true → g a = true)

def GoodAt (Rp U : Finset (Fin m)) (w : ℕ) (g : Finset (Fin m) → Bool) : Prop :=
  ∀ y, y ⊆ U → g (Rp ∪ y) = false → ∃ S : Finset (Fin m), S.card ≤ w ∧
    ∀ T, y ⊆ T → T ⊆ U → g (Rp ∪ T) = true → ∃ i ∈ S, i ∈ T ∧ i ∉ y

theorem lit_good {Rp U : Finset (Fin m)} {w : ℕ} {g : Finset (Fin m) → Bool}
    (hw : 1 ≤ w) (h : LitF g) : GoodAt Rp U w g := by
  intro y _ hy
  rcases h with ⟨i, hi⟩ | hanti
  · refine ⟨{i}, by simpa using hw, ?_⟩
    intro T _ _ hT
    rw [hi] at hy hT
    simp only [decide_eq_false_iff_not, mem_union, not_or, decide_eq_true_eq] at hy hT
    refine ⟨i, by simp, ?_, hy.2⟩
    rcases hT with h1 | h1
    · exact absurd h1 hy.1
    · exact h1
  · refine ⟨∅, by simp, ?_⟩
    intro T hyT _ hT
    have := hanti (Rp ∪ y) (Rp ∪ T) (union_subset_union (le_refl _) hyT) hT
    rw [hy] at this; cases this

theorem and_good {ι : Type} {Rp U : Finset (Fin m)} {w : ℕ} {g : Finset (Fin m) → Bool}
    (I : List ι) (F : ι → Finset (Fin m) → Bool)
    (hg : ∀ z, g z = true ↔ ∀ a ∈ I, F a z = true) (hs : ∀ a ∈ I, GoodAt Rp U w (F a)) :
    GoodAt Rp U w g := by
  intro y hyU hy
  have : ∃ a ∈ I, F a (Rp ∪ y) = false := by
    by_contra hc
    push Not at hc
    have : g (Rp ∪ y) = true := (hg _).2 (fun a ha => by simpa using hc a ha)
    rw [hy] at this; cases this
  obtain ⟨a, ha, hfa⟩ := this
  obtain ⟨S, hS, hS2⟩ := hs a ha y hyU hfa
  exact ⟨S, hS, fun T h1 h2 h3 => hS2 T h1 h2 ((hg _).1 h3 a ha)⟩

theorem clause_good {ι : Type} {Rp U : Finset (Fin m)} {w : ℕ} {g : Finset (Fin m) → Bool}
    (I : List ι) (F : ι → Finset (Fin m) → Bool)
    (hg : ∀ z, g z = true ↔ ∃ a ∈ I, F a z = true) (hl : ∀ a ∈ I, LitF (F a))
    (P : Finset (Fin m)) (hP : ∀ a ∈ I, ∀ i, (∀ z, F a z = decide (i ∈ z)) → i ∈ P)
    (hw : P.card ≤ w) : GoodAt Rp U w g := by
  intro y _ hy
  refine ⟨P, hw, ?_⟩
  intro T hyT _ hT
  obtain ⟨a, ha, hFa⟩ := (hg _).1 hT
  have hFy : F a (Rp ∪ y) = false := by
    by_contra hc
    have : g (Rp ∪ y) = true := (hg _).2 ⟨a, ha, by simpa using hc⟩
    rw [hy] at this; cases this
  rcases hl a ha with ⟨i, hi⟩ | hanti
  · rw [hi] at hFa hFy
    simp only [decide_eq_false_iff_not, mem_union, not_or, decide_eq_true_eq] at hFy hFa
    refine ⟨i, hP a ha i hi, ?_, hFy.2⟩
    rcases hFa with h1 | h1
    · exact absurd h1 hFy.1
    · exact h1
  · have := hanti (Rp ∪ y) (Rp ∪ T) (union_subset_union (le_refl _) hyT) hFa
    rw [hFy] at this; cases this

theorem clause_hit {ι : Type} {Rp U : Finset (Fin m)} {w : ℕ} {g : Finset (Fin m) → Bool}
    (I : List ι) (F : ι → Finset (Fin m) → Bool)
    (hg : ∀ z, g z = true ↔ ∃ a ∈ I, F a z = true)
    (i : Fin m) (hi : i ∈ Rp) (a : ι) (ha : a ∈ I) (hF : ∀ z, F a z = decide (i ∈ z)) :
    GoodAt Rp U w g := by
  intro y _ hy
  have : g (Rp ∪ y) = true := (hg _).2 ⟨a, ha, by rw [hF]; simp [hi]⟩
  rw [hy] at this; cases this

theorem count_aux {Rp U : Finset (Fin m)} {w τ : ℕ} {g : Finset (Fin m) → Bool}
    (hgood : GoodAt Rp U w g)
    (hf : ∀ y, y ⊆ U → y.card < τ → g (Rp ∪ y) = false) :
    ∀ j y, y ⊆ U → y.card + j = τ →
      ((powersetCard τ U).filter (fun T => y ⊆ T ∧ g (Rp ∪ T) = true)).card ≤ w ^ j := by
  classical
  intro j
  induction j with
  | zero =>
    intro y _ hy
    rw [pow_zero]
    apply card_le_one.2
    intro a ha b hb
    simp only [mem_filter, mem_powersetCard] at ha hb
    have h1 : a = y := (eq_of_subset_of_card_le ha.2.1 (by omega)).symm
    have h2 : b = y := (eq_of_subset_of_card_le hb.2.1 (by omega)).symm
    rw [h1, h2]
  | succ j ih =>
    intro y hyU hy
    obtain ⟨S, hS, hS2⟩ := hgood y hyU (hf y hyU (by omega))
    have hsub : ((powersetCard τ U).filter (fun T => y ⊆ T ∧ g (Rp ∪ T) = true)) ⊆
        (S.filter (fun i => i ∈ U ∧ i ∉ y)).biUnion
          (fun i => (powersetCard τ U).filter (fun T => insert i y ⊆ T ∧ g (Rp ∪ T) = true)) := by
      intro T hT
      simp only [mem_filter, mem_powersetCard] at hT
      obtain ⟨i, hiS, hiT, hiy⟩ := hS2 T hT.2.1 hT.1.1 hT.2.2
      simp only [mem_biUnion, mem_filter, mem_powersetCard]
      exact ⟨i, ⟨hiS, hT.1.1 hiT, hiy⟩, ⟨hT.1, insert_subset hiT hT.2.1, hT.2.2⟩⟩
    calc _ ≤ _ := card_le_card hsub
      _ ≤ ∑ i ∈ S.filter (fun i => i ∈ U ∧ i ∉ y),
            ((powersetCard τ U).filter (fun T => insert i y ⊆ T ∧ g (Rp ∪ T) = true)).card :=
          card_biUnion_le
      _ ≤ ∑ i ∈ S.filter (fun i => i ∈ U ∧ i ∉ y), w ^ j := by
          apply sum_le_sum
          intro i hi
          simp only [mem_filter] at hi
          apply ih
          · exact insert_subset hi.2.1 hyU
          · rw [card_insert_of_notMem hi.2.2]; omega
      _ = (S.filter (fun i => i ∈ U ∧ i ∉ y)).card * w ^ j := by rw [sum_const, smul_eq_mul]
      _ ≤ w * w ^ j := Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hS)
      _ = w ^ (j + 1) := by ring

theorem count {Rp U : Finset (Fin m)} {w τ : ℕ} {g : Finset (Fin m) → Bool}
    (hgood : GoodAt Rp U w g)
    (hf : ∀ y, y ⊆ U → y.card < τ → g (Rp ∪ y) = false) :
    ((powersetCard τ U).filter (fun T => g (Rp ∪ T) = true)).card ≤ w ^ τ := by
  have := count_aux hgood hf τ ∅ (empty_subset _) (by simp)
  simpa using this

end Abs

section Sys
variable {m : ℕ}

structure Sys (m : ℕ) where
  B : ℕ
  len : ℕ
  op : ℕ → GateOp
  ins : ℕ → List ℕ
  V : ℕ → Finset (Fin m) → Bool
  D : ℕ → ℕ
  κ : Bool

def Sys.ch (S : Sys m) (j i : ℕ) : Finset (Fin m) → Bool :=
  fun z => if i < S.B + j then S.V i z else S.κ

def Sys.cd (S : Sys m) (j i : ℕ) : ℕ := if i < S.B + j then S.D i else 0

def Sys.Ok (S : Sys m) : Prop :=
  (∀ ι, ¬ (S.B ≤ ι ∧ ι < S.B + S.len) → LitF (S.V ι) ∧ S.D ι = 0) ∧
  (∀ j < S.len, (S.op j = .and ∨ S.op j = .or) ∧
     (∀ z, S.V (S.B + j) z = (S.op j).eval ((S.ins j).map fun i => S.ch j i z)) ∧
     S.D (S.B + j) = ((S.ins j).map fun i => S.cd j i).foldr max 0 + 1)

theorem le_foldr_max {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem const_lit (b : Bool) : LitF (fun _ : Finset (Fin m) => b) := Or.inr (fun _ _ _ h => h)

theorem eval_and_map {α : Type} (l : List α) (f : α → Bool) :
    GateOp.and.eval (l.map f) = true ↔ ∀ a ∈ l, f a = true := by
  simp [GateOp.eval]

theorem eval_or_map {α : Type} (l : List α) (f : α → Bool) :
    GateOp.or.eval (l.map f) = true ↔ ∃ a ∈ l, f a = true := by
  simp [GateOp.eval]

theorem child_lt {S : Sys m} (hS : S.Ok) {j : ℕ} (hj : j < S.len) {i : ℕ} (hi : i ∈ S.ins j) :
    S.cd j i < S.D (S.B + j) := by
  rw [(hS.2 j hj).2.2]
  have := le_foldr_max (List.mem_map_of_mem (f := fun i => S.cd j i) hi)
  omega

theorem gate_pos {S : Sys m} (hS : S.Ok) {j : ℕ} (hj : j < S.len) : 1 ≤ S.D (S.B + j) := by
  rw [(hS.2 j hj).2.2]; omega

theorem child_cases {S : Sys m} (hS : S.Ok) (j i : ℕ) :
    (LitF (S.ch j i) ∧ S.cd j i = 0) ∨
      (∃ j' < S.len, S.ch j i = S.V (S.B + j') ∧ S.cd j i = S.D (S.B + j')) := by
  unfold Sys.ch Sys.cd
  by_cases h : i < S.B + j
  · simp only [h, ite_true]
    by_cases hg : S.B ≤ i ∧ i < S.B + S.len
    · right
      have e : S.B + (i - S.B) = i := by omega
      refine ⟨i - S.B, by omega, ?_, by rw [e]⟩
      rw [e]
    · left
      exact ⟨(hS.1 i hg).1, (hS.1 i hg).2⟩
  · simp only [h, ite_false]
    left
    exact ⟨const_lit _, by trivial⟩

open Classical in
noncomputable def Sys.Pv (S : Sys m) (j : ℕ) : Finset (Fin m) :=
  univ.filter (fun i => ∃ ι ∈ S.ins j, ∀ z, S.ch j ι z = decide (i ∈ z))

def Sys.Hit (S : Sys m) (Rp : Finset (Fin m)) (w : ℕ) : Prop :=
  ∀ j < S.len, S.D (S.B + j) = 1 → S.op j = .or → (S.Pv j).card ≤ w ∨ ∃ i ∈ Rp, i ∈ S.Pv j

theorem ga1 {S : Sys m} (hS : S.Ok) {Rp U : Finset (Fin m)} {w : ℕ} (hH : S.Hit Rp w)
    (hw : 1 ≤ w) : ∀ j < S.len, S.D (S.B + j) ≤ 1 → GoodAt Rp U w (S.V (S.B + j)) := by
  intro j hj hD
  obtain ⟨hop, hV, _⟩ := hS.2 j hj
  have hlit : ∀ i ∈ S.ins j, LitF (S.ch j i) := by
    intro i hi
    have h1 := child_lt hS hj hi
    rcases child_cases hS j i with h | ⟨j', hj', _, hcd⟩
    · exact h.1
    · have := gate_pos hS hj'; omega
  rcases hop with h | h
  · exact and_good (S.ins j) (S.ch j) (fun z => by rw [hV, h]; exact eval_and_map _ _)
      (fun a ha => lit_good hw (hlit a ha))
  · have hD1 : S.D (S.B + j) = 1 := by have := gate_pos hS hj; omega
    have hg : ∀ z, S.V (S.B + j) z = true ↔ ∃ a ∈ S.ins j, S.ch j a z = true :=
      fun z => by rw [hV, h]; exact eval_or_map _ _
    rcases hH j hj hD1 h with hc | ⟨i, hiR, hiP⟩
    · refine clause_good (S.ins j) (S.ch j) hg hlit (S.Pv j) ?_ hc
      intro a ha i hF
      simp only [Sys.Pv, mem_filter, mem_univ, true_and]
      exact ⟨a, ha, hF⟩
    · simp only [Sys.Pv, mem_filter, mem_univ, true_and] at hiP
      obtain ⟨a, ha, hF⟩ := hiP
      exact clause_hit (S.ins j) (S.ch j) hg i hiR a ha hF

theorem child_good1 {S : Sys m} (hS : S.Ok) {Rp U : Finset (Fin m)} {w : ℕ} (hH : S.Hit Rp w)
    (hw : 1 ≤ w) (j i : ℕ) (h : S.cd j i ≤ 1) : GoodAt Rp U w (S.ch j i) := by
  rcases child_cases hS j i with h1 | ⟨j', hj', he, hcd⟩
  · exact lit_good hw h1.1
  · rw [he]; exact ga1 hS hH hw j' hj' (by omega)

theorem ga2 {S : Sys m} (hS : S.Ok) {Rp U : Finset (Fin m)} {w : ℕ} (hH : S.Hit Rp w)
    (hw : 1 ≤ w) : ∀ j < S.len, S.D (S.B + j) ≤ 2 → S.op j = .and →
      GoodAt Rp U w (S.V (S.B + j)) := by
  intro j hj hD h
  obtain ⟨_, hV, _⟩ := hS.2 j hj
  exact and_good (S.ins j) (S.ch j) (fun z => by rw [hV, h]; exact eval_and_map _ _)
    (fun a ha => child_good1 hS hH hw j a (by have := child_lt hS hj ha; omega))

theorem cover {S : Sys m} (hS : S.Ok) {Rp U : Finset (Fin m)} {w : ℕ} (hH : S.Hit Rp w)
    (hw : 1 ≤ w) (ι0 : ℕ) (f : Finset (Fin m) → Bool) (hout : ∀ z, S.V ι0 z = f z)
    (hD : S.D ι0 ≤ 3) (hor : ∀ j < S.len, ι0 = S.B + j → S.op j = .or) :
    ∀ z, f z = true → ∃ g : Finset (Fin m) → Bool, g z = true ∧
      (∀ z', g z' = true → f z' = true) ∧
      (LitF g ∨ ∃ j < S.len, g = S.V (S.B + j) ∧ GoodAt Rp U w g) := by
  intro z hz
  by_cases hg : S.B ≤ ι0 ∧ ι0 < S.B + S.len
  · obtain ⟨j0, rfl⟩ : ∃ j0, ι0 = S.B + j0 := ⟨ι0 - S.B, by omega⟩
    have hj0 : j0 < S.len := by omega
    have hop := hor j0 hj0 rfl
    obtain ⟨_, hV, _⟩ := hS.2 j0 hj0
    have hor0 : ∀ z, f z = true ↔ ∃ a ∈ S.ins j0, S.ch j0 a z = true :=
      fun z => by rw [← hout, hV, hop]; exact eval_or_map _ _
    obtain ⟨i, hi, hci⟩ := (hor0 z).1 hz
    have hcf : ∀ z', S.ch j0 i z' = true → f z' = true := fun z' h => (hor0 z').2 ⟨i, hi, h⟩
    have hcd := child_lt hS hj0 hi
    rcases child_cases hS j0 i with h1 | ⟨j1, hj1, he, hcd1⟩
    · exact ⟨_, hci, hcf, Or.inl h1.1⟩
    · rw [he] at hci hcf
      obtain ⟨hop1, hV1, _⟩ := hS.2 j1 hj1
      rcases hop1 with ha | ho
      · exact ⟨_, hci, hcf, Or.inr ⟨j1, hj1, rfl, ga2 hS hH hw j1 hj1 (by omega) ha⟩⟩
      · have hor1 : ∀ z, S.V (S.B + j1) z = true ↔ ∃ a ∈ S.ins j1, S.ch j1 a z = true :=
          fun z => by rw [hV1, ho]; exact eval_or_map _ _
        obtain ⟨i', hi', hci'⟩ := (hor1 z).1 hci
        have hcf' : ∀ z', S.ch j1 i' z' = true → f z' = true :=
          fun z' h => hcf z' ((hor1 z').2 ⟨i', hi', h⟩)
        have hcd' := child_lt hS hj1 hi'
        rcases child_cases hS j1 i' with h2 | ⟨j2, hj2, he2, hcd2⟩
        · exact ⟨_, hci', hcf', Or.inl h2.1⟩
        · rw [he2] at hci' hcf'
          exact ⟨_, hci', hcf', Or.inr ⟨j2, hj2, rfl, ga1 hS hH hw j2 hj2 (by omega)⟩⟩
  · exact ⟨S.V ι0, (hout z).trans hz, fun z' h => (hout z').symm.trans h, Or.inl (hS.1 ι0 hg).1⟩

theorem lit_piece_false {g f : Finset (Fin m) → Bool} (hg : LitF g)
    (hle : ∀ z, g z = true → f z = true) {t τ : ℕ} (hf : ∀ z, f z = decide (t ≤ z.card))
    {Rp T : Finset (Fin m)} (hτ : 2 ≤ τ) (hRp : Rp.card + τ = t)
    (hgT : g (Rp ∪ T) = true) : False := by
  rcases hg with ⟨i, hi⟩ | hanti
  · have h1 : g (Rp ∪ {i}) = true := by
      rw [hi] at hgT ⊢; simp
    have h2 := hle _ h1
    rw [hf] at h2
    simp only [decide_eq_true_eq] at h2
    have : (Rp ∪ {i}).card ≤ Rp.card + 1 := (card_union_le _ _).trans (by simp)
    omega
  · have h1 := hle _ (hanti Rp (Rp ∪ T) subset_union_left hgT)
    rw [hf] at h1
    simp only [decide_eq_true_eq] at h1
    omega

theorem countA {S : Sys m} (hS : S.Ok) {Rp : Finset (Fin m)} {w : ℕ}
    (hH : S.Hit Rp w) (hw : 1 ≤ w) (ι0 : ℕ) (f : Finset (Fin m) → Bool)
    (hout : ∀ z, S.V ι0 z = f z) (hD : S.D ι0 ≤ 3)
    (hor : ∀ j < S.len, ι0 = S.B + j → S.op j = .or)
    {t τ : ℕ} (hτ : 2 ≤ τ) (hRp : Rp.card + τ = t) (hf : ∀ z, f z = decide (t ≤ z.card)) :
    (powersetCard τ (univ \ Rp)).card ≤ S.len * w ^ τ := by
  classical
  set U := univ \ Rp with hU
  have key : powersetCard τ U ⊆ (range S.len).biUnion (fun j => (powersetCard τ U).filter
      (fun T => S.V (S.B + j) (Rp ∪ T) = true ∧ GoodAt Rp U w (S.V (S.B + j)) ∧
        ∀ z', S.V (S.B + j) z' = true → f z' = true)) := by
    intro T hT
    have hT' := mem_powersetCard.1 hT
    have hdis : Disjoint Rp T := by
      rw [disjoint_left]; intro a ha haT; have := hT'.1 haT; simp [hU] at this; exact this ha
    have hfT : f (Rp ∪ T) = true := by
      rw [hf, card_union_of_disjoint hdis, hT'.2]; simp; omega
    obtain ⟨g, hgz, hgf, hcase⟩ := cover hS (U := U) hH hw ι0 f hout hD hor _ hfT
    rcases hcase with hl | ⟨j, hj, rfl, hgood⟩
    · exact (lit_piece_false hl hgf hf hτ hRp hgz).elim
    · simp only [mem_biUnion, mem_range, mem_filter]
      exact ⟨j, hj, hT, hgz, hgood, hgf⟩
  calc (powersetCard τ U).card ≤ _ := card_le_card key
    _ ≤ ∑ j ∈ range S.len, ((powersetCard τ U).filter
      (fun T => S.V (S.B + j) (Rp ∪ T) = true ∧ GoodAt Rp U w (S.V (S.B + j)) ∧
        ∀ z', S.V (S.B + j) z' = true → f z' = true)).card := card_biUnion_le
    _ ≤ ∑ j ∈ range S.len, w ^ τ := by
      apply sum_le_sum
      intro j _
      by_cases hc : GoodAt Rp U w (S.V (S.B + j)) ∧ ∀ z', S.V (S.B + j) z' = true → f z' = true
      · refine le_trans (card_le_card ?_) (count hc.1 (τ := τ) ?_)
        · intro T hT
          simp only [mem_filter] at hT ⊢
          exact ⟨hT.1, hT.2.1⟩
        · intro y _ hy
          by_contra hc2
          have h3 := hc.2 _ (by simpa using hc2)
          rw [hf] at h3
          simp only [decide_eq_true_eq] at h3
          have := card_union_le Rp y
          omega
      · have : ((powersetCard τ U).filter
          (fun T => S.V (S.B + j) (Rp ∪ T) = true ∧ GoodAt Rp U w (S.V (S.B + j)) ∧
            ∀ z', S.V (S.B + j) z' = true → f z' = true)) = ∅ := by
          apply filter_false_of_mem
          intro T _ h
          exact hc ⟨h.2.1, h.2.2⟩
        rw [this]; simp
    _ = S.len * w ^ τ := by rw [sum_const, card_range, smul_eq_mul]

end Sys

section Greedy
variable {m : ℕ}

theorem double_count (F : Finset (Finset (Fin m))) :
    ∑ i : Fin m, (F.filter (fun A => i ∈ A)).card = ∑ A ∈ F, A.card := by
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  rw [sum_boole]
  simp

theorem greedy (w : ℕ) (hm : 0 < m) (hw : w ≤ m) : ∀ (r : ℕ) (F : Finset (Finset (Fin m))),
    (∀ A ∈ F, w < A.card) → (F.card : ℝ) * (1 - (w : ℝ) / m) ^ r < 1 →
    ∃ R : Finset (Fin m), R.card ≤ r ∧ ∀ A ∈ F, ∃ i ∈ R, i ∈ A := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h0 : (0 : ℝ) ≤ 1 - (w : ℝ) / m := by
    rw [sub_nonneg, div_le_one hm']; exact_mod_cast hw
  intro r
  induction r with
  | zero =>
    intro F _ hF
    simp only [pow_zero, mul_one] at hF
    have : F.card = 0 := by
      have : F.card < 1 := by exact_mod_cast hF
      omega
    rw [card_eq_zero] at this
    exact ⟨∅, by simp, by simp [this]⟩
  | succ r ih =>
    intro F hF hc
    by_cases hFe : F = ∅
    · exact ⟨∅, by simp, by simp [hFe]⟩
    have hsum : w * F.card ≤ ∑ i : Fin m, (F.filter (fun A => i ∈ A)).card := by
      rw [double_count]
      calc w * F.card = ∑ A ∈ F, w := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ A ∈ F, A.card := sum_le_sum (fun A hA => (hF A hA).le)
    have hex : ∃ i : Fin m, w * F.card ≤ m * (F.filter (fun A => i ∈ A)).card := by
      by_contra hcon
      push Not at hcon
      have h1 : ∑ i : Fin m, m * (F.filter (fun A => i ∈ A)).card <
          ∑ i : Fin m, w * F.card :=
        sum_lt_sum_of_nonempty (univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) (fun i _ => hcon i)
      rw [← mul_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
      have h2 := Nat.mul_le_mul_left m hsum
      omega
    obtain ⟨i, hi⟩ := hex
    set F' := F.filter (fun A => i ∉ A) with hF'
    have hcard : (F'.card : ℝ) ≤ F.card * (1 - (w : ℝ) / m) := by
      have h1 := card_filter_add_card_filter_not (s := F) (fun A => i ∈ A)
      have h2 : ((F.filter (fun A => i ∈ A)).card : ℝ) + F'.card = F.card := by
        exact_mod_cast h1
      have h3 : (w : ℝ) * F.card ≤ m * (F.filter (fun A => i ∈ A)).card := by exact_mod_cast hi
      have h4 : (F.card : ℝ) * ((w : ℝ) / m) ≤ (F.filter (fun A => i ∈ A)).card := by
        rw [mul_div_assoc', div_le_iff₀ hm']; linarith
      nlinarith
    obtain ⟨R, hR, hRF⟩ := ih F' (fun A hA => hF A (mem_filter.1 hA).1) (by
      calc (F'.card : ℝ) * (1 - (w : ℝ) / m) ^ r
          ≤ F.card * (1 - (w : ℝ) / m) * (1 - (w : ℝ) / m) ^ r :=
            mul_le_mul_of_nonneg_right hcard (pow_nonneg h0 r)
        _ = F.card * (1 - (w : ℝ) / m) ^ (r + 1) := by ring
        _ < 1 := hc)
    refine ⟨insert i R, (card_insert_le _ _).trans (by omega), ?_⟩
    intro A hA
    by_cases hiA : i ∈ A
    · exact ⟨i, mem_insert_self _ _, hiA⟩
    · obtain ⟨j, hj, hjA⟩ := hRF A (mem_filter.2 ⟨hA, hiA⟩)
      exact ⟨j, mem_insert_of_mem hj, hjA⟩

theorem thmA {S : Sys m} (hS : S.Ok) (ι0 : ℕ) (f : Finset (Fin m) → Bool)
    (hout : ∀ z, S.V ι0 z = f z) (hD : S.D ι0 ≤ 3)
    (hor : ∀ j < S.len, ι0 = S.B + j → S.op j = .or)
    {t : ℕ} (htm : t ≤ m) (hf : ∀ z, f z = decide (t ≤ z.card)) (hm : 0 < m) :
    ∀ w τ r : ℕ, 1 ≤ w → w ≤ m → 2 ≤ τ → r + τ ≤ t →
      (S.len : ℝ) * (1 - (w : ℝ) / m) ^ r < 1 → (m - t + τ).choose τ ≤ S.len * w ^ τ := by
  classical
  intro w τ r hw hwm hτ hr hlen
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h0 : (0 : ℝ) ≤ 1 - (w : ℝ) / m := by
    rw [sub_nonneg, div_le_one hm']; exact_mod_cast hwm
  set F := ((range S.len).filter
    (fun j => S.D (S.B + j) = 1 ∧ S.op j = .or ∧ w < (S.Pv j).card)).image S.Pv with hFdef
  have hFc : F.card ≤ S.len := card_image_le.trans ((card_filter_le _ _).trans (by simp))
  obtain ⟨R, hR, hRF⟩ := greedy w hm hwm r F (by
      intro A hA
      simp only [hFdef, mem_image, mem_filter, mem_range] at hA
      obtain ⟨j, ⟨_, _, _, h⟩, rfl⟩ := hA
      exact h)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hFc) (pow_nonneg h0 r)) hlen)
  obtain ⟨Rp, hRRp, _, hRpc⟩ := exists_subsuperset_card_eq (subset_univ R) (n := t - τ)
    (by omega) (by simp; omega)
  have hH : S.Hit Rp w := by
    intro j hj hD1 hop
    by_cases hc : (S.Pv j).card ≤ w
    · left; exact hc
    · right
      have : S.Pv j ∈ F := mem_image.2 ⟨j, by simp only [mem_filter, mem_range]; exact ⟨hj, hD1, hop, by omega⟩, rfl⟩
      obtain ⟨i, hi, hiA⟩ := hRF _ this
      exact ⟨i, hRRp hi, hiA⟩
  have := countA hS hH hw ι0 f hout hD hor hτ (t := t) (by omega) hf
  rw [card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    hRpc] at this
  have e : m - (t - τ) = m - t + τ := by omega
  rw [e] at this
  exact this

end Greedy

section Dual
variable {m : ℕ}

def swapOp : GateOp → GateOp
  | .and => .or
  | _ => .and

def Sys.dual (S : Sys m) : Sys m :=
  { S with op := fun j => swapOp (S.op j),
           V := fun ι z => !(S.V ι zᶜ), κ := !S.κ }

theorem not_all_map {α : Type} (l : List α) (g : α → Bool) :
    (!(GateOp.and.eval (l.map g))) = GateOp.or.eval (l.map (fun a => !g a)) := by
  simp only [GateOp.eval]
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.all_cons, List.any_cons, Bool.not_and, ← ih, id]

theorem not_any_map {α : Type} (l : List α) (g : α → Bool) :
    (!(GateOp.or.eval (l.map g))) = GateOp.and.eval (l.map (fun a => !g a)) := by
  simp only [GateOp.eval]
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.all_cons, List.any_cons, Bool.not_or, ← ih, id]

theorem dual_lit {g : Finset (Fin m) → Bool} (h : LitF g) : LitF (fun z => !(g zᶜ)) := by
  rcases h with ⟨i, hi⟩ | hanti
  · left; exact ⟨i, fun z => by show (!(g zᶜ)) = _; rw [hi]; simp⟩
  · right
    intro a b hab hb
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hb ⊢
    by_contra hc
    have := hanti bᶜ aᶜ (compl_subset_compl.2 hab) (by simpa using hc)
    rw [hb] at this; cases this

theorem dual_ok {S : Sys m} (hS : S.Ok) : S.dual.Ok := by
  refine ⟨fun ι h => ⟨dual_lit (hS.1 ι h).1, (hS.1 ι h).2⟩, ?_⟩
  intro j hj
  obtain ⟨hop, hV, hD⟩ := hS.2 j hj
  refine ⟨?_, ?_, hD⟩
  · rcases hop with h | h <;> simp [Sys.dual, swapOp, h]
  · intro z
    have hch : ∀ i, S.dual.ch j i z = !(S.ch j i zᶜ) := by
      intro i; simp only [Sys.ch, Sys.dual]; split_ifs with hh <;> simp [hh]
    simp only [hch]
    show (!(S.V (S.B + j) zᶜ)) = _
    rw [hV]
    rcases hop with h | h
    · simp only [Sys.dual, swapOp, h]
      rw [not_all_map]
    · simp only [Sys.dual, swapOp, h]
      rw [not_any_map]

end Dual

section Arith

theorem choose_lb (q τ w : ℕ) (h : 2 * w * τ ≤ q) : (2 * w) ^ τ ≤ (q + τ).choose τ := by
  have h1 : (2 * w * τ) ^ τ ≤ (q + 1) ^ τ := Nat.pow_le_pow_left (by omega) τ
  have h2 : (q + 1) ^ τ ≤ (q + τ).descFactorial τ := by
    have := Nat.pow_sub_le_descFactorial (q + τ) τ
    have e : q + τ + 1 - τ = q + 1 := by omega
    rw [e] at this; exact this
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h2
  have h3 : τ.factorial * (q + τ).choose τ ≤ τ ^ τ * (q + τ).choose τ :=
    Nat.mul_le_mul_right _ (Nat.factorial_le_pow τ)
  rw [mul_pow] at h1
  have hp : 0 < τ ^ τ := by
    rcases Nat.eq_zero_or_pos τ with h0 | h0
    · subst h0; simp
    · exact Nat.pow_pos h0
  have : (2 * w) ^ τ * τ ^ τ ≤ (q + τ).choose τ * τ ^ τ := by
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ ≤ _ := h3
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right this hp

theorem fa (m n t q s : ℕ) (hmn : m ≤ n) (hm : 0 < m) (htq : t + q = m) (hq4 : m ≤ 4 * q)
    (hs : 2 ≤ s)
    (hA : ∀ w τ r : ℕ, 1 ≤ w → w ≤ m → 2 ≤ τ → r + τ ≤ t →
      (s : ℝ) * (1 - (w : ℝ) / m) ^ r < 1 → (q + τ).choose τ ≤ s * w ^ τ) :
    (2 : ℝ) ^ (((min t q : ℕ) : ℝ) / (16 * Real.sqrt n)) ≤ s := by
  set a := min t q with ha
  have hat : a ≤ t := min_le_left _ _
  have haq : a ≤ q := min_le_right _ _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hsq : (1 : ℝ) ≤ Real.sqrt n := by rw [Real.one_le_sqrt]; exact hn1
  have hsq2 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by linarith)
  set lam : ℝ := (a : ℝ) / (16 * Real.sqrt n) with hlam
  by_contra hlt
  push Not at hlt
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hl1 : 1 < lam := by
    have : (2 : ℝ) ^ (1 : ℝ) < 2 ^ lam := by rw [Real.rpow_one]; linarith
    exact (Real.rpow_lt_rpow_left_iff (by norm_num)).1 this
  have hapos : (0 : ℝ) ≤ a := by positivity
  have hlam_le : lam ≤ a / 16 := by
    rw [hlam, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have ha16 : (16 : ℝ) < a := by linarith

  set τ := ⌈lam⌉₊ with hτdef
  have hτ1 : lam ≤ τ := Nat.le_ceil lam
  have hτ2 : (τ : ℝ) < lam + 1 := Nat.ceil_lt_add_one (by linarith)
  have hτ2' : (τ : ℝ) ≤ 2 * lam := by linarith
  have hτge : 2 ≤ τ := by
    have : (1 : ℝ) < τ := by linarith
    exact_mod_cast this
  have hsτ : s < 2 ^ τ := by
    have : (s : ℝ) < 2 ^ (τ : ℝ) :=
      lt_of_lt_of_le hlt (Real.rpow_le_rpow_of_exponent_le (by norm_num) hτ1)
    rw [Real.rpow_natCast] at this
    exact_mod_cast this
  have h8τ : 8 * τ ≤ q := by
    have : (8 : ℝ) * τ ≤ q := by
      have : (q : ℝ) ≥ a := by exact_mod_cast haq
      linarith
    exact_mod_cast this

  set w := q / (2 * τ) with hwdef
  have hw1 : 2 * w * τ ≤ q := by
    have := Nat.div_mul_le_self q (2 * τ)
    rw [← hwdef] at this; linarith
  have hw2 : q < 2 * τ * (w + 1) := by
    have := Nat.lt_mul_div_succ q (show 0 < 2 * τ by omega)
    rw [← hwdef] at this; exact this
  have hw3 : q ≤ 4 * τ * w := by nlinarith
  have hwpos : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · rw [h0] at hw3; omega
    · exact h0
  have hwm : w ≤ m := by
    have : w ≤ q := by rw [hwdef]; exact Nat.div_le_self _ _
    omega

  have hspos : (0 : ℝ) < s := by linarith
  have hlogs : Real.log s < lam := by
    have h1 : Real.log s < Real.log (2 ^ lam) := Real.log_lt_log hspos hlt
    rw [Real.log_rpow (by norm_num)] at h1
    have h2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    nlinarith
  have hlog0 : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hwR : (0 : ℝ) < w := by exact_mod_cast hwpos
  set r := ⌊(m : ℝ) * Real.log s / w⌋₊ + 1 with hrdef
  have hr1 : (m : ℝ) * Real.log s / w < r := by
    rw [hrdef]; push_cast; exact Nat.lt_floor_add_one _
  have hr2 : (r : ℝ) ≤ (m : ℝ) * Real.log s / w + 1 := by
    rw [hrdef]; push_cast
    have := Nat.floor_le (show 0 ≤ (m : ℝ) * Real.log s / w by positivity)
    linarith

  have hprob : (s : ℝ) * (1 - (w : ℝ) / m) ^ r < 1 := by
    have h0 : (0 : ℝ) ≤ 1 - (w : ℝ) / m := by
      rw [sub_nonneg, div_le_one hmR]; exact_mod_cast hwm
    have h1 : 1 - (w : ℝ) / m ≤ Real.exp (-((w : ℝ) / m)) := by
      have := Real.add_one_le_exp (-((w : ℝ) / m)); linarith
    have h2 : (1 - (w : ℝ) / m) ^ r ≤ Real.exp (-((w : ℝ) / m)) ^ r := pow_le_pow_left₀ h0 h1 r
    rw [← Real.exp_nat_mul] at h2
    have h3 : (r : ℝ) * (-((w : ℝ) / m)) < -Real.log s := by
      have : Real.log s < r * ((w : ℝ) / m) := by
        rw [div_lt_iff₀ hwR] at hr1
        have : (m : ℝ) * Real.log s < r * w := hr1
        rw [mul_div_assoc', lt_div_iff₀ hmR]; linarith
      linarith
    have h4 : Real.exp ((r : ℝ) * (-((w : ℝ) / m))) < Real.exp (-Real.log s) :=
      Real.exp_lt_exp.2 h3
    rw [Real.exp_neg, Real.exp_log hspos] at h4
    calc (s : ℝ) * (1 - (w : ℝ) / m) ^ r ≤ s * Real.exp ((r : ℝ) * (-((w : ℝ) / m))) :=
          mul_le_mul_of_nonneg_left h2 hspos.le
      _ < s * (s : ℝ)⁻¹ := mul_lt_mul_of_pos_left h4 hspos
      _ = 1 := mul_inv_cancel₀ hspos.ne'
  have hrt : r + τ ≤ t := by
    have hmw : (m : ℝ) / w ≤ 16 * τ := by
      rw [div_le_iff₀ hwR]
      have h1 : (m : ℝ) ≤ 4 * q := by exact_mod_cast hq4
      have h2 : (q : ℝ) ≤ 4 * τ * w := by exact_mod_cast hw3
      linarith
    have hA1 : (m : ℝ) * Real.log s / w ≤ 16 * τ * lam := by
      rw [mul_comm, mul_div_assoc]
      calc Real.log s * ((m : ℝ) / w) ≤ lam * (16 * τ) :=
            mul_le_mul hlogs.le hmw (by positivity) (by linarith)
        _ = 16 * τ * lam := by ring
    have hlam2 : lam * lam ≤ a / 256 := by
      have han : (a : ℝ) ≤ n := by exact_mod_cast (show a ≤ n by omega)
      rw [hlam, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (16 * Real.sqrt n) * (16 * Real.sqrt n) = 256 * n := by nlinarith
      rw [this]
      nlinarith
    have : (r : ℝ) + τ ≤ t := by
      have htR : (a : ℝ) ≤ t := by exact_mod_cast hat
      have e1 : (r : ℝ) ≤ 16 * τ * lam + 1 := by linarith
      have e2 : (τ : ℝ) * lam ≤ 2 * lam * lam :=
        mul_le_mul_of_nonneg_right hτ2' (by linarith)
      linarith
    exact_mod_cast this
  have key := hA w τ r hwpos hwm hτge hrt hprob
  have h1 := choose_lb q τ w hw1
  have h2 : s * w ^ τ < 2 ^ τ * w ^ τ :=
    Nat.mul_lt_mul_of_pos_right hsτ (Nat.pow_pos hwpos)
  rw [← mul_pow] at h2
  omega

end Arith

section Circ

def gstp {α : Type} (d : α) (F : Gate → List α → α) (w : List α) (g : Gate) : List α :=
  w ++ [F g (g.inputs.map fun i => w.getD i d)]

theorem gfold_prefix {α : Type} (d : α) (F : Gate → List α → α) (gs : List Gate) (w : List α) :
    ∃ r, gs.foldl (gstp d F) w = w ++ r ∧ (gs.foldl (gstp d F) w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => exact ⟨[], by simp⟩
  | cons g gs ih =>
    obtain ⟨r, hr, hl⟩ := ih (gstp d F w g)
    refine ⟨[F g (g.inputs.map fun i => w.getD i d)] ++ r, ?_, ?_⟩
    · rw [List.foldl_cons, hr]; simp [gstp]
    · rw [List.foldl_cons, hl]; simp [gstp]; omega

theorem ggetD_lt {α : Type} (d : α) (w r : List α) (i : ℕ) (h : i < w.length) :
    (w ++ r).getD i d = w.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem gfold_gate {α : Type} (d : α) (F : Gate → List α → α) (gs : List Gate) (y : List α)
    (j : ℕ) (hj : j < gs.length) :
    (gs.foldl (gstp d F) y).getD (y.length + j) d =
      F gs[j] (gs[j].inputs.map fun i =>
        if i < y.length + j then (gs.foldl (gstp d F) y).getD i d else d) := by
  have hsplit : gs = gs.take j ++ (gs[j] :: gs.drop (j+1)) := by simp
  set w := (gs.take j).foldl (gstp d F) y with hw
  have hwl : w.length = y.length + j := by
    obtain ⟨_, _, hl⟩ := gfold_prefix d F (gs.take j) y
    rw [hw, hl]; simp; omega
  have key : gs.foldl (gstp d F) y = (gs[j] :: gs.drop (j+1)).foldl (gstp d F) w := by
    conv_lhs => rw [hsplit]
    rw [List.foldl_append]
  rw [key, List.foldl_cons]
  obtain ⟨r, hr, _⟩ := gfold_prefix d F (gs.drop (j+1)) (gstp d F w gs[j])
  rw [hr]
  simp only [gstp, List.append_assoc]
  rw [← hwl]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]
  simp only [Nat.sub_self, List.cons_append, List.getElem?_cons_zero, Option.getD_some]
  congr 1
  apply List.map_congr_left
  intro i _
  split_ifs with hi
  · rw [ggetD_lt _ _ _ _ hi]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

theorem gfold_low {α : Type} (d : α) (F : Gate → List α → α) (gs : List Gate) (y : List α)
    (i : ℕ) (hi : i < y.length) : (gs.foldl (gstp d F) y).getD i d = y.getD i d := by
  obtain ⟨r, hr, _⟩ := gfold_prefix d F gs y
  rw [hr, ggetD_lt _ _ _ _ hi]

theorem gfold_high {α : Type} (d : α) (F : Gate → List α → α) (gs : List Gate) (y : List α)
    (i : ℕ) (hi : y.length + gs.length ≤ i) : (gs.foldl (gstp d F) y).getD i d = d := by
  obtain ⟨_, _, hl⟩ := gfold_prefix d F gs y
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

theorem wires_g (C : Circuit) (y : List Bool) :
    C.wires y = C.gates.foldl (gstp false (fun g l => g.op.eval l)) y := rfl

theorem depths_g (C : Circuit) (N : ℕ) :
    C.depths N = C.gates.foldl (gstp 0 (fun _ l => l.foldr max 0 + 1)) (List.replicate N 0) := rfl

def inp (x : List Bool) : List Bool := x ++ x.map (fun b => !b)

theorem inp_length (x : List Bool) : (inp x).length = 2 * x.length := by
  simp [inp]; omega

theorem inp_getD (x : List Bool) (i : ℕ) (hi : i < 2 * x.length) :
    (inp x).getD i false = if i < x.length then x.getD i false else !(x.getD (i - x.length) false) := by
  unfold inp
  split_ifs with h
  · rw [ggetD_lt _ _ _ _ h]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    rw [List.getElem?_map]
    rw [List.getD_eq_getElem?_getD]
    rcases h2 : x[i - x.length]? with _ | b
    · have : ¬ (i - x.length < x.length) := by
        intro hc; rw [List.getElem?_eq_getElem hc] at h2; cases h2
      omega
    · simp

def gOp (C : Circuit) (j : ℕ) : GateOp := (C.gates[j]?.map Gate.op).getD .and
def gIns (C : Circuit) (j : ℕ) : List ℕ := (C.gates[j]?.map Gate.inputs).getD []

def sysOf {m : ℕ} (C : Circuit) (N : ℕ) (X : Finset (Fin m) → List Bool) : Sys m where
  B := 2 * N
  len := C.gates.length
  op := gOp C
  ins := gIns C
  V := fun ι z => (C.wires (inp (X z))).getD ι false
  D := fun ι => (C.depths (2 * N)).getD ι 0
  κ := false

theorem sysOf_ok {m : ℕ} (C : Circuit) (N : ℕ) (X : Finset (Fin m) → List Bool)
    (hX : ∀ z, (X z).length = N)
    (hops : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or)
    (hbit : ∀ e < N, (∃ i, ∀ z, (X z).getD e false = decide (i ∈ z)) ∨
      (∃ b, ∀ z, (X z).getD e false = b)) :
    (sysOf C N X).Ok := by
  constructor
  · intro ι hι
    simp only [sysOf] at hι ⊢
    by_cases hlow : ι < 2 * N
    · constructor
      · have hv : ∀ z, (C.wires (inp (X z))).getD ι false =
            if ι < N then (X z).getD ι false else !((X z).getD (ι - N) false) := by
          intro z
          rw [wires_g, gfold_low _ _ _ _ _ (by rw [inp_length, hX]; exact hlow),
            inp_getD _ _ (by rw [hX]; exact hlow), hX]
        by_cases h1 : ι < N
        · rcases hbit ι h1 with ⟨i, hi⟩ | ⟨b, hb⟩
          · left; exact ⟨i, fun z => by simp only [hv, ite_cond_eq_true _ _ (eq_true h1), hi]⟩
          · right; intro a c _ hc; simp only [hv, ite_cond_eq_true _ _ (eq_true h1), hb] at hc ⊢; exact hc
        · rcases hbit (ι - N) (by omega) with ⟨i, hi⟩ | ⟨b, hb⟩
          · right
            intro a c hac hc
            simp only [hv, ite_cond_eq_false _ _ (eq_false h1), hi] at hc ⊢
            simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at hc ⊢
            exact fun h => hc (hac h)
          · right; intro a c _ hc; simp only [hv, ite_cond_eq_false _ _ (eq_false h1), hb] at hc ⊢; exact hc
      · rw [depths_g, gfold_low _ _ _ _ _ (by simp; exact hlow)]
        simp [List.getD_eq_getElem?_getD, hlow]
    · have hhigh : 2 * N + C.gates.length ≤ ι := by omega
      constructor
      · right; intro a c _ hc
        beta_reduce at hc
        rw [wires_g, gfold_high _ _ _ _ _ (by rw [inp_length, hX]; exact hhigh)] at hc
        cases hc
      · rw [depths_g, gfold_high _ _ _ _ _ (by simp; exact hhigh)]
  · intro j hj
    simp only [sysOf] at hj
    have hop : gOp C j = C.gates[j].op := by simp [gOp, hj]
    have hin : gIns C j = C.gates[j].inputs := by simp [gIns, hj]
    refine ⟨?_, ?_, ?_⟩
    · simp only [sysOf, hop]; exact hops _ (List.getElem_mem hj)
    · intro z
      simp only [sysOf, Sys.ch, hop, hin]
      have := gfold_gate false (fun g l => g.op.eval l) C.gates (inp (X z)) j hj
      rw [inp_length, hX] at this
      rw [wires_g]; exact this
    · simp only [sysOf, Sys.cd, hin]
      have := gfold_gate 0 (fun _ l => l.foldr max 0 + 1) C.gates (List.replicate (2 * N) 0) j hj
      rw [List.length_replicate] at this
      rw [depths_g]; exact this

end Circ

theorem tri_succ (j : ℕ) : (j + 1) * (j + 1 - 1) / 2 = j * (j - 1) / 2 + j := by
  rw [← Nat.choose_two_right, ← Nat.choose_two_right]
  have := Nat.choose_succ_succ j 1
  simp at this
  omega

theorem tri_mono {j j' : ℕ} (h : j ≤ j') : j * (j - 1) / 2 ≤ j' * (j' - 1) / 2 := by
  rw [← Nat.choose_two_right, ← Nat.choose_two_right]
  exact Nat.choose_le_choose 2 h

theorem idx_inj {i j i' j' : ℕ} (h1 : i < j) (h2 : i' < j')
    (h : j * (j - 1) / 2 + i = j' * (j' - 1) / 2 + i') : i = i' ∧ j = j' := by
  rcases lt_trichotomy j j' with hj | hj | hj
  · exfalso
    have := tri_succ j
    have := tri_mono (show j + 1 ≤ j' by omega)
    omega
  · subst hj; omega
  · exfalso
    have := tri_succ j'
    have := tri_mono (show j' + 1 ≤ j by omega)
    omega

theorem idx_lt {i j n : ℕ} (h1 : i < j) (h2 : j < n) :
    j * (j - 1) / 2 + i < n.choose 2 := by
  rw [Nat.choose_two_right]
  have := tri_succ j
  have := tri_mono (show j + 1 ≤ n by omega)
  omega

section Graph

open Classical in
noncomputable def xl (n : ℕ) (E : ℕ → ℕ → Bool) : List Bool :=
  (List.range (n.choose 2)).map
    (fun e => decide (∃ b < n, ∃ a < b, b * (b - 1) / 2 + a = e ∧ E a b = true))

theorem xl_length (n : ℕ) (E : ℕ → ℕ → Bool) : (xl n E).length = n.choose 2 := by simp [xl]

theorem xl_getD (n : ℕ) (E : ℕ → ℕ → Bool) {a b : ℕ} (hab : a < b) (hb : b < n) :
    (xl n E).getD (b * (b - 1) / 2 + a) false = E a b := by
  have hlt := idx_lt hab hb
  rw [List.getD_eq_getElem?_getD, xl, List.getElem?_map, List.getElem?_range hlt]
  simp only [Option.map_some, Option.getD_some]
  by_cases h : E a b = true
  · rw [h]; simp only [decide_eq_true_eq]; exact ⟨b, hb, a, hab, rfl, h⟩
  · simp only [Bool.not_eq_true] at h
    rw [h]; simp only [decide_eq_false_iff_not]
    rintro ⟨b', _, a', ha', he, hE⟩
    obtain ⟨rfl, rfl⟩ := idx_inj ha' hab he
    rw [h] at hE; cases hE

theorem xl_cases (n e : ℕ) :
    (∃ a b, a < b ∧ b < n ∧ ∀ E, (xl n E).getD e false = E a b) ∨
      (∀ E, (xl n E).getD e false = false) := by
  by_cases h : ∃ b < n, ∃ a < b, b * (b - 1) / 2 + a = e
  · obtain ⟨b, hb, a, hab, rfl⟩ := h
    left; exact ⟨a, b, hab, hb, fun E => xl_getD n E hab hb⟩
  · right
    intro E
    rw [List.getD_eq_getElem?_getD, xl, List.getElem?_map]
    by_cases he : e < n.choose 2
    · rw [List.getElem?_range he]
      simp only [Option.map_some, Option.getD_some, decide_eq_false_iff_not]
      rintro ⟨b, hb, a, hab, hae, _⟩
      exact h ⟨b, hb, a, hab, hae⟩
    · rw [List.getElem?_eq_none (by simp; omega)]
      rfl

theorem spec_iff (n k : ℕ) (E : ℕ → ℕ → Bool) :
    (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        (xl n E).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ↔
      (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        E i j = true) := by
  constructor <;> rintro ⟨S, hS, h⟩ <;> refine ⟨S, hS, fun i hi j hj hij => ?_⟩
  · rw [← xl_getD n E hij j.2]; exact h i hi j hj hij
  · rw [xl_getD n E hij j.2]; exact h i hi j hj hij

theorem clique_sub {n : ℕ} (E : ℕ → ℕ → Bool) (P : ℕ → Prop)
    (hE : ∀ a b, a < b → E a b = true → P a ∧ P b) (S : Finset (Fin n)) (hk : 2 ≤ S.card)
    (hS : ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → E i j = true) : ∀ v ∈ S, P v := by
  intro v hv
  obtain ⟨w, hw, hwv⟩ := exists_mem_ne (by omega : 1 < S.card) v
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hwv) with h | h
  · exact (hE _ _ h (hS w hw v hv h)).2
  · exact (hE _ _ h (hS v hv w hw h)).1

theorem card_pull {n : ℕ} (W : Finset ℕ) (hW : ∀ x ∈ W, x < n) :
    (univ.filter (fun v : Fin n => (v : ℕ) ∈ W)).card = W.card := by
  have : (univ.filter (fun v : Fin n => (v : ℕ) ∈ W)).map Fin.valEmbedding = W := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hx; exact ⟨⟨x, hW x hx⟩, hx, rfl⟩
  rw [← card_map Fin.valEmbedding, this]

def EV (Vs : Finset ℕ) (a b : ℕ) : Bool := decide (a ∈ Vs ∧ b ∈ Vs)

theorem gv_le {n k : ℕ} (hk : 2 ≤ k) (Vs : Finset ℕ)
    (h : ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        EV Vs i j = true) : k ≤ Vs.card := by
  obtain ⟨S, hS, hcl⟩ := h
  have hsub := clique_sub (EV Vs) (· ∈ Vs) (fun a b _ h => by simpa [EV] using h) S (by omega) hcl
  rw [← hS, ← card_map Fin.valEmbedding]
  apply card_le_card
  intro x hx
  simp only [mem_map, Fin.valEmbedding_apply] at hx
  obtain ⟨a, ha, rfl⟩ := hx
  exact hsub a ha

theorem gv_ex {n k : ℕ} (Vs : Finset ℕ) (hVs : ∀ x ∈ Vs, x < n) (hk : k ≤ Vs.card) :
    ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        EV Vs i j = true := by
  obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq (s := univ.filter (fun v : Fin n => (v : ℕ) ∈ Vs))
    (n := k) (by rw [card_pull Vs hVs]; exact hk)
  refine ⟨S, hSc, fun i hi j hj _ => ?_⟩
  have h1 := hS hi; have h2 := hS hj
  simp only [mem_filter, mem_univ, true_and] at h1 h2
  simp [EV, h1, h2]

def LitV (h : Finset ℕ → Bool) : Prop :=
  (∃ a b, ∀ Vs, h Vs = decide (a ∈ Vs ∧ b ∈ Vs)) ∨
    (∀ V1 V2 : Finset ℕ, V1 ⊆ V2 → h V2 = true → h V1 = true)

theorem litv_inter {h : Finset ℕ → Bool} (hl : LitV h) {V1 V2 : Finset ℕ}
    (h1 : h V1 = true) (h2 : h V2 = true) : h (V1 ∩ V2) = true := by
  rcases hl with ⟨a, b, hab⟩ | hanti
  · rw [hab] at h1 h2 ⊢; simp only [decide_eq_true_eq, mem_inter] at h1 h2 ⊢
    exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
  · exact hanti _ _ inter_subset_left h1

theorem litv_small {h : Finset ℕ → Bool} (hl : LitV h) {V : Finset ℕ} (hV : h V = true) :
    ∃ V' : Finset ℕ, V'.card ≤ 2 ∧ h V' = true := by
  rcases hl with ⟨a, b, hab⟩ | hanti
  · refine ⟨{a, b}, (card_insert_le _ _).trans (by simp), ?_⟩
    rw [hab]; simp
  · exact ⟨∅, by simp, hanti _ _ (empty_subset _) hV⟩

theorem small (n k : ℕ) (C : Circuit) (hk : 3 ≤ k) (hkn : k < n)
    (hops : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or)
    (hspec : ∀ x : List Bool, x.length = n.choose 2 →
      (C.eval (x ++ x.map (fun b => !b)) = true ↔
        ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) :
    2 ≤ C.size := by
  by_contra hlt
  have hlen : C.gates.length ≤ 1 := by unfold Circuit.size at hlt; omega
  set N := n.choose 2 with hN
  let W : ℕ → Finset ℕ → Bool := fun ι Vs => (C.wires (inp (xl n (EV Vs)))).getD ι false
  let g : Finset ℕ → Bool := W C.output
  have hgspec : ∀ Vs, g Vs = true ↔ ∃ S : Finset (Fin n), S.card = k ∧
      ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → EV Vs i j = true := by
    intro Vs
    rw [← spec_iff]
    exact hspec _ (xl_length n _)
  have hg1 : g (range k) = true :=
    (hgspec _).2 (gv_ex _ (fun x hx => by simp at hx; omega) (by simp))
  have hg2 : g (Icc 1 k) = true :=
    (hgspec _).2 (gv_ex _ (fun x hx => by simp at hx; omega) (by simp))
  have hg3 : g (Ico 1 k) = false := by
    by_contra hc
    have := gv_le (by omega) _ ((hgspec _).1 (by simpa using hc))
    simp at this; omega
  have hg4 : ∀ V' : Finset ℕ, V'.card ≤ 2 → g V' = false := by
    intro V' hV'
    by_contra hc
    have := gv_le (by omega) _ ((hgspec _).1 (by simpa using hc))
    omega
  have hinter : range k ∩ Icc 1 k = Ico 1 k := by
    ext x; simp only [mem_inter, mem_range, mem_Icc, mem_Ico]; omega

  have hlit : ∀ ι, ¬ (2 * N ≤ ι ∧ ι < 2 * N + C.gates.length) → LitV (W ι) := by
    intro ι hι
    by_cases hlow : ι < 2 * N
    · have hv : ∀ Vs, W ι Vs = if ι < N then (xl n (EV Vs)).getD ι false
          else !((xl n (EV Vs)).getD (ι - N) false) := by
        intro Vs
        simp only [W]
        rw [wires_g, gfold_low _ _ _ _ _ (by rw [inp_length, xl_length]; exact hlow),
          inp_getD _ _ (by rw [xl_length]; exact hlow), xl_length]
      by_cases h1 : ι < N
      · rcases xl_cases n ι with ⟨a, b, _, _, hE⟩ | hE
        · left; exact ⟨a, b, fun Vs => by rw [hv, if_pos h1, hE]; rfl⟩
        · right; intro V1 V2 _ h; rw [hv, if_pos h1, hE] at h; cases h
      · rcases xl_cases n (ι - N) with ⟨a, b, _, _, hE⟩ | hE
        · right; intro V1 V2 hV h
          rw [hv, if_neg h1, hE] at h ⊢
          simp only [EV, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at h ⊢
          exact fun h' => h ⟨hV h'.1, hV h'.2⟩
        · right; intro V1 V2 _ _; rw [hv, if_neg h1, hE]; rfl
    · right; intro V1 V2 _ h
      have : W ι V2 = false := by
        simp only [W]
        rw [wires_g, gfold_high _ _ _ _ _ (by rw [inp_length, xl_length]; omega)]
      rw [this] at h; cases h
  by_cases hgate : 2 * N ≤ C.output ∧ C.output < 2 * N + C.gates.length
  · have hj : C.output = 2 * N + 0 ∧ 0 < C.gates.length := by omega
    have hval : ∀ Vs, g Vs = C.gates[0].op.eval (C.gates[0].inputs.map fun i =>
        if i < 2 * N + 0 then W i Vs else false) := by
      intro Vs
      simp only [g, W]
      rw [hj.1]
      have := gfold_gate false (fun g l => g.op.eval l) C.gates (inp (xl n (EV Vs))) 0 hj.2
      rw [inp_length, xl_length] at this
      rw [wires_g]; exact this
    have hch : ∀ i, LitV (fun Vs => if i < 2 * N + 0 then W i Vs else false) := by
      intro i
      by_cases hi : i < 2 * N + 0
      · simp only [hi, if_true]; exact hlit i (by omega)
      · simp only [hi, if_false]; right; intro _ _ _ h; exact h
    rcases hops _ (List.getElem_mem hj.2) with hop | hop
    · have hall : ∀ Vs, g Vs = true ↔ ∀ i ∈ C.gates[0].inputs,
          (if i < 2 * N + 0 then W i Vs else false) = true := by
        intro Vs; rw [hval, hop]; exact eval_and_map _ _
      have : g (Ico 1 k) = true := by
        rw [← hinter, hall]
        intro i hi
        exact litv_inter (hch i) ((hall _).1 hg1 i hi) ((hall _).1 hg2 i hi)
      rw [hg3] at this; cases this
    · have hany : ∀ Vs, g Vs = true ↔ ∃ i ∈ C.gates[0].inputs,
          (if i < 2 * N + 0 then W i Vs else false) = true := by
        intro Vs; rw [hval, hop]; exact eval_or_map _ _
      obtain ⟨i, hi, hti⟩ := (hany _).1 hg1
      obtain ⟨V', hV', hV't⟩ := litv_small (hch i) hti
      have : g V' = true := (hany _).2 ⟨i, hi, hV't⟩
      rw [hg4 V' hV'] at this; cases this
  · have := litv_inter (hlit _ hgate) hg1 hg2
    rw [hinter] at this
    change g (Ico 1 k) = true at this
    rw [hg3] at this; cases this

end Graph

section Pair

def EP (m u : ℕ) (z : Finset (Fin m)) (a b : ℕ) : Bool :=
  decide (b < 2 * m + u ∧ (b < 2 * m → a / 2 = b / 2 → ∃ i ∈ z, (i : ℕ) = b / 2))

theorem ep_bit (n m u : ℕ) : ∀ e < n.choose 2,
    (∃ i : Fin m, ∀ z, (xl n (EP m u z)).getD e false = decide (i ∈ z)) ∨
      (∃ b, ∀ z, (xl n (EP m u z)).getD e false = b) := by
  intro e _
  rcases xl_cases n e with ⟨a, b, _, _, hE⟩ | hE
  · by_cases hc : b < 2 * m ∧ a / 2 = b / 2
    · left
      refine ⟨⟨b / 2, by omega⟩, fun z => ?_⟩
      rw [hE, EP, decide_eq_decide]
      constructor
      · rintro ⟨_, h⟩
        obtain ⟨i, hi, he⟩ := h hc.1 hc.2
        have : i = ⟨b / 2, by omega⟩ := Fin.ext he
        rw [← this]; exact hi
      · intro h; exact ⟨by omega, fun _ _ => ⟨_, h, rfl⟩⟩
    · right
      refine ⟨decide (b < 2 * m + u), fun z => ?_⟩
      rw [hE, EP, decide_eq_decide]
      exact ⟨fun h => h.1, fun h => ⟨h, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩⟩
  · right; exact ⟨false, fun z => hE _⟩

theorem pair_iff (n m u k : ℕ) (hV : 2 * m + u ≤ n) (hk : 2 ≤ k) (z : Finset (Fin m)) :
    (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        EP m u z i j = true) ↔ k ≤ m + u + z.card := by
  classical
  set Xo : Finset ℕ := (univ.filter (fun i : Fin m => i ∉ z)).image (fun i : Fin m => 2 * (i : ℕ) + 1)
    with hXo
  set W : Finset ℕ := range (2 * m + u) \ Xo with hW
  have hzm : z.card ≤ m := by simpa using card_le_univ z
  have hXc : Xo.card = m - z.card := by
    rw [hXo, card_image_of_injective _ (fun a b h => Fin.ext (by simp at h; omega))]
    have : univ.filter (fun i : Fin m => i ∉ z) = zᶜ := by ext; simp
    rw [this, card_compl, Fintype.card_fin]
  have hXsub : Xo ⊆ range (2 * m + u) := by
    intro x hx
    simp only [hXo, mem_image, mem_filter, mem_univ, true_and] at hx
    obtain ⟨i, _, rfl⟩ := hx
    simp; omega
  have hWc : W.card = m + u + z.card := by
    rw [hW, card_sdiff_of_subset hXsub, card_range, hXc]; omega
  have hmemXo : ∀ x, x ∈ Xo ↔ x < 2 * m ∧ x % 2 = 1 ∧ ¬ ∃ i ∈ z, (i : ℕ) = x / 2 := by
    intro x
    simp only [hXo, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨by omega, by omega, ?_⟩
      rintro ⟨i', hi', he⟩
      have : i' = i := Fin.ext (by omega)
      rw [this] at hi'; exact hi hi'
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨x / 2, by omega⟩, fun hc => h3 ⟨_, hc, rfl⟩, by simp; omega⟩
  rw [← hWc]
  constructor
  · rintro ⟨S, hS, hcl⟩
    have hall := clique_sub (EP m u z) (· < 2 * m + u)
      (fun a b hab h => by simp only [EP, decide_eq_true_eq] at h; exact ⟨by omega, h.1⟩)
      S (by omega) hcl
    let π : ℕ → ℕ := fun v => if v < 2 * m ∧ v % 2 = 1 ∧ ¬ ∃ i ∈ z, (i : ℕ) = v / 2
      then v - 1 else v
    have hinj : Set.InjOn (fun v : Fin n => π v) S := by
      intro a ha b hb hab
      simp only [π] at hab
      by_contra hne
      have hne' : (a : ℕ) ≠ b := fun h => hne (Fin.ext h)
      have edge : ∀ x ∈ S, ∀ y ∈ S, (x : ℕ) < y → (y : ℕ) < 2 * m → (x : ℕ) / 2 = (y : ℕ) / 2 →
          ∃ i ∈ z, (i : ℕ) = (y : ℕ) / 2 := by
        intro x hx y hy hxy h1 h2
        have := hcl x hx y hy hxy
        simp only [EP, decide_eq_true_eq] at this
        exact this.2 h1 h2
      split_ifs at hab with h1 h2 h2
      · omega
      · exact h1.2.2 (edge b hb a ha (by omega) h1.1 (by omega))
      · exact h2.2.2 (edge a ha b hb (by omega) h2.1 (by omega))
      · exact hne' hab
    have hsub : S.image (fun v : Fin n => π v) ⊆ W := by
      intro x hx
      simp only [mem_image] at hx
      obtain ⟨v, hv, rfl⟩ := hx
      have hv0 := hall v hv
      simp only [hW, mem_sdiff, mem_range, hmemXo]
      simp only [π]
      split_ifs with h
      · omega
      · refine ⟨hv0, ?_⟩
        rintro ⟨h1, h2, h3⟩
        exact h ⟨h1, h2, h3⟩
    rw [← hS, ← card_image_of_injOn hinj]
    exact card_le_card hsub
  · intro hkW
    obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq
      (s := univ.filter (fun v : Fin n => (v : ℕ) ∈ W)) (n := k)
      (by rw [card_pull W (fun x hx => by simp [hW] at hx; omega)]; exact hkW)
    refine ⟨S, hSc, fun i hi j hj hij => ?_⟩
    have h2 := hS hj
    simp only [mem_filter, mem_univ, true_and, hW, mem_sdiff, mem_range, hmemXo] at h2
    simp only [EP, decide_eq_true_eq]
    refine ⟨h2.1, fun hj2 hij2 => ?_⟩
    by_contra hc
    exact h2.2 ⟨hj2, by omega, hc⟩

theorem fin_cmp (μ a n s : ℕ) (hn : 1 ≤ n) (h : μ ≤ 10 * a)
    (hs : (2 : ℝ) ^ ((a : ℝ) / (16 * Real.sqrt n)) ≤ s) :
    (2 : ℝ) ^ ((1 / 160 : ℝ) * (μ : ℝ) / Real.sqrt n) ≤ s := by
  refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hs
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < n by omega))
  rw [div_le_div_iff₀ hsq (by positivity)]
  have : (μ : ℝ) ≤ 10 * a := by exact_mod_cast h
  nlinarith

theorem main_thm : ∃ c : ℝ, 0 < c ∧ ∀ (n k : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit),
    3 ≤ k → k < n →
  (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
    g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
  C.depth (2 * n.choose 2) ≤ 3 →
  (∀ x : List Bool, x.length = n.choose 2 →
    (C.eval (x ++ x.map (fun b => !b)) = true ↔
      ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
  (2 : ℝ) ^ (c * ((min k (n - k) : ℕ) : ℝ) / Real.sqrt (n : ℝ)) ≤ (C.size : ℝ) := by
  refine ⟨1 / 160, by norm_num, ?_⟩
  intro n k C hk hkn hops hdep hspec
  have hs2 := small n k C hk hkn hops hspec
  set μ := min k (n - k) with hμ
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hsq : (1 : ℝ) ≤ Real.sqrt n := by rw [Real.one_le_sqrt]; exact hn1
  by_cases hsm : (1 / 160 : ℝ) * μ / Real.sqrt n ≤ 1
  · calc (2 : ℝ) ^ ((1 / 160 : ℝ) * μ / Real.sqrt n) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hsm
      _ = 2 := Real.rpow_one 2
      _ ≤ C.size := by exact_mod_cast hs2
  push Not at hsm
  have hμ160 : 160 < μ := by
    have h1 : (160 : ℝ) * Real.sqrt n < μ := by
      rw [lt_div_iff₀ (by linarith)] at hsm; linarith
    have : (160 : ℝ) < μ := by linarith
    exact_mod_cast this
  have hμk : μ ≤ k := min_le_left _ _
  have hμn : μ ≤ n - k := min_le_right _ _
  set p := μ / 3 with hp
  have hp53 : 53 ≤ p := by omega
  set m := 2 * p with hm
  set u := k - 3 * p with hu
  have hV : 2 * m + u ≤ n := by omega
  have hmpos : 0 < m := by omega
  have hmn : m ≤ n := by omega
  let X : Finset (Fin m) → List Bool := fun z => xl n (EP m u z)
  have hX : ∀ z, (X z).length = n.choose 2 := fun z => xl_length n _
  have hok := sysOf_ok C (n.choose 2) X hX hops (ep_bit n m u)
  set S := sysOf C (n.choose 2) X with hSdef
  have hout : ∀ z, S.V C.output z = decide (p ≤ z.card) := by
    intro z
    have h1 := hspec (X z) (hX z)
    rw [spec_iff, pair_iff n m u k hV (by omega)] at h1
    have h2 : S.V C.output z = C.eval (X z ++ (X z).map (fun b => !b)) := rfl
    rw [h2, Bool.eq_iff_iff, h1, decide_eq_true_iff]
    omega
  have hD : S.D C.output ≤ 3 := hdep
  have hlenS : S.len = C.size := rfl
  by_cases hand : ∃ j < C.gates.length, C.output = 2 * n.choose 2 + j ∧ gOp C j = .and
  · obtain ⟨j0, hj0, hoj, hopj⟩ := hand
    have hok' := dual_ok hok
    have hout' : ∀ z, S.dual.V C.output z = decide (p + 1 ≤ z.card) := by
      intro z
      have : S.dual.V C.output z = !(S.V C.output zᶜ) := rfl
      rw [this, hout, card_compl, Fintype.card_fin]
      have hz : z.card ≤ m := by simpa using card_le_univ z
      rw [Bool.eq_iff_iff]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      omega
    have hor' : ∀ j < S.dual.len, C.output = S.dual.B + j → S.dual.op j = .or := by
      intro j _ hj
      have : j = j0 := by
        have : S.dual.B = 2 * n.choose 2 := rfl
        omega
      subst this
      show swapOp (gOp C j) = .or
      rw [hopj]; rfl
    have hA := thmA hok' C.output _ hout' hD hor' (t := p + 1) (by omega) (fun z => rfl) hmpos
    have hfa := fa m n (p + 1) (p - 1) S.dual.len hmn hmpos (by omega) (by omega) hs2
      (fun w τ r h1 h2 h3 h4 h5 => by
        have := hA w τ r h1 h2 h3 h4 h5
        rwa [show m - (p + 1) + τ = p - 1 + τ by omega] at this)
    have hmin : min (p + 1) (p - 1) = p - 1 := by omega
    rw [hmin] at hfa
    exact fin_cmp μ (p - 1) n C.size (by omega) (by omega) hfa
  · have hor : ∀ j < S.len, C.output = S.B + j → S.op j = .or := by
      intro j hj hoj
      have hj' : j < C.gates.length := hj
      have hop : gOp C j = C.gates[j].op := by simp [gOp, hj']
      show gOp C j = .or
      rcases hops _ (List.getElem_mem hj') with h | h
      · exact absurd ⟨j, hj', hoj, hop.trans h⟩ hand
      · exact hop.trans h
    have hA := thmA hok C.output _ hout hD hor (t := p) (by omega) (fun z => rfl) hmpos
    have hfa := fa m n p p S.len hmn hmpos (by omega) (by omega) hs2
      (fun w τ r h1 h2 h3 h4 h5 => by
        have := hA w τ r h1 h2 h3 h4 h5
        rwa [show m - p + τ = p + τ by omega] at this)
    rw [min_self] at hfa
    exact fin_cmp μ p n C.size (by omega) (by omega) hfa

end Pair

end PEqualNP.Outside.L_clb_764

theorem PEqualNP.Outside.L_clb_764 : ∃ c : ℝ, 0 < c ∧ ∀ (n k : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 3 ≤ k → k < n →
  (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
  C.depth (2 * n.choose 2) ≤ 3 →
  (∀ x : List Bool, x.length = n.choose 2 →
    (C.eval (x ++ x.map (fun b => !b)) = true ↔
      ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
  (2 : ℝ) ^ (c * ((min k (n - k) : ℕ) : ℝ) / Real.sqrt (n : ℝ)) ≤ (C.size : ℝ) :=
  PEqualNP.Outside.L_clb_764.main_thm
