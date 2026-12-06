import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_820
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

section Abs2
variable {m : ℕ}

theorem good_mono {Rp U : Finset (Fin m)} {a b : ℕ} {g : Finset (Fin m) → Bool}
    (h : GoodAt Rp U a g) (hab : a ≤ b) : GoodAt Rp U b g := by
  intro y hyU hy
  obtain ⟨S, hS, hS2⟩ := h y hyU hy
  exact ⟨S, hS.trans hab, hS2⟩

theorem or_good {ι : Type} {Rp U : Finset (Fin m)} {a k : ℕ} {g : Finset (Fin m) → Bool}
    (I : List ι) (F : ι → Finset (Fin m) → Bool)
    (hg : ∀ z, g z = true ↔ ∃ x ∈ I, F x z = true) (hs : ∀ x ∈ I, GoodAt Rp U a (F x))
    (hk : I.length ≤ k) : GoodAt Rp U (k * a) g := by
  classical
  intro y hyU hy
  have hall : ∀ x ∈ I, F x (Rp ∪ y) = false := by
    intro x hx
    by_contra hc
    have : g (Rp ∪ y) = true := (hg _).2 ⟨x, hx, by simpa using hc⟩
    rw [hy] at this; cases this
  choose Sf hSf using (fun x hx => hs x hx y hyU (hall x hx))
  let S' : ι → Finset (Fin m) := fun x => if h : x ∈ I then Sf x h else ∅
  refine ⟨I.toFinset.biUnion S', ?_, ?_⟩
  · calc _ ≤ ∑ x ∈ I.toFinset, (S' x).card := card_biUnion_le
      _ ≤ ∑ x ∈ I.toFinset, a := sum_le_sum (fun x hx => by
          have hx' := List.mem_toFinset.1 hx
          simp only [S', dif_pos hx']
          exact (hSf x hx').1)
      _ = I.toFinset.card * a := by rw [sum_const, smul_eq_mul]
      _ ≤ k * a := Nat.mul_le_mul_right _ ((List.toFinset_card_le I).trans hk)
  · intro T h1 h2 h3
    obtain ⟨x, hx, hFx⟩ := (hg _).1 h3
    obtain ⟨i, hi, hiT, hiy⟩ := (hSf x hx).2 T h1 h2 hFx
    exact ⟨i, mem_biUnion.2 ⟨x, List.mem_toFinset.2 hx, by simp only [S', dif_pos hx]; exact hi⟩,
      hiT, hiy⟩

end Abs2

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

section Sys4
variable {m : ℕ}

def Sys.Fan (S : Sys m) (w : ℕ) : Prop := ∀ j < S.len, S.D (S.B + j) = 2 → (S.ins j).length ≤ w

theorem ga2w {S : Sys m} (hS : S.Ok) {Rp U : Finset (Fin m)} {w : ℕ} (hH : S.Hit Rp w)
    (hw : 1 ≤ w) (hfan : S.Fan w) :
    ∀ j < S.len, S.D (S.B + j) ≤ 2 → GoodAt Rp U (w * w) (S.V (S.B + j)) := by
  intro j hj hD
  have hww : w ≤ w * w := by nlinarith
  by_cases h1 : S.D (S.B + j) ≤ 1
  · exact good_mono (ga1 hS hH hw j hj h1) hww
  have h2 : S.D (S.B + j) = 2 := by omega
  obtain ⟨hop, hV, _⟩ := hS.2 j hj
  have hch : ∀ a ∈ S.ins j, GoodAt Rp U w (S.ch j a) := fun a ha =>
    child_good1 hS hH hw j a (by have := child_lt hS hj ha; omega)
  rcases hop with h | h
  · exact good_mono (and_good (S.ins j) (S.ch j)
      (fun z => by rw [hV, h]; exact eval_and_map _ _) hch) hww
  · exact or_good (S.ins j) (S.ch j) (fun z => by rw [hV, h]; exact eval_or_map _ _) hch
      (hfan j hj h2)

theorem child_good2 {S : Sys m} (hS : S.Ok) {Rp U : Finset (Fin m)} {w : ℕ} (hH : S.Hit Rp w)
    (hw : 1 ≤ w) (hfan : S.Fan w) (j i : ℕ) (h : S.cd j i ≤ 2) :
    GoodAt Rp U (w * w) (S.ch j i) := by
  rcases child_cases hS j i with h1 | ⟨j', hj', he, hcd⟩
  · exact lit_good (by nlinarith) h1.1
  · rw [he]; exact ga2w hS hH hw hfan j' hj' (by omega)

theorem ga3 {S : Sys m} (hS : S.Ok) {Rp U : Finset (Fin m)} {w : ℕ} (hH : S.Hit Rp w)
    (hw : 1 ≤ w) (hfan : S.Fan w) : ∀ j < S.len, S.D (S.B + j) ≤ 3 → S.op j = .and →
      GoodAt Rp U (w * w) (S.V (S.B + j)) := by
  intro j hj hD h
  obtain ⟨_, hV, _⟩ := hS.2 j hj
  exact and_good (S.ins j) (S.ch j) (fun z => by rw [hV, h]; exact eval_and_map _ _)
    (fun a ha => child_good2 hS hH hw hfan j a (by have := child_lt hS hj ha; omega))

theorem cover4 {S : Sys m} (hS : S.Ok) {Rp U : Finset (Fin m)} {w : ℕ} (hH : S.Hit Rp w)
    (hw : 1 ≤ w) (hfan : S.Fan w) (ι0 : ℕ) (f : Finset (Fin m) → Bool)
    (hout : ∀ z, S.V ι0 z = f z)
    (hD : S.D ι0 ≤ 4) (hor : ∀ j < S.len, ι0 = S.B + j → S.op j = .or) :
    ∀ z, f z = true → ∃ g : Finset (Fin m) → Bool, g z = true ∧
      (∀ z', g z' = true → f z' = true) ∧
      (LitF g ∨ ∃ j < S.len, g = S.V (S.B + j) ∧ GoodAt Rp U (w * w) g) := by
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
      · exact ⟨_, hci, hcf, Or.inr ⟨j1, hj1, rfl, ga3 hS hH hw hfan j1 hj1 (by omega) ha⟩⟩
      · have hor1 : ∀ z, S.V (S.B + j1) z = true ↔ ∃ a ∈ S.ins j1, S.ch j1 a z = true :=
          fun z => by rw [hV1, ho]; exact eval_or_map _ _
        obtain ⟨i', hi', hci'⟩ := (hor1 z).1 hci
        have hcf' : ∀ z', S.ch j1 i' z' = true → f z' = true :=
          fun z' h => hcf z' ((hor1 z').2 ⟨i', hi', h⟩)
        have hcd' := child_lt hS hj1 hi'
        rcases child_cases hS j1 i' with h2 | ⟨j2, hj2, he2, hcd2⟩
        · exact ⟨_, hci', hcf', Or.inl h2.1⟩
        · rw [he2] at hci' hcf'
          exact ⟨_, hci', hcf', Or.inr ⟨j2, hj2, rfl, ga2w hS hH hw hfan j2 hj2 (by omega)⟩⟩
  · exact ⟨S.V ι0, (hout z).trans hz, fun z' h => (hout z').symm.trans h, Or.inl (hS.1 ι0 hg).1⟩

theorem countB {S : Sys m} (hS : S.Ok) {Rp : Finset (Fin m)} {w : ℕ}
    (hH : S.Hit Rp w) (hw : 1 ≤ w) (hfan : S.Fan w) (ι0 : ℕ) (f : Finset (Fin m) → Bool)
    (hout : ∀ z, S.V ι0 z = f z) (hD : S.D ι0 ≤ 4)
    (hor : ∀ j < S.len, ι0 = S.B + j → S.op j = .or)
    {t τ : ℕ} (hτ : 2 ≤ τ) (hRp : Rp.card + τ = t) (hf : ∀ z, f z = decide (t ≤ z.card)) :
    (powersetCard τ (univ \ Rp)).card ≤ S.len * (w * w) ^ τ := by
  classical
  set U := univ \ Rp with hU
  have key : powersetCard τ U ⊆ (range S.len).biUnion (fun j => (powersetCard τ U).filter
      (fun T => S.V (S.B + j) (Rp ∪ T) = true ∧ GoodAt Rp U (w * w) (S.V (S.B + j)) ∧
        ∀ z', S.V (S.B + j) z' = true → f z' = true)) := by
    intro T hT
    have hT' := mem_powersetCard.1 hT
    have hdis : Disjoint Rp T := by
      rw [disjoint_left]; intro a ha haT; have := hT'.1 haT; simp [hU] at this; exact this ha
    have hfT : f (Rp ∪ T) = true := by
      rw [hf, card_union_of_disjoint hdis, hT'.2]; simp; omega
    obtain ⟨g, hgz, hgf, hcase⟩ := cover4 hS (U := U) hH hw hfan ι0 f hout hD hor _ hfT
    rcases hcase with hl | ⟨j, hj, rfl, hgood⟩
    · exact (lit_piece_false hl hgf hf hτ hRp hgz).elim
    · simp only [mem_biUnion, mem_range, mem_filter]
      exact ⟨j, hj, hT, hgz, hgood, hgf⟩
  calc (powersetCard τ U).card ≤ _ := card_le_card key
    _ ≤ ∑ j ∈ range S.len, ((powersetCard τ U).filter
      (fun T => S.V (S.B + j) (Rp ∪ T) = true ∧ GoodAt Rp U (w * w) (S.V (S.B + j)) ∧
        ∀ z', S.V (S.B + j) z' = true → f z' = true)).card := card_biUnion_le
    _ ≤ ∑ j ∈ range S.len, (w * w) ^ τ := by
      apply sum_le_sum
      intro j _
      by_cases hc : GoodAt Rp U (w * w) (S.V (S.B + j)) ∧
          ∀ z', S.V (S.B + j) z' = true → f z' = true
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
          (fun T => S.V (S.B + j) (Rp ∪ T) = true ∧ GoodAt Rp U (w * w) (S.V (S.B + j)) ∧
            ∀ z', S.V (S.B + j) z' = true → f z' = true)) = ∅ := by
          apply filter_false_of_mem
          intro T _ h
          exact hc ⟨h.2.1, h.2.2⟩
        rw [this]; simp
    _ = S.len * (w * w) ^ τ := by rw [sum_const, card_range, smul_eq_mul]

end Sys4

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
end Greedy

section Greedy2
variable {m : ℕ}

theorem thmB {S : Sys m} (hS : S.Ok) (ι0 : ℕ) (f : Finset (Fin m) → Bool)
    (hout : ∀ z, S.V ι0 z = f z) (hD : S.D ι0 ≤ 4)
    (hor : ∀ j < S.len, ι0 = S.B + j → S.op j = .or)
    {t : ℕ} (htm : t ≤ m) (hf : ∀ z, f z = decide (t ≤ z.card)) (hm : 0 < m) :
    ∀ w τ r : ℕ, 1 ≤ w → S.Fan w → 2 ≤ τ → r + τ ≤ t →
      (w ≤ m → (S.len : ℝ) * (1 - (w : ℝ) / m) ^ r < 1) →
      (m - t + τ).choose τ ≤ S.len * (w * w) ^ τ := by
  classical
  intro w τ r hw hfan hτ hr hlen
  set F := ((range S.len).filter
    (fun j => S.D (S.B + j) = 1 ∧ S.op j = .or ∧ w < (S.Pv j).card)).image S.Pv with hFdef
  have hFc : F.card ≤ S.len := card_image_le.trans ((card_filter_le _ _).trans (by simp))
  have hFw : ∀ A ∈ F, w < A.card := by
    intro A hA
    simp only [hFdef, mem_image, mem_filter, mem_range] at hA
    obtain ⟨j, ⟨_, _, _, h⟩, rfl⟩ := hA
    exact h
  obtain ⟨R, hR, hRF⟩ : ∃ R : Finset (Fin m), R.card ≤ r ∧ ∀ A ∈ F, ∃ i ∈ R, i ∈ A := by
    by_cases hwm : w ≤ m
    · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      have h0 : (0 : ℝ) ≤ 1 - (w : ℝ) / m := by
        rw [sub_nonneg, div_le_one hm']; exact_mod_cast hwm
      exact greedy w hm hwm r F hFw
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hFc) (pow_nonneg h0 r))
          (hlen hwm))
    · refine ⟨∅, by simp, ?_⟩
      intro A hA
      have h1 := hFw A hA
      have h2 : A.card ≤ m := by simpa using card_le_univ A
      omega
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
  have := countB hS hH hw hfan ι0 f hout hD hor hτ (t := t) (by omega) hf
  rw [card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    hRpc] at this
  have e : m - (t - τ) = m - t + τ := by omega
  rw [e] at this
  exact this

end Greedy2

section Main

theorem count_ofFn {m : ℕ} (z : Finset (Fin m)) :
    (List.ofFn (fun i : Fin m => decide (i ∈ z))).count true = z.card := by
  rw [List.count_eq_countP, List.countP_eq_length_filter]
  rw [List.ofFn_eq_map, List.filter_map, List.length_map]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
  congr 1
  ext i
  simp

theorem exp_part (s m w r : ℕ) (hm : 0 < m) (hwm : w ≤ m)
    (hs : (s : ℝ) < Real.exp ((r : ℝ) * (w : ℝ) / (2 * (m : ℝ)))) :
    (s : ℝ) * (1 - (w : ℝ) / m) ^ r < 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h0 : (0 : ℝ) ≤ 1 - (w : ℝ) / m := by
    rw [sub_nonneg, div_le_one hm']; exact_mod_cast hwm
  have e1 : (1 - (w : ℝ) / m) ^ r ≤ Real.exp (-((w : ℝ) / m)) ^ r :=
    pow_le_pow_left₀ h0 (Real.one_sub_le_exp_neg _) r
  rw [← Real.exp_nat_mul] at e1
  have e2 : Real.exp ((r : ℝ) * -((w : ℝ) / m)) ≤ Real.exp (-((r : ℝ) * (w : ℝ) / (2 * (m : ℝ)))) := by
    apply Real.exp_le_exp.2
    have : (r : ℝ) * (w : ℝ) / (2 * (m : ℝ)) ≤ (r : ℝ) * ((w : ℝ) / m) := by
      rw [div_le_iff₀ (by positivity)]
      have : (r : ℝ) * ((w : ℝ) / m) * (2 * m) = 2 * (r * w) := by field_simp
      rw [this]; nlinarith [show (0 : ℝ) ≤ r * w by positivity]
    linarith
  have hs0 : (0 : ℝ) ≤ s := by positivity
  calc (s : ℝ) * (1 - (w : ℝ) / m) ^ r ≤ s * Real.exp (-((r : ℝ) * (w : ℝ) / (2 * (m : ℝ)))) :=
        mul_le_mul_of_nonneg_left (e1.trans e2) hs0
    _ < Real.exp ((r : ℝ) * (w : ℝ) / (2 * (m : ℝ))) *
          Real.exp (-((r : ℝ) * (w : ℝ) / (2 * (m : ℝ)))) :=
        mul_lt_mul_of_pos_right hs (Real.exp_pos _)
    _ = 1 := by rw [← Real.exp_add]; simp

end Main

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

section Final

theorem main_thm : ∀ (m t w τ r : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 1 ≤ w → 2 ≤ τ →
  (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
  C.depth (2 * m) ≤ 4 →
  (2 * m ≤ C.output ∧ ∃ g : PEqualNP.CircuitLowerBounds.Gate, C.gates[C.output - 2 * m]? = some g ∧ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
  (∀ (j : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[j]? = some g →
    (C.depths (2 * m)).getD (2 * m + j) 0 = 2 → g.inputs.length ≤ w) →
  (∀ x : List Bool, x.length = m → (C.eval (x ++ x.map (fun b => !b)) = true ↔ t ≤ x.count true)) →
  (C.size : ℝ) < Real.exp ((r : ℝ) * (w : ℝ) / (2 * (m : ℝ))) →
  r ≤ t - τ → r ≤ m - t →
  (m - t - r + τ).choose τ ≤ C.size * (w ^ 2) ^ τ := by
  intro m t w τ r C hw hτ hops hdep ⟨hob, g0, hg0, hg0op⟩ hfan0 hspec hsize hr1 hr2
  have hj0 : C.output - 2 * m < C.gates.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hg0; cases hg0
  have hs1 : 1 ≤ C.size := by unfold Circuit.size; omega
  have hr0 : 1 ≤ r := by
    by_contra hc
    have : r = 0 := by omega
    subst this
    simp at hsize
    have : (1 : ℝ) ≤ C.size := by exact_mod_cast hs1
    linarith
  have hm : 0 < m := by omega
  let X : Finset (Fin m) → List Bool := fun z => List.ofFn (fun i : Fin m => decide (i ∈ z))
  have hX : ∀ z, (X z).length = m := fun z => by simp [X]
  have hbit : ∀ e < m, (∃ i : Fin m, ∀ z, (X z).getD e false = decide (i ∈ z)) ∨
      (∃ b, ∀ z, (X z).getD e false = b) := by
    intro e he
    left
    refine ⟨⟨e, he⟩, fun z => ?_⟩
    simp [X, List.getD_eq_getElem?_getD, he]
  have hok := sysOf_ok C m X hX hops hbit
  set S := sysOf C m X with hSdef
  have hout : ∀ z, S.V C.output z = decide (t ≤ z.card) := by
    intro z
    have h1 := hspec (X z) (hX z)
    rw [count_ofFn] at h1
    have h2 : S.V C.output z = C.eval (X z ++ (X z).map (fun b => !b)) := rfl
    rw [h2, Bool.eq_iff_iff, h1, decide_eq_true_iff]
  have hD : S.D C.output ≤ 4 := hdep
  have hlenS : S.len = C.size := rfl
  have hor : ∀ j < S.len, C.output = S.B + j → S.op j = .or := by
    intro j hj hoj
    have hj' : j < C.gates.length := hj
    have hB : S.B = 2 * m := rfl
    have e : j = C.output - 2 * m := by omega
    subst e
    show gOp C (C.output - 2 * m) = .or
    simp [gOp, hg0, hg0op]
  have hfan : S.Fan w := by
    intro j hj hd
    have hj' : j < C.gates.length := hj
    show (gIns C j).length ≤ w
    have hin : gIns C j = C.gates[j].inputs := by simp [gIns, hj']
    rw [hin]
    exact hfan0 j _ (List.getElem?_eq_getElem hj') hd
  have hB := thmB hok C.output _ hout hD hor (t := t) (by omega) (fun z => rfl) hm w τ r hw hfan hτ
    (by omega) (fun hwm => by rw [hlenS]; exact exp_part C.size m w r hm hwm hsize)
  calc (m - t - r + τ).choose τ ≤ (m - t + τ).choose τ := Nat.choose_le_choose _ (by omega)
    _ ≤ S.len * (w * w) ^ τ := hB
    _ = C.size * (w ^ 2) ^ τ := by rw [hlenS, sq]

end Final

end PEqualNP.Outside.L_clb_820

theorem PEqualNP.Outside.L_clb_820 : ∀ (m t w τ r : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 1 ≤ w → 2 ≤ τ →
  (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
  C.depth (2 * m) ≤ 4 →
  (2 * m ≤ C.output ∧ ∃ g : PEqualNP.CircuitLowerBounds.Gate, C.gates[C.output - 2 * m]? = some g ∧ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
  (∀ (j : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[j]? = some g →
    (C.depths (2 * m)).getD (2 * m + j) 0 = 2 → g.inputs.length ≤ w) →
  (∀ x : List Bool, x.length = m → (C.eval (x ++ x.map (fun b => !b)) = true ↔ t ≤ x.count true)) →
  (C.size : ℝ) < Real.exp ((r : ℝ) * (w : ℝ) / (2 * (m : ℝ))) →
  r ≤ t - τ → r ≤ m - t →
  (m - t - r + τ).choose τ ≤ C.size * (w ^ 2) ^ τ :=
  PEqualNP.Outside.L_clb_820.main_thm
