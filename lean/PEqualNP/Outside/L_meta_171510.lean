import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171510

open PEqualNP.CircuitLowerBounds

def andT (full x y : ℕ) : ℕ := x &&& (y &&& full)

def orT (x y : ℕ) : ℕ := x ||| (y ||| 0)

def gop (full : ℕ) : GateOp → List ℕ → ℕ
  | GateOp.and, l => l.foldr (fun a b => a &&& b) full
  | _, l => l.foldr (fun a b => a ||| b) 0

def tabs (full : ℕ) (gs : List Gate) (base : List ℕ) : List ℕ :=
  gs.foldl (fun w g => w ++ [gop full g.op (g.inputs.map fun i => w.getD i 0)]) base

theorem tb_and (full c : ℕ) (hc : full.testBit c = true) :
    ∀ l : List ℕ, (l.map fun t => t.testBit c).all id
      = (l.foldr (fun a b => a &&& b) full).testBit c := by
  intro l
  induction l with
  | nil => simp [hc]
  | cons a t ih =>
    simp only [List.map_cons, List.all_cons, List.foldr_cons, Nat.testBit_and, ih, id]

theorem tb_or (c : ℕ) :
    ∀ l : List ℕ, (l.map fun t => t.testBit c).any id
      = (l.foldr (fun a b => a ||| b) 0).testBit c := by
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.any_cons, List.foldr_cons, Nat.testBit_or, ih, id]

theorem getD_tb (c : ℕ) (w : List ℕ) (i : ℕ) :
    (w.map fun t => t.testBit c).getD i false = (w.getD i 0).testBit c := by
  by_cases h : i < w.length
  · rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact h), List.getD_eq_getElem _ _ h,
      List.getElem_map]
  · rw [List.getD_eq_default _ _ (by rw [List.length_map]; omega),
      List.getD_eq_default _ _ (by omega), Nat.zero_testBit]

theorem gate_tb (full c : ℕ) (hc : full.testBit c = true) (g : Gate)
    (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (w : List ℕ) :
    g.op.eval (g.inputs.map fun i => (w.map fun t => t.testBit c).getD i false)
      = (gop full g.op (g.inputs.map fun i => w.getD i 0)).testBit c := by
  have h1 : (g.inputs.map fun i => (w.map fun t => t.testBit c).getD i false)
      = ((g.inputs.map fun i => w.getD i 0).map fun t => t.testBit c) := by
    rw [List.map_map]
    exact List.map_congr_left (fun i _ => getD_tb c w i)
  rw [h1]
  rcases hg with h | h
  · rw [h]; exact tb_and full c hc _
  · rw [h]; exact tb_or c _

theorem wires_tabs (full c : ℕ) (hc : full.testBit c = true) :
    ∀ (gs : List Gate) (w : List ℕ), (∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) →
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
          (w.map fun t => t.testBit c)
        = (tabs full gs w).map fun t => t.testBit c := by
  intro gs
  induction gs with
  | nil => intro w _; rfl
  | cons g gs ih =>
    intro w hg
    have h1 := ih (w ++ [gop full g.op (g.inputs.map fun i => w.getD i 0)])
      (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg'))
    rw [List.map_append, List.map_singleton] at h1
    rw [List.foldl_cons, gate_tb full c hc g (hg g (by simp)) w]
    exact h1

theorem tabs_append (full : ℕ) (gs : List Gate) (g : Gate) (base : List ℕ) :
    tabs full (gs ++ [g]) base
      = tabs full gs base ++ [gop full g.op (g.inputs.map fun i => (tabs full gs base).getD i 0)] := by
  unfold tabs
  rw [List.foldl_append]
  rfl

theorem tabs_length (full : ℕ) (base : List ℕ) :
    ∀ gs : List Gate, (tabs full gs base).length = base.length + gs.length := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton l g ih =>
    rw [tabs_append, List.length_append, List.length_append, ih, List.length_singleton,
      List.length_singleton]
    omega

def indep (n m i t : ℕ) : Prop :=
  if i < n then ∀ v, v < m → ∀ u, u < n → t.testBit (m * i + v) = true → t.testBit (m * u + v) = true
  else ∀ u, u < n → ∀ v, v < m → t.testBit (m * u + (i - n)) = true → t.testBit (m * u + v) = true

theorem indep_and (n m i x y : ℕ) (hx : indep n m i x) (hy : indep n m i y) :
    indep n m i (x &&& y) := by
  by_cases h : i < n
  · rw [indep, if_pos h] at hx hy ⊢
    intro v hv u hu hb
    rw [Nat.testBit_and, Bool.and_eq_true] at hb ⊢
    exact ⟨hx v hv u hu hb.1, hy v hv u hu hb.2⟩
  · rw [indep, if_neg h] at hx hy ⊢
    intro u hu v hv hb
    rw [Nat.testBit_and, Bool.and_eq_true] at hb ⊢
    exact ⟨hx u hu v hv hb.1, hy u hu v hv hb.2⟩

theorem indep_or (n m i x y : ℕ) (hx : indep n m i x) (hy : indep n m i y) :
    indep n m i (x ||| y) := by
  by_cases h : i < n
  · rw [indep, if_pos h] at hx hy ⊢
    intro v hv u hu hb
    rw [Nat.testBit_or, Bool.or_eq_true] at hb ⊢
    rcases hb with hb | hb
    · exact Or.inl (hx v hv u hu hb)
    · exact Or.inr (hy v hv u hu hb)
  · rw [indep, if_neg h] at hx hy ⊢
    intro u hu v hv hb
    rw [Nat.testBit_or, Bool.or_eq_true] at hb ⊢
    rcases hb with hb | hb
    · exact Or.inl (hx u hu v hv hb)
    · exact Or.inr (hy u hu v hv hb)

theorem indep_zero (n m i : ℕ) : indep n m i 0 := by
  by_cases h : i < n
  · rw [indep, if_pos h]
    intro v _ u _ hb
    rw [Nat.zero_testBit] at hb
    exact absurd hb (by decide)
  · rw [indep, if_neg h]
    intro u _ v _ hb
    rw [Nat.zero_testBit] at hb
    exact absurd hb (by decide)

theorem indep_congr (n m i x y : ℕ) (hi : i < n + m)
    (h : ∀ u, u < n → ∀ v, v < m → x.testBit (m * u + v) = y.testBit (m * u + v))
    (hx : indep n m i x) : indep n m i y := by
  by_cases h' : i < n
  · rw [indep, if_pos h'] at hx ⊢
    intro v hv u hu hb
    rw [← h u hu v hv]
    apply hx v hv u hu
    rw [h i h' v hv]
    exact hb
  · rw [indep, if_neg h'] at hx ⊢
    intro u hu v hv hb
    rw [← h u hu v hv]
    apply hx u hu v hv
    rw [h u hu (i - n) (by omega)]
    exact hb

theorem indep_foldr_and (n m i full : ℕ) (hf : indep n m i full) :
    ∀ l : List ℕ, (∀ t ∈ l, indep n m i t) → indep n m i (l.foldr (fun a b => a &&& b) full) := by
  intro l
  induction l with
  | nil => intro _; exact hf
  | cons a t ih =>
    intro h
    exact indep_and n m i a _ (h a (by simp)) (ih (fun t' ht' => h t' (List.mem_cons_of_mem _ ht')))

theorem indep_foldr_or (n m i : ℕ) :
    ∀ l : List ℕ, (∀ t ∈ l, indep n m i t) → indep n m i (l.foldr (fun a b => a ||| b) 0) := by
  intro l
  induction l with
  | nil => intro _; exact indep_zero n m i
  | cons a t ih =>
    intro h
    exact indep_or n m i a _ (h a (by simp)) (ih (fun t' ht' => h t' (List.mem_cons_of_mem _ ht')))

theorem indep_gop (n m i full : ℕ) (hf : indep n m i full) (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or) (l : List ℕ) (hl : ∀ t ∈ l, indep n m i t) :
    indep n m i (gop full op l) := by
  rcases hop with h | h
  · rw [h]; exact indep_foldr_and n m i full hf l hl
  · rw [h]; exact indep_foldr_or n m i l hl

def dj (a b : ℕ) : Prop := ∀ i, a.testBit i = true → b.testBit i = true → False

theorem dj_symm {a b : ℕ} (h : dj a b) : dj b a := fun i hb ha => h i ha hb

theorem dj_or_left {a b c : ℕ} (h1 : dj a c) (h2 : dj b c) : dj (a ||| b) c := by
  intro i hab hc
  rw [Nat.testBit_or, Bool.or_eq_true] at hab
  rcases hab with h | h
  · exact h1 i h hc
  · exact h2 i h hc

theorem dj_and {a b : ℕ} (h : dj a b) : a &&& b = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  cases ha : a.testBit i
  · rfl
  · cases hb : b.testBit i
    · rfl
    · exact (h i ha hb).elim

def bits (W e : ℕ) : Finset ℕ := (Finset.range W).filter fun i => e.testBit i = true

theorem mem_bits (W e i : ℕ) : i ∈ bits W e ↔ i < W ∧ e.testBit i = true := by
  unfold bits
  rw [Finset.mem_filter, Finset.mem_range]

theorem mem_filter' {α : Type*} (s : Finset α) (p : α → Prop) (d : DecidablePred p) (a : α) :
    a ∈ @Finset.filter α p d s ↔ a ∈ s ∧ p a := Finset.mem_filter

open Classical in
noncomputable def sg (n m W t : ℕ) : Finset ℕ := (Finset.range W).filter fun i => ¬ indep n m i t

theorem mem_sg (n m W t i : ℕ) : i ∈ sg n m W t ↔ i < W ∧ ¬ indep n m i t := by
  unfold sg
  rw [mem_filter', Finset.mem_range]

inductive RO (full : ℕ) (base : List ℕ) : ℕ → ℕ → Prop
  | leaf (i : ℕ) (hi : i < base.length) : RO full base (2 ^ i) (base.getD i 0)
  | mkand (e1 e2 x y : ℕ) (hd : dj e1 e2) (h1 : RO full base e1 x) (h2 : RO full base e2 y) :
      RO full base (e1 ||| e2) (andT full x y)
  | mkor (e1 e2 x y : ℕ) (hd : dj e1 e2) (h1 : RO full base e1 x) (h2 : RO full base e2 y) :
      RO full base (e1 ||| e2) (orT x y)

theorem ro_lt (full : ℕ) (base : List ℕ) :
    ∀ e t, RO full base e t → ∀ i, e.testBit i = true → i < base.length := by
  intro e t h
  induction h with
  | leaf j hj =>
    intro i hi
    rw [Nat.testBit_two_pow, decide_eq_true_iff] at hi
    rw [← hi]; exact hj
  | mkand e1 e2 x y hd h1 h2 ih1 ih2 =>
    intro i hi
    rw [Nat.testBit_or, Bool.or_eq_true] at hi
    rcases hi with hi | hi
    · exact ih1 i hi
    · exact ih2 i hi
  | mkor e1 e2 x y hd h1 h2 ih1 ih2 =>
    intro i hi
    rw [Nat.testBit_or, Bool.or_eq_true] at hi
    rcases hi with hi | hi
    · exact ih1 i hi
    · exact ih2 i hi

theorem ro_bit (full : ℕ) (base : List ℕ) :
    ∀ e t, RO full base e t → ∃ i, e.testBit i = true := by
  intro e t h
  induction h with
  | leaf j hj => exact ⟨j, Nat.testBit_two_pow_self⟩
  | mkand e1 e2 x y hd h1 h2 ih1 ih2 =>
    obtain ⟨i, hi⟩ := ih1
    exact ⟨i, by rw [Nat.testBit_or, hi]; rfl⟩
  | mkor e1 e2 x y hd h1 h2 ih1 ih2 =>
    obtain ⟨i, hi⟩ := ih1
    exact ⟨i, by rw [Nat.testBit_or, hi]; rfl⟩

theorem ro_sig (n m full : ℕ) (base : List ℕ) (hf : ∀ i, indep n m i full)
    (hself : ∀ j, j < base.length → ∀ i, i < base.length → i ≠ j → indep n m i (base.getD j 0)) :
    ∀ e t, RO full base e t → ∀ i, i < base.length → ¬ (e.testBit i = true) → indep n m i t := by
  intro e t h
  induction h with
  | leaf j hj =>
    intro i hi hb
    exact hself j hj i hi (fun hij => hb (by rw [hij]; exact Nat.testBit_two_pow_self))
  | mkand e1 e2 x y hd h1 h2 ih1 ih2 =>
    intro i hi hb
    rw [Nat.testBit_or, Bool.or_eq_true, not_or] at hb
    exact indep_and n m i x _ (ih1 i hi hb.1) (indep_and n m i y full (ih2 i hi hb.2) (hf i))
  | mkor e1 e2 x y hd h1 h2 ih1 ih2 =>
    intro i hi hb
    rw [Nat.testBit_or, Bool.or_eq_true, not_or] at hb
    exact indep_or n m i x _ (ih1 i hi hb.1) (indep_or n m i y 0 (ih2 i hi hb.2) (indep_zero n m i))

theorem count (n m full : ℕ) (base : List ℕ)
    (hf : ∀ i, indep n m i full)
    (hself : ∀ j, j < base.length → ∀ i, i < base.length → i ≠ j → indep n m i (base.getD j 0)) :
    ∀ (gs : List Gate), (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) →
    ∀ S : Finset ℕ, (∀ w ∈ S, w < base.length + gs.length) →
      (S.biUnion fun w => sg n m base.length ((tabs full gs base).getD w 0)).card
          ≤ gs.length + S.card ∧
      (gs.length + S.card
          ≤ (S.biUnion fun w => sg n m base.length ((tabs full gs base).getD w 0)).card →
        ∃ E : ℕ → ℕ, (∀ w ∈ S, RO full base (E w) ((tabs full gs base).getD w 0)) ∧
          (∀ w ∈ S, ∀ w' ∈ S, w ≠ w' → dj (E w) (E w')) ∧
          (S.biUnion fun w => bits base.length (E w)).card ≤ gs.length + S.card) := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ S hS
    have hS0 : ∀ w ∈ S, w < base.length := by
      intro w hw
      have := hS w hw
      simpa using this
    have h1 : (S.biUnion fun w => sg n m base.length ((tabs full [] base).getD w 0)) ⊆ S := by
      intro i hi
      simp only [Finset.mem_biUnion] at hi
      obtain ⟨w, hw, hiw⟩ := hi
      rw [mem_sg] at hiw
      by_cases hiw2 : i = w
      · rw [hiw2]; exact hw
      · exact absurd (hself w (hS0 w hw) i hiw.1 hiw2) hiw.2
    have h2 : (S.biUnion fun w => bits base.length (2 ^ w)) ⊆ S := by
      intro i hi
      simp only [Finset.mem_biUnion] at hi
      obtain ⟨w, hw, hiw⟩ := hi
      rw [mem_bits, Nat.testBit_two_pow, decide_eq_true_iff] at hiw
      rw [← hiw.2]; exact hw
    have h3 := Finset.card_le_card h1
    have h4 := Finset.card_le_card h2
    refine ⟨?_, fun _ => ⟨fun w => 2 ^ w, ?_, ?_, ?_⟩⟩
    · rw [List.length_nil]; omega
    · intro w hw
      exact RO.leaf w (hS0 w hw)
    · intro w _ w' _ hne i hi hi'
      rw [Nat.testBit_two_pow, decide_eq_true_iff] at hi hi'
      exact hne (hi.trans hi'.symm)
    · show (S.biUnion fun w => bits base.length (2 ^ w)).card ≤ _
      rw [List.length_nil]; omega
  | append_singleton gs g ih =>
    intro hgs S hS
    have hgs' : ∀ g' ∈ gs, (g'.op = GateOp.and ∨ g'.op = GateOp.or) ∧ g'.inputs.length ≤ 2 :=
      fun g' hg' => hgs g' (List.mem_append_left _ hg')
    have hg := hgs g (by simp)
    have ih' := ih hgs'
    have hlen : (tabs full gs base).length = base.length + gs.length := tabs_length full base gs
    have hT2 := tabs_append full gs g base
    have hlt : ∀ w, w < base.length + gs.length →
        (tabs full (gs ++ [g]) base).getD w 0 = (tabs full gs base).getD w 0 := by
      intro w hw
      rw [hT2, List.getD_append _ _ _ w (by rw [hlen]; exact hw)]
    have hN : (tabs full (gs ++ [g]) base).getD (base.length + gs.length) 0
        = gop full g.op (g.inputs.map fun i => (tabs full gs base).getD i 0) := by
      rw [hT2, List.getD_append_right _ _ _ _ (by rw [hlen]), hlen, Nat.sub_self]
      rfl
    have hlen2 : (gs ++ [g]).length = gs.length + 1 := by simp
    rw [hlen2] at hS ⊢
    have hK : ∀ i, i ∈ sg n m base.length
          (gop full g.op (g.inputs.map fun i => (tabs full gs base).getD i 0)) →
        ∃ w, w ∈ g.inputs ∧ w < base.length + gs.length ∧
          i ∈ sg n m base.length ((tabs full gs base).getD w 0) := by
      intro i hi
      rw [mem_sg] at hi
      by_contra hcon
      apply hi.2
      apply indep_gop n m i full (hf i) g.op hg.1
      intro t ht
      rw [List.mem_map] at ht
      obtain ⟨w, hw, rfl⟩ := ht
      by_cases hwl : w < base.length + gs.length
      · by_contra hni
        exact hcon ⟨w, hw, hwl, by rw [mem_sg]; exact ⟨hi.1, hni⟩⟩
      · rw [List.getD_eq_default _ _ (by rw [hlen]; omega)]
        exact indep_zero n m i
    by_cases hNS : (base.length + gs.length) ∈ S
    · have hSm : ∀ w ∈ S.erase (base.length + gs.length), w < base.length + gs.length := by
        intro w hw
        have h1 := hS w (Finset.mem_of_mem_erase hw)
        have h2 := Finset.ne_of_mem_erase hw
        omega
      have hI : ∀ w ∈ (g.inputs.toFinset.filter fun w => w < base.length + gs.length),
          w ∈ g.inputs ∧ w < base.length + gs.length := by
        intro w hw
        rw [Finset.mem_filter, List.mem_toFinset] at hw
        exact hw
      have hIc : (g.inputs.toFinset.filter fun w => w < base.length + gs.length).card ≤ 2 :=
        le_trans (Finset.card_filter_le _ _) (le_trans (List.toFinset_card_le _) hg.2)
      have hS'lt : ∀ w ∈ S.erase (base.length + gs.length) ∪
          (g.inputs.toFinset.filter fun w => w < base.length + gs.length),
          w < base.length + gs.length := by
        intro w hw
        rw [Finset.mem_union] at hw
        rcases hw with hw | hw
        · exact hSm w hw
        · exact (hI w hw).2
      have hsub : (S.biUnion fun w => sg n m base.length ((tabs full (gs ++ [g]) base).getD w 0)) ⊆
          ((S.erase (base.length + gs.length) ∪
            (g.inputs.toFinset.filter fun w => w < base.length + gs.length)).biUnion
            fun w => sg n m base.length ((tabs full gs base).getD w 0)) := by
        intro i hi
        simp only [Finset.mem_biUnion] at hi ⊢
        obtain ⟨w, hw, hiw⟩ := hi
        by_cases hwN : w = base.length + gs.length
        · rw [hwN, hN] at hiw
          obtain ⟨w', hw'1, hw'2, hw'3⟩ := hK i hiw
          exact ⟨w', Finset.mem_union_right _
            (by rw [Finset.mem_filter, List.mem_toFinset]; exact ⟨hw'1, hw'2⟩), hw'3⟩
        · have hwe : w ∈ S.erase (base.length + gs.length) := Finset.mem_erase.mpr ⟨hwN, hw⟩
          rw [hlt w (hSm w hwe)] at hiw
          exact ⟨w, Finset.mem_union_left _ hwe, hiw⟩
      have hih := ih' (S.erase (base.length + gs.length) ∪
        (g.inputs.toFinset.filter fun w => w < base.length + gs.length)) hS'lt
      have hc1 := Finset.card_le_card hsub
      have hc2 := Finset.card_union_le (S.erase (base.length + gs.length))
        (g.inputs.toFinset.filter fun w => w < base.length + gs.length)
      have hc3 := Finset.card_erase_add_one hNS
      have hc0 := hih.1
      refine ⟨by omega, fun heq => ?_⟩
      have hIc2 : (g.inputs.toFinset.filter fun w => w < base.length + gs.length).card = 2 := by
        omega
      have hcu : (S.erase (base.length + gs.length) ∪
          (g.inputs.toFinset.filter fun w => w < base.length + gs.length)).card
          = (S.erase (base.length + gs.length)).card
            + (g.inputs.toFinset.filter fun w => w < base.length + gs.length).card := by omega
      have hdisjSI := Finset.card_union_eq_card_add_card.mp hcu
      obtain ⟨E', hRO', hdj', hcard'⟩ := hih.2 (by omega)
      obtain ⟨i1, i2, hne12, hIeq⟩ := Finset.card_eq_two.mp hIc2
      have hi1 : i1 ∈ (g.inputs.toFinset.filter fun w => w < base.length + gs.length) := by
        rw [hIeq]; simp
      have hi2 : i2 ∈ (g.inputs.toFinset.filter fun w => w < base.length + gs.length) := by
        rw [hIeq]; simp
      have hlen2' : g.inputs.length = 2 := by
        have h1 := List.toFinset_card_le g.inputs
        have h2 := Finset.card_filter_le g.inputs.toFinset (fun w => w < base.length + gs.length)
        have h3 := hg.2
        omega
      obtain ⟨j1, j2, hj⟩ := List.length_eq_two.mp hlen2'
      have hm1 := (hI i1 hi1).1
      have hm2 := (hI i2 hi2).1
      rw [hj] at hm1 hm2
      simp at hm1 hm2
      have hj12 : j1 ∈ (g.inputs.toFinset.filter fun w => w < base.length + gs.length) ∧
          j2 ∈ (g.inputs.toFinset.filter fun w => w < base.length + gs.length) ∧ j1 ≠ j2 := by
        rcases hm1 with h | h <;> rcases hm2 with h' | h'
        · exact absurd (h.trans h'.symm) hne12
        · exact ⟨h ▸ hi1, h' ▸ hi2, fun hc => hne12 (h.trans (hc.trans h'.symm))⟩
        · exact ⟨h' ▸ hi2, h ▸ hi1, fun hc => hne12 (h.trans (hc.symm.trans h'.symm))⟩
        · exact absurd (h.trans h'.symm) hne12
      have hj1S : j1 ∈ S.erase (base.length + gs.length) ∪
          (g.inputs.toFinset.filter fun w => w < base.length + gs.length) :=
        Finset.mem_union_right _ hj12.1
      have hj2S : j2 ∈ S.erase (base.length + gs.length) ∪
          (g.inputs.toFinset.filter fun w => w < base.length + gs.length) :=
        Finset.mem_union_right _ hj12.2.1
      refine ⟨fun w => if w = base.length + gs.length then E' j1 ||| E' j2 else E' w, ?_, ?_, ?_⟩
      · intro w hw
        show RO full base (if w = base.length + gs.length then E' j1 ||| E' j2 else E' w) _
        by_cases hwN : w = base.length + gs.length
        · rw [if_pos hwN, hwN, hN, hj]
          rcases hg.1 with hop | hop
          · rw [hop]
            exact RO.mkand _ _ _ _ (hdj' j1 hj1S j2 hj2S hj12.2.2) (hRO' j1 hj1S) (hRO' j2 hj2S)
          · rw [hop]
            exact RO.mkor _ _ _ _ (hdj' j1 hj1S j2 hj2S hj12.2.2) (hRO' j1 hj1S) (hRO' j2 hj2S)
        · have hwe : w ∈ S.erase (base.length + gs.length) := Finset.mem_erase.mpr ⟨hwN, hw⟩
          rw [if_neg hwN, hlt w (hSm w hwe)]
          exact hRO' w (Finset.mem_union_left _ hwe)
      · intro w hw w' hw' hne
        show dj (if w = base.length + gs.length then E' j1 ||| E' j2 else E' w)
          (if w' = base.length + gs.length then E' j1 ||| E' j2 else E' w')
        by_cases hwN : w = base.length + gs.length
        · have hw'N : w' ≠ base.length + gs.length := fun h => hne (hwN.trans h.symm)
          have hw'e : w' ∈ S.erase (base.length + gs.length) := Finset.mem_erase.mpr ⟨hw'N, hw'⟩
          rw [if_pos hwN, if_neg hw'N]
          have hd1 : j1 ≠ w' := fun h => Finset.disjoint_left.mp hdisjSI hw'e (h ▸ hj12.1)
          have hd2 : j2 ≠ w' := fun h => Finset.disjoint_left.mp hdisjSI hw'e (h ▸ hj12.2.1)
          exact dj_or_left (hdj' j1 hj1S w' (Finset.mem_union_left _ hw'e) hd1)
            (hdj' j2 hj2S w' (Finset.mem_union_left _ hw'e) hd2)
        · have hwe : w ∈ S.erase (base.length + gs.length) := Finset.mem_erase.mpr ⟨hwN, hw⟩
          rw [if_neg hwN]
          by_cases hw'N : w' = base.length + gs.length
          · rw [if_pos hw'N]
            have hd1 : j1 ≠ w := fun h => Finset.disjoint_left.mp hdisjSI hwe (h ▸ hj12.1)
            have hd2 : j2 ≠ w := fun h => Finset.disjoint_left.mp hdisjSI hwe (h ▸ hj12.2.1)
            exact dj_symm (dj_or_left (hdj' j1 hj1S w (Finset.mem_union_left _ hwe) hd1)
              (hdj' j2 hj2S w (Finset.mem_union_left _ hwe) hd2))
          · rw [if_neg hw'N]
            exact hdj' w (Finset.mem_union_left _ hwe) w'
              (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hw'N, hw'⟩)) hne
      · have hsubE : (S.biUnion fun w => bits base.length
              (if w = base.length + gs.length then E' j1 ||| E' j2 else E' w)) ⊆
            ((S.erase (base.length + gs.length) ∪
              (g.inputs.toFinset.filter fun w => w < base.length + gs.length)).biUnion
              fun w => bits base.length (E' w)) := by
          intro i hi
          simp only [Finset.mem_biUnion] at hi ⊢
          obtain ⟨w, hw, hiw⟩ := hi
          by_cases hwN : w = base.length + gs.length
          · rw [if_pos hwN, mem_bits, Nat.testBit_or, Bool.or_eq_true] at hiw
            rcases hiw.2 with hb | hb
            · exact ⟨j1, hj1S, by rw [mem_bits]; exact ⟨hiw.1, hb⟩⟩
            · exact ⟨j2, hj2S, by rw [mem_bits]; exact ⟨hiw.1, hb⟩⟩
          · rw [if_neg hwN] at hiw
            exact ⟨w, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwN, hw⟩), hiw⟩
        have hc4 := Finset.card_le_card hsubE
        show (S.biUnion fun w => bits base.length
          (if w = base.length + gs.length then E' j1 ||| E' j2 else E' w)).card ≤ _
        omega
    · have hS' : ∀ w ∈ S, w < base.length + gs.length := by
        intro w hw
        have h1 := hS w hw
        have h2 : w ≠ base.length + gs.length := fun h => hNS (h ▸ hw)
        omega
      have heq : (S.biUnion fun w => sg n m base.length ((tabs full (gs ++ [g]) base).getD w 0))
          = (S.biUnion fun w => sg n m base.length ((tabs full gs base).getD w 0)) :=
        Finset.biUnion_congr rfl (fun w hw => by simp only [hlt w (hS' w hw)])
      have h3 := (ih' S hS').1
      rw [heq]
      exact ⟨by omega, fun h => absurd h (by omega)⟩

inductive Tr where
  | nil : Tr
  | node : Tr → ℕ → Tr → Tr

def memT (x : ℕ) : Tr → Bool
  | Tr.nil => false
  | Tr.node l v r => if x < v then memT x l else if v < x then memT x r else true

def allT (f : ℕ → Bool) : Tr → Bool
  | Tr.nil => true
  | Tr.node l v r => f v && allT f l && allT f r

def elems : Tr → List ℕ
  | Tr.nil => []
  | Tr.node l v r => elems l ++ v :: elems r

theorem memT_elems : ∀ (t : Tr) (x : ℕ), memT x t = true → x ∈ elems t := by
  intro t
  induction t with
  | nil => intro x h; exact absurd h (by simp [memT])
  | node l v r ihl ihr =>
    intro x h
    rw [memT] at h
    rw [elems, List.mem_append, List.mem_cons]
    by_cases h1 : x < v
    · rw [if_pos h1] at h; exact Or.inl (ihl x h)
    · rw [if_neg h1] at h
      by_cases h2 : v < x
      · rw [if_pos h2] at h; exact Or.inr (Or.inr (ihr x h))
      · exact Or.inr (Or.inl (by omega))

theorem allT_spec (f : ℕ → Bool) : ∀ (t : Tr), allT f t = true → ∀ x ∈ elems t, f x = true := by
  intro t
  induction t with
  | nil => intro _ x hx; simp [elems] at hx
  | node l v r ihl ihr =>
    intro h x hx
    rw [allT, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [elems, List.mem_append, List.mem_cons] at hx
    rcases hx with hx | hx | hx
    · exact ihl h.1.2 x hx
    · rw [hx]; exact h.1.1
    · exact ihr h.2 x hx

def findT (e : ℕ) : List (ℕ × Tr) → Option Tr
  | [] => none
  | p :: t => if p.1 = e then some p.2 else findT e t

theorem findT_some : ∀ (l : List (ℕ × Tr)) (e : ℕ) (tr : Tr), findT e l = some tr → (e, tr) ∈ l := by
  intro l
  induction l with
  | nil => intro e tr h; simp [findT] at h
  | cons p t ih =>
    intro e tr h
    rw [findT] at h
    by_cases hp : p.1 = e
    · rw [if_pos hp] at h
      have h2 : p = (e, tr) := Prod.ext hp (Option.some.inj h)
      rw [← h2]
      simp
    · rw [if_neg hp] at h
      exact List.mem_cons_of_mem _ (ih e tr h)

def memK (e x : ℕ) (tbl : List (ℕ × Tr)) : Bool :=
  match findT e tbl with
  | none => false
  | some tr => memT x tr

theorem memK_good (e x : ℕ) (tbl : List (ℕ × Tr)) (h : memK e x tbl = true) :
    ∃ tr, (e, tr) ∈ tbl ∧ x ∈ elems tr := by
  unfold memK at h
  cases hfd : findT e tbl with
  | none => rw [hfd] at h; exact absurd h (by simp)
  | some tr => rw [hfd] at h; exact ⟨tr, findT_some _ _ _ hfd, memT_elems _ _ h⟩

def chkLeaf (full a top : ℕ) (base vars : List ℕ) (tbl : List (ℕ × Tr)) : Bool :=
  vars.all fun v =>
    if 2 ^ v = top then (base.getD v 0 &&& full != a &&& full)
    else memK (2 ^ v) (base.getD v 0) tbl

theorem chkLeaf_spec (full a top : ℕ) (base vars : List ℕ) (tbl : List (ℕ × Tr))
    (h : chkLeaf full a top base vars tbl = true) :
    ∀ v ∈ vars, (2 ^ v = top → base.getD v 0 &&& full ≠ a &&& full) ∧
      (2 ^ v ≠ top → ∃ tr, (2 ^ v, tr) ∈ tbl ∧ base.getD v 0 ∈ elems tr) := by
  intro v hv
  unfold chkLeaf at h
  rw [List.all_eq_true] at h
  have h1 : (if 2 ^ v = top then (base.getD v 0 &&& full != a &&& full)
      else memK (2 ^ v) (base.getD v 0) tbl) = true := h v hv
  constructor
  · intro ht
    rw [if_pos ht] at h1
    exact bne_iff_ne.mp h1
  · intro ht
    rw [if_neg ht] at h1
    exact memK_good _ _ _ h1

def chkTop (full a : ℕ) (t1 t2 : Tr) : Bool :=
  allT (fun x => allT (fun y =>
    (andT full x y &&& full != a &&& full) && (orT x y &&& full != a &&& full)) t2) t1

theorem chkTop_spec (full a : ℕ) (t1 t2 : Tr) (h : chkTop full a t1 t2 = true) :
    ∀ x ∈ elems t1, ∀ y ∈ elems t2,
      andT full x y &&& full ≠ a &&& full ∧ orT x y &&& full ≠ a &&& full := by
  intro x hx y hy
  unfold chkTop at h
  have h1 := allT_spec _ t1 h x hx
  have h2 := allT_spec _ t2 h1 y hy
  rw [Bool.and_eq_true] at h2
  exact ⟨bne_iff_ne.mp h2.1, bne_iff_ne.mp h2.2⟩

def chkIn (full : ℕ) (t1 t2 : Tr) (ot : Option Tr) : Bool :=
  match ot with
  | none => false
  | some tr => allT (fun x => allT (fun y => memT (andT full x y) tr && memT (orT x y) tr) t2) t1

theorem chkIn_spec (full : ℕ) (t1 t2 : Tr) (ot : Option Tr) (h : chkIn full t1 t2 ot = true) :
    ∃ tr, ot = some tr ∧ ∀ x ∈ elems t1, ∀ y ∈ elems t2,
      andT full x y ∈ elems tr ∧ orT x y ∈ elems tr := by
  cases ot with
  | none => exact absurd h (by simp [chkIn])
  | some tr =>
    refine ⟨tr, rfl, ?_⟩
    intro x hx y hy
    have h0 : allT (fun x => allT (fun y =>
        memT (andT full x y) tr && memT (orT x y) tr) t2) t1 = true := h
    have h1 := allT_spec _ t1 h0 x hx
    have h2 := allT_spec _ t2 h1 y hy
    rw [Bool.and_eq_true] at h2
    exact ⟨memT_elems _ _ h2.1, memT_elems _ _ h2.2⟩

def chkPair (full a top : ℕ) (tbl : List (ℕ × Tr)) : Bool :=
  tbl.all fun p => tbl.all fun q =>
    if p.1 &&& q.1 = 0 ∧ p.1 ≤ q.1 then
      (if p.1 ||| q.1 = top then chkTop full a p.2 q.2
       else chkIn full p.2 q.2 (findT (p.1 ||| q.1) tbl))
    else true

theorem chkPair_spec (full a top : ℕ) (tbl : List (ℕ × Tr)) (h : chkPair full a top tbl = true)
    (e1 : ℕ) (t1 : Tr) (h1 : (e1, t1) ∈ tbl) (e2 : ℕ) (t2 : Tr) (h2 : (e2, t2) ∈ tbl)
    (hd : e1 &&& e2 = 0) (hle : e1 ≤ e2) (x : ℕ) (hx : x ∈ elems t1) (y : ℕ) (hy : y ∈ elems t2) :
    (e1 ||| e2 = top → andT full x y &&& full ≠ a &&& full ∧ orT x y &&& full ≠ a &&& full) ∧
    (e1 ||| e2 ≠ top →
      ∃ tr, (e1 ||| e2, tr) ∈ tbl ∧ andT full x y ∈ elems tr ∧ orT x y ∈ elems tr) := by
  unfold chkPair at h
  rw [List.all_eq_true] at h
  have h3 := h (e1, t1) h1
  rw [List.all_eq_true] at h3
  have h4 := h3 (e2, t2) h2
  have h5 : (if e1 &&& e2 = 0 ∧ e1 ≤ e2 then
      (if e1 ||| e2 = top then chkTop full a t1 t2
       else chkIn full t1 t2 (findT (e1 ||| e2) tbl))
      else true) = true := h4
  rw [if_pos ⟨hd, hle⟩] at h5
  constructor
  · intro ht
    rw [if_pos ht] at h5
    exact chkTop_spec full a t1 t2 h5 x hx y hy
  · intro ht
    rw [if_neg ht] at h5
    obtain ⟨tr, hfd, hall⟩ := chkIn_spec full t1 t2 _ h5
    exact ⟨tr, findT_some _ _ _ hfd, hall x hx y hy⟩

theorem andT_comm (full x y : ℕ) : andT full y x = andT full x y := by
  unfold andT
  rw [← Nat.and_assoc, ← Nat.and_assoc, Nat.and_comm y x]

theorem orT_comm (x y : ℕ) : orT y x = orT x y := by
  unfold orT
  rw [Nat.or_zero, Nat.or_zero, Nat.or_comm]

theorem inv (full a top : ℕ) (base vars : List ℕ) (tbl : List (ℕ × Tr))
    (htop : ∀ i, top.testBit i = true → i ∈ vars)
    (hl : chkLeaf full a top base vars tbl = true) (hp : chkPair full a top tbl = true) :
    ∀ e t, RO full base e t → (∀ i, e.testBit i = true → top.testBit i = true) →
      (e = top → t &&& full ≠ a &&& full) ∧
      (e ≠ top → ∃ tr, (e, tr) ∈ tbl ∧ t ∈ elems tr) := by
  intro e t h
  induction h with
  | leaf i hi =>
    intro hsub
    exact chkLeaf_spec full a top base vars tbl hl i (htop i (hsub i Nat.testBit_two_pow_self))
  | mkand e1 e2 x y hd h1 h2 ih1 ih2 =>
    intro hsub
    have sub1 : ∀ i, e1.testBit i = true → top.testBit i = true :=
      fun i hi => hsub i (by rw [Nat.testBit_or, hi]; rfl)
    have sub2 : ∀ i, e2.testBit i = true → top.testBit i = true :=
      fun i hi => hsub i (by rw [Nat.testBit_or, hi, Bool.or_true])
    have hne1 : e1 ≠ top := by
      intro hc
      obtain ⟨j, hj⟩ := ro_bit full base e2 y h2
      exact hd j (by rw [hc]; exact sub2 j hj) hj
    have hne2 : e2 ≠ top := by
      intro hc
      obtain ⟨j, hj⟩ := ro_bit full base e1 x h1
      exact hd j hj (by rw [hc]; exact sub1 j hj)
    obtain ⟨tr1, hm1, hx⟩ := (ih1 sub1).2 hne1
    obtain ⟨tr2, hm2, hy⟩ := (ih2 sub2).2 hne2
    have hand0 : e1 &&& e2 = 0 := dj_and hd
    rcases Nat.le_total e1 e2 with hle | hle
    · have key := chkPair_spec full a top tbl hp e1 tr1 hm1 e2 tr2 hm2 hand0 hle x hx y hy
      refine ⟨fun ht => (key.1 ht).1, fun hn => ?_⟩
      obtain ⟨tr, hm, ha, _⟩ := key.2 hn
      exact ⟨tr, hm, ha⟩
    · have key := chkPair_spec full a top tbl hp e2 tr2 hm2 e1 tr1 hm1
        (by rw [Nat.and_comm]; exact hand0) hle y hy x hx
      rw [Nat.or_comm e2 e1, andT_comm full x y, orT_comm x y] at key
      refine ⟨fun ht => (key.1 ht).1, fun hn => ?_⟩
      obtain ⟨tr, hm, ha, _⟩ := key.2 hn
      exact ⟨tr, hm, ha⟩
  | mkor e1 e2 x y hd h1 h2 ih1 ih2 =>
    intro hsub
    have sub1 : ∀ i, e1.testBit i = true → top.testBit i = true :=
      fun i hi => hsub i (by rw [Nat.testBit_or, hi]; rfl)
    have sub2 : ∀ i, e2.testBit i = true → top.testBit i = true :=
      fun i hi => hsub i (by rw [Nat.testBit_or, hi, Bool.or_true])
    have hne1 : e1 ≠ top := by
      intro hc
      obtain ⟨j, hj⟩ := ro_bit full base e2 y h2
      exact hd j (by rw [hc]; exact sub2 j hj) hj
    have hne2 : e2 ≠ top := by
      intro hc
      obtain ⟨j, hj⟩ := ro_bit full base e1 x h1
      exact hd j hj (by rw [hc]; exact sub1 j hj)
    obtain ⟨tr1, hm1, hx⟩ := (ih1 sub1).2 hne1
    obtain ⟨tr2, hm2, hy⟩ := (ih2 sub2).2 hne2
    have hand0 : e1 &&& e2 = 0 := dj_and hd
    rcases Nat.le_total e1 e2 with hle | hle
    · have key := chkPair_spec full a top tbl hp e1 tr1 hm1 e2 tr2 hm2 hand0 hle x hx y hy
      refine ⟨fun ht => (key.1 ht).2, fun hn => ?_⟩
      obtain ⟨tr, hm, _, ho⟩ := key.2 hn
      exact ⟨tr, hm, ho⟩
    · have key := chkPair_spec full a top tbl hp e2 tr2 hm2 e1 tr1 hm1
        (by rw [Nat.and_comm]; exact hand0) hle y hy x hx
      rw [Nat.or_comm e2 e1, andT_comm full x y, orT_comm x y] at key
      refine ⟨fun ht => (key.1 ht).2, fun hn => ?_⟩
      obtain ⟨tr, hm, _, ho⟩ := key.2 hn
      exact ⟨tr, hm, ho⟩

def maskOf (vars : List ℕ) : ℕ := vars.foldr (fun v acc => 2 ^ v ||| acc) 0

theorem testBit_maskOf (i : ℕ) : ∀ vars : List ℕ, (maskOf vars).testBit i = true ↔ i ∈ vars := by
  intro vars
  induction vars with
  | nil => simp [maskOf]
  | cons v t ih =>
    rw [show maskOf (v :: t) = 2 ^ v ||| maskOf t from rfl, Nat.testBit_or, Bool.or_eq_true,
      Nat.testBit_two_pow, decide_eq_true_iff, ih, List.mem_cons]
    exact or_congr_left eq_comm

theorem main (n m full a top s : ℕ) (base vars : List ℕ) (tbl : List (ℕ × Tr))
    (hW : base.length = n + m)
    (hbase : ∀ (u : Fin n) (v : Fin m),
      PEqualNP.Represents.oneEach u v = base.map (fun t => t.testBit (m * u.val + v.val)))
    (hfull : full = 2 ^ (n * m) - 1)
    (hself : ∀ j, j < base.length → ∀ i, i < base.length → i ≠ j → indep n m i (base.getD j 0))
    (hvars : ∀ i ∈ vars, i < base.length ∧ ¬ indep n m i a)
    (hnd : vars.Nodup) (hs : vars.length = s + 1) (htop : top = maskOf vars)
    (hl : chkLeaf full a top base vars tbl = true)
    (hp : chkPair full a top tbl = true) :
    ¬ PEqualNP.Represents.RepSizeAtMost
      (fun (u : Fin n) (v : Fin m) => a.testBit (m * u.val + v.val)) s := by
  rintro ⟨C, hmono, hsize, hrep⟩
  have hfb : ∀ c, full.testBit c = decide (c < n * m) := by
    intro c
    rw [hfull]
    exact Nat.testBit_two_pow_sub_one _ _
  have hcell : ∀ u, u < n → ∀ v, v < m → m * u + v < n * m := by
    intro u hu v hv
    calc m * u + v < m * u + m := by omega
      _ = m * (u + 1) := by ring
      _ ≤ m * n := Nat.mul_le_mul_left m hu
      _ = n * m := Nat.mul_comm m n
  have hf : ∀ i, indep n m i full := by
    intro i
    by_cases h : i < n
    · rw [indep, if_pos h]
      intro v hv u hu _
      rw [hfb, decide_eq_true_iff]
      exact hcell u hu v hv
    · rw [indep, if_neg h]
      intro u hu v hv _
      rw [hfb, decide_eq_true_iff]
      exact hcell u hu v hv
  have hgates : ∀ g ∈ C.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    have h1 := (hmono g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    exact ⟨h1, (hmono g hg).2⟩
  have hev : ∀ (u : Fin n) (v : Fin m), C.eval (PEqualNP.Represents.oneEach u v)
      = ((tabs full C.gates base).getD C.output 0).testBit (m * u.val + v.val) := by
    intro u v
    have hc : full.testBit (m * u.val + v.val) = true := by
      rw [hfb, decide_eq_true_iff]
      exact hcell u.val u.isLt v.val v.isLt
    have h1 := wires_tabs full (m * u.val + v.val) hc C.gates base (fun g hg => (hgates g hg).1)
    unfold Circuit.eval Circuit.wires
    rw [hbase u v, h1]
    exact getD_tb _ _ _
  have hagree : ∀ u, u < n → ∀ v, v < m →
      ((tabs full C.gates base).getD C.output 0).testBit (m * u + v) = a.testBit (m * u + v) := by
    intro u hu v hv
    have h1 := hrep ⟨u, hu⟩ ⟨v, hv⟩
    rw [hev] at h1
    exact h1
  have hk : C.gates.length ≤ s := hsize
  obtain ⟨i0, hi0⟩ : ∃ i, i ∈ vars := by
    cases vars with
    | nil => simp at hs
    | cons x t => exact ⟨x, by simp⟩
  have hdep : ∀ i ∈ vars, ¬ indep n m i ((tabs full C.gates base).getD C.output 0) := by
    intro i hi hind
    exact (hvars i hi).2
      (indep_congr n m i _ a (by rw [← hW]; exact (hvars i hi).1) hagree hind)
  have ho : C.output < base.length + C.gates.length := by
    by_contra hcon
    have h0 : (tabs full C.gates base).getD C.output 0 = 0 :=
      List.getD_eq_default _ _ (by rw [tabs_length]; omega)
    have h1 := hdep i0 hi0
    rw [h0] at h1
    exact h1 (indep_zero n m i0)
  have hcnt := count n m full base hf hself C.gates hgates {C.output} (by
    intro w hw
    rw [Finset.mem_singleton] at hw
    rw [hw]
    exact ho)
  rw [Finset.singleton_biUnion, Finset.card_singleton] at hcnt
  have hvsub : vars.toFinset ⊆ sg n m base.length ((tabs full C.gates base).getD C.output 0) := by
    intro i hi
    rw [List.mem_toFinset] at hi
    rw [mem_sg]
    exact ⟨(hvars i hi).1, hdep i hi⟩
  have hvc : vars.toFinset.card = s + 1 := by rw [List.toFinset_card_of_nodup hnd, hs]
  have hc1 := Finset.card_le_card hvsub
  obtain ⟨E, hRO, _, hEc⟩ := hcnt.2 (by omega)
  have hro := hRO C.output (Finset.mem_singleton_self _)
  rw [Finset.singleton_biUnion] at hEc
  have hsgsub : sg n m base.length ((tabs full C.gates base).getD C.output 0)
      ⊆ bits base.length (E C.output) := by
    intro i hi
    rw [mem_sg] at hi
    rw [mem_bits]
    refine ⟨hi.1, ?_⟩
    by_contra hb
    exact hi.2 (ro_sig n m full base hf hself _ _ hro i hi.1 hb)
  have hbeq : vars.toFinset = bits base.length (E C.output) :=
    Finset.eq_of_subset_of_card_le (hvsub.trans hsgsub) (by omega)
  have hEtop : E C.output = top := by
    rw [htop]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Bool.eq_iff_iff, testBit_maskOf]
    constructor
    · intro hb
      have h1 : i ∈ bits base.length (E C.output) := by
        rw [mem_bits]
        exact ⟨ro_lt full base _ _ hro i hb, hb⟩
      rw [← hbeq, List.mem_toFinset] at h1
      exact h1
    · intro hi
      have h1 : i ∈ vars.toFinset := List.mem_toFinset.mpr hi
      rw [hbeq, mem_bits] at h1
      exact h1.2
  have hinv := inv full a top base vars tbl
    (by intro i hi; rw [htop, testBit_maskOf] at hi; exact hi) hl hp
    (E C.output) _ hro (by intro i hi; rw [← hEtop]; exact hi)
  apply hinv.1 hEtop
  apply Nat.eq_of_testBit_eq
  intro c
  rw [Nat.testBit_and, Nat.testBit_and, hfb]
  by_cases hc : c < n * m
  · have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h] at hc; simp at hc
      · exact h
    have h1 := hagree (c / m) (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hc)) (c % m)
      (Nat.mod_lt c hm)
    rw [Nat.div_add_mod] at h1
    rw [h1]
  · rw [decide_eq_false hc, Bool.and_false, Bool.and_false]

def indepB (n m i t : ℕ) : Bool :=
  if i < n then (List.range m).all fun v => (List.range n).all fun u =>
    !(t.testBit (m * i + v)) || t.testBit (m * u + v)
  else (List.range n).all fun u => (List.range m).all fun v =>
    !(t.testBit (m * u + (i - n))) || t.testBit (m * u + v)

theorem imp_bool (x y : Bool) : ((!x || y) = true) ↔ (x = true → y = true) := by
  cases x <;> cases y <;> simp

theorem indepB_iff (n m i t : ℕ) : indepB n m i t = true ↔ indep n m i t := by
  unfold indepB indep
  by_cases h : i < n
  · rw [if_pos h, if_pos h, List.all_eq_true]
    constructor
    · intro hh v hv u hu
      have h1 := hh v (List.mem_range.mpr hv)
      rw [List.all_eq_true] at h1
      exact (imp_bool _ _).mp (h1 u (List.mem_range.mpr hu))
    · intro hh v hv
      rw [List.all_eq_true]
      intro u hu
      exact (imp_bool _ _).mpr (hh v (List.mem_range.mp hv) u (List.mem_range.mp hu))
  · rw [if_neg h, if_neg h, List.all_eq_true]
    constructor
    · intro hh u hu v hv
      have h1 := hh u (List.mem_range.mpr hu)
      rw [List.all_eq_true] at h1
      exact (imp_bool _ _).mp (h1 v (List.mem_range.mpr hv))
    · intro hh u hu
      rw [List.all_eq_true]
      intro v hv
      exact (imp_bool _ _).mpr (hh u (List.mem_range.mp hu) v (List.mem_range.mp hv))

def chkSelf (n m : ℕ) (base : List ℕ) : Bool :=
  (List.range base.length).all fun j => (List.range base.length).all fun i =>
    i == j || indepB n m i (base.getD j 0)

def chkVars (n m a : ℕ) (base vars : List ℕ) : Bool :=
  vars.all fun i => decide (i < base.length) && !(indepB n m i a)

theorem main' (n m full a top s : ℕ) (base vars : List ℕ) (tbl : List (ℕ × Tr))
    (hW : base.length = n + m)
    (hbase : ∀ (u : Fin n) (v : Fin m),
      PEqualNP.Represents.oneEach u v = base.map (fun t => t.testBit (m * u.val + v.val)))
    (hfull : full = 2 ^ (n * m) - 1)
    (hself : chkSelf n m base = true)
    (hvars : chkVars n m a base vars = true)
    (hnd : vars.Nodup) (hs : vars.length = s + 1) (htop : top = maskOf vars)
    (hl : chkLeaf full a top base vars tbl = true)
    (hp : chkPair full a top tbl = true) :
    ¬ PEqualNP.Represents.RepSizeAtMost
      (fun (u : Fin n) (v : Fin m) => a.testBit (m * u.val + v.val)) s := by
  refine main n m full a top s base vars tbl hW hbase hfull ?_ ?_ hnd hs htop hl hp
  · intro j hj i hi hne
    unfold chkSelf at hself
    rw [List.all_eq_true] at hself
    have h1 := hself j (List.mem_range.mpr hj)
    rw [List.all_eq_true] at h1
    have h2 : (i == j || indepB n m i (base.getD j 0)) = true := h1 i (List.mem_range.mpr hi)
    rw [Bool.or_eq_true, beq_iff_eq] at h2
    rcases h2 with h2 | h2
    · exact absurd h2 hne
    · exact (indepB_iff _ _ _ _).mp h2
  · intro i hi
    unfold chkVars at hvars
    rw [List.all_eq_true] at hvars
    have h1 : (decide (i < base.length) && !(indepB n m i a)) = true := hvars i hi
    rw [Bool.and_eq_true, decide_eq_true_iff, Bool.not_eq_true'] at h1
    refine ⟨h1.1, fun hc => ?_⟩
    have h2 := (indepB_iff _ _ _ _).mpr hc
    rw [h1.2] at h2
    exact absurd h2 (by decide)

def o : Tr := Tr.nil

def f (v : ℕ) : Tr := Tr.node Tr.nil v Tr.nil

def b (l : Tr) (v : ℕ) (r : Tr) : Tr := Tr.node l v r

set_option maxRecDepth 100000 in
def tbl : List (ℕ × Tr) := [
  (4, f 31744),
  (8, f 1015808),
  (12, b (f 0) 1047552 o),
  (16, f 32505856),
  (20, b (f 0) 32537600 o),
  (24, b (f 0) 33521664 o),
  (28, b (b (f 0) 31744 o) 1015808 (b (f 32505856) 33553408 o)),
  (32, f 1082401),
  (36, b (f 1024) 1113121 o),
  (40, b (f 32768) 2065441 o),
  (44, b (b (b (f 0) 1024 o) 32768 (f 33792)) 64512 (b (f 1016832) 1082401 (f 2096161))),
  (48, b (f 1048576) 32539681 o),
  (52, b (b (b (f 0) 1024 o) 1048576 (f 1049600)) 1080320 (b (f 1082401) 32506880 (f 32570401))),
  (56, b (b (b (f 0) 32768 o) 1048576 (f 1081344)) 1082401 (b (f 2064384) 32538624 (f 33522721))),
  (60, b (b (b (b (f 0) 1024 (f 31744)) 32768 (b (f 33792) 64512 (f 1015808))) 1016832 (b (b (f 1048576) 1049600 (f 1080320)) 1081344 (b (f 1082368) 1082401 o))) 1113088 (b (b (b (f 1113121) 2064384 (f 2065408)) 2065441 (b (f 2096128) 32505856 o)) 32506880 (b (b (f 32538624) 32539648 (f 32539681)) 32570368 (b (f 33522688) 33553441 o)))),
  (64, f 2164802),
  (68, b (f 2048) 2194498 o),
  (72, b (f 65536) 3115074 o),
  (76, b (b (b (f 0) 2048 o) 65536 (f 67584)) 97280 (b (f 1017856) 2164802 (f 3144770))),
  (80, b (f 2097152) 32573506 o),
  (84, b (b (b (f 0) 2048 o) 2097152 (f 2099200)) 2128896 (b (f 2164802) 32507904 (f 32603202))),
  (88, b (b (b (f 0) 65536 o) 2097152 (f 2162688)) 2164802 (b (f 3112960) 32571392 (f 33523778))),
  (92, b (b (b (b (f 0) 2048 (f 31744)) 65536 (b (f 67584) 97280 (f 1015808))) 1017856 (b (b (f 2097152) 2099200 (f 2128896)) 2162688 (b (f 2164736) 2164802 o))) 2194432 (b (b (b (f 2194498) 3112960 (f 3115008)) 3115074 (b (f 3144704) 32505856 o)) 32507904 (b (b (f 32571392) 32573440 (f 32573506)) 32603136 (b (f 33523712) 33553474 o)))),
  (96, b (f 0) 3247203 o),
  (100, b (b (b (f 0) 1024 o) 2048 (f 3072)) 31744 (b (f 1084449) 2165826 (f 3275875))),
  (104, b (b (b (f 0) 32768 o) 65536 (f 98304)) 1015808 (b (f 1147937) 2197570 (f 4164707))),
  (108, b (b (b (b (b (f 0) 1024 o) 2048 (f 3072)) 31744 (b (f 32768) 33792 (f 34816))) 64512 (b (b (b (f 65536) 66560 o) 67584 (f 97280)) 98304 (b (f 101376) 130048 (f 1015808)))) 1016832 (b (b (b (b (f 1017856) 1018880 o) 1047552 (f 1082401)) 1084449 (b (f 1147937) 1149985 (f 1178657))) 2067489 (b (b (b (f 2164802) 2165826 o) 2197570 (f 2198594)) 2227266 (b (f 3116098) 3247203 (f 4193379))))),
  (112, b (b (b (f 0) 1048576 o) 2097152 (f 3145728)) 3179553 (b (f 3213378) 32505856 (f 32607331))),
  (116, b (b (b (b (b (f 0) 1024 o) 2048 (f 3072)) 31744 (b (f 1048576) 1049600 (f 1050624))) 1080320 (b (b (b (f 1082401) 1084449 o) 2097152 (f 2098176)) 2099200 (b (f 2128896) 2164802 (f 2165826)))) 3145728 (b (b (b (b (f 3148800) 3177472 o) 3179553 (f 3181601)) 3210273 (b (f 3213378) 3214402 (f 3243074))) 3247203 (b (b (b (f 32505856) 32506880 o) 32507904 (f 32508928)) 32537600 (b (f 32541729) 32574530 (f 32636003))))),
  (120, b (b (b (b (b (f 0) 32768 o) 65536 (f 98304)) 1015808 (b (f 1048576) 1081344 (f 1082401))) 1114112 (b (b (b (f 1147937) 2064384 o) 2097152 (f 2129920)) 2162688 (b (f 2164802) 2197570 (f 3112960)))) 3145728 (b (b (b (b (f 3179553) 3213378 o) 3244032 (f 3245089)) 3246146 (b (f 3247203) 4161536 (f 4162593))) 4163650 (b (b (b (f 32505856) 32538624 o) 32571392 (f 32604160)) 32605217 (b (f 32606274) 33521664 (f 33524835))))),
  (124, b (b (b (b (b (b (b (f 0) 1024 o) 2048 (f 3072)) 31744 (b (f 32768) 33792 (f 34816))) 64512 (b (b (f 65536) 66560 (f 67584)) 97280 (b (f 98304) 101376 (f 130048)))) 1015808 (b (b (b (b (f 1016832) 1017856 o) 1018880 (f 1047552)) 1048576 (b (f 1049600) 1050624 (f 1080320))) 1081344 (b (b (f 1082368) 1082401 (f 1083392)) 1084449 (b (f 1113088) 1113121 (f 1114112))))) 1115136 (b (b (b (b (b (f 1116160) 1145856 o) 1147937 (f 1149985)) 1178657 (b (f 2064384) 2065408 (f 2065441))) 2066432 (b (b (f 2067489) 2096128 (f 2097152)) 2098176 (b (f 2099200) 2128896 (f 2129920)))) 2130944 (b (b (b (b (f 2131968) 2161664 o) 2162688 (f 2163712)) 2164736 (b (f 2164802) 2165826 (f 2194432))) 2194498 (b (b (f 2197570) 2198594 (f 2227266)) 3112960 (b (f 3113984) 3115008 (f 3115074)))))) 3116098 (b (b (b (b (b (b (f 3144704) 3145728 o) 3148800 (f 3177472)) 3179553 (b (f 3181601) 3210273 (f 3213378))) 3214402 (b (b (f 3243074) 3244032 (f 3245089)) 3246146 (b (f 3247104) 3247137 (f 3247170)))) 3247203 (b (b (b (b (f 3275776) 3275809 o) 3275842 (f 3275875)) 4161536 (b (f 4162593) 4163650 (f 4164608))) 4164641 (b (b (f 4164674) 4164707 (f 4193280)) 4193313 (b (f 4193346) 32505856 (f 32506880))))) 32507904 (b (b (b (b (b (f 32508928) 32537600 o) 32538624 (f 32539648)) 32539681 (b (f 32540672) 32541729 (f 32570368))) 32571392 (b (b (f 32572416) 32573440 (f 32573506)) 32574530 (b (f 32603136) 32604160 (f 32605217)))) 32606274 (b (b (b (f 32607232) 32607265 (f 32607298)) 32607331 (b (f 32635904) 32635937 (f 32635970))) 33521664 (b (b (f 33522688) 33523712 (f 33524736)) 33524769 (b (f 33524802) 33553408 (f 33553507))))))),
  (128, f 4329604),
  (132, b (f 4096) 4357252 o),
  (136, b (f 131072) 5214340 o),
  (140, b (b (b (f 0) 4096 o) 131072 (f 135168)) 162816 (b (f 1019904) 4329604 (f 5241988))),
  (144, b (f 4194304) 32641156 o),
  (148, b (b (b (f 0) 4096 o) 4194304 (f 4198400)) 4226048 (b (f 4329604) 32509952 (f 32668804))),
  (152, b (b (b (f 0) 131072 o) 4194304 (f 4325376)) 4329604 (b (f 5210112) 32636928 (f 33525892))),
  (156, b (b (b (b (f 0) 4096 (f 31744)) 131072 (b (f 135168) 162816 (f 1015808))) 1019904 (b (b (f 4194304) 4198400 (f 4226048)) 4325376 (b (f 4329472) 4329604 o))) 4357120 (b (b (b (f 4357252) 5210112 (f 5214208)) 5214340 (b (f 5241856) 32505856 o)) 32509952 (b (b (f 32636928) 32641024 (f 32641156)) 32668672 (b (f 33525760) 33553540 o)))),
  (160, b (f 0) 5412005 o),
  (164, b (b (b (f 0) 1024 o) 4096 (f 5120)) 31744 (b (f 1086497) 4330628 (f 5438629))),
  (168, b (b (b (f 0) 32768 o) 131072 (f 163840)) 1015808 (b (f 1213473) 4362372 (f 6263973))),
  (172, b (b (b (b (b (f 0) 1024 o) 4096 (f 5120)) 31744 (b (f 32768) 33792 (f 36864))) 64512 (b (b (b (f 131072) 132096 o) 135168 (f 162816)) 163840 (b (f 168960) 195584 (f 1015808)))) 1016832 (b (b (b (b (f 1019904) 1020928 o) 1047552 (f 1082401)) 1086497 (b (f 1213473) 1217569 (f 1244193))) 2069537 (b (b (b (f 4329604) 4330628 o) 4362372 (f 4363396)) 4390020 (b (f 5215364) 5412005 (f 6290597))))),
  (176, b (b (b (f 0) 1048576 o) 4194304 (f 5242880)) 5276705 (b (f 5378180) 32505856 (f 32674981))),
  (180, b (b (b (b (b (f 0) 1024 o) 4096 (f 5120)) 31744 (b (f 1048576) 1049600 (f 1052672))) 1080320 (b (b (b (f 1082401) 1086497 o) 4194304 (f 4195328)) 4198400 (b (f 4226048) 4329604 (f 4330628)))) 5242880 (b (b (b (b (f 5248000) 5274624 o) 5276705 (f 5280801)) 5307425 (b (f 5378180) 5379204 (f 5405828))) 5412005 (b (b (b (f 32505856) 32506880 o) 32509952 (f 32510976)) 32537600 (b (f 32543777) 32642180 (f 32701605))))),
  (184, b (b (b (b (b (f 0) 32768 o) 131072 (f 163840)) 1015808 (b (f 1048576) 1081344 (f 1082401))) 1179648 (b (b (b (f 1213473) 2064384 o) 4194304 (f 4227072)) 4325376 (b (f 4329604) 4362372 (f 5210112)))) 5242880 (b (b (b (b (f 5276705) 5378180 o) 5406720 (f 5407777)) 5410948 (b (f 5412005) 6258688 (f 6259745))) 6262916 (b (b (b (f 32505856) 32538624 o) 32636928 (f 32669696)) 32670753 (b (f 32673924) 33521664 (f 33526949))))),
  (188, b (b (b (b (b (b (b (f 0) 1024 o) 4096 (f 5120)) 31744 (b (f 32768) 33792 (f 36864))) 64512 (b (b (f 131072) 132096 (f 135168)) 162816 (b (f 163840) 168960 (f 195584)))) 1015808 (b (b (b (b (f 1016832) 1019904 o) 1020928 (f 1047552)) 1048576 (b (f 1049600) 1052672 (f 1080320))) 1081344 (b (b (f 1082368) 1082401 (f 1085440)) 1086497 (b (f 1113088) 1113121 (f 1179648))))) 1180672 (b (b (b (b (b (f 1183744) 1211392 o) 1213473 (f 1217569)) 1244193 (b (f 2064384) 2065408 (f 2065441))) 2068480 (b (b (f 2069537) 2096128 (f 4194304)) 4195328 (b (f 4198400) 4226048 (f 4227072)))) 4228096 (b (b (b (b (f 4231168) 4258816 o) 4325376 (f 4326400)) 4329472 (b (f 4329604) 4330628 (f 4357120))) 4357252 (b (b (f 4362372) 4363396 (f 4390020)) 5210112 (b (f 5211136) 5214208 (f 5214340)))))) 5215364 (b (b (b (b (b (b (f 5241856) 5242880 o) 5248000 (f 5274624)) 5276705 (b (f 5280801) 5307425 (f 5378180))) 5379204 (b (b (f 5405828) 5406720 (f 5407777)) 5410948 (b (f 5411840) 5411873 (f 5411972)))) 5412005 (b (b (b (b (f 5438464) 5438497 o) 5438596 (f 5438629)) 6258688 (b (f 6259745) 6262916 (f 6263808))) 6263841 (b (b (f 6263940) 6263973 (f 6290432)) 6290465 (b (f 6290564) 32505856 (f 32506880))))) 32509952 (b (b (b (b (b (f 32510976) 32537600 o) 32538624 (f 32539648)) 32539681 (b (f 32542720) 32543777 (f 32570368))) 32636928 (b (b (f 32637952) 32641024 (f 32641156)) 32642180 (b (f 32668672) 32669696 (f 32670753)))) 32673924 (b (b (b (f 32674816) 32674849 (f 32674948)) 32674981 (b (f 32701440) 32701473 (f 32701572))) 33521664 (b (b (f 33522688) 33525760 (f 33526784)) 33526817 (b (f 33526916) 33553408 (f 33553573))))))),
  (192, b (f 0) 6494406 o),
  (196, b (b (b (f 0) 2048 o) 4096 (f 6144)) 31744 (b (f 2168898) 4331652 (f 6520006))),
  (200, b (b (b (f 0) 65536 o) 131072 (f 196608)) 1015808 (b (f 2295874) 4395140 (f 7313606))),
  (204, b (b (b (b (b (f 0) 2048 o) 4096 (f 6144)) 31744 (b (f 65536) 67584 (f 69632))) 97280 (b (b (b (f 131072) 133120 o) 135168 (f 162816)) 196608 (b (f 202752) 228352 (f 1015808)))) 1017856 (b (b (b (b (f 1019904) 1021952 o) 1047552 (f 2164802)) 2168898 (b (f 2295874) 2299970 (f 2325570))) 3119170 (b (b (b (f 4329604) 4331652 o) 4395140 (f 4397188)) 4422788 (b (f 5216388) 6494406 (f 7339206))))),
  (208, b (b (b (f 0) 2097152 o) 4194304 (f 6291456)) 6359106 (b (f 6426756) 32505856 (f 32708806))),
  (212, b (b (b (b (b (f 0) 2048 o) 4096 (f 6144)) 31744 (b (f 2097152) 2099200 (f 2101248))) 2128896 (b (b (b (f 2164802) 2168898 o) 4194304 (f 4196352)) 4198400 (b (f 4226048) 4329604 (f 4331652)))) 6291456 (b (b (b (b (f 6297600) 6323200 o) 6359106 (f 6363202)) 6388802 (b (f 6426756) 6428804 (f 6454404))) 6494406 (b (b (b (f 32505856) 32507904 o) 32509952 (f 32512000)) 32537600 (b (f 32577602) 32643204 (f 32734406))))),
  (216, b (b (b (b (b (f 0) 65536 o) 131072 (f 196608)) 1015808 (b (f 2097152) 2162688 (f 2164802))) 2228224 (b (b (b (f 2295874) 3112960 o) 4194304 (f 4259840)) 4325376 (b (f 4329604) 4395140 (f 5210112)))) 6291456 (b (b (b (b (f 6359106) 6426756 o) 6488064 (f 6490178)) 6492292 (b (f 6494406) 7307264 (f 7309378))) 7311492 (b (b (b (f 32505856) 32571392 o) 32636928 (f 32702464)) 32704578 (b (f 32706692) 33521664 (f 33528006))))),
  (220, b (b (b (b (b (b (b (f 0) 2048 o) 4096 (f 6144)) 31744 (b (f 65536) 67584 (f 69632))) 97280 (b (b (f 131072) 133120 (f 135168)) 162816 (b (f 196608) 202752 (f 228352)))) 1015808 (b (b (b (b (f 1017856) 1019904 o) 1021952 (f 1047552)) 2097152 (b (f 2099200) 2101248 (f 2128896))) 2162688 (b (b (f 2164736) 2164802 (f 2166784)) 2168898 (b (f 2194432) 2194498 (f 2228224))))) 2230272 (b (b (b (b (b (f 2232320) 2259968 o) 2295874 (f 2299970)) 2325570 (b (f 3112960) 3115008 (f 3115074))) 3117056 (b (b (f 3119170) 3144704 (f 4194304)) 4196352 (b (f 4198400) 4226048 (f 4259840)))) 4261888 (b (b (b (b (f 4263936) 4291584 o) 4325376 (f 4327424)) 4329472 (b (f 4329604) 4331652 (f 4357120))) 4357252 (b (b (f 4395140) 4397188 (f 4422788)) 5210112 (b (f 5212160) 5214208 (f 5214340)))))) 5216388 (b (b (b (b (b (b (f 5241856) 6291456 o) 6297600 (f 6323200)) 6359106 (b (f 6363202) 6388802 (f 6426756))) 6428804 (b (b (f 6454404) 6488064 (f 6490178)) 6492292 (b (f 6494208) 6494274 (f 6494340)))) 6494406 (b (b (b (b (f 6519808) 6519874 o) 6519940 (f 6520006)) 7307264 (b (f 7309378) 7311492 (f 7313408))) 7313474 (b (b (f 7313540) 7313606 (f 7339008)) 7339074 (b (f 7339140) 32505856 (f 32507904))))) 32509952 (b (b (b (b (b (f 32512000) 32537600 o) 32571392 (f 32573440)) 32573506 (b (f 32575488) 32577602 (f 32603136))) 32636928 (b (b (f 32638976) 32641024 (f 32641156)) 32643204 (b (f 32668672) 32702464 (f 32704578)))) 32706692 (b (b (b (f 32708608) 32708674 (f 32708740)) 32708806 (b (f 32734208) 32734274 (f 32734340))) 33521664 (b (b (f 33523712) 33525760 (f 33527808)) 33527874 (b (f 33527940) 33553408 (f 33553606))))))),
  (224, b (b (f 0) 1082401 o) 2164802 (b (f 4329604) 7576807 o)),
  (228, b (b (b (b (f 0) 1024 (f 2048)) 3072 (b (f 4096) 5120 (f 6144))) 7168 (b (b (f 31744) 1082401 (f 1084449)) 1086497 (b (f 1088545) 1113121 o))) 2164802 (b (b (b (f 2165826) 2168898 (f 2169922)) 2194498 (b (f 3251299) 4329604 o)) 4330628 (b (b (f 4331652) 4332676 (f 4357252)) 5414053 (b (f 6495430) 7601383 o)))),
  (232, b (b (b (b (f 0) 32768 (f 65536)) 98304 (b (f 131072) 163840 (f 196608))) 229376 (b (b (f 1015808) 1082401 (f 1147937)) 1213473 (b (f 1279009) 2065441 o))) 2164802 (b (b (b (f 2197570) 2295874 (f 2328642)) 3115074 (b (f 3378275) 4329604 o)) 4362372 (b (b (f 4395140) 4427908 (f 5214340)) 5477541 (b (f 6527174) 8363239 o)))),
  (236, b (b (b (b (b (b (b (f 0) 1024 o) 2048 (f 3072)) 4096 (b (f 5120) 6144 (f 7168))) 31744 (b (b (f 32768) 33792 (f 34816)) 36864 (b (f 38912) 64512 (f 65536)))) 66560 (b (b (b (b (f 67584) 69632 o) 70656 (f 97280)) 98304 (b (f 101376) 102400 (f 130048))) 131072 (b (b (f 132096) 133120 (f 134144)) 135168 (b (f 162816) 163840 (f 165888))))) 168960 (b (b (b (b (b (f 195584) 196608 o) 197632 (f 202752)) 228352 (b (f 229376) 236544 (f 261120))) 1015808 (b (b (f 1016832) 1017856 (f 1018880)) 1019904 (b (f 1020928) 1021952 (f 1022976)))) 1047552 (b (b (b (b (f 1082401) 1084449 o) 1086497 (f 1088545)) 1113121 (b (f 1147937) 1149985 (f 1152033))) 1178657 (b (b (f 1213473) 1215521 (f 1217569)) 1244193 (b (f 1279009) 1285153 (f 1309729)))))) 2065441 (b (b (b (b (b (b (f 2067489) 2069537 o) 2071585 (f 2096161)) 2164802 (b (f 2165826) 2168898 (f 2169922))) 2194498 (b (b (f 2197570) 2198594 (f 2201666)) 2227266 (b (f 2295874) 2296898 (f 2299970)))) 2325570 (b (b (b (b (f 2328642) 2333762 o) 2358338 (f 3115074)) 3116098 (b (f 3119170) 3120194 (f 3144770))) 3247203 (b (b (f 3251299) 3378275 (f 3382371)) 3406947 (b (f 4168803) 4329604 (f 4330628))))) 4331652 (b (b (b (b (b (f 4332676) 4357252 o) 4362372 (f 4363396)) 4364420 (b (f 4390020) 4395140 (f 4396164))) 4397188 (b (b (f 4422788) 4427908 (f 4430980)) 4455556 (b (f 5214340) 5215364 (f 5216388)))) 5217412 (b (b (b (f 5241988) 5412005 (f 5414053)) 5477541 (b (f 5479589) 5504165 (f 6266021))) 6494406 (b (b (f 6495430) 6527174 (f 6528198)) 6552774 (b (f 7314630) 7576807 (f 8387815))))))),
  (240, b (b (b (b (f 0) 1048576 (f 1082401)) 2097152 (b (f 2164802) 3145728 (f 3179553))) 3213378 (b (b (f 4194304) 4329604 (f 5242880)) 5276705 (b (f 5378180) 6291456 o))) 6359106 (b (b (b (f 6426756) 7340032 (f 7373857)) 7407682 (b (f 7441507) 7475332 o)) 7509157 (b (b (f 7542982) 32505856 (f 32539681)) 32573506 (b (f 32641156) 32742631 o)))),
  (244, b (b (b (b (b (b (b (f 0) 1024 o) 2048 (f 3072)) 4096 (b (f 5120) 6144 (f 7168))) 31744 (b (b (f 1048576) 1049600 (f 1050624)) 1052672 (b (f 1054720) 1080320 (f 1082401)))) 1084449 (b (b (b (b (f 1086497) 1088545 o) 1113121 (f 2097152)) 2098176 (b (f 2099200) 2101248 (f 2102272))) 2128896 (b (b (f 2164802) 2165826 (f 2168898)) 2169922 (b (f 2194498) 3145728 (f 3148800))))) 3149824 (b (b (b (b (b (f 3177472) 3179553 o) 3181601 (f 3183649)) 3210273 (b (f 3213378) 3214402 (f 3217474))) 3243074 (b (b (f 3247203) 3251299 (f 4194304)) 4195328 (b (f 4196352) 4197376 (f 4198400)))) 4226048 (b (b (b (b (f 4329604) 4330628 o) 4331652 (f 4332676)) 4357252 (b (f 5242880) 5244928 (f 5248000))) 5274624 (b (b (f 5276705) 5278753 (f 5280801)) 5307425 (b (f 5378180) 5379204 (f 5380228)))))) 5405828 (b (b (b (b (b (b (f 5412005) 5414053 o) 6291456 (f 6292480)) 6297600 (b (f 6323200) 6359106 (f 6360130))) 6363202 (b (b (f 6388802) 6426756 (f 6427780)) 6428804 (b (f 6454404) 6494406 (f 6495430)))) 7340032 (b (b (b (b (f 7347200) 7371776 o) 7373857 (f 7380001)) 7404577 (b (f 7407682) 7412802 (f 7437378))) 7441507 (b (b (f 7445603) 7470179 (f 7475332)) 7478404 (b (f 7502980) 7509157 (f 7511205))))) 7535781 (b (b (b (b (b (f 7542982) 7544006 o) 7568582 (f 7576807)) 32505856 (b (f 32506880) 32507904 (f 32508928))) 32509952 (b (b (f 32510976) 32512000 (f 32513024)) 32537600 (b (f 32539681) 32541729 (f 32543777)))) 32545825 (b (b (b (f 32570401) 32573506 (f 32574530)) 32577602 (b (f 32578626) 32603202 (f 32611427))) 32641156 (b (b (f 32642180) 32643204 (f 32644228)) 32668804 (b (f 32677029) 32709830 (f 32767207))))))),
  (248, b (b (b (b (b (b (b (f 0) 32768 o) 65536 (f 98304)) 131072 (b (f 163840) 196608 (f 229376))) 1015808 (b (b (f 1048576) 1081344 (f 1082401)) 1114112 (b (f 1147937) 1179648 (f 1213473)))) 1245184 (b (b (b (b (f 1279009) 2064384 o) 2065441 (f 2097152)) 2129920 (b (f 2162688) 2164802 (f 2197570))) 2228224 (b (b (f 2260992) 2295874 (f 2328642)) 3112960 (b (f 3115074) 3145728 (f 3179553))))) 3213378 (b (b (b (b (b (f 3244032) 3245089 o) 3246146 (f 3247203)) 3276800 (b (f 3310625) 3344450 (f 3378275))) 4161536 (b (b (f 4162593) 4163650 (f 4194304)) 4227072 (b (f 4259840) 4292608 (f 4325376)))) 4329604 (b (b (b (b (f 4362372) 4395140 o) 4427908 (f 5210112)) 5214340 (b (f 5242880) 5276705 (f 5308416))) 5342241 (b (b (f 5378180) 5406720 (f 5407777)) 5410948 (b (f 5412005) 5443716 (f 5477541)))))) 6258688 (b (b (b (b (b (b (f 6259745) 6262916 o) 6291456 (f 6324224)) 6359106 (b (f 6391874) 6426756 (f 6459524))) 6488064 (b (b (f 6490178) 6492292 (f 6494406)) 6527174 (b (f 7307264) 7309378 (f 7311492)))) 7340032 (b (b (b (b (f 7373857) 7407682 o) 7441507 (f 7475332)) 7509157 (b (f 7542982) 7569408 (f 7570465))) 7571522 (b (b (f 7572579) 7573636 (f 7574693)) 7575750 (b (f 7576807) 8355840 (f 8356897))))) 8357954 (b (b (b (b (b (f 8359011) 8360068 o) 8361125 (f 8362182)) 32505856 (b (f 32538624) 32539681 (f 32571392))) 32573506 (b (b (f 32604160) 32605217 (f 32606274)) 32636928 (b (f 32641156) 32669696 (f 32670753)))) 32673924 (b (b (b (f 32702464) 32704578 (f 32706692)) 32735232 (b (f 32736289) 32737346 (f 32738403))) 32739460 (b (b (f 32740517) 32741574 (f 33521664)) 33522721 (b (f 33523778) 33525892 (f 33529063))))))),
  (252, b (b (b (b (b (b (b (b (b (f 0) 1024 o) 2048 (f 3072)) 4096 (b (b (f 5120) 6144 o) 7168 (f 31744))) 32768 (b (b (b (f 33792) 34816 o) 36864 (f 38912)) 64512 (b (f 65536) 66560 (f 67584)))) 69632 (b (b (b (b (f 70656) 97280 o) 98304 (f 101376)) 102400 (b (f 130048) 131072 (f 132096))) 133120 (b (b (b (f 134144) 135168 o) 162816 (f 163840)) 165888 (b (f 168960) 195584 (f 196608))))) 197632 (b (b (b (b (b (f 202752) 228352 o) 229376 (f 236544)) 261120 (b (f 1015808) 1016832 (f 1017856))) 1018880 (b (b (b (f 1019904) 1020928 o) 1021952 (f 1022976)) 1047552 (b (f 1048576) 1049600 (f 1050624)))) 1052672 (b (b (b (b (f 1054720) 1080320 o) 1081344 (f 1082368)) 1082401 (b (f 1083392) 1084449 (f 1085440))) 1086497 (b (b (b (f 1087488) 1088545 o) 1113088 (f 1113121)) 1114112 (b (f 1115136) 1116160 (f 1118208)))))) 1145856 (b (b (b (b (b (b (f 1147937) 1149985 o) 1152033 (f 1178657)) 1179648 (b (f 1180672) 1181696 (f 1183744))) 1211392 (b (b (b (f 1213473) 1215521 o) 1217569 (f 1244193)) 1245184 (b (f 1246208) 1251328 (f 1276928)))) 1279009 (b (b (b (b (f 1285153) 1309729 o) 2064384 (f 2065408)) 2065441 (b (f 2066432) 2067489 (f 2068480))) 2069537 (b (b (b (f 2070528) 2071585 o) 2096128 (f 2096161)) 2097152 (b (f 2098176) 2099200 (f 2101248))))) 2102272 (b (b (b (b (b (f 2128896) 2129920 o) 2130944 (f 2131968)) 2134016 (b (f 2161664) 2162688 (f 2163712))) 2164736 (b (b (b (f 2164802) 2165826 o) 2166784 (f 2167808)) 2168898 (b (f 2169922) 2194432 (f 2194498)))) 2197570 (b (b (b (b (f 2198594) 2201666 o) 2227266 (f 2228224)) 2229248 (b (f 2230272) 2232320 (f 2259968))) 2260992 (b (b (b (f 2263040) 2266112 o) 2292736 (f 2295874)) 2296898 (b (f 2299970) 2325570 (f 2328642))))))) 2333762 (b (b (b (b (b (b (b (f 2358338) 3112960 o) 3113984 (f 3115008)) 3115074 (b (b (f 3116098) 3117056 o) 3118080 (f 3119170))) 3120194 (b (b (b (f 3144704) 3144770 o) 3145728 (f 3148800)) 3149824 (b (f 3177472) 3179553 (f 3181601)))) 3183649 (b (b (b (b (f 3210273) 3213378 o) 3214402 (f 3217474)) 3243074 (b (f 3244032) 3245089 (f 3246146))) 3247104 (b (b (b (f 3247137) 3247170 o) 3247203 (f 3248128)) 3249185 (b (f 3250242) 3251299 (f 3275776))))) 3275809 (b (b (b (b (b (f 3275842) 3275875 o) 3276800 (f 3279872)) 3280896 (b (f 3308544) 3310625 (f 3312673))) 3314721 (b (b (b (f 3341345) 3344450 o) 3345474 (f 3348546)) 3374146 (b (f 3378275) 3382371 (f 3406947)))) 4161536 (b (b (b (b (f 4162593) 4163650 o) 4164608 (f 4164641)) 4164674 (b (f 4164707) 4165632 (f 4166689))) 4167746 (b (b (b (f 4168803) 4193280 o) 4193313 (f 4193346)) 4194304 (b (f 4195328) 4196352 (f 4197376)))))) 4198400 (b (b (b (b (b (b (f 4226048) 4227072 o) 4228096 (f 4229120)) 4231168 (b (f 4258816) 4259840 (f 4260864))) 4261888 (b (b (b (f 4263936) 4291584 o) 4292608 (f 4295680)) 4296704 (b (f 4324352) 4325376 (f 4326400)))) 4327424 (b (b (b (b (f 4328448) 4329472 o) 4329604 (f 4330628)) 4331652 (b (f 4332676) 4357120 (f 4357252))) 4362372 (b (b (b (f 4363396) 4364420 o) 4390020 (f 4395140)) 4396164 (b (f 4397188) 4422788 (f 4427908))))) 4430980 (b (b (b (b (b (f 4455556) 5210112 o) 5211136 (f 5212160)) 5213184 (b (f 5214208) 5214340 (f 5215364))) 5216388 (b (b (b (f 5217412) 5241856 o) 5241988 (f 5242880)) 5244928 (b (f 5248000) 5274624 (f 5276705)))) 5278753 (b (b (b (b (f 5280801) 5307425 o) 5308416 (f 5310464)) 5313536 (b (f 5340160) 5342241 (f 5344289))) 5346337 (b (b (b (f 5372961) 5378180 o) 5379204 (f 5380228)) 5405828 (b (f 5406720) 5407777 (f 5408768)))))))) 5409825 (b (b (b (b (b (b (b (b (f 5410948) 5411840 o) 5411873 (f 5411972)) 5412005 (b (b (f 5412996) 5414053 o) 5438464 (f 5438497))) 5438596 (b (b (b (f 5438629) 5443716 o) 5444740 (f 5445764)) 5471364 (b (f 5477541) 5479589 (f 5504165)))) 6258688 (b (b (b (b (f 6259745) 6260736 o) 6261793 (f 6262916)) 6263808 (b (f 6263841) 6263940 (f 6263973))) 6264964 (b (b (b (f 6266021) 6290432 o) 6290465 (f 6290564)) 6291456 (b (f 6292480) 6297600 (f 6323200))))) 6324224 (b (b (b (b (b (f 6325248) 6330368 o) 6355968 (f 6359106)) 6360130 (b (f 6363202) 6388802 (f 6391874))) 6392898 (b (b (b (f 6395970) 6421570 o) 6426756 (f 6427780)) 6428804 (b (f 6454404) 6459524 (f 6460548)))) 6461572 (b (b (b (b (f 6487172) 6488064 o) 6489088 (f 6490178)) 6491202 (b (f 6492292) 6493316 (f 6494208))) 6494274 (b (b (b (f 6494340) 6494406 o) 6495430 (f 6519808)) 6519874 (b (f 6519940) 6520006 (f 6527174)))))) 6528198 (b (b (b (b (b (b (f 6552774) 7307264 o) 7308288 (f 7309378)) 7310402 (b (f 7311492) 7312516 (f 7313408))) 7313474 (b (b (b (f 7313540) 7313606 o) 7314630 (f 7339008)) 7339074 (b (f 7339140) 7340032 (f 7347200)))) 7371776 (b (b (b (b (f 7373857) 7380001 o) 7404577 (f 7407682)) 7412802 (b (f 7437378) 7441507 (f 7445603))) 7470179 (b (b (b (f 7475332) 7478404 o) 7502980 (f 7509157)) 7511205 (b (f 7535781) 7542982 (f 7544006))))) 7568582 (b (b (b (b (b (f 7569408) 7570465 o) 7571522 (f 7572579)) 7573636 (b (f 7574693) 7575750 (f 7576576))) 7576609 (b (b (b (f 7576642) 7576675 o) 7576708 (f 7576741)) 7576774 (b (f 7576807) 7601152 (f 7601185)))) 7601218 (b (b (b (b (f 7601251) 7601284 o) 7601317 (f 7601350)) 7601383 (b (f 8355840) 8356897 (f 8357954))) 8359011 (b (b (b (f 8360068) 8361125 o) 8362182 (f 8363008)) 8363041 (b (f 8363074) 8363107 (f 8363140))))))) 8363173 (b (b (b (b (b (b (b (f 8363206) 8363239 o) 8387584 (f 8387617)) 8387650 (b (f 8387683) 8387716 (f 8387749))) 8387782 (b (b (b (f 32505856) 32506880 o) 32507904 (f 32508928)) 32509952 (b (f 32510976) 32512000 (f 32513024)))) 32537600 (b (b (b (b (f 32538624) 32539648 o) 32539681 (f 32540672)) 32541729 (b (f 32542720) 32543777 (f 32544768))) 32545825 (b (b (b (f 32570368) 32570401 o) 32571392 (f 32572416)) 32573440 (b (f 32573506) 32574530 (f 32575488))))) 32576512 (b (b (b (b (b (f 32577602) 32578626 o) 32603136 (f 32603202)) 32604160 (b (f 32605217) 32606274 (f 32607232))) 32607265 (b (b (b (f 32607298) 32607331 o) 32608256 (f 32609313)) 32610370 (b (f 32611427) 32635904 (f 32635937)))) 32635970 (b (b (b (b (f 32636928) 32637952 o) 32638976 (f 32640000)) 32641024 (b (f 32641156) 32642180 (f 32643204))) 32644228 (b (b (b (f 32668672) 32668804 o) 32669696 (f 32670753)) 32671744 (b (f 32672801) 32673924 (f 32674816)))))) 32674849 (b (b (b (b (b (b (f 32674948) 32674981 o) 32675972 (f 32677029)) 32701440 (b (f 32701473) 32701572 (f 32702464))) 32703488 (b (b (b (f 32704578) 32705602 o) 32706692 (f 32707716)) 32708608 (b (f 32708674) 32708740 (f 32708806)))) 32709830 (b (b (b (b (f 32734208) 32734274 o) 32734340 (f 32735232)) 32736289 (b (f 32737346) 32738403 (f 32739460))) 32740517 (b (b (b (f 32741574) 32742400 o) 32742433 (f 32742466)) 32742499 (b (f 32742532) 32742565 (f 32742598))))) 32742631 (b (b (b (b (b (f 32766976) 32767009 o) 32767042 (f 32767075)) 32767108 (b (f 32767141) 32767174 (f 33521664))) 33522688 (b (b (b (f 33522721) 33523712 o) 33523778 (f 33524736)) 33524769 (b (f 33524802) 33525760 (f 33525892)))) 33526784 (b (b (b (b (f 33526817) 33526916 o) 33527808 (f 33527874)) 33527940 (b (f 33528832) 33528865 (f 33528898))) 33528931 (b (b (b (f 33528964) 33528997 o) 33529030 (f 33553408)) 33553441 (b (f 33553474) 33553540 (f 33553639))))))))),
  (256, f 8659208),
  (260, b (f 8192) 8682760 o),
  (264, b (f 262144) 9412872 o),
  (268, b (b (b (f 0) 8192 o) 262144 (f 270336)) 293888 (b (f 1024000) 8659208 (f 9436424))),
  (272, b (f 8388608) 32776456 o),
  (276, b (b (b (f 0) 8192 o) 8388608 (f 8396800)) 8420352 (b (f 8659208) 32514048 (f 32800008))),
  (280, b (b (b (f 0) 262144 o) 8388608 (f 8650752)) 8659208 (b (f 9404416) 32768000 (f 33530120))),
  (284, b (b (b (b (f 0) 8192 (f 31744)) 262144 (b (f 270336) 293888 (f 1015808))) 1024000 (b (b (f 8388608) 8396800 (f 8420352)) 8650752 (b (f 8658944) 8659208 o))) 8682496 (b (b (b (f 8682760) 9404416 (f 9412608)) 9412872 (b (f 9436160) 32505856 o)) 32514048 (b (b (f 32768000) 32776192 (f 32776456)) 32799744 (b (f 33529856) 33553672 o)))),
  (288, b (f 0) 9741609 o),
  (292, b (b (b (f 0) 1024 o) 8192 (f 9216)) 31744 (b (f 1090593) 8660232 (f 9764137))),
  (296, b (b (b (f 0) 32768 o) 262144 (f 294912)) 1015808 (b (f 1344545) 8691976 (f 10462505))),
  (300, b (b (b (b (b (f 0) 1024 o) 8192 (f 9216)) 31744 (b (f 32768) 33792 (f 40960))) 64512 (b (b (b (f 262144) 263168 o) 270336 (f 293888)) 294912 (b (f 304128) 326656 (f 1015808)))) 1016832 (b (b (b (b (f 1024000) 1025024 o) 1047552 (f 1082401)) 1090593 (b (f 1344545) 1352737 (f 1375265))) 2073633 (b (b (b (f 8659208) 8660232 o) 8691976 (f 8693000)) 8715528 (b (f 9413896) 9741609 (f 10485033))))),
  (304, b (b (b (f 0) 1048576 o) 8388608 (f 9437184)) 9471009 (b (f 9707784) 32505856 (f 32810281))),
  (308, b (b (b (b (b (f 0) 1024 o) 8192 (f 9216)) 31744 (b (f 1048576) 1049600 (f 1056768))) 1080320 (b (b (b (f 1082401) 1090593 o) 8388608 (f 8389632)) 8396800 (b (f 8420352) 8659208 (f 8660232)))) 9437184 (b (b (b (b (f 9446400) 9468928 o) 9471009 (f 9479201)) 9501729 (b (f 9707784) 9708808 (f 9731336))) 9741609 (b (b (b (f 32505856) 32506880 o) 32514048 (f 32515072)) 32537600 (b (f 32547873) 32777480 (f 32832809))))),
  (312, b (b (b (b (b (f 0) 32768 o) 262144 (f 294912)) 1015808 (b (f 1048576) 1081344 (f 1082401))) 1310720 (b (b (b (f 1344545) 2064384 o) 8388608 (f 8421376)) 8650752 (b (f 8659208) 8691976 (f 9404416)))) 9437184 (b (b (b (b (f 9471009) 9707784 o) 9732096 (f 9733153)) 9740552 (b (f 9741609) 10452992 (f 10454049))) 10461448 (b (b (b (f 32505856) 32538624 o) 32768000 (f 32800768)) 32801825 (b (f 32809224) 33521664 (f 33531177))))),
  (316, b (b (b (b (b (b (b (f 0) 1024 o) 8192 (f 9216)) 31744 (b (f 32768) 33792 (f 40960))) 64512 (b (b (f 262144) 263168 (f 270336)) 293888 (b (f 294912) 304128 (f 326656)))) 1015808 (b (b (b (b (f 1016832) 1024000 o) 1025024 (f 1047552)) 1048576 (b (f 1049600) 1056768 (f 1080320))) 1081344 (b (b (f 1082368) 1082401 (f 1089536)) 1090593 (b (f 1113088) 1113121 (f 1310720))))) 1311744 (b (b (b (b (b (f 1318912) 1342464 o) 1344545 (f 1352737)) 1375265 (b (f 2064384) 2065408 (f 2065441))) 2072576 (b (b (f 2073633) 2096128 (f 8388608)) 8389632 (b (f 8396800) 8420352 (f 8421376)))) 8422400 (b (b (b (b (f 8429568) 8453120 o) 8650752 (f 8651776)) 8658944 (b (f 8659208) 8660232 (f 8682496))) 8682760 (b (b (f 8691976) 8693000 (f 8715528)) 9404416 (b (f 9405440) 9412608 (f 9412872)))))) 9413896 (b (b (b (b (b (b (f 9436160) 9437184 o) 9446400 (f 9468928)) 9471009 (b (f 9479201) 9501729 (f 9707784))) 9708808 (b (b (f 9731336) 9732096 (f 9733153)) 9740552 (b (f 9741312) 9741345 (f 9741576)))) 9741609 (b (b (b (b (f 9763840) 9763873 o) 9764104 (f 9764137)) 10452992 (b (f 10454049) 10461448 (f 10462208))) 10462241 (b (b (f 10462472) 10462505 (f 10484736)) 10484769 (b (f 10485000) 32505856 (f 32506880))))) 32514048 (b (b (b (b (b (f 32515072) 32537600 o) 32538624 (f 32539648)) 32539681 (b (f 32546816) 32547873 (f 32570368))) 32768000 (b (b (f 32769024) 32776192 (f 32776456)) 32777480 (b (f 32799744) 32800768 (f 32801825)))) 32809224 (b (b (b (f 32809984) 32810017 (f 32810248)) 32810281 (b (f 32832512) 32832545 (f 32832776))) 33521664 (b (b (f 33522688) 33529856 (f 33530880)) 33530913 (b (f 33531144) 33553408 (f 33553705))))))),
  (320, b (f 0) 10824010 o),
  (324, b (b (b (f 0) 2048 o) 8192 (f 10240)) 31744 (b (f 2172994) 8661256 (f 10845514))),
  (328, b (b (b (f 0) 65536 o) 262144 (f 327680)) 1015808 (b (f 2426946) 8724744 (f 11512138))),
  (332, b (b (b (b (b (f 0) 2048 o) 8192 (f 10240)) 31744 (b (f 65536) 67584 (f 73728))) 97280 (b (b (b (f 262144) 264192 o) 270336 (f 293888)) 327680 (b (f 337920) 359424 (f 1015808)))) 1017856 (b (b (b (b (f 1024000) 1026048 o) 1047552 (f 2164802)) 2172994 (b (f 2426946) 2435138 (f 2456642))) 3123266 (b (b (b (f 8659208) 8661256 o) 8724744 (f 8726792)) 8748296 (b (f 9414920) 10824010 (f 11533642))))),
  (336, b (b (b (f 0) 2097152 o) 8388608 (f 10485760)) 10553410 (b (f 10756360) 32505856 (f 32844106))),
  (340, b (b (b (b (b (f 0) 2048 o) 8192 (f 10240)) 31744 (b (f 2097152) 2099200 (f 2105344))) 2128896 (b (b (b (f 2164802) 2172994 o) 8388608 (f 8390656)) 8396800 (b (f 8420352) 8659208 (f 8661256)))) 10485760 (b (b (b (b (f 10496000) 10517504 o) 10553410 (f 10561602)) 10583106 (b (f 10756360) 10758408 (f 10779912))) 10824010 (b (b (b (f 32505856) 32507904 o) 32514048 (f 32516096)) 32537600 (b (f 32581698) 32778504 (f 32865610))))),
  (344, b (b (b (b (b (f 0) 65536 o) 262144 (f 327680)) 1015808 (b (f 2097152) 2162688 (f 2164802))) 2359296 (b (b (b (f 2426946) 3112960 o) 8388608 (f 8454144)) 8650752 (b (f 8659208) 8724744 (f 9404416)))) 10485760 (b (b (b (b (f 10553410) 10756360 o) 10813440 (f 10815554)) 10821896 (b (f 10824010) 11501568 (f 11503682))) 11510024 (b (b (b (f 32505856) 32571392 o) 32768000 (f 32833536)) 32835650 (b (f 32841992) 33521664 (f 33532234))))),
  (348, b (b (b (b (b (b (b (f 0) 2048 o) 8192 (f 10240)) 31744 (b (f 65536) 67584 (f 73728))) 97280 (b (b (f 262144) 264192 (f 270336)) 293888 (b (f 327680) 337920 (f 359424)))) 1015808 (b (b (b (b (f 1017856) 1024000 o) 1026048 (f 1047552)) 2097152 (b (f 2099200) 2105344 (f 2128896))) 2162688 (b (b (f 2164736) 2164802 (f 2170880)) 2172994 (b (f 2194432) 2194498 (f 2359296))))) 2361344 (b (b (b (b (b (f 2367488) 2391040 o) 2426946 (f 2435138)) 2456642 (b (f 3112960) 3115008 (f 3115074))) 3121152 (b (b (f 3123266) 3144704 (f 8388608)) 8390656 (b (f 8396800) 8420352 (f 8454144)))) 8456192 (b (b (b (b (f 8462336) 8485888 o) 8650752 (f 8652800)) 8658944 (b (f 8659208) 8661256 (f 8682496))) 8682760 (b (b (f 8724744) 8726792 (f 8748296)) 9404416 (b (f 9406464) 9412608 (f 9412872)))))) 9414920 (b (b (b (b (b (b (f 9436160) 10485760 o) 10496000 (f 10517504)) 10553410 (b (f 10561602) 10583106 (f 10756360))) 10758408 (b (b (f 10779912) 10813440 (f 10815554)) 10821896 (b (f 10823680) 10823746 (f 10823944)))) 10824010 (b (b (b (b (f 10845184) 10845250 o) 10845448 (f 10845514)) 11501568 (b (f 11503682) 11510024 (f 11511808))) 11511874 (b (b (f 11512072) 11512138 (f 11533312)) 11533378 (b (f 11533576) 32505856 (f 32507904))))) 32514048 (b (b (b (b (b (f 32516096) 32537600 o) 32571392 (f 32573440)) 32573506 (b (f 32579584) 32581698 (f 32603136))) 32768000 (b (b (f 32770048) 32776192 (f 32776456)) 32778504 (b (f 32799744) 32833536 (f 32835650)))) 32841992 (b (b (b (f 32843776) 32843842 (f 32844040)) 32844106 (b (f 32865280) 32865346 (f 32865544))) 33521664 (b (b (f 33523712) 33529856 (f 33531904)) 33531970 (b (f 33532168) 33553408 (f 33553738))))))),
  (352, b (b (f 0) 1082401 o) 2164802 (b (f 8659208) 11906411 o)),
  (356, b (b (b (b (f 0) 1024 (f 2048)) 3072 (b (f 8192) 9216 (f 10240))) 11264 (b (b (f 31744) 1082401 (f 1084449)) 1090593 (b (f 1092641) 1113121 o))) 2164802 (b (b (b (f 2165826) 2172994 (f 2174018)) 2194498 (b (f 3255395) 8659208 o)) 8660232 (b (b (f 8661256) 8662280 (f 8682760)) 9743657 (b (f 10825034) 11926891 o)))),
  (360, b (b (b (b (f 0) 32768 (f 65536)) 98304 (b (f 262144) 294912 (f 327680))) 360448 (b (b (f 1015808) 1082401 (f 1147937)) 1344545 (b (f 1410081) 2065441 o))) 2164802 (b (b (b (f 2197570) 2426946 (f 2459714)) 3115074 (b (f 3509347) 8659208 o)) 8691976 (b (b (f 8724744) 8757512 (f 9412872)) 9807145 (b (f 10856778) 12561771 o)))),
  (364, b (b (b (b (b (b (b (f 0) 1024 o) 2048 (f 3072)) 8192 (b (f 9216) 10240 (f 11264))) 31744 (b (b (f 32768) 33792 (f 34816)) 40960 (b (f 43008) 64512 (f 65536)))) 66560 (b (b (b (b (f 67584) 73728 o) 74752 (f 97280)) 98304 (b (f 101376) 106496 (f 130048))) 262144 (b (b (f 263168) 264192 (f 265216)) 270336 (b (f 293888) 294912 (f 296960))))) 304128 (b (b (b (b (b (f 326656) 327680 o) 328704 (f 337920)) 359424 (b (f 360448) 371712 (f 392192))) 1015808 (b (b (f 1016832) 1017856 (f 1018880)) 1024000 (b (f 1025024) 1026048 (f 1027072)))) 1047552 (b (b (b (b (f 1082401) 1084449 o) 1090593 (f 1092641)) 1113121 (b (f 1147937) 1149985 (f 1156129))) 1178657 (b (b (f 1344545) 1346593 (f 1352737)) 1375265 (b (f 1410081) 1420321 (f 1440801)))))) 2065441 (b (b (b (b (b (b (f 2067489) 2073633 o) 2075681 (f 2096161)) 2164802 (b (f 2165826) 2172994 (f 2174018))) 2194498 (b (b (f 2197570) 2198594 (f 2205762)) 2227266 (b (f 2426946) 2427970 (f 2435138)))) 2456642 (b (b (b (b (f 2459714) 2468930 o) 2489410 (f 3115074)) 3116098 (b (f 3123266) 3124290 (f 3144770))) 3247203 (b (b (f 3255395) 3509347 (f 3517539)) 3538019 (b (f 4172899) 8659208 (f 8660232))))) 8661256 (b (b (b (b (b (f 8662280) 8682760 o) 8691976 (f 8693000)) 8694024 (b (f 8715528) 8724744 (f 8725768))) 8726792 (b (b (f 8748296) 8757512 (f 8760584)) 8781064 (b (f 9412872) 9413896 (f 9414920)))) 9415944 (b (b (b (f 9436424) 9741609 (f 9743657)) 9807145 (b (f 9809193) 9829673 (f 10464553))) 10824010 (b (b (f 10825034) 10856778 (f 10857802)) 10878282 (b (f 11513162) 11906411 (f 12582251))))))),
  (368, b (b (b (b (f 0) 1048576 (f 1082401)) 2097152 (b (f 2164802) 3145728 (f 3179553))) 3213378 (b (b (f 8388608) 8659208 (f 9437184)) 9471009 (b (f 9707784) 10485760 o))) 10553410 (b (b (b (f 10756360) 11534336 (f 11568161)) 11601986 (b (f 11635811) 11804936 o)) 11838761 (b (b (f 11872586) 32505856 (f 32539681)) 32573506 (b (f 32776456) 32877931 o)))),
  (372, b (b (b (b (b (b (b (f 0) 1024 o) 2048 (f 3072)) 8192 (b (f 9216) 10240 (f 11264))) 31744 (b (b (f 1048576) 1049600 (f 1050624)) 1056768 (b (f 1058816) 1080320 (f 1082401)))) 1084449 (b (b (b (b (f 1090593) 1092641 o) 1113121 (f 2097152)) 2098176 (b (f 2099200) 2105344 (f 2106368))) 2128896 (b (b (f 2164802) 2165826 (f 2172994)) 2174018 (b (f 2194498) 3145728 (f 3148800))))) 3153920 (b (b (b (b (b (f 3177472) 3179553 o) 3181601 (f 3187745)) 3210273 (b (f 3213378) 3214402 (f 3221570))) 3243074 (b (b (f 3247203) 3255395 (f 8388608)) 8389632 (b (f 8390656) 8391680 (f 8396800)))) 8420352 (b (b (b (b (f 8659208) 8660232 o) 8661256 (f 8662280)) 8682760 (b (f 9437184) 9439232 (f 9446400))) 9468928 (b (b (f 9471009) 9473057 (f 9479201)) 9501729 (b (f 9707784) 9708808 (f 9709832)))))) 9731336 (b (b (b (b (b (b (f 9741609) 9743657 o) 10485760 (f 10486784)) 10496000 (b (f 10517504) 10553410 (f 10554434))) 10561602 (b (b (f 10583106) 10756360 (f 10757384)) 10758408 (b (f 10779912) 10824010 (f 10825034)))) 11534336 (b (b (b (b (f 11545600) 11566080 o) 11568161 (f 11578401)) 11598881 (b (f 11601986) 11611202 (f 11631682))) 11635811 (b (b (f 11644003) 11664483 (f 11804936)) 11808008 (b (f 11828488) 11838761 (f 11840809))))) 11861289 (b (b (b (b (b (f 11872586) 11873610 o) 11894090 (f 11906411)) 32505856 (b (f 32506880) 32507904 (f 32508928))) 32514048 (b (b (f 32515072) 32516096 (f 32517120)) 32537600 (b (f 32539681) 32541729 (f 32547873)))) 32549921 (b (b (b (f 32570401) 32573506 (f 32574530)) 32581698 (b (f 32582722) 32603202 (f 32615523))) 32776456 (b (b (f 32777480) 32778504 (f 32779528)) 32800008 (b (f 32812329) 32845130 (f 32898411))))))),
  (376, b (b (b (b (b (b (b (f 0) 32768 o) 65536 (f 98304)) 262144 (b (f 294912) 327680 (f 360448))) 1015808 (b (b (f 1048576) 1081344 (f 1082401)) 1114112 (b (f 1147937) 1310720 (f 1344545)))) 1376256 (b (b (b (b (f 1410081) 2064384 o) 2065441 (f 2097152)) 2129920 (b (f 2162688) 2164802 (f 2197570))) 2359296 (b (b (f 2392064) 2426946 (f 2459714)) 3112960 (b (f 3115074) 3145728 (f 3179553))))) 3213378 (b (b (b (b (b (f 3244032) 3245089 o) 3246146 (f 3247203)) 3407872 (b (f 3441697) 3475522 (f 3509347))) 4161536 (b (b (f 4162593) 4163650 (f 8388608)) 8421376 (b (f 8454144) 8486912 (f 8650752)))) 8659208 (b (b (b (b (f 8691976) 8724744 o) 8757512 (f 9404416)) 9412872 (b (f 9437184) 9471009 (f 9502720))) 9536545 (b (b (f 9707784) 9732096 (f 9733153)) 9740552 (b (f 9741609) 9773320 (f 9807145)))))) 10452992 (b (b (b (b (b (b (f 10454049) 10461448 o) 10485760 (f 10518528)) 10553410 (b (f 10586178) 10756360 (f 10789128))) 10813440 (b (b (f 10815554) 10821896 (f 10824010)) 10856778 (b (f 11501568) 11503682 (f 11510024)))) 11534336 (b (b (b (b (f 11568161) 11601986 o) 11635811 (f 11804936)) 11838761 (b (f 11872586) 11894784 (f 11895841))) 11896898 (b (b (f 11897955) 11903240 (f 11904297)) 11905354 (b (f 11906411) 12550144 (f 12551201))))) 12552258 (b (b (b (b (b (f 12553315) 12558600 o) 12559657 (f 12560714)) 32505856 (b (f 32538624) 32539681 (f 32571392))) 32573506 (b (b (f 32604160) 32605217 (f 32606274)) 32768000 (b (f 32776456) 32800768 (f 32801825)))) 32809224 (b (b (b (f 32833536) 32835650 (f 32841992)) 32866304 (b (f 32867361) 32868418 (f 32869475))) 32874760 (b (b (f 32875817) 32876874 (f 33521664)) 33522721 (b (f 33523778) 33530120 (f 33533291))))))),
  (380, b (b (b (b (b (b (b (b (b (f 0) 1024 o) 2048 (f 3072)) 8192 (b (b (f 9216) 10240 o) 11264 (f 31744))) 32768 (b (b (b (f 33792) 34816 o) 40960 (f 43008)) 64512 (b (f 65536) 66560 (f 67584)))) 73728 (b (b (b (b (f 74752) 97280 o) 98304 (f 101376)) 106496 (b (f 130048) 262144 (f 263168))) 264192 (b (b (b (f 265216) 270336 o) 293888 (f 294912)) 296960 (b (f 304128) 326656 (f 327680))))) 328704 (b (b (b (b (b (f 337920) 359424 o) 360448 (f 371712)) 392192 (b (f 1015808) 1016832 (f 1017856))) 1018880 (b (b (b (f 1024000) 1025024 o) 1026048 (f 1027072)) 1047552 (b (f 1048576) 1049600 (f 1050624)))) 1056768 (b (b (b (b (f 1058816) 1080320 o) 1081344 (f 1082368)) 1082401 (b (f 1083392) 1084449 (f 1089536))) 1090593 (b (b (b (f 1091584) 1092641 o) 1113088 (f 1113121)) 1114112 (b (f 1115136) 1116160 (f 1122304)))))) 1145856 (b (b (b (b (b (b (f 1147937) 1149985 o) 1156129 (f 1178657)) 1310720 (b (f 1311744) 1312768 (f 1318912))) 1342464 (b (b (b (f 1344545) 1346593 o) 1352737 (f 1375265)) 1376256 (b (f 1377280) 1386496 (f 1408000)))) 1410081 (b (b (b (b (f 1420321) 1440801 o) 2064384 (f 2065408)) 2065441 (b (f 2066432) 2067489 (f 2072576))) 2073633 (b (b (b (f 2074624) 2075681 o) 2096128 (f 2096161)) 2097152 (b (f 2098176) 2099200 (f 2105344))))) 2106368 (b (b (b (b (b (f 2128896) 2129920 o) 2130944 (f 2131968)) 2138112 (b (f 2161664) 2162688 (f 2163712))) 2164736 (b (b (b (f 2164802) 2165826 o) 2170880 (f 2171904)) 2172994 (b (f 2174018) 2194432 (f 2194498)))) 2197570 (b (b (b (b (f 2198594) 2205762 o) 2227266 (f 2359296)) 2360320 (b (f 2361344) 2367488 (f 2391040))) 2392064 (b (b (b (f 2394112) 2401280 o) 2423808 (f 2426946)) 2427970 (b (f 2435138) 2456642 (f 2459714))))))) 2468930 (b (b (b (b (b (b (b (f 2489410) 3112960 o) 3113984 (f 3115008)) 3115074 (b (b (f 3116098) 3121152 o) 3122176 (f 3123266))) 3124290 (b (b (b (f 3144704) 3144770 o) 3145728 (f 3148800)) 3153920 (b (f 3177472) 3179553 (f 3181601)))) 3187745 (b (b (b (b (f 3210273) 3213378 o) 3214402 (f 3221570)) 3243074 (b (f 3244032) 3245089 (f 3246146))) 3247104 (b (b (b (f 3247137) 3247170 o) 3247203 (f 3252224)) 3253281 (b (f 3254338) 3255395 (f 3275776))))) 3275809 (b (b (b (b (b (f 3275842) 3275875 o) 3407872 (f 3410944)) 3416064 (b (f 3439616) 3441697 (f 3443745))) 3449889 (b (b (b (f 3472417) 3475522 o) 3476546 (f 3483714)) 3505218 (b (f 3509347) 3517539 (f 3538019)))) 4161536 (b (b (b (b (f 4162593) 4163650 o) 4164608 (f 4164641)) 4164674 (b (f 4164707) 4169728 (f 4170785))) 4171842 (b (b (b (f 4172899) 4193280 o) 4193313 (f 4193346)) 8388608 (b (f 8389632) 8390656 (f 8391680)))))) 8396800 (b (b (b (b (b (b (f 8420352) 8421376 o) 8422400 (f 8423424)) 8429568 (b (f 8453120) 8454144 (f 8455168))) 8456192 (b (b (b (f 8462336) 8485888 o) 8486912 (f 8489984)) 8495104 (b (f 8518656) 8650752 (f 8651776)))) 8652800 (b (b (b (b (f 8653824) 8658944 o) 8659208 (f 8660232)) 8661256 (b (f 8662280) 8682496 (f 8682760))) 8691976 (b (b (b (f 8693000) 8694024 o) 8715528 (f 8724744)) 8725768 (b (f 8726792) 8748296 (f 8757512))))) 8760584 (b (b (b (b (b (f 8781064) 9404416 o) 9405440 (f 9406464)) 9407488 (b (f 9412608) 9412872 (f 9413896))) 9414920 (b (b (b (f 9415944) 9436160 o) 9436424 (f 9437184)) 9439232 (b (f 9446400) 9468928 (f 9471009)))) 9473057 (b (b (b (b (f 9479201) 9501729 o) 9502720 (f 9504768)) 9511936 (b (f 9534464) 9536545 (f 9538593))) 9544737 (b (b (b (f 9567265) 9707784 o) 9708808 (f 9709832)) 9731336 (b (f 9732096) 9733153 (f 9734144)))))))) 9735201 (b (b (b (b (b (b (b (b (f 9740552) 9741312 o) 9741345 (f 9741576)) 9741609 (b (b (f 9742600) 9743657 o) 9763840 (f 9763873))) 9764104 (b (b (b (f 9764137) 9773320 o) 9774344 (f 9775368)) 9796872 (b (f 9807145) 9809193 (f 9829673)))) 10452992 (b (b (b (b (f 10454049) 10455040 o) 10456097 (f 10461448)) 10462208 (b (f 10462241) 10462472 (f 10462505))) 10463496 (b (b (b (f 10464553) 10484736 o) 10484769 (f 10485000)) 10485760 (b (f 10486784) 10496000 (f 10517504))))) 10518528 (b (b (b (b (b (f 10519552) 10528768 o) 10550272 (f 10553410)) 10554434 (b (f 10561602) 10583106 (f 10586178))) 10587202 (b (b (b (f 10594370) 10615874 o) 10756360 (f 10757384)) 10758408 (b (f 10779912) 10789128 (f 10790152)))) 10791176 (b (b (b (b (f 10812680) 10813440 o) 10814464 (f 10815554)) 10816578 (b (f 10821896) 10822920 (f 10823680))) 10823746 (b (b (b (f 10823944) 10824010 o) 10825034 (f 10845184)) 10845250 (b (f 10845448) 10845514 (f 10856778)))))) 10857802 (b (b (b (b (b (b (f 10878282) 11501568 o) 11502592 (f 11503682)) 11504706 (b (f 11510024) 11511048 (f 11511808))) 11511874 (b (b (b (f 11512072) 11512138 o) 11513162 (f 11533312)) 11533378 (b (f 11533576) 11534336 (f 11545600)))) 11566080 (b (b (b (b (f 11568161) 11578401 o) 11598881 (f 11601986)) 11611202 (b (f 11631682) 11635811 (f 11644003))) 11664483 (b (b (b (f 11804936) 11808008 o) 11828488 (f 11838761)) 11840809 (b (f 11861289) 11872586 (f 11873610))))) 11894090 (b (b (b (b (b (f 11894784) 11895841 o) 11896898 (f 11897955)) 11903240 (b (f 11904297) 11905354 (f 11906048))) 11906081 (b (b (b (f 11906114) 11906147 o) 11906312 (f 11906345)) 11906378 (b (f 11906411) 11926528 (f 11926561)))) 11926594 (b (b (b (b (f 11926627) 11926792 o) 11926825 (f 11926858)) 11926891 (b (f 12550144) 12551201 (f 12552258))) 12553315 (b (b (b (f 12558600) 12559657 o) 12560714 (f 12561408)) 12561441 (b (f 12561474) 12561507 (f 12561672))))))) 12561705 (b (b (b (b (b (b (b (f 12561738) 12561771 o) 12581888 (f 12581921)) 12581954 (b (f 12581987) 12582152 (f 12582185))) 12582218 (b (b (b (f 32505856) 32506880 o) 32507904 (f 32508928)) 32514048 (b (f 32515072) 32516096 (f 32517120)))) 32537600 (b (b (b (b (f 32538624) 32539648 o) 32539681 (f 32540672)) 32541729 (b (f 32546816) 32547873 (f 32548864))) 32549921 (b (b (b (f 32570368) 32570401 o) 32571392 (f 32572416)) 32573440 (b (f 32573506) 32574530 (f 32579584))))) 32580608 (b (b (b (b (b (f 32581698) 32582722 o) 32603136 (f 32603202)) 32604160 (b (f 32605217) 32606274 (f 32607232))) 32607265 (b (b (b (f 32607298) 32607331 o) 32612352 (f 32613409)) 32614466 (b (f 32615523) 32635904 (f 32635937)))) 32635970 (b (b (b (b (f 32768000) 32769024 o) 32770048 (f 32771072)) 32776192 (b (f 32776456) 32777480 (f 32778504))) 32779528 (b (b (b (f 32799744) 32800008 o) 32800768 (f 32801825)) 32802816 (b (f 32803873) 32809224 (f 32809984)))))) 32810017 (b (b (b (b (b (b (f 32810248) 32810281 o) 32811272 (f 32812329)) 32832512 (b (f 32832545) 32832776 (f 32833536))) 32834560 (b (b (b (f 32835650) 32836674 o) 32841992 (f 32843016)) 32843776 (b (f 32843842) 32844040 (f 32844106)))) 32845130 (b (b (b (b (f 32865280) 32865346 o) 32865544 (f 32866304)) 32867361 (b (f 32868418) 32869475 (f 32874760))) 32875817 (b (b (b (f 32876874) 32877568 o) 32877601 (f 32877634)) 32877667 (b (f 32877832) 32877865 (f 32877898))))) 32877931 (b (b (b (b (b (f 32898048) 32898081 o) 32898114 (f 32898147)) 32898312 (b (f 32898345) 32898378 (f 33521664))) 33522688 (b (b (b (f 33522721) 33523712 o) 33523778 (f 33524736)) 33524769 (b (f 33524802) 33529856 (f 33530120)))) 33530880 (b (b (b (b (f 33530913) 33531144 o) 33531904 (f 33531970)) 33532168 (b (f 33532928) 33532961 (f 33532994))) 33533027 (b (b (b (f 33533192) 33533225 o) 33533258 (f 33553408)) 33553441 (b (f 33553474) 33553672 (f 33553771))))))))),
  (384, b (f 0) 12988812 o),
  (388, b (b (b (f 0) 4096 o) 8192 (f 12288)) 31744 (b (f 4337796) 8663304 (f 13008268))),
  (392, b (b (b (f 0) 131072 o) 262144 (f 393216)) 1015808 (b (f 4591748) 8790280 (f 13611404))),
  (396, b (b (b (b (b (f 0) 4096 o) 8192 (f 12288)) 31744 (b (f 131072) 135168 (f 139264))) 162816 (b (b (b (f 262144) 266240 o) 270336 (f 293888)) 393216 (b (f 405504) 424960 (f 1015808)))) 1019904 (b (b (b (b (f 1024000) 1028096 o) 1047552 (f 4329604)) 4337796 (b (f 4591748) 4599940 (f 4619396))) 5222532 (b (b (b (f 8659208) 8663304 o) 8790280 (f 8794376)) 8813832 (b (f 9416968) 12988812 (f 13630860))))),
  (400, b (b (b (f 0) 4194304 o) 8388608 (f 12582912)) 12718212 (b (f 12853512) 32505856 (f 32911756))),
  (404, b (b (b (b (b (f 0) 4096 o) 8192 (f 12288)) 31744 (b (f 4194304) 4198400 (f 4202496))) 4226048 (b (b (b (f 4329604) 4337796 o) 8388608 (f 8392704)) 8396800 (b (f 8420352) 8659208 (f 8663304)))) 12582912 (b (b (b (b (f 12595200) 12614656 o) 12718212 (f 12726404)) 12745860 (b (f 12853512) 12857608 (f 12877064))) 12988812 (b (b (b (f 32505856) 32509952 o) 32514048 (f 32518144)) 32537600 (b (f 32649348) 32780552 (f 32931212))))),
  (408, b (b (b (b (b (f 0) 131072 o) 262144 (f 393216)) 1015808 (b (f 4194304) 4325376 (f 4329604))) 4456448 (b (b (b (f 4591748) 5210112 o) 8388608 (f 8519680)) 8650752 (b (f 8659208) 8790280 (f 9404416)))) 12582912 (b (b (b (b (f 12718212) 12853512 o) 12976128 (f 12980356)) 12984584 (b (f 12988812) 13598720 (f 13602948))) 13607176 (b (b (b (f 32505856) 32636928 o) 32768000 (f 32899072)) 32903300 (b (f 32907528) 33521664 (f 33534348))))),
  (412, b (b (b (b (b (b (b (f 0) 4096 o) 8192 (f 12288)) 31744 (b (f 131072) 135168 (f 139264))) 162816 (b (b (f 262144) 266240 (f 270336)) 293888 (b (f 393216) 405504 (f 424960)))) 1015808 (b (b (b (b (f 1019904) 1024000 o) 1028096 (f 1047552)) 4194304 (b (f 4198400) 4202496 (f 4226048))) 4325376 (b (b (f 4329472) 4329604 (f 4333568)) 4337796 (b (f 4357120) 4357252 (f 4456448))))) 4460544 (b (b (b (b (b (f 4464640) 4488192 o) 4591748 (f 4599940)) 4619396 (b (f 5210112) 5214208 (f 5214340))) 5218304 (b (b (f 5222532) 5241856 (f 8388608)) 8392704 (b (f 8396800) 8420352 (f 8519680)))) 8523776 (b (b (b (b (f 8527872) 8551424 o) 8650752 (f 8654848)) 8658944 (b (f 8659208) 8663304 (f 8682496))) 8682760 (b (b (f 8790280) 8794376 (f 8813832)) 9404416 (b (f 9408512) 9412608 (f 9412872)))))) 9416968 (b (b (b (b (b (b (f 9436160) 12582912 o) 12595200 (f 12614656)) 12718212 (b (f 12726404) 12745860 (f 12853512))) 12857608 (b (b (f 12877064) 12976128 (f 12980356)) 12984584 (b (f 12988416) 12988548 (f 12988680)))) 12988812 (b (b (b (b (f 13007872) 13008004 o) 13008136 (f 13008268)) 13598720 (b (f 13602948) 13607176 (f 13611008))) 13611140 (b (b (f 13611272) 13611404 (f 13630464)) 13630596 (b (f 13630728) 32505856 (f 32509952))))) 32514048 (b (b (b (b (b (f 32518144) 32537600 o) 32636928 (f 32641024)) 32641156 (b (f 32645120) 32649348 (f 32668672))) 32768000 (b (b (f 32772096) 32776192 (f 32776456)) 32780552 (b (f 32799744) 32899072 (f 32903300)))) 32907528 (b (b (b (f 32911360) 32911492 (f 32911624)) 32911756 (b (f 32930816) 32930948 (f 32931080))) 33521664 (b (b (f 33525760) 33529856 (f 33533952)) 33534084 (b (f 33534216) 33553408 (f 33553804))))))),
  (416, b (b (f 0) 1082401 o) 4329604 (b (f 8659208) 14071213 o)),
  (420, b (b (b (b (f 0) 1024 (f 4096)) 5120 (b (f 8192) 9216 (f 12288))) 13312 (b (b (f 31744) 1082401 (f 1086497)) 1090593 (b (f 1094689) 1113121 o))) 4329604 (b (b (b (f 4330628) 4337796 (f 4338820)) 4357252 (b (f 5420197) 8659208 o)) 8660232 (b (b (f 8663304) 8664328 (f 8682760)) 9745705 (b (f 12989836) 14089645 o)))),
  (424, b (b (b (b (f 0) 32768 (f 131072)) 163840 (b (f 262144) 294912 (f 393216))) 425984 (b (b (f 1015808) 1082401 (f 1213473)) 1344545 (b (f 1475617) 2065441 o))) 4329604 (b (b (b (f 4362372) 4591748 (f 4624516)) 5214340 (b (f 5674149) 8659208 o)) 8691976 (b (b (f 8790280) 8823048 (f 9412872)) 9872681 (b (f 13021580) 14661037 o)))),
  (428, b (b (b (b (b (b (b (f 0) 1024 o) 4096 (f 5120)) 8192 (b (f 9216) 12288 (f 13312))) 31744 (b (b (f 32768) 33792 (f 36864)) 40960 (b (f 45056) 64512 (f 131072)))) 132096 (b (b (b (b (f 135168) 139264 o) 140288 (f 162816)) 163840 (b (f 168960) 172032 (f 195584))) 262144 (b (b (f 263168) 266240 (f 267264)) 270336 (b (f 293888) 294912 (f 299008))))) 304128 (b (b (b (b (b (f 326656) 393216 o) 394240 (f 405504)) 424960 (b (f 425984) 439296 (f 457728))) 1015808 (b (b (f 1016832) 1019904 (f 1020928)) 1024000 (b (f 1025024) 1028096 (f 1029120)))) 1047552 (b (b (b (b (f 1082401) 1086497 o) 1090593 (f 1094689)) 1113121 (b (f 1213473) 1217569 (f 1221665))) 1244193 (b (b (f 1344545) 1348641 (f 1352737)) 1375265 (b (f 1475617) 1487905 (f 1506337)))))) 2065441 (b (b (b (b (b (b (f 2069537) 2073633 o) 2077729 (f 2096161)) 4329604 (b (f 4330628) 4337796 (f 4338820))) 4357252 (b (b (f 4362372) 4363396 (f 4370564)) 4390020 (b (f 4591748) 4592772 (f 4599940)))) 4619396 (b (b (b (b (f 4624516) 4633732 o) 4652164 (f 5214340)) 5215364 (b (f 5222532) 5223556 (f 5241988))) 5412005 (b (b (f 5420197) 5674149 (f 5682341)) 5700773 (b (f 6272165) 8659208 (f 8660232))))) 8663304 (b (b (b (b (b (f 8664328) 8682760 o) 8691976 (f 8693000)) 8696072 (b (f 8715528) 8790280 (f 8791304))) 8794376 (b (b (f 8813832) 8823048 (f 8828168)) 8846600 (b (f 9412872) 9413896 (f 9416968)))) 9417992 (b (b (b (f 9436424) 9741609 (f 9745705)) 9872681 (b (f 9876777) 9895209 (f 10466601))) 12988812 (b (b (f 12989836) 13021580 (f 13022604)) 13041036 (b (f 13612428) 14071213 (f 14679469))))))),
  (432, b (b (b (b (f 0) 1048576 (f 1082401)) 4194304 (b (f 4329604) 5242880 (f 5276705))) 5378180 (b (b (f 8388608) 8659208 (f 9437184)) 9471009 (b (f 9707784) 12582912 o))) 12718212 (b (b (b (f 12853512) 13631488 (f 13665313)) 13766788 (b (f 13800613) 13902088 o)) 13935913 (b (b (f 14037388) 32505856 (f 32539681)) 32641156 (b (f 32776456) 32945581 o)))),
  (436, b (b (b (b (b (b (b (f 0) 1024 o) 4096 (f 5120)) 8192 (b (f 9216) 12288 (f 13312))) 31744 (b (b (f 1048576) 1049600 (f 1052672)) 1056768 (b (f 1060864) 1080320 (f 1082401)))) 1086497 (b (b (b (b (f 1090593) 1094689 o) 1113121 (f 4194304)) 4195328 (b (f 4198400) 4202496 (f 4203520))) 4226048 (b (b (f 4329604) 4330628 (f 4337796)) 4338820 (b (f 4357252) 5242880 (f 5248000))))) 5251072 (b (b (b (b (b (f 5274624) 5276705 o) 5280801 (f 5284897)) 5307425 (b (f 5378180) 5379204 (f 5386372))) 5405828 (b (b (f 5412005) 5420197 (f 8388608)) 8389632 (b (f 8392704) 8393728 (f 8396800)))) 8420352 (b (b (b (b (f 8659208) 8660232 o) 8663304 (f 8664328)) 8682760 (b (f 9437184) 9441280 (f 9446400))) 9468928 (b (b (f 9471009) 9475105 (f 9479201)) 9501729 (b (f 9707784) 9708808 (f 9711880)))))) 9731336 (b (b (b (b (b (b (f 9741609) 9745705 o) 12582912 (f 12583936)) 12595200 (b (f 12614656) 12718212 (f 12719236))) 12726404 (b (b (f 12745860) 12853512 (f 12854536)) 12857608 (b (f 12877064) 12988812 (f 12989836)))) 13631488 (b (b (b (b (f 13644800) 13663232 o) 13665313 (f 13677601)) 13696033 (b (f 13766788) 13776004 (f 13794436))) 13800613 (b (b (f 13808805) 13827237 (f 13902088)) 13907208 (b (f 13925640) 13935913 (f 13940009))))) 13958441 (b (b (b (b (b (f 14037388) 14038412 o) 14056844 (f 14071213)) 32505856 (b (f 32506880) 32509952 (f 32510976))) 32514048 (b (b (f 32515072) 32518144 (f 32519168)) 32537600 (b (f 32539681) 32543777 (f 32547873)))) 32551969 (b (b (b (f 32570401) 32641156 (f 32642180)) 32649348 (b (f 32650372) 32668804 (f 32683173))) 32776456 (b (b (f 32777480) 32780552 (f 32781576)) 32800008 (b (f 32814377) 32912780 (f 32964013))))))),
  (440, b (b (b (b (b (b (b (f 0) 32768 o) 131072 (f 163840)) 262144 (b (f 294912) 393216 (f 425984))) 1015808 (b (b (f 1048576) 1081344 (f 1082401)) 1179648 (b (f 1213473) 1310720 (f 1344545)))) 1441792 (b (b (b (b (f 1475617) 2064384 o) 2065441 (f 4194304)) 4227072 (b (f 4325376) 4329604 (f 4362372))) 4456448 (b (b (f 4489216) 4591748 (f 4624516)) 5210112 (b (f 5214340) 5242880 (f 5276705))))) 5378180 (b (b (b (b (b (f 5406720) 5407777 o) 5410948 (f 5412005)) 5505024 (b (f 5538849) 5640324 (f 5674149))) 6258688 (b (b (f 6259745) 6262916 (f 8388608)) 8421376 (b (f 8519680) 8552448 (f 8650752)))) 8659208 (b (b (b (b (f 8691976) 8790280 o) 8823048 (f 9404416)) 9412872 (b (f 9437184) 9471009 (f 9568256))) 9602081 (b (b (f 9707784) 9732096 (f 9733153)) 9740552 (b (f 9741609) 9838856 (f 9872681)))))) 10452992 (b (b (b (b (b (b (f 10454049) 10461448 o) 12582912 (f 12615680)) 12718212 (b (f 12750980) 12853512 (f 12886280))) 12976128 (b (b (f 12980356) 12984584 (f 12988812)) 13021580 (b (f 13598720) 13602948 (f 13607176)))) 13631488 (b (b (b (b (f 13665313) 13766788 o) 13800613 (f 13902088)) 13935913 (b (f 14037388) 14057472 (f 14058529))) 14061700 (b (b (f 14062757) 14065928 (f 14066985)) 14070156 (b (f 14071213) 14647296 (f 14648353))))) 14651524 (b (b (b (b (b (f 14652581) 14655752 o) 14656809 (f 14659980)) 32505856 (b (f 32538624) 32539681 (f 32636928))) 32641156 (b (b (f 32669696) 32670753 (f 32673924)) 32768000 (b (f 32776456) 32800768 (f 32801825)))) 32809224 (b (b (b (f 32899072) 32903300 (f 32907528)) 32931840 (b (f 32932897) 32936068 (f 32937125))) 32940296 (b (b (f 32941353) 32944524 (f 33521664)) 33522721 (b (f 33525892) 33530120 (f 33535405))))))),
  (444, b (b (b (b (b (b (b (b (b (f 0) 1024 o) 4096 (f 5120)) 8192 (b (b (f 9216) 12288 o) 13312 (f 31744))) 32768 (b (b (b (f 33792) 36864 o) 40960 (f 45056)) 64512 (b (f 131072) 132096 (f 135168)))) 139264 (b (b (b (b (f 140288) 162816 o) 163840 (f 168960)) 172032 (b (f 195584) 262144 (f 263168))) 266240 (b (b (b (f 267264) 270336 o) 293888 (f 294912)) 299008 (b (f 304128) 326656 (f 393216))))) 394240 (b (b (b (b (b (f 405504) 424960 o) 425984 (f 439296)) 457728 (b (f 1015808) 1016832 (f 1019904))) 1020928 (b (b (b (f 1024000) 1025024 o) 1028096 (f 1029120)) 1047552 (b (f 1048576) 1049600 (f 1052672)))) 1056768 (b (b (b (b (f 1060864) 1080320 o) 1081344 (f 1082368)) 1082401 (b (f 1085440) 1086497 (f 1089536))) 1090593 (b (b (b (f 1093632) 1094689 o) 1113088 (f 1113121)) 1179648 (b (f 1180672) 1183744 (f 1187840)))))) 1211392 (b (b (b (b (b (b (f 1213473) 1217569 o) 1221665 (f 1244193)) 1310720 (b (f 1311744) 1314816 (f 1318912))) 1342464 (b (b (b (f 1344545) 1348641 o) 1352737 (f 1375265)) 1441792 (b (f 1442816) 1454080 (f 1473536)))) 1475617 (b (b (b (b (f 1487905) 1506337 o) 2064384 (f 2065408)) 2065441 (b (f 2068480) 2069537 (f 2072576))) 2073633 (b (b (b (f 2076672) 2077729 o) 2096128 (f 2096161)) 4194304 (b (f 4195328) 4198400 (f 4202496))))) 4203520 (b (b (b (b (b (f 4226048) 4227072 o) 4228096 (f 4231168)) 4235264 (b (f 4258816) 4325376 (f 4326400))) 4329472 (b (b (b (f 4329604) 4330628 o) 4333568 (f 4334592)) 4337796 (b (f 4338820) 4357120 (f 4357252)))) 4362372 (b (b (b (b (f 4363396) 4370564 o) 4390020 (f 4456448)) 4457472 (b (f 4460544) 4464640 (f 4488192))) 4489216 (b (b (b (f 4493312) 4498432 o) 4520960 (f 4591748)) 4592772 (b (f 4599940) 4619396 (f 4624516))))))) 4633732 (b (b (b (b (b (b (b (f 4652164) 5210112 o) 5211136 (f 5214208)) 5214340 (b (b (f 5215364) 5218304 o) 5219328 (f 5222532))) 5223556 (b (b (b (f 5241856) 5241988 o) 5242880 (f 5248000)) 5251072 (b (f 5274624) 5276705 (f 5280801)))) 5284897 (b (b (b (b (f 5307425) 5378180 o) 5379204 (f 5386372)) 5405828 (b (f 5406720) 5407777 (f 5410948))) 5411840 (b (b (b (f 5411873) 5411972 o) 5412005 (f 5414912)) 5415969 (b (f 5419140) 5420197 (f 5438464))))) 5438497 (b (b (b (b (b (f 5438596) 5438629 o) 5505024 (f 5510144)) 5513216 (b (f 5536768) 5538849 (f 5542945))) 5547041 (b (b (b (f 5569569) 5640324 o) 5641348 (f 5648516)) 5667972 (b (f 5674149) 5682341 (f 5700773)))) 6258688 (b (b (b (b (f 6259745) 6262916 o) 6263808 (f 6263841)) 6263940 (b (f 6263973) 6266880 (f 6267937))) 6271108 (b (b (b (f 6272165) 6290432 o) 6290465 (f 6290564)) 8388608 (b (f 8389632) 8392704 (f 8393728)))))) 8396800 (b (b (b (b (b (b (f 8420352) 8421376 o) 8422400 (f 8425472)) 8429568 (b (f 8453120) 8519680 (f 8520704))) 8523776 (b (b (b (f 8527872) 8551424 o) 8552448 (f 8557568)) 8560640 (b (f 8584192) 8650752 (f 8651776)))) 8654848 (b (b (b (b (f 8655872) 8658944 o) 8659208 (f 8660232)) 8663304 (b (f 8664328) 8682496 (f 8682760))) 8691976 (b (b (b (f 8693000) 8696072 o) 8715528 (f 8790280)) 8791304 (b (f 8794376) 8813832 (f 8823048))))) 8828168 (b (b (b (b (b (f 8846600) 9404416 o) 9405440 (f 9408512)) 9409536 (b (f 9412608) 9412872 (f 9413896))) 9416968 (b (b (b (f 9417992) 9436160 o) 9436424 (f 9437184)) 9441280 (b (f 9446400) 9468928 (f 9471009)))) 9475105 (b (b (b (b (f 9479201) 9501729 o) 9568256 (f 9572352)) 9577472 (b (f 9600000) 9602081 (f 9606177))) 9610273 (b (b (b (f 9632801) 9707784 o) 9708808 (f 9711880)) 9731336 (b (f 9732096) 9733153 (f 9736192)))))))) 9737249 (b (b (b (b (b (b (b (b (f 9740552) 9741312 o) 9741345 (f 9741576)) 9741609 (b (b (f 9744648) 9745705 o) 9763840 (f 9763873))) 9764104 (b (b (b (f 9764137) 9838856 o) 9839880 (f 9842952)) 9862408 (b (f 9872681) 9876777 (f 9895209)))) 10452992 (b (b (b (b (f 10454049) 10457088 o) 10458145 (f 10461448)) 10462208 (b (f 10462241) 10462472 (f 10462505))) 10465544 (b (b (b (f 10466601) 10484736 o) 10484769 (f 10485000)) 12582912 (b (f 12583936) 12595200 (f 12614656))))) 12615680 (b (b (b (b (b (f 12616704) 12627968 o) 12647424 (f 12718212)) 12719236 (b (f 12726404) 12745860 (f 12750980))) 12752004 (b (b (b (f 12759172) 12778628 o) 12853512 (f 12854536)) 12857608 (b (f 12877064) 12886280 (f 12887304)))) 12890376 (b (b (b (b (f 12909832) 12976128 o) 12977152 (f 12980356)) 12981380 (b (f 12984584) 12985608 (f 12988416))) 12988548 (b (b (b (f 12988680) 12988812 o) 12989836 (f 13007872)) 13008004 (b (f 13008136) 13008268 (f 13021580)))))) 13022604 (b (b (b (b (b (b (f 13041036) 13598720 o) 13599744 (f 13602948)) 13603972 (b (f 13607176) 13608200 (f 13611008))) 13611140 (b (b (b (f 13611272) 13611404 o) 13612428 (f 13630464)) 13630596 (b (f 13630728) 13631488 (f 13644800)))) 13663232 (b (b (b (b (f 13665313) 13677601 o) 13696033 (f 13766788)) 13776004 (b (f 13794436) 13800613 (f 13808805))) 13827237 (b (b (b (f 13902088) 13907208 o) 13925640 (f 13935913)) 13940009 (b (f 13958441) 14037388 (f 14038412))))) 14056844 (b (b (b (b (b (f 14057472) 14058529 o) 14061700 (f 14062757)) 14065928 (b (f 14066985) 14070156 (f 14070784))) 14070817 (b (b (b (f 14070916) 14070949 o) 14071048 (f 14071081)) 14071180 (b (f 14071213) 14089216 (f 14089249)))) 14089348 (b (b (b (b (f 14089381) 14089480 o) 14089513 (f 14089612)) 14089645 (b (f 14647296) 14648353 (f 14651524))) 14652581 (b (b (b (f 14655752) 14656809 o) 14659980 (f 14660608)) 14660641 (b (f 14660740) 14660773 (f 14660872))))))) 14660905 (b (b (b (b (b (b (b (f 14661004) 14661037 o) 14679040 (f 14679073)) 14679172 (b (f 14679205) 14679304 (f 14679337))) 14679436 (b (b (b (f 32505856) 32506880 o) 32509952 (f 32510976)) 32514048 (b (f 32515072) 32518144 (f 32519168)))) 32537600 (b (b (b (b (f 32538624) 32539648 o) 32539681 (f 32542720)) 32543777 (b (f 32546816) 32547873 (f 32550912))) 32551969 (b (b (b (f 32570368) 32570401 o) 32636928 (f 32637952)) 32641024 (b (f 32641156) 32642180 (f 32645120))))) 32646144 (b (b (b (b (b (f 32649348) 32650372 o) 32668672 (f 32668804)) 32669696 (b (f 32670753) 32673924 (f 32674816))) 32674849 (b (b (b (f 32674948) 32674981 o) 32677888 (f 32678945)) 32682116 (b (f 32683173) 32701440 (f 32701473)))) 32701572 (b (b (b (b (f 32768000) 32769024 o) 32772096 (f 32773120)) 32776192 (b (f 32776456) 32777480 (f 32780552))) 32781576 (b (b (b (f 32799744) 32800008 o) 32800768 (f 32801825)) 32804864 (b (f 32805921) 32809224 (f 32809984)))))) 32810017 (b (b (b (b (b (b (f 32810248) 32810281 o) 32813320 (f 32814377)) 32832512 (b (f 32832545) 32832776 (f 32899072))) 32900096 (b (b (b (f 32903300) 32904324 o) 32907528 (f 32908552)) 32911360 (b (f 32911492) 32911624 (f 32911756)))) 32912780 (b (b (b (b (f 32930816) 32930948 o) 32931080 (f 32931840)) 32932897 (b (f 32936068) 32937125 (f 32940296))) 32941353 (b (b (b (f 32944524) 32945152 o) 32945185 (f 32945284)) 32945317 (b (f 32945416) 32945449 (f 32945548))))) 32945581 (b (b (b (b (b (f 32963584) 32963617 o) 32963716 (f 32963749)) 32963848 (b (f 32963881) 32963980 (f 33521664))) 33522688 (b (b (b (f 33522721) 33525760 o) 33525892 (f 33526784)) 33526817 (b (f 33526916) 33529856 (f 33530120)))) 33530880 (b (b (b (b (f 33530913) 33531144 o) 33533952 (f 33534084)) 33534216 (b (f 33534976) 33535009 (f 33535108))) 33535141 (b (b (b (f 33535240) 33535273 o) 33535372 (f 33553408)) 33553441 (b (f 33553540) 33553672 (f 33553837))))))))),
  (448, b (b (f 0) 2164802 o) 4329604 (b (f 8659208) 15153614 o)),
  (452, b (b (b (b (f 0) 2048 (f 4096)) 6144 (b (f 8192) 10240 (f 12288))) 14336 (b (b (f 31744) 2164802 (f 2168898)) 2172994 (b (f 2177090) 2194498 o))) 4329604 (b (b (b (f 4331652) 4337796 (f 4339844)) 4357252 (b (f 6502598) 8659208 o)) 8661256 (b (b (f 8663304) 8665352 (f 8682760)) 10828106 (b (f 12990860) 15171022 o)))),
  (456, b (b (b (b (f 0) 65536 (f 131072)) 196608 (b (f 262144) 327680 (f 393216))) 458752 (b (b (f 1015808) 2164802 (f 2295874)) 2426946 (b (f 2558018) 3115074 o))) 4329604 (b (b (b (f 4395140) 4591748 (f 4657284)) 5214340 (b (f 6756550) 8659208 o)) 8724744 (b (b (f 8790280) 8855816 (f 9412872)) 10955082 (b (f 13054348) 15710670 o)))),
  (460, b (b (b (b (b (b (b (f 0) 2048 o) 4096 (f 6144)) 8192 (b (f 10240) 12288 (f 14336))) 31744 (b (b (f 65536) 67584 (f 69632)) 73728 (b (f 77824) 97280 (f 131072)))) 133120 (b (b (b (b (f 135168) 139264 o) 141312 (f 162816)) 196608 (b (f 202752) 204800 (f 228352))) 262144 (b (b (f 264192) 266240 (f 268288)) 270336 (b (f 293888) 327680 (f 331776))))) 337920 (b (b (b (b (b (f 359424) 393216 o) 395264 (f 405504)) 424960 (b (f 458752) 473088 (f 490496))) 1015808 (b (b (f 1017856) 1019904 (f 1021952)) 1024000 (b (f 1026048) 1028096 (f 1030144)))) 1047552 (b (b (b (b (f 2164802) 2168898 o) 2172994 (f 2177090)) 2194498 (b (f 2295874) 2299970 (f 2304066))) 2325570 (b (b (f 2426946) 2431042 (f 2435138)) 2456642 (b (f 2558018) 2570306 (f 2587714)))))) 3115074 (b (b (b (b (b (b (f 3119170) 3123266 o) 3127362 (f 3144770)) 4329604 (b (f 4331652) 4337796 (f 4339844))) 4357252 (b (b (f 4395140) 4397188 (f 4403332)) 4422788 (b (f 4591748) 4593796 (f 4599940)))) 4619396 (b (b (b (b (f 4657284) 4667524 o) 4684932 (f 5214340)) 5216388 (b (f 5222532) 5224580 (f 5241988))) 6494406 (b (b (f 6502598) 6756550 (f 6764742)) 6782150 (b (f 7321798) 8659208 (f 8661256))))) 8663304 (b (b (b (b (b (f 8665352) 8682760 o) 8724744 (f 8726792)) 8728840 (b (f 8748296) 8790280 (f 8792328))) 8794376 (b (b (f 8813832) 8855816 (f 8861960)) 8879368 (b (f 9412872) 9414920 (f 9416968)))) 9419016 (b (b (b (f 9436424) 10824010 (f 10828106)) 10955082 (b (f 10959178) 10976586 (f 11516234))) 12988812 (b (b (f 12990860) 13054348 (f 13056396)) 13073804 (b (f 13613452) 15153614 (f 15728078))))))),
  (464, b (b (b (b (f 0) 2097152 (f 2164802)) 4194304 (b (f 4329604) 6291456 (f 6359106))) 6426756 (b (b (f 8388608) 8659208 (f 10485760)) 10553410 (b (f 10756360) 12582912 o))) 12718212 (b (b (b (f 12853512) 14680064 (f 14747714)) 14815364 (b (f 14883014) 14950664 o)) 15018314 (b (b (f 15085964) 32505856 (f 32573506)) 32641156 (b (f 32776456) 32979406 o)))),
  (468, b (b (b (b (b (b (b (f 0) 2048 o) 4096 (f 6144)) 8192 (b (f 10240) 12288 (f 14336))) 31744 (b (b (f 2097152) 2099200 (f 2101248)) 2105344 (b (f 2109440) 2128896 (f 2164802)))) 2168898 (b (b (b (b (f 2172994) 2177090 o) 2194498 (f 4194304)) 4196352 (b (f 4198400) 4202496 (f 4204544))) 4226048 (b (b (f 4329604) 4331652 (f 4337796)) 4339844 (b (f 4357252) 6291456 (f 6297600))))) 6299648 (b (b (b (b (b (f 6323200) 6359106 o) 6363202 (f 6367298)) 6388802 (b (f 6426756) 6428804 (f 6434948))) 6454404 (b (b (f 6494406) 6502598 (f 8388608)) 8390656 (b (f 8392704) 8394752 (f 8396800)))) 8420352 (b (b (b (b (f 8659208) 8661256 o) 8663304 (f 8665352)) 8682760 (b (f 10485760) 10489856 (f 10496000))) 10517504 (b (b (f 10553410) 10557506 (f 10561602)) 10583106 (b (f 10756360) 10758408 (f 10760456)))))) 10779912 (b (b (b (b (b (b (f 10824010) 10828106 o) 12582912 (f 12584960)) 12595200 (b (f 12614656) 12718212 (f 12720260))) 12726404 (b (b (f 12745860) 12853512 (f 12855560)) 12857608 (b (f 12877064) 12988812 (f 12990860)))) 14680064 (b (b (b (b (f 14694400) 14711808 o) 14747714 (f 14760002)) 14777410 (b (f 14815364) 14825604 (f 14843012))) 14883014 (b (b (f 14891206) 14908614 (f 14950664)) 14956808 (b (f 14974216) 15018314 (f 15022410))))) 15039818 (b (b (b (b (b (f 15085964) 15088012 o) 15105420 (f 15153614)) 32505856 (b (f 32507904) 32509952 (f 32512000))) 32514048 (b (b (f 32516096) 32518144 (f 32520192)) 32537600 (b (f 32573506) 32577602 (f 32581698)))) 32585794 (b (b (b (f 32603202) 32641156 (f 32643204)) 32649348 (b (f 32651396) 32668804 (f 32716998))) 32776456 (b (b (f 32778504) 32780552 (f 32782600)) 32800008 (b (f 32848202) 32913804 (f 32996814))))))),
  (472, b (b (b (b (b (b (b (f 0) 65536 o) 131072 (f 196608)) 262144 (b (f 327680) 393216 (f 458752))) 1015808 (b (b (f 2097152) 2162688 (f 2164802)) 2228224 (b (f 2295874) 2359296 (f 2426946)))) 2490368 (b (b (b (b (f 2558018) 3112960 o) 3115074 (f 4194304)) 4259840 (b (f 4325376) 4329604 (f 4395140))) 4456448 (b (b (f 4521984) 4591748 (f 4657284)) 5210112 (b (f 5214340) 6291456 (f 6359106))))) 6426756 (b (b (b (b (b (f 6488064) 6490178 o) 6492292 (f 6494406)) 6553600 (b (f 6621250) 6688900 (f 6756550))) 7307264 (b (b (f 7309378) 7311492 (f 8388608)) 8454144 (b (f 8519680) 8585216 (f 8650752)))) 8659208 (b (b (b (b (f 8724744) 8790280 o) 8855816 (f 9404416)) 9412872 (b (f 10485760) 10553410 (f 10616832))) 10684482 (b (b (f 10756360) 10813440 (f 10815554)) 10821896 (b (f 10824010) 10887432 (f 10955082)))))) 11501568 (b (b (b (b (b (b (f 11503682) 11510024 o) 12582912 (f 12648448)) 12718212 (b (f 12783748) 12853512 (f 12919048))) 12976128 (b (b (f 12980356) 12984584 (f 12988812)) 13054348 (b (f 13598720) 13602948 (f 13607176)))) 14680064 (b (b (b (b (f 14747714) 14815364 o) 14883014 (f 14950664)) 15018314 (b (f 15085964) 15138816 (f 15140930))) 15143044 (b (b (f 15145158) 15147272 (f 15149386)) 15151500 (b (f 15153614) 15695872 (f 15697986))))) 15700100 (b (b (b (b (b (f 15702214) 15704328 o) 15706442 (f 15708556)) 32505856 (b (f 32571392) 32573506 (f 32636928))) 32641156 (b (b (f 32702464) 32704578 (f 32706692)) 32768000 (b (f 32776456) 32833536 (f 32835650)))) 32841992 (b (b (b (f 32899072) 32903300 (f 32907528)) 32964608 (b (f 32966722) 32968836 (f 32970950))) 32973064 (b (b (f 32975178) 32977292 (f 33521664)) 33523778 (b (f 33525892) 33530120 (f 33536462))))))),
  (476, b (b (b (b (b (b (b (b (b (f 0) 2048 o) 4096 (f 6144)) 8192 (b (b (f 10240) 12288 o) 14336 (f 31744))) 65536 (b (b (b (f 67584) 69632 o) 73728 (f 77824)) 97280 (b (f 131072) 133120 (f 135168)))) 139264 (b (b (b (b (f 141312) 162816 o) 196608 (f 202752)) 204800 (b (f 228352) 262144 (f 264192))) 266240 (b (b (b (f 268288) 270336 o) 293888 (f 327680)) 331776 (b (f 337920) 359424 (f 393216))))) 395264 (b (b (b (b (b (f 405504) 424960 o) 458752 (f 473088)) 490496 (b (f 1015808) 1017856 (f 1019904))) 1021952 (b (b (b (f 1024000) 1026048 o) 1028096 (f 1030144)) 1047552 (b (f 2097152) 2099200 (f 2101248)))) 2105344 (b (b (b (b (f 2109440) 2128896 o) 2162688 (f 2164736)) 2164802 (b (f 2166784) 2168898 (f 2170880))) 2172994 (b (b (b (f 2174976) 2177090 o) 2194432 (f 2194498)) 2228224 (b (f 2230272) 2232320 (f 2236416)))))) 2259968 (b (b (b (b (b (b (f 2295874) 2299970 o) 2304066 (f 2325570)) 2359296 (b (f 2361344) 2363392 (f 2367488))) 2391040 (b (b (b (f 2426946) 2431042 o) 2435138 (f 2456642)) 2490368 (b (f 2492416) 2502656 (f 2522112)))) 2558018 (b (b (b (b (f 2570306) 2587714 o) 3112960 (f 3115008)) 3115074 (b (f 3117056) 3119170 (f 3121152))) 3123266 (b (b (b (f 3125248) 3127362 o) 3144704 (f 3144770)) 4194304 (b (f 4196352) 4198400 (f 4202496))))) 4204544 (b (b (b (b (b (f 4226048) 4259840 o) 4261888 (f 4263936)) 4268032 (b (f 4291584) 4325376 (f 4327424))) 4329472 (b (b (b (f 4329604) 4331652 o) 4333568 (f 4335616)) 4337796 (b (f 4339844) 4357120 (f 4357252)))) 4395140 (b (b (b (b (f 4397188) 4403332 o) 4422788 (f 4456448)) 4458496 (b (f 4460544) 4464640 (f 4488192))) 4521984 (b (b (b (f 4526080) 4532224 o) 4553728 (f 4591748)) 4593796 (b (f 4599940) 4619396 (f 4657284))))))) 4667524 (b (b (b (b (b (b (b (f 4684932) 5210112 o) 5212160 (f 5214208)) 5214340 (b (b (f 5216388) 5218304 o) 5220352 (f 5222532))) 5224580 (b (b (b (f 5241856) 5241988 o) 6291456 (f 6297600)) 6299648 (b (f 6323200) 6359106 (f 6363202)))) 6367298 (b (b (b (b (f 6388802) 6426756 o) 6428804 (f 6434948)) 6454404 (b (f 6488064) 6490178 (f 6492292))) 6494208 (b (b (b (f 6494274) 6494340 o) 6494406 (f 6496256)) 6498370 (b (f 6500484) 6502598 (f 6519808))))) 6519874 (b (b (b (b (b (f 6519940) 6520006 o) 6553600 (f 6559744)) 6561792 (b (f 6585344) 6621250 (f 6625346))) 6629442 (b (b (b (f 6650946) 6688900 o) 6690948 (f 6697092)) 6716548 (b (f 6756550) 6764742 (f 6782150)))) 7307264 (b (b (b (b (f 7309378) 7311492 o) 7313408 (f 7313474)) 7313540 (b (f 7313606) 7315456 (f 7317570))) 7319684 (b (b (b (f 7321798) 7339008 o) 7339074 (f 7339140)) 8388608 (b (f 8390656) 8392704 (f 8394752)))))) 8396800 (b (b (b (b (b (b (f 8420352) 8454144 o) 8456192 (f 8458240)) 8462336 (b (f 8485888) 8519680 (f 8521728))) 8523776 (b (b (b (f 8527872) 8551424 o) 8585216 (f 8591360)) 8593408 (b (f 8616960) 8650752 (f 8652800)))) 8654848 (b (b (b (b (f 8656896) 8658944 o) 8659208 (f 8661256)) 8663304 (b (f 8665352) 8682496 (f 8682760))) 8724744 (b (b (b (f 8726792) 8728840 o) 8748296 (f 8790280)) 8792328 (b (f 8794376) 8813832 (f 8855816))))) 8861960 (b (b (b (b (b (f 8879368) 9404416 o) 9406464 (f 9408512)) 9410560 (b (f 9412608) 9412872 (f 9414920))) 9416968 (b (b (b (f 9419016) 9436160 o) 9436424 (f 10485760)) 10489856 (b (f 10496000) 10517504 (f 10553410)))) 10557506 (b (b (b (b (f 10561602) 10583106 o) 10616832 (f 10620928)) 10627072 (b (f 10648576) 10684482 (f 10688578))) 10692674 (b (b (b (f 10714178) 10756360 o) 10758408 (f 10760456)) 10779912 (b (f 10813440) 10815554 (f 10817536)))))))) 10819650 (b (b (b (b (b (b (b (b (f 10821896) 10823680 o) 10823746 (f 10823944)) 10824010 (b (b (f 10825992) 10828106 o) 10845184 (f 10845250))) 10845448 (b (b (b (f 10845514) 10887432 o) 10889480 (f 10891528)) 10910984 (b (f 10955082) 10959178 (f 10976586)))) 11501568 (b (b (b (b (f 11503682) 11505664 o) 11507778 (f 11510024)) 11511808 (b (f 11511874) 11512072 (f 11512138))) 11514120 (b (b (b (f 11516234) 11533312 o) 11533378 (f 11533576)) 12582912 (b (f 12584960) 12595200 (f 12614656))))) 12648448 (b (b (b (b (b (f 12650496) 12660736 o) 12680192 (f 12718212)) 12720260 (b (f 12726404) 12745860 (f 12783748))) 12785796 (b (b (b (f 12791940) 12811396 o) 12853512 (f 12855560)) 12857608 (b (f 12877064) 12919048 (f 12921096)))) 12923144 (b (b (b (b (f 12942600) 12976128 o) 12978176 (f 12980356)) 12982404 (b (f 12984584) 12986632 (f 12988416))) 12988548 (b (b (b (f 12988680) 12988812 o) 12990860 (f 13007872)) 13008004 (b (f 13008136) 13008268 (f 13054348)))))) 13056396 (b (b (b (b (b (b (f 13073804) 13598720 o) 13600768 (f 13602948)) 13604996 (b (f 13607176) 13609224 (f 13611008))) 13611140 (b (b (b (f 13611272) 13611404 o) 13613452 (f 13630464)) 13630596 (b (f 13630728) 14680064 (f 14694400)))) 14711808 (b (b (b (b (f 14747714) 14760002 o) 14777410 (f 14815364)) 14825604 (b (f 14843012) 14883014 (f 14891206))) 14908614 (b (b (b (f 14950664) 14956808 o) 14974216 (f 15018314)) 15022410 (b (f 15039818) 15085964 (f 15088012))))) 15105420 (b (b (b (b (b (f 15138816) 15140930 o) 15143044 (f 15145158)) 15147272 (b (f 15149386) 15151500 (f 15153152))) 15153218 (b (b (b (f 15153284) 15153350 o) 15153416 (f 15153482)) 15153548 (b (f 15153614) 15170560 (f 15170626)))) 15170692 (b (b (b (b (f 15170758) 15170824 o) 15170890 (f 15170956)) 15171022 (b (f 15695872) 15697986 (f 15700100))) 15702214 (b (b (b (f 15704328) 15706442 o) 15708556 (f 15710208)) 15710274 (b (f 15710340) 15710406 (f 15710472))))))) 15710538 (b (b (b (b (b (b (b (f 15710604) 15710670 o) 15727616 (f 15727682)) 15727748 (b (f 15727814) 15727880 (f 15727946))) 15728012 (b (b (b (f 32505856) 32507904 o) 32509952 (f 32512000)) 32514048 (b (f 32516096) 32518144 (f 32520192)))) 32537600 (b (b (b (b (f 32571392) 32573440 o) 32573506 (f 32575488)) 32577602 (b (f 32579584) 32581698 (f 32583680))) 32585794 (b (b (b (f 32603136) 32603202 o) 32636928 (f 32638976)) 32641024 (b (f 32641156) 32643204 (f 32645120))))) 32647168 (b (b (b (b (b (f 32649348) 32651396 o) 32668672 (f 32668804)) 32702464 (b (f 32704578) 32706692 (f 32708608))) 32708674 (b (b (b (f 32708740) 32708806 o) 32710656 (f 32712770)) 32714884 (b (f 32716998) 32734208 (f 32734274)))) 32734340 (b (b (b (b (f 32768000) 32770048 o) 32772096 (f 32774144)) 32776192 (b (f 32776456) 32778504 (f 32780552))) 32782600 (b (b (b (f 32799744) 32800008 o) 32833536 (f 32835650)) 32837632 (b (f 32839746) 32841992 (f 32843776)))))) 32843842 (b (b (b (b (b (b (f 32844040) 32844106 o) 32846088 (f 32848202)) 32865280 (b (f 32865346) 32865544 (f 32899072))) 32901120 (b (b (b (f 32903300) 32905348 o) 32907528 (f 32909576)) 32911360 (b (f 32911492) 32911624 (f 32911756)))) 32913804 (b (b (b (b (f 32930816) 32930948 o) 32931080 (f 32964608)) 32966722 (b (f 32968836) 32970950 (f 32973064))) 32975178 (b (b (b (f 32977292) 32978944 o) 32979010 (f 32979076)) 32979142 (b (f 32979208) 32979274 (f 32979340))))) 32979406 (b (b (b (b (b (f 32996352) 32996418 o) 32996484 (f 32996550)) 32996616 (b (f 32996682) 32996748 (f 33521664))) 33523712 (b (b (b (f 33523778) 33525760 o) 33525892 (f 33527808)) 33527874 (b (f 33527940) 33529856 (f 33530120)))) 33531904 (b (b (b (b (f 33531970) 33532168 o) 33533952 (f 33534084)) 33534216 (b (f 33536000) 33536066 (f 33536132))) 33536198 (b (b (b (f 33536264) 33536330 o) 33536396 (f 33553408)) 33553474 (b (f 33553540) 33553672 (f 33553870))))))))),
  (480, b (b (b (f 0) 1082401 (f 2164802)) 3247203 (b (f 4329604) 5412005 o)) 6494406 (b (b (f 8659208) 9741609 o) 10824010 (b (f 12988812) 16236015 o))),
  (484, b (b (b (b (b (b (f 0) 1024 o) 2048 (b (f 3072) 4096 o)) 5120 (b (b (f 6144) 7168 o) 8192 (b (f 9216) 10240 o))) 11264 (b (b (b (f 12288) 13312 o) 14336 (b (f 15360) 31744 o)) 1082401 (b (b (f 1084449) 1086497 o) 1088545 (f 1090593)))) 1092641 (b (b (b (b (f 1094689) 1096737 o) 1113121 (b (f 2164802) 2165826 o)) 2168898 (b (b (f 2169922) 2172994 o) 2174018 (f 2177090))) 2178114 (b (b (b (f 2194498) 3247203 o) 3251299 (b (f 3255395) 3259491 o)) 3275875 (b (b (f 4329604) 4330628 o) 4331652 (f 4332676))))) 4337796 (b (b (b (b (b (f 4338820) 4339844 o) 4340868 (b (f 4357252) 5412005 o)) 5414053 (b (b (f 5420197) 5422245 o) 5438629 (f 6494406))) 6495430 (b (b (b (f 6502598) 6503622 o) 6520006 (b (f 7584999) 8659208 o)) 8660232 (b (b (f 8661256) 8662280 o) 8663304 (f 8664328)))) 8665352 (b (b (b (b (f 8666376) 8682760 o) 9741609 (b (f 9743657) 9745705 o)) 9747753 (b (b (f 9764137) 10824010 o) 10825034 (f 10828106))) 10829130 (b (b (b (f 10845514) 11910507 o) 12988812 (b (f 12989836) 12990860 o)) 12991884 (b (b (f 13008268) 14073261 o) 15154638 (f 16252399)))))),
  (488, b (b (b (b (b (b (f 0) 32768 o) 65536 (b (f 98304) 131072 o)) 163840 (b (b (f 196608) 229376 o) 262144 (b (f 294912) 327680 o))) 360448 (b (b (b (f 393216) 425984 o) 458752 (b (f 491520) 1015808 o)) 1082401 (b (b (f 1147937) 1213473 o) 1279009 (f 1344545)))) 1410081 (b (b (b (b (f 1475617) 1541153 o) 2065441 (b (f 2164802) 2197570 o)) 2295874 (b (b (f 2328642) 2426946 o) 2459714 (f 2558018))) 2590786 (b (b (b (f 3115074) 3247203 o) 3378275 (b (f 3509347) 3640419 o)) 4164707 (b (b (f 4329604) 4362372 o) 4395140 (f 4427908))))) 4591748 (b (b (b (b (b (f 4624516) 4657284 o) 4690052 (b (f 5214340) 5412005 o)) 5477541 (b (b (f 5674149) 5739685 o) 6263973 (f 6494406))) 6527174 (b (b (b (f 6756550) 6789318 o) 7313606 (b (f 7838951) 8659208 o)) 8691976 (b (b (f 8724744) 8757512 o) 8790280 (f 8823048)))) 8855816 (b (b (b (b (f 8888584) 9412872 o) 9741609 (b (f 9807145) 9872681 o)) 9938217 (b (b (f 10462505) 10824010 o) 10856778 (f 10955082))) 10987850 (b (b (b (f 11512138) 12037483 o) 12988812 (b (f 13021580) 13054348 o)) 13087116 (b (b (f 13611404) 14136749 o) 15186382 (f 16760303)))))),
  (492, b (b (b (b (b (b (b (b (f 0) 1024 (f 2048)) 3072 (b (f 4096) 5120 (f 6144))) 7168 (b (b (f 8192) 9216 (f 10240)) 11264 (b (f 12288) 13312 (f 14336)))) 15360 (b (b (b (f 31744) 32768 (f 33792)) 34816 (b (f 36864) 38912 (f 40960))) 43008 (b (b (f 45056) 47104 (f 64512)) 65536 (b (f 66560) 67584 o)))) 69632 (b (b (b (b (f 70656) 73728 (f 74752)) 77824 (b (f 78848) 97280 (f 98304))) 101376 (b (b (f 102400) 106496 (f 110592)) 130048 (b (f 131072) 132096 o))) 133120 (b (b (b (f 134144) 135168 (f 139264)) 140288 (b (f 141312) 142336 (f 162816))) 163840 (b (b (f 165888) 168960 (f 172032)) 174080 (b (f 195584) 196608 o))))) 197632 (b (b (b (b (b (f 202752) 204800 (f 205824)) 228352 (b (f 229376) 236544 (f 237568))) 261120 (b (b (f 262144) 263168 (f 264192)) 265216 (b (f 266240) 267264 (f 268288)))) 269312 (b (b (b (f 270336) 293888 (f 294912)) 296960 (b (f 299008) 301056 (f 304128))) 326656 (b (b (f 327680) 328704 (f 331776)) 332800 (b (f 337920) 359424 o)))) 360448 (b (b (b (b (f 364544) 371712 (f 392192)) 393216 (b (f 394240) 395264 (f 396288))) 405504 (b (b (f 424960) 425984 (f 428032)) 439296 (b (f 457728) 458752 o))) 459776 (b (b (b (f 473088) 490496 (f 491520)) 506880 (b (f 523264) 1015808 (f 1016832))) 1017856 (b (b (f 1018880) 1019904 (f 1020928)) 1021952 (b (f 1022976) 1024000 o)))))) 1025024 (b (b (b (b (b (b (f 1026048) 1027072 (f 1028096)) 1029120 (b (f 1030144) 1031168 (f 1047552))) 1082401 (b (b (f 1084449) 1086497 (f 1088545)) 1090593 (b (f 1092641) 1094689 (f 1096737)))) 1113121 (b (b (b (f 1147937) 1149985 (f 1152033)) 1156129 (b (f 1160225) 1178657 (f 1213473))) 1215521 (b (b (f 1217569) 1221665 (f 1223713)) 1244193 (b (f 1279009) 1285153 o)))) 1287201 (b (b (b (b (f 1309729) 1344545 (f 1346593)) 1348641 (b (f 1350689) 1352737 (f 1375265))) 1410081 (b (b (f 1414177) 1420321 (f 1440801)) 1475617 (b (f 1477665) 1487905 o))) 1506337 (b (b (b (f 1541153) 1555489 (f 1571873)) 2065441 (b (f 2067489) 2069537 (f 2071585))) 2073633 (b (b (f 2075681) 2077729 (f 2079777)) 2096161 (b (f 2164802) 2165826 o))))) 2168898 (b (b (b (b (b (f 2169922) 2172994 (f 2174018)) 2177090 (b (f 2178114) 2194498 (f 2197570))) 2198594 (b (b (f 2201666) 2205762 (f 2209858)) 2227266 (b (f 2295874) 2296898 o))) 2299970 (b (b (b (f 2304066) 2305090 (f 2325570)) 2328642 (b (f 2333762) 2336834 (f 2358338))) 2426946 (b (b (f 2427970) 2431042 (f 2432066)) 2435138 (b (f 2456642) 2459714 o)))) 2463810 (b (b (b (b (f 2468930) 2489410 (f 2558018)) 2559042 (b (f 2570306) 2587714 (f 2590786))) 2604098 (b (b (f 2620482) 3115074 (f 3116098)) 3119170 (b (f 3120194) 3123266 o))) 3124290 (b (b (b (f 3127362) 3128386 (f 3144770)) 3247203 (b (f 3251299) 3255395 (f 3259491))) 3275875 (b (b (f 3378275) 3382371 (f 3386467)) 3406947 (b (f 3509347) 3513443 o))))))) 3517539 (b (b (b (b (b (b (b (f 3538019) 3640419 (f 3652707)) 3669091 (b (f 4164707) 4168803 (f 4172899))) 4176995 (b (b (f 4193379) 4329604 (f 4330628)) 4331652 (b (f 4332676) 4337796 (f 4338820)))) 4339844 (b (b (b (f 4340868) 4357252 (f 4362372)) 4363396 (b (f 4364420) 4370564 (f 4372612))) 4390020 (b (b (f 4395140) 4396164 (f 4397188)) 4403332 (b (f 4404356) 4422788 o)))) 4427908 (b (b (b (b (f 4430980) 4436100 (f 4455556)) 4591748 (b (f 4592772) 4593796 (f 4594820))) 4599940 (b (b (f 4619396) 4624516 (f 4626564)) 4633732 (b (f 4652164) 4657284 o))) 4658308 (b (b (b (f 4667524) 4684932 (f 4690052)) 4701316 (b (f 4717700) 5214340 (f 5215364))) 5216388 (b (b (f 5217412) 5222532 (f 5223556)) 5224580 (b (f 5225604) 5241988 o))))) 5412005 (b (b (b (b (b (f 5414053) 5420197 (f 5422245)) 5438629 (b (f 5477541) 5479589 (f 5485733))) 5504165 (b (b (f 5674149) 5676197 (f 5682341)) 5700773 (b (f 5739685) 5749925 (f 5766309)))) 6263973 (b (b (b (f 6266021) 6272165 (f 6274213)) 6290597 (b (f 6494406) 6495430 (f 6502598))) 6503622 (b (b (f 6520006) 6527174 (f 6528198)) 6535366 (b (f 6552774) 6756550 o)))) 6757574 (b (b (b (b (f 6764742) 6782150 (f 6789318)) 6798534 (b (f 6814918) 7313606 (f 7314630))) 7321798 (b (b (f 7322822) 7339206 (f 7576807)) 7584999 (b (f 7838951) 7847143 o))) 7863527 (b (b (b (f 8371431) 8659208 (f 8660232)) 8661256 (b (f 8662280) 8663304 (f 8664328))) 8665352 (b (b (f 8666376) 8682760 (f 8691976)) 8693000 (b (f 8694024) 8696072 o)))))) 8698120 (b (b (b (b (b (b (f 8715528) 8724744 (f 8725768)) 8726792 (b (f 8728840) 8729864 (f 8748296))) 8757512 (b (b (f 8760584) 8761608 (f 8781064)) 8790280 (b (f 8791304) 8792328 (f 8793352)))) 8794376 (b (b (b (f 8813832) 8823048 (f 8825096)) 8828168 (b (f 8846600) 8855816 (f 8856840))) 8861960 (b (b (f 8879368) 8888584 (f 8895752)) 8912136 (b (f 9412872) 9413896 o)))) 9414920 (b (b (b (b (f 9415944) 9416968 (f 9417992)) 9419016 (b (f 9420040) 9436424 (f 9741609))) 9743657 (b (b (f 9745705) 9747753 (f 9764137)) 9807145 (b (f 9809193) 9811241 o))) 9829673 (b (b (b (f 9872681) 9874729 (f 9876777)) 9895209 (b (f 9938217) 9944361 (f 9960745))) 10462505 (b (b (f 10464553) 10466601 (f 10468649)) 10485033 (b (f 10824010) 10825034 o))))) 10828106 (b (b (b (b (b (f 10829130) 10845514 (f 10856778)) 10857802 (b (f 10860874) 10878282 (f 10955082))) 10956106 (b (b (f 10959178) 10976586 (f 10987850)) 10992970 (b (f 11009354) 11512138 o))) 11513162 (b (b (b (f 11516234) 11517258 (f 11533642)) 11906411 (b (f 11910507) 12037483 (f 12041579))) 12057963 (b (b (f 12565867) 12988812 (f 12989836)) 12990860 (b (f 12991884) 13008268 o)))) 13021580 (b (b (b (b (f 13022604) 13023628 (f 13041036)) 13054348 (b (f 13055372) 13056396 (f 13073804))) 13087116 (b (b (f 13090188) 13106572 (f 13611404)) 13612428 (b (f 13613452) 13614476 o))) 13630860 (b (b (b (f 14071213) 14073261 (f 14136749)) 14138797 (b (f 14155181) 14663085 (f 15153614))) 15154638 (b (b (f 15186382) 15187406 (f 15203790)) 15711694 (b (f 16236015) 16776687 o)))))))),
  (496, b (b (b (b (b (b (f 0) 1048576 o) 1082401 (b (f 2097152) 2164802 o)) 3145728 (b (b (f 3179553) 3213378 o) 3247203 (b (f 4194304) 4329604 o))) 5242880 (b (b (b (f 5276705) 5378180 o) 5412005 (b (f 6291456) 6359106 o)) 6426756 (b (b (f 6494406) 7340032 o) 7373857 (f 7407682)))) 7441507 (b (b (b (b (f 7475332) 7509157 o) 7542982 (b (f 8388608) 8659208 o)) 9437184 (b (b (f 9471009) 9707784 o) 9741609 (f 10485760))) 10553410 (b (b (b (f 10756360) 10824010 o) 11534336 (b (f 11568161) 11601986 o)) 11635811 (b (b (f 11804936) 11838761 o) 11872586 (f 12582912))))) 12718212 (b (b (b (b (b (f 12853512) 12988812 o) 13631488 (b (f 13665313) 13766788 o)) 13800613 (b (b (f 13902088) 13935913 o) 14037388 (f 14680064))) 14747714 (b (b (b (f 14815364) 14883014 o) 14950664 (b (f 15018314) 15085964 o)) 15728640 (b (b (f 15762465) 15796290 o) 15830115 (f 15863940)))) 15897765 (b (b (b (b (f 15931590) 15965415 o) 15999240 (b (f 16033065) 16066890 o)) 16100715 (b (b (f 16134540) 16168365 o) 16202190 (f 32505856))) 32539681 (b (b (b (f 32573506) 32607331 o) 32641156 (b (f 32674981) 32708806 o)) 32776456 (b (b (f 32810281) 32844106 o) 32911756 (f 33013231)))))),
  (500, b (b (b (b (b (b (b (b (f 0) 1024 (f 2048)) 3072 (b (f 4096) 5120 (f 6144))) 7168 (b (b (f 8192) 9216 (f 10240)) 11264 (b (f 12288) 13312 (f 14336)))) 15360 (b (b (b (f 31744) 1048576 (f 1049600)) 1050624 (b (f 1052672) 1054720 (f 1056768))) 1058816 (b (b (f 1060864) 1062912 (f 1080320)) 1082401 (b (f 1084449) 1086497 o)))) 1088545 (b (b (b (b (f 1090593) 1092641 (f 1094689)) 1096737 (b (f 1113121) 2097152 (f 2098176))) 2099200 (b (b (f 2101248) 2102272 (f 2105344)) 2106368 (b (f 2109440) 2110464 o))) 2128896 (b (b (b (f 2164802) 2165826 (f 2168898)) 2169922 (b (f 2172994) 2174018 (f 2177090))) 2178114 (b (b (f 2194498) 3145728 (f 3148800)) 3149824 (b (f 3153920) 3158016 o))))) 3177472 (b (b (b (b (b (f 3179553) 3181601 (f 3183649)) 3187745 (b (f 3191841) 3210273 (f 3213378))) 3214402 (b (b (f 3217474) 3221570 (f 3225666)) 3243074 (b (f 3247203) 3251299 (f 3255395)))) 3259491 (b (b (b (f 3275875) 4194304 (f 4195328)) 4196352 (b (f 4197376) 4198400 (f 4202496))) 4203520 (b (b (f 4204544) 4205568 (f 4226048)) 4329604 (b (f 4330628) 4331652 o)))) 4332676 (b (b (b (b (f 4337796) 4338820 (f 4339844)) 4340868 (b (f 4357252) 5242880 (f 5244928))) 5248000 (b (b (f 5251072) 5253120 (f 5274624)) 5276705 (b (f 5278753) 5280801 o))) 5284897 (b (b (b (f 5286945) 5307425 (f 5378180)) 5379204 (b (f 5380228) 5386372 (f 5388420))) 5405828 (b (b (f 5412005) 5414053 (f 5420197)) 5422245 (b (f 5438629) 6291456 o)))))) 6292480 (b (b (b (b (b (b (f 6297600) 6299648 (f 6300672)) 6323200 (b (f 6359106) 6360130 (f 6363202))) 6367298 (b (b (f 6368322) 6388802 (f 6426756)) 6427780 (b (f 6428804) 6434948 (f 6435972)))) 6454404 (b (b (b (f 6494406) 6495430 (f 6502598)) 6503622 (b (f 6520006) 7340032 (f 7347200))) 7348224 (b (b (f 7371776) 7373857 (f 7380001)) 7382049 (b (f 7404577) 7407682 o)))) 7412802 (b (b (b (b (f 7415874) 7437378 (f 7441507)) 7445603 (b (f 7449699) 7470179 (f 7475332))) 7478404 (b (b (f 7483524) 7502980 (f 7509157)) 7511205 (b (f 7517349) 7535781 o))) 7542982 (b (b (b (f 7544006) 7551174 (f 7568582)) 7576807 (b (f 7584999) 8388608 (f 8389632))) 8390656 (b (b (f 8391680) 8392704 (f 8393728)) 8394752 (b (f 8395776) 8396800 o))))) 8420352 (b (b (b (b (b (f 8659208) 8660232 (f 8661256)) 8662280 (b (f 8663304) 8664328 (f 8665352))) 8666376 (b (b (f 8682760) 9437184 (f 9439232)) 9441280 (b (f 9443328) 9446400 o))) 9468928 (b (b (b (f 9471009) 9473057 (f 9475105)) 9477153 (b (f 9479201) 9501729 (f 9707784))) 9708808 (b (b (f 9709832) 9711880 (f 9713928)) 9731336 (b (f 9741609) 9743657 o)))) 9745705 (b (b (b (b (f 9747753) 9764137 (f 10485760)) 10486784 (b (f 10489856) 10490880 (f 10496000))) 10517504 (b (b (f 10553410) 10554434 (f 10557506)) 10558530 (b (f 10561602) 10583106 o))) 10756360 (b (b (b (f 10757384) 10758408 (f 10760456)) 10761480 (b (f 10779912) 10824010 (f 10825034))) 10828106 (b (b (f 10829130) 10845514 (f 11534336)) 11538432 (b (f 11545600) 11566080 o))))))) 11568161 (b (b (b (b (b (b (b (f 11572257) 11578401 (f 11598881)) 11601986 (b (f 11606082) 11611202 (f 11631682))) 11635811 (b (b (f 11639907) 11644003 (f 11664483)) 11804936 (b (f 11808008) 11809032 (f 11828488)))) 11838761 (b (b (b (f 11840809) 11842857 (f 11861289)) 11872586 (b (f 11873610) 11876682 (f 11894090))) 11906411 (b (b (f 11910507) 12582912 (f 12583936)) 12584960 (b (f 12585984) 12595200 o)))) 12614656 (b (b (b (b (f 12718212) 12719236 (f 12720260)) 12721284 (b (f 12726404) 12745860 (f 12853512))) 12854536 (b (b (f 12855560) 12856584 (f 12857608)) 12877064 (b (f 12988812) 12989836 o))) 12990860 (b (b (b (f 12991884) 13008268 (f 13631488)) 13633536 (b (f 13644800) 13663232 (f 13665313))) 13667361 (b (b (f 13677601) 13696033 (f 13766788)) 13768836 (b (f 13776004) 13794436 o))))) 13800613 (b (b (b (b (b (f 13802661) 13808805 (f 13827237)) 13902088 (b (f 13904136) 13907208 (f 13925640))) 13935913 (b (b (f 13937961) 13940009 (f 13958441)) 14037388 (b (f 14038412) 14039436 (f 14056844)))) 14071213 (b (b (b (f 14073261) 14680064 (f 14681088)) 14694400 (b (f 14711808) 14747714 (f 14748738))) 14760002 (b (b (f 14777410) 14815364 (f 14816388)) 14825604 (b (f 14843012) 14883014 o)))) 14884038 (b (b (b (b (f 14891206) 14908614 (f 14950664)) 14951688 (b (f 14956808) 14974216 (f 15018314))) 15019338 (b (b (f 15022410) 15039818 (f 15085964)) 15086988 (b (f 15088012) 15105420 o))) 15153614 (b (b (b (f 15154638) 15728640 (f 15744000)) 15760384 (b (f 15762465) 15776801 (f 15793185))) 15796290 (b (b (f 15809602) 15825986 (f 15830115)) 15842403 (b (f 15858787) 15863940 o)))))) 15875204 (b (b (b (b (b (b (f 15891588) 15897765 (f 15908005)) 15924389 (b (f 15931590) 15940806 (f 15957190))) 15965415 (b (b (f 15973607) 15989991 (f 15999240)) 16006408 (b (f 16022792) 16033065 (f 16039209)))) 16055593 (b (b (b (f 16066890) 16072010 (f 16088394)) 16100715 (b (f 16104811) 16121195 (f 16134540))) 16137612 (b (b (f 16153996) 16168365 (f 16170413)) 16186797 (b (f 16202190) 16203214 o)))) 16219598 (b (b (b (b (f 16236015) 32505856 (f 32506880)) 32507904 (b (f 32508928) 32509952 (f 32510976))) 32512000 (b (b (f 32513024) 32514048 (f 32515072)) 32516096 (b (f 32517120) 32518144 o))) 32519168 (b (b (b (f 32520192) 32521216 (f 32537600)) 32539681 (b (f 32541729) 32543777 (f 32545825))) 32547873 (b (b (f 32549921) 32551969 (f 32554017)) 32570401 (b (f 32573506) 32574530 o))))) 32577602 (b (b (b (b (b (f 32578626) 32581698 (f 32582722)) 32585794 (b (f 32586818) 32603202 (f 32607331))) 32611427 (b (b (f 32615523) 32619619 (f 32636003)) 32641156 (b (f 32642180) 32643204 o))) 32644228 (b (b (b (f 32649348) 32650372 (f 32651396)) 32652420 (b (f 32668804) 32674981 (f 32677029))) 32683173 (b (b (f 32685221) 32701605 (f 32708806)) 32709830 (b (f 32716998) 32718022 o)))) 32734406 (b (b (b (b (f 32750823) 32776456 (f 32777480)) 32778504 (b (f 32779528) 32780552 (f 32781576))) 32782600 (b (b (f 32783624) 32800008 (f 32810281)) 32812329 (b (f 32814377) 32816425 o))) 32832809 (b (b (b (f 32844106) 32845130 (f 32848202)) 32849226 (b (f 32865610) 32882027 (f 32911756))) 32912780 (b (b (f 32913804) 32914828 (f 32931212)) 32947629 (b (f 32980430) 33029615 o)))))))),
  (504, b (b (b (b (b (b (b (b (f 0) 32768 (f 65536)) 98304 (b (f 131072) 163840 (f 196608))) 229376 (b (b (f 262144) 294912 (f 327680)) 360448 (b (f 393216) 425984 (f 458752)))) 491520 (b (b (b (f 1015808) 1048576 (f 1081344)) 1082401 (b (f 1114112) 1147937 (f 1179648))) 1213473 (b (b (f 1245184) 1279009 (f 1310720)) 1344545 (b (f 1376256) 1410081 o)))) 1441792 (b (b (b (b (f 1475617) 1507328 (f 1541153)) 2064384 (b (f 2065441) 2097152 (f 2129920))) 2162688 (b (b (f 2164802) 2197570 (f 2228224)) 2260992 (b (f 2295874) 2328642 o))) 2359296 (b (b (b (f 2392064) 2426946 (f 2459714)) 2490368 (b (f 2523136) 2558018 (f 2590786))) 3112960 (b (b (f 3115074) 3145728 (f 3179553)) 3213378 (b (f 3244032) 3245089 o))))) 3246146 (b (b (b (b (b (f 3247203) 3276800 (f 3310625)) 3344450 (b (f 3378275) 3407872 (f 3441697))) 3475522 (b (b (f 3509347) 3538944 (f 3572769)) 3606594 (b (f 3640419) 4161536 (f 4162593)))) 4163650 (b (b (b (f 4164707) 4194304 (f 4227072)) 4259840 (b (f 4292608) 4325376 (f 4329604))) 4362372 (b (b (f 4395140) 4427908 (f 4456448)) 4489216 (b (f 4521984) 4554752 o)))) 4591748 (b (b (b (b (f 4624516) 4657284 (f 4690052)) 5210112 (b (f 5214340) 5242880 (f 5276705))) 5308416 (b (b (f 5342241) 5378180 (f 5406720)) 5407777 (b (f 5410948) 5412005 o))) 5443716 (b (b (b (f 5477541) 5505024 (f 5538849)) 5570560 (b (f 5604385) 5640324 (f 5674149))) 5705860 (b (b (f 5739685) 6258688 (f 6259745)) 6262916 (b (f 6263973) 6291456 o)))))) 6324224 (b (b (b (b (b (b (f 6359106) 6391874 (f 6426756)) 6459524 (b (f 6488064) 6490178 (f 6492292))) 6494406 (b (b (f 6527174) 6553600 (f 6586368)) 6621250 (b (f 6654018) 6688900 (f 6721668)))) 6756550 (b (b (b (f 6789318) 7307264 (f 7309378)) 7311492 (b (f 7313606) 7340032 (f 7373857))) 7407682 (b (b (f 7441507) 7475332 (f 7509157)) 7542982 (b (f 7569408) 7570465 o)))) 7571522 (b (b (b (b (f 7572579) 7573636 (f 7574693)) 7575750 (b (f 7576807) 7602176 (f 7636001))) 7669826 (b (b (f 7703651) 7737476 (f 7771301)) 7805126 (b (f 7838951) 8355840 o))) 8356897 (b (b (b (f 8357954) 8359011 (f 8360068)) 8361125 (b (f 8362182) 8388608 (f 8421376))) 8454144 (b (b (f 8486912) 8519680 (f 8552448)) 8585216 (b (f 8617984) 8650752 o))))) 8659208 (b (b (b (b (b (f 8691976) 8724744 (f 8757512)) 8790280 (b (f 8823048) 8855816 (f 8888584))) 9404416 (b (b (f 9412872) 9437184 (f 9471009)) 9502720 (b (f 9536545) 9568256 o))) 9602081 (b (b (b (f 9633792) 9667617 (f 9707784)) 9732096 (b (f 9733153) 9740552 (f 9741609))) 9773320 (b (b (f 9807145) 9838856 (f 9872681)) 9904392 (b (f 9938217) 10452992 o)))) 10454049 (b (b (b (b (f 10461448) 10462505 (f 10485760)) 10518528 (b (f 10553410) 10586178 (f 10616832))) 10649600 (b (b (f 10684482) 10717250 (f 10756360)) 10789128 (b (f 10813440) 10815554 o))) 10821896 (b (b (b (f 10824010) 10856778 (f 10887432)) 10920200 (b (f 10955082) 10987850 (f 11501568))) 11503682 (b (b (f 11510024) 11512138 (f 11534336)) 11568161 (b (f 11601986) 11635811 o))))))) 11665408 (b (b (b (b (b (b (b (f 11699233) 11733058 (f 11766883)) 11804936 (b (f 11838761) 11872586 (f 11894784))) 11895841 (b (b (f 11896898) 11897955 (f 11903240)) 11904297 (b (f 11905354) 11906411 (f 11936008)))) 11969833 (b (b (b (f 12003658) 12037483 (f 12550144)) 12551201 (b (f 12552258) 12553315 (f 12558600))) 12559657 (b (b (f 12560714) 12582912 (f 12615680)) 12648448 (b (f 12681216) 12718212 o)))) 12750980 (b (b (b (b (f 12783748) 12816516 (f 12853512)) 12886280 (b (f 12919048) 12951816 (f 12976128))) 12980356 (b (b (f 12984584) 12988812 (f 13021580)) 13054348 (b (f 13087116) 13598720 o))) 13602948 (b (b (b (f 13607176) 13611404 (f 13631488)) 13665313 (b (f 13697024) 13730849 (f 13766788))) 13800613 (b (b (f 13832324) 13866149 (f 13902088)) 13935913 (b (f 13967624) 14001449 o))))) 14037388 (b (b (b (b (b (f 14057472) 14058529 (f 14061700)) 14062757 (b (f 14065928) 14066985 (f 14070156))) 14071213 (b (b (f 14102924) 14136749 (f 14647296)) 14648353 (b (f 14651524) 14652581 (f 14655752)))) 14656809 (b (b (b (f 14659980) 14680064 (f 14712832)) 14747714 (b (f 14780482) 14815364 (f 14848132))) 14883014 (b (b (f 14915782) 14950664 (f 14983432)) 15018314 (b (f 15051082) 15085964 o)))) 15118732 (b (b (b (b (f 15138816) 15140930 (f 15143044)) 15145158 (b (f 15147272) 15149386 (f 15151500))) 15153614 (b (b (f 15186382) 15695872 (f 15697986)) 15700100 (b (f 15702214) 15704328 o))) 15706442 (b (b (b (f 15708556) 15728640 (f 15762465)) 15796290 (b (f 15830115) 15863940 (f 15897765))) 15931590 (b (b (f 15965415) 15999240 (f 16033065)) 16066890 (b (f 16100715) 16134540 o)))))) 16168365 (b (b (b (b (b (b (f 16202190) 16220160 (f 16221217)) 16222274 (b (f 16223331) 16224388 (f 16225445))) 16226502 (b (b (f 16227559) 16228616 (f 16229673)) 16230730 (b (f 16231787) 16232844 (f 16233901)))) 16234958 (b (b (b (f 16236015) 16744448 (f 16745505)) 16746562 (b (f 16747619) 16748676 (f 16749733))) 16750790 (b (b (f 16751847) 16752904 (f 16753961)) 16755018 (b (f 16756075) 16757132 o)))) 16758189 (b (b (b (b (f 16759246) 32505856 (f 32538624)) 32539681 (b (f 32571392) 32573506 (f 32604160))) 32605217 (b (b (f 32606274) 32607331 (f 32636928)) 32641156 (b (f 32669696) 32670753 o))) 32673924 (b (b (b (f 32674981) 32702464 (f 32704578)) 32706692 (b (f 32708806) 32735232 (f 32736289))) 32737346 (b (b (f 32738403) 32739460 (f 32740517)) 32741574 (b (f 32768000) 32776456 o))))) 32800768 (b (b (b (b (b (f 32801825) 32809224 (f 32810281)) 32833536 (b (f 32835650) 32841992 (f 32844106))) 32866304 (b (b (f 32867361) 32868418 (f 32869475)) 32874760 (b (f 32875817) 32876874 o))) 32899072 (b (b (b (f 32903300) 32907528 (f 32911756)) 32931840 (b (f 32932897) 32936068 (f 32937125))) 32940296 (b (b (f 32941353) 32944524 (f 32964608)) 32966722 (b (f 32968836) 32970950 o)))) 32973064 (b (b (b (b (f 32975178) 32977292 (f 32997376)) 32998433 (b (f 32999490) 33000547 (f 33001604))) 33002661 (b (b (f 33003718) 33004775 (f 33005832)) 33006889 (b (f 33007946) 33009003 o))) 33010060 (b (b (b (f 33011117) 33012174 (f 33521664)) 33522721 (b (f 33523778) 33524835 (f 33525892))) 33526949 (b (b (f 33528006) 33530120 (f 33531177)) 33532234 (b (f 33534348) 33537519 o))))))))]

end PEqualNP.Outside.L_meta_171510

theorem PEqualNP.Outside.L_meta_171510 : (¬ (PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 5 => (11770880 : ℕ).testBit (5 * u.val + v.val)) 6)) := by
  exact PEqualNP.Outside.L_meta_171510.main' 5 5 33554431 11770880 508 6 [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416] [2, 3, 4, 5, 6, 7, 8] PEqualNP.Outside.L_meta_171510.tbl
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
