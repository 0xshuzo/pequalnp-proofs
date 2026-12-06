import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1699
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem fold_length (gs : List Gate) (w : List Bool) :
    (gs.foldl step w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => simp [List.foldl_cons, ih, step]; omega

theorem fold_prefix (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl step w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, ih _ (by simp [step]; omega)]
    simp only [step, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

def Good (n : ℕ) (gs : List Gate) : Prop :=
  (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) ∧
  ∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < n + j

def Has {X : Type} (L : List (X → Bool)) (gs : List Gate) (f : X → Bool) : Prop :=
  ∃ j < L.length + gs.length, ∀ x, (gs.foldl step (L.map (fun g => g x))).getD j false = f x

def Reach {X : Type} (L : List (X → Bool)) (s : ℕ) (P : (X → Bool) → Prop) : Prop :=
  ∃ gs : List Gate, Good L.length gs ∧ gs.length = s ∧ ∀ f, P f → Has L gs f

theorem reach_zero {X : Type} (L : List (X → Bool)) : Reach L 0 (fun f => f ∈ L) := by
  refine ⟨[], ⟨by simp, by simp⟩, rfl, ?_⟩
  intro f hf
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
  refine ⟨j, by simpa using hj, fun x => ?_⟩
  simp [List.getD_eq_getElem?_getD, hj]

theorem reach_weaken {X : Type} {L : List (X → Bool)} {s : ℕ} {P Q : (X → Bool) → Prop}
    (h : Reach L s P) (hq : ∀ f, Q f → P f) : Reach L s Q := by
  obtain ⟨gs, g1, g2, g3⟩ := h
  exact ⟨gs, g1, g2, fun f hf => g3 f (hq f hf)⟩

theorem reach_le {X : Type} {L : List (X → Bool)} {s t : ℕ} {P : (X → Bool) → Prop}
    (h : Reach L s P) (hst : s = t) : Reach L t P := hst ▸ h

theorem reach_gate {X : Type} {L : List (X → Bool)} {s : ℕ} {P : (X → Bool) → Prop}
    (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (h : Reach L s P) (f g : X → Bool) (hf : P f) (hg : P g) :
    Reach L (s+1) (fun u => P u ∨ u = fun x => op.eval [f x, g x]) := by
  obtain ⟨gs, ⟨gm, gr⟩, glen, gh⟩ := h
  obtain ⟨jf, hjf, ef⟩ := gh f hf
  obtain ⟨jg, hjg, eg⟩ := gh g hg
  refine ⟨gs ++ [⟨op, [jf, jg]⟩], ⟨?_, ?_⟩, by simp [glen], ?_⟩
  · intro g' hg'
    rcases List.mem_append.mp hg' with h' | h'
    · exact gm g' h'
    · simp only [List.mem_singleton] at h'
      subst h'
      refine ⟨?_, by simp⟩
      rcases hop with rfl | rfl <;> simp
  · intro j hj i hi
    simp only [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_or_ge j gs.length with hl | hl
    · have : (gs ++ [(⟨op, [jf, jg]⟩ : Gate)]).getD j (⟨GateOp.or, []⟩ : Gate) = gs.getD j ⟨GateOp.or, []⟩ := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hl]
      rw [this] at hi
      exact gr j hl i hi
    · have hj' : j = gs.length := by omega
      subst hj'
      have : (gs ++ [(⟨op, [jf, jg]⟩ : Gate)]).getD gs.length (⟨GateOp.or, []⟩ : Gate) = ⟨op, [jf, jg]⟩ := by
        simp
      rw [this] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> omega
  · have keep : ∀ u, Has L gs u → Has L (gs ++ [⟨op, [jf, jg]⟩]) u := by
      rintro u ⟨j, hj, e⟩
      refine ⟨j, by simp; omega, fun x => ?_⟩
      rw [List.foldl_append, fold_prefix _ _ _ (by rw [fold_length]; simpa using hj)]
      exact e x
    rintro u (hu | rfl)
    · exact keep u (gh u hu)
    · refine ⟨L.length + gs.length, by simp, fun x => ?_⟩
      have hlen : (gs.foldl step (L.map (fun g => g x))).length = L.length + gs.length := by
        rw [fold_length]; simp
      rw [List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, step]
      rw [← hlen]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some, List.map_cons, List.map_nil]
      have a1 := ef x
      have a2 := eg x
      simp only [List.getD_eq_getElem?_getD] at a1 a2
      rw [a1, a2]

theorem fold_mono (gs : List Gate) (hg : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hl : a.length = b.length)
    (h : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl step a).getD i false = true → (gs.foldl step b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact h
  | cons g gs ih =>
    simp only [List.foldl_cons]
    apply ih (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg'))
    · simp [step, hl]
    · have hev : g.op.eval (g.inputs.map fun i => a.getD i false) = true →
          g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
        rcases hg g (List.mem_cons_self) with ho | ho <;> rw [ho] <;>
          simp only [GateOp.eval, List.all_eq_true, List.any_eq_true, List.mem_map, id_eq] <;>
          intro hh
        · rintro _ ⟨i, hi, rfl⟩
          exact h i (hh _ ⟨i, hi, rfl⟩)
        · obtain ⟨_, ⟨i, hi, rfl⟩, hv⟩ := hh
          exact ⟨_, ⟨i, hi, rfl⟩, h i hv⟩
      intro i hi
      simp only [step, List.getD_eq_getElem?_getD] at hi ⊢
      rcases Nat.lt_or_ge i a.length with hlt | hge
      · rw [List.getElem?_append_left hlt] at hi
        rw [List.getElem?_append_left (hl ▸ hlt)]
        have := h i
        simp only [List.getD_eq_getElem?_getD] at this
        exact this hi
      · rw [List.getElem?_append_right hge] at hi
        rw [List.getElem?_append_right (hl ▸ hge), ← hl]
        rcases Nat.eq_or_lt_of_le hge with he | hlt2
        · subst he
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hi ⊢
          exact hev hi
        · have : 0 < i - a.length := by omega
          obtain ⟨m, hm⟩ : ∃ m, i - a.length = m + 1 := ⟨i - a.length - 1, by omega⟩
          rw [hm] at hi
          simp at hi

theorem no_pair {X : Type} (A : Finset X) (L : List (X → Bool)) (C : Circuit)
    (hC : Monotone2 C) (x y : X) (hx : x ∈ A) (hy : y ∈ A)
    (hxy : ∀ g ∈ L, g x = true → g y = true) (f : X → Bool) (hfx : f x = true) (hfy : f y = false)
    (j : ℕ) (hj : ∀ z ∈ A, (C.wires (L.map (fun g => g z))).getD j false = f z) : False := by
  have hg : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or := by
    intro g hg
    have := (hC g hg).1
    simpa using this
  have key := fold_mono C.gates hg (L.map (fun g => g x)) (L.map (fun g => g y)) (by simp) (by
    intro i hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map] at hi ⊢
    rcases hgi : L[i]? with _ | g
    · rw [hgi] at hi; simp at hi
    · rw [hgi] at hi
      simp only [Option.map_some, Option.getD_some] at hi ⊢
      exact hxy g (List.mem_of_getElem? hgi) hi) j
  have e1 := hj x hx
  have e2 := hj y hy
  have := key (by rw [← e1] at hfx; exact hfx)
  change (C.wires _).getD j false = true at this
  rw [e2, hfy] at this
  exact absurd this (by simp)

theorem lower {X : Type} [DecidableEq (X → Bool)] (A : Finset X) (L : List (X → Bool))
    (T U : Finset (X → Bool)) (C : Circuit)
    (hsep : ∀ f ∈ T, ∀ g ∈ T, (∀ x ∈ A, f x = g x) → f = g)
    (hin : ∀ f ∈ T, ∀ g ∈ L, (∀ x ∈ A, g x = f x) → f ∈ U)
    (hreal : ∀ f ∈ T, ∃ j < L.length + C.size, ∀ x ∈ A,
      (C.wires (L.map (fun g => g x))).getD j false = f x) :
    (T \ U).card ≤ C.size := by
  classical
  choose! φ hφ1 hφ2 using hreal
  have hmaps : ∀ f ∈ T \ U, φ f ∈ Finset.Ico L.length (L.length + C.size) := by
    intro f hf
    rw [Finset.mem_sdiff] at hf
    rw [Finset.mem_Ico]
    refine ⟨?_, hφ1 f hf.1⟩
    by_contra hlt
    rw [not_le] at hlt
    apply hf.2
    refine hin f hf.1 (L[φ f]) (List.getElem_mem _) (fun x hx => ?_)
    rw [← hφ2 f hf.1 x hx]
    change _ = (C.gates.foldl step _).getD _ false
    rw [fold_prefix _ _ _ (by simpa using hlt)]
    simp [List.getD_eq_getElem?_getD, hlt]
  have hinj : Set.InjOn φ (T \ U : Finset (X → Bool)) := by
    intro f hf g hg he
    simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe] at hf hg
    apply hsep f hf.1 g hg.1
    intro x hx
    rw [← hφ2 f hf.1 x hx, ← hφ2 g hg.1 x hx, he]
  have := Finset.card_le_card_of_injOn φ hmaps hinj
  simpa using this

def kf : Fin 13 → (Fin 4 → Bool) → Bool :=
  ![fun b => !b 0, fun b => !b 1, fun b => !b 2, fun b => !b 3,
    fun b => !b 0 && !b 1, fun b => !b 1 && !b 2, fun b => !b 2 && !b 3,
    fun b => b 0 && !b 1, fun b => b 1 && !b 2, fun b => b 2 && !b 3,
    fun b => !b 0 && b 1, fun b => !b 1 && b 2, fun b => !b 2 && b 3]

def rf : Fin 10 → (Fin 4 → Bool) → Bool :=
  ![fun b => b 0, fun b => b 1, fun b => b 2, fun b => b 3,
    fun b => b 0 == b 1, fun b => b 1 == b 2, fun b => b 2 == b 3,
    fun b => !(b 0 == b 1), fun b => !(b 1 == b 2), fun b => !(b 2 == b 3)]

def gm : Fin 3 → Fin 4 → ℕ := ![![22, 25, 5, 2], ![1, 22, 12, 19], ![3, 20, 14, 17]]

def tab (τ : Fin 3) (t : Fin 4) (d : Fin 5) : Bool := Nat.testBit (gm τ t) d

def alt (β : Bool) (t : Fin 4) : Bool := xor β (t.val % 2 == 1)

theorem fa : ∀ τ : Fin 3, ∀ κ κ' : Fin 13,
    (∀ d : Fin 5, kf κ (fun t => tab τ t d) = kf κ' (fun t => tab τ t d)) →
    kf κ (fun _ => false) = kf κ' (fun _ => false) → κ = κ' := by decide

theorem fb : ∀ τ τ' : Fin 3, ∀ κ κ' : Fin 13, kf κ (fun _ => false) = false →
    kf κ' (fun _ => false) = false →
    (∀ d : Fin 5, kf κ (fun t => tab τ t d) = kf κ' (fun t => tab τ' t d)) →
    κ = κ' ∧ τ = τ' := by decide

theorem fc : ∀ κ : Fin 13, kf κ (fun _ => true) = false := by decide

theorem fd : ∀ κ : Fin 13, kf κ (fun _ => false) = false →
    kf κ (alt true) ≠ kf κ (alt false) := by decide

theorem fe : ∀ τ : Fin 3, ∀ κ : Fin 13, kf κ (fun _ => false) = false →
    ∃ d : Fin 5, kf κ (fun t => tab τ t d) = true := by decide

theorem ff1 : ∀ τ : Fin 3, ∀ κ : Fin 13, ∀ ρ : Fin 10,
    (∀ d : Fin 5, rf ρ (fun t => tab τ t d) = kf κ (fun t => tab τ t d)) →
    rf ρ (fun _ => false) = kf κ (fun _ => false) →
    rf ρ (fun _ => true) = kf κ (fun _ => true) → False := by decide

theorem ff2 : ∀ τ τ' : Fin 3, ∀ κ : Fin 13, ∀ ρ : Fin 10,
    (∀ d : Fin 5, rf ρ (fun t => tab τ' t d) = kf κ (fun t => tab τ t d)) →
    rf ρ (fun _ => false) = kf κ (fun _ => false) →
    rf ρ (fun _ => true) = kf κ (fun _ => false) →
    rf ρ (fun _ => false) = kf κ (fun _ => true) → False := by decide

def vtx {k : ℕ} (i : Fin k) (t : Fin 4) : Fin (4*k) := ⟨4*i.val+t.val, by omega⟩

noncomputable def pat {k : ℕ} (i : Fin k) (x : Finset (Fin (4*k))) : Fin 4 → Bool :=
  fun t => @decide (vtx i t ∈ x) (Classical.propDecidable _)

def blk {k : ℕ} (j : Fin k) : Finset (Fin (4*k)) := Finset.univ.filter (fun v => v.val/4 = j.val)

def zp {k : ℕ} (c : ℕ) : Finset (Fin (4*k)) :=
  Finset.univ.filter (fun v => xor (Nat.testBit (v.val/4/3) c) (v.val % 4 % 2 == 1))

def tp {k : ℕ} (i : Fin k) : Fin 3 := ⟨i.val % 3, by omega⟩

def gp {k : ℕ} (d : Fin 5) : Finset (Fin (4*k)) :=
  Finset.univ.filter (fun v => tab ⟨v.val/4 % 3, by omega⟩ ⟨v.val % 4, by omega⟩ d = true)

def samp (k h : ℕ) : Finset (Finset (Fin (4*k))) :=
  insert ∅ ((Finset.univ.image blk ∪ (Finset.univ : Finset (Fin h)).image (fun c => zp c.val)) ∪
    Finset.univ.image gp)

theorem samp_card (k h : ℕ) : (samp k h).card ≤ k + 6 + h := by
  unfold samp
  refine (Finset.card_insert_le _ _).trans ?_
  have h1 := Finset.card_union_le ((Finset.univ.image (blk (k := k)) ∪
    (Finset.univ : Finset (Fin h)).image (fun c => zp (k := k) c.val))) (Finset.univ.image (gp (k := k)))
  have h2 := Finset.card_union_le (Finset.univ.image (blk (k := k)))
    ((Finset.univ : Finset (Fin h)).image (fun c => zp (k := k) c.val))
  have h3 := (Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := blk (k := k)))
  have h4 := (Finset.card_image_le (s := (Finset.univ : Finset (Fin h))) (f := fun c => zp (k := k) c.val))
  have h5 := (Finset.card_image_le (s := (Finset.univ : Finset (Fin 5))) (f := gp (k := k)))
  simp only [Finset.card_univ, Fintype.card_fin] at h3 h4 h5
  omega

theorem vtx_div {k : ℕ} (i : Fin k) (t : Fin 4) : (vtx i t).val / 4 = i.val := by
  simp only [vtx]; omega

theorem pat_empty {k : ℕ} (i : Fin k) : pat i ∅ = fun _ => false := by
  funext t; simp [pat]

theorem pat_blk {k : ℕ} (i j : Fin k) : pat i (blk j) = fun _ => decide (j = i) := by
  funext t
  simp only [pat, blk, Finset.mem_filter, Finset.mem_univ, true_and, vtx_div]
  rw [decide_eq_decide, Fin.ext_iff]
  exact eq_comm

theorem pat_zp {k : ℕ} (i : Fin k) (c : ℕ) : pat i (zp c) = alt (Nat.testBit (i.val/3) c) := by
  funext t
  simp only [pat, zp, Finset.mem_filter, Finset.mem_univ, true_and, alt, vtx]
  have e1 : (4 * i.val + t.val) / 4 / 3 = i.val / 3 := by omega
  have e2 : (4 * i.val + t.val) % 4 % 2 = t.val % 2 := by omega
  rw [e1, e2]
  generalize (i.val / 3).testBit c = a
  generalize (t.val % 2 == 1) = b
  cases a <;> cases b <;> rfl

theorem pat_gp {k : ℕ} (i : Fin k) (d : Fin 5) : pat i (gp d) = fun t => tab (tp i) t d := by
  funext t
  simp only [pat, gp, Finset.mem_filter, Finset.mem_univ, true_and, vtx, tp]
  have e1 : (4 * i.val + t.val) / 4 % 3 = i.val % 3 := by omega
  have e2 : (4 * i.val + t.val) % 4 = t.val := by omega
  simp only [e1, e2, Fin.eta, Bool.decide_eq_true]

theorem mem_e {k h : ℕ} : (∅ : Finset (Fin (4*k))) ∈ samp k h := by simp [samp]
theorem mem_b {k h : ℕ} (j : Fin k) : blk j ∈ samp k h := by simp [samp]
theorem mem_z {k h : ℕ} (c : Fin h) : zp (k := k) c.val ∈ samp k h := by
  simp only [samp, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inr (Or.inl (Or.inr ⟨c, rfl⟩))
theorem mem_g {k h : ℕ} (d : Fin 5) : gp d ∈ samp k h := by simp [samp]

theorem sep1 {k h : ℕ} (hk : k ≤ 3*2^h) (i i' : Fin k) (κ κ' : Fin 13)
    (hA : ∀ x ∈ samp k h, kf κ (pat i x) = kf κ' (pat i' x)) : i = i' ∧ κ = κ' := by
  have hG : ∀ d : Fin 5, kf κ (fun t => tab (tp i) t d) = kf κ' (fun t => tab (tp i') t d) := by
    intro d; have := hA _ (mem_g d); rwa [pat_gp, pat_gp] at this
  have hE := hA _ mem_e
  rw [pat_empty, pat_empty] at hE
  by_cases hii : i = i'
  · subst hii
    exact ⟨rfl, fa (tp i) κ κ' hG hE⟩
  · have h1 := hA _ (mem_b i)
    have h2 := hA _ (mem_b i')
    rw [pat_blk, pat_blk] at h1 h2
    simp only [decide_true, hii, decide_false, Ne.symm hii] at h1 h2
    rw [fc] at h1
    rw [fc] at h2
    obtain ⟨rfl, ht⟩ := fb (tp i) (tp i') κ κ' h2 h1.symm hG
    exfalso
    apply hii
    have hbits : ∀ c, Nat.testBit (i.val/3) c = Nat.testBit (i'.val/3) c := by
      intro c
      by_cases hc : c < h
      · have := hA _ (mem_z (k := k) ⟨c, hc⟩)
        rw [pat_zp, pat_zp] at this
        change kf κ (alt ((i.val/3).testBit c)) = kf κ (alt ((i'.val/3).testBit c)) at this
        have hd := fd κ h2
        cases e1 : Nat.testBit (i.val/3) c <;> cases e2 : Nat.testBit (i'.val/3) c <;>
          rw [e1, e2] at this <;> first | rfl | exact absurd this hd | exact absurd this.symm hd
      · have b1 : i.val / 3 < 2^h := by omega
        have b2 : i'.val / 3 < 2^h := by omega
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le b1 (Nat.pow_le_pow_right (by norm_num) (by omega))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le b2 (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    have hq := Nat.eq_of_testBit_eq hbits
    have hr : i.val % 3 = i'.val % 3 := by
      have := congrArg Fin.val ht; simpa [tp] using this
    apply Fin.ext
    omega

theorem sep2 {k h : ℕ} (i i' : Fin k) (κ : Fin 13) (ρ : Fin 10)
    (hA : ∀ x ∈ samp k h, rf ρ (pat i' x) = kf κ (pat i x)) : False := by
  have hG : ∀ d : Fin 5, rf ρ (fun t => tab (tp i') t d) = kf κ (fun t => tab (tp i) t d) := by
    intro d; have := hA _ (mem_g d); rwa [pat_gp, pat_gp] at this
  have hE := hA _ mem_e
  rw [pat_empty, pat_empty] at hE
  have h1 := hA _ (mem_b i)
  have h2 := hA _ (mem_b i')
  rw [pat_blk, pat_blk] at h1 h2
  by_cases hii : i = i'
  · subst hii
    simp only [decide_true] at h1
    exact ff1 (tp i) κ ρ hG hE h1
  · simp only [decide_true, hii, decide_false, Ne.symm hii] at h1 h2
    exact ff2 (tp i) (tp i') κ ρ hG hE h2 h1

theorem sep3 {k h : ℕ} (b : Bool) (i : Fin k) (κ : Fin 13)
    (hA : ∀ x ∈ samp k h, b = kf κ (pat i x)) : False := by
  have hE := hA _ mem_e
  have h1 := hA _ (mem_b i)
  rw [pat_empty] at hE
  rw [pat_blk] at h1
  simp only [decide_true] at h1
  rw [fc] at h1
  subst h1
  obtain ⟨d, hd⟩ := fe (tp i) κ hE.symm
  have := hA _ (mem_g d)
  rw [pat_gp, hd] at this
  exact absurd this (by simp)

theorem ev_and (p q : Bool) : GateOp.eval GateOp.and [p, q] = (p && q) := by
  cases p <;> cases q <;> rfl
theorem ev_or (p q : Bool) : GateOp.eval GateOp.or [p, q] = (p || q) := by
  cases p <;> cases q <;> rfl

theorem fwd {X : Type} {L : List (X → Bool)} {s : ℕ} {P : (X → Bool) → Prop}
    (a b : X → Bool) (kb : Bool) (h : Reach L s P)
    (hna : P (fun x => !a x)) (ha : P a) (hsm : P (fun x => a x == b x))
    (hdf : P (fun x => !(a x == b x))) (hnb : kb = true → P (fun x => !b x)) :
    Reach L (s + (4 - kb.toNat)) (fun u => P u ∨ u = (fun x => !b x) ∨
      u = (fun x => !a x && !b x) ∨ u = (fun x => a x && !b x) ∨ u = (fun x => !a x && b x)) := by
  have h1 := reach_gate GateOp.and (Or.inl rfl) h _ _ hna hsm
  have h2 := reach_gate GateOp.and (Or.inl rfl) h1 _ _ (Or.inl ha) (Or.inl hdf)
  have h3 := reach_gate GateOp.and (Or.inl rfl) h2 _ _ (Or.inl (Or.inl hna)) (Or.inl (Or.inl hdf))
  have e1 : (fun x => GateOp.and.eval [!a x, a x == b x]) = (fun x => !a x && !b x) := by
    funext x; rw [ev_and]; cases a x <;> cases b x <;> rfl
  have e2 : (fun x => GateOp.and.eval [a x, !(a x == b x)]) = (fun x => a x && !b x) := by
    funext x; rw [ev_and]; cases a x <;> cases b x <;> rfl
  have e3 : (fun x => GateOp.and.eval [!a x, !(a x == b x)]) = (fun x => !a x && b x) := by
    funext x; rw [ev_and]; cases a x <;> cases b x <;> rfl
  cases kb with
  | true =>
    refine reach_weaken (reach_le h3 (by simp)) ?_
    rintro u (hu | rfl | rfl | rfl | rfl)
    · exact Or.inl (Or.inl (Or.inl hu))
    · exact Or.inl (Or.inl (Or.inl (hnb rfl)))
    · exact Or.inl (Or.inl (Or.inr e1.symm))
    · exact Or.inl (Or.inr e2.symm)
    · exact Or.inr e3.symm
  | false =>
    have h4 := reach_gate GateOp.or (Or.inr rfl) h3 _ _ (Or.inl (Or.inl (Or.inr rfl)))
      (Or.inl (Or.inr rfl))
    have e4 : (fun x => GateOp.or.eval [GateOp.and.eval [!a x, a x == b x],
        GateOp.and.eval [a x, !(a x == b x)]]) = (fun x => !b x) := by
      funext x; rw [ev_and, ev_and, ev_or]; cases a x <;> cases b x <;> rfl
    refine reach_weaken (reach_le h4 (by simp)) ?_
    rintro u (hu | rfl | rfl | rfl | rfl)
    · exact Or.inl (Or.inl (Or.inl (Or.inl hu)))
    · exact Or.inr e4.symm
    · exact Or.inl (Or.inl (Or.inl (Or.inr e1.symm)))
    · exact Or.inl (Or.inl (Or.inr e2.symm))
    · exact Or.inl (Or.inr e3.symm)

theorem bwd {X : Type} {L : List (X → Bool)} {s : ℕ} {P : (X → Bool) → Prop}
    (a b : X → Bool) (h : Reach L s P)
    (hnb : P (fun x => !b x)) (hb : P b) (hsm : P (fun x => a x == b x))
    (hdf : P (fun x => !(a x == b x))) :
    Reach L (s + 4) (fun u => P u ∨ u = (fun x => !a x) ∨
      u = (fun x => !a x && !b x) ∨ u = (fun x => a x && !b x) ∨ u = (fun x => !a x && b x)) := by
  have h1 := reach_gate GateOp.and (Or.inl rfl) h _ _ hnb hsm
  have h2 := reach_gate GateOp.and (Or.inl rfl) h1 _ _ (Or.inl hnb) (Or.inl hdf)
  have h3 := reach_gate GateOp.and (Or.inl rfl) h2 _ _ (Or.inl (Or.inl hb)) (Or.inl (Or.inl hdf))
  have h4 := reach_gate GateOp.or (Or.inr rfl) h3 _ _ (Or.inl (Or.inl (Or.inr rfl)))
      (Or.inr rfl)
  have e1 : (fun x => GateOp.and.eval [!b x, a x == b x]) = (fun x => !a x && !b x) := by
    funext x; rw [ev_and]; cases a x <;> cases b x <;> rfl
  have e2 : (fun x => GateOp.and.eval [!b x, !(a x == b x)]) = (fun x => a x && !b x) := by
    funext x; rw [ev_and]; cases a x <;> cases b x <;> rfl
  have e3 : (fun x => GateOp.and.eval [b x, !(a x == b x)]) = (fun x => !a x && b x) := by
    funext x; rw [ev_and]; cases a x <;> cases b x <;> rfl
  have e4 : (fun x => GateOp.or.eval [GateOp.and.eval [!b x, a x == b x],
      GateOp.and.eval [b x, !(a x == b x)]]) = (fun x => !a x) := by
    funext x; rw [ev_and, ev_and, ev_or]; cases a x <;> cases b x <;> rfl
  refine reach_weaken (reach_le h4 (by simp)) ?_
  rintro u (hu | rfl | rfl | rfl | rfl)
  · exact Or.inl (Or.inl (Or.inl (Or.inl hu)))
  · exact Or.inr e4.symm
  · exact Or.inl (Or.inl (Or.inl (Or.inr e1.symm)))
  · exact Or.inl (Or.inl (Or.inr e2.symm))
  · exact Or.inl (Or.inr e3.symm)

theorem kf_eq {X : Type} (b : Fin 4 → X → Bool) (κ : Fin 13) :
    (fun x => kf κ (fun t => b t x)) = (fun x => !b 0 x) ∨
    (fun x => kf κ (fun t => b t x)) = (fun x => !b 1 x) ∨
    (fun x => kf κ (fun t => b t x)) = (fun x => !b 2 x) ∨
    (fun x => kf κ (fun t => b t x)) = (fun x => !b 3 x) ∨
    (fun x => kf κ (fun t => b t x)) = (fun x => !b 0 x && !b 1 x) ∨
    (fun x => kf κ (fun t => b t x)) = (fun x => !b 1 x && !b 2 x) ∨
    (fun x => kf κ (fun t => b t x)) = (fun x => !b 2 x && !b 3 x) ∨
    (fun x => kf κ (fun t => b t x)) = (fun x => b 0 x && !b 1 x) ∨
    (fun x => kf κ (fun t => b t x)) = (fun x => b 1 x && !b 2 x) ∨
    (fun x => kf κ (fun t => b t x)) = (fun x => b 2 x && !b 3 x) ∨
    (fun x => kf κ (fun t => b t x)) = (fun x => !b 0 x && b 1 x) ∨
    (fun x => kf κ (fun t => b t x)) = (fun x => !b 1 x && b 2 x) ∨
    (fun x => kf κ (fun t => b t x)) = (fun x => !b 2 x && b 3 x) := by
  fin_cases κ <;> (repeat (first | (left; rfl) | right)) <;> rfl

theorem path4 {X : Type} {L : List (X → Bool)} {s : ℕ} {P : (X → Bool) → Prop}
    (b : Fin 4 → X → Bool) (f0 f1 f2 f3 : Bool) (hf : f0 = true ∨ f1 = true ∨ f2 = true ∨ f3 = true)
    (h : Reach L s P) (hb : ∀ t, P (b t))
    (hs0 : P (fun x => b 0 x == b 1 x)) (hs1 : P (fun x => b 1 x == b 2 x))
    (hs2 : P (fun x => b 2 x == b 3 x))
    (hd0 : P (fun x => !(b 0 x == b 1 x))) (hd1 : P (fun x => !(b 1 x == b 2 x)))
    (hd2 : P (fun x => !(b 2 x == b 3 x)))
    (hn0 : f0 = true → P (fun x => !b 0 x)) (hn1 : f1 = true → P (fun x => !b 1 x))
    (hn2 : f2 = true → P (fun x => !b 2 x)) (hn3 : f3 = true → P (fun x => !b 3 x)) :
    Reach L (s + (13 - (f0.toNat + f1.toNat + f2.toNat + f3.toNat)))
      (fun u => P u ∨ ∃ κ : Fin 13, u = fun x => kf κ (fun t => b t x)) := by
  cases f0 with
  | true =>
    have g1 := fwd (b 0) (b 1) f1 h (hn0 rfl) (hb 0) hs0 hd0 hn1
    have g2 := fwd (b 1) (b 2) f2 g1 (Or.inr (Or.inl rfl)) (Or.inl (hb 1)) (Or.inl hs1)
      (Or.inl hd1) (fun e => Or.inl (hn2 e))
    have g3 := fwd (b 2) (b 3) f3 g2 (Or.inr (Or.inl rfl)) (Or.inl (Or.inl (hb 2)))
      (Or.inl (Or.inl hs2)) (Or.inl (Or.inl hd2)) (fun e => Or.inl (Or.inl (hn3 e)))
    refine reach_weaken (reach_le g3 (by cases f1 <;> cases f2 <;> cases f3 <;> rfl)) ?_
    rintro u (hu | ⟨κ, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl hu))
    · rcases kf_eq b κ with e | e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e] <;>
        first
        | (simp only [true_or, or_true]; done)
        | exact Or.inl (Or.inl (Or.inl (hn0 rfl)))
  | false =>
  cases f1 with
  | true =>
    have g1 := bwd (b 0) (b 1) h (hn1 rfl) (hb 1) hs0 hd0
    have g2 := fwd (b 1) (b 2) f2 g1 (Or.inl (hn1 rfl)) (Or.inl (hb 1)) (Or.inl hs1)
      (Or.inl hd1) (fun e => Or.inl (hn2 e))
    have g3 := fwd (b 2) (b 3) f3 g2 (Or.inr (Or.inl rfl)) (Or.inl (Or.inl (hb 2)))
      (Or.inl (Or.inl hs2)) (Or.inl (Or.inl hd2)) (fun e => Or.inl (Or.inl (hn3 e)))
    refine reach_weaken (reach_le g3 (by cases f2 <;> cases f3 <;> rfl)) ?_
    rintro u (hu | ⟨κ, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl hu))
    · rcases kf_eq b κ with e | e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e] <;>
        first
        | (simp only [true_or, or_true]; done)
        | exact Or.inl (Or.inl (Or.inl (hn1 rfl)))
  | false =>
  cases f2 with
  | true =>
    have g1 := bwd (b 1) (b 2) h (hn2 rfl) (hb 2) hs1 hd1
    have g2 := bwd (b 0) (b 1) g1 (Or.inr (Or.inl rfl)) (Or.inl (hb 1)) (Or.inl hs0) (Or.inl hd0)
    have g3 := fwd (b 2) (b 3) f3 g2 (Or.inl (Or.inl (hn2 rfl))) (Or.inl (Or.inl (hb 2)))
      (Or.inl (Or.inl hs2)) (Or.inl (Or.inl hd2)) (fun e => Or.inl (Or.inl (hn3 e)))
    refine reach_weaken (reach_le g3 (by cases f3 <;> rfl)) ?_
    rintro u (hu | ⟨κ, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl hu))
    · rcases kf_eq b κ with e | e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e] <;>
        first
        | (simp only [true_or, or_true]; done)
        | exact Or.inl (Or.inl (Or.inl (hn2 rfl)))
  | false =>
  cases f3 with
  | true =>
    have g1 := bwd (b 2) (b 3) h (hn3 rfl) (hb 3) hs2 hd2
    have g2 := bwd (b 1) (b 2) g1 (Or.inr (Or.inl rfl)) (Or.inl (hb 2)) (Or.inl hs1) (Or.inl hd1)
    have g3 := bwd (b 0) (b 1) g2 (Or.inr (Or.inl rfl)) (Or.inl (Or.inl (hb 1)))
      (Or.inl (Or.inl hs0)) (Or.inl (Or.inl hd0))
    refine reach_weaken (reach_le g3 rfl) ?_
    rintro u (hu | ⟨κ, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl hu))
    · rcases kf_eq b κ with e | e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e] <;>
        first
        | (simp only [true_or, or_true]; done)
        | exact Or.inl (Or.inl (Or.inl (hn3 rfl)))
  | false => simp at hf

theorem fm : ∀ ρ : Fin 10, ∀ c : Bool, rf ρ (fun _ => false) = true → rf ρ (fun _ => c) = true := by
  decide

theorem vtx_inj {k : ℕ} (i : Fin k) (t t' : Fin 4) (h : vtx i t = vtx i t') : t = t' := by
  have := congrArg Fin.val h
  simp only [vtx] at this
  exact Fin.ext (by omega)

theorem toNat_dec (q : Prop) [Decidable q] : (decide q).toNat = if q then 1 else 0 := by
  by_cases hq : q <;> simp [hq]

theorem beq_any (inst : DecidableEq Bool) (a b : Bool) :
    @BEq.beq Bool (@instBEqOfDecidableEq Bool inst) a b =
      @BEq.beq Bool (@instBEqOfDecidableEq Bool instDecidableEqBool) a b := by
  cases a <;> cases b <;> simp [BEq.beq]

theorem flags {k : ℕ} (S : Finset (Fin (4*k))) (i : Fin k)
    {dp : DecidablePred (fun v : Fin (4*k) => v.val / 4 = i.val)}
    {dq : ∀ t : Fin 4, Decidable (vtx i t ∈ S)} :
    (@Finset.filter _ (fun v => v.val / 4 = i.val) dp S).card = (@decide _ (dq 0)).toNat +
      (@decide _ (dq 1)).toNat + (@decide _ (dq 2)).toNat + (@decide _ (dq 3)).toNat := by
  classical
  have e : @Finset.filter _ (fun v => v.val / 4 = i.val) dp S =
      (Finset.univ.filter (fun t : Fin 4 => vtx i t ∈ S)).image (vtx i) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hv, hvi⟩
      have hv' : vtx i ⟨v.val % 4, by omega⟩ = v := by
        apply Fin.ext; simp only [vtx]; omega
      exact ⟨⟨v.val % 4, by omega⟩, by rw [hv']; exact hv, hv'⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨ht, vtx_div i t⟩
  rw [e, Finset.card_image_of_injective _ (fun t t' h => vtx_inj i t t' h), Finset.card_filter,
    Fin.sum_univ_four, toNat_dec, toNat_dec, toNat_dec, toNat_dec]


end PEqualNP.Outside.L_lib_1699

open PEqualNP.Outside.L_lib_1699

theorem PEqualNP.Outside.L_lib_1699 :
∀ (k h : Nat), 0 < k → k ≤ 3 * 2^h →
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let V := Fin (4*k)
  let W := Finset V
  let edges : Finset (V × V) := Finset.univ.filter (fun e =>
    e.1.val / 4 = e.2.val / 4 ∧ e.2.val = e.1.val + 1)
  let bit := fun (v : V) (x : W) => decide (v ∈ x)
  let neg := fun (v : V) (x : W) => !(bit v x)
  let same := fun (e : V × V) (x : W) => bit e.1 x == bit e.2 x
  let raw : Finset (W → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit ∪
    edges.image same ∪ edges.image (fun e x => !(same e x))
  let need := Finset.univ.image neg ∪ edges.image (fun e x => neg e.1 x && neg e.2 x) ∪
    edges.image (fun e x => bit e.1 x && neg e.2 x) ∪ edges.image (fun e x => neg e.1 x && bit e.2 x)
  let keeps := fun (A : Finset W) => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ h : Fin k, ∃ v ∈ S, v.val / 4 = h.val) ∧ 13*k-S.card ≤ p
  ∃ A : Finset W, A.card ≤ k+6+h ∧ keeps A := by
  intro k h hk hkh V W edges bit neg same raw need keeps
  letI : DecidableEq (Finset (Fin (4*k)) → Bool) := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (W → Bool) := fun a b => Classical.propDecidable (a = b)
  refine ⟨samp k h, samp_card k h, ?_⟩
  intro S p L
  have vdec : ∀ v : Fin (4*k), ∃ (i : Fin k) (t : Fin 4), v = vtx i t := by
    intro v
    refine ⟨⟨v.val/4, by omega⟩, ⟨v.val % 4, by omega⟩, ?_⟩
    apply Fin.ext; simp only [vtx]; omega
  have edge_mem : ∀ (i : Fin k) (t : Fin 3), (vtx i t.castSucc, vtx i t.succ) ∈ edges := by
    intro i t
    simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and, vtx, Fin.coe_castSucc,
      Fin.val_succ]
    omega
  have edge_dec : ∀ e ∈ edges, ∃ (i : Fin k) (t : Fin 3), e = (vtx i t.castSucc, vtx i t.succ) := by
    intro e he
    simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    have h1 := e.1.isLt
    have h2 := e.2.isLt
    refine ⟨⟨e.1.val/4, by omega⟩, ⟨e.1.val % 4, by omega⟩, ?_⟩
    apply Prod.ext <;> apply Fin.ext <;> simp only [vtx, Fin.coe_castSucc, Fin.val_succ] <;> omega
  have neg_form : ∀ (i : Fin k) (t : Fin 4),
      neg (vtx i t) = fun x => kf ⟨t.val, by omega⟩ (pat i x) := by
    intro i t; fin_cases t <;> rfl
  have nn_form : ∀ (i : Fin k) (t : Fin 3),
      (fun x => neg (vtx i t.castSucc) x && neg (vtx i t.succ) x) =
        fun x => kf ⟨4 + t.val, by omega⟩ (pat i x) := by
    intro i t; fin_cases t <;> rfl
  have bn_form : ∀ (i : Fin k) (t : Fin 3),
      (fun x => bit (vtx i t.castSucc) x && neg (vtx i t.succ) x) =
        fun x => kf ⟨7 + t.val, by omega⟩ (pat i x) := by
    intro i t; fin_cases t <;> rfl
  have nb_form : ∀ (i : Fin k) (t : Fin 3),
      (fun x => neg (vtx i t.castSucc) x && bit (vtx i t.succ) x) =
        fun x => kf ⟨10 + t.val, by omega⟩ (pat i x) := by
    intro i t; fin_cases t <;> rfl
  have bit_form : ∀ (i : Fin k) (t : Fin 4),
      bit (vtx i t) = fun x => rf ⟨t.val, by omega⟩ (pat i x) := by
    intro i t; fin_cases t <;> rfl
  have same_form : ∀ (i : Fin k) (t : Fin 3),
      same (vtx i t.castSucc, vtx i t.succ) = fun x => rf ⟨4 + t.val, by omega⟩ (pat i x) := by
    intro i t; funext x
    have key := beq_any (fun a b => Classical.propDecidable (a = b))
    fin_cases t
    exacts [key (pat i x 0) (pat i x 1), key (pat i x 1) (pat i x 2), key (pat i x 2) (pat i x 3)]
  have diff_form : ∀ (i : Fin k) (t : Fin 3),
      (fun x => !(same (vtx i t.castSucc, vtx i t.succ) x)) =
        fun x => rf ⟨7 + t.val, by omega⟩ (pat i x) := by
    intro i t; funext x
    have key := beq_any (fun a b => Classical.propDecidable (a = b))
    fin_cases t
    exacts [congrArg (fun b => !b) (key (pat i x 0) (pat i x 1)),
      congrArg (fun b => !b) (key (pat i x 1) (pat i x 2)),
      congrArg (fun b => !b) (key (pat i x 2) (pat i x 3))]
  have need_dec : ∀ f ∈ need, ∃ (i : Fin k) (κ : Fin 13), f = fun x => kf κ (pat i x) := by
    intro f hf
    simp only [need, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
    rcases hf with ((⟨v, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
    · obtain ⟨i, t, rfl⟩ := vdec v
      exact ⟨i, _, neg_form i t⟩
    · obtain ⟨i, t, rfl⟩ := edge_dec e he
      exact ⟨i, _, nn_form i t⟩
    · obtain ⟨i, t, rfl⟩ := edge_dec e he
      exact ⟨i, _, bn_form i t⟩
    · obtain ⟨i, t, rfl⟩ := edge_dec e he
      exact ⟨i, _, nb_form i t⟩
  have m1 : ∀ v, neg v ∈ need := fun v =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ v))))
  have need_mem : ∀ (i : Fin k) (κ : Fin 13), (fun x => kf κ (pat i x)) ∈ need := by
    intro i κ
    have m2 : ∀ t : Fin 3, (fun x => neg (vtx i t.castSucc) x && neg (vtx i t.succ) x) ∈ need :=
      fun t => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (edge_mem i t))))
    have m3 : ∀ t : Fin 3, (fun x => bit (vtx i t.castSucc) x && neg (vtx i t.succ) x) ∈ need :=
      fun t => Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (edge_mem i t)))
    have m4 : ∀ t : Fin 3, (fun x => neg (vtx i t.castSucc) x && bit (vtx i t.succ) x) ∈ need :=
      fun t => Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (edge_mem i t))
    fin_cases κ
    exacts [m1 (vtx i 0), m1 (vtx i 1), m1 (vtx i 2), m1 (vtx i 3), m2 0, m2 1, m2 2,
      m3 0, m3 1, m3 2, m4 0, m4 1, m4 2]
  have raw_dec : ∀ g ∈ raw, (∃ b : Bool, g = fun _ => b) ∨
      ∃ (i : Fin k) (ρ : Fin 10), g = fun x => rf ρ (pat i x) := by
    intro g hg
    simp only [raw, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hg
    rcases hg with (((rfl | rfl) | ⟨v, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
    · exact Or.inl ⟨false, rfl⟩
    · exact Or.inl ⟨true, rfl⟩
    · obtain ⟨i, t, rfl⟩ := vdec v
      exact Or.inr ⟨i, _, bit_form i t⟩
    · obtain ⟨i, t, rfl⟩ := edge_dec e he
      exact Or.inr ⟨i, _, same_form i t⟩
    · obtain ⟨i, t, rfl⟩ := edge_dec e he
      exact Or.inr ⟨i, _, diff_form i t⟩
  have r_bit : ∀ v, bit v ∈ raw := fun v =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ v))))
  have r_same : ∀ e ∈ edges, same e ∈ raw := fun e he =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))
  have r_diff : ∀ e ∈ edges, (fun x => !(same e x)) ∈ raw := fun e he =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
  have r_false : (fun _ => false) ∈ raw :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_insert_self _ _)))
  have inL : ∀ g ∈ raw, g ∈ L := fun g hg => Finset.mem_toList.2 (Finset.mem_union_left _ hg)
  have negL : ∀ u ∈ S, neg u ∈ L := fun u hu =>
    Finset.mem_toList.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))
  have L_dec : ∀ g ∈ L, g ∈ raw ∨ ∃ u ∈ S, g = neg u := by
    intro g hg
    rcases Finset.mem_union.mp (Finset.mem_toList.mp hg) with hr | hn
    · exact Or.inl hr
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hn
      exact Or.inr ⟨u, hu, rfl⟩
  have hsepN : ∀ f ∈ need, ∀ g ∈ need, (∀ x ∈ samp k h, f x = g x) → f = g := by
    intro f hf g hg hA
    obtain ⟨i, κ, rfl⟩ := need_dec f hf
    obtain ⟨i', κ', rfl⟩ := need_dec g hg
    obtain ⟨rfl, rfl⟩ := sep1 hkh i i' κ κ' hA
    rfl
  constructor
  · rintro ⟨C, hmono, hrb, hout, hsize, hreal⟩
    constructor
    · intro i
      by_contra hne
      have hne' : ∀ v ∈ S, v.val / 4 ≠ i.val := fun v hv he => hne ⟨v, hv, he⟩
      obtain ⟨j, -, hj⟩ := hreal _ (need_mem i 0)
      refine no_pair (samp k h) L C hmono ∅ (blk i) mem_e (mem_b i) ?_ _ ?_ ?_ j hj
      · intro g hg hg0
        rcases L_dec g hg with hr | ⟨u, hu, rfl⟩
        · rcases raw_dec g hr with ⟨b, rfl⟩ | ⟨i', ρ, rfl⟩
          · exact hg0
          · change rf ρ (pat i' ∅) = true at hg0
            change rf ρ (pat i' (blk i)) = true
            rw [pat_empty] at hg0
            rw [pat_blk]
            exact fm ρ _ hg0
        · have : u ∉ blk i := by
            simp only [blk, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hne' u hu
          simp only [neg, bit, this, decide_false, Bool.not_false]
      · change kf 0 (pat i ∅) = true
        rw [pat_empty]; rfl
      · change kf 0 (pat i (blk i)) = false
        rw [pat_blk]; simp only [decide_true]; rfl
    · have hin : ∀ f ∈ need, ∀ g ∈ L, (∀ x ∈ samp k h, g x = f x) → f ∈ S.image neg := by
        intro f hf g hg hA
        obtain ⟨i, κ, rfl⟩ := need_dec f hf
        rcases L_dec g hg with hr | ⟨u, hu, rfl⟩
        · rcases raw_dec g hr with ⟨b, rfl⟩ | ⟨i', ρ, rfl⟩
          · exact (sep3 b i κ hA).elim
          · exact (sep2 i i' κ ρ hA).elim
        · have := hsepN _ (need_mem i κ) _ (m1 u) (fun x hx => (hA x hx).symm)
          rw [this]
          exact Finset.mem_image_of_mem _ hu
      have h1 := lower (samp k h) L need (S.image neg) C hsepN hin hreal
      have hinj : Function.Injective
          (fun q : Fin k × Fin 13 => (fun x => kf q.2 (pat q.1 x) : W → Bool)) := by
        intro q q' he
        have := sep1 hkh q.1 q'.1 q.2 q'.2 (fun x _ => congrFun he x)
        exact Prod.ext this.1 this.2
      have hsub : Finset.univ.image
          (fun q : Fin k × Fin 13 => (fun x => kf q.2 (pat q.1 x) : W → Bool)) ⊆ need := by
        intro f hf
        obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hf
        exact need_mem q.1 q.2
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj] at h2
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h2
      have h3 := Finset.card_image_le (s := S) (f := neg)
      have h4 := Finset.le_card_sdiff (S.image neg) need
      omega
  · rintro ⟨hcov, hp⟩
    let c : Fin k → ℕ := fun i => (S.filter (fun v => v.val / 4 = i.val)).card
    have hc4 : ∀ i, c i ≤ 4 := by
      intro i
      show (S.filter (fun v => v.val / 4 = i.val)).card ≤ 4
      rw [flags]
      have := Bool.toNat_le (decide (vtx i 0 ∈ S))
      have := Bool.toNat_le (decide (vtx i 1 ∈ S))
      have := Bool.toNat_le (decide (vtx i 2 ∈ S))
      have := Bool.toNat_le (decide (vtx i 3 ∈ S))
      omega
    let cost : ℕ → ℕ := fun n => if hn : n < k then 13 - c ⟨n, hn⟩ else 0
    have build : ∀ m ≤ k, Reach L (∑ n ∈ Finset.range m, cost n)
        (fun u => u ∈ L ∨ ∃ i : Fin k, i.val < m ∧ ∃ κ : Fin 13, u = fun x => kf κ (pat i x)) := by
      intro m
      induction m with
      | zero =>
        intro _
        refine reach_weaken (reach_zero L) ?_
        rintro u (hu | ⟨i, hi, -⟩)
        · exact hu
        · omega
      | succ m ih =>
        intro hm
        have IH := ih (by omega)
        let i : Fin k := ⟨m, by omega⟩
        have hf : decide (vtx i 0 ∈ S) = true ∨ decide (vtx i 1 ∈ S) = true ∨
            decide (vtx i 2 ∈ S) = true ∨ decide (vtx i 3 ∈ S) = true := by
          obtain ⟨v, hv, hvi⟩ := hcov i
          obtain ⟨i', t, rfl⟩ := vdec v
          have : i' = i := by
            apply Fin.ext; rw [← hvi, vtx_div]
          subst this
          have h4 : ∀ t : Fin 4, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by decide
          rcases h4 t with rfl | rfl | rfl | rfl <;> simp [hv]
        have hn : ∀ t : Fin 4, decide (vtx i t ∈ S) = true →
            (fun u => u ∈ L ∨ ∃ i : Fin k, i.val < m ∧ ∃ κ : Fin 13, u = fun x => kf κ (pat i x))
              (fun x => !(pat i x t)) := by
          intro t ht
          exact Or.inl (negL _ (of_decide_eq_true ht))
        have rs : ∀ t : Fin 3, (fun x => rf ⟨4 + t.val, by omega⟩ (pat i x)) ∈ raw := by
          intro t; rw [← same_form i t]; exact r_same _ (edge_mem i t)
        have rd : ∀ t : Fin 3, (fun x => rf ⟨7 + t.val, by omega⟩ (pat i x)) ∈ raw := by
          intro t; rw [← diff_form i t]; exact r_diff _ (edge_mem i t)
        have g := path4 (fun t x => pat i x t) _ _ _ _ hf IH
          (fun t => Or.inl (inL _ (r_bit (vtx i t))))
          (Or.inl (inL _ (rs 0))) (Or.inl (inL _ (rs 1))) (Or.inl (inL _ (rs 2)))
          (Or.inl (inL _ (rd 0))) (Or.inl (inL _ (rd 1))) (Or.inl (inL _ (rd 2)))
          (hn 0) (hn 1) (hn 2) (hn 3)
        have hcost : cost m = 13 - c i := dite_eq_left (by omega)
        have hci : c i = (decide (vtx i 0 ∈ S)).toNat + (decide (vtx i 1 ∈ S)).toNat +
            (decide (vtx i 2 ∈ S)).toNat + (decide (vtx i 3 ∈ S)).toNat := flags S i
        refine reach_weaken (reach_le g ?_) ?_
        · rw [Finset.sum_range_succ, hcost, hci]
        · intro u hu
          rcases hu with hu | ⟨i', hi', κ, hκ⟩
          · exact Or.inl (Or.inl hu)
          · rcases Nat.lt_or_ge i'.val m with hl | hl
            · exact Or.inl (Or.inr ⟨i', hl, κ, hκ⟩)
            · have : i' = i := Fin.ext (by show i'.val = m; omega)
              subst this
              exact Or.inr ⟨κ, hκ⟩
    obtain ⟨gs, hgood, hlen, hhas⟩ := build k le_rfl
    have hsum : ∑ n ∈ Finset.range k, cost n = 13 * k - S.card := by
      rw [← Fin.sum_univ_eq_sum_range]
      have e1 : ∀ i : Fin k, cost i.val = 13 - c i := fun i => dite_eq_left i.isLt
      simp only [e1]
      have hS : S.card = ∑ i : Fin k, c i := by
        rw [Finset.card_eq_sum_card_fiberwise (f := fun v : Fin (4*k) => (⟨v.val / 4, by omega⟩ : Fin k))
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl
        intro i _
        show _ = (S.filter (fun v => v.val / 4 = i.val)).card
        congr 1
        try (apply Finset.filter_congr; intro v _; exact ⟨fun he => by rw [← he], fun he => Fin.ext he⟩)
      have hadd : ∑ i : Fin k, (13 - c i) + ∑ i : Fin k, c i = 13 * k := by
        rw [← Finset.sum_add_distrib]
        rw [Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel ((hc4 i).trans (by norm_num)))]
        simp [mul_comm]
      omega
    refine ⟨⟨gs, 0⟩, hgood.1, hgood.2, ?_, ?_, ?_⟩
    · have : 0 < L.length := List.length_pos_of_mem (inL _ r_false)
      show 0 < L.length + gs.length
      omega
    · show gs.length ≤ p
      rw [hlen, hsum]; exact hp
    · intro f hf
      obtain ⟨i, κ, rfl⟩ := need_dec f hf
      obtain ⟨j, hj, e⟩ := hhas _ (Or.inr ⟨i, i.isLt, κ, rfl⟩)
      exact ⟨j, hj, fun x _ => e x⟩
