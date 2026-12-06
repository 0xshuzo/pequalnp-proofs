import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3439

private abbrev wt {n : ℕ} (x : Fin n → Bool) :=
  (Finset.univ.filter (fun i => x i = true)).card

private theorem tight {n t : ℕ} (ht : 0 < t) (y : Fin t → Fin n → Bool)
    (f : (Fin n → Bool) → Bool)
    (mono : ∀ k l i, k ≤ l → y k i = true → y l i = true)
    (alt : ∀ k, f (y k) = true ↔ k.val % 2 = 0)
    (cap : wt (y ⟨t-1, by omega⟩) < t) (k : Fin t) : wt (y k) = k.val := by
  classical
  let s (i : Fin t) := Finset.univ.filter (fun a => y i a = true)
  have step (j : ℕ) (hj : j+1 < t) :
      (s ⟨j, by omega⟩).card < (s ⟨j+1,hj⟩).card := by
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro a ha
      simp [s] at ha ⊢
      exact mono _ _ _ (by change j ≤ j+1; omega) ha
    · intro eq
      have same : y ⟨j, by omega⟩ = y ⟨j+1,hj⟩ := by
        funext a
        have h := Finset.ext_iff.mp eq a
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at h
        exact Bool.eq_iff_iff.mpr h
      have a := alt ⟨j, by omega⟩
      have b := alt ⟨j+1,hj⟩
      rw [same] at a
      have h := a.symm.trans b
      change (j % 2 = 0 ↔ (j+1) % 2 = 0) at h
      omega
  have walk (a d : ℕ) (h : a+d < t) :
      (s ⟨a, by omega⟩).card + d ≤ (s ⟨a+d,h⟩).card := by
    induction d with
    | zero => simp
    | succ d ih =>
      have h₁ := ih (by omega)
      have h₂ := step (a+d) h
      simp only [Nat.add_assoc] at h₂
      omega
  have lo := walk 0 k.val (by simp)
  simp only [Nat.zero_add] at lo
  have hi := walk k.val (t-1-k.val) (by have := k.isLt; omega)
  have eq : k.val + (t-1-k.val) = t-1 := by have := k.isLt; omega
  simp only [eq] at hi
  change (s _).card < t at cap
  change (s k).card = _
  change (s _).card + k.val ≤ (s k).card at lo
  change (s k).card + _ ≤ _ at hi
  have := k.isLt
  omega

private def wire {m p : ℕ} (z u : Fin m → Bool) (a : Fin (4*m)) : Fin (5*m+p) :=
  ⟨if h : a.val < m then (if z ⟨a.val,h⟩ then a.val else m+a.val)
   else if h' : a.val < 2*m then
     (if u ⟨a.val-m,by omega⟩ then m+a.val else 2*m+a.val)
   else if h'' : a.val < 3*m then
     (if u ⟨a.val-2*m,by omega⟩ then m+a.val else a.val)
   else m+a.val, by split <;> repeat' first | split | omega⟩

private theorem wire_inj {m p : ℕ} (z u : Fin m → Bool) :
    Function.Injective (wire (p := p) z u) := by
  intro a b eq
  apply Fin.ext
  have h := congrArg Fin.val eq
  simp only [wire] at h
  split at h <;> split at h <;>
    repeat' first | omega | split at h
  all_goals
    exfalso
    have conflict {i j : Fin m} (a : u i = true) (b : ¬u j = true)
        (e : i.val = j.val) : False := b ((congrArg u (Fin.ext e)).symm.trans a)
    apply conflict (by assumption) (by assumption)
    dsimp only
    omega

private abbrev Enc {m p : ℕ} (x : Fin (5*m+p) → Bool) (z u : Fin m → Bool) :=
  ∀ (i : Fin (5*m+p)) (j : Fin m),
    (i.val = j.val → x i = z j) ∧ (i.val = m+j.val → x i = !z j) ∧
    (i.val = 2*m+j.val → x i = u j) ∧ (i.val = 3*m+j.val → x i = !u j)

private abbrev Spec {m p : ℕ} (V : (Fin m → Bool) → (Fin m → Bool) → Bool)
    (f : (Fin (5*m+p) → Bool) → Bool) :=
  ∀ x, f x = true ↔ (wt x = 2*m ∧ ∃ z u, V z u = true ∧ Enc x z u) ∨
    (wt x ≠ 2*m ∧ wt x ≤ 4*m ∧ wt x % 2 = 0) ∨ 4*m+1 ≤ wt x

private def point {m p : ℕ} (z u : Fin m → Bool) (k : Fin (4*m))
    (i : Fin (5*m+p)) : Bool :=
  decide (∃ a : Fin (4*m), a < k ∧ wire z u a = i)

private theorem point_wt {m p : ℕ} (z u : Fin m → Bool) (k : Fin (4*m)) :
    wt (point (p := p) z u k) = k.val := by
  classical
  have h : Finset.univ.filter (fun i => point (p := p) z u k i = true) =
      (Finset.Iio k).image (wire z u) := by ext; simp [point]
  rw [wt, h, Finset.card_image_of_injective _ (wire_inj z u)]
  simp

private theorem mid_mem {m p : ℕ} (z u : Fin m → Bool) (hm : 1 ≤ m)
    (i : Fin (5*m+p)) :
    point z u ⟨2*m, by omega⟩ i = true ↔
      (∃ j : Fin m, i.val = if z j then j.val else m+j.val) ∨
      (∃ j : Fin m, i.val = if u j then 2*m+j.val else 3*m+j.val) := by
  simp only [point, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ha, rfl⟩
    change a.val < 2*m at ha
    by_cases h : a.val < m
    · exact Or.inl ⟨⟨_,h⟩, by simp [wire,h]⟩
    · refine Or.inr ⟨⟨a.val-m,by omega⟩, ?_⟩
      simp [wire,h,ha]
      split <;> omega
  · rintro (⟨j,h⟩ | ⟨j,h⟩)
    · exact ⟨⟨j.val,by omega⟩, (by change j.val < 2*m; omega), Fin.ext (by simpa [wire] using h.symm)⟩
    · refine ⟨⟨m+j.val,by omega⟩, (by change m+j.val < 2*m; omega), Fin.ext ?_⟩
      have h₁ : ¬m+j.val < m := by omega
      have h₂ : m+j.val < 2*m := by omega
      simp only [wire, dite_eq_right h₁, dite_eq_left h₂, Nat.add_sub_cancel_left]
      rw [h]
      split <;> omega

private theorem mid_enc {m p : ℕ} (z u : Fin m → Bool) (hm : 1 ≤ m) :
    Enc (point (p := p) z u ⟨2*m, by omega⟩) z u := by
  intro i j
  have bounds := j.isLt
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> apply Bool.eq_iff_iff.mpr <;>
    rw [mid_mem z u hm] <;> constructor
  all_goals first
    | rintro (⟨a,ha⟩ | ⟨a,ha⟩)
      all_goals
        have := a.isLt
        split at ha <;> first | omega | (obtain rfl : a = j := Fin.ext (by omega); simp_all)
    | intro hb
      first | (left; use j; solve | simp_all) | (right; use j; solve | simp_all)

private abbrev Allowed {m p : ℕ} (z : Fin m → Bool) (i : Fin (5*m+p)) :=
  (∀ j : Fin m, i.val = j.val → z j = true) ∧
  (∀ j : Fin m, i.val = m+j.val → z j = false) ∧ i.val < 5*m

private theorem chain {m p : ℕ} (hm : 1 ≤ m) {V f} (spec : @Spec m p V f)
    (z : Fin m → Bool) :
    (∃ y : Fin (4*m) → Fin (5*m+p) → Bool,
      (∀ k l i, k ≤ l → y k i = true → y l i = true) ∧
      (∀ k i, y k i = true → Allowed z i) ∧
      ∀ k, f (y k) = true ↔ k.val % 2 = 0) ↔ ∃ u, V z u = true := by
  constructor
  · rintro ⟨y, mono, mask, alt⟩
    let last : Fin (4*m) := ⟨4*m-1,by omega⟩
    have no := mt (alt last).mp (by dsimp [last]; omega)
    have cap : wt (y last) < 4*m := by
      by_contra! high
      apply no
      apply (spec _).mpr
      by_cases e : wt (y last) = 4*m
      · exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
      · exact Or.inr (Or.inr (by omega))
    let mid : Fin (4*m) := ⟨2*m, by omega⟩
    have w : wt (y mid) = 2*m := tight (by omega) y f mono alt cap mid
    have h := (spec _).mp ((alt mid).mpr (by dsimp [mid]; omega))
    rcases h with ⟨_,zz,u,v,enc⟩ | ⟨h,_⟩ | h
    · suffices zz = z by exact ⟨u, this ▸ v⟩
      funext j
      cases e : zz j with
      | true =>
        let i : Fin (5*m+p) := ⟨j.val, by omega⟩
        have a := (enc i j).1 rfl
        exact ((mask mid i (a.trans e)).1 j rfl).symm
      | false =>
        let i : Fin (5*m+p) := ⟨m+j.val,by omega⟩
        have a := (enc i j).2.1 rfl
        exact ((mask mid i (by simpa [e] using a)).2.1 j rfl).symm
    · contradiction
    · omega
  · rintro ⟨u,v⟩
    refine ⟨point z u, ?_, ?_, ?_⟩
    · intro k l i le hi
      simp only [point, decide_eq_true_eq] at hi ⊢
      obtain ⟨a,ha,e⟩ := hi
      exact ⟨a,lt_of_lt_of_le ha le,e⟩
    · intro k i hi
      simp only [point, decide_eq_true_eq] at hi
      obtain ⟨a,_,rfl⟩ := hi
      unfold Allowed wire
      split <;> repeat' split
      all_goals dsimp only
      all_goals refine ⟨?_, ?_, by have := a.isLt; omega⟩ <;> intro j eq <;>
        first | omega |
          (have hj : j = ⟨a.val, by omega⟩ := Fin.ext (by dsimp; omega)
           rw [hj]; first | assumption | exact Bool.eq_false_iff.mpr (by assumption))
    · intro k
      rw [spec, point_wt]
      constructor
      · rintro (⟨h,_⟩ | ⟨_,_,h⟩ | h) <;> have := k.isLt <;> omega
      · intro even
        by_cases e : k.val = 2*m
        · have ke : k = ⟨2*m,by omega⟩ := Fin.ext e
          exact Or.inl ⟨e,z,u,v,ke ▸ mid_enc z u hm⟩
        · exact Or.inr (Or.inl ⟨e, k.isLt.le, even⟩)

open scoped Classical
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover
open PEqualNP.NotBracket

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]) w

lemma wiresFrom_nil (w : List Bool) : wiresFrom [] w = w := rfl

lemma wiresFrom_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    wiresFrom (g :: gs) w =
      wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl

lemma wiresFrom_append (gs1 gs2 : List Gate) (w : List Bool) :
    wiresFrom (gs1 ++ gs2) w = wiresFrom gs2 (wiresFrom gs1 w) := by
  simp [wiresFrom, List.foldl_append]

lemma wiresFrom_length (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [wiresFrom]
  | cons g gs ih =>
    rw [wiresFrom_cons, ih]
    simp
    omega

lemma getD_append_left {α : Type*} (l1 l2 : List α) (i : ℕ) (d : α) (hi : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma getD_append_right {α : Type*} (l1 l2 : List α) (i : ℕ) (d : α) (hi : l1.length ≤ i) :
    (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

lemma getD_ge_length {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : l.length ≤ i) :
    l.getD i d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

lemma getD_take {α : Type*} (l : List α) (m k : ℕ) (d : α) (hk : k < m) :
    (l.take m).getD k d = l.getD k d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk]

lemma getD_drop {α : Type*} (l : List α) (m k : ℕ) (d : α) :
    (l.drop m).getD k d = l.getD (m + k) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

lemma getD_mem {α : Type*} (l : List α) (k : ℕ) (d : α) (hk : k < l.length) :
    l.getD k d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact List.getElem_mem hk

lemma wiresFrom_getD_lt (gs : List Gate) (w : List Bool) (k : ℕ) (hk : k < w.length) :
    (wiresFrom gs w).getD k false = w.getD k false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [wiresFrom_cons, ih]
    · exact getD_append_left _ _ k false hk
    · simp; omega

lemma gateAt_eq_getElem (C : Circuit) (j : ℕ) (hj : j < C.gates.length) :
    gateAt C j = C.gates[j] := by
  simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

lemma notCount_nil (o : ℕ) : notCount ⟨[], o⟩ = 0 := rfl

lemma notCount_append (gs1 gs2 : List Gate) (o : ℕ) :
    notCount ⟨gs1 ++ gs2, o⟩ = notCount ⟨gs1, 0⟩ + notCount ⟨gs2, 0⟩ := by
  simp [notCount, List.filter_append]

lemma notCount_le_length (gs : List Gate) (o : ℕ) :
    notCount ⟨gs, o⟩ ≤ gs.length :=
  List.length_filter_le _ _

def nonNot (gs : List Gate) : ℕ := gs.length - notCount ⟨gs, 0⟩

lemma nonNot_nil : nonNot [] = 0 := rfl

lemma nonNot_append (gs1 gs2 : List Gate) :
    nonNot (gs1 ++ gs2) = nonNot gs1 + nonNot gs2 := by
  dsimp only [nonNot]
  rw [List.length_append, notCount_append]
  have h1 := notCount_le_length gs1 0
  have h2 := notCount_le_length gs2 0
  omega

lemma notCount_singleton_and (ins : List ℕ) : notCount ⟨[⟨GateOp.and, ins⟩], 0⟩ = 0 := by
  simp [notCount]

lemma notCount_singleton_or (ins : List ℕ) : notCount ⟨[⟨GateOp.or, ins⟩], 0⟩ = 0 := by
  simp [notCount]

lemma notCount_singleton_not (ins : List ℕ) : notCount ⟨[⟨GateOp.not, ins⟩], 0⟩ = 1 := by
  simp [notCount]

lemma nonNot_singleton_and (ins : List ℕ) : nonNot [⟨GateOp.and, ins⟩] = 1 := by
  simp [nonNot, notCount_singleton_and]

lemma nonNot_singleton_or (ins : List ℕ) : nonNot [⟨GateOp.or, ins⟩] = 1 := by
  simp [nonNot, notCount_singleton_or]

lemma nonNot_singleton_not (ins : List ℕ) : nonNot [⟨GateOp.not, ins⟩] = 0 := by
  simp [nonNot, notCount_singleton_not]

lemma fanInTwo_nil (o : ℕ) : FanInTwo ⟨[], o⟩ := by
  intro g hg; cases hg

lemma fanInTwo_append {gs1 gs2 : List Gate} {o : ℕ}
    (h1 : FanInTwo ⟨gs1, 0⟩) (h2 : FanInTwo ⟨gs2, 0⟩) :
    FanInTwo ⟨gs1 ++ gs2, o⟩ := by
  intro g hg
  rcases List.mem_append.mp hg with hg1 | hg2
  · exact h1 g hg1
  · exact h2 g hg2

lemma readsBack_nil (m o : ℕ) : ReadsBack m ⟨[], o⟩ := by
  intro j hj; cases hj

lemma readsBack_append {m : ℕ} {gs1 gs2 : List Gate} {o : ℕ}
    (h1 : ReadsBack m ⟨gs1, 0⟩) (h2 : ReadsBack (m + gs1.length) ⟨gs2, 0⟩) :
    ReadsBack m ⟨gs1 ++ gs2, o⟩ := by
  intro j hj i hi
  rw [gateAt_eq_getElem _ j hj] at hi
  by_cases hj1 : j < gs1.length
  · have hget : (gs1 ++ gs2)[j] = gs1[j] := List.getElem_append_left hj1
    rw [hget] at hi
    have h1' := h1 j hj1
    rw [gateAt_eq_getElem _ j hj1] at h1'
    exact h1' i hi
  · have hj1' : gs1.length ≤ j := Nat.le_of_not_lt hj1
    have hj2 : j - gs1.length < gs2.length := by
      simp only [List.length_append] at hj
      omega
    have hget : (gs1 ++ gs2)[j] = gs2[j - gs1.length] := List.getElem_append_right hj1'
    rw [hget] at hi
    have h2' := h2 (j - gs1.length) hj2
    rw [gateAt_eq_getElem _ (j - gs1.length) hj2] at h2'
    have hlt := h2' i hi
    omega

lemma bool_le_iff (a b : Bool) : a ≤ b ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

lemma not_true_le_false (h : (true : Bool) ≤ false) : False := by
  have := (bool_le_iff true false).mp h rfl
  cases this

def Extends (base : ℕ) (gs1 gs2 : List Gate) : Prop :=
  ∃ extra : List Gate, gs2 = gs1 ++ extra ∧ FanInTwo ⟨extra, 0⟩ ∧
    ReadsBack (base + gs1.length) ⟨extra, 0⟩

lemma Extends.refl (base : ℕ) (gs : List Gate) : Extends base gs gs :=
  ⟨[], by simp, fanInTwo_nil 0, readsBack_nil _ 0⟩

lemma Extends.trans {base : ℕ} {gs1 gs2 gs3 : List Gate}
    (h1 : Extends base gs1 gs2) (h2 : Extends base gs2 gs3) :
    Extends base gs1 gs3 := by
  rcases h1 with ⟨e1, rfl, hf1, hr1⟩
  rcases h2 with ⟨e2, rfl, hf2, hr2⟩
  refine ⟨e1 ++ e2, by rw [List.append_assoc], fanInTwo_append hf1 hf2, ?_⟩
  have hr2' : ReadsBack ((base + gs1.length) + e1.length) ⟨e2, 0⟩ := by
    simpa [List.length_append, Nat.add_assoc] using hr2
  exact readsBack_append hr1 hr2'

lemma Extends.length_le {base : ℕ} {gs1 gs2 : List Gate} (h : Extends base gs1 gs2) :
    gs1.length ≤ gs2.length := by
  rcases h with ⟨e, rfl, _, _⟩; simp

lemma Extends.wire_eq {base : ℕ} {gs1 gs2 : List Gate} (h : Extends base gs1 gs2)
    (w : List Bool) (hw : w.length = base) (i : ℕ) (hi : i < base + gs1.length) :
    (wiresFrom gs2 w).getD i false = (wiresFrom gs1 w).getD i false := by
  rcases h with ⟨e, rfl, _, _⟩
  rw [wiresFrom_append]
  exact wiresFrom_getD_lt e (wiresFrom gs1 w) i (by rw [wiresFrom_length, hw]; exact hi)

def emitAnd (base : ℕ) (gs : List Gate) (a b : ℕ) : List Gate × ℕ :=
  (gs ++ [⟨GateOp.and, [a, b]⟩], base + gs.length)

def emitOr (base : ℕ) (gs : List Gate) (a b : ℕ) : List Gate × ℕ :=
  (gs ++ [⟨GateOp.or, [a, b]⟩], base + gs.length)

def emitNot (base : ℕ) (gs : List Gate) (a : ℕ) : List Gate × ℕ :=
  (gs ++ [⟨GateOp.not, [a]⟩], base + gs.length)

lemma emitAnd_spec (base : ℕ) (gs : List Gate) (a b : ℕ)
    (ha : a < base + gs.length) (hb : b < base + gs.length) :
    let r := emitAnd base gs a b
    Extends base gs r.1 ∧
    r.2 < base + r.1.length ∧
    notCount ⟨r.1, 0⟩ = notCount ⟨gs, 0⟩ ∧
    nonNot r.1 = nonNot gs + 1 ∧
    ∀ (w : List Bool), w.length = base →
      (wiresFrom r.1 w).getD r.2 false =
        ((wiresFrom gs w).getD a false && (wiresFrom gs w).getD b false) := by
  dsimp only [emitAnd]
  refine ⟨?_, by simp, ?_, ?_, ?_⟩
  · refine ⟨[⟨GateOp.and, [a, b]⟩], rfl, ?_, ?_⟩
    · intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp
    · intro j hj i hi
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0
      rw [gateAt_eq_getElem _ 0 hj] at hi
      simp only [List.getElem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> omega
  · rw [notCount_append, notCount_singleton_and, add_zero]
  · rw [nonNot_append, nonNot_singleton_and]
  · intro w hw
    rw [wiresFrom_append, wiresFrom_cons, wiresFrom_nil]
    have hlen : (wiresFrom gs w).length = base + gs.length := by rw [wiresFrom_length, hw]
    rw [getD_append_right _ _ (base + gs.length) false (by omega)]
    simp [hlen, GateOp.eval]

lemma emitOr_spec (base : ℕ) (gs : List Gate) (a b : ℕ)
    (ha : a < base + gs.length) (hb : b < base + gs.length) :
    let r := emitOr base gs a b
    Extends base gs r.1 ∧
    r.2 < base + r.1.length ∧
    notCount ⟨r.1, 0⟩ = notCount ⟨gs, 0⟩ ∧
    nonNot r.1 = nonNot gs + 1 ∧
    ∀ (w : List Bool), w.length = base →
      (wiresFrom r.1 w).getD r.2 false =
        ((wiresFrom gs w).getD a false || (wiresFrom gs w).getD b false) := by
  dsimp only [emitOr]
  refine ⟨?_, by simp, ?_, ?_, ?_⟩
  · refine ⟨[⟨GateOp.or, [a, b]⟩], rfl, ?_, ?_⟩
    · intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp
    · intro j hj i hi
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0
      rw [gateAt_eq_getElem _ 0 hj] at hi
      simp only [List.getElem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> omega
  · rw [notCount_append, notCount_singleton_or, add_zero]
  · rw [nonNot_append, nonNot_singleton_or]
  · intro w hw
    rw [wiresFrom_append, wiresFrom_cons, wiresFrom_nil]
    have hlen : (wiresFrom gs w).length = base + gs.length := by rw [wiresFrom_length, hw]
    rw [getD_append_right _ _ (base + gs.length) false (by omega)]
    simp [hlen, GateOp.eval]

lemma emitNot_spec (base : ℕ) (gs : List Gate) (a : ℕ)
    (ha : a < base + gs.length) :
    let r := emitNot base gs a
    Extends base gs r.1 ∧
    r.2 < base + r.1.length ∧
    notCount ⟨r.1, 0⟩ = notCount ⟨gs, 0⟩ + 1 ∧
    nonNot r.1 = nonNot gs ∧
    ∀ (w : List Bool), w.length = base →
      (wiresFrom r.1 w).getD r.2 false = !((wiresFrom gs w).getD a false) := by
  dsimp only [emitNot]
  refine ⟨?_, by simp, ?_, ?_, ?_⟩
  · refine ⟨[⟨GateOp.not, [a]⟩], rfl, ?_, ?_⟩
    · intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp
    · intro j hj i hi
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0
      rw [gateAt_eq_getElem _ 0 hj] at hi
      simp only [List.getElem_singleton, List.mem_singleton] at hi
      subst hi; omega
  · rw [notCount_append, notCount_singleton_not]
  · rw [nonNot_append, nonNot_singleton_not, add_zero]
  · intro w hw
    rw [wiresFrom_append, wiresFrom_cons, wiresFrom_nil]
    have hlen : (wiresFrom gs w).length = base + gs.length := by rw [wiresFrom_length, hw]
    rw [getD_append_right _ _ (base + gs.length) false (by omega)]
    simp [hlen, GateOp.eval]

def buildMerged (base notM : ℕ) : List Gate → List ℕ → List ℕ → List Gate × List ℕ
  | gs, [], _ => (gs, [])
  | gs, a :: as, [] =>
    let r := emitAnd base gs a notM
    let rest := buildMerged base notM r.1 as []
    (rest.1, r.2 :: rest.2)
  | gs, a :: as, b :: bs =>
    let r1 := emitAnd base gs a notM
    let r2 := emitOr base r1.1 r1.2 b
    let rest := buildMerged base notM r2.1 as bs
    (rest.1, r2.2 :: rest.2)

lemma buildMerged_spec (base notM : ℕ) (leftW rightW : List ℕ) (gs : List Gate)
    (hnotM : notM < base + gs.length)
    (hL : ∀ i ∈ leftW, i < base + gs.length)
    (hR : ∀ i ∈ rightW, i < base + gs.length)
    (hlen : rightW.length ≤ leftW.length) :
    let r := buildMerged base notM gs leftW rightW
    Extends base gs r.1 ∧
    r.2.length = leftW.length ∧
    (∀ i ∈ r.2, i < base + r.1.length) ∧
    notCount ⟨r.1, 0⟩ = notCount ⟨gs, 0⟩ ∧
    nonNot r.1 = nonNot gs + leftW.length + rightW.length ∧
    ∀ (w : List Bool), w.length = base →
      ∀ (t : ℕ), t < leftW.length →
        (wiresFrom r.1 w).getD (r.2.getD t 0) false =
          if t < rightW.length then
            ((wiresFrom gs w).getD (leftW.getD t 0) false && (wiresFrom gs w).getD notM false) ||
              (wiresFrom gs w).getD (rightW.getD t 0) false
          else
            (wiresFrom gs w).getD (leftW.getD t 0) false && (wiresFrom gs w).getD notM false := by
  induction leftW generalizing rightW gs with
  | nil =>
    dsimp only [buildMerged]
    have hrnil : rightW = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hrnil
    refine ⟨Extends.refl base gs, rfl, (fun _ h => by cases h), rfl, by simp, (fun _ _ t ht => by simp at ht)⟩
  | cons a as ih =>
    have ha : a < base + gs.length := hL a (List.mem_cons_self ..)
    have has : ∀ i ∈ as, i < base + gs.length := fun i hi => hL i (List.mem_cons_of_mem _ hi)
    cases rightW with
    | nil =>
      dsimp only [buildMerged]
      set r1 := emitAnd base gs a notM with hr1
      have h1 := emitAnd_spec base gs a notM ha hnotM
      rw [← hr1] at h1
      rcases h1 with ⟨hext1, hlt1, hnc1, hnn1, hval1⟩
      have hgl1 := hext1.length_le
      set rest := buildMerged base notM r1.1 as [] with hrest
      have h2 := ih [] r1.1 (by omega) (fun i hi => lt_of_lt_of_le (has i hi) (by omega))
        (fun _ h => by cases h) (by simp)
      rw [← hrest] at h2
      rcases h2 with ⟨hext2, hlen2, hlt2, hnc2, hnn2, hval2⟩
      have hgl2 := hext2.length_le
      refine ⟨hext1.trans hext2, by simp [hlen2], ?_, by omega,
        by simp only [List.length_cons, List.length_nil] at hnn2 ⊢; omega, ?_⟩
      · intro i hi
        simp only [List.mem_cons] at hi
        rcases hi with rfl | hi
        · omega
        · exact hlt2 i hi
      · intro w hw t ht
        cases t with
        | zero =>
          change (wiresFrom rest.1 w).getD r1.2 false = _
          simp only [List.length_nil, Nat.not_lt_zero, ↓reduceIte]
          rw [hext2.wire_eq w hw _ hlt1, hval1 w hw]; rfl
        | succ t' =>
          have ht' : t' < as.length := by simp at ht; omega
          change (wiresFrom rest.1 w).getD (rest.2.getD t' 0) false = _
          simp only [List.length_nil, Nat.not_lt_zero, ↓reduceIte]
          have hv := hval2 w hw t' ht'
          simp only [List.length_nil, Nat.not_lt_zero, ↓reduceIte] at hv
          rw [hv, hext1.wire_eq w hw _ (has _ (getD_mem as t' 0 ht')), hext1.wire_eq w hw notM hnotM]; rfl
    | cons b bs =>
      dsimp only [buildMerged]
      have hb : b < base + gs.length := hR b (List.mem_cons_self ..)
      have hbs : ∀ i ∈ bs, i < base + gs.length := fun i hi => hR i (List.mem_cons_of_mem _ hi)
      set r1 := emitAnd base gs a notM with hr1
      have h1 := emitAnd_spec base gs a notM ha hnotM
      rw [← hr1] at h1
      rcases h1 with ⟨hext1, hlt1, hnc1, hnn1, hval1⟩
      have hgl1 := hext1.length_le
      set r2 := emitOr base r1.1 r1.2 b with hr2
      have h2 := emitOr_spec base r1.1 r1.2 b hlt1 (by omega)
      rw [← hr2] at h2
      rcases h2 with ⟨hext2, hlt2, hnc2, hnn2, hval2⟩
      have hgl2 := hext2.length_le
      have hext12 := hext1.trans hext2
      set rest := buildMerged base notM r2.1 as bs with hrest
      have h3 := ih bs r2.1 (by omega) (fun i hi => lt_of_lt_of_le (has i hi) (by omega))
        (fun i hi => lt_of_lt_of_le (hbs i hi) (by omega)) (by simp at hlen; omega)
      rw [← hrest] at h3
      rcases h3 with ⟨hext3, hlen3, hlt3, hnc3, hnn3, hval3⟩
      have hgl3 := hext3.length_le
      refine ⟨hext12.trans hext3, by simp [hlen3], ?_, by omega, by simp only [List.length_cons]; omega, ?_⟩
      · intro i hi
        simp only [List.mem_cons] at hi
        rcases hi with rfl | hi
        · omega
        · exact hlt3 i hi
      · intro w hw t ht
        cases t with
        | zero =>
          change (wiresFrom rest.1 w).getD r2.2 false = _
          simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceIte]
          rw [hext3.wire_eq w hw _ hlt2, hval2 w hw, hval1 w hw, hext1.wire_eq w hw b hb]; rfl
        | succ t' =>
          have ht' : t' < as.length := by simp at ht; omega
          change (wiresFrom rest.1 w).getD (rest.2.getD t' 0) false = _
          simp only [List.length_cons, Nat.add_lt_add_iff_right]
          rw [hval3 w hw t' ht']
          split_ifs with hrt
          · rw [hext12.wire_eq w hw _ (has _ (getD_mem as t' 0 ht')),
                hext12.wire_eq w hw notM hnotM,
                hext12.wire_eq w hw _ (hbs _ (getD_mem bs t' 0 hrt))]; rfl
          · rw [hext12.wire_eq w hw _ (has _ (getD_mem as t' 0 ht')),
                hext12.wire_eq w hw notM hnotM]; rfl

def mapAndWith (base c : ℕ) : List Gate → List ℕ → List Gate × List ℕ
  | gs, [] => (gs, [])
  | gs, z :: zs =>
    let r := emitAnd base gs c z
    let rest := mapAndWith base c r.1 zs
    (rest.1, r.2 :: rest.2)

lemma mapAndWith_spec (base c : ℕ) (zs : List ℕ) (gs : List Gate)
    (hc : c < base + gs.length) (hzs : ∀ i ∈ zs, i < base + gs.length) :
    let r := mapAndWith base c gs zs
    Extends base gs r.1 ∧
    r.2.length = zs.length ∧
    (∀ i ∈ r.2, i < base + r.1.length) ∧
    notCount ⟨r.1, 0⟩ = notCount ⟨gs, 0⟩ ∧
    nonNot r.1 = nonNot gs + zs.length ∧
    ∀ (w : List Bool), w.length = base →
      ∀ (t : ℕ), t < zs.length →
        (wiresFrom r.1 w).getD (r.2.getD t 0) false =
          ((wiresFrom gs w).getD c false && (wiresFrom gs w).getD (zs.getD t 0) false) := by
  induction zs generalizing gs with
  | nil =>
    dsimp only [mapAndWith]
    refine ⟨Extends.refl base gs, rfl, (fun _ h => by cases h), rfl, by simp, (fun _ _ t ht => by simp at ht)⟩
  | cons z zs ih =>
    dsimp only [mapAndWith]
    have hz : z < base + gs.length := hzs z (List.mem_cons_self ..)
    have hzs' : ∀ i ∈ zs, i < base + gs.length := fun i hi => hzs i (List.mem_cons_of_mem _ hi)
    set r1 := emitAnd base gs c z with hr1
    have h1 := emitAnd_spec base gs c z hc hz
    rw [← hr1] at h1
    rcases h1 with ⟨hext1, hlt1, hnc1, hnn1, hval1⟩
    have hgl1 := hext1.length_le
    set rest := mapAndWith base c r1.1 zs with hrest
    have h2 := ih r1.1 (by omega) (fun i hi => lt_of_lt_of_le (hzs' i hi) (by omega))
    rw [← hrest] at h2
    rcases h2 with ⟨hext2, hlen2, hlt2, hnc2, hnn2, hval2⟩
    have hgl2 := hext2.length_le
    refine ⟨hext1.trans hext2, by simp [hlen2], ?_, by omega, by simp only [List.length_cons]; omega, ?_⟩
    · intro i hi
      simp only [List.mem_cons] at hi
      rcases hi with rfl | hi
      · omega
      · exact hlt2 i hi
    · intro w hw t ht
      cases t with
      | zero =>
        change (wiresFrom rest.1 w).getD r1.2 false = _
        rw [hext2.wire_eq w hw _ hlt1, hval1 w hw]; rfl
      | succ t' =>
        have ht' : t' < zs.length := by simp at ht; omega
        change (wiresFrom rest.1 w).getD (rest.2.getD t' 0) false = _
        rw [hval2 w hw t' ht', hext1.wire_eq w hw c hc,
            hext1.wire_eq w hw _ (hzs' _ (getD_mem zs t' 0 ht'))]; rfl

def mapOrWith (base c : ℕ) : List Gate → List ℕ → List Gate × List ℕ
  | gs, [] => (gs, [])
  | gs, z :: zs =>
    let r := emitOr base gs c z
    let rest := mapOrWith base c r.1 zs
    (rest.1, r.2 :: rest.2)

lemma mapOrWith_spec (base c : ℕ) (zs : List ℕ) (gs : List Gate)
    (hc : c < base + gs.length) (hzs : ∀ i ∈ zs, i < base + gs.length) :
    let r := mapOrWith base c gs zs
    Extends base gs r.1 ∧
    r.2.length = zs.length ∧
    (∀ i ∈ r.2, i < base + r.1.length) ∧
    notCount ⟨r.1, 0⟩ = notCount ⟨gs, 0⟩ ∧
    nonNot r.1 = nonNot gs + zs.length ∧
    ∀ (w : List Bool), w.length = base →
      ∀ (t : ℕ), t < zs.length →
        (wiresFrom r.1 w).getD (r.2.getD t 0) false =
          ((wiresFrom gs w).getD c false || (wiresFrom gs w).getD (zs.getD t 0) false) := by
  induction zs generalizing gs with
  | nil =>
    dsimp only [mapOrWith]
    refine ⟨Extends.refl base gs, rfl, (fun _ h => by cases h), rfl, by simp, (fun _ _ t ht => by simp at ht)⟩
  | cons z zs ih =>
    dsimp only [mapOrWith]
    have hz : z < base + gs.length := hzs z (List.mem_cons_self ..)
    have hzs' : ∀ i ∈ zs, i < base + gs.length := fun i hi => hzs i (List.mem_cons_of_mem _ hi)
    set r1 := emitOr base gs c z with hr1
    have h1 := emitOr_spec base gs c z hc hz
    rw [← hr1] at h1
    rcases h1 with ⟨hext1, hlt1, hnc1, hnn1, hval1⟩
    have hgl1 := hext1.length_le
    set rest := mapOrWith base c r1.1 zs with hrest
    have h2 := ih r1.1 (by omega) (fun i hi => lt_of_lt_of_le (hzs' i hi) (by omega))
    rw [← hrest] at h2
    rcases h2 with ⟨hext2, hlen2, hlt2, hnc2, hnn2, hval2⟩
    have hgl2 := hext2.length_le
    refine ⟨hext1.trans hext2, by simp [hlen2], ?_, by omega, by simp only [List.length_cons]; omega, ?_⟩
    · intro i hi
      simp only [List.mem_cons] at hi
      rcases hi with rfl | hi
      · omega
      · exact hlt2 i hi
    · intro w hw t ht
      cases t with
      | zero =>
        change (wiresFrom rest.1 w).getD r1.2 false = _
        rw [hext2.wire_eq w hw _ hlt1, hval1 w hw]; rfl
      | succ t' =>
        have ht' : t' < zs.length := by simp at ht; omega
        change (wiresFrom rest.1 w).getD (rest.2.getD t' 0) false = _
        rw [hval2 w hw t' ht', hext1.wire_eq w hw c hc,
            hext1.wire_eq w hw _ (hzs' _ (getD_mem zs t' 0 ht'))]; rfl

def chainInv (base : ℕ) : ℕ → List Gate → List ℕ → List Gate × List ℕ
  | 0, gs, _ => (gs, [])
  | r + 1, gs, ys =>
    if ys.length = 0 then (gs, [])
    else
      let q := ys.length / 2
      let leftW := ys.take q
      let mWire := ys.getD q 0
      let rightW := ys.drop (q + 1)
      let rNot := emitNot base gs mWire
      let notM := rNot.2
      let rMerge := buildMerged base notM rNot.1 leftW rightW
      let rRec := chainInv base r rMerge.1 rMerge.2
      let rLeft := mapAndWith base notM rRec.1 rRec.2
      let rRight := mapOrWith base notM rLeft.1 (rRec.2.take rightW.length)
      (rRight.1, rLeft.2 ++ [notM] ++ rRight.2)

lemma chainInv_spec (base : ℕ) :
    ∀ (r : ℕ) (gs : List Gate) (ys : List ℕ),
      ys.length < 2 ^ r →
      (∀ i ∈ ys, i < base + gs.length) →
      let res := chainInv base r gs ys
      Extends base gs res.1 ∧
      res.2.length = ys.length ∧
      (∀ i ∈ res.2, i < base + res.1.length) ∧
      notCount ⟨res.1, 0⟩ ≤ notCount ⟨gs, 0⟩ + r ∧
      nonNot res.1 ≤ nonNot gs + 4 * ys.length ∧
      ∀ (w : List Bool), w.length = base →
        (∀ (i j : ℕ), i < ys.length → j < ys.length → i ≤ j →
          (wiresFrom gs w).getD (ys.getD j 0) false ≤ (wiresFrom gs w).getD (ys.getD i 0) false) →
        ∀ (k : ℕ), k < ys.length →
          (wiresFrom res.1 w).getD (res.2.getD k 0) false =
            !((wiresFrom gs w).getD (ys.getD k 0) false) := by
  intro r
  induction r with
  | zero =>
    intro gs ys hlen _
    dsimp only [chainInv]
    have hnil : ys = [] := List.eq_nil_of_length_eq_zero (by simp only [pow_zero] at hlen; omega)
    subst hnil
    refine ⟨Extends.refl base gs, rfl, (fun _ h => by cases h), by omega, by simp,
      (fun _ _ _ k hk => by simp at hk)⟩
  | succ r ih =>
    intro gs ys hlen hys
    dsimp only [chainInv]
    split_ifs with h0
    · have hnil : ys = [] := List.eq_nil_of_length_eq_zero h0
      subst hnil
      dsimp only
      refine ⟨Extends.refl base gs, rfl, (fun _ h => by cases h), by omega, by simp,
        (fun _ _ _ k hk => by simp at hk)⟩
    · set q := ys.length / 2 with hq_def
      set leftW := ys.take q with hleftW_def
      set mWire := ys.getD q 0 with hmWire_def
      set rightW := ys.drop (q + 1) with hrightW_def
      have hq_lt : q < ys.length := by omega
      have hL_len : leftW.length = q := by rw [hleftW_def, List.length_take]; omega
      have hR_len : rightW.length = ys.length - (q + 1) := by rw [hrightW_def, List.length_drop]
      have hRL_le : rightW.length ≤ leftW.length := by omega
      have hm_lt : mWire < base + gs.length := hys _ (getD_mem ys q 0 hq_lt)
      have hL_lt : ∀ i ∈ leftW, i < base + gs.length := fun i hi => hys i (List.mem_of_mem_take hi)
      have hR_lt : ∀ i ∈ rightW, i < base + gs.length := fun i hi => hys i (List.mem_of_mem_drop hi)
      set rNot := emitNot base gs mWire with hrNot
      have hNot := emitNot_spec base gs mWire hm_lt
      rw [← hrNot] at hNot
      rcases hNot with ⟨hextN, hltN, hncN, hnnN, hvalN⟩
      have hglN := hextN.length_le
      set rMerge := buildMerged base rNot.2 rNot.1 leftW rightW with hrMerge
      have hMerge := buildMerged_spec base rNot.2 leftW rightW rNot.1 hltN
        (fun i hi => lt_of_lt_of_le (hL_lt i hi) (by omega))
        (fun i hi => lt_of_lt_of_le (hR_lt i hi) (by omega)) hRL_le
      rw [← hrMerge] at hMerge
      rcases hMerge with ⟨hextM, hlenM, hltM, hncM, hnnM, hvalM⟩
      have hglM := hextM.length_le
      have hq_pow : rMerge.2.length < 2 ^ r := by
        have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ]; ring
        omega
      set rRec := chainInv base r rMerge.1 rMerge.2 with hrRec
      have hRec := ih rMerge.1 rMerge.2 hq_pow hltM
      rw [← hrRec] at hRec
      rcases hRec with ⟨hextR, hlenR, hltR, hncR, hnnR, hvalR⟩
      have hglR := hextR.length_le
      set rLeft := mapAndWith base rNot.2 rRec.1 rRec.2 with hrLeft
      have hnotM_R : rNot.2 < base + rRec.1.length := by omega
      have hLeft := mapAndWith_spec base rNot.2 rRec.2 rRec.1 hnotM_R hltR
      rw [← hrLeft] at hLeft
      rcases hLeft with ⟨hextL, hlenL, hltL, hncL, hnnL, hvalL⟩
      have hglL := hextL.length_le
      set rRight := mapOrWith base rNot.2 rLeft.1 (rRec.2.take rightW.length) with hrRight
      have hnotM_L : rNot.2 < base + rLeft.1.length := by omega
      have hTake_lt : ∀ i ∈ rRec.2.take rightW.length, i < base + rLeft.1.length := fun i hi =>
        lt_of_lt_of_le (hltR i (List.mem_of_mem_take hi)) (by omega)
      have hRight := mapOrWith_spec base rNot.2 (rRec.2.take rightW.length) rLeft.1 hnotM_L hTake_lt
      rw [← hrRight] at hRight
      rcases hRight with ⟨hextRi, hlenRi, hltRi, hncRi, hnnRi, hvalRi⟩
      have hglRi := hextRi.length_le
      have hTake_len : (rRec.2.take rightW.length).length = rightW.length := by
        rw [List.length_take]; omega
      have hext_all : Extends base gs rRight.1 :=
        (((hextN.trans hextM).trans hextR).trans hextL).trans hextRi
      have hlen_out : (rLeft.2 ++ [rNot.2] ++ rRight.2).length = ys.length := by
        simp only [List.length_append, List.length_singleton]; omega
      dsimp only
      refine ⟨hext_all, hlen_out, ?_, by omega, by omega, ?_⟩
      · intro i hi
        simp only [List.mem_append, List.mem_singleton] at hi
        rcases hi with (hi | rfl) | hi
        · exact lt_of_lt_of_le (hltL i hi) (by omega)
        · omega
        · exact hltRi i hi
      · intro w hw hdec k hk
        have hval_notM : (wiresFrom rNot.1 w).getD rNot.2 false =
            !((wiresFrom gs w).getD (ys.getD q 0) false) := hvalN w hw
        have hval_merge_eval : ∀ (t : ℕ), t < q →
            (wiresFrom rMerge.1 w).getD (rMerge.2.getD t 0) false =
              if (wiresFrom gs w).getD (ys.getD q 0) false = false then
                (wiresFrom gs w).getD (ys.getD t 0) false
              else
                if q + 1 + t < ys.length then
                  (wiresFrom gs w).getD (ys.getD (q + 1 + t) 0) false
                else false := by
          intro t ht
          have hvm := hvalM w hw t (by omega)
          rw [hvm, hval_notM]
          have hL_el : leftW.getD t 0 = ys.getD t 0 := getD_take ys q t 0 ht
          rw [hL_el, hextN.wire_eq w hw _ (hys _ (getD_mem ys t 0 (by omega)))]
          cases hmq : (wiresFrom gs w).getD (ys.getD q 0) false
          · simp only [Bool.not_false, Bool.and_true, ↓reduceIte]
            split_ifs with hrt
            · have hR_el : rightW.getD t 0 = ys.getD (q + 1 + t) 0 := getD_drop ys (q + 1) t 0
              rw [hR_el, hextN.wire_eq w hw _ (hys _ (getD_mem ys (q + 1 + t) 0 (by omega)))]
              have hle := hdec q (q + 1 + t) hq_lt (by omega) (by omega)
              rw [hmq] at hle
              have h0f : (wiresFrom gs w).getD (ys.getD (q + 1 + t) 0) false = false := by
                cases hv : (wiresFrom gs w).getD (ys.getD (q + 1 + t) 0) false
                · rfl
                · rw [hv] at hle; exact absurd hle not_true_le_false
              rw [h0f, Bool.or_false]
            · rfl
          · simp only [Bool.not_true, Bool.and_false, Bool.false_or, Bool.true_eq_false, ↓reduceIte]
            split_ifs with hrt1 hrt2
            · have hR_el : rightW.getD t 0 = ys.getD (q + 1 + t) 0 := getD_drop ys (q + 1) t 0
              rw [hR_el, hextN.wire_eq w hw _ (hys _ (getD_mem ys (q + 1 + t) 0 hrt2))]
            · omega
            · omega
            · rfl
        have hdec_merge : ∀ (i j : ℕ), i < rMerge.2.length → j < rMerge.2.length → i ≤ j →
            (wiresFrom rMerge.1 w).getD (rMerge.2.getD j 0) false ≤
              (wiresFrom rMerge.1 w).getD (rMerge.2.getD i 0) false := by
          intro i j hi hj hij
          rw [hval_merge_eval i (by omega), hval_merge_eval j (by omega)]
          cases hmq : (wiresFrom gs w).getD (ys.getD q 0) false
          · simp only [↓reduceIte]; exact hdec i j (by omega) (by omega) hij
          · simp only [Bool.true_eq_false, ↓reduceIte]
            split_ifs with h1 h2
            · exact hdec (q + 1 + i) (q + 1 + j) h2 h1 (by omega)
            · omega
            · exact Bool.false_le _
            · exact le_refl false
        have hval_rec := hvalR w hw hdec_merge
        have hextNR : Extends base rNot.1 rRec.1 := hextM.trans hextR
        have hextNL : Extends base rNot.1 rLeft.1 := hextNR.trans hextL
        have hextNRi : Extends base rNot.1 rRight.1 := hextNL.trans hextRi
        by_cases hk_lt : k < q
        · have hk1 : k < (rLeft.2 ++ [rNot.2]).length := by
            simp only [List.length_append, List.length_singleton]; omega
          have hget : (rLeft.2 ++ [rNot.2] ++ rRight.2).getD k 0 = rLeft.2.getD k 0 := by
            rw [getD_append_left _ _ k 0 hk1, getD_append_left _ _ k 0 (by omega)]
          rw [hget, hextRi.wire_eq w hw _ (hltL _ (getD_mem rLeft.2 k 0 (by omega))),
              hvalL w hw k (by omega), hextNR.wire_eq w hw rNot.2 hltN, hval_notM,
              hval_rec k (by omega), hval_merge_eval k hk_lt]
          cases hmq : (wiresFrom gs w).getD (ys.getD q 0) false
          · simp
          · have hle := hdec k q (by omega) hq_lt (by omega)
            rw [hmq] at hle
            have hkt : (wiresFrom gs w).getD (ys.getD k 0) false = true := by
              cases hv : (wiresFrom gs w).getD (ys.getD k 0) false
              · rw [hv] at hle; exact absurd hle not_true_le_false
              · rfl
            rw [hkt]; simp
        · by_cases hk_eq : k = q
          · rw [hk_eq]
            have hk1 : q < (rLeft.2 ++ [rNot.2]).length := by
              simp only [List.length_append, List.length_singleton]; omega
            have hget : (rLeft.2 ++ [rNot.2] ++ rRight.2).getD q 0 = rNot.2 := by
              rw [getD_append_left _ _ q 0 hk1, getD_append_right _ _ q 0 (by omega)]
              have hsub : q - rLeft.2.length = 0 := by omega
              rw [hsub]; rfl
            rw [hget, hextNRi.wire_eq w hw rNot.2 hltN, hval_notM]
          · set t := k - (q + 1)
            have ht_lt : t < rightW.length := by omega
            have hk_eq' : q + 1 + t = k := by omega
            have hlen_prefix : (rLeft.2 ++ [rNot.2]).length = q + 1 := by
              simp only [List.length_append, List.length_singleton]; omega
            have hget : (rLeft.2 ++ [rNot.2] ++ rRight.2).getD k 0 = rRight.2.getD t 0 := by
              rw [getD_append_right _ _ k 0 (by omega), hlen_prefix]
            rw [hget, hvalRi w hw t (by omega), hextNL.wire_eq w hw rNot.2 hltN, hval_notM,
                getD_take rRec.2 rightW.length t 0 ht_lt,
                hextL.wire_eq w hw _ (hltR _ (getD_mem rRec.2 t 0 (by omega))),
                hval_rec t (by omega), hval_merge_eval t (by omega)]
            cases hmq : (wiresFrom gs w).getD (ys.getD q 0) false
            · have hle := hdec q k hq_lt hk (by omega)
              rw [hmq] at hle
              have hkf : (wiresFrom gs w).getD (ys.getD k 0) false = false := by
                cases hv : (wiresFrom gs w).getD (ys.getD k 0) false
                · rfl
                · rw [hv] at hle; exact absurd hle not_true_le_false
              rw [hkf]; simp
            · simp only [Bool.not_true, Bool.false_or, Bool.true_eq_false, ↓reduceIte]
              rw [hk_eq', if_pos hk]

def threshStepAux (base w : ℕ) : List Gate → ℕ → List ℕ → List Gate × List ℕ
  | gs, p, [] =>
    let r := emitAnd base gs p w
    (r.1, [r.2])
  | gs, p, q :: qs =>
    let r1 := emitAnd base gs p w
    let r2 := emitOr base r1.1 q r1.2
    let rest := threshStepAux base w r2.1 q qs
    (rest.1, r2.2 :: rest.2)

lemma threshStepAux_spec (base w : ℕ) (qs : List ℕ) (p : ℕ) (gs : List Gate)
    (hw : w < base + gs.length) (hp : p < base + gs.length)
    (hqs : ∀ i ∈ qs, i < base + gs.length) :
    let r := threshStepAux base w gs p qs
    Extends base gs r.1 ∧
    r.2.length = qs.length + 1 ∧
    (∀ i ∈ r.2, i < base + r.1.length) ∧
    notCount ⟨r.1, 0⟩ = notCount ⟨gs, 0⟩ ∧
    nonNot r.1 = nonNot gs + 2 * qs.length + 1 ∧
    ∀ (v : List Bool), v.length = base →
      ∀ (j : ℕ), j < qs.length + 1 →
        (wiresFrom r.1 v).getD (r.2.getD j 0) false =
          if j < qs.length then
            (wiresFrom gs v).getD (qs.getD j 0) false ||
              ((wiresFrom gs v).getD ((p :: qs).getD j 0) false && (wiresFrom gs v).getD w false)
          else
            (wiresFrom gs v).getD ((p :: qs).getD qs.length 0) false && (wiresFrom gs v).getD w false := by
  induction qs generalizing p gs with
  | nil =>
    dsimp only [threshStepAux]
    have h1 := emitAnd_spec base gs p w hp hw
    rcases h1 with ⟨hext, hlt, hnc, hnn, hval⟩
    refine ⟨hext, rfl, ?_, hnc, by simp [hnn], ?_⟩
    · intro i hi; simp only [List.mem_singleton] at hi; subst hi; exact hlt
    · intro v hv j hj
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0
      simpa using hval v hv
  | cons q qs ih =>
    dsimp only [threshStepAux]
    have hq : q < base + gs.length := hqs q (List.mem_cons_self ..)
    have hqs' : ∀ i ∈ qs, i < base + gs.length := fun i hi => hqs i (List.mem_cons_of_mem _ hi)
    set r1 := emitAnd base gs p w with hr1
    have h1 := emitAnd_spec base gs p w hp hw
    rw [← hr1] at h1
    rcases h1 with ⟨hext1, hlt1, hnc1, hnn1, hval1⟩
    have hgl1 := hext1.length_le
    set r2 := emitOr base r1.1 q r1.2 with hr2
    have h2 := emitOr_spec base r1.1 q r1.2 (by omega) hlt1
    rw [← hr2] at h2
    rcases h2 with ⟨hext2, hlt2, hnc2, hnn2, hval2⟩
    have hgl2 := hext2.length_le
    have hext12 := hext1.trans hext2
    set rest := threshStepAux base w r2.1 q qs with hrest
    have h3 := ih q r2.1 (by omega) (by omega) (fun i hi => lt_of_lt_of_le (hqs' i hi) (by omega))
    rw [← hrest] at h3
    rcases h3 with ⟨hext3, hlen3, hlt3, hnc3, hnn3, hval3⟩
    have hgl3 := hext3.length_le
    refine ⟨hext12.trans hext3, by simp [hlen3], ?_, by omega, by simp only [List.length_cons]; omega, ?_⟩
    · intro i hi
      simp only [List.mem_cons] at hi
      rcases hi with rfl | hi
      · omega
      · exact hlt3 i hi
    · intro v hv j hj
      cases j with
      | zero =>
        change (wiresFrom rest.1 v).getD r2.2 false = _
        simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceIte]
        rw [hext3.wire_eq v hv _ hlt2, hval2 v hv, hval1 v hv, hext1.wire_eq v hv q hq]
        rfl
      | succ j' =>
        have hj' : j' < qs.length + 1 := by simp at hj; omega
        change (wiresFrom rest.1 v).getD (rest.2.getD j' 0) false = _
        simp only [List.length_cons, Nat.add_lt_add_iff_right]
        rw [hval3 v hv j' hj']
        split_ifs with hlt
        · have hmem1 : qs.getD j' 0 ∈ qs := getD_mem qs j' 0 hlt
          have hmem2 : (q :: qs).getD j' 0 ∈ q :: qs := getD_mem (q :: qs) j' 0 (by simp; omega)
          rw [hext12.wire_eq v hv _ (hqs' _ hmem1),
              hext12.wire_eq v hv _ (hqs _ hmem2),
              hext12.wire_eq v hv w hw]
          rfl
        · have hmem2 : (q :: qs).getD qs.length 0 ∈ q :: qs := getD_mem (q :: qs) qs.length 0 (by simp)
          rw [hext12.wire_eq v hv _ (hqs _ hmem2), hext12.wire_eq v hv w hw]
          rfl

def monotoneCountThresh (base oneWire : ℕ) : List Gate → List ℕ → List Gate × List ℕ
  | gs, [] => (gs, [oneWire])
  | gs, w :: ws =>
    let r1 := monotoneCountThresh base oneWire gs ws
    match r1.2 with
    | [] => (r1.1, [oneWire])
    | p0 :: ps =>
      let r2 := threshStepAux base w r1.1 p0 ps
      (r2.1, p0 :: r2.2)

lemma monotoneCountThresh_spec (base oneWire : ℕ) (ws : List ℕ) (gs : List Gate)
    (hone : oneWire < base + gs.length) (hws : ∀ i ∈ ws, i < base + gs.length) :
    let r := monotoneCountThresh base oneWire gs ws
    Extends base gs r.1 ∧
    r.2.length = ws.length + 1 ∧
    (∀ i ∈ r.2, i < base + r.1.length) ∧
    notCount ⟨r.1, 0⟩ = notCount ⟨gs, 0⟩ ∧
    nonNot r.1 = nonNot gs + ws.length ^ 2 ∧
    ∀ (v : List Bool), v.length = base → (wiresFrom gs v).getD oneWire false = true →
      ∀ (ℓ : ℕ), ℓ ≤ ws.length →
        (wiresFrom r.1 v).getD (r.2.getD ℓ 0) false =
          decide (ℓ ≤ (ws.filter fun i => (wiresFrom gs v).getD i false).length) := by
  induction ws generalizing gs with
  | nil =>
    dsimp only [monotoneCountThresh]
    refine ⟨Extends.refl base gs, rfl, ?_, rfl, by simp, ?_⟩
    · intro i hi; simp only [List.mem_singleton] at hi; subst hi; exact hone
    · intro v _ h1 ℓ hℓ
      simp only [List.length_nil, Nat.le_zero] at hℓ
      subst hℓ
      simpa using h1
  | cons w ws ih =>
    dsimp only [monotoneCountThresh]
    have hw : w < base + gs.length := hws w (List.mem_cons_self ..)
    have hws' : ∀ i ∈ ws, i < base + gs.length := fun i hi => hws i (List.mem_cons_of_mem _ hi)
    set r1 := monotoneCountThresh base oneWire gs ws with hr1
    have h1 := ih gs hone hws'
    rw [← hr1] at h1
    rcases h1 with ⟨hext1, hlen1, hlt1, hnc1, hnn1, hval1⟩
    have hgl1 := hext1.length_le
    cases hr : r1.2 with
    | nil => rw [hr] at hlen1; simp at hlen1
    | cons p0 ps =>
      dsimp only
      have hps_len : ps.length = ws.length := by rw [hr] at hlen1; simp at hlen1; omega
      have hp0_lt : p0 < base + r1.1.length := hlt1 p0 (by rw [hr]; exact List.mem_cons_self ..)
      have hps_lt : ∀ i ∈ ps, i < base + r1.1.length := fun i hi =>
        hlt1 i (by rw [hr]; exact List.mem_cons_of_mem _ hi)
      set r2 := threshStepAux base w r1.1 p0 ps with hr2
      have h2 := threshStepAux_spec base w ps p0 r1.1 (by omega) hp0_lt hps_lt
      rw [← hr2] at h2
      rcases h2 with ⟨hext2, hlen2, hlt2, hnc2, hnn2, hval2⟩
      have hgl2 := hext2.length_le
      have hsq : (ws.length + 1) ^ 2 = ws.length ^ 2 + 2 * ws.length + 1 := by ring
      refine ⟨hext1.trans hext2, by simp [hlen2, hps_len], ?_, by omega,
        by simp only [List.length_cons]; omega, ?_⟩
      · intro i hi
        simp only [List.mem_cons] at hi
        rcases hi with rfl | hi
        · omega
        · exact hlt2 i hi
      · intro v hv h1v ℓ hℓ
        simp only [List.length_cons] at hℓ
        have hevalw : (wiresFrom r1.1 v).getD w false = (wiresFrom gs v).getD w false :=
          hext1.wire_eq v hv w hw
        have hcount_le : (ws.filter fun i => (wiresFrom gs v).getD i false).length ≤ ws.length :=
          List.length_filter_le _ _
        cases ℓ with
        | zero =>
          change (wiresFrom r2.1 v).getD p0 false = _
          rw [hext2.wire_eq v hv p0 hp0_lt]
          have hv0 := hval1 v hv h1v 0 (Nat.zero_le _)
          rw [hr] at hv0
          simpa using hv0
        | succ j =>
          change (wiresFrom r2.1 v).getD (r2.2.getD j 0) false = _
          have hj_lt : j < ps.length + 1 := by omega
          rw [hval2 v hv j hj_lt, hevalw]
          by_cases hjl : j < ps.length
          · rw [if_pos hjl]
            have hj1 : j + 1 ≤ ws.length := by omega
            have hvj1 := hval1 v hv h1v (j + 1) hj1
            have hvj := hval1 v hv h1v j (by omega)
            rw [hr] at hvj1 hvj
            change (wiresFrom r1.1 v).getD (ps.getD j 0) false = _ at hvj1
            rw [hvj1, hvj, List.filter_cons]
            cases hgw : (wiresFrom gs v).getD w false
            · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.or_false]
            · simp only [↓reduceIte, Bool.and_true, List.length_cons]
              apply Bool.eq_iff_iff.mpr
              simp only [Bool.or_eq_true, decide_eq_true_eq]
              omega
          · rw [if_neg hjl]
            have hjeq : j = ws.length := by omega
            subst hjeq
            have hvj := hval1 v hv h1v ws.length (le_refl _)
            rw [hr, ← hps_len] at hvj
            rw [hvj, List.filter_cons]
            cases hgw : (wiresFrom gs v).getD w false
            · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false]
              symm; exact decide_eq_false (by omega)
            · simp only [↓reduceIte, Bool.and_true, List.length_cons]
              apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega


private abbrev readW {n : ℕ} (gs : List Gate) (i : ℕ) (x : Fin n → Bool) :=
  (wiresFrom gs (List.ofFn x)).getD i false

private def Rep {n : ℕ} {α : Type} (gs : List Gate) (X : α → Fin n → Bool)
    (v : α → Bool) := ∃ i < n + gs.length, ∀ a, readW gs i (X a) = v a

private structure Budget (n : ℕ) (gs hs : List Gate) (s k : ℕ) : Prop where
  ext : Extends n gs hs
  pos : nonNot hs ≤ nonNot gs + s
  neg : notCount ⟨hs,0⟩ ≤ notCount ⟨gs,0⟩ + k

private theorem Budget.id {n gs} : Budget n gs gs 0 0 :=
  ⟨Extends.refl _ _, by omega, by omega⟩

private theorem Budget.join {n gs hs ts s k t l S K}
    (a : Budget n gs hs s k) (b : Budget n hs ts t l) (sz : s+t ≤ S) (ng : k+l ≤ K) :
    Budget n gs ts S K :=
  ⟨a.ext.trans b.ext, by have := a.pos; have := b.pos; omega,
    by have := a.neg; have := b.neg; omega⟩

private theorem Rep.keep {n α gs hs s k} {X : α → Fin n → Bool} {v} (a : Rep gs X v)
    (b : Budget n gs hs s k) : Rep hs X v := by
  obtain ⟨i, hi, h⟩ := a
  exact ⟨i, by have := b.ext.length_le; omega, fun x =>
    (b.ext.wire_eq _ (by simp) _ hi).trans (h x)⟩

private theorem Rep.input {n α gs} (X : α → Fin n → Bool) (i : Fin n) :
    Rep gs X (fun a => X a i) := by
  refine ⟨i.val, by omega, fun a => ?_⟩
  rw [readW, wiresFrom_getD_lt _ _ _ (by simp)]
  simp [List.getD_eq_getElem?_getD]

private def bop (b v w : Bool) := if b then v && w else v || w

private theorem bin {n α gs} {X : α → Fin n → Bool} {v w} (b : Bool)
    (a : Rep gs X v) (c : Rep gs X w) :
    ∃ hs, Budget n gs hs 1 0 ∧ Rep hs X (fun x => bop b (v x) (w x)) := by
  obtain ⟨i,hi,h⟩ := a
  obtain ⟨j,hj,h'⟩ := c
  cases b
  · obtain ⟨e,lt,ng,sz,hv⟩ := emitOr_spec n gs i j hi hj
    exact ⟨_, ⟨e,by omega,by omega⟩, _,lt, fun x => (hv _ (by simp)).trans (congrArg₂ Bool.or (h x) (h' x))⟩
  · obtain ⟨e,lt,ng,sz,hv⟩ := emitAnd_spec n gs i j hi hj
    exact ⟨_, ⟨e,by omega,by omega⟩, _,lt, fun x => (hv _ (by simp)).trans (congrArg₂ Bool.and (h x) (h' x))⟩

private abbrev initial : List Gate := [⟨.or, []⟩, ⟨.and, []⟩]

private theorem constants {n α} (X : α → Fin n → Bool) (b : Bool) :
    Rep initial X (fun _ => b) := by
  cases b
  · refine ⟨n,by simp [initial], fun a => ?_⟩
    simp [readW, initial, wiresFrom, GateOp.eval, List.getD_eq_getElem?_getD,
      List.getElem?_append]
  · refine ⟨n+1,by simp [initial], fun a => ?_⟩
    simp [readW, initial, wiresFrom, GateOp.eval, List.getD_eq_getElem?_getD,
      List.getElem?_append]

private abbrev IdX (n : ℕ) := fun x : Fin n → Bool => x

private theorem thresholds (n : ℕ) : ∃ hs, Budget n initial hs (n^2) 0 ∧
    ∀ t ≤ n, Rep hs (IdX n) (fun x => decide (t ≤ wt x)) := by
  obtain ⟨one,ho,hv⟩ := constants (IdX n) true
  let ws := List.range n
  obtain ⟨e,len,bd,ng,sz,ev⟩ := monotoneCountThresh_spec n one ws initial ho
    (by intro i hi; have := List.mem_range.mp hi; omega)
  have len' : ws.length = n := List.length_range
  refine ⟨_, ⟨e,by rw [sz,len'],by omega⟩, fun t ht => ?_⟩
  refine ⟨_,bd _ (getD_mem _ t 0 (by omega)), fun x => ?_⟩
  rw [readW,ev _ (by simp) (hv x) t (by omega)]
  congr 2
  have he : ws = (List.finRange n).map Fin.val := by simp [ws]
  rw [he,List.filter_map]
  simp only [List.length_map]
  have hh (i : Fin n) : (wiresFrom initial (List.ofFn x)).getD i.val false = x i := by
    rw [wiresFrom_getD_lt _ _ _ (by simp)]
    simp [List.getD_eq_getElem?_getD]
  simp only [Function.comp_def,hh]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter x)]
  simp [wt,List.toFinset_filter]

private theorem invertOdd {gs : List Gate} {n t r : ℕ} (hr : t < 2^r)
    (ready : ∀ j < t, Rep gs (IdX n) (fun x => decide (2*j+1 ≤ wt x))) :
    ∃ hs, Budget n gs hs (4*t) r ∧
      ∀ j < t, Rep hs (IdX n) (fun x => decide (wt x < 2*j+1)) := by
  classical
  have avail (j : Fin t) := ready j j.isLt
  choose w wb wv using avail
  let ys := List.ofFn w
  have len : ys.length = t := by simp [ys]
  have get (j : ℕ) (hj : j<t) : ys.getD j 0 = w ⟨j,hj⟩ := by
    simp [ys,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp [hj] : j < (List.ofFn w).length)]
  obtain ⟨ext,ol,ob,ng,sz,ev⟩ := chainInv_spec n r gs ys (by omega) (by
    intro i hi; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi; exact wb j)
  refine ⟨_,⟨ext,by omega,ng⟩,fun j hj => ⟨_,ob _ (getD_mem _ j 0 (by omega)),fun x => ?_⟩⟩
  have val (i : ℕ) (hi : i<t) : readW gs (ys.getD i 0) x = decide (2*i+1 ≤ wt x) := by
    rw [get i hi]; exact wv _ x
  rw [readW,ev _ (by simp) (by
    intro i l hi hl le
    change readW gs _ x ≤ readW gs _ x
    rw [val l (by omega),val i (by omega),bool_le_iff]
    simp only [decide_eq_true_eq]; omega) j (by omega)]
  change (!(readW gs (ys.getD j 0) x)) = _
  rw [val j hj]
  by_cases h : 2*j+1 ≤ wt x <;> simp [h,show (wt x < 2*j+1) ↔ ¬2*j+1 ≤ wt x from lt_iff_not_ge]

private theorem Rep.extend {n α gs hs} {X : α → Fin n → Bool} {v} (a : Rep gs X v)
    (e : Extends n gs hs) : Rep hs X v :=
  a.keep (⟨e, Nat.le_add_left .., Nat.le_add_left ..⟩ :
    Budget n gs hs (nonNot hs) (notCount ⟨hs,0⟩))

private def agg (b : Bool) (q : ℕ → Bool) : ℕ → Bool
  | 0 => b
  | t+1 => bop b (agg b q t) (q t)

private theorem agg_all (q : ℕ → Bool) (t : ℕ) : agg true q t = true ↔ ∀ j<t, q j = true := by
  induction t with
  | zero => simp [agg]
  | succ t ih =>
    simp [agg,bop,ih]
    constructor
    · rintro ⟨h,e⟩ j hj; rcases lt_or_eq_of_le hj with hj | rfl
      · exact h j hj
      · exact e
    · intro h; exact ⟨fun j hj => h j hj.le,h t le_rfl⟩

private theorem agg_any (q : ℕ → Bool) (t : ℕ) : agg false q t = true ↔ ∃ j<t, q j = true := by
  induction t with
  | zero => simp [agg]
  | succ t ih =>
    simp [agg,bop,ih]
    constructor
    · rintro (⟨j,hj,h⟩ | h)
      · exact ⟨j,hj.le,h⟩
      · exact ⟨t,le_rfl,h⟩
    · rintro ⟨j,hj,h⟩; rcases lt_or_eq_of_le hj with hj | rfl
      · exact Or.inl ⟨j,hj,h⟩
      · exact Or.inr h

private theorem collect {n α gs c} {X : α → Fin n → Bool} (b : Bool) (q : ℕ → α → Bool)
    (start : Rep gs X (fun _ => b)) (t : ℕ)
    (mk : ∀ j<t, ∀ hs, Extends n gs hs → ∃ ts, Budget n hs ts c 0 ∧ Rep ts X (q j)) :
    ∃ hs, Budget n gs hs (t*(c+1)) 0 ∧ Rep hs X (fun x => agg b (fun j => q j x) t) := by
  induction t with
  | zero => exact ⟨gs,by simpa using (Budget.id (n:=n) (gs:=gs)),start⟩
  | succ t ih =>
    obtain ⟨hs,bh,v⟩ := ih (fun j h => mk j (by omega))
    obtain ⟨ts,bt,u⟩ := mk t (by omega) hs bh.ext
    obtain ⟨ls,bl,w⟩ := bin b (v.keep bt) u
    exact ⟨ls,bh.join (bt.join bl (le_refl _) (K:=0) (by decide)) (by rw [Nat.succ_mul]) (by decide),w⟩

private def flip (b v : Bool) := if b then !v else v

private theorem oneGate {n α gs} {X : α → Fin n → Bool} {v : α → List Bool}
    (cs : ∀ b, Rep gs X (fun _ => b))
    (av : ∀ i b, Rep gs X (fun a => flip b ((v a).getD i false)))
    (g : Gate) (hg : FanInTwo ⟨[g],0⟩) (b : Bool) :
    ∃ hs, Budget n gs hs 1 0 ∧ Rep hs X (fun a =>
      flip b (g.op.eval (g.inputs.map fun i => (v a).getD i false))) := by
  have same : Budget n gs gs 1 0 := ⟨Extends.refl ..,by omega,by omega⟩
  obtain ⟨op,sz⟩ := hg g (by simp)
  rcases g with ⟨op',ins⟩
  change op' = .and ∨ op' = .or ∨ op' = .not at op
  change ins.length ≤ 2 at sz
  rcases op with rfl | rfl | rfl
  all_goals cases ins with
    | nil => refine ⟨gs,same,?_⟩; simp only [List.map_nil]; exact cs _
    | cons i l =>
      cases l with
      | nil =>
        cases b <;> first
          | exact ⟨gs,same,by simpa [flip,GateOp.eval] using av i true⟩
          | exact ⟨gs,same,by simpa [flip,GateOp.eval] using av i false⟩
      | cons j tail =>
        have et : tail = [] := by simpa using sz
        subst tail
        cases b
        all_goals first
          | exact ⟨gs,same,by simpa [flip,GateOp.eval] using av i true⟩
          | exact ⟨gs,same,by simpa [flip,GateOp.eval] using av i false⟩
          | simpa [flip,GateOp.eval,bop] using bin true (av i false) (av j false)
          | simpa [flip,GateOp.eval,bop] using bin false (av i false) (av j false)
          | simpa [flip,GateOp.eval,bop] using bin true (av i true) (av j true)
          | simpa [flip,GateOp.eval,bop] using bin false (av i true) (av j true)

private theorem simulation {n α} (X : α → Fin n → Bool) (gates : List Gate)
    (fan : FanInTwo ⟨gates,0⟩) (gs : List Gate) (cs : ∀ b, Rep gs X (fun _ => b))
    (v : α → List Bool) (L : ℕ) (lv : ∀ a, (v a).length = L)
    (av : ∀ i b, Rep gs X (fun a => flip b ((v a).getD i false))) :
    ∃ hs, Budget n gs hs (2*gates.length) 0 ∧
      ∀ i b, Rep hs X (fun a => flip b ((wiresFrom gates (v a)).getD i false)) := by
  induction gates generalizing gs v L with
  | nil => exact ⟨gs,by simpa using (Budget.id (n:=n) (gs:=gs)),av⟩
  | cons g gates ih =>
    have hg : FanInTwo ⟨[g],0⟩ := by simpa [FanInTwo] using fan g (by simp)
    have rest : FanInTwo ⟨gates,0⟩ := fun g' h => fan g' (by simp [h])
    obtain ⟨g₁,b₁,p₁⟩ := oneGate cs av g hg false
    obtain ⟨g₂,b₂,p₂⟩ := oneGate (fun b => (cs b).keep b₁)
      (fun i b => (av i b).keep b₁) g hg true
    let w a := v a ++ [g.op.eval (g.inputs.map fun i => (v a).getD i false)]
    have lw (a) : (w a).length = L+1 := by simp [w,lv]
    have bb := b₁.join b₂ (le_refl _) (K:=0) (by decide)
    obtain ⟨hs,bs,out⟩ := ih rest g₂ (fun b => (cs b).keep bb) w (L+1) lw (by
      intro i b
      by_cases hi : i < L
      · have h a : (w a).getD i false = (v a).getD i false :=
          getD_append_left _ _ _ _ (by rw [lv]; exact hi)
        simpa only [h] using (av i b).keep bb
      · by_cases eq : i = L
        · subst i
          have h a : (w a).getD L false = g.op.eval (g.inputs.map fun i => (v a).getD i false) := by
            dsimp only [w]; rw [getD_append_right _ _ L false (by rw [lv]),lv,Nat.sub_self]; rfl
          simp only [h]
          cases b
          · exact p₁.keep b₂
          · exact p₂
        · have h a : (w a).getD i false = false := getD_ge_length _ _ _ (by rw [lw]; omega)
          simpa only [h] using (cs (flip b false)).keep bb)
    exact ⟨hs,bb.join bs (by simp; omega) (by decide),out⟩

private def tap {m p : ℕ} (block : Fin 4) (j : Fin m) : Fin (5*m+p) :=
  ⟨block.val*m+j.val,by have := Nat.mul_le_mul_right m (show block.val ≤ 4 by omega); omega⟩

private abbrev Mask {m p : ℕ} (x : Fin (5*m+p) → Bool) :=
  ∀ j : Fin m, (x (tap 0 j) = true ∨ x (tap 1 j) = true) ∧
    (x (tap 2 j) = true ∨ x (tap 3 j) = true)

private theorem encoded_mask {m p : ℕ} {x : Fin (5*m+p) → Bool} {z u}
    (enc : Enc x z u) : Mask x := by
  intro j
  have a := (enc (tap 0 j) j).1 (by simp [tap])
  have b := (enc (tap 1 j) j).2.1 (by simp [tap])
  have c := (enc (tap 2 j) j).2.2.1 rfl
  have d := (enc (tap 3 j) j).2.2.2 rfl
  rw [a,b,c,d]; cases z j <;> cases u j <;> decide

private theorem mask_encoded {m p : ℕ} (hm : 1 ≤ m) {x : Fin (5*m+p) → Bool}
    (h : wt x = 2*m) (mask : Mask x) :
    Enc x (fun j => x (tap 0 j)) (fun j => x (tap 2 j)) := by
  let z (j : Fin m) := x (tap 0 j)
  let u (j : Fin m) := x (tap 2 j)
  let mid : Fin (4*m) := ⟨2*m,by omega⟩
  let y := point (p:=p) z u mid
  have sub : Finset.univ.filter (fun i => y i = true) ⊆ Finset.univ.filter (fun i => x i = true) := by
    intro i hi; simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    rcases (mid_mem z u hm i).mp hi with ⟨j,hj⟩ | ⟨j,hj⟩
    · by_cases hz : z j = true
      · rw [show i = tap 0 j from Fin.ext (by simpa [tap,hz] using hj)]; exact hz
      · rw [show i = tap 1 j from Fin.ext (by simpa [tap,hz] using hj)]
        exact (mask j).1.resolve_left hz
    · by_cases hu : u j = true
      · rw [show i = tap 2 j from Fin.ext (by simpa [tap,hu] using hj)]; exact hu
      · rw [show i = tap 3 j from Fin.ext (by simpa [tap,hu] using hj)]
        exact (mask j).2.resolve_left hu
  have eq := Finset.eq_of_subset_of_card_le sub (show wt x ≤ wt y by rw [h,point_wt])
  have same : x = y := by
    funext i; apply Bool.eq_iff_iff.mpr
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using Finset.ext_iff.mp eq.symm i
  change Enc x z u
  exact (congrArg (fun v => Enc v z u) same).mpr (mid_enc z u hm)

private def maskSignal {m p : ℕ} (x : Fin (5*m+p) → Bool) := agg true (fun j =>
  if h : j < m then
    (x (tap 0 ⟨j,h⟩) || x (tap 1 ⟨j,h⟩)) && (x (tap 2 ⟨j,h⟩) || x (tap 3 ⟨j,h⟩))
  else false) m

private theorem mask_iff {m p : ℕ} (x : Fin (5*m+p) → Bool) : maskSignal x = true ↔ Mask x := by
  rw [maskSignal,agg_all]
  constructor
  · intro h j; simpa [j.isLt] using h j j.isLt
  · intro h j hj; simpa [hj] using h ⟨j,hj⟩

private theorem makeMask {m p : ℕ} (gs : List Gate)
    (cs : Rep gs (IdX (5*m+p)) (fun _ => true)) :
    ∃ hs, Budget (5*m+p) gs hs (m*4) 0 ∧ Rep hs (IdX (5*m+p)) maskSignal := by
  apply collect (c:=3) true _ cs
  intro j hj hs _
  let coord (b : Fin 4) := Rep.input (gs:=hs) (IdX (5*m+p)) (tap b (⟨j,hj⟩ : Fin m))
  obtain ⟨as,ba,a⟩ := bin false (coord 0) (coord 1)
  obtain ⟨bs,bb,b⟩ := bin false ((coord 2).keep ba) ((coord 3).keep ba)
  obtain ⟨ds,bd,d⟩ := bin true (a.keep bb) b
  exact ⟨ds,ba.join (bb.join bd (S:=2) (K:=0) (by decide) (by decide)) (by decide) (by decide),
    by simpa [dite_eq_left hj,bop,IdX] using d⟩

private structure Sample (m p : ℕ) where
  x : Fin (5*m+p) → Bool
  z : Fin m → Bool
  u : Fin m → Bool
  enc : Enc x z u

private theorem verifyRails {m p : ℕ} {V : (Fin m → Bool) → (Fin m → Bool) → Bool}
    {gates : List Gate} {out : ℕ} (fan : FanInTwo ⟨gates,out⟩)
    (eval : ∀ z u, Circuit.eval ⟨gates,out⟩ (List.ofFn z ++ List.ofFn u) = V z u)
    (gs : List Gate) (e : Extends (5*m+p) initial gs) :
    ∃ hs, Budget (5*m+p) gs hs (2*gates.length) 0 ∧
      Rep hs (Sample.x (m:=m) (p:=p)) (fun a => V a.z a.u) := by
  let X := Sample.x (m:=m) (p:=p)
  let v (a : Sample m p) := List.ofFn a.z ++ List.ofFn a.u
  have lv a : (v a).length = 2*m := by simp [v]; omega
  have cs (b : Bool) := (constants X b).extend e
  obtain ⟨hs,bc,all⟩ := simulation X gates fan gs cs v (2*m) lv (by
    intro i b
    by_cases hi : i < m
    · let j : Fin m := ⟨i,hi⟩
      have get a : (v a).getD i false = a.z j := by
        dsimp only [v]; rw [getD_append_left _ _ _ _ (by simp [hi])]
        simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp [hi] : i < (List.ofFn a.z).length),j]
      simp only [get]
      cases b
      · exact ⟨_,by have := (tap (p:=p) 0 j).isLt; omega,fun a =>
          (wiresFrom_getD_lt gs _ (tap 0 j).val (by simp)).trans (by
            simp [List.getD_eq_getElem?_getD]; exact (a.enc (tap 0 j) j).1 (by simp [tap]))⟩
      · obtain ⟨t,ht,h⟩ := Rep.input (gs:=gs) X (tap 1 j)
        exact ⟨t,ht,fun a => (h a).trans ((a.enc _ j).2.1 (by simp [tap]))⟩
    · by_cases h₂ : i < 2*m
      · let j : Fin m := ⟨i-m,by omega⟩
        have get a : (v a).getD i false = a.u j := by
          dsimp only [v]; rw [getD_append_right _ _ _ _ (by simp; omega)]
          simp [List.getD_eq_getElem?_getD,j,List.getElem?_eq_getElem (by simp; omega : i-m < (List.ofFn a.u).length)]
        simp only [get]
        cases b
        · obtain ⟨t,ht,h⟩ := Rep.input (gs:=gs) X (tap 2 j)
          exact ⟨t,ht,fun a => (h a).trans ((a.enc _ j).2.2.1 rfl)⟩
        · obtain ⟨t,ht,h⟩ := Rep.input (gs:=gs) X (tap 3 j)
          exact ⟨t,ht,fun a => (h a).trans ((a.enc _ j).2.2.2 rfl)⟩
      · have get a : (v a).getD i false = false := getD_ge_length _ _ _ (by rw [lv]; omega)
        simpa only [get] using cs (flip b false))
  obtain ⟨i,hi,h⟩ := all out false
  exact ⟨hs,bc,i,hi,fun a => (h a).trans (eval a.z a.u)⟩

private def term {m p : ℕ} (good : (Fin (5*m+p) → Bool) → Bool) (j : ℕ) (x : Fin (5*m+p) → Bool) :=
  (decide (2*j ≤ wt x) && decide (wt x < 2*j+1)) && (if j=m then good x else true)

private theorem output_eq {m p : ℕ} (hm : 1 ≤ m) {V f} (spec : @Spec m p V f)
    (good : (Fin (5*m+p) → Bool) → Bool)
    (crit : ∀ x, wt x = 2*m → (good x = true ↔ ∃ z u, V z u = true ∧ Enc x z u))
    (x : Fin (5*m+p) → Bool) :
    (agg false (fun j => term good j x) (2*m) || decide (4*m ≤ wt x)) = f x := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true,agg_any,decide_eq_true_eq,spec]
  have t (j) : term good j x = true ↔ wt x = 2*j ∧ (j=m → good x = true) := by
    by_cases e : j=m <;> simp [term,e] <;> omega
  simp only [t]
  constructor
  · rintro (⟨j,hj,h,c⟩ | big)
    · by_cases eq : j=m
      · subst j; exact Or.inl ⟨h,(crit x h).mp (c rfl)⟩
      · exact Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)
    · by_cases eq : wt x = 4*m
      · exact Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)
      · exact Or.inr (Or.inr (by omega))
  · rintro (⟨h,c⟩ | ⟨ne,le,even⟩ | big)
    · exact Or.inl ⟨m,by omega,h, fun _ => (crit x h).mpr c⟩
    · by_cases big : 4*m ≤ wt x
      · exact Or.inr big
      · exact Or.inl ⟨wt x / 2, by omega, by omega, by omega⟩
    · exact Or.inr (by omega)

private theorem circuit {m p : ℕ} (hm : 1 ≤ m) (gates : List Gate) (out : ℕ)
    {V f} (fan : FanInTwo ⟨gates,out⟩)
    (eval : ∀ z u, Circuit.eval ⟨gates,out⟩ (List.ofFn z ++ List.ofFn u) = V z u)
    (spec : @Spec m p V f) :
    ∃ C : Circuit, FanInTwo C ∧
      2^(C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ 5*m+p ∧
      C.gates.length ≤ 2*gates.length + 4*(5*m+p+1)^2 ∧
      ∀ x, C.eval (List.ofFn x) = f x := by
  let n := 5*m+p
  let r := (2*m).log2+1
  have hr : 2*m < 2^r := Nat.lt_log2_self
  have rp : 2^r ≤ 4*m := by
    have := Nat.log2_self_le (n:=2*m) (by omega)
    dsimp [r]; rw [pow_succ]; omega
  obtain ⟨g₁,b₁,th⟩ := thresholds n
  obtain ⟨g₂,b₂,odd⟩ := invertOdd hr (fun j (hj : j<2*m) => th (2*j+1) (by dsimp [n]; omega))
  have e₂ := b₁.ext.trans b₂.ext
  obtain ⟨g₃,b₃,w,hw,vw⟩ := verifyRails fan eval g₂ e₂
  have e₃ := e₂.trans b₃.ext
  obtain ⟨g₄,b₄,mask⟩ := makeMask (m:=m) (p:=p) g₃ ((constants _ true).extend e₃)
  let v := readW (n:=n) g₃ w
  have vrep : Rep g₃ (IdX n) v := ⟨w,hw,fun _ => rfl⟩
  let good x := bop true (maskSignal (m:=m) (p:=p) x) (v x)
  obtain ⟨g₅,b₅,hg⟩ := bin true mask (vrep.keep b₄)
  have crit x (h : wt x = 2*m) : good x = true ↔ ∃ z u, V z u = true ∧ Enc x z u := by
    simp only [good,bop,if_true,Bool.and_eq_true,mask_iff]
    constructor
    · rintro ⟨mask',ok⟩
      have enc := mask_encoded hm h mask'
      exact ⟨_,_,(vw ⟨x,_,_,enc⟩).symm.trans ok,enc⟩
    · rintro ⟨z,u,vzu,enc⟩
      exact ⟨encoded_mask enc,(vw ⟨x,z,u,enc⟩).trans vzu⟩
  have e₂₅ := (b₃.ext.trans b₄.ext).trans b₅.ext
  have e₀₅ := e₂.trans e₂₅
  obtain ⟨g₆,b₆,a⟩ := collect (c:=2) false (term good)
    ((constants _ false).extend e₀₅) (2*m) (by
      intro j hj hs e
      have et := (b₂.ext.trans e₂₅).trans e
      obtain ⟨ts,bt,h⟩ := bin true ((th (2*j) (by dsimp [n]; omega)).extend et)
        ((odd j hj).extend (e₂₅.trans e))
      have chosen : Rep ts (IdX n) (fun x => if j=m then good x else true) := by
        by_cases eq : j=m
        · simp only [eq,if_true]; exact (hg.extend e).keep bt
        · simp only [if_neg eq]; exact (constants _ true).extend ((e₀₅.trans e).trans bt.ext)
      obtain ⟨ls,bl,w⟩ := bin true h chosen
      exact ⟨ls,bt.join bl (by decide) (by decide),w⟩)
  obtain ⟨gs,bs,o,ho,vo⟩ := bin false a
    ((th (4*m) (by dsimp [n]; omega)).extend ((b₂.ext.trans e₂₅).trans b₆.ext))
  have finalExt := (e₀₅.trans b₆.ext).trans bs.ext
  have hf : FanInTwo ⟨gs,o⟩ := by
    obtain ⟨extra,h,fe,_⟩ := finalExt; rw [h]
    apply fanInTwo_append _ fe
    simp [FanInTwo,initial]
  have nn : notCount ⟨gs,0⟩ ≤ r := by
    have a := b₁.neg; have b := b₂.neg; have c := b₃.neg; have d := b₄.neg
    have e := b₅.neg; have f := b₆.neg; have g := bs.neg
    have : notCount ⟨initial,0⟩ = 0 := by decide
    omega
  refine ⟨⟨gs,o⟩,hf,?_,?_, fun x => (vo x).trans (output_eq hm spec good crit x)⟩
  · have same : (gs.filter (fun g => decide (g.op.eval [true] = false))).length = notCount ⟨gs,0⟩ := by
      unfold notCount
      congr 1; apply List.filter_congr
      intro g hg
      have op := (hf g hg).1
      rcases g with ⟨op',ins⟩
      change op' = .and ∨ op' = .or ∨ op' = .not at op
      rcases op with rfl | rfl | rfl <;> simp [GateOp.eval]
    change 2 ^ (gs.filter _).length ≤ _
    rw [same]
    exact (Nat.pow_le_pow_right (by decide : 0<2) nn).trans (by omega)
  · have a := b₁.pos; have b := b₂.pos; have c := b₃.pos; have d := b₄.pos
    have e := b₅.pos; have f' := b₆.pos; have g := bs.pos
    have ini : nonNot initial = 2 := by decide
    have rr : r ≤ 4*m := (Nat.le_of_lt (Nat.lt_two_pow_self (n:=r))).trans rp
    have len := notCount_le_length gs 0
    have total : gs.length = nonNot gs + notCount ⟨gs,0⟩ := by unfold nonNot; omega
    change gs.length ≤ 2*gates.length + 4*(n+1)^2
    have sum : gs.length ≤ 2*gates.length + n^2 + 22*m + 4 := by omega
    apply sum.trans
    have lin : 22*m ≤ 8*n := by dsimp [n]; omega
    nlinarith only [lin,Nat.zero_le (n^2)]

end PEqualNP.Outside.L_lib_3439

theorem PEqualNP.Outside.L_lib_3439 : (∀ (m p : ℕ) (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : ℕ)
    (V : (Fin m → Bool) → (Fin m → Bool) → Bool) (f : (Fin (5 * m + p) → Bool) → Bool),
  1 ≤ m →
  PEqualNP.MetaComplexity.FanInTwo ⟨gates, out⟩ →
  (∀ z u : Fin m → Bool,
    PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out⟩ (List.ofFn z ++ List.ofFn u) = V z u) →
  (∀ x : Fin (5 * m + p) → Bool, f x = true ↔
    ((Finset.univ.filter (fun i => x i = true)).card = 2 * m ∧
      ∃ z u : Fin m → Bool, V z u = true ∧
        ∀ (i : Fin (5 * m + p)) (j : Fin m),
          ((i : ℕ) = j → x i = z j) ∧ ((i : ℕ) = m + j → x i = !z j) ∧
          ((i : ℕ) = 2 * m + j → x i = u j) ∧ ((i : ℕ) = 3 * m + j → x i = !u j)) ∨
    ((Finset.univ.filter (fun i => x i = true)).card ≠ 2 * m ∧
      (Finset.univ.filter (fun i => x i = true)).card ≤ 4 * m ∧
      (Finset.univ.filter (fun i => x i = true)).card % 2 = 0) ∨
    4 * m + 1 ≤ (Finset.univ.filter (fun i => x i = true)).card) →
  (∀ z : Fin m → Bool,
    (∃ y : Fin (4 * m) → Fin (5 * m + p) → Bool,
      (∀ (k l : Fin (4 * m)) (i : Fin (5 * m + p)), k ≤ l → y k i = true → y l i = true) ∧
      (∀ (k : Fin (4 * m)) (i : Fin (5 * m + p)), y k i = true →
        (∀ j : Fin m, (i : ℕ) = j → z j = true) ∧ (∀ j : Fin m, (i : ℕ) = m + j → z j = false) ∧
        (i : ℕ) < 5 * m) ∧
      ∀ k : Fin (4 * m), f (y k) = true ↔ (k : ℕ) % 2 = 0) ↔
    ∃ u : Fin m → Bool, V z u = true) ∧
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    2 ^ (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ 5 * m + p ∧
    C.gates.length ≤ 2 * gates.length + 4 * (5 * m + p + 1) ^ 2 ∧
    ∀ x : Fin (5 * m + p) → Bool, C.eval (List.ofFn x) = f x) := by
  intro m p gates out V f hm fan eval spec
  exact ⟨L_lib_3439.chain hm spec, L_lib_3439.circuit hm gates out fan eval spec⟩
