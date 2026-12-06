import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30657_aux
def base : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [4, 16], [5, 6], [6, 7], [7, 8], [8, 17], [9, 18], [19, 20], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5], [8, 9], [9, 10], [0, 10, 20], [0, 10]]
def n : ℕ := 21
def s : ℕ := 16
def t : ℕ := 19

theorem completionFalse {b : Bool} (h : b ≠ true) : b = false := by
  cases b with
  | false => rfl
  | true => exact (h rfl).elim


abbrev Cnf := List (List ℕ)

def litval (a : ℕ → Bool) (l : ℕ) : Bool := a (l / 2) != (l % 2 == 1)

def negLit (l : ℕ) : ℕ := if l % 2 = 0 then l + 1 else l - 1

theorem negates (a : ℕ → Bool) (l : ℕ) : litval a (negLit l) = !(litval a l) := by
  unfold negLit litval
  have hp := Nat.mod_lt l (by decide : 0 < 2)
  by_cases h : l % 2 = 0
  · have hd : (l+1)/2 = l/2 := by omega
    have hm : (l+1)%2 = 1 := by omega
    rw [ite_eq_left h, hd, hm, h]
    cases a (l/2) <;> rfl
  · have hd : (l-1)/2 = l/2 := by omega
    have hm : (l-1)%2 = 0 := by omega
    have hm' : l%2 = 1 := by omega
    rw [ite_eq_right h, hd, hm, hm']
    cases a (l/2) <;> rfl

def Sat (a : ℕ → Bool) (C : List ℕ) : Prop := ∃ p∈C, litval a p = true

def falseKnown (a : ℕ → Bool) (m : ℕ) : Prop :=
  ∀ p : ℕ, m.testBit p = true → litval a p = false

def mark (m p : ℕ) : ℕ := m ||| (1 <<< p)

theorem mark_spec (m p q : ℕ) : (mark m p).testBit q = true ↔ m.testBit q = true ∨ q = p := by
  have hs : (1 : ℕ) <<< p = 2 ^ p := by simp [Nat.shiftLeft_eq]
  simp only [mark, hs, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
  constructor <;> rintro (h | h)
  · exact Or.inl h
  · exact Or.inr h.symm
  · exact Or.inl h
  · exact Or.inr h.symm

theorem mark_known {a : ℕ → Bool} {m p : ℕ} (hm : falseKnown a m)
    (hp : litval a p = false) : falseKnown a (mark m p) := by
  intro q hq
  rcases (mark_spec m p q).mp hq with hh | rfl
  · exact hm q hh
  · exact hp

theorem start_false {a : ℕ → Bool} (C : List ℕ) (h : ¬ Sat a C) :
    falseKnown a (C.foldl mark 0) := by
  have start : falseKnown a 0 := by simp [falseKnown]
  suffices H : ∀ (L : List ℕ) (m : ℕ), falseKnown a m →
      (∀ p∈L, litval a p = false) → falseKnown a (L.foldl mark m) by
    apply H C 0 start
    intro p hp
    exact completionFalse (fun htrue => h ⟨p,hp,htrue⟩)
  intro L
  induction L with
  | nil => simp
  | cons p L ih =>
    intro m hm hL
    apply ih (mark m p) (mark_known hm (hL p (by simp)))
    exact fun u hu => hL u (List.mem_cons_of_mem _ hu)

abbrev Tape := ℕ → List ℕ

def clause (F : Tape) (i : ℕ) : List ℕ := F i

def steps (F : Tape) (cut : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], _ => false
  | [(i,_)], m => decide (i < cut) && (clause F i).all (m.testBit)
  | (i,p) :: t, m =>
    decide (i < cut) && (clause F i).all (fun l => (l == p) || m.testBit l) &&
      steps F cut t (mark m (negLit p))

theorem steps_sound (F : Tape) (cut : ℕ) (a : ℕ → Bool)
    (hF : ∀ i < cut, Sat a (clause F i)) (hints : List (ℕ × ℕ)) (m : ℕ)
    (hm : falseKnown a m) (h : steps F cut hints m = true) : False := by
  induction hints generalizing m with
  | nil => simp [steps] at h
  | cons e rest ih =>
    rcases e with ⟨i,p⟩
    cases rest with
    | nil =>
      simp only [steps, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨l,hl,ht⟩ := hF i h.1
      have hf := hm _ (List.all_eq_true.mp h.2 l hl)
      exact Bool.false_ne_true (hf.symm.trans ht)
    | cons e t =>
      simp only [steps, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨l,hl,ht⟩ := hF i h.1.1
      have ch := List.all_eq_true.mp h.1.2 l hl
      simp only [Bool.or_eq_true, beq_iff_eq] at ch
      rcases ch with rfl | hf
      · have hn : litval a (negLit l) = false := by rw [negates, ht]; rfl
        exact ih _ (mark_known hm hn) h.2
      · exact Bool.false_ne_true ((hm _ hf).symm.trans ht)

theorem rup (F : Tape) (a : ℕ → Bool) (cut : ℕ) (hints : List (ℕ × ℕ))
    (hF : ∀ i < cut, Sat a (clause F i)) (h : steps F cut hints ((clause F cut).foldl mark 0) = true) :
    Sat a (clause F cut) := by
  classical
  by_contra hn
  exact steps_sound F cut a hF hints _ (start_false _ hn) h


abbrev Extends (M : List (List ℕ)) :=
  ∀ v : ℕ, v < n → (∀ w ∈ base.getD v [], w ∈ M.getD v []) ∧
    (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card

abbrev Win (M : List (List ℕ)) :=
  ∃ p q : ℕ → ℕ, p 0 = s ∧ q 0 = t ∧
    (∀ i : ℕ, (p (i+1) ∈ M.getD (p i) [] ∧ q (i+1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)

def options (v : ℕ) : List ℕ :=
  (List.range n).filter (fun w => decide (w ≠ v ∧ w ∉ base.getD v []))

def deficient (v : ℕ) : Bool := decide (v < n ∧ (base.getD v []).toFinset.card < 3)

def assignment (pick : ℕ → ℕ) (x : ℕ) : Bool := pick (x / n) == x % n

def arcLit (v w : ℕ) : ℕ := 2 * (n * v + w)

theorem evalPos (pick : ℕ → ℕ) {v w : ℕ} (hw : w < n) :
    litval (assignment pick) (arcLit v w) = (pick v == w) := by
  have a : (n * v + w) / n = v := by unfold n at *; omega
  have b : (n * v + w) % n = w := by unfold n at *; omega
  unfold litval arcLit assignment
  have c : 2 * (n * v + w) / 2 = n * v + w := by omega
  have d : 2 * (n * v + w) % 2 = 0 := by omega
  simp [a, b, c, d]

theorem evalNeg (pick : ℕ → ℕ) {v w : ℕ} (hw : w < n) :
    litval (assignment pick) (arcLit v w + 1) = !(pick v == w) := by
  have e : negLit (arcLit v w) = arcLit v w + 1 := by
    have h : arcLit v w % 2 = 0 := by unfold arcLit; omega
    simp [negLit, h]
  rw [← e, negates, evalPos pick hw]

theorem optionBound {v w : ℕ} (hw : w ∈ options v) : w < n :=
  List.mem_range.mp (List.mem_filter.mp hw).1

theorem existsExtra (M : List (List ℕ)) (hM : Extends M) {v : ℕ}
    (h : deficient v = true) : ∃ w ∈ options v, w ∈ M.getD v [] := by
  classical
  obtain ⟨hv, low⟩ : v < n ∧ (base.getD v []).toFinset.card < 3 := of_decide_eq_true h
  have legal := hM v hv
  by_contra missing
  have inc : (M.getD v []).toFinset ⊆ (base.getD v []).toFinset := by
    intro w hw
    rw [List.mem_toFinset] at hw ⊢
    by_contra noBase
    obtain ⟨lt, neq⟩ := legal.2.1 w hw
    have allowed : w ∈ options v := List.mem_filter.mpr
      ⟨List.mem_range.mpr lt, decide_eq_true ⟨neq, noBase⟩⟩
    exact missing ⟨w, allowed, hw⟩
  have big := legal.2.2
  have le := Finset.card_le_card inc
  omega

def SoundPick (M : List (List ℕ)) (pick : ℕ → ℕ) : Prop :=
  ∀ v, deficient v = true → pick v ∈ options v ∧ pick v ∈ M.getD v []

theorem chooseExtra (M : List (List ℕ)) (hM : Extends M) :
    ∃ pick : ℕ → ℕ, SoundPick M pick := by
  classical
  have all (v : ℕ) : ∃ w, deficient v = true → w ∈ options v ∧ w ∈ M.getD v [] := by
    by_cases h : deficient v = true
    · obtain ⟨w, hw, hm⟩ := existsExtra M hM h
      exact ⟨w, fun _ => ⟨hw,hm⟩⟩
    · exact ⟨0, fun e => (h e).elim⟩
  exact ⟨fun v => Classical.choose (all v), fun v => Classical.choose_spec (all v)⟩

theorem chain (M : List (List ℕ)) (P : List ℕ) (a : ℕ) (ha : a ∈ P)
    (next : ∀ v ∈ P, ∃ w ∈ P, w ∈ M.getD v []) :
    ∃ p : ℕ → ℕ, p 0 = a ∧ (∀ i, p i ∈ P) ∧ (∀ i, p (i+1) ∈ M.getD (p i) []) := by
  let f (x : {v : ℕ // v ∈ P}) : {v : ℕ // v ∈ P} :=
    ⟨Classical.choose (next x.val x.prop), (Classical.choose_spec (next x.val x.prop)).1⟩
  let p : ℕ → {v : ℕ // v ∈ P} := fun i => Nat.rec ⟨a,ha⟩ (fun _ x => f x) i
  refine ⟨fun i => (p i).val, rfl, fun i => (p i).prop, ?_⟩
  intro i
  exact (Classical.choose_spec (next (p i).val (p i).prop)).2

def baseHits (c v : ℕ) : Bool :=
  (base.getD v []).any (fun w => c.testBit w == c.testBit v)

def colorOK (c : ℕ) : Bool :=
  (c.testBit s && !c.testBit t) &&
    (List.range n).all (fun v => baseHits c v || deficient v)

def blocker (c : ℕ) : List ℕ :=
  (List.range n).flatMap (fun v => if baseHits c v then [] else
    ((options v).filter (fun w => c.testBit w != c.testBit v)).map (arcLit v))

theorem covering (M : List (List ℕ)) (hM : Extends M) (pick : ℕ → ℕ) (selected : SoundPick M pick)
    {c : ℕ} (ok : colorOK c = true) (outside : ¬ Sat (assignment pick) (blocker c)) : Win M := by
  classical
  obtain ⟨starts, all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hS, hT⟩ := Bool.and_eq_true_iff.mp starts
  have step (v : ℕ) (hv : v < n) :
      ∃ w, w < n ∧ c.testBit w = c.testBit v ∧ w ∈ M.getD v [] := by
    by_cases baseYes : baseHits c v = true
    · obtain ⟨w, hw, hc⟩ := List.any_eq_true.mp baseYes
      have edge := (hM v hv).1 w hw
      exact ⟨w, ((hM v hv).2.1 w edge).1, beq_iff_eq.mp hc, edge⟩
    · have hb : baseHits c v = false := completionFalse baseYes
      have axes := List.all_eq_true.mp all v (List.mem_range.mpr hv)
      have hd : deficient v = true := by simpa only [hb, Bool.false_or] using axes
      obtain ⟨possible, edge⟩ := selected v hd
      have lt := optionBound possible
      refine ⟨pick v, lt, ?_, edge⟩
      by_contra different
      apply outside
      refine ⟨arcLit v (pick v), ?_, ?_⟩
      · unfold blocker
        apply List.mem_flatMap.mpr
        refine ⟨v, List.mem_range.mpr hv, ?_⟩
        simp only [hb, Bool.false_eq_true, ite_false]
        exact List.mem_map.mpr ⟨pick v,
          List.mem_filter.mpr ⟨possible, bne_iff_ne.mpr different⟩, rfl⟩
      · rw [evalPos pick lt]
        exact beq_iff_eq.mpr rfl
  let P := (List.range n).filter c.testBit
  let Q := (List.range n).filter (fun v => !c.testBit v)
  have sMem : s ∈ P := List.mem_filter.mpr ⟨List.mem_range.mpr (by decide), hS⟩
  have tMem : t ∈ Q := List.mem_filter.mpr ⟨List.mem_range.mpr (by decide), hT⟩
  obtain ⟨p, hP, pin, pe⟩ := chain M P s sMem (by
    intro v hv
    obtain ⟨hvn, color⟩ := List.mem_filter.mp hv
    obtain ⟨w, hw, eq, e⟩ := step v (List.mem_range.mp hvn)
    exact ⟨w, List.mem_filter.mpr ⟨List.mem_range.mpr hw, eq.trans color⟩, e⟩)
  obtain ⟨q, hQ, qin, qe⟩ := chain M Q t tMem (by
    intro v hv
    obtain ⟨hvn, color⟩ := List.mem_filter.mp hv
    obtain ⟨w, hw, eq, e⟩ := step v (List.mem_range.mp hvn)
    exact ⟨w, List.mem_filter.mpr ⟨List.mem_range.mpr hw, by rw [eq]; exact color⟩, e⟩)
  refine ⟨p,q,hP,hQ,fun i => ⟨pe i, qe i⟩, ?_⟩
  intro i j eq
  have h1 : c.testBit (p i) = true := (List.mem_filter.mp (pin i)).2
  have h2 : (!c.testBit (q j)) = true := (List.mem_filter.mp (qin j)).2
  rw [← eq, h1] at h2
  contradiction

abbrev Key := ℕ × ℕ × ℕ × ℕ

def keyEntry : Key → List ℕ
  | (0,v,_,_) => (options v).map (arcLit v)
  | (1,v,a,b) => [arcLit v a+1, arcLit v b+1]
  | (2,c,_,_) => blocker c
  | _ => []

def keyOK : Key → Bool
  | (0,v,_,_) => deficient v
  | (1,_,a,b) => decide (a < n ∧ b < n ∧ a ≠ b)
  | (2,c,_,_) => colorOK c
  | _ => false

theorem inputSound (M : List (List ℕ)) (hM : Extends M) (pick : ℕ → ℕ)
    (selected : SoundPick M pick) (noWin : ¬ Win M) (k : Key)
    (ok : keyOK k = true) : Sat (assignment pick) (keyEntry k) := by
  classical
  rcases k with ⟨tag,v,a,b⟩
  cases tag with
  | zero =>
    obtain ⟨p, _⟩ := selected v ok
    refine ⟨arcLit v (pick v), List.mem_map.mpr ⟨pick v,p,rfl⟩, ?_⟩
    rw [evalPos pick (optionBound p)]
    exact beq_iff_eq.mpr rfl
  | succ tag =>
    cases tag with
    | zero =>
      obtain ⟨ha,hb,diff⟩ : a < n ∧ b < n ∧ a ≠ b := of_decide_eq_true ok
      by_cases h : pick v = a
      · refine ⟨arcLit v b+1, by simp [keyEntry], ?_⟩
        rw [evalNeg pick hb, beq_eq_false_iff_ne.mpr (fun e => diff (h.symm.trans e))]
        rfl
      · refine ⟨arcLit v a+1, by simp [keyEntry], ?_⟩
        rw [evalNeg pick ha, beq_eq_false_iff_ne.mpr h]
        rfl
    | succ tag =>
      cases tag with
      | zero =>
        change Sat (assignment pick) (blocker v)
        by_contra hn
        exact noWin (covering M hM pick selected ok hn)
      | succ tag => simp [keyOK] at ok

def seedCheck (k : Key) (C : List ℕ) : Bool := keyOK k && decide (keyEntry k = C)

def replayCheck (F : Tape) (H : ℕ → List (ℕ × ℕ)) (j : ℕ) : Bool :=
  steps F j (H j) ((F j).foldl mark 0)

theorem replayChecked (M : List (List ℕ)) (hM : Extends M)
    (F : Tape) (K : ℕ → Key) (H : ℕ → List (ℕ × ℕ)) (initial root : ℕ)
    (inputs : ∀ j < initial, seedCheck (K j) (F j) = true)
    (derived : ∀ j, initial ≤ j → j ≤ root → replayCheck F H j = true)
    (last : F root = []) : Win M := by
  classical
  by_contra noWin
  obtain ⟨pick, selected⟩ := chooseExtra M hM
  have all (j : ℕ) (bound : j ≤ root) : Sat (assignment pick) (F j) := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases first : j < initial
      · obtain ⟨legal, same⟩ := Bool.and_eq_true_iff.mp (inputs j first)
        rw [← of_decide_eq_true same]
        exact inputSound M hM pick selected noWin _ legal
      · exact rup F (assignment pick) j (H j) (fun i hi => ih i hi (hi.le.trans bound))
          (derived j (Nat.le_of_not_lt first) bound)
  have h := all root le_rfl
  rw [last] at h
  simp [Sat] at h


def rowsAtPart0 : Array (List ℕ) := #[
  [127, 137],
  [127, 139],
  [127, 141],
  [127, 143],
  [127, 147],
  [127, 161],
  [127, 163],
  [131, 137],
  [131, 139],
  [131, 141],
  [131, 143],
  [131, 147],
  [131, 161],
  [131, 163],
  [137, 139],
  [137, 143],
  [137, 149],
  [137, 151],
  [137, 155],
  [137, 157]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [137, 163],
  [137, 167],
  [139, 141],
  [139, 145],
  [139, 149],
  [139, 157],
  [139, 161],
  [139, 167],
  [141, 143],
  [141, 149],
  [141, 151],
  [141, 155],
  [141, 157],
  [141, 163],
  [141, 167],
  [143, 145],
  [143, 149],
  [143, 157],
  [143, 161],
  [143, 167]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [145, 147],
  [145, 163],
  [147, 149],
  [147, 151],
  [147, 155],
  [147, 157],
  [147, 167],
  [149, 161],
  [149, 163],
  [151, 161],
  [155, 161],
  [157, 161],
  [157, 163],
  [161, 163],
  [161, 167],
  [163, 167],
  [169, 175],
  [169, 201],
  [171, 175],
  [171, 183]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [171, 185],
  [171, 187],
  [171, 189],
  [171, 191],
  [171, 195],
  [171, 201],
  [171, 203],
  [171, 205],
  [171, 209],
  [173, 201],
  [175, 183],
  [175, 185],
  [175, 187],
  [175, 189],
  [175, 191],
  [175, 193],
  [175, 195],
  [175, 197],
  [175, 201],
  [175, 203]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [175, 205],
  [175, 207],
  [175, 209],
  [183, 189],
  [183, 191],
  [183, 195],
  [183, 201],
  [185, 189],
  [185, 191],
  [185, 195],
  [185, 201],
  [187, 189],
  [187, 191],
  [187, 195],
  [187, 201],
  [189, 191],
  [189, 195],
  [189, 201],
  [189, 203],
  [189, 205]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [191, 195],
  [191, 201],
  [191, 203],
  [191, 205],
  [191, 209],
  [193, 201],
  [195, 197],
  [195, 201],
  [195, 203],
  [195, 205],
  [195, 209],
  [197, 201],
  [199, 201],
  [201, 203],
  [201, 205],
  [201, 207],
  [201, 209],
  [253, 255],
  [253, 259],
  [253, 263]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [253, 273],
  [253, 277],
  [253, 281],
  [253, 285],
  [253, 289],
  [255, 257],
  [255, 261],
  [255, 263],
  [255, 271],
  [255, 273],
  [255, 277],
  [255, 279],
  [255, 281],
  [255, 283],
  [255, 285],
  [255, 287],
  [255, 289],
  [255, 291],
  [255, 293],
  [257, 259]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [257, 263],
  [257, 273],
  [257, 277],
  [257, 281],
  [257, 285],
  [257, 289],
  [259, 261],
  [259, 263],
  [259, 271],
  [259, 273],
  [259, 277],
  [259, 281],
  [259, 283],
  [259, 285],
  [259, 287],
  [259, 289],
  [259, 291],
  [259, 293],
  [261, 263],
  [261, 273]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [261, 285],
  [263, 271],
  [263, 273],
  [263, 275],
  [263, 277],
  [263, 279],
  [263, 281],
  [263, 283],
  [263, 287],
  [263, 289],
  [263, 291],
  [263, 293],
  [271, 273],
  [271, 285],
  [273, 275],
  [273, 277],
  [273, 279],
  [273, 281],
  [273, 283],
  [273, 285]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [273, 287],
  [273, 289],
  [273, 291],
  [273, 293],
  [275, 277],
  [275, 281],
  [275, 285],
  [275, 289],
  [277, 279],
  [277, 285],
  [277, 287],
  [277, 289],
  [277, 293],
  [279, 281],
  [279, 285],
  [279, 289],
  [281, 285],
  [281, 287],
  [281, 293],
  [283, 285]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [285, 287],
  [285, 289],
  [285, 291],
  [285, 293],
  [287, 289],
  [289, 293],
  [337, 339],
  [337, 343],
  [337, 347],
  [337, 351],
  [337, 357],
  [337, 359],
  [337, 363],
  [337, 369],
  [337, 371],
  [337, 377],
  [339, 341],
  [339, 345],
  [339, 349],
  [339, 357]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [339, 359],
  [339, 361],
  [339, 365],
  [339, 367],
  [339, 371],
  [339, 375],
  [339, 377],
  [341, 343],
  [341, 347],
  [341, 351],
  [341, 357],
  [341, 369],
  [341, 371],
  [341, 377],
  [343, 345],
  [343, 349],
  [343, 359],
  [343, 361],
  [343, 363],
  [343, 365]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [343, 367],
  [343, 371],
  [343, 375],
  [345, 347],
  [345, 351],
  [345, 357],
  [345, 363],
  [345, 369],
  [345, 371],
  [345, 377],
  [347, 349],
  [347, 359],
  [347, 361],
  [347, 363],
  [347, 365],
  [347, 367],
  [347, 375],
  [349, 351],
  [349, 357],
  [349, 369]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [349, 371],
  [349, 377],
  [351, 359],
  [351, 361],
  [351, 363],
  [351, 365],
  [351, 367],
  [351, 375],
  [357, 359],
  [357, 361],
  [357, 365],
  [357, 367],
  [357, 375],
  [359, 365],
  [359, 369],
  [359, 371],
  [359, 377],
  [361, 369],
  [361, 371],
  [361, 377]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [363, 365],
  [363, 369],
  [363, 371],
  [365, 369],
  [365, 371],
  [365, 377],
  [367, 369],
  [367, 371],
  [367, 377],
  [369, 371],
  [369, 375],
  [371, 375],
  [375, 377],
  [379, 399],
  [379, 415],
  [381, 391],
  [381, 395],
  [381, 415],
  [383, 399],
  [383, 415]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [385, 395],
  [385, 415],
  [387, 399],
  [387, 415],
  [391, 399],
  [395, 399],
  [399, 401],
  [399, 403],
  [399, 405],
  [399, 409],
  [399, 415],
  [401, 415],
  [403, 415],
  [405, 415],
  [407, 415],
  [409, 415],
  [425, 427],
  [425, 431],
  [425, 435],
  [425, 439]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [425, 443],
  [425, 447],
  [425, 453],
  [425, 455],
  [425, 461],
  [427, 429],
  [427, 431],
  [427, 435],
  [427, 439],
  [427, 443],
  [427, 445],
  [427, 447],
  [427, 449],
  [427, 451],
  [427, 453],
  [427, 455],
  [427, 459],
  [427, 461],
  [429, 431],
  [429, 435]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [429, 439],
  [429, 443],
  [429, 447],
  [429, 453],
  [429, 455],
  [429, 461],
  [431, 435],
  [431, 439],
  [431, 443],
  [431, 445],
  [431, 447],
  [431, 449],
  [431, 451],
  [431, 455],
  [431, 459],
  [431, 461],
  [433, 435],
  [433, 439],
  [433, 455],
  [433, 461]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [435, 437],
  [435, 443],
  [435, 445],
  [435, 447],
  [435, 449],
  [435, 451],
  [435, 453],
  [435, 457],
  [435, 459],
  [435, 461],
  [437, 439],
  [437, 455],
  [437, 461],
  [439, 443],
  [439, 445],
  [439, 447],
  [439, 449],
  [439, 451],
  [439, 453],
  [439, 457]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [439, 459],
  [439, 461],
  [443, 445],
  [443, 449],
  [443, 451],
  [443, 453],
  [443, 455],
  [443, 459],
  [443, 461],
  [445, 447],
  [445, 453],
  [445, 455],
  [445, 461],
  [447, 449],
  [447, 451],
  [447, 453],
  [447, 455],
  [447, 461],
  [449, 453],
  [449, 455]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [449, 461],
  [451, 453],
  [451, 455],
  [451, 461],
  [453, 455],
  [453, 459],
  [453, 461],
  [455, 457],
  [455, 459],
  [455, 461],
  [459, 461],
  [589, 597],
  [589, 601],
  [589, 605],
  [589, 609],
  [589, 611],
  [589, 613],
  [589, 619],
  [589, 625],
  [597, 599]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [597, 603],
  [597, 607],
  [597, 611],
  [597, 615],
  [597, 621],
  [597, 623],
  [597, 629],
  [599, 601],
  [599, 605],
  [599, 609],
  [599, 611],
  [599, 613],
  [599, 615],
  [599, 619],
  [599, 625],
  [599, 627],
  [599, 629],
  [601, 603],
  [601, 607],
  [601, 611]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [601, 615],
  [601, 621],
  [601, 623],
  [601, 629],
  [603, 605],
  [603, 609],
  [603, 611],
  [603, 613],
  [603, 619],
  [603, 625],
  [605, 607],
  [605, 611],
  [605, 615],
  [605, 621],
  [605, 623],
  [605, 629],
  [607, 609],
  [607, 611],
  [607, 613],
  [607, 619]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [607, 625],
  [609, 611],
  [609, 615],
  [609, 621],
  [609, 623],
  [609, 629],
  [611, 613],
  [611, 615],
  [611, 619],
  [611, 621],
  [611, 625],
  [611, 629],
  [613, 615],
  [613, 621],
  [613, 623],
  [613, 629],
  [615, 619],
  [615, 621],
  [615, 625],
  [619, 621]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [619, 623],
  [619, 629],
  [621, 625],
  [621, 627],
  [623, 625],
  [625, 629],
  [757, 759],
  [757, 763],
  [757, 767],
  [757, 771],
  [757, 779],
  [757, 783],
  [757, 789],
  [757, 791],
  [757, 797],
  [759, 761],
  [759, 765],
  [759, 769],
  [759, 781],
  [759, 783]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [759, 787],
  [759, 795],
  [759, 797],
  [761, 763],
  [761, 767],
  [761, 771],
  [761, 779],
  [761, 783],
  [761, 789],
  [761, 791],
  [761, 797],
  [763, 765],
  [763, 769],
  [763, 781],
  [763, 783],
  [763, 787],
  [763, 795],
  [763, 797],
  [765, 767],
  [765, 771]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [765, 779],
  [765, 783],
  [765, 789],
  [765, 791],
  [765, 797],
  [767, 769],
  [767, 781],
  [767, 783],
  [767, 787],
  [767, 795],
  [767, 797],
  [769, 771],
  [769, 779],
  [769, 783],
  [769, 789],
  [769, 791],
  [769, 797],
  [771, 781],
  [771, 783],
  [771, 787]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [771, 795],
  [771, 797],
  [779, 781],
  [779, 785],
  [779, 787],
  [781, 783],
  [781, 789],
  [781, 791],
  [781, 797],
  [783, 785],
  [783, 787],
  [783, 789],
  [783, 791],
  [783, 797],
  [785, 797],
  [787, 789],
  [787, 791],
  [787, 797],
  [789, 795],
  [789, 797]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [791, 795],
  [791, 797],
  [795, 797],
  [170, 174, 184, 188, 190, 194, 200, 204],
  [254, 258, 262, 272, 276, 280, 284, 288],
  [758, 762, 766, 770, 778, 782, 788, 790, 796],
  [338, 342, 346, 350, 356, 358, 362, 368, 370, 376],
  [426, 430, 434, 438, 442, 444, 446, 452, 454, 460],
  [170, 174, 190, 194, 200, 252, 256, 260, 270, 272, 276, 280, 282, 286, 288, 290, 292],
  [254, 258, 262, 274, 278, 284, 336, 340, 344, 348, 356, 360, 364, 366, 370, 374, 376],
  [170, 174, 188, 190, 194, 200, 252, 256, 260, 270, 276, 280, 282, 286, 288, 290, 292],
  [126, 130, 136, 138, 140, 142, 144, 148, 150, 154, 156, 160, 162, 166],
  [426, 430, 434, 438, 444, 446, 452, 454, 460],
  [126, 130, 136, 138, 140, 142, 144, 148, 156, 160, 166],
  [126, 130, 136, 140, 144, 148, 156, 160, 166],
  [174, 184, 188, 200, 204, 424, 428, 434, 438, 442, 444, 446, 448, 450, 454, 458, 460],
  [174, 182, 186, 194, 200, 202, 378, 380, 382, 386, 394, 398, 400, 402, 406, 408, 414],
  [170, 174, 182, 184, 186, 188, 194, 200, 202, 204, 208],
  [170, 174, 182, 184, 186, 188, 196, 200, 202, 204, 208],
  [378, 382, 386, 390, 394, 398, 400, 406, 408, 414]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [258, 262, 278, 284, 286, 336, 338, 340, 344, 348, 356, 358, 360, 364, 366, 374, 376],
  [262, 284, 286, 336, 338, 340, 342, 344, 348, 356, 358, 360, 362, 364, 366, 374, 376],
  [338, 342, 346, 350, 356, 364, 368, 370, 376],
  [430, 434, 438, 444, 448, 452, 454, 460, 596, 600, 604, 608, 610, 614, 618, 624, 626],
  [588, 598, 602, 606, 610, 614, 620, 622, 628],
  [168, 170, 172, 174, 182, 184, 186, 188, 190, 192, 194, 196, 198, 202, 204, 206, 208],
  [182, 184, 188, 202, 204, 206, 424, 426, 428, 438, 442, 444, 446, 448, 450, 452, 460],
  [254, 258, 262, 272, 274, 278, 284, 288],
  [254, 258, 262, 272, 274, 278, 284, 286, 292, 336, 340, 344, 348, 360, 364, 366, 374],
  [168, 170, 182, 184, 186, 188, 192, 196, 202, 204, 206, 208, 596, 610, 614, 618, 620],
  [182, 184, 186, 200, 202, 204, 378, 380, 382, 384, 386, 398, 400, 402, 404, 406, 408],
  [200, 252, 254, 256, 258, 260, 270, 272, 274, 276, 278, 280, 282, 286, 288, 290, 292],
  [182, 184, 186, 188, 200, 202, 204, 208, 424, 426, 428, 442, 444, 446, 448, 450, 458],
  [398, 414, 424, 426, 428, 430, 432, 434, 436, 438, 442, 444, 446, 448, 450, 452, 454],
  [434, 438, 442, 446, 448, 454, 458, 460, 596, 598, 600, 604, 608, 612, 618, 620, 624],
  [426, 430, 434, 438, 442, 446, 452, 454, 460],
  [426, 430, 434, 438, 444, 448, 452, 454, 460],
  [254, 258, 262, 274, 280, 284, 286, 288, 756, 760, 764, 768, 780, 782, 786, 794, 796],
  [136, 138, 140, 142, 146, 160, 162, 424, 426, 438, 442, 444, 446, 448, 450, 458, 460],
  [438, 442, 444, 448, 454, 458, 596, 598, 600, 602, 604, 608, 614, 618, 620, 624, 628]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [378, 382, 386, 390, 394, 400, 402, 404, 408, 414, 758, 762, 766, 770, 784, 788, 790],
  [424, 426, 428, 430, 432, 436, 442, 444, 446, 448, 450, 452, 456, 460, 770, 790, 794],
  [126, 130, 138, 142, 148, 150, 154, 156, 162, 166, 758, 762, 766, 770, 782, 790, 794],
  [758, 762, 766, 770, 784, 788, 790, 796],
  [445],
  [184, 186, 190, 194, 200, 204, 188, 202, 208, 424, 426, 428, 442, 446, 448, 450, 458],
  [185, 190, 194, 200, 252, 256, 260, 270, 272, 276, 280, 282, 286, 288, 290, 292],
  [171, 184, 200, 202, 204, 208, 424, 426, 428, 442, 446, 448, 450, 458],
  [190, 194, 202, 204, 208, 424, 426, 428, 442, 446, 448, 450, 458, 200, 252, 256, 260, 270, 272, 276, 280, 282, 286, 288, 290, 292],
  [205, 252, 256, 260, 270, 272, 276, 280, 282, 286, 288, 290, 292],
  [191],
  [188, 184, 200, 170, 174, 204],
  [253],
  [257],
  [293],
  [255, 194, 200, 174, 272, 276, 280, 170, 288],
  [287, 254, 272, 276, 280, 284, 288],
  [259, 194, 200, 174, 272, 276, 280, 170, 286, 288],
  [194, 174, 272, 276, 280, 288, 284, 200, 170],
  [174, 200, 170, 272, 276, 280, 288, 284]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [451],
  [461, 426, 194, 202, 204, 208, 448, 200, 260, 270, 272, 276, 280, 282, 286, 288, 290],
  [429],
  [175, 424, 184, 200, 204, 426, 442, 448, 446, 458],
  [425],
  [447],
  [171, 458, 426, 448, 442],
  [615, 608, 438, 434, 454, 448, 442, 458, 460],
  [613],
  [589, 454, 434, 438, 448, 442, 458, 598, 460, 620],
  [605],
  [607, 454, 460, 448, 442, 458, 598, 438, 434, 620],
  [597],
  [339, 258, 274, 262, 284, 254, 278],
  [337],
  [287],
  [263],
  [201],
  [351, 342, 338, 284, 356, 358, 362, 376],
  [345, 342, 362, 356, 338, 358, 350, 370, 376]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [347, 344, 278, 338, 258, 358, 356, 284, 376],
  [342, 358, 278, 338, 258, 284, 356, 376, 362, 370],
  [358, 362, 278, 338, 258, 356, 376, 284, 370],
  [359],
  [369, 284, 342, 344, 356, 338, 364, 376],
  [284, 344, 342, 356, 376, 346, 364, 370, 338],
  [285],
  [371, 362, 342, 344, 356, 338, 364, 376],
  [362, 344, 342, 338, 356, 364, 376],
  [363, 364, 368, 356, 342, 338, 376],
  [364, 342, 356, 338, 376, 368],
  [342, 368, 356, 338, 376],
  [258, 362, 338, 356, 376, 370],
  [426, 460, 448, 204, 272, 276, 280, 288, 175, 442],
  [610, 614, 588, 606, 598, 620, 170, 186, 184, 192, 196, 202, 204, 206, 208, 182, 188, 168],
  [614, 588, 448, 458, 438, 454, 620, 442, 606, 598, 170, 186, 184, 192, 196, 202, 204, 206, 208, 182, 188, 168],
  [615, 438, 434, 454, 448, 442, 458, 460],
  [620, 610, 458, 438, 454, 614, 442, 170, 186, 184, 192, 196, 202, 204, 206, 208, 182, 188, 168, 448],
  [610, 460, 448, 434, 438, 452, 430, 454, 458, 442, 170, 186, 184, 192, 196, 202, 204, 206, 208, 182, 188, 168],
  [460, 442, 448, 170, 204, 182, 272, 276, 280, 288]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [461, 202, 260, 208, 290, 194, 270, 272, 276, 280, 282, 288],
  [448, 460, 170, 204, 182, 272, 276, 280, 288],
  [170, 182, 272, 276, 280, 288, 260, 290, 270, 282],
  [449],
  [611, 442, 454, 458, 438],
  [601],
  [598, 624, 620, 610, 628, 434, 438, 454, 460, 442, 458, 618, 614],
  [362, 376, 338, 356, 258],
  [376, 356, 338, 258],
  [254, 280, 288, 258, 780, 794, 756, 768, 764, 782, 786, 760, 796],
  [277],
  [272, 254, 288, 258],
  [765],
  [761],
  [788, 758, 770, 762, 766, 790, 796, 782],
  [789, 254, 288, 258],
  [763, 254, 288, 258],
  [787],
  [759, 254, 288, 258],
  [769]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [254, 288, 258, 756, 782, 794, 780, 796],
  [170, 288, 272, 280, 260, 290, 270, 282],
  [442, 458, 188, 184, 460, 174, 434, 204, 186, 194, 202, 208],
  [443, 184, 194, 272, 204, 280, 288],
  [459],
  [357, 274, 258, 254, 278, 272],
  [289],
  [255],
  [272],
  [757],
  [767],
  [781],
  [782, 796],
  [796],
  [624, 618, 434, 438, 452, 430, 454, 460, 620, 628, 442],
  [625],
  [455],
  [619],
  [439],
  [435]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [620, 430, 442, 452, 460],
  [430, 452, 460, 442],
  [399],
  [136, 138, 140, 142, 150, 160, 162, 426, 442, 460],
  [138, 162, 150, 142, 140, 160, 426, 442, 460],
  [139],
  [427],
  [460, 140, 160, 162, 142, 136, 146],
  [184, 204, 382, 378, 380, 384, 386, 400, 402, 404, 406, 408, 442],
  [185],
  [188, 174, 170],
  [415, 182, 202, 204, 186],
  [381, 406, 414, 378, 386, 400, 408, 382],
  [406, 404, 382, 378, 386, 400, 402, 408, 174, 442],
  [461, 414],
  [140, 136, 460, 162, 142, 160, 442],
  [141],
  [150, 162, 142, 442, 460],
  [162, 142, 460, 442],
  [142, 460, 442]
]

def rowsAtPart36 : Array (List ℕ) := #[
  [143],
  [442],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 360 then (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])))) else (if i < 260 then (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD [])) else (if i < 300 then (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD []) else (if i < 320 then rowsAtPart15[i-300]?.getD [] else (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD []))))) else (if i < 540 then (if i < 440 then (if i < 400 then (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD []) else (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD [])) else (if i < 480 then (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []) else (if i < 500 then rowsAtPart24[i-480]?.getD [] else (if i < 520 then rowsAtPart25[i-500]?.getD [] else rowsAtPart26[i-520]?.getD [])))) else (if i < 640 then (if i < 580 then (if i < 560 then rowsAtPart27[i-540]?.getD [] else rowsAtPart28[i-560]?.getD []) else (if i < 600 then rowsAtPart29[i-580]?.getD [] else (if i < 620 then rowsAtPart30[i-600]?.getD [] else rowsAtPart31[i-620]?.getD []))) else (if i < 680 then (if i < 660 then rowsAtPart32[i-640]?.getD [] else rowsAtPart33[i-660]?.getD []) else (if i < 700 then rowsAtPart34[i-680]?.getD [] else (if i < 720 then rowsAtPart35[i-700]?.getD [] else rowsAtPart36[i-720]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 3, 0, 5),
  (1, 3, 0, 6),
  (1, 3, 0, 7),
  (1, 3, 0, 8),
  (1, 3, 0, 10),
  (1, 3, 0, 17),
  (1, 3, 0, 18),
  (1, 3, 2, 5),
  (1, 3, 2, 6),
  (1, 3, 2, 7),
  (1, 3, 2, 8),
  (1, 3, 2, 10),
  (1, 3, 2, 17),
  (1, 3, 2, 18),
  (1, 3, 5, 6),
  (1, 3, 5, 8),
  (1, 3, 5, 11),
  (1, 3, 5, 12),
  (1, 3, 5, 14),
  (1, 3, 5, 15)
]

def keysAtPart1 : Array (Key) := #[
  (1, 3, 5, 18),
  (1, 3, 5, 20),
  (1, 3, 6, 7),
  (1, 3, 6, 9),
  (1, 3, 6, 11),
  (1, 3, 6, 15),
  (1, 3, 6, 17),
  (1, 3, 6, 20),
  (1, 3, 7, 8),
  (1, 3, 7, 11),
  (1, 3, 7, 12),
  (1, 3, 7, 14),
  (1, 3, 7, 15),
  (1, 3, 7, 18),
  (1, 3, 7, 20),
  (1, 3, 8, 9),
  (1, 3, 8, 11),
  (1, 3, 8, 15),
  (1, 3, 8, 17),
  (1, 3, 8, 20)
]

def keysAtPart2 : Array (Key) := #[
  (1, 3, 9, 10),
  (1, 3, 9, 18),
  (1, 3, 10, 11),
  (1, 3, 10, 12),
  (1, 3, 10, 14),
  (1, 3, 10, 15),
  (1, 3, 10, 20),
  (1, 3, 11, 17),
  (1, 3, 11, 18),
  (1, 3, 12, 17),
  (1, 3, 14, 17),
  (1, 3, 15, 17),
  (1, 3, 15, 18),
  (1, 3, 17, 18),
  (1, 3, 17, 20),
  (1, 3, 18, 20),
  (1, 4, 0, 3),
  (1, 4, 0, 16),
  (1, 4, 1, 3),
  (1, 4, 1, 7)
]

def keysAtPart3 : Array (Key) := #[
  (1, 4, 1, 8),
  (1, 4, 1, 9),
  (1, 4, 1, 10),
  (1, 4, 1, 11),
  (1, 4, 1, 13),
  (1, 4, 1, 16),
  (1, 4, 1, 17),
  (1, 4, 1, 18),
  (1, 4, 1, 20),
  (1, 4, 2, 16),
  (1, 4, 3, 7),
  (1, 4, 3, 8),
  (1, 4, 3, 9),
  (1, 4, 3, 10),
  (1, 4, 3, 11),
  (1, 4, 3, 12),
  (1, 4, 3, 13),
  (1, 4, 3, 14),
  (1, 4, 3, 16),
  (1, 4, 3, 17)
]

def keysAtPart4 : Array (Key) := #[
  (1, 4, 3, 18),
  (1, 4, 3, 19),
  (1, 4, 3, 20),
  (1, 4, 7, 10),
  (1, 4, 7, 11),
  (1, 4, 7, 13),
  (1, 4, 7, 16),
  (1, 4, 8, 10),
  (1, 4, 8, 11),
  (1, 4, 8, 13),
  (1, 4, 8, 16),
  (1, 4, 9, 10),
  (1, 4, 9, 11),
  (1, 4, 9, 13),
  (1, 4, 9, 16),
  (1, 4, 10, 11),
  (1, 4, 10, 13),
  (1, 4, 10, 16),
  (1, 4, 10, 17),
  (1, 4, 10, 18)
]

def keysAtPart5 : Array (Key) := #[
  (1, 4, 11, 13),
  (1, 4, 11, 16),
  (1, 4, 11, 17),
  (1, 4, 11, 18),
  (1, 4, 11, 20),
  (1, 4, 12, 16),
  (1, 4, 13, 14),
  (1, 4, 13, 16),
  (1, 4, 13, 17),
  (1, 4, 13, 18),
  (1, 4, 13, 20),
  (1, 4, 14, 16),
  (1, 4, 15, 16),
  (1, 4, 16, 17),
  (1, 4, 16, 18),
  (1, 4, 16, 19),
  (1, 4, 16, 20),
  (1, 6, 0, 1),
  (1, 6, 0, 3),
  (1, 6, 0, 5)
]

def keysAtPart6 : Array (Key) := #[
  (1, 6, 0, 10),
  (1, 6, 0, 12),
  (1, 6, 0, 14),
  (1, 6, 0, 16),
  (1, 6, 0, 18),
  (1, 6, 1, 2),
  (1, 6, 1, 4),
  (1, 6, 1, 5),
  (1, 6, 1, 9),
  (1, 6, 1, 10),
  (1, 6, 1, 12),
  (1, 6, 1, 13),
  (1, 6, 1, 14),
  (1, 6, 1, 15),
  (1, 6, 1, 16),
  (1, 6, 1, 17),
  (1, 6, 1, 18),
  (1, 6, 1, 19),
  (1, 6, 1, 20),
  (1, 6, 2, 3)
]

def keysAtPart7 : Array (Key) := #[
  (1, 6, 2, 5),
  (1, 6, 2, 10),
  (1, 6, 2, 12),
  (1, 6, 2, 14),
  (1, 6, 2, 16),
  (1, 6, 2, 18),
  (1, 6, 3, 4),
  (1, 6, 3, 5),
  (1, 6, 3, 9),
  (1, 6, 3, 10),
  (1, 6, 3, 12),
  (1, 6, 3, 14),
  (1, 6, 3, 15),
  (1, 6, 3, 16),
  (1, 6, 3, 17),
  (1, 6, 3, 18),
  (1, 6, 3, 19),
  (1, 6, 3, 20),
  (1, 6, 4, 5),
  (1, 6, 4, 10)
]

def keysAtPart8 : Array (Key) := #[
  (1, 6, 4, 16),
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 11),
  (1, 6, 5, 12),
  (1, 6, 5, 13),
  (1, 6, 5, 14),
  (1, 6, 5, 15),
  (1, 6, 5, 17),
  (1, 6, 5, 18),
  (1, 6, 5, 19),
  (1, 6, 5, 20),
  (1, 6, 9, 10),
  (1, 6, 9, 16),
  (1, 6, 10, 11),
  (1, 6, 10, 12),
  (1, 6, 10, 13),
  (1, 6, 10, 14),
  (1, 6, 10, 15),
  (1, 6, 10, 16)
]

def keysAtPart9 : Array (Key) := #[
  (1, 6, 10, 17),
  (1, 6, 10, 18),
  (1, 6, 10, 19),
  (1, 6, 10, 20),
  (1, 6, 11, 12),
  (1, 6, 11, 14),
  (1, 6, 11, 16),
  (1, 6, 11, 18),
  (1, 6, 12, 13),
  (1, 6, 12, 16),
  (1, 6, 12, 17),
  (1, 6, 12, 18),
  (1, 6, 12, 20),
  (1, 6, 13, 14),
  (1, 6, 13, 16),
  (1, 6, 13, 18),
  (1, 6, 14, 16),
  (1, 6, 14, 17),
  (1, 6, 14, 20),
  (1, 6, 15, 16)
]

def keysAtPart10 : Array (Key) := #[
  (1, 6, 16, 17),
  (1, 6, 16, 18),
  (1, 6, 16, 19),
  (1, 6, 16, 20),
  (1, 6, 17, 18),
  (1, 6, 18, 20),
  (1, 8, 0, 1),
  (1, 8, 0, 3),
  (1, 8, 0, 5),
  (1, 8, 0, 7),
  (1, 8, 0, 10),
  (1, 8, 0, 11),
  (1, 8, 0, 13),
  (1, 8, 0, 16),
  (1, 8, 0, 17),
  (1, 8, 0, 20),
  (1, 8, 1, 2),
  (1, 8, 1, 4),
  (1, 8, 1, 6),
  (1, 8, 1, 10)
]

def keysAtPart11 : Array (Key) := #[
  (1, 8, 1, 11),
  (1, 8, 1, 12),
  (1, 8, 1, 14),
  (1, 8, 1, 15),
  (1, 8, 1, 17),
  (1, 8, 1, 19),
  (1, 8, 1, 20),
  (1, 8, 2, 3),
  (1, 8, 2, 5),
  (1, 8, 2, 7),
  (1, 8, 2, 10),
  (1, 8, 2, 16),
  (1, 8, 2, 17),
  (1, 8, 2, 20),
  (1, 8, 3, 4),
  (1, 8, 3, 6),
  (1, 8, 3, 11),
  (1, 8, 3, 12),
  (1, 8, 3, 13),
  (1, 8, 3, 14)
]

def keysAtPart12 : Array (Key) := #[
  (1, 8, 3, 15),
  (1, 8, 3, 17),
  (1, 8, 3, 19),
  (1, 8, 4, 5),
  (1, 8, 4, 7),
  (1, 8, 4, 10),
  (1, 8, 4, 13),
  (1, 8, 4, 16),
  (1, 8, 4, 17),
  (1, 8, 4, 20),
  (1, 8, 5, 6),
  (1, 8, 5, 11),
  (1, 8, 5, 12),
  (1, 8, 5, 13),
  (1, 8, 5, 14),
  (1, 8, 5, 15),
  (1, 8, 5, 19),
  (1, 8, 6, 7),
  (1, 8, 6, 10),
  (1, 8, 6, 16)
]

def keysAtPart13 : Array (Key) := #[
  (1, 8, 6, 17),
  (1, 8, 6, 20),
  (1, 8, 7, 11),
  (1, 8, 7, 12),
  (1, 8, 7, 13),
  (1, 8, 7, 14),
  (1, 8, 7, 15),
  (1, 8, 7, 19),
  (1, 8, 10, 11),
  (1, 8, 10, 12),
  (1, 8, 10, 14),
  (1, 8, 10, 15),
  (1, 8, 10, 19),
  (1, 8, 11, 14),
  (1, 8, 11, 16),
  (1, 8, 11, 17),
  (1, 8, 11, 20),
  (1, 8, 12, 16),
  (1, 8, 12, 17),
  (1, 8, 12, 20)
]

def keysAtPart14 : Array (Key) := #[
  (1, 8, 13, 14),
  (1, 8, 13, 16),
  (1, 8, 13, 17),
  (1, 8, 14, 16),
  (1, 8, 14, 17),
  (1, 8, 14, 20),
  (1, 8, 15, 16),
  (1, 8, 15, 17),
  (1, 8, 15, 20),
  (1, 8, 16, 17),
  (1, 8, 16, 19),
  (1, 8, 17, 19),
  (1, 8, 19, 20),
  (1, 9, 0, 10),
  (1, 9, 0, 18),
  (1, 9, 1, 6),
  (1, 9, 1, 8),
  (1, 9, 1, 18),
  (1, 9, 2, 10),
  (1, 9, 2, 18)
]

def keysAtPart15 : Array (Key) := #[
  (1, 9, 3, 8),
  (1, 9, 3, 18),
  (1, 9, 4, 10),
  (1, 9, 4, 18),
  (1, 9, 6, 10),
  (1, 9, 8, 10),
  (1, 9, 10, 11),
  (1, 9, 10, 12),
  (1, 9, 10, 13),
  (1, 9, 10, 15),
  (1, 9, 10, 18),
  (1, 9, 11, 18),
  (1, 9, 12, 18),
  (1, 9, 13, 18),
  (1, 9, 14, 18),
  (1, 9, 15, 18),
  (1, 10, 2, 3),
  (1, 10, 2, 5),
  (1, 10, 2, 7),
  (1, 10, 2, 9)
]

def keysAtPart16 : Array (Key) := #[
  (1, 10, 2, 11),
  (1, 10, 2, 13),
  (1, 10, 2, 16),
  (1, 10, 2, 17),
  (1, 10, 2, 20),
  (1, 10, 3, 4),
  (1, 10, 3, 5),
  (1, 10, 3, 7),
  (1, 10, 3, 9),
  (1, 10, 3, 11),
  (1, 10, 3, 12),
  (1, 10, 3, 13),
  (1, 10, 3, 14),
  (1, 10, 3, 15),
  (1, 10, 3, 16),
  (1, 10, 3, 17),
  (1, 10, 3, 19),
  (1, 10, 3, 20),
  (1, 10, 4, 5),
  (1, 10, 4, 7)
]

def keysAtPart17 : Array (Key) := #[
  (1, 10, 4, 9),
  (1, 10, 4, 11),
  (1, 10, 4, 13),
  (1, 10, 4, 16),
  (1, 10, 4, 17),
  (1, 10, 4, 20),
  (1, 10, 5, 7),
  (1, 10, 5, 9),
  (1, 10, 5, 11),
  (1, 10, 5, 12),
  (1, 10, 5, 13),
  (1, 10, 5, 14),
  (1, 10, 5, 15),
  (1, 10, 5, 17),
  (1, 10, 5, 19),
  (1, 10, 5, 20),
  (1, 10, 6, 7),
  (1, 10, 6, 9),
  (1, 10, 6, 17),
  (1, 10, 6, 20)
]

def keysAtPart18 : Array (Key) := #[
  (1, 10, 7, 8),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 7, 13),
  (1, 10, 7, 14),
  (1, 10, 7, 15),
  (1, 10, 7, 16),
  (1, 10, 7, 18),
  (1, 10, 7, 19),
  (1, 10, 7, 20),
  (1, 10, 8, 9),
  (1, 10, 8, 17),
  (1, 10, 8, 20),
  (1, 10, 9, 11),
  (1, 10, 9, 12),
  (1, 10, 9, 13),
  (1, 10, 9, 14),
  (1, 10, 9, 15),
  (1, 10, 9, 16),
  (1, 10, 9, 18)
]

def keysAtPart19 : Array (Key) := #[
  (1, 10, 9, 19),
  (1, 10, 9, 20),
  (1, 10, 11, 12),
  (1, 10, 11, 14),
  (1, 10, 11, 15),
  (1, 10, 11, 16),
  (1, 10, 11, 17),
  (1, 10, 11, 19),
  (1, 10, 11, 20),
  (1, 10, 12, 13),
  (1, 10, 12, 16),
  (1, 10, 12, 17),
  (1, 10, 12, 20),
  (1, 10, 13, 14),
  (1, 10, 13, 15),
  (1, 10, 13, 16),
  (1, 10, 13, 17),
  (1, 10, 13, 20),
  (1, 10, 14, 16),
  (1, 10, 14, 17)
]

def keysAtPart20 : Array (Key) := #[
  (1, 10, 14, 20),
  (1, 10, 15, 16),
  (1, 10, 15, 17),
  (1, 10, 15, 20),
  (1, 10, 16, 17),
  (1, 10, 16, 19),
  (1, 10, 16, 20),
  (1, 10, 17, 18),
  (1, 10, 17, 19),
  (1, 10, 17, 20),
  (1, 10, 19, 20),
  (1, 14, 0, 4),
  (1, 14, 0, 6),
  (1, 14, 0, 8),
  (1, 14, 0, 10),
  (1, 14, 0, 11),
  (1, 14, 0, 12),
  (1, 14, 0, 15),
  (1, 14, 0, 18),
  (1, 14, 4, 5)
]

def keysAtPart21 : Array (Key) := #[
  (1, 14, 4, 7),
  (1, 14, 4, 9),
  (1, 14, 4, 11),
  (1, 14, 4, 13),
  (1, 14, 4, 16),
  (1, 14, 4, 17),
  (1, 14, 4, 20),
  (1, 14, 5, 6),
  (1, 14, 5, 8),
  (1, 14, 5, 10),
  (1, 14, 5, 11),
  (1, 14, 5, 12),
  (1, 14, 5, 13),
  (1, 14, 5, 15),
  (1, 14, 5, 18),
  (1, 14, 5, 19),
  (1, 14, 5, 20),
  (1, 14, 6, 7),
  (1, 14, 6, 9),
  (1, 14, 6, 11)
]

def keysAtPart22 : Array (Key) := #[
  (1, 14, 6, 13),
  (1, 14, 6, 16),
  (1, 14, 6, 17),
  (1, 14, 6, 20),
  (1, 14, 7, 8),
  (1, 14, 7, 10),
  (1, 14, 7, 11),
  (1, 14, 7, 12),
  (1, 14, 7, 15),
  (1, 14, 7, 18),
  (1, 14, 8, 9),
  (1, 14, 8, 11),
  (1, 14, 8, 13),
  (1, 14, 8, 16),
  (1, 14, 8, 17),
  (1, 14, 8, 20),
  (1, 14, 9, 10),
  (1, 14, 9, 11),
  (1, 14, 9, 12),
  (1, 14, 9, 15)
]

def keysAtPart23 : Array (Key) := #[
  (1, 14, 9, 18),
  (1, 14, 10, 11),
  (1, 14, 10, 13),
  (1, 14, 10, 16),
  (1, 14, 10, 17),
  (1, 14, 10, 20),
  (1, 14, 11, 12),
  (1, 14, 11, 13),
  (1, 14, 11, 15),
  (1, 14, 11, 16),
  (1, 14, 11, 18),
  (1, 14, 11, 20),
  (1, 14, 12, 13),
  (1, 14, 12, 16),
  (1, 14, 12, 17),
  (1, 14, 12, 20),
  (1, 14, 13, 15),
  (1, 14, 13, 16),
  (1, 14, 13, 18),
  (1, 14, 15, 16)
]

def keysAtPart24 : Array (Key) := #[
  (1, 14, 15, 17),
  (1, 14, 15, 20),
  (1, 14, 16, 18),
  (1, 14, 16, 19),
  (1, 14, 17, 18),
  (1, 14, 18, 20),
  (1, 18, 0, 1),
  (1, 18, 0, 3),
  (1, 18, 0, 5),
  (1, 18, 0, 7),
  (1, 18, 0, 11),
  (1, 18, 0, 13),
  (1, 18, 0, 16),
  (1, 18, 0, 17),
  (1, 18, 0, 20),
  (1, 18, 1, 2),
  (1, 18, 1, 4),
  (1, 18, 1, 6),
  (1, 18, 1, 12),
  (1, 18, 1, 13)
]

def keysAtPart25 : Array (Key) := #[
  (1, 18, 1, 15),
  (1, 18, 1, 19),
  (1, 18, 1, 20),
  (1, 18, 2, 3),
  (1, 18, 2, 5),
  (1, 18, 2, 7),
  (1, 18, 2, 11),
  (1, 18, 2, 13),
  (1, 18, 2, 16),
  (1, 18, 2, 17),
  (1, 18, 2, 20),
  (1, 18, 3, 4),
  (1, 18, 3, 6),
  (1, 18, 3, 12),
  (1, 18, 3, 13),
  (1, 18, 3, 15),
  (1, 18, 3, 19),
  (1, 18, 3, 20),
  (1, 18, 4, 5),
  (1, 18, 4, 7)
]

def keysAtPart26 : Array (Key) := #[
  (1, 18, 4, 11),
  (1, 18, 4, 13),
  (1, 18, 4, 16),
  (1, 18, 4, 17),
  (1, 18, 4, 20),
  (1, 18, 5, 6),
  (1, 18, 5, 12),
  (1, 18, 5, 13),
  (1, 18, 5, 15),
  (1, 18, 5, 19),
  (1, 18, 5, 20),
  (1, 18, 6, 7),
  (1, 18, 6, 11),
  (1, 18, 6, 13),
  (1, 18, 6, 16),
  (1, 18, 6, 17),
  (1, 18, 6, 20),
  (1, 18, 7, 12),
  (1, 18, 7, 13),
  (1, 18, 7, 15)
]

def keysAtPart27 : Array (Key) := #[
  (1, 18, 7, 19),
  (1, 18, 7, 20),
  (1, 18, 11, 12),
  (1, 18, 11, 14),
  (1, 18, 11, 15),
  (1, 18, 12, 13),
  (1, 18, 12, 16),
  (1, 18, 12, 17),
  (1, 18, 12, 20),
  (1, 18, 13, 14),
  (1, 18, 13, 15),
  (1, 18, 13, 16),
  (1, 18, 13, 17),
  (1, 18, 13, 20),
  (1, 18, 14, 20),
  (1, 18, 15, 16),
  (1, 18, 15, 17),
  (1, 18, 15, 20),
  (1, 18, 16, 19),
  (1, 18, 16, 20)
]

def keysAtPart28 : Array (Key) := #[
  (1, 18, 17, 19),
  (1, 18, 17, 20),
  (1, 18, 19, 20),
  (2, 339306, 0, 0),
  (2, 349610, 0, 0),
  (2, 1257130, 0, 0),
  (2, 1519274, 0, 0),
  (2, 1260203, 0, 0),
  (2, 75882, 0, 0),
  (2, 76202, 0, 0),
  (2, 76906, 0, 0),
  (2, 1563637, 0, 0),
  (2, 1258155, 0, 0),
  (2, 1281013, 0, 0),
  (2, 1280693, 0, 0),
  (2, 329064, 0, 0),
  (2, 205544, 0, 0),
  (2, 1517546, 0, 0),
  (2, 1525738, 0, 0),
  (2, 209578, 0, 0)
]

def keysAtPart29 : Array (Key) := #[
  (2, 205224, 0, 0),
  (2, 197024, 0, 0),
  (2, 1525418, 0, 0),
  (2, 1266339, 0, 0),
  (2, 1256109, 0, 0),
  (2, 65552, 0, 0),
  (2, 1178143, 0, 0),
  (2, 339370, 0, 0),
  (2, 1256874, 0, 0),
  (2, 108572, 0, 0),
  (2, 459744, 0, 0),
  (2, 65632, 0, 0),
  (2, 1509344, 0, 0),
  (2, 261119, 0, 0),
  (2, 365948, 0, 0),
  (2, 1256107, 0, 0),
  (2, 1266347, 0, 0),
  (2, 477610, 0, 0),
  (2, 460272, 0, 0),
  (2, 1418748, 0, 0)
]

def keysAtPart30 : Array (Key) := #[
  (2, 214698, 0, 0),
  (2, 1440127, 0, 0),
  (2, 1431893, 0, 0),
  (2, 1263274, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 300 then (if i < 140 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 100 then (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)) else (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)))) else (if i < 220 then (if i < 180 then (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0)) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0))) else (if i < 260 then (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0)) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0))))) else (if i < 460 then (if i < 380 then (if i < 340 then (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else keysAtPart16[i-320]?.getD (3,0,0,0)) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else keysAtPart18[i-360]?.getD (3,0,0,0))) else (if i < 420 then (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else keysAtPart20[i-400]?.getD (3,0,0,0)) else (if i < 440 then keysAtPart21[i-420]?.getD (3,0,0,0) else keysAtPart22[i-440]?.getD (3,0,0,0)))) else (if i < 540 then (if i < 500 then (if i < 480 then keysAtPart23[i-460]?.getD (3,0,0,0) else keysAtPart24[i-480]?.getD (3,0,0,0)) else (if i < 520 then keysAtPart25[i-500]?.getD (3,0,0,0) else keysAtPart26[i-520]?.getD (3,0,0,0))) else (if i < 580 then (if i < 560 then keysAtPart27[i-540]?.getD (3,0,0,0) else keysAtPart28[i-560]?.getD (3,0,0,0)) else (if i < 600 then keysAtPart29[i-580]?.getD (3,0,0,0) else keysAtPart30[i-600]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(330, 427), (349, 431), (362, 435), (374, 439), (382, 443), (389, 447), (390, 453), (391, 455), (392, 461), (595, 0)],
  [(604, 445), (592, 182), (59, 171), (70, 175), (563, 0)],
  [(60, 171), (71, 175), (568, 0)],
  [(604, 445), (59, 183), (61, 187), (62, 189), (592, 0)],
  [(604, 445), (606, 185), (607, 171), (568, 174), (70, 183), (72, 187), (73, 189), (592, 0)],
  [(67, 171), (80, 175), (103, 191), (109, 195), (114, 201), (568, 0)],
  [(63, 171), (74, 175), (84, 183), (88, 185), (92, 187), (95, 189), (100, 195), (101, 201), (102, 203), (103, 205), (104, 209), (577, 0)],
  [(610, 191), (563, 194), (85, 183), (93, 187), (106, 197), (108, 203), (110, 209), (578, 0)],
  [(117, 255), (118, 259), (119, 263), (120, 273), (121, 277), (122, 281), (123, 285), (124, 289), (564, 0)],
  [(125, 255), (139, 259), (140, 263), (141, 273), (142, 277), (143, 281), (144, 285), (145, 289), (564, 0)],
  [(138, 255), (157, 259), (171, 263), (183, 273), (192, 277), (198, 281), (203, 285), (205, 289), (564, 0)],
  [(610, 191), (612, 253), (613, 257), (614, 293), (126, 261), (128, 271), (133, 283), (135, 287), (137, 291), (568, 0)],
  [(154, 259), (168, 263), (564, 0)],
  [(610, 191), (612, 253), (613, 257), (614, 293), (146, 261), (148, 271), (152, 283), (156, 291), (568, 0)],
  [(610, 191), (612, 253), (613, 257), (614, 293), (615, 255), (616, 287), (617, 259), (564, 262), (158, 261), (161, 271), (167, 283), (170, 291), (568, 0)],
  [(618, 194), (89, 185), (96, 189), (109, 205), (611, 0)],
  [(604, 445), (333, 427), (352, 431), (365, 435), (377, 439), (384, 443), (394, 447), (401, 453), (402, 455), (403, 461), (567, 0)],
  [(610, 191), (612, 253), (613, 257), (614, 293), (620, 451), (324, 425), (345, 429), (388, 443), (397, 447), (410, 459), (608, 0)],
  [(604, 445), (325, 427), (338, 431), (339, 435), (340, 439), (341, 443), (342, 447), (343, 453), (344, 455), (345, 461), (567, 0)],
  [(604, 445), (620, 451), (622, 429), (70, 183), (72, 187), (73, 189), (79, 203), (82, 209), (592, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(604, 445), (316, 427), (317, 431), (318, 435), (319, 439), (320, 443), (321, 447), (322, 453), (323, 455), (324, 461), (567, 0)],
  [(604, 445), (331, 427), (350, 431), (363, 435), (375, 439), (393, 449), (395, 453), (396, 455), (397, 461), (596, 0)],
  [(604, 445), (620, 451), (622, 429), (624, 425), (625, 447), (59, 183), (60, 185), (61, 187), (62, 189), (65, 201), (66, 203), (67, 205), (68, 209), (592, 0)],
  [(625, 447), (423, 597), (432, 599), (440, 601), (452, 605), (472, 613), (476, 619), (477, 621), (478, 625), (594, 0)],
  [(416, 589), (431, 599), (447, 603), (458, 607), (466, 611), (472, 615), (473, 621), (474, 623), (475, 629), (584, 0)],
  [(625, 447), (628, 613), (411, 597), (412, 601), (413, 605), (414, 609), (417, 619), (418, 625), (594, 0)],
  [(413, 589), (428, 599), (444, 603), (450, 607), (451, 611), (452, 615), (453, 621), (454, 623), (455, 629), (584, 0)],
  [(625, 447), (628, 613), (630, 605), (421, 597), (438, 601), (456, 609), (459, 619), (460, 625), (594, 0)],
  [(411, 589), (419, 599), (420, 603), (421, 607), (422, 611), (423, 615), (424, 621), (425, 623), (426, 629), (584, 0)],
  [(206, 337), (216, 341), (217, 345), (218, 349), (219, 357), (221, 361), (222, 365), (223, 367), (224, 371), (225, 375), (226, 377), (569, 0)],
  [(206, 339), (207, 343), (208, 347), (209, 351), (210, 357), (211, 359), (212, 363), (213, 369), (214, 371), (215, 377), (566, 0)],
  [(135, 255), (154, 259), (168, 263), (180, 273), (190, 277), (197, 281), (200, 285), (204, 289), (564, 0)],
  [(610, 191), (612, 253), (613, 257), (614, 293), (635, 287), (127, 255), (147, 259), (158, 261), (161, 271), (162, 273), (163, 275), (164, 277), (165, 279), (166, 281), (167, 283), (169, 289), (170, 291), (591, 200), (609, 205), (57, 169), (65, 171), (69, 173), (78, 175), (86, 183), (90, 185), (94, 187), (97, 189), (105, 193), (107, 195), (111, 197), (112, 199), (113, 203), (115, 207), (116, 209), (585, 0)],
  [(610, 191), (57, 169), (65, 171), (69, 173), (78, 175), (86, 183), (90, 185), (94, 187), (97, 189), (105, 193), (107, 195), (111, 197), (112, 199), (113, 203), (114, 205), (115, 207), (116, 209), (585, 0)],
  [(634, 337), (635, 287), (636, 263), (229, 341), (244, 345), (257, 349), (263, 361), (265, 365), (266, 367), (267, 375), (581, 0)],
  [(243, 347), (247, 369), (566, 0)],
  [(634, 337), (635, 287), (636, 263), (228, 341), (250, 349), (252, 361), (254, 365), (255, 367), (256, 375), (580, 0)],
  [(634, 337), (635, 287), (636, 263), (638, 351), (639, 345), (640, 347), (566, 368), (231, 341), (259, 349), (277, 361), (283, 365), (286, 367), (290, 375), (580, 0)],
  [(634, 337), (635, 287), (636, 263), (641, 342), (227, 341), (234, 345), (235, 349), (237, 361), (239, 365), (240, 367), (242, 375), (580, 0)],
  [(220, 339), (236, 343), (251, 347), (262, 351), (268, 357), (273, 365), (274, 369), (275, 371), (276, 377), (582, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(634, 337), (635, 287), (636, 263), (643, 359), (231, 341), (259, 349), (277, 361), (281, 363), (286, 367), (290, 375), (581, 0)],
  [(643, 359), (644, 369), (582, 350), (264, 363), (638, 0)],
  [(612, 253), (613, 257), (614, 293), (635, 287), (637, 201), (134, 255), (153, 259), (160, 261), (173, 271), (179, 273), (186, 275), (189, 277), (194, 279), (196, 281), (199, 283), (201, 289), (202, 291), (591, 0)],
  [(634, 337), (635, 287), (636, 263), (643, 359), (646, 285), (232, 341), (260, 349), (278, 361), (287, 367), (291, 375), (581, 0)],
  [(634, 337), (635, 287), (636, 263), (643, 359), (646, 285), (647, 371), (645, 346), (228, 341), (250, 349), (252, 361), (255, 367), (256, 375), (581, 0)],
  [(646, 285), (246, 345), (253, 347), (282, 371), (645, 0)],
  [(643, 359), (646, 285), (649, 363), (638, 351), (648, 344), (248, 371), (639, 0)],
  [(643, 359), (650, 364), (254, 347), (265, 351), (280, 363), (284, 371), (566, 0)],
  [(636, 263), (643, 359), (646, 285), (642, 278), (131, 255), (176, 273), (188, 277), (193, 281), (195, 289), (564, 0)],
  [(604, 445), (620, 451), (622, 429), (624, 425), (625, 447), (637, 201), (70, 183), (71, 185), (73, 189), (79, 203), (81, 207), (623, 458), (380, 439), (405, 453), (586, 0)],
  [(632, 597), (589, 618), (448, 603), (480, 623), (481, 629), (584, 0)],
  [(604, 445), (630, 605), (632, 597), (654, 610), (439, 601), (446, 603), (461, 609), (468, 619), (470, 625), (471, 629), (599, 0)],
  [(462, 609), (627, 0)],
  [(632, 597), (589, 618), (417, 589), (433, 599), (459, 607), (654, 0)],
  [(604, 445), (630, 605), (632, 597), (656, 615), (657, 620), (441, 601), (463, 609), (479, 619), (482, 625), (483, 627), (583, 0)],
  [(637, 201), (646, 285), (619, 174), (56, 169), (71, 185), (72, 187), (73, 189), (75, 193), (77, 197), (79, 203), (81, 207), (82, 209), (653, 426), (326, 431), (327, 435), (328, 439), (334, 453), (335, 455), (336, 459), (656, 615), (658, 610), (415, 589), (430, 599), (457, 607), (469, 621), (655, 0)],
  [(612, 253), (613, 257), (614, 293), (635, 287), (637, 201), (337, 427), (400, 449), (609, 205), (621, 0)],
  [(604, 445), (625, 447), (659, 442), (329, 427), (348, 431), (361, 435), (373, 439), (385, 453), (386, 455), (572, 0)],
  [(604, 445), (612, 253), (613, 257), (614, 293), (625, 447), (635, 287), (637, 201), (646, 285), (609, 205), (619, 174), (76, 195), (79, 203), (82, 209), (660, 461), (661, 448), (332, 427), (351, 431), (364, 435), (376, 439), (383, 443), (398, 453), (399, 455), (567, 0)],
  [(604, 445), (625, 447), (332, 427), (351, 431), (364, 435), (376, 439), (383, 443), (398, 453), (399, 455), (400, 461), (567, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(604, 445), (630, 605), (632, 597), (663, 449), (430, 599), (439, 601), (446, 603), (461, 609), (467, 615), (468, 619), (469, 621), (470, 625), (471, 629), (599, 0)],
  [(412, 589), (427, 599), (437, 603), (438, 607), (439, 611), (440, 615), (441, 621), (442, 623), (443, 629), (584, 0)],
  [(625, 447), (628, 613), (630, 605), (632, 597), (663, 449), (665, 601), (629, 589), (631, 607), (594, 608), (445, 603), (464, 623), (584, 0)],
  [(652, 370), (241, 343), (289, 369), (651, 0)],
  [(667, 362), (238, 343), (281, 369), (651, 0)],
  [(635, 287), (636, 263), (646, 285), (597, 274), (174, 273), (184, 277), (564, 0)],
  [(636, 263), (646, 285), (130, 255), (150, 259), (175, 273), (184, 275), (188, 279), (191, 289), (587, 0)],
  [(636, 263), (646, 285), (670, 277), (564, 280), (185, 275), (193, 279), (587, 0)],
  [(496, 759), (511, 763), (518, 767), (519, 771), (520, 779), (521, 783), (522, 789), (523, 791), (524, 797), (565, 0)],
  [(495, 759), (503, 763), (504, 767), (505, 771), (506, 779), (507, 783), (508, 789), (509, 791), (510, 797), (565, 0)],
  [(603, 784), (565, 778), (543, 0)],
  [(672, 765), (673, 761), (492, 757), (534, 769), (546, 781), (551, 783), (555, 787), (558, 795), (559, 797), (671, 272), (669, 280), (177, 0)],
  [(672, 765), (673, 761), (487, 757), (512, 769), (513, 781), (514, 783), (515, 787), (516, 795), (517, 797), (671, 272), (669, 280), (177, 0)],
  [(500, 759), (515, 763), (528, 767), (539, 771), (544, 779), (550, 783), (555, 789), (556, 791), (557, 797), (565, 0)],
  [(672, 765), (673, 761), (677, 787), (486, 757), (497, 769), (498, 781), (499, 783), (501, 795), (502, 797), (671, 272), (669, 280), (177, 0)],
  [(497, 759), (512, 763), (525, 767), (531, 771), (532, 779), (533, 783), (534, 789), (535, 791), (536, 797), (565, 0)],
  [(672, 765), (673, 761), (677, 787), (679, 769), (671, 272), (669, 280), (177, 0)],
  [(637, 201), (646, 285), (670, 277), (619, 174), (662, 182), (70, 0)],
  [(604, 445), (610, 191), (620, 451), (622, 429), (624, 425), (625, 447), (637, 201), (663, 449), (605, 426), (328, 439), (335, 455), (575, 0)],
  [(604, 445), (625, 447), (329, 427), (348, 431), (361, 435), (373, 439), (385, 453), (386, 455), (388, 461), (572, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(604, 445), (625, 447), (336, 427), (354, 431), (368, 435), (380, 439), (387, 443), (405, 453), (408, 455), (410, 461), (567, 0)],
  [(614, 293), (634, 337), (635, 287), (636, 263), (646, 285), (230, 341), (245, 345), (258, 349), (269, 361), (270, 365), (271, 367), (272, 375), (588, 0)],
  [(614, 293), (634, 337), (635, 287), (636, 263), (646, 285), (136, 255), (155, 259), (181, 273), (187, 275), (195, 279), (633, 339), (685, 357), (668, 376), (233, 341), (249, 345), (261, 349), (279, 361), (285, 365), (288, 367), (292, 375), (588, 0)],
  [(604, 445), (612, 253), (613, 257), (614, 293), (620, 451), (622, 429), (624, 425), (625, 447), (635, 287), (637, 201), (663, 449), (670, 277), (684, 459), (686, 289), (126, 261), (128, 271), (129, 273), (132, 281), (133, 283), (137, 291), (609, 205), (681, 170), (58, 175), (59, 183), (60, 185), (61, 187), (62, 189), (64, 195), (66, 203), (68, 209), (683, 443), (660, 461), (592, 426), (682, 434), (327, 0)],
  [(604, 445), (612, 253), (613, 257), (614, 293), (620, 451), (622, 429), (624, 425), (625, 447), (635, 287), (637, 201), (663, 449), (670, 277), (684, 459), (686, 289), (687, 255), (671, 258), (146, 261), (148, 271), (151, 281), (152, 283), (156, 291), (609, 205), (681, 170), (58, 175), (59, 183), (60, 185), (61, 187), (62, 189), (64, 195), (66, 203), (68, 209), (683, 443), (660, 461), (592, 426), (682, 434), (327, 0)],
  [(486, 759), (487, 763), (488, 767), (489, 771), (490, 779), (491, 783), (492, 789), (493, 791), (494, 797), (565, 0)],
  [(686, 289), (687, 255), (688, 272), (689, 757), (526, 781), (527, 783), (529, 795), (530, 797), (149, 259), (680, 0)],
  [(690, 767), (498, 759), (513, 763), (537, 771), (542, 779), (545, 783), (546, 789), (547, 791), (548, 797), (565, 0)],
  [(686, 289), (687, 255), (688, 272), (689, 757), (690, 767), (691, 781), (149, 259), (675, 789), (676, 763), (678, 759), (680, 794), (540, 771), (560, 791), (674, 0)],
  [(690, 767), (692, 782), (499, 759), (514, 763), (538, 771), (549, 785), (551, 789), (552, 791), (603, 0)],
  [(604, 445), (630, 605), (632, 597), (663, 449), (665, 601), (684, 459), (656, 615), (664, 611), (666, 598), (429, 609), (435, 627), (583, 0)],
  [(418, 589), (434, 599), (449, 603), (460, 607), (470, 611), (478, 615), (482, 621), (484, 623), (485, 629), (584, 0)],
  [(604, 445), (620, 451), (622, 429), (624, 425), (625, 447), (663, 449), (693, 796), (335, 427), (353, 431), (358, 433), (371, 437), (386, 443), (404, 453), (407, 457), (409, 461), (541, 771), (561, 791), (562, 795), (601, 0)],
  [(417, 589), (433, 599), (448, 603), (459, 607), (468, 611), (476, 615), (479, 621), (480, 623), (481, 629), (584, 0)],
  [(604, 445), (620, 451), (622, 429), (624, 425), (625, 447), (663, 449), (693, 796), (328, 427), (347, 431), (357, 433), (370, 437), (373, 443), (378, 453), (379, 457), (381, 461), (541, 771), (561, 791), (562, 795), (601, 0)],
  [(604, 445), (620, 451), (622, 429), (624, 425), (625, 447), (663, 449), (693, 796), (327, 427), (346, 431), (356, 433), (360, 437), (361, 443), (366, 453), (367, 457), (369, 461), (541, 771), (561, 791), (562, 795), (601, 0)],
  [(625, 447), (628, 613), (630, 605), (632, 597), (663, 449), (665, 601), (684, 459), (695, 625), (696, 455), (697, 619), (698, 439), (699, 435), (694, 628), (436, 599), (465, 609), (594, 0)],
  [(604, 445), (630, 605), (632, 597), (663, 449), (665, 601), (684, 459), (695, 625), (696, 455), (697, 619), (698, 439), (699, 435), (700, 620), (664, 611), (656, 615), (463, 609), (483, 627), (583, 0)],
  [(690, 767), (693, 796), (293, 379), (298, 383), (302, 387), (304, 391), (305, 395), (306, 401), (307, 403), (308, 405), (309, 409), (310, 415), (502, 759), (517, 763), (541, 771), (554, 785), (559, 789), (561, 791), (600, 0)],
  [(604, 445), (620, 451), (624, 425), (625, 447), (663, 449), (684, 459), (698, 439), (598, 146), (4, 127), (11, 131), (40, 145), (42, 149), (44, 155), (45, 157), (46, 167), (571, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(690, 767), (693, 796), (703, 136), (502, 759), (517, 763), (541, 771), (553, 783), (561, 791), (562, 795), (0, 127), (7, 131), (16, 149), (18, 155), (19, 157), (21, 167), (602, 0)],
  [(1, 127), (8, 131), (14, 137), (22, 141), (23, 145), (24, 149), (25, 157), (26, 161), (27, 167), (574, 0)],
  [(326, 431), (329, 443), (334, 453), (337, 461), (701, 0)],
  [(604, 445), (620, 451), (624, 425), (625, 447), (663, 449), (684, 459), (696, 455), (698, 439), (699, 435), (705, 139), (706, 427), (598, 442), (348, 431), (385, 453), (572, 0)],
  [(624, 425), (625, 447), (637, 201), (663, 449), (684, 459), (702, 399), (706, 427), (623, 175), (626, 171), (611, 188), (83, 183), (91, 187), (98, 203), (590, 0)],
  [(610, 191), (612, 253), (613, 257), (614, 293), (635, 287), (637, 201), (670, 277), (686, 289), (688, 272), (60, 171), (71, 175), (87, 189), (89, 195), (159, 261), (172, 271), (177, 281), (178, 283), (182, 291), (570, 0)],
  [(610, 191), (612, 253), (613, 257), (614, 293), (635, 287), (637, 201), (670, 277), (686, 289), (688, 272), (709, 185), (159, 261), (172, 271), (177, 281), (178, 283), (182, 291), (611, 204), (570, 194), (109, 0)],
  [(637, 201), (702, 399), (709, 185), (294, 379), (297, 381), (299, 383), (301, 385), (303, 387), (311, 401), (312, 403), (313, 405), (314, 407), (315, 409), (590, 0)],
  [(702, 399), (295, 391), (296, 395), (579, 0)],
  [(637, 201), (663, 449), (684, 459), (702, 399), (706, 427), (709, 185), (626, 171), (710, 188), (83, 183), (91, 187), (96, 195), (98, 203), (99, 205), (711, 415), (712, 381), (576, 394), (590, 384), (300, 0)],
  [(604, 445), (620, 451), (622, 429), (624, 425), (625, 447), (663, 449), (696, 455), (698, 439), (699, 435), (702, 399), (706, 427), (355, 431), (359, 433), (372, 437), (388, 443), (406, 453), (593, 0)],
  [(705, 139), (706, 427), (707, 146), (703, 150), (43, 0)],
  [(690, 767), (693, 796), (705, 139), (2, 127), (9, 131), (28, 143), (29, 149), (30, 151), (31, 155), (32, 157), (33, 163), (34, 167), (502, 759), (517, 763), (541, 771), (553, 783), (561, 791), (562, 795), (602, 0)],
  [(690, 767), (693, 796), (705, 139), (706, 427), (716, 141), (502, 759), (517, 763), (541, 771), (553, 783), (561, 791), (562, 795), (704, 160), (5, 127), (12, 131), (47, 149), (50, 155), (51, 157), (54, 167), (602, 0)],
  [(716, 141), (717, 150), (17, 137), (49, 161), (715, 0)],
  [(705, 139), (716, 141), (718, 162), (6, 127), (13, 131), (20, 137), (41, 145), (48, 149), (52, 157), (53, 161), (55, 167), (573, 0)],
  [(716, 141), (3, 127), (10, 131), (15, 137), (35, 145), (36, 149), (37, 157), (38, 161), (39, 167), (574, 0)],
  [(709, 185), (720, 143), (719, 460), (714, 414), (294, 379), (297, 381), (299, 383), (301, 385), (303, 387), (311, 401), (312, 403), (313, 405), (314, 407), (315, 409), (708, 204), (713, 174), (80, 0)],
  [(604, 445), (625, 447), (696, 455), (698, 439), (699, 435), (706, 427), (721, 442), (348, 431), (385, 453), (388, 461), (572, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 664 then (if i < 624 then hintsAtPart0[i-604]?.getD [] else (if i < 644 then hintsAtPart1[i-624]?.getD [] else hintsAtPart2[i-644]?.getD [])) else (if i < 684 then hintsAtPart3[i-664]?.getD [] else (if i < 704 then hintsAtPart4[i-684]?.getD [] else hintsAtPart5[i-704]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (604+i)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk0 : (List.range' 0 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk16 : (List.range' 16 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk32 : (List.range' 32 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk48 : (List.range' 48 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk64 : (List.range' 64 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk80 : (List.range' 80 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk96 : (List.range' 96 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk112 : (List.range' 112 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk128 : (List.range' 128 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk144 : (List.range' 144 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk160 : (List.range' 160 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk176 : (List.range' 176 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk192 : (List.range' 192 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk208 : (List.range' 208 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk224 : (List.range' 224 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk240 : (List.range' 240 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk256 : (List.range' 256 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk272 : (List.range' 272 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk288 : (List.range' 288 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk304 : (List.range' 304 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk320 : (List.range' 320 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk336 : (List.range' 336 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk352 : (List.range' 352 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk368 : (List.range' 368 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk384 : (List.range' 384 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk400 : (List.range' 400 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk416 : (List.range' 416 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk432 : (List.range' 432 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk448 : (List.range' 448 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk464 : (List.range' 464 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk480 : (List.range' 480 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk496 : (List.range' 496 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk512 : (List.range' 512 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk528 : (List.range' 528 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk544 : (List.range' 544 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk560 : (List.range' 560 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk576 : (List.range' 576 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk592 : (List.range' 592 12).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 604) : testSeed i = true := by
  have partition : List.range 604 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 16) ++ (List.range' 576 16) ++ (List.range' 592 12) := by decide +kernel
  have all : (List.range 604).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528, allSeedsChunk544, allSeedsChunk560, allSeedsChunk576, allSeedsChunk592]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk0 : (List.range' 0 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk12 : (List.range' 12 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk24 : (List.range' 24 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk36 : (List.range' 36 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk48 : (List.range' 48 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk60 : (List.range' 60 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk72 : (List.range' 72 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk84 : (List.range' 84 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk96 : (List.range' 96 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk108 : (List.range' 108 11).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 119) : testRup i = true := by
  have partition : List.range 119 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 11) := by decide +kernel
  have all : (List.range 119).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 604 722 allSeeds
  · intro j lo hi
    have check := allRup (j-604) (by omega)
    have e : 604+(j-604) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30657_aux

theorem PEqualNP.Outside.L_lib_30657 :
    let N : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [4, 16], [5, 6], [6, 7], [7, 8], [8, 17], [9, 18], [19, 20], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5], [8, 9], [9, 10], [0, 10, 20], [0, 10]]
    ∀ M : List (List ℕ), M.length = 21 →
      (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 16 ∧ q 0 = 19 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30657_aux.verified M hM
