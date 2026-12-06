import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30695_aux
def base : List (List ℕ) := [[1, 9], [2, 11], [3, 13], [4, 15], [5, 6], [6, 17], [7, 18], [8, 19], [0, 1], [1, 10], [1, 2], [2, 12], [2, 3], [3, 14], [3, 4], [4, 16], [4, 5], [6, 7], [7, 8], [8, 20], [0, 8]]
def n : ℕ := 21
def s : ℕ := 1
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
  [85, 87],
  [85, 93],
  [85, 97],
  [85, 101],
  [85, 107],
  [85, 109],
  [85, 113],
  [85, 121],
  [87, 93],
  [87, 95],
  [87, 97],
  [87, 99],
  [87, 101],
  [87, 103],
  [87, 105],
  [87, 109],
  [87, 113],
  [87, 115],
  [87, 117],
  [87, 119]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [87, 121],
  [87, 123],
  [87, 125],
  [93, 95],
  [93, 99],
  [93, 103],
  [93, 105],
  [93, 109],
  [93, 115],
  [93, 117],
  [93, 119],
  [93, 123],
  [93, 125],
  [95, 97],
  [95, 101],
  [95, 107],
  [95, 109],
  [95, 113],
  [95, 121],
  [97, 99]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [97, 103],
  [97, 105],
  [97, 107],
  [97, 109],
  [97, 115],
  [97, 117],
  [97, 119],
  [97, 123],
  [97, 125],
  [99, 101],
  [99, 107],
  [99, 109],
  [99, 113],
  [99, 121],
  [101, 103],
  [101, 105],
  [101, 107],
  [101, 109],
  [101, 115],
  [101, 117]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [101, 119],
  [101, 123],
  [101, 125],
  [103, 107],
  [103, 109],
  [103, 113],
  [103, 121],
  [105, 107],
  [105, 109],
  [105, 113],
  [105, 121],
  [107, 115],
  [107, 117],
  [107, 119],
  [107, 121],
  [107, 123],
  [107, 125],
  [109, 113],
  [109, 115],
  [109, 117]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [109, 119],
  [109, 121],
  [109, 123],
  [109, 125],
  [113, 115],
  [113, 117],
  [113, 119],
  [113, 123],
  [113, 125],
  [115, 121],
  [117, 121],
  [119, 121],
  [121, 123],
  [121, 125],
  [169, 171],
  [169, 175],
  [169, 183],
  [169, 185],
  [169, 191],
  [169, 193]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [169, 199],
  [169, 201],
  [169, 205],
  [171, 173],
  [171, 183],
  [171, 187],
  [171, 189],
  [171, 193],
  [171, 197],
  [171, 203],
  [171, 205],
  [171, 207],
  [171, 209],
  [173, 175],
  [173, 185],
  [173, 191],
  [173, 193],
  [173, 199],
  [173, 201],
  [173, 205]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [175, 183],
  [175, 187],
  [175, 189],
  [175, 193],
  [175, 195],
  [175, 197],
  [175, 203],
  [175, 205],
  [175, 207],
  [175, 209],
  [183, 185],
  [183, 191],
  [183, 193],
  [183, 197],
  [183, 199],
  [183, 201],
  [183, 205],
  [183, 209],
  [185, 187],
  [185, 189]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [185, 193],
  [185, 197],
  [185, 203],
  [185, 205],
  [185, 207],
  [185, 209],
  [187, 191],
  [187, 193],
  [187, 199],
  [187, 201],
  [187, 205],
  [189, 191],
  [189, 193],
  [189, 199],
  [189, 201],
  [189, 205],
  [191, 193],
  [191, 195],
  [191, 197],
  [191, 203]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [191, 205],
  [191, 207],
  [191, 209],
  [193, 195],
  [193, 197],
  [193, 199],
  [193, 201],
  [193, 203],
  [193, 205],
  [193, 207],
  [193, 209],
  [195, 199],
  [197, 199],
  [197, 201],
  [197, 205],
  [199, 203],
  [199, 205],
  [199, 207],
  [199, 209],
  [201, 203]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [201, 205],
  [201, 207],
  [201, 209],
  [203, 205],
  [205, 207],
  [205, 209],
  [253, 255],
  [253, 259],
  [253, 263],
  [253, 269],
  [253, 275],
  [253, 277],
  [253, 283],
  [253, 285],
  [253, 287],
  [255, 257],
  [255, 261],
  [255, 269],
  [255, 271],
  [255, 273]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [255, 279],
  [255, 281],
  [255, 287],
  [255, 291],
  [255, 293],
  [257, 259],
  [257, 263],
  [257, 269],
  [257, 275],
  [257, 277],
  [257, 283],
  [257, 285],
  [257, 287],
  [259, 261],
  [259, 271],
  [259, 273],
  [259, 279],
  [259, 281],
  [259, 291],
  [259, 293]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [261, 263],
  [261, 269],
  [261, 275],
  [261, 277],
  [261, 283],
  [261, 285],
  [261, 287],
  [263, 271],
  [263, 273],
  [263, 279],
  [263, 281],
  [263, 291],
  [263, 293],
  [269, 271],
  [269, 273],
  [269, 277],
  [269, 279],
  [269, 281],
  [269, 291],
  [269, 293]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [271, 275],
  [271, 277],
  [271, 283],
  [271, 285],
  [271, 287],
  [273, 275],
  [273, 277],
  [273, 283],
  [273, 285],
  [273, 287],
  [275, 279],
  [275, 281],
  [275, 291],
  [275, 293],
  [277, 279],
  [277, 281],
  [277, 287],
  [277, 291],
  [277, 293],
  [279, 283]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [279, 285],
  [279, 287],
  [281, 283],
  [281, 285],
  [281, 287],
  [283, 291],
  [283, 293],
  [285, 291],
  [285, 293],
  [287, 291],
  [287, 293],
  [427, 433],
  [427, 437],
  [427, 457],
  [429, 433],
  [429, 437],
  [429, 443],
  [429, 445],
  [429, 447],
  [429, 449]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [429, 457],
  [431, 437],
  [431, 457],
  [433, 437],
  [433, 443],
  [433, 445],
  [433, 447],
  [433, 449],
  [433, 451],
  [433, 453],
  [433, 457],
  [437, 443],
  [437, 445],
  [437, 447],
  [437, 449],
  [437, 451],
  [437, 453],
  [437, 455],
  [437, 457],
  [443, 447]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [443, 449],
  [443, 457],
  [445, 447],
  [445, 449],
  [445, 457],
  [447, 449],
  [447, 457],
  [449, 457],
  [451, 457],
  [453, 457],
  [455, 457],
  [547, 549],
  [547, 555],
  [547, 559],
  [547, 563],
  [547, 569],
  [547, 571],
  [547, 583],
  [549, 555],
  [549, 557]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [549, 559],
  [549, 561],
  [549, 565],
  [549, 567],
  [549, 571],
  [549, 577],
  [549, 579],
  [549, 581],
  [549, 583],
  [549, 585],
  [549, 587],
  [555, 557],
  [555, 561],
  [555, 563],
  [555, 565],
  [555, 567],
  [555, 569],
  [555, 571],
  [555, 577],
  [555, 579]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [555, 581],
  [555, 585],
  [555, 587],
  [557, 559],
  [557, 563],
  [557, 569],
  [557, 571],
  [557, 583],
  [559, 561],
  [559, 563],
  [559, 565],
  [559, 567],
  [559, 569],
  [559, 571],
  [559, 577],
  [559, 579],
  [559, 581],
  [559, 585],
  [559, 587],
  [561, 563]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [561, 569],
  [561, 571],
  [561, 583],
  [563, 565],
  [563, 567],
  [563, 571],
  [563, 577],
  [563, 579],
  [563, 581],
  [563, 583],
  [563, 585],
  [563, 587],
  [565, 569],
  [565, 571],
  [565, 583],
  [567, 569],
  [567, 571],
  [567, 583],
  [569, 571],
  [569, 577]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [569, 579],
  [569, 581],
  [569, 583],
  [569, 585],
  [569, 587],
  [571, 577],
  [571, 579],
  [571, 581],
  [571, 583],
  [571, 585],
  [571, 587],
  [577, 583],
  [579, 583],
  [581, 583],
  [583, 585],
  [583, 587],
  [589, 591],
  [589, 601],
  [589, 605],
  [589, 611]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [589, 613],
  [589, 625],
  [591, 599],
  [591, 603],
  [591, 607],
  [591, 609],
  [591, 619],
  [591, 621],
  [591, 623],
  [591, 627],
  [591, 629],
  [599, 601],
  [599, 605],
  [599, 611],
  [599, 613],
  [599, 625],
  [601, 603],
  [601, 605],
  [601, 607],
  [601, 609]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [601, 613],
  [601, 619],
  [601, 621],
  [601, 623],
  [601, 627],
  [601, 629],
  [603, 605],
  [603, 611],
  [603, 613],
  [603, 625],
  [605, 607],
  [605, 609],
  [605, 611],
  [605, 613],
  [605, 619],
  [605, 621],
  [605, 623],
  [605, 627],
  [605, 629],
  [607, 611]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [607, 613],
  [607, 625],
  [609, 611],
  [609, 613],
  [609, 625],
  [611, 619],
  [611, 621],
  [611, 623],
  [611, 627],
  [611, 629],
  [613, 619],
  [613, 621],
  [613, 623],
  [613, 627],
  [613, 629],
  [619, 625],
  [621, 625],
  [623, 625],
  [625, 627],
  [625, 629]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [757, 759],
  [757, 763],
  [757, 767],
  [757, 779],
  [757, 781],
  [757, 787],
  [757, 789],
  [757, 791],
  [759, 775],
  [759, 777],
  [759, 795],
  [759, 797],
  [763, 775],
  [763, 777],
  [763, 795],
  [763, 797],
  [767, 775],
  [767, 777],
  [767, 795],
  [767, 797]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [775, 779],
  [775, 781],
  [775, 787],
  [775, 789],
  [775, 791],
  [777, 779],
  [777, 781],
  [777, 787],
  [777, 789],
  [777, 791],
  [779, 795],
  [779, 797],
  [781, 795],
  [781, 797],
  [787, 795],
  [787, 797],
  [789, 795],
  [789, 797],
  [791, 795],
  [791, 797]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [758, 762, 766, 778, 780, 786, 788, 790],
  [254, 258, 262, 268, 274, 276, 282, 284, 286],
  [170, 174, 182, 184, 190, 192, 198, 200, 202, 204],
  [86, 92, 96, 100, 106, 108, 112, 120],
  [590, 598, 600, 602, 604, 610, 612, 618, 620, 622, 624],
  [432, 436, 442, 446, 448, 456, 588, 598, 602, 606, 608, 612, 618, 620, 622, 626, 628],
  [168, 174, 182, 184, 186, 188, 198, 200, 202, 204, 206, 208, 428, 442, 444, 446, 448],
  [590, 600, 604, 610, 612, 624],
  [436, 442, 446, 546, 554, 556, 558, 560, 564, 566, 570, 576, 578, 580, 582, 584, 586],
  [168, 172, 182, 184, 186, 188, 194, 196, 200, 202, 204, 206, 208, 590, 610, 612, 618],
  [170, 174, 184, 190, 192, 198, 200, 204],
  [170, 174, 190, 192, 198, 200, 252, 256, 260, 268, 270, 272, 278, 280, 286, 290, 292],
  [442, 444, 446, 546, 554, 556, 558, 560, 562, 564, 566, 576, 578, 580, 582, 584, 586],
  [84, 94, 98, 102, 104, 108, 114, 116, 118, 122, 124, 428, 432, 436, 442, 448, 456],
  [428, 432, 436, 446, 448, 456],
  [548, 554, 558, 562, 568, 570, 582],
  [86, 92, 100, 106, 108, 112, 114, 116, 168, 172, 182, 186, 188, 202, 204, 206, 208],
  [86, 92, 106, 108, 112, 114, 116, 168, 172, 182, 184, 186, 188, 202, 204, 206, 208],
  [168, 172, 182, 184, 186, 188, 194, 200, 202, 204, 206, 208, 548, 554, 568, 570, 576],
  [170, 174, 184, 190, 192, 198, 200, 202, 252, 256, 260, 270, 272, 278, 280, 290, 292]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [428, 432, 436, 442, 446, 456, 546, 556, 560, 564, 566, 570, 576, 578, 580, 584, 586],
  [252, 270, 272, 290, 292, 426, 428, 430, 432, 436, 442, 444, 446, 448, 450, 452, 454],
  [432, 436, 442, 444, 446, 448, 456, 588, 598, 602, 606, 608, 618, 620, 622, 626, 628],
  [84, 92, 94, 96, 98, 100, 102, 104, 112, 114, 116, 118, 120, 122, 124, 442, 444],
  [426, 428, 430, 432, 442, 444, 446, 448, 450, 452, 454, 456, 756, 774, 776, 794, 796],
  [168, 182, 186, 188, 202, 204, 206, 208, 426, 428, 436, 442, 444, 446, 448, 450, 452],
  [443],
  [549, 554, 446, 556, 558, 560, 564, 566, 570, 576, 436],
  [255, 272, 290, 292, 428, 432, 436, 446, 448],
  [275, 290, 292, 428, 432, 436, 446, 448],
  [271],
  [432, 428, 292, 252, 272, 290, 436, 446, 448],
  [115, 120, 100, 106, 92, 108, 96],
  [193, 172, 200, 186, 184, 182, 168, 208, 548, 554, 568, 570, 576],
  [191, 204, 200, 186, 184, 202, 182, 172, 168, 208, 548, 554, 568, 570, 576],
  [187],
  [113, 116, 114, 98, 94, 118, 428, 432, 436, 448, 456],
  [105, 108, 112, 116, 114, 86, 168, 172, 182, 184, 188, 202, 204, 206, 208],
  [93, 104, 114, 98, 94, 432, 108, 118, 428, 116, 436, 448, 456],
  [108, 116, 114, 98, 94, 118, 428, 432, 436, 448, 456, 86, 168, 172, 182, 184, 188, 202, 204, 206, 208]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [116, 118, 94, 114, 98, 444, 428, 432, 436, 448, 456, 86, 168, 172, 182, 184, 188, 202, 204, 206, 208],
  [117],
  [103],
  [189],
  [207],
  [106, 86, 108, 112, 172, 92, 184, 182, 168, 204, 202, 208],
  [86, 168, 108, 172, 182, 184, 202, 204, 208, 112, 92],
  [87],
  [100, 96, 112, 108, 92, 120],
  [203],
  [209],
  [109, 456, 444, 436, 448, 432, 168, 172, 182, 184, 204, 428],
  [119, 182, 184, 204, 168, 172],
  [113, 456, 428, 432, 436, 448],
  [193, 444, 448, 184, 204, 428, 200, 198, 174],
  [444, 428, 448, 184, 204, 200, 198, 174, 190],
  [428, 448, 184, 204, 200, 198, 174, 190],
  [601, 598, 436, 432, 448, 446, 602, 456, 612, 620, 622, 626],
  [599],
  [591, 456, 436, 432, 448, 446, 612]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [611, 622, 436, 432, 448, 446, 618, 602, 612, 620, 456, 626],
  [589],
  [625, 622, 432, 448, 446, 456, 602, 612, 618, 620, 436, 626],
  [622, 626, 432, 448, 446, 456, 602, 612, 618, 620, 436, 600, 610],
  [623],
  [169],
  [193, 618, 184, 590, 200, 204, 196, 612, 610],
  [195, 192, 184, 190, 204, 200, 170],
  [175, 194, 184, 590, 200, 204, 610, 196, 612, 618],
  [618, 200, 184, 590, 610, 204, 196, 612, 190, 170],
  [619],
  [197],
  [590, 610, 184, 200, 204, 612, 170],
  [571, 444, 446],
  [555, 446, 436, 456, 432, 428],
  [569, 560, 436, 456, 432, 428, 570, 564, 566, 556, 576, 446],
  [561, 193, 184, 554, 182, 200, 570, 576],
  [569, 456, 436, 432, 428, 446],
  [172, 182, 204, 200, 170, 568, 576, 548, 570, 554, 184],
  [182, 548, 570, 554, 184, 576, 204, 200, 436, 446, 170, 568]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [183],
  [612, 448, 432, 446, 436, 456, 184, 200, 204, 170],
  [433, 446, 184, 200, 198, 204, 444, 174],
  [447, 198, 204, 200, 184, 174, 190],
  [613, 446, 436, 448, 432, 456, 444],
  [436, 432, 448, 446, 456, 170, 184, 200, 204],
  [85],
  [777],
  [759, 428, 456, 448, 432, 446],
  [775],
  [779, 428, 456, 448, 432, 446],
  [757],
  [603],
  [605, 436, 446, 448, 432, 456, 444],
  [429, 612, 456, 448, 432, 446, 600, 610],
  [795],
  [437],
  [601, 432, 448, 456, 446],
  [432, 448, 446, 456],
  [291]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [287, 184, 174, 200, 170, 190, 198, 192],
  [277, 432, 446, 428, 448],
  [273, 428, 446, 448, 432],
  [292, 286, 446, 432, 428, 448],
  [457],
  [293],
  [259, 184, 174, 200, 170, 190, 198, 192],
  [263, 184, 174, 200, 170, 190, 198, 192],
  [433, 446, 200, 198, 184, 204, 174],
  [576, 446, 554, 570, 184, 193, 200, 204, 568],
  [193],
  [577],
  [569, 446],
  [173],
  [433, 204],
  [549, 446],
  [563, 446, 432],
  [583, 446, 432],
  [432, 570, 446],
  [261, 205]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [257, 205],
  [255, 190, 174, 198, 200, 170],
  [281],
  [93, 428, 432, 448],
  [125],
  [101, 448, 432],
  [114, 118, 112, 92, 100, 444, 108, 204],
  [115],
  [275, 184, 200, 174, 198, 170, 190],
  [253],
  [446, 432],
  [204, 108, 100, 428],
  [119],
  [121, 428, 432, 448],
  [108, 428, 432, 448, 112, 92],
  [447, 112, 92],
  [109],
  [277, 198, 200, 170, 190, 174],
  [279],
  [205]
]

def rowsAtPart32 : Array (List ℕ) := #[
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 320 then (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD []))) else (if i < 240 then (if i < 200 then (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD []) else (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD [])) else (if i < 280 then (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD []) else (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD [])))) else (if i < 480 then (if i < 400 then (if i < 360 then (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD []) else (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD [])) else (if i < 440 then (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD []) else (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []))) else (if i < 560 then (if i < 520 then (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD []) else (if i < 540 then rowsAtPart26[i-520]?.getD [] else rowsAtPart27[i-540]?.getD [])) else (if i < 600 then (if i < 580 then rowsAtPart28[i-560]?.getD [] else rowsAtPart29[i-580]?.getD []) else (if i < 620 then rowsAtPart30[i-600]?.getD [] else (if i < 640 then rowsAtPart31[i-620]?.getD [] else rowsAtPart32[i-640]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 2, 0, 1),
  (1, 2, 0, 4),
  (1, 2, 0, 6),
  (1, 2, 0, 8),
  (1, 2, 0, 11),
  (1, 2, 0, 12),
  (1, 2, 0, 14),
  (1, 2, 0, 18),
  (1, 2, 1, 4),
  (1, 2, 1, 5),
  (1, 2, 1, 6),
  (1, 2, 1, 7),
  (1, 2, 1, 8),
  (1, 2, 1, 9),
  (1, 2, 1, 10),
  (1, 2, 1, 12),
  (1, 2, 1, 14),
  (1, 2, 1, 15),
  (1, 2, 1, 16),
  (1, 2, 1, 17)
]

def keysAtPart1 : Array (Key) := #[
  (1, 2, 1, 18),
  (1, 2, 1, 19),
  (1, 2, 1, 20),
  (1, 2, 4, 5),
  (1, 2, 4, 7),
  (1, 2, 4, 9),
  (1, 2, 4, 10),
  (1, 2, 4, 12),
  (1, 2, 4, 15),
  (1, 2, 4, 16),
  (1, 2, 4, 17),
  (1, 2, 4, 19),
  (1, 2, 4, 20),
  (1, 2, 5, 6),
  (1, 2, 5, 8),
  (1, 2, 5, 11),
  (1, 2, 5, 12),
  (1, 2, 5, 14),
  (1, 2, 5, 18),
  (1, 2, 6, 7)
]

def keysAtPart2 : Array (Key) := #[
  (1, 2, 6, 9),
  (1, 2, 6, 10),
  (1, 2, 6, 11),
  (1, 2, 6, 12),
  (1, 2, 6, 15),
  (1, 2, 6, 16),
  (1, 2, 6, 17),
  (1, 2, 6, 19),
  (1, 2, 6, 20),
  (1, 2, 7, 8),
  (1, 2, 7, 11),
  (1, 2, 7, 12),
  (1, 2, 7, 14),
  (1, 2, 7, 18),
  (1, 2, 8, 9),
  (1, 2, 8, 10),
  (1, 2, 8, 11),
  (1, 2, 8, 12),
  (1, 2, 8, 15),
  (1, 2, 8, 16)
]

def keysAtPart3 : Array (Key) := #[
  (1, 2, 8, 17),
  (1, 2, 8, 19),
  (1, 2, 8, 20),
  (1, 2, 9, 11),
  (1, 2, 9, 12),
  (1, 2, 9, 14),
  (1, 2, 9, 18),
  (1, 2, 10, 11),
  (1, 2, 10, 12),
  (1, 2, 10, 14),
  (1, 2, 10, 18),
  (1, 2, 11, 15),
  (1, 2, 11, 16),
  (1, 2, 11, 17),
  (1, 2, 11, 18),
  (1, 2, 11, 19),
  (1, 2, 11, 20),
  (1, 2, 12, 14),
  (1, 2, 12, 15),
  (1, 2, 12, 16)
]

def keysAtPart4 : Array (Key) := #[
  (1, 2, 12, 17),
  (1, 2, 12, 18),
  (1, 2, 12, 19),
  (1, 2, 12, 20),
  (1, 2, 14, 15),
  (1, 2, 14, 16),
  (1, 2, 14, 17),
  (1, 2, 14, 19),
  (1, 2, 14, 20),
  (1, 2, 15, 18),
  (1, 2, 16, 18),
  (1, 2, 17, 18),
  (1, 2, 18, 19),
  (1, 2, 18, 20),
  (1, 4, 0, 1),
  (1, 4, 0, 3),
  (1, 4, 0, 7),
  (1, 4, 0, 8),
  (1, 4, 0, 11),
  (1, 4, 0, 12)
]

def keysAtPart5 : Array (Key) := #[
  (1, 4, 0, 15),
  (1, 4, 0, 16),
  (1, 4, 0, 18),
  (1, 4, 1, 2),
  (1, 4, 1, 7),
  (1, 4, 1, 9),
  (1, 4, 1, 10),
  (1, 4, 1, 12),
  (1, 4, 1, 14),
  (1, 4, 1, 17),
  (1, 4, 1, 18),
  (1, 4, 1, 19),
  (1, 4, 1, 20),
  (1, 4, 2, 3),
  (1, 4, 2, 8),
  (1, 4, 2, 11),
  (1, 4, 2, 12),
  (1, 4, 2, 15),
  (1, 4, 2, 16),
  (1, 4, 2, 18)
]

def keysAtPart6 : Array (Key) := #[
  (1, 4, 3, 7),
  (1, 4, 3, 9),
  (1, 4, 3, 10),
  (1, 4, 3, 12),
  (1, 4, 3, 13),
  (1, 4, 3, 14),
  (1, 4, 3, 17),
  (1, 4, 3, 18),
  (1, 4, 3, 19),
  (1, 4, 3, 20),
  (1, 4, 7, 8),
  (1, 4, 7, 11),
  (1, 4, 7, 12),
  (1, 4, 7, 14),
  (1, 4, 7, 15),
  (1, 4, 7, 16),
  (1, 4, 7, 18),
  (1, 4, 7, 20),
  (1, 4, 8, 9),
  (1, 4, 8, 10)
]

def keysAtPart7 : Array (Key) := #[
  (1, 4, 8, 12),
  (1, 4, 8, 14),
  (1, 4, 8, 17),
  (1, 4, 8, 18),
  (1, 4, 8, 19),
  (1, 4, 8, 20),
  (1, 4, 9, 11),
  (1, 4, 9, 12),
  (1, 4, 9, 15),
  (1, 4, 9, 16),
  (1, 4, 9, 18),
  (1, 4, 10, 11),
  (1, 4, 10, 12),
  (1, 4, 10, 15),
  (1, 4, 10, 16),
  (1, 4, 10, 18),
  (1, 4, 11, 12),
  (1, 4, 11, 13),
  (1, 4, 11, 14),
  (1, 4, 11, 17)
]

def keysAtPart8 : Array (Key) := #[
  (1, 4, 11, 18),
  (1, 4, 11, 19),
  (1, 4, 11, 20),
  (1, 4, 12, 13),
  (1, 4, 12, 14),
  (1, 4, 12, 15),
  (1, 4, 12, 16),
  (1, 4, 12, 17),
  (1, 4, 12, 18),
  (1, 4, 12, 19),
  (1, 4, 12, 20),
  (1, 4, 13, 15),
  (1, 4, 14, 15),
  (1, 4, 14, 16),
  (1, 4, 14, 18),
  (1, 4, 15, 17),
  (1, 4, 15, 18),
  (1, 4, 15, 19),
  (1, 4, 15, 20),
  (1, 4, 16, 17)
]

def keysAtPart9 : Array (Key) := #[
  (1, 4, 16, 18),
  (1, 4, 16, 19),
  (1, 4, 16, 20),
  (1, 4, 17, 18),
  (1, 4, 18, 19),
  (1, 4, 18, 20),
  (1, 6, 0, 1),
  (1, 6, 0, 3),
  (1, 6, 0, 5),
  (1, 6, 0, 8),
  (1, 6, 0, 11),
  (1, 6, 0, 12),
  (1, 6, 0, 15),
  (1, 6, 0, 16),
  (1, 6, 0, 17),
  (1, 6, 1, 2),
  (1, 6, 1, 4),
  (1, 6, 1, 8),
  (1, 6, 1, 9),
  (1, 6, 1, 10)
]

def keysAtPart10 : Array (Key) := #[
  (1, 6, 1, 13),
  (1, 6, 1, 14),
  (1, 6, 1, 17),
  (1, 6, 1, 19),
  (1, 6, 1, 20),
  (1, 6, 2, 3),
  (1, 6, 2, 5),
  (1, 6, 2, 8),
  (1, 6, 2, 11),
  (1, 6, 2, 12),
  (1, 6, 2, 15),
  (1, 6, 2, 16),
  (1, 6, 2, 17),
  (1, 6, 3, 4),
  (1, 6, 3, 9),
  (1, 6, 3, 10),
  (1, 6, 3, 13),
  (1, 6, 3, 14),
  (1, 6, 3, 19),
  (1, 6, 3, 20)
]

def keysAtPart11 : Array (Key) := #[
  (1, 6, 4, 5),
  (1, 6, 4, 8),
  (1, 6, 4, 11),
  (1, 6, 4, 12),
  (1, 6, 4, 15),
  (1, 6, 4, 16),
  (1, 6, 4, 17),
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 13),
  (1, 6, 5, 14),
  (1, 6, 5, 19),
  (1, 6, 5, 20),
  (1, 6, 8, 9),
  (1, 6, 8, 10),
  (1, 6, 8, 12),
  (1, 6, 8, 13),
  (1, 6, 8, 14),
  (1, 6, 8, 19),
  (1, 6, 8, 20)
]

def keysAtPart12 : Array (Key) := #[
  (1, 6, 9, 11),
  (1, 6, 9, 12),
  (1, 6, 9, 15),
  (1, 6, 9, 16),
  (1, 6, 9, 17),
  (1, 6, 10, 11),
  (1, 6, 10, 12),
  (1, 6, 10, 15),
  (1, 6, 10, 16),
  (1, 6, 10, 17),
  (1, 6, 11, 13),
  (1, 6, 11, 14),
  (1, 6, 11, 19),
  (1, 6, 11, 20),
  (1, 6, 12, 13),
  (1, 6, 12, 14),
  (1, 6, 12, 17),
  (1, 6, 12, 19),
  (1, 6, 12, 20),
  (1, 6, 13, 15)
]

def keysAtPart13 : Array (Key) := #[
  (1, 6, 13, 16),
  (1, 6, 13, 17),
  (1, 6, 14, 15),
  (1, 6, 14, 16),
  (1, 6, 14, 17),
  (1, 6, 15, 19),
  (1, 6, 15, 20),
  (1, 6, 16, 19),
  (1, 6, 16, 20),
  (1, 6, 17, 19),
  (1, 6, 17, 20),
  (1, 10, 3, 6),
  (1, 10, 3, 8),
  (1, 10, 3, 18),
  (1, 10, 4, 6),
  (1, 10, 4, 8),
  (1, 10, 4, 11),
  (1, 10, 4, 12),
  (1, 10, 4, 13),
  (1, 10, 4, 14)
]

def keysAtPart14 : Array (Key) := #[
  (1, 10, 4, 18),
  (1, 10, 5, 8),
  (1, 10, 5, 18),
  (1, 10, 6, 8),
  (1, 10, 6, 11),
  (1, 10, 6, 12),
  (1, 10, 6, 13),
  (1, 10, 6, 14),
  (1, 10, 6, 15),
  (1, 10, 6, 16),
  (1, 10, 6, 18),
  (1, 10, 8, 11),
  (1, 10, 8, 12),
  (1, 10, 8, 13),
  (1, 10, 8, 14),
  (1, 10, 8, 15),
  (1, 10, 8, 16),
  (1, 10, 8, 17),
  (1, 10, 8, 18),
  (1, 10, 11, 13)
]

def keysAtPart15 : Array (Key) := #[
  (1, 10, 11, 14),
  (1, 10, 11, 18),
  (1, 10, 12, 13),
  (1, 10, 12, 14),
  (1, 10, 12, 18),
  (1, 10, 13, 14),
  (1, 10, 13, 18),
  (1, 10, 14, 18),
  (1, 10, 15, 18),
  (1, 10, 16, 18),
  (1, 10, 17, 18),
  (1, 13, 0, 1),
  (1, 13, 0, 4),
  (1, 13, 0, 6),
  (1, 13, 0, 8),
  (1, 13, 0, 11),
  (1, 13, 0, 12),
  (1, 13, 0, 18),
  (1, 13, 1, 4),
  (1, 13, 1, 5)
]

def keysAtPart16 : Array (Key) := #[
  (1, 13, 1, 6),
  (1, 13, 1, 7),
  (1, 13, 1, 9),
  (1, 13, 1, 10),
  (1, 13, 1, 12),
  (1, 13, 1, 15),
  (1, 13, 1, 16),
  (1, 13, 1, 17),
  (1, 13, 1, 18),
  (1, 13, 1, 19),
  (1, 13, 1, 20),
  (1, 13, 4, 5),
  (1, 13, 4, 7),
  (1, 13, 4, 8),
  (1, 13, 4, 9),
  (1, 13, 4, 10),
  (1, 13, 4, 11),
  (1, 13, 4, 12),
  (1, 13, 4, 15),
  (1, 13, 4, 16)
]

def keysAtPart17 : Array (Key) := #[
  (1, 13, 4, 17),
  (1, 13, 4, 19),
  (1, 13, 4, 20),
  (1, 13, 5, 6),
  (1, 13, 5, 8),
  (1, 13, 5, 11),
  (1, 13, 5, 12),
  (1, 13, 5, 18),
  (1, 13, 6, 7),
  (1, 13, 6, 8),
  (1, 13, 6, 9),
  (1, 13, 6, 10),
  (1, 13, 6, 11),
  (1, 13, 6, 12),
  (1, 13, 6, 15),
  (1, 13, 6, 16),
  (1, 13, 6, 17),
  (1, 13, 6, 19),
  (1, 13, 6, 20),
  (1, 13, 7, 8)
]

def keysAtPart18 : Array (Key) := #[
  (1, 13, 7, 11),
  (1, 13, 7, 12),
  (1, 13, 7, 18),
  (1, 13, 8, 9),
  (1, 13, 8, 10),
  (1, 13, 8, 12),
  (1, 13, 8, 15),
  (1, 13, 8, 16),
  (1, 13, 8, 17),
  (1, 13, 8, 18),
  (1, 13, 8, 19),
  (1, 13, 8, 20),
  (1, 13, 9, 11),
  (1, 13, 9, 12),
  (1, 13, 9, 18),
  (1, 13, 10, 11),
  (1, 13, 10, 12),
  (1, 13, 10, 18),
  (1, 13, 11, 12),
  (1, 13, 11, 15)
]

def keysAtPart19 : Array (Key) := #[
  (1, 13, 11, 16),
  (1, 13, 11, 17),
  (1, 13, 11, 18),
  (1, 13, 11, 19),
  (1, 13, 11, 20),
  (1, 13, 12, 15),
  (1, 13, 12, 16),
  (1, 13, 12, 17),
  (1, 13, 12, 18),
  (1, 13, 12, 19),
  (1, 13, 12, 20),
  (1, 13, 15, 18),
  (1, 13, 16, 18),
  (1, 13, 17, 18),
  (1, 13, 18, 19),
  (1, 13, 18, 20),
  (1, 14, 0, 1),
  (1, 14, 0, 6),
  (1, 14, 0, 8),
  (1, 14, 0, 11)
]

def keysAtPart20 : Array (Key) := #[
  (1, 14, 0, 12),
  (1, 14, 0, 18),
  (1, 14, 1, 5),
  (1, 14, 1, 7),
  (1, 14, 1, 9),
  (1, 14, 1, 10),
  (1, 14, 1, 15),
  (1, 14, 1, 16),
  (1, 14, 1, 17),
  (1, 14, 1, 19),
  (1, 14, 1, 20),
  (1, 14, 5, 6),
  (1, 14, 5, 8),
  (1, 14, 5, 11),
  (1, 14, 5, 12),
  (1, 14, 5, 18),
  (1, 14, 6, 7),
  (1, 14, 6, 8),
  (1, 14, 6, 9),
  (1, 14, 6, 10)
]

def keysAtPart21 : Array (Key) := #[
  (1, 14, 6, 12),
  (1, 14, 6, 15),
  (1, 14, 6, 16),
  (1, 14, 6, 17),
  (1, 14, 6, 19),
  (1, 14, 6, 20),
  (1, 14, 7, 8),
  (1, 14, 7, 11),
  (1, 14, 7, 12),
  (1, 14, 7, 18),
  (1, 14, 8, 9),
  (1, 14, 8, 10),
  (1, 14, 8, 11),
  (1, 14, 8, 12),
  (1, 14, 8, 15),
  (1, 14, 8, 16),
  (1, 14, 8, 17),
  (1, 14, 8, 19),
  (1, 14, 8, 20),
  (1, 14, 9, 11)
]

def keysAtPart22 : Array (Key) := #[
  (1, 14, 9, 12),
  (1, 14, 9, 18),
  (1, 14, 10, 11),
  (1, 14, 10, 12),
  (1, 14, 10, 18),
  (1, 14, 11, 15),
  (1, 14, 11, 16),
  (1, 14, 11, 17),
  (1, 14, 11, 19),
  (1, 14, 11, 20),
  (1, 14, 12, 15),
  (1, 14, 12, 16),
  (1, 14, 12, 17),
  (1, 14, 12, 19),
  (1, 14, 12, 20),
  (1, 14, 15, 18),
  (1, 14, 16, 18),
  (1, 14, 17, 18),
  (1, 14, 18, 19),
  (1, 14, 18, 20)
]

def keysAtPart23 : Array (Key) := #[
  (1, 18, 0, 1),
  (1, 18, 0, 3),
  (1, 18, 0, 5),
  (1, 18, 0, 11),
  (1, 18, 0, 12),
  (1, 18, 0, 15),
  (1, 18, 0, 16),
  (1, 18, 0, 17),
  (1, 18, 1, 9),
  (1, 18, 1, 10),
  (1, 18, 1, 19),
  (1, 18, 1, 20),
  (1, 18, 3, 9),
  (1, 18, 3, 10),
  (1, 18, 3, 19),
  (1, 18, 3, 20),
  (1, 18, 5, 9),
  (1, 18, 5, 10),
  (1, 18, 5, 19),
  (1, 18, 5, 20)
]

def keysAtPart24 : Array (Key) := #[
  (1, 18, 9, 11),
  (1, 18, 9, 12),
  (1, 18, 9, 15),
  (1, 18, 9, 16),
  (1, 18, 9, 17),
  (1, 18, 10, 11),
  (1, 18, 10, 12),
  (1, 18, 10, 15),
  (1, 18, 10, 16),
  (1, 18, 10, 17),
  (1, 18, 11, 19),
  (1, 18, 11, 20),
  (1, 18, 12, 19),
  (1, 18, 12, 20),
  (1, 18, 15, 19),
  (1, 18, 15, 20),
  (1, 18, 16, 19),
  (1, 18, 16, 20),
  (1, 18, 17, 19),
  (1, 18, 17, 20)
]

def keysAtPart25 : Array (Key) := #[
  (2, 235946, 0, 0),
  (2, 498090, 0, 0),
  (2, 498154, 0, 0),
  (2, 293210, 0, 0),
  (2, 498170, 0, 0),
  (2, 289094, 0, 0),
  (2, 30742, 0, 0),
  (2, 268634, 0, 0),
  (2, 10502, 0, 0),
  (2, 38938, 0, 0),
  (2, 366954, 0, 0),
  (2, 104554, 0, 0),
  (2, 14342, 0, 0),
  (2, 280918, 0, 0),
  (2, 287062, 0, 0),
  (2, 285018, 0, 0),
  (2, 129306, 0, 0),
  (2, 129050, 0, 0),
  (2, 55322, 0, 0),
  (2, 235882, 0, 0)
]

def keysAtPart26 : Array (Key) := #[
  (2, 272726, 0, 0),
  (2, 260478, 0, 0),
  (2, 293190, 0, 0),
  (2, 6150, 0, 0),
  (2, 522366, 0, 0),
  (2, 129310, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 260 then (if i < 120 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)))) else (if i < 180 then (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))) else (if i < 220 then (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0)) else (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0))))) else (if i < 400 then (if i < 320 then (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else keysAtPart15[i-300]?.getD (3,0,0,0))) else (if i < 360 then (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else keysAtPart17[i-340]?.getD (3,0,0,0)) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0)))) else (if i < 460 then (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else (if i < 440 then keysAtPart21[i-420]?.getD (3,0,0,0) else keysAtPart22[i-440]?.getD (3,0,0,0))) else (if i < 500 then (if i < 480 then keysAtPart23[i-460]?.getD (3,0,0,0) else keysAtPart24[i-480]?.getD (3,0,0,0)) else (if i < 520 then keysAtPart25[i-500]?.getD (3,0,0,0) else keysAtPart26[i-520]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(276, 429), (284, 433), (291, 437), (299, 447), (300, 449), (301, 457), (514, 0)],
  [(526, 443), (311, 547), (326, 579), (327, 581), (328, 583), (329, 585), (330, 587), (508, 0)],
  [(526, 443), (186, 253), (198, 271), (514, 456), (273, 427), (282, 431), (304, 445), (308, 451), (309, 453), (310, 455), (521, 0)],
  [(526, 443), (190, 253), (240, 271), (245, 273), (514, 456), (273, 427), (282, 431), (304, 445), (308, 451), (309, 453), (310, 455), (521, 0)],
  [(198, 255), (214, 259), (227, 263), (233, 269), (240, 275), (241, 277), (242, 283), (243, 285), (244, 287), (501, 0)],
  [(526, 443), (530, 271), (514, 456), (273, 427), (282, 431), (304, 445), (308, 451), (309, 453), (310, 455), (521, 0)],
  [(17, 87), (84, 113), (503, 0)],
  [(152, 189), (163, 195), (167, 203), (168, 205), (169, 207), (518, 0)],
  [(151, 189), (157, 195), (161, 207), (518, 0)],
  [(105, 171), (121, 175), (138, 185), (146, 191), (147, 193), (148, 199), (149, 201), (150, 205), (510, 0)],
  [(526, 443), (6, 85), (65, 103), (69, 105), (77, 109), (87, 123), (88, 125), (513, 0)],
  [(535, 187), (26, 93), (67, 107), (517, 0)],
  [(526, 443), (1, 85), (25, 103), (31, 123), (32, 125), (513, 0)],
  [(526, 443), (535, 187), (536, 113), (537, 105), (538, 93), (517, 106), (4, 85), (63, 103), (75, 123), (76, 125), (513, 0)],
  [(526, 443), (536, 113), (539, 108), (5, 85), (27, 93), (43, 97), (57, 101), (64, 103), (68, 105), (81, 121), (82, 123), (83, 125), (523, 0)],
  [(18, 87), (29, 93), (45, 97), (59, 101), (72, 107), (79, 109), (85, 113), (90, 121), (503, 0)],
  [(13, 87), (25, 93), (40, 97), (54, 101), (63, 107), (64, 109), (65, 113), (66, 121), (503, 0)],
  [(106, 171), (122, 175), (139, 185), (151, 191), (152, 193), (153, 199), (154, 201), (155, 205), (510, 0)],
  [(111, 171), (128, 175), (144, 185), (161, 191), (169, 193), (177, 199), (181, 201), (184, 205), (510, 0)],
  [(535, 187), (541, 117), (543, 189), (544, 207), (517, 114), (44, 97), (58, 101), (89, 121), (503, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(526, 443), (541, 117), (542, 103), (545, 106), (4, 85), (35, 95), (42, 97), (50, 99), (56, 101), (67, 105), (71, 115), (73, 119), (74, 121), (75, 123), (76, 125), (523, 444), (277, 429), (285, 433), (292, 437), (303, 449), (304, 457), (513, 0)],
  [(526, 443), (541, 117), (542, 103), (0, 85), (8, 93), (9, 95), (10, 97), (11, 99), (12, 101), (14, 105), (15, 109), (16, 113), (17, 115), (19, 119), (20, 121), (21, 123), (22, 125), (523, 444), (277, 429), (285, 433), (292, 437), (303, 449), (304, 457), (513, 0)],
  [(526, 443), (541, 117), (542, 103), (547, 87), (503, 106), (4, 85), (35, 95), (50, 99), (67, 105), (71, 115), (73, 119), (75, 123), (76, 125), (523, 444), (277, 429), (285, 433), (292, 437), (303, 449), (304, 457), (513, 0)],
  [(109, 171), (126, 175), (142, 185), (159, 191), (167, 193), (175, 199), (179, 201), (183, 205), (510, 0)],
  [(549, 203), (112, 171), (129, 175), (137, 183), (145, 185), (162, 191), (170, 193), (178, 199), (182, 201), (185, 205), (502, 0)],
  [(541, 117), (543, 189), (544, 207), (547, 87), (549, 203), (550, 209), (36, 95), (51, 99), (78, 115), (80, 119), (540, 0)],
  [(547, 87), (549, 203), (550, 209), (30, 93), (73, 107), (80, 109), (86, 113), (545, 0)],
  [(541, 117), (37, 95), (52, 99), (84, 115), (86, 119), (536, 0)],
  [(526, 443), (535, 187), (541, 117), (543, 189), (544, 207), (547, 87), (549, 203), (550, 209), (99, 169), (116, 173), (132, 183), (506, 446), (552, 119), (286, 433), (293, 437), (306, 457), (551, 109), (553, 113), (546, 92), (23, 95), (24, 99), (28, 115), (539, 0)],
  [(526, 443), (535, 187), (541, 117), (543, 189), (544, 207), (547, 87), (549, 203), (550, 209), (554, 193), (510, 170), (94, 169), (103, 173), (104, 183), (506, 446), (552, 119), (286, 433), (293, 437), (306, 457), (551, 109), (553, 113), (546, 92), (23, 95), (24, 99), (28, 115), (539, 0)],
  [(555, 444), (285, 433), (292, 437), (302, 447), (304, 457), (514, 0)],
  [(526, 443), (397, 589), (418, 607), (419, 609), (421, 619), (425, 629), (505, 0)],
  [(402, 591), (411, 601), (412, 605), (413, 611), (414, 613), (415, 625), (507, 0)],
  [(526, 443), (558, 599), (396, 589), (403, 603), (404, 607), (405, 609), (406, 619), (407, 621), (408, 623), (409, 627), (410, 629), (505, 0)],
  [(526, 443), (558, 599), (399, 589), (439, 607), (442, 609), (449, 629), (505, 0)],
  [(396, 591), (397, 601), (398, 605), (399, 611), (400, 613), (401, 625), (507, 0)],
  [(526, 443), (558, 599), (561, 589), (441, 607), (444, 609), (459, 629), (505, 0)],
  [(526, 443), (558, 599), (561, 589), (559, 591), (562, 625), (504, 604), (430, 607), (431, 609), (438, 629), (505, 0)],
  [(408, 591), (423, 601), (436, 605), (447, 611), (452, 613), (457, 625), (507, 0)],
  [(549, 203), (94, 171), (95, 175), (96, 183), (97, 185), (98, 191), (99, 193), (100, 199), (101, 201), (102, 205), (502, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(535, 187), (543, 189), (544, 207), (549, 203), (550, 209), (565, 169), (116, 173), (132, 183), (163, 195), (509, 0)],
  [(124, 175), (171, 199), (510, 0)],
  [(535, 187), (543, 189), (544, 207), (549, 203), (550, 209), (565, 169), (113, 173), (120, 183), (509, 0)],
  [(535, 187), (543, 189), (544, 207), (549, 203), (550, 209), (565, 169), (566, 193), (567, 195), (568, 175), (510, 198), (117, 173), (134, 183), (509, 0)],
  [(406, 591), (421, 601), (434, 605), (445, 611), (450, 613), (455, 625), (507, 0)],
  [(549, 203), (108, 171), (125, 175), (133, 183), (141, 185), (158, 191), (164, 193), (172, 199), (173, 201), (174, 205), (502, 0)],
  [(535, 187), (543, 189), (544, 207), (549, 203), (550, 209), (565, 169), (570, 619), (571, 197), (569, 190), (115, 173), (131, 183), (157, 195), (509, 0)],
  [(526, 443), (316, 547), (337, 555), (346, 557), (353, 559), (361, 561), (365, 563), (373, 565), (376, 567), (385, 577), (386, 579), (387, 581), (388, 583), (389, 585), (390, 587), (512, 0)],
  [(526, 443), (312, 547), (331, 557), (332, 561), (334, 565), (335, 567), (337, 571), (338, 577), (339, 579), (340, 581), (341, 585), (342, 587), (520, 0)],
  [(526, 443), (315, 547), (336, 555), (352, 559), (380, 579), (381, 581), (382, 583), (383, 585), (384, 587), (508, 0)],
  [(321, 549), (348, 559), (359, 563), (360, 569), (362, 583), (515, 0)],
  [(345, 557), (360, 561), (372, 565), (375, 567), (378, 571), (379, 577), (575, 0)],
  [(535, 187), (543, 189), (544, 207), (549, 203), (550, 209), (565, 169), (518, 194), (533, 193), (534, 191), (567, 0)],
  [(549, 203), (578, 172), (113, 175), (115, 191), (116, 193), (117, 199), (502, 0)],
  [(104, 171), (120, 175), (130, 185), (131, 191), (132, 193), (134, 199), (135, 201), (136, 205), (510, 0)],
  [(564, 623), (570, 619), (559, 591), (572, 610), (427, 603), (446, 621), (448, 627), (560, 0)],
  [(526, 443), (535, 187), (543, 189), (544, 207), (549, 203), (550, 209), (565, 169), (580, 183), (274, 429), (287, 449), (506, 0)],
  [(278, 429), (305, 449), (556, 0)],
  [(526, 443), (558, 599), (561, 589), (564, 623), (570, 619), (428, 603), (440, 607), (443, 609), (451, 621), (453, 627), (454, 629), (522, 0)],
  [(514, 428), (581, 612), (277, 445), (584, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(547, 87), (1, 93), (2, 97), (3, 101), (4, 107), (5, 109), (6, 113), (7, 121), (503, 0)],
  [(469, 759), (473, 763), (477, 767), (485, 779), (486, 781), (487, 787), (488, 789), (489, 791), (500, 0)],
  [(526, 443), (587, 777), (460, 757), (468, 775), (470, 795), (471, 797), (514, 436), (272, 427), (281, 431), (292, 445), (295, 451), (296, 453), (297, 455), (524, 0)],
  [(468, 759), (472, 763), (476, 767), (480, 779), (481, 781), (482, 787), (483, 789), (484, 791), (500, 0)],
  [(526, 443), (587, 777), (589, 775), (463, 757), (490, 795), (491, 797), (514, 436), (272, 427), (281, 431), (292, 445), (295, 451), (296, 453), (297, 455), (524, 0)],
  [(460, 759), (461, 763), (462, 767), (463, 779), (464, 781), (465, 787), (466, 789), (467, 791), (500, 0)],
  [(403, 591), (416, 601), (426, 605), (427, 611), (428, 613), (429, 625), (507, 0)],
  [(564, 623), (570, 619), (592, 603), (417, 601), (432, 611), (433, 613), (435, 621), (437, 627), (563, 0)],
  [(564, 623), (570, 619), (592, 603), (275, 437), (277, 445), (559, 591), (593, 605), (507, 624), (456, 621), (458, 627), (562, 0)],
  [(470, 759), (474, 763), (478, 767), (490, 779), (492, 781), (494, 787), (496, 789), (498, 791), (500, 0)],
  [(526, 443), (587, 777), (589, 775), (591, 757), (595, 795), (272, 427), (275, 429), (281, 431), (283, 433), (292, 445), (293, 447), (294, 449), (295, 451), (296, 453), (297, 455), (298, 457), (524, 796), (588, 759), (590, 779), (475, 763), (479, 767), (493, 781), (495, 787), (497, 789), (499, 791), (500, 0)],
  [(558, 599), (564, 623), (592, 603), (596, 437), (420, 613), (422, 621), (424, 627), (557, 0)],
  [(564, 623), (570, 619), (592, 603), (596, 437), (597, 601), (514, 428), (277, 445), (584, 613), (594, 610), (446, 621), (448, 627), (560, 0)],
  [(203, 255), (218, 259), (231, 263), (238, 269), (252, 275), (257, 277), (265, 283), (267, 285), (269, 287), (501, 0)],
  [(530, 271), (549, 203), (599, 291), (194, 253), (212, 257), (226, 261), (249, 273), (261, 279), (264, 281), (270, 293), (519, 0)],
  [(596, 437), (599, 291), (191, 253), (246, 273), (258, 293), (531, 0)],
  [(199, 255), (215, 259), (228, 263), (234, 269), (245, 275), (246, 277), (247, 283), (248, 285), (249, 287), (501, 0)],
  [(596, 437), (599, 291), (601, 277), (602, 273), (529, 275), (528, 255), (531, 252), (187, 259), (188, 263), (189, 269), (192, 283), (193, 285), (501, 0)],
  [(526, 443), (535, 187), (543, 189), (544, 207), (549, 203), (550, 209), (565, 169), (580, 183), (596, 437), (273, 427), (280, 429), (290, 433), (304, 445), (306, 447), (307, 449), (308, 451), (309, 453), (601, 277), (525, 204), (110, 171), (127, 175), (143, 185), (160, 191), (168, 193), (176, 199), (180, 201), (600, 287), (603, 292), (204, 255), (219, 259), (232, 263), (239, 269), (253, 275), (266, 283), (268, 285), (501, 0)],
  [(204, 255), (219, 259), (232, 263), (239, 269), (253, 275), (258, 277), (266, 283), (268, 285), (270, 287), (501, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(530, 271), (549, 203), (599, 291), (605, 293), (187, 253), (205, 257), (213, 261), (215, 273), (216, 279), (217, 281), (519, 0)],
  [(530, 271), (549, 203), (599, 291), (605, 293), (188, 253), (206, 257), (220, 261), (228, 273), (229, 279), (230, 281), (519, 0)],
  [(285, 445), (582, 0)],
  [(580, 183), (596, 437), (107, 171), (576, 561), (579, 548), (319, 557), (320, 559), (322, 565), (323, 567), (527, 0)],
  [(596, 437), (604, 457), (107, 171), (123, 175), (140, 185), (156, 191), (165, 199), (166, 201), (168, 205), (583, 447), (608, 433), (585, 448), (279, 429), (303, 445), (574, 555), (577, 569), (573, 571), (609, 576), (325, 549), (354, 559), (366, 563), (391, 583), (515, 0)],
  [(325, 549), (338, 555), (354, 559), (366, 563), (379, 569), (385, 571), (391, 583), (515, 0)],
  [(526, 443), (596, 437), (611, 577), (315, 547), (336, 555), (345, 557), (352, 559), (360, 561), (372, 565), (375, 567), (378, 571), (380, 579), (381, 581), (382, 583), (383, 585), (384, 587), (508, 0)],
  [(549, 203), (580, 183), (610, 193), (103, 171), (113, 175), (114, 185), (115, 191), (117, 199), (118, 201), (119, 205), (502, 0)],
  [(526, 443), (535, 187), (543, 189), (544, 207), (549, 203), (550, 209), (565, 169), (580, 183), (596, 437), (271, 427), (274, 429), (285, 445), (286, 447), (287, 449), (288, 451), (289, 453), (525, 0)],
  [(596, 437), (611, 577), (318, 555), (319, 557), (320, 559), (321, 561), (322, 565), (323, 567), (324, 571), (527, 0)],
  [(526, 443), (596, 437), (611, 577), (314, 547), (333, 555), (344, 557), (349, 559), (359, 561), (363, 565), (364, 567), (365, 571), (367, 579), (368, 581), (369, 583), (370, 585), (371, 587), (508, 0)],
  [(526, 443), (596, 437), (604, 457), (611, 577), (317, 547), (347, 557), (362, 561), (374, 565), (377, 567), (388, 571), (392, 579), (393, 581), (394, 585), (395, 587), (598, 448), (520, 428), (279, 0)],
  [(526, 443), (596, 437), (604, 457), (611, 577), (612, 569), (615, 549), (616, 563), (617, 583), (598, 448), (279, 429), (574, 555), (515, 558), (313, 547), (343, 557), (348, 561), (350, 565), (351, 567), (355, 579), (356, 581), (357, 585), (358, 587), (520, 0)],
  [(196, 255), (213, 259), (220, 263), (221, 269), (222, 275), (223, 277), (224, 283), (225, 285), (226, 287), (501, 0)],
  [(195, 255), (205, 259), (206, 263), (207, 269), (208, 275), (209, 277), (210, 283), (211, 285), (212, 287), (501, 0)],
  [(530, 271), (599, 291), (605, 293), (610, 193), (186, 253), (195, 257), (196, 261), (197, 269), (199, 273), (200, 279), (201, 281), (202, 287), (511, 0)],
  [(201, 255), (217, 259), (230, 263), (237, 269), (251, 275), (255, 277), (262, 283), (263, 285), (264, 287), (501, 0)],
  [(541, 117), (596, 437), (604, 457), (23, 95), (24, 99), (26, 105), (27, 109), (28, 115), (30, 119), (538, 0)],
  [(547, 87), (32, 93), (48, 97), (62, 101), (76, 107), (83, 109), (88, 113), (93, 121), (503, 0)],
  [(526, 443), (541, 117), (542, 103), (586, 85), (596, 437), (604, 457), (624, 125), (34, 95), (49, 99), (55, 105), (57, 109), (58, 115), (60, 119), (61, 123), (598, 446), (513, 428), (278, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(535, 187), (541, 117), (543, 189), (544, 207), (547, 87), (549, 203), (550, 209), (565, 169), (580, 183), (613, 173), (516, 106), (42, 97), (74, 121), (548, 0)],
  [(28, 93), (44, 97), (58, 101), (71, 107), (78, 109), (89, 121), (532, 0)],
  [(530, 271), (549, 203), (599, 291), (605, 293), (610, 193), (622, 281), (190, 253), (208, 257), (222, 261), (245, 273), (250, 279), (519, 0)],
  [(186, 255), (187, 259), (188, 263), (189, 269), (190, 275), (191, 277), (192, 283), (193, 285), (194, 287), (501, 0)],
  [(604, 457), (618, 570), (598, 448), (573, 444), (303, 0)],
  [(535, 187), (541, 117), (543, 189), (544, 207), (547, 87), (549, 203), (550, 209), (565, 169), (580, 183), (596, 437), (604, 457), (613, 173), (627, 115), (614, 433), (630, 446), (302, 445), (305, 449), (553, 113), (623, 93), (516, 106), (626, 118), (73, 0)],
  [(547, 87), (30, 93), (46, 97), (60, 101), (73, 107), (80, 109), (86, 113), (91, 121), (503, 0)],
  [(526, 443), (541, 117), (542, 103), (586, 85), (596, 437), (604, 457), (624, 125), (627, 115), (632, 119), (38, 95), (53, 99), (70, 105), (81, 109), (92, 123), (513, 0)],
  [(526, 443), (541, 117), (542, 103), (586, 85), (596, 437), (604, 457), (624, 125), (627, 115), (632, 119), (625, 101), (633, 121), (548, 96), (33, 95), (39, 99), (41, 105), (47, 123), (513, 0)],
  [(526, 443), (541, 117), (542, 103), (586, 85), (624, 125), (627, 115), (632, 119), (278, 429), (286, 433), (302, 445), (305, 449), (625, 101), (633, 121), (634, 108), (36, 95), (43, 97), (51, 99), (68, 105), (82, 123), (523, 0)],
  [(526, 443), (541, 117), (542, 103), (586, 85), (624, 125), (627, 115), (632, 119), (27, 93), (36, 95), (43, 97), (51, 99), (57, 101), (68, 105), (77, 113), (81, 121), (82, 123), (635, 447), (523, 444), (630, 432), (285, 0)],
  [(530, 271), (599, 291), (605, 293), (610, 193), (622, 281), (629, 253), (209, 257), (223, 261), (235, 269), (246, 273), (254, 279), (256, 287), (511, 0)],
  [(200, 255), (216, 259), (229, 263), (236, 269), (250, 275), (254, 277), (259, 283), (260, 285), (261, 287), (501, 0)],
  [(530, 271), (549, 203), (599, 291), (605, 293), (610, 193), (622, 281), (629, 253), (638, 279), (110, 171), (127, 175), (143, 185), (160, 191), (176, 199), (180, 201), (619, 261), (620, 257), (600, 287), (606, 259), (607, 263), (621, 255), (628, 275), (637, 277), (519, 272), (234, 269), (247, 283), (248, 285), (501, 0)],
  [(636, 109), (639, 205), (614, 433), (630, 446), (278, 429), (305, 449), (631, 100), (625, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 586 then (if i < 546 then hintsAtPart0[i-526]?.getD [] else (if i < 566 then hintsAtPart1[i-546]?.getD [] else hintsAtPart2[i-566]?.getD [])) else (if i < 606 then hintsAtPart3[i-586]?.getD [] else (if i < 626 then hintsAtPart4[i-606]?.getD [] else hintsAtPart5[i-626]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (526+i)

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
theorem allSeedsChunk512 : (List.range' 512 14).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 526) : testSeed i = true := by
  have partition : List.range 526 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 14) := by decide +kernel
  have all : (List.range 526).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512]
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
theorem allRupChunk108 : (List.range' 108 7).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 115) : testRup i = true := by
  have partition : List.range 115 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 7) := by decide +kernel
  have all : (List.range 115).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 526 640 allSeeds
  · intro j lo hi
    have check := allRup (j-526) (by omega)
    have e : 526+(j-526) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30695_aux

theorem PEqualNP.Outside.L_lib_30695 :
    let N : List (List ℕ) := [[1, 9], [2, 11], [3, 13], [4, 15], [5, 6], [6, 17], [7, 18], [8, 19], [0, 1], [1, 10], [1, 2], [2, 12], [2, 3], [3, 14], [3, 4], [4, 16], [4, 5], [6, 7], [7, 8], [8, 20], [0, 8]]
    ∀ M : List (List ℕ), M.length = 21 →
      (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 19 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30695_aux.verified M hM
