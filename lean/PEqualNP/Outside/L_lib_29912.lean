import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29912_aux
def base : List (List ℕ) := [[1, 9], [2, 4], [4, 6], [2, 10], [5, 6], [6, 11], [7, 8], [0, 8], [0, 13], [1, 3], [1, 2], [7, 12], [6, 7], [0, 14], [0, 1]]
def n : ℕ := 15
def s : ℕ := 3
def t : ℕ := 5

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
  [5, 9],
  [5, 11],
  [5, 15],
  [5, 23],
  [7, 9],
  [7, 11],
  [7, 15],
  [7, 23],
  [9, 13],
  [9, 17],
  [9, 21],
  [9, 27],
  [9, 29],
  [11, 13],
  [11, 17],
  [11, 21],
  [11, 27],
  [11, 29],
  [13, 15],
  [13, 23]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [15, 17],
  [15, 21],
  [15, 27],
  [15, 29],
  [17, 23],
  [21, 23],
  [23, 27],
  [23, 29],
  [31, 41],
  [31, 43],
  [31, 47],
  [31, 53],
  [31, 55],
  [31, 57],
  [31, 59],
  [37, 41],
  [37, 43],
  [37, 45],
  [37, 47],
  [37, 53]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [37, 55],
  [37, 57],
  [37, 59],
  [41, 43],
  [41, 45],
  [41, 49],
  [41, 51],
  [41, 53],
  [41, 55],
  [43, 45],
  [43, 49],
  [43, 51],
  [43, 53],
  [43, 55],
  [43, 57],
  [43, 59],
  [45, 47],
  [45, 49],
  [45, 51],
  [45, 53]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [45, 55],
  [45, 57],
  [45, 59],
  [47, 49],
  [47, 51],
  [47, 53],
  [47, 55],
  [49, 53],
  [49, 55],
  [49, 57],
  [49, 59],
  [51, 53],
  [51, 55],
  [51, 57],
  [51, 59],
  [53, 57],
  [53, 59],
  [55, 57],
  [55, 59],
  [61, 71]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [63, 67],
  [63, 71],
  [63, 83],
  [63, 85],
  [67, 71],
  [67, 83],
  [67, 85],
  [67, 89],
  [71, 77],
  [71, 79],
  [71, 81],
  [71, 83],
  [71, 85],
  [71, 87],
  [71, 89],
  [77, 83],
  [77, 85],
  [83, 87],
  [83, 89],
  [85, 87]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [85, 89],
  [121, 123],
  [121, 137],
  [121, 143],
  [121, 147],
  [121, 149],
  [123, 125],
  [123, 135],
  [123, 139],
  [123, 143],
  [123, 145],
  [125, 135],
  [125, 137],
  [125, 141],
  [125, 143],
  [125, 145],
  [125, 147],
  [125, 149],
  [135, 137],
  [135, 143]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [135, 145],
  [135, 147],
  [135, 149],
  [137, 139],
  [137, 143],
  [137, 145],
  [139, 141],
  [139, 143],
  [139, 147],
  [139, 149],
  [141, 143],
  [143, 145],
  [143, 147],
  [143, 149],
  [145, 147],
  [145, 149],
  [181, 183],
  [181, 189],
  [181, 191],
  [181, 203]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [181, 205],
  [181, 209],
  [183, 185],
  [183, 187],
  [183, 189],
  [183, 191],
  [183, 201],
  [183, 203],
  [183, 205],
  [183, 207],
  [183, 209],
  [185, 189],
  [185, 191],
  [185, 203],
  [185, 205],
  [187, 189],
  [187, 191],
  [187, 203],
  [187, 205],
  [189, 191]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [189, 199],
  [189, 201],
  [189, 203],
  [189, 205],
  [189, 207],
  [189, 209],
  [191, 199],
  [191, 201],
  [191, 203],
  [191, 205],
  [191, 207],
  [191, 209],
  [199, 203],
  [199, 205],
  [201, 203],
  [201, 205],
  [203, 207],
  [203, 209],
  [205, 207],
  [207, 209]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [213, 215],
  [213, 217],
  [213, 223],
  [215, 217],
  [215, 219],
  [215, 221],
  [215, 223],
  [215, 229],
  [215, 231],
  [215, 235],
  [215, 237],
  [215, 239],
  [217, 219],
  [217, 221],
  [217, 223],
  [217, 229],
  [217, 231],
  [217, 235],
  [217, 237],
  [217, 239]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [219, 223],
  [219, 229],
  [219, 231],
  [223, 229],
  [223, 231],
  [223, 233],
  [223, 235],
  [223, 237],
  [223, 239],
  [229, 231],
  [229, 235],
  [229, 237],
  [229, 239],
  [231, 235],
  [231, 237],
  [243, 245],
  [243, 247],
  [243, 253],
  [243, 259],
  [243, 261]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [245, 249],
  [245, 251],
  [245, 255],
  [245, 259],
  [245, 263],
  [245, 269],
  [247, 249],
  [247, 251],
  [247, 255],
  [247, 259],
  [247, 263],
  [247, 269],
  [249, 253],
  [249, 259],
  [249, 261],
  [251, 253],
  [251, 259],
  [251, 261],
  [253, 255],
  [253, 259]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [253, 263],
  [253, 269],
  [255, 259],
  [255, 261],
  [259, 261],
  [259, 263],
  [259, 269],
  [261, 263],
  [261, 269],
  [275, 279],
  [275, 285],
  [275, 287],
  [275, 291],
  [275, 293],
  [275, 295],
  [275, 297],
  [275, 299],
  [279, 283],
  [279, 287],
  [279, 291]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [279, 297],
  [279, 299],
  [283, 285],
  [283, 287],
  [283, 291],
  [283, 293],
  [283, 295],
  [283, 297],
  [283, 299],
  [285, 287],
  [285, 291],
  [285, 297],
  [285, 299],
  [287, 291],
  [287, 293],
  [287, 295],
  [291, 293],
  [291, 295],
  [291, 297],
  [291, 299]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [293, 297],
  [293, 299],
  [295, 297],
  [295, 299],
  [301, 313],
  [307, 309],
  [307, 311],
  [307, 313],
  [307, 323],
  [307, 325],
  [309, 311],
  [309, 313],
  [309, 315],
  [309, 317],
  [309, 323],
  [309, 327],
  [309, 329],
  [311, 313],
  [311, 315],
  [311, 317]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [311, 323],
  [311, 327],
  [311, 329],
  [313, 315],
  [313, 317],
  [313, 323],
  [313, 325],
  [313, 327],
  [313, 329],
  [315, 317],
  [315, 323],
  [315, 325],
  [315, 327],
  [315, 329],
  [317, 323],
  [317, 325],
  [323, 327],
  [323, 329],
  [325, 327],
  [325, 329]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [361, 365],
  [361, 371],
  [361, 377],
  [361, 383],
  [361, 387],
  [361, 389],
  [363, 365],
  [365, 367],
  [365, 371],
  [365, 377],
  [365, 379],
  [365, 381],
  [365, 383],
  [365, 387],
  [365, 389],
  [367, 371],
  [367, 377],
  [367, 383],
  [367, 387],
  [367, 389]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [371, 379],
  [377, 379],
  [379, 383],
  [379, 387],
  [379, 389],
  [393, 395],
  [393, 397],
  [393, 403],
  [393, 405],
  [393, 409],
  [393, 411],
  [393, 413],
  [393, 415],
  [395, 399],
  [395, 401],
  [395, 405],
  [395, 413],
  [397, 399],
  [397, 401],
  [397, 405]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [397, 413],
  [399, 403],
  [399, 405],
  [399, 409],
  [399, 411],
  [399, 413],
  [399, 415],
  [401, 403],
  [401, 409],
  [401, 411],
  [401, 415],
  [403, 405],
  [403, 413],
  [405, 409],
  [405, 411],
  [405, 415],
  [409, 413],
  [411, 413],
  [413, 415],
  [425, 429]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [425, 431],
  [425, 435],
  [425, 443],
  [427, 429],
  [427, 431],
  [427, 435],
  [427, 439],
  [427, 443],
  [429, 433],
  [429, 435],
  [429, 439],
  [429, 441],
  [429, 443],
  [429, 445],
  [431, 433],
  [431, 439],
  [431, 441],
  [431, 445],
  [433, 435],
  [433, 443]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [435, 439],
  [435, 441],
  [435, 443],
  [435, 445],
  [439, 441],
  [439, 443],
  [439, 445],
  [441, 443],
  [443, 445],
  [182, 188, 190, 202, 204, 206, 208],
  [214, 216, 222, 228, 230, 234, 236, 238],
  [274, 282, 286, 290, 296, 298],
  [428, 430, 434, 438, 442],
  [308, 310, 312, 316, 322, 324, 326, 328],
  [30, 36, 48, 122, 134, 136, 140, 142, 144, 146, 148],
  [36, 42, 46, 48, 50, 56, 58, 430, 434, 442, 444],
  [4, 6, 12, 16, 20, 26, 28],
  [180, 186, 198, 200, 206, 208, 308, 310, 312, 322, 324],
  [360, 364, 366, 378],
  [182, 188, 190, 202, 206, 394, 396, 402, 408, 410, 414]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [392, 398, 400, 404, 412],
  [308, 310, 312, 316, 326, 328],
  [36, 42, 48, 50, 180, 182, 190, 202, 204, 206, 208],
  [62, 70, 76, 86, 88],
  [30, 36, 44, 48, 50, 52, 122, 136, 144, 146, 148],
  [30, 36, 44, 48, 50, 52, 54, 122, 136, 146, 148],
  [40, 42, 46, 56, 58, 426, 434, 438, 440, 442, 444],
  [62, 70, 82, 84, 88, 180, 184, 186, 198, 200, 206],
  [182, 188, 190, 202, 204, 208, 244, 246, 252, 258, 260],
  [242, 248, 250, 254, 258, 262, 268],
  [62, 66, 76, 80, 86, 88, 278, 282, 286, 290, 296, 298],
  [142, 144, 180, 182, 184, 186, 188, 198, 200, 206, 208],
  [190, 202, 204, 206, 208, 424, 426, 428, 432, 438, 440],
  [120, 134, 138, 142, 144, 274, 278, 286, 290, 296, 298],
  [428, 430, 434, 440, 442, 444],
  [242, 248, 250, 254, 260, 262, 268],
  [120, 124, 134, 138, 142, 144, 278, 286, 290, 296, 298],
  [70, 82, 84, 180, 182, 184, 186, 198, 200, 206, 208],
  [40, 42, 52, 54, 180, 182, 186, 198, 200, 206, 208],
  [40, 52, 54, 360, 362, 366, 376, 378, 380, 386, 388]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [180, 190, 198, 202, 204, 206, 208, 274, 278, 282, 290],
  [190, 202, 206, 392, 394, 396, 398, 402, 408, 410, 414],
  [188, 190, 202, 206, 392, 394, 396, 402, 408, 410, 414],
  [66, 78, 80, 180, 182, 184, 190, 202, 204, 206, 208, 300, 310, 314, 316, 322, 324, 326, 328],
  [274, 282, 286, 296, 298, 306, 312, 316, 326, 328],
  [188, 190, 202, 206, 208, 424, 426, 432, 438, 440, 444],
  [122, 124, 136, 146, 148, 310, 312, 316, 326, 328],
  [30, 40, 42, 46, 48, 56, 58, 214, 218, 220, 222, 228, 236, 238, 284, 290, 292, 294],
  [60, 62, 66, 76, 78, 80, 86, 88, 212, 216, 218, 222, 228, 230, 236, 238],
  [124, 180, 182, 186, 188, 198, 200, 202, 204, 206, 208],
  [134, 212, 214, 216, 218, 228, 230, 232, 234, 236, 238, 370],
  [8, 10, 14, 22, 214, 216, 222, 230, 234, 236, 238],
  [134, 136, 142, 146, 148, 370, 376, 382, 386, 388, 424, 426, 428, 438, 440, 444],
  [124, 134, 136, 146, 148, 364, 370, 376, 386, 388, 426, 428, 438, 440, 442, 444],
  [120, 136, 138, 140, 144, 220, 222, 228, 230, 234, 274, 278, 284, 292, 296, 298, 306, 308, 314, 322, 326, 328],
  [214, 216, 222, 228, 234, 236],
  [214, 216, 222, 228, 230],
  [219],
  [23],
  [9]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [235],
  [11],
  [365, 52, 40, 54],
  [429, 438, 56, 58, 42, 46, 40, 440, 442, 444],
  [427, 46, 48, 50, 56, 58, 36, 42],
  [444, 442, 56, 58, 42, 46, 434, 40, 48, 50, 36],
  [443, 438, 136, 146, 148, 134, 426, 382, 388, 376, 370, 386, 142, 444],
  [438, 444, 136, 146, 148, 134, 382, 388, 376, 370, 386, 142, 56, 58, 42, 46, 40, 48, 50, 36],
  [445],
  [431, 438, 56, 58, 42, 46, 434, 442, 40],
  [438, 442, 58, 42, 46, 40, 56, 434],
  [275, 138, 142, 134, 144, 120, 124],
  [15],
  [229],
  [293],
  [443, 146, 148, 136, 134, 382, 388, 376, 370, 386, 142],
  [261],
  [247],
  [203, 144, 142],
  [191, 144, 142]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [188, 182, 144, 206, 208, 142, 190, 202],
  [253],
  [245],
  [259],
  [435, 364, 136, 146, 124, 134, 148, 386, 388, 376, 370],
  [59, 122, 148, 136, 144, 146],
  [45, 206, 186, 198, 208, 182, 200, 180],
  [31, 198, 182, 180, 186, 206, 208, 200],
  [43, 122, 148, 146, 136, 144],
  [191, 124],
  [377],
  [237],
  [329, 206, 208, 200, 186, 198, 180],
  [327, 180, 322, 208, 200, 186, 198, 206, 312, 310],
  [180, 198, 322, 208, 200, 186, 310, 206, 312, 122, 136, 148, 146, 124, 328],
  [181],
  [53, 182, 202, 190, 208, 204, 206],
  [51, 42, 182, 52, 200, 206, 208, 186, 198],
  [41, 182, 202, 206, 204, 190, 208],
  [42, 182, 202, 190, 208, 204, 206, 200, 186, 198]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [287, 290, 202, 208, 206, 198, 204, 274, 190],
  [291, 306, 328, 312, 316, 326],
  [274, 204, 282, 312, 316, 326, 328, 202, 208, 206, 198, 306, 190],
  [135, 43],
  [123, 275],
  [125, 48, 30, 36],
  [43, 120, 122, 296, 144, 290, 298, 286, 142, 278],
  [387],
  [239],
  [439],
  [403],
  [207],
  [413, 202, 190],
  [411],
  [405, 202, 190],
  [202, 190, 398, 392, 412],
  [428, 440, 148, 124, 134, 136, 442, 388, 364, 146, 370],
  [53, 294, 58, 42, 30, 222, 290, 214, 48, 284],
  [52, 36, 148, 136, 146, 48, 122, 144, 182, 200, 208, 186, 198],
  [37, 208, 200, 198, 186, 182]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [383],
  [371],
  [182, 208, 42, 48, 190, 36, 50, 142, 144],
  [443, 208, 190, 202, 204],
  [208, 190, 42, 58, 50, 46, 40, 48, 56, 36, 142, 144],
  [392, 190, 202, 188],
  [46, 56, 58, 50, 40, 48, 42, 36, 142, 136, 146, 388, 148],
  [209],
  [213],
  [307, 200, 186, 198],
  [322, 310, 200, 186, 198, 312, 282, 274, 202, 204, 190],
  [310, 312, 200, 186, 198, 282, 274, 202, 204, 190],
  [312, 291, 200, 186, 198, 282, 202, 204, 190],
  [71, 300, 182, 190, 202, 204, 184, 310, 314, 316, 322, 324, 326, 328],
  [67, 200, 184, 186, 198],
  [85],
  [83],
  [187, 142, 144],
  [201],
  [185]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [188, 202, 190, 182],
  [145, 30, 52, 50, 44, 48, 36, 54],
  [313, 202, 190, 182],
  [123, 316, 328, 326, 202, 198, 204, 190, 306, 312],
  [143, 48, 52, 198, 186, 182],
  [315],
  [435, 202, 190, 204],
  [49, 442, 434],
  [428, 440, 190, 204, 202],
  [440, 202, 190, 188, 204],
  [202, 190, 313],
  [441],
  [389],
  [57, 145],
  [55, 148, 146, 136, 142],
  [53, 148, 146, 136, 142],
  [59, 145],
  [45, 148, 146, 136, 142],
  [50, 36, 58, 48, 56, 142, 136, 146, 148, 122],
  [51, 124, 136, 442, 148, 134, 146]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [41, 145],
  [145],
  [429, 42, 58, 40, 56, 46],
  [190, 435, 202],
  [191, 37],
  [37, 202],
  [183],
  [311, 123, 202, 204, 190],
  [123, 202, 204, 190],
  [121, 36, 50, 56, 48, 58],
  [282, 274, 202, 204, 190],
  [283, 142, 43, 122, 120],
  [202, 190, 204],
  [222, 230, 58, 290, 294, 284, 30, 48, 53, 62, 66, 78, 80, 86, 88, 60, 76, 42],
  [230, 294, 58, 290, 134, 284, 30, 48, 53, 62, 66, 78, 80, 86, 88, 60, 76, 42],
  [299, 48, 58, 76, 30, 42, 53, 134, 62, 66, 78, 80, 86, 88, 60],
  [231],
  [295],
  [142],
  [202]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [290, 48],
  [311, 222, 298, 296, 274, 278, 284],
  [322, 326, 298, 296, 222, 278, 284, 274],
  [326, 222, 296, 298, 278, 284, 274],
  [222, 296, 298, 278, 284, 274],
  [223],
  [49],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 300 then (if i < 140 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 100 then (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []) else (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []))) else (if i < 220 then (if i < 180 then (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD []) else (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD [])) else (if i < 260 then (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD []) else (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD [])))) else (if i < 440 then (if i < 360 then (if i < 320 then rowsAtPart15[i-300]?.getD [] else (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD [])) else (if i < 400 then (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD []) else (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD []))) else (if i < 520 then (if i < 480 then (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []) else (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD [])) else (if i < 560 then (if i < 540 then rowsAtPart26[i-520]?.getD [] else rowsAtPart27[i-540]?.getD []) else (if i < 580 then rowsAtPart28[i-560]?.getD [] else rowsAtPart29[i-580]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 4),
  (1, 0, 2, 5),
  (1, 0, 2, 7),
  (1, 0, 2, 11),
  (1, 0, 3, 4),
  (1, 0, 3, 5),
  (1, 0, 3, 7),
  (1, 0, 3, 11),
  (1, 0, 4, 6),
  (1, 0, 4, 8),
  (1, 0, 4, 10),
  (1, 0, 4, 13),
  (1, 0, 4, 14),
  (1, 0, 5, 6),
  (1, 0, 5, 8),
  (1, 0, 5, 10),
  (1, 0, 5, 13),
  (1, 0, 5, 14),
  (1, 0, 6, 7),
  (1, 0, 6, 11)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 7, 8),
  (1, 0, 7, 10),
  (1, 0, 7, 13),
  (1, 0, 7, 14),
  (1, 0, 8, 11),
  (1, 0, 10, 11),
  (1, 0, 11, 13),
  (1, 0, 11, 14),
  (1, 1, 0, 5),
  (1, 1, 0, 6),
  (1, 1, 0, 8),
  (1, 1, 0, 11),
  (1, 1, 0, 12),
  (1, 1, 0, 13),
  (1, 1, 0, 14),
  (1, 1, 3, 5),
  (1, 1, 3, 6),
  (1, 1, 3, 7),
  (1, 1, 3, 8),
  (1, 1, 3, 11)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 3, 12),
  (1, 1, 3, 13),
  (1, 1, 3, 14),
  (1, 1, 5, 6),
  (1, 1, 5, 7),
  (1, 1, 5, 9),
  (1, 1, 5, 10),
  (1, 1, 5, 11),
  (1, 1, 5, 12),
  (1, 1, 6, 7),
  (1, 1, 6, 9),
  (1, 1, 6, 10),
  (1, 1, 6, 11),
  (1, 1, 6, 12),
  (1, 1, 6, 13),
  (1, 1, 6, 14),
  (1, 1, 7, 8),
  (1, 1, 7, 9),
  (1, 1, 7, 10),
  (1, 1, 7, 11)
]

def keysAtPart3 : Array (Key) := #[
  (1, 1, 7, 12),
  (1, 1, 7, 13),
  (1, 1, 7, 14),
  (1, 1, 8, 9),
  (1, 1, 8, 10),
  (1, 1, 8, 11),
  (1, 1, 8, 12),
  (1, 1, 9, 11),
  (1, 1, 9, 12),
  (1, 1, 9, 13),
  (1, 1, 9, 14),
  (1, 1, 10, 11),
  (1, 1, 10, 12),
  (1, 1, 10, 13),
  (1, 1, 10, 14),
  (1, 1, 11, 13),
  (1, 1, 11, 14),
  (1, 1, 12, 13),
  (1, 1, 12, 14),
  (1, 2, 0, 5)
]

def keysAtPart4 : Array (Key) := #[
  (1, 2, 1, 3),
  (1, 2, 1, 5),
  (1, 2, 1, 11),
  (1, 2, 1, 12),
  (1, 2, 3, 5),
  (1, 2, 3, 11),
  (1, 2, 3, 12),
  (1, 2, 3, 14),
  (1, 2, 5, 8),
  (1, 2, 5, 9),
  (1, 2, 5, 10),
  (1, 2, 5, 11),
  (1, 2, 5, 12),
  (1, 2, 5, 13),
  (1, 2, 5, 14),
  (1, 2, 8, 11),
  (1, 2, 8, 12),
  (1, 2, 11, 13),
  (1, 2, 11, 14),
  (1, 2, 12, 13)
]

def keysAtPart5 : Array (Key) := #[
  (1, 2, 12, 14),
  (1, 4, 0, 1),
  (1, 4, 0, 8),
  (1, 4, 0, 11),
  (1, 4, 0, 13),
  (1, 4, 0, 14),
  (1, 4, 1, 2),
  (1, 4, 1, 7),
  (1, 4, 1, 9),
  (1, 4, 1, 11),
  (1, 4, 1, 12),
  (1, 4, 2, 7),
  (1, 4, 2, 8),
  (1, 4, 2, 10),
  (1, 4, 2, 11),
  (1, 4, 2, 12),
  (1, 4, 2, 13),
  (1, 4, 2, 14),
  (1, 4, 7, 8),
  (1, 4, 7, 11)
]

def keysAtPart6 : Array (Key) := #[
  (1, 4, 7, 12),
  (1, 4, 7, 13),
  (1, 4, 7, 14),
  (1, 4, 8, 9),
  (1, 4, 8, 11),
  (1, 4, 8, 12),
  (1, 4, 9, 10),
  (1, 4, 9, 11),
  (1, 4, 9, 13),
  (1, 4, 9, 14),
  (1, 4, 10, 11),
  (1, 4, 11, 12),
  (1, 4, 11, 13),
  (1, 4, 11, 14),
  (1, 4, 12, 13),
  (1, 4, 12, 14),
  (1, 6, 0, 1),
  (1, 6, 0, 4),
  (1, 6, 0, 5),
  (1, 6, 0, 11)
]

def keysAtPart7 : Array (Key) := #[
  (1, 6, 0, 12),
  (1, 6, 0, 14),
  (1, 6, 1, 2),
  (1, 6, 1, 3),
  (1, 6, 1, 4),
  (1, 6, 1, 5),
  (1, 6, 1, 10),
  (1, 6, 1, 11),
  (1, 6, 1, 12),
  (1, 6, 1, 13),
  (1, 6, 1, 14),
  (1, 6, 2, 4),
  (1, 6, 2, 5),
  (1, 6, 2, 11),
  (1, 6, 2, 12),
  (1, 6, 3, 4),
  (1, 6, 3, 5),
  (1, 6, 3, 11),
  (1, 6, 3, 12),
  (1, 6, 4, 5)
]

def keysAtPart8 : Array (Key) := #[
  (1, 6, 4, 9),
  (1, 6, 4, 10),
  (1, 6, 4, 11),
  (1, 6, 4, 12),
  (1, 6, 4, 13),
  (1, 6, 4, 14),
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 11),
  (1, 6, 5, 12),
  (1, 6, 5, 13),
  (1, 6, 5, 14),
  (1, 6, 9, 11),
  (1, 6, 9, 12),
  (1, 6, 10, 11),
  (1, 6, 10, 12),
  (1, 6, 11, 13),
  (1, 6, 11, 14),
  (1, 6, 12, 13),
  (1, 6, 13, 14)
]

def keysAtPart9 : Array (Key) := #[
  (1, 7, 1, 2),
  (1, 7, 1, 3),
  (1, 7, 1, 6),
  (1, 7, 2, 3),
  (1, 7, 2, 4),
  (1, 7, 2, 5),
  (1, 7, 2, 6),
  (1, 7, 2, 9),
  (1, 7, 2, 10),
  (1, 7, 2, 12),
  (1, 7, 2, 13),
  (1, 7, 2, 14),
  (1, 7, 3, 4),
  (1, 7, 3, 5),
  (1, 7, 3, 6),
  (1, 7, 3, 9),
  (1, 7, 3, 10),
  (1, 7, 3, 12),
  (1, 7, 3, 13),
  (1, 7, 3, 14)
]

def keysAtPart10 : Array (Key) := #[
  (1, 7, 4, 6),
  (1, 7, 4, 9),
  (1, 7, 4, 10),
  (1, 7, 6, 9),
  (1, 7, 6, 10),
  (1, 7, 6, 11),
  (1, 7, 6, 12),
  (1, 7, 6, 13),
  (1, 7, 6, 14),
  (1, 7, 9, 10),
  (1, 7, 9, 12),
  (1, 7, 9, 13),
  (1, 7, 9, 14),
  (1, 7, 10, 12),
  (1, 7, 10, 13),
  (1, 8, 1, 2),
  (1, 8, 1, 3),
  (1, 8, 1, 6),
  (1, 8, 1, 9),
  (1, 8, 1, 10)
]

def keysAtPart11 : Array (Key) := #[
  (1, 8, 2, 4),
  (1, 8, 2, 5),
  (1, 8, 2, 7),
  (1, 8, 2, 9),
  (1, 8, 2, 11),
  (1, 8, 2, 14),
  (1, 8, 3, 4),
  (1, 8, 3, 5),
  (1, 8, 3, 7),
  (1, 8, 3, 9),
  (1, 8, 3, 11),
  (1, 8, 3, 14),
  (1, 8, 4, 6),
  (1, 8, 4, 9),
  (1, 8, 4, 10),
  (1, 8, 5, 6),
  (1, 8, 5, 9),
  (1, 8, 5, 10),
  (1, 8, 6, 7),
  (1, 8, 6, 9)
]

def keysAtPart12 : Array (Key) := #[
  (1, 8, 6, 11),
  (1, 8, 6, 14),
  (1, 8, 7, 9),
  (1, 8, 7, 10),
  (1, 8, 9, 10),
  (1, 8, 9, 11),
  (1, 8, 9, 14),
  (1, 8, 10, 11),
  (1, 8, 10, 14),
  (1, 9, 2, 4),
  (1, 9, 2, 7),
  (1, 9, 2, 8),
  (1, 9, 2, 10),
  (1, 9, 2, 11),
  (1, 9, 2, 12),
  (1, 9, 2, 13),
  (1, 9, 2, 14),
  (1, 9, 4, 6),
  (1, 9, 4, 8),
  (1, 9, 4, 10)
]

def keysAtPart13 : Array (Key) := #[
  (1, 9, 4, 13),
  (1, 9, 4, 14),
  (1, 9, 6, 7),
  (1, 9, 6, 8),
  (1, 9, 6, 10),
  (1, 9, 6, 11),
  (1, 9, 6, 12),
  (1, 9, 6, 13),
  (1, 9, 6, 14),
  (1, 9, 7, 8),
  (1, 9, 7, 10),
  (1, 9, 7, 13),
  (1, 9, 7, 14),
  (1, 9, 8, 10),
  (1, 9, 8, 11),
  (1, 9, 8, 12),
  (1, 9, 10, 11),
  (1, 9, 10, 12),
  (1, 9, 10, 13),
  (1, 9, 10, 14)
]

def keysAtPart14 : Array (Key) := #[
  (1, 9, 11, 13),
  (1, 9, 11, 14),
  (1, 9, 12, 13),
  (1, 9, 12, 14),
  (1, 10, 0, 6),
  (1, 10, 3, 4),
  (1, 10, 3, 5),
  (1, 10, 3, 6),
  (1, 10, 3, 11),
  (1, 10, 3, 12),
  (1, 10, 4, 5),
  (1, 10, 4, 6),
  (1, 10, 4, 7),
  (1, 10, 4, 8),
  (1, 10, 4, 11),
  (1, 10, 4, 13),
  (1, 10, 4, 14),
  (1, 10, 5, 6),
  (1, 10, 5, 7),
  (1, 10, 5, 8)
]

def keysAtPart15 : Array (Key) := #[
  (1, 10, 5, 11),
  (1, 10, 5, 13),
  (1, 10, 5, 14),
  (1, 10, 6, 7),
  (1, 10, 6, 8),
  (1, 10, 6, 11),
  (1, 10, 6, 12),
  (1, 10, 6, 13),
  (1, 10, 6, 14),
  (1, 10, 7, 8),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 7, 13),
  (1, 10, 7, 14),
  (1, 10, 8, 11),
  (1, 10, 8, 12),
  (1, 10, 11, 13),
  (1, 10, 11, 14),
  (1, 10, 12, 13),
  (1, 10, 12, 14)
]

def keysAtPart16 : Array (Key) := #[
  (1, 12, 0, 2),
  (1, 12, 0, 5),
  (1, 12, 0, 8),
  (1, 12, 0, 11),
  (1, 12, 0, 13),
  (1, 12, 0, 14),
  (1, 12, 1, 2),
  (1, 12, 2, 3),
  (1, 12, 2, 5),
  (1, 12, 2, 8),
  (1, 12, 2, 9),
  (1, 12, 2, 10),
  (1, 12, 2, 11),
  (1, 12, 2, 13),
  (1, 12, 2, 14),
  (1, 12, 3, 5),
  (1, 12, 3, 8),
  (1, 12, 3, 11),
  (1, 12, 3, 13),
  (1, 12, 3, 14)
]

def keysAtPart17 : Array (Key) := #[
  (1, 12, 5, 9),
  (1, 12, 8, 9),
  (1, 12, 9, 11),
  (1, 12, 9, 13),
  (1, 12, 9, 14),
  (1, 13, 1, 2),
  (1, 13, 1, 3),
  (1, 13, 1, 6),
  (1, 13, 1, 7),
  (1, 13, 1, 9),
  (1, 13, 1, 10),
  (1, 13, 1, 11),
  (1, 13, 1, 12),
  (1, 13, 2, 4),
  (1, 13, 2, 5),
  (1, 13, 2, 7),
  (1, 13, 2, 11),
  (1, 13, 3, 4),
  (1, 13, 3, 5),
  (1, 13, 3, 7)
]

def keysAtPart18 : Array (Key) := #[
  (1, 13, 3, 11),
  (1, 13, 4, 6),
  (1, 13, 4, 7),
  (1, 13, 4, 9),
  (1, 13, 4, 10),
  (1, 13, 4, 11),
  (1, 13, 4, 12),
  (1, 13, 5, 6),
  (1, 13, 5, 9),
  (1, 13, 5, 10),
  (1, 13, 5, 12),
  (1, 13, 6, 7),
  (1, 13, 6, 11),
  (1, 13, 7, 9),
  (1, 13, 7, 10),
  (1, 13, 7, 12),
  (1, 13, 9, 11),
  (1, 13, 10, 11),
  (1, 13, 11, 12),
  (1, 14, 2, 4)
]

def keysAtPart19 : Array (Key) := #[
  (1, 14, 2, 5),
  (1, 14, 2, 7),
  (1, 14, 2, 11),
  (1, 14, 3, 4),
  (1, 14, 3, 5),
  (1, 14, 3, 7),
  (1, 14, 3, 9),
  (1, 14, 3, 11),
  (1, 14, 4, 6),
  (1, 14, 4, 7),
  (1, 14, 4, 9),
  (1, 14, 4, 10),
  (1, 14, 4, 11),
  (1, 14, 4, 12),
  (1, 14, 5, 6),
  (1, 14, 5, 9),
  (1, 14, 5, 10),
  (1, 14, 5, 12),
  (1, 14, 6, 7),
  (1, 14, 6, 11)
]

def keysAtPart20 : Array (Key) := #[
  (1, 14, 7, 9),
  (1, 14, 7, 10),
  (1, 14, 7, 11),
  (1, 14, 7, 12),
  (1, 14, 9, 10),
  (1, 14, 9, 11),
  (1, 14, 9, 12),
  (1, 14, 10, 11),
  (1, 14, 11, 12),
  (2, 1613, 0, 0),
  (2, 30541, 0, 0),
  (2, 25934, 0, 0),
  (2, 30028, 0, 0),
  (2, 1673, 0, 0),
  (2, 541, 0, 0),
  (2, 26460, 0, 0),
  (2, 26446, 0, 0),
  (2, 26505, 0, 0),
  (2, 717, 0, 0),
  (2, 22093, 0, 0)
]

def keysAtPart21 : Array (Key) := #[
  (2, 14156, 0, 0),
  (2, 7817, 0, 0),
  (2, 1628, 0, 0),
  (2, 7821, 0, 0),
  (2, 3741, 0, 0),
  (2, 7837, 0, 0),
  (2, 7819, 0, 0),
  (2, 10125, 0, 0),
  (2, 9805, 0, 0),
  (2, 5452, 0, 0),
  (2, 25946, 0, 0),
  (2, 26527, 0, 0),
  (2, 1631, 0, 0),
  (2, 25886, 0, 0),
  (2, 25420, 0, 0),
  (2, 4940, 0, 0),
  (2, 25882, 0, 0),
  (2, 26511, 0, 0),
  (2, 26507, 0, 0),
  (2, 26571, 0, 0)
]

def keysAtPart22 : Array (Key) := #[
  (2, 1118, 0, 0),
  (2, 22111, 0, 0),
  (2, 22095, 0, 0),
  (2, 1624, 0, 0),
  (2, 24910, 0, 0),
  (2, 5711, 0, 0),
  (2, 7833, 0, 0),
  (2, 7306, 0, 0),
  (2, 26459, 0, 0),
  (2, 32667, 0, 0),
  (2, 32543, 0, 0),
  (2, 30029, 0, 0),
  (2, 5663, 0, 0),
  (2, 7707, 0, 0),
  (2, 26782, 0, 0),
  (2, 13133, 0, 0),
  (2, 1869, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 220 then (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 160 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else keysAtPart7[i-140]?.getD (3,0,0,0))) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0))))) else (if i < 340 then (if i < 280 then (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0))) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else keysAtPart16[i-320]?.getD (3,0,0,0)))) else (if i < 400 then (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0))) else (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else (if i < 440 then keysAtPart21[i-420]?.getD (3,0,0,0) else keysAtPart22[i-440]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(184, 215), (192, 217), (200, 223), (201, 229), (202, 231), (456, 0)],
  [(3, 5), (7, 7), (19, 13), (24, 17), (25, 21), (26, 27), (27, 29), (416, 0)],
  [(0, 5), (4, 7), (8, 13), (9, 17), (10, 21), (11, 27), (12, 29), (416, 0)],
  [(189, 215), (197, 217), (206, 223), (210, 229), (213, 231), (456, 0)],
  [(1, 5), (5, 7), (13, 13), (14, 17), (15, 21), (16, 27), (17, 29), (416, 0)],
  [(320, 361), (326, 363), (327, 367), (329, 377), (330, 379), (331, 381), (333, 387), (334, 389), (439, 0)],
  [(383, 427), (389, 435), (426, 0)],
  [(383, 429), (384, 431), (385, 435), (386, 439), (387, 443), (412, 0)],
  [(415, 430), (464, 427), (395, 439), (396, 441), (426, 0)],
  [(382, 425), (392, 429), (407, 441), (452, 0)],
  [(464, 427), (466, 443), (465, 434), (381, 425), (389, 429), (401, 441), (452, 0)],
  [(393, 429), (397, 431), (403, 435), (406, 439), (408, 443), (412, 0)],
  [(468, 445), (384, 427), (396, 441), (426, 0)],
  [(468, 445), (469, 431), (412, 428), (391, 441), (463, 0)],
  [(249, 279), (251, 287), (252, 291), (255, 297), (256, 299), (436, 0)],
  [(2, 5), (6, 7), (18, 13), (20, 17), (21, 21), (22, 27), (23, 29), (416, 0)],
  [(458, 23), (459, 9), (460, 235), (461, 11), (472, 15), (187, 215), (195, 217), (203, 223), (209, 231), (211, 237), (212, 239), (451, 0)],
  [(253, 275), (265, 283), (274, 287), (276, 291), (280, 297), (281, 299), (411, 0)],
  [(468, 445), (387, 427), (405, 439), (466, 0)],
  [(219, 243), (234, 249), (237, 251), (243, 255), (244, 259), (247, 263), (248, 269), (429, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(216, 243), (226, 249), (227, 251), (228, 255), (229, 259), (230, 263), (231, 269), (429, 0)],
  [(139, 181), (147, 183), (153, 185), (157, 187), (162, 189), (172, 199), (174, 201), (176, 207), (177, 209), (431, 0)],
  [(138, 181), (145, 183), (152, 185), (156, 187), (159, 189), (166, 199), (167, 201), (170, 207), (171, 209), (431, 0)],
  [(409, 204), (140, 181), (154, 185), (158, 187), (173, 199), (175, 201), (431, 0)],
  [(217, 243), (232, 249), (235, 251), (238, 255), (239, 259), (240, 263), (241, 269), (429, 0)],
  [(215, 243), (220, 249), (221, 251), (222, 255), (223, 259), (224, 263), (225, 269), (429, 0)],
  [(476, 261), (218, 243), (233, 249), (236, 251), (242, 255), (245, 263), (246, 269), (435, 0)],
  [(468, 445), (385, 427), (389, 429), (400, 439), (401, 441), (402, 443), (453, 0)],
  [(34, 31), (42, 37), (62, 45), (70, 49), (74, 51), (76, 53), (424, 0)],
  [(44, 41), (49, 43), (59, 53), (60, 55), (438, 0)],
  [(28, 41), (29, 43), (31, 53), (32, 55), (438, 0)],
  [(29, 31), (36, 37), (49, 45), (50, 49), (51, 51), (52, 53), (424, 0)],
  [(138, 181), (145, 183), (156, 187), (159, 189), (166, 199), (167, 201), (168, 203), (169, 205), (170, 207), (171, 209), (449, 0)],
  [(322, 361), (329, 365), (336, 367), (341, 379), (418, 0)],
  [(473, 229), (190, 215), (198, 217), (207, 223), (214, 231), (456, 0)],
  [(296, 309), (302, 311), (308, 313), (317, 323), (319, 325), (417, 0)],
  [(295, 309), (318, 325), (417, 0)],
  [(493, 327), (446, 316), (293, 309), (315, 325), (417, 0)],
  [(476, 261), (477, 247), (481, 253), (482, 245), (483, 259), (136, 183), (137, 189), (138, 191), (139, 203), (140, 205), (141, 209), (428, 0)],
  [(495, 181), (39, 37), (52, 43), (67, 49), (71, 51), (422, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(495, 181), (46, 41), (72, 55), (438, 0)],
  [(495, 181), (35, 37), (43, 43), (45, 49), (46, 51), (422, 0)],
  [(495, 181), (496, 53), (498, 41), (497, 51), (438, 54), (40, 37), (68, 49), (422, 0)],
  [(495, 181), (258, 279), (263, 283), (440, 0)],
  [(252, 275), (264, 283), (273, 287), (278, 297), (279, 299), (444, 0)],
  [(495, 181), (501, 291), (440, 278), (500, 287), (260, 297), (261, 299), (411, 0)],
  [(107, 123), (118, 137), (120, 145), (121, 147), (122, 149), (488, 0)],
  [(101, 121), (106, 125), (107, 135), (108, 139), (109, 143), (110, 145), (471, 0)],
  [(106, 123), (111, 135), (112, 137), (113, 141), (114, 143), (115, 145), (116, 147), (117, 149), (414, 0)],
  [(29, 31), (36, 37), (50, 49), (503, 135), (505, 125), (436, 138), (123, 137), (126, 141), (128, 147), (129, 149), (414, 0)],
  [(324, 361), (333, 365), (338, 367), (343, 379), (418, 0)],
  [(460, 235), (473, 229), (491, 237), (191, 215), (199, 217), (208, 223), (455, 0)],
  [(468, 445), (390, 429), (395, 431), (400, 435), (404, 441), (405, 443), (434, 0)],
  [(347, 393), (361, 399), (367, 401), (371, 405), (372, 413), (420, 0)],
  [(476, 261), (477, 247), (481, 253), (482, 245), (483, 259), (149, 183), (164, 189), (170, 191), (176, 203), (178, 205), (179, 209), (428, 0)],
  [(510, 403), (511, 207), (351, 393), (356, 395), (360, 397), (365, 399), (376, 409), (377, 411), (378, 415), (441, 0)],
  [(350, 393), (364, 399), (369, 401), (374, 405), (377, 413), (420, 0)],
  [(510, 403), (511, 207), (513, 411), (348, 393), (355, 395), (359, 397), (362, 399), (373, 409), (375, 415), (441, 0)],
  [(510, 403), (511, 207), (513, 411), (514, 405), (420, 400), (354, 395), (358, 397), (368, 409), (370, 415), (441, 0)],
  [(468, 445), (490, 377), (507, 387), (509, 439), (484, 435), (453, 426), (412, 430), (384, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(457, 219), (460, 235), (473, 229), (474, 293), (491, 237), (508, 239), (47, 41), (65, 47), (75, 57), (455, 216), (447, 220), (193, 0)],
  [(495, 181), (511, 207), (488, 43), (486, 45), (487, 31), (497, 51), (424, 0)],
  [(495, 181), (511, 207), (35, 41), (36, 43), (39, 53), (40, 55), (438, 0)],
  [(323, 361), (332, 365), (337, 367), (342, 379), (418, 0)],
  [(321, 361), (328, 365), (335, 367), (340, 379), (418, 0)],
  [(495, 181), (511, 207), (478, 203), (422, 204), (480, 188), (163, 0)],
  [(509, 439), (511, 207), (382, 425), (387, 427), (392, 429), (399, 433), (407, 441), (432, 0)],
  [(468, 445), (509, 439), (511, 207), (464, 427), (478, 203), (522, 182), (148, 205), (523, 443), (465, 434), (381, 425), (389, 429), (398, 433), (401, 441), (432, 0)],
  [(510, 403), (511, 207), (513, 411), (512, 413), (515, 398), (353, 395), (357, 397), (363, 409), (366, 415), (442, 0)],
  [(468, 445), (490, 377), (507, 387), (509, 439), (510, 403), (511, 207), (513, 411), (520, 383), (521, 371), (467, 134), (111, 125), (120, 145), (489, 191), (478, 203), (524, 208), (150, 183), (165, 189), (525, 392), (345, 395), (346, 397), (349, 409), (352, 415), (419, 0)],
  [(510, 403), (511, 207), (513, 411), (150, 183), (165, 189), (171, 191), (177, 203), (525, 392), (345, 395), (346, 397), (349, 409), (352, 415), (419, 0)],
  [(460, 235), (473, 229), (491, 237), (180, 215), (181, 217), (182, 223), (455, 0)],
  [(495, 181), (511, 207), (527, 209), (285, 309), (286, 311), (287, 313), (288, 323), (289, 325), (417, 0)],
  [(495, 181), (511, 207), (527, 209), (529, 307), (492, 329), (493, 327), (502, 316), (293, 309), (315, 325), (417, 0)],
  [(495, 181), (511, 207), (527, 209), (530, 322), (492, 329), (294, 309), (314, 317), (316, 327), (421, 0)],
  [(495, 181), (511, 207), (527, 209), (252, 275), (273, 287), (278, 297), (279, 299), (529, 307), (492, 329), (531, 310), (299, 317), (301, 327), (444, 0)],
  [(495, 181), (511, 207), (527, 209), (84, 67), (89, 79), (90, 81), (443, 0)],
  [(495, 181), (511, 207), (80, 63), (84, 71), (85, 83), (86, 85), (87, 89), (427, 0)],
  [(83, 63), (92, 71), (96, 77), (99, 87), (100, 89), (423, 0)],
  [(82, 63), (91, 71), (95, 77), (97, 87), (98, 89), (423, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(511, 207), (527, 209), (143, 183), (155, 189), (156, 191), (157, 203), (480, 0)],
  [(511, 207), (527, 209), (146, 183), (161, 189), (167, 191), (174, 203), (175, 205), (409, 0)],
  [(511, 207), (527, 209), (142, 183), (151, 189), (152, 191), (153, 203), (154, 205), (409, 0)],
  [(510, 403), (511, 207), (513, 411), (525, 392), (345, 395), (346, 397), (349, 409), (352, 415), (419, 0)],
  [(110, 123), (125, 137), (134, 147), (135, 149), (425, 0)],
  [(495, 181), (511, 207), (527, 209), (535, 85), (536, 83), (538, 201), (539, 185), (284, 301), (297, 311), (303, 315), (304, 317), (305, 323), (306, 325), (307, 327), (308, 329), (540, 188), (155, 187), (160, 199), (163, 205), (437, 70), (533, 0)],
  [(511, 207), (527, 209), (101, 121), (107, 135), (108, 139), (109, 143), (110, 145), (504, 275), (501, 291), (502, 282), (500, 287), (257, 279), (267, 297), (268, 299), (433, 0)],
  [(527, 209), (538, 201), (109, 123), (124, 137), (131, 145), (132, 147), (133, 149), (519, 37), (518, 0)],
  [(292, 309), (298, 311), (303, 313), (309, 317), (310, 323), (311, 325), (312, 327), (313, 329), (413, 0)],
  [(509, 439), (511, 207), (527, 209), (381, 425), (385, 427), (389, 429), (398, 433), (401, 441), (432, 0)],
  [(509, 439), (45, 41), (50, 43), (63, 47), (69, 57), (70, 59), (470, 0)],
  [(509, 439), (511, 207), (527, 209), (546, 435), (523, 443), (412, 430), (380, 425), (384, 427), (394, 433), (432, 0)],
  [(468, 445), (509, 439), (511, 207), (527, 209), (548, 428), (379, 425), (383, 427), (388, 433), (445, 0)],
  [(509, 439), (527, 209), (542, 182), (144, 189), (148, 205), (523, 443), (546, 435), (549, 440), (391, 429), (396, 431), (412, 0)],
  [(509, 439), (391, 429), (396, 431), (401, 435), (407, 443), (412, 0)],
  [(325, 361), (334, 365), (339, 367), (344, 379), (418, 0)],
  [(33, 31), (41, 37), (61, 45), (69, 49), (73, 51), (75, 53), (77, 55), (541, 0)],
  [(552, 389), (40, 37), (48, 41), (53, 43), (66, 47), (68, 49), (72, 51), (77, 57), (78, 59), (526, 0)],
  [(552, 389), (39, 37), (47, 41), (52, 43), (65, 47), (67, 49), (71, 51), (75, 57), (76, 59), (526, 0)],
  [(34, 31), (42, 37), (62, 45), (70, 49), (74, 51), (76, 53), (78, 55), (541, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(552, 389), (37, 37), (44, 41), (49, 43), (56, 47), (57, 49), (58, 51), (61, 57), (62, 59), (526, 0)],
  [(552, 389), (554, 55), (555, 53), (557, 45), (425, 30), (28, 41), (29, 43), (30, 47), (526, 0)],
  [(490, 377), (507, 387), (509, 439), (521, 371), (552, 389), (46, 41), (51, 43), (64, 47), (71, 53), (72, 55), (73, 57), (74, 59), (462, 365), (470, 434), (484, 0)],
  [(28, 31), (35, 37), (44, 45), (45, 49), (46, 51), (47, 53), (48, 55), (541, 0)],
  [(468, 445), (490, 377), (507, 387), (509, 439), (520, 383), (521, 371), (551, 441), (552, 389), (110, 123), (115, 125), (120, 135), (125, 137), (131, 143), (134, 147), (135, 149), (553, 57), (556, 59), (560, 41), (475, 443), (554, 55), (555, 53), (559, 51), (462, 365), (484, 435), (516, 428), (547, 49), (383, 427), (558, 36), (36, 43), (38, 47), (426, 0)],
  [(468, 445), (509, 439), (551, 441), (392, 443), (463, 0)],
  [(468, 445), (509, 439), (511, 207), (527, 209), (551, 441), (381, 425), (385, 427), (398, 433), (546, 204), (445, 188), (163, 0)],
  [(527, 209), (538, 201), (145, 183), (156, 187), (166, 199), (519, 0)],
  [(551, 441), (35, 41), (36, 43), (38, 47), (41, 57), (42, 59), (564, 191), (562, 429), (548, 204), (148, 183), (163, 189), (540, 0)],
  [(551, 441), (144, 189), (145, 191), (147, 203), (148, 205), (549, 0)],
  [(551, 441), (286, 307), (297, 313), (299, 317), (301, 327), (302, 329), (549, 188), (543, 198), (160, 0)],
  [(538, 201), (551, 441), (561, 145), (101, 121), (107, 135), (108, 139), (109, 143), (504, 275), (550, 313), (567, 311), (549, 188), (537, 187), (160, 199), (531, 282), (257, 279), (263, 287), (264, 291), (267, 297), (268, 299), (433, 0)],
  [(101, 123), (102, 137), (103, 143), (104, 147), (105, 149), (558, 0)],
  [(495, 181), (511, 207), (527, 209), (538, 201), (551, 441), (550, 313), (549, 188), (155, 187), (160, 199), (492, 329), (529, 307), (531, 310), (299, 317), (301, 327), (502, 0)],
  [(561, 145), (257, 279), (263, 287), (264, 291), (267, 297), (268, 299), (506, 0)],
  [(495, 181), (511, 207), (527, 209), (535, 85), (536, 83), (538, 201), (539, 185), (551, 441), (566, 183), (565, 37), (550, 313), (563, 435), (568, 123), (523, 443), (549, 188), (496, 53), (547, 49), (155, 187), (160, 199), (437, 70), (499, 42), (534, 67), (544, 143), (81, 63), (88, 77), (90, 81), (93, 87), (94, 89), (51, 51), (54, 57), (55, 59), (569, 121), (571, 283), (532, 291), (570, 274), (249, 279), (251, 287), (255, 297), (256, 299), (430, 0)],
  [(457, 219), (473, 229), (491, 237), (508, 239), (528, 213), (517, 214), (448, 216), (183, 0)],
  [(457, 219), (460, 235), (473, 229), (491, 237), (508, 239), (521, 371), (528, 213), (573, 222), (186, 215), (194, 217), (205, 233), (450, 0)],
  [(272, 285), (279, 291), (283, 295), (574, 230), (188, 215), (204, 223), (517, 0)],
  [(460, 235), (473, 229), (491, 237), (188, 215), (196, 217), (204, 223), (455, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(254, 275), (266, 283), (275, 287), (277, 291), (282, 297), (283, 299), (411, 0)],
  [(511, 207), (527, 209), (561, 145), (566, 183), (478, 203), (479, 191), (480, 188), (572, 204), (163, 0)],
  [(566, 183), (578, 142), (114, 125), (489, 191), (540, 188), (572, 204), (163, 0)],
  [(495, 181), (511, 207), (527, 209), (535, 85), (536, 83), (538, 201), (539, 185), (561, 145), (566, 183), (576, 231), (577, 295), (578, 142), (579, 202), (109, 123), (119, 135), (124, 137), (132, 147), (133, 149), (157, 187), (172, 199), (485, 59), (488, 43), (437, 70), (487, 31), (534, 67), (544, 52), (79, 61), (81, 63), (88, 77), (89, 79), (90, 81), (93, 87), (94, 89), (574, 284), (575, 299), (250, 275), (262, 283), (269, 287), (271, 297), (411, 0)],
  [(460, 235), (473, 229), (474, 293), (491, 237), (508, 239), (545, 315), (561, 145), (576, 231), (578, 142), (286, 307), (290, 309), (300, 323), (301, 327), (302, 329), (103, 121), (124, 137), (127, 139), (130, 141), (454, 220), (185, 215), (193, 217), (410, 0)],
  [(457, 219), (460, 235), (473, 229), (474, 293), (491, 237), (495, 181), (508, 239), (511, 207), (527, 209), (528, 213), (535, 85), (536, 83), (538, 201), (539, 185), (545, 315), (561, 145), (566, 183), (576, 231), (578, 142), (579, 202), (581, 311), (103, 121), (109, 123), (114, 125), (124, 137), (127, 139), (130, 141), (132, 147), (133, 149), (157, 187), (172, 199), (437, 70), (492, 329), (529, 307), (534, 67), (79, 61), (81, 63), (88, 77), (89, 79), (90, 81), (93, 87), (94, 89), (494, 312), (448, 216), (291, 309), (193, 221), (454, 0)],
  [(581, 311), (582, 322), (294, 309), (305, 313), (314, 317), (317, 329), (421, 0)],
  [(495, 181), (511, 207), (527, 209), (538, 201), (579, 202), (581, 311), (583, 326), (157, 187), (172, 199), (307, 313), (316, 323), (493, 0)],
  [(457, 219), (460, 235), (473, 229), (491, 237), (508, 239), (521, 371), (528, 213), (576, 231), (578, 142), (186, 215), (194, 217), (205, 233), (119, 135), (450, 0)],
  [(495, 181), (511, 207), (527, 209), (538, 201), (566, 183), (579, 202), (45, 41), (50, 43), (67, 53), (68, 55), (157, 187), (172, 199), (438, 0)],
  [(585, 223), (586, 49), (580, 290), (252, 275), (259, 279), (270, 285), (278, 297), (279, 299), (584, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 517 then (if i < 477 then hintsAtPart0[i-457]?.getD [] else (if i < 497 then hintsAtPart1[i-477]?.getD [] else hintsAtPart2[i-497]?.getD [])) else (if i < 557 then (if i < 537 then hintsAtPart3[i-517]?.getD [] else hintsAtPart4[i-537]?.getD []) else (if i < 577 then hintsAtPart5[i-557]?.getD [] else hintsAtPart6[i-577]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (457+i)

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
theorem allSeedsChunk448 : (List.range' 448 9).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 457) : testSeed i = true := by
  have partition : List.range 457 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 9) := by decide +kernel
  have all : (List.range 457).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448]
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
theorem allRupChunk108 : (List.range' 108 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk120 : (List.range' 120 11).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 131) : testRup i = true := by
  have partition : List.range 131 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 11) := by decide +kernel
  have all : (List.range 131).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 457 587 allSeeds
  · intro j lo hi
    have check := allRup (j-457) (by omega)
    have e : 457+(j-457) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29912_aux

theorem PEqualNP.Outside.L_lib_29912 :
    let N : List (List ℕ) := [[1, 9], [2, 4], [4, 6], [2, 10], [5, 6], [6, 11], [7, 8], [0, 8], [0, 13], [1, 3], [1, 2], [7, 12], [6, 7], [0, 14], [0, 1]]
    ∀ M : List (List ℕ), M.length = 15 →
      (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 5 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29912_aux.verified M hM
