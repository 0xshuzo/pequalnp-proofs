import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29957_aux
def base : List (List ℕ) := [[1, 6], [2, 10], [3, 7], [4, 5], [5, 8], [8, 13], [1, 9], [3, 12], [0, 1], [1, 2], [2, 11], [2, 3], [3, 4], [0, 8]]
def n : ℕ := 14
def s : ℕ := 6
def t : ℕ := 7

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
  [5, 7],
  [5, 11],
  [5, 21],
  [5, 23],
  [5, 27],
  [7, 9],
  [7, 17],
  [7, 19],
  [7, 21],
  [7, 23],
  [7, 25],
  [9, 11],
  [9, 21],
  [9, 23],
  [9, 27],
  [11, 17],
  [11, 19],
  [11, 21],
  [11, 23],
  [11, 25]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [17, 19],
  [17, 21],
  [17, 23],
  [17, 27],
  [19, 21],
  [19, 23],
  [19, 27],
  [21, 23],
  [21, 25],
  [21, 27],
  [23, 25],
  [25, 27],
  [29, 35],
  [29, 37],
  [29, 39],
  [29, 41],
  [29, 43],
  [29, 45],
  [29, 47],
  [29, 51]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [29, 53],
  [29, 55],
  [35, 37],
  [35, 39],
  [35, 41],
  [35, 43],
  [35, 45],
  [35, 47],
  [35, 51],
  [35, 53],
  [37, 39],
  [37, 41],
  [37, 47],
  [37, 51],
  [37, 55],
  [39, 41],
  [39, 43],
  [39, 45],
  [39, 47],
  [39, 51]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [39, 53],
  [39, 55],
  [41, 43],
  [41, 45],
  [41, 51],
  [41, 53],
  [41, 55],
  [43, 47],
  [43, 51],
  [43, 55],
  [45, 47],
  [45, 51],
  [45, 55],
  [47, 51],
  [47, 53],
  [47, 55],
  [51, 53],
  [51, 55],
  [53, 55],
  [57, 59]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [57, 65],
  [57, 73],
  [57, 77],
  [57, 79],
  [57, 81],
  [59, 65],
  [59, 67],
  [59, 73],
  [59, 75],
  [59, 77],
  [59, 79],
  [59, 81],
  [59, 83],
  [65, 67],
  [65, 75],
  [65, 77],
  [65, 79],
  [65, 83],
  [67, 73],
  [67, 77]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [67, 79],
  [67, 81],
  [73, 75],
  [73, 77],
  [73, 79],
  [73, 83],
  [75, 77],
  [75, 79],
  [77, 79],
  [77, 81],
  [77, 83],
  [79, 81],
  [79, 83],
  [81, 83],
  [85, 87],
  [85, 89],
  [85, 99],
  [85, 101],
  [85, 103],
  [85, 105]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [85, 107],
  [85, 109],
  [85, 111],
  [87, 89],
  [87, 99],
  [87, 103],
  [87, 105],
  [87, 109],
  [87, 111],
  [89, 97],
  [89, 101],
  [89, 103],
  [89, 105],
  [89, 107],
  [89, 111],
  [97, 99],
  [97, 103],
  [97, 105],
  [97, 109],
  [99, 101]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [99, 103],
  [99, 105],
  [99, 107],
  [99, 111],
  [101, 103],
  [101, 105],
  [101, 109],
  [101, 111],
  [103, 105],
  [103, 107],
  [103, 109],
  [103, 111],
  [105, 107],
  [105, 109],
  [105, 111],
  [107, 109],
  [107, 111],
  [109, 111],
  [141, 143],
  [141, 145]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [141, 147],
  [141, 149],
  [141, 153],
  [141, 155],
  [141, 161],
  [141, 163],
  [141, 165],
  [143, 145],
  [143, 149],
  [143, 155],
  [143, 159],
  [143, 161],
  [143, 165],
  [145, 147],
  [145, 149],
  [145, 153],
  [145, 155],
  [145, 161],
  [145, 163],
  [145, 165]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [147, 149],
  [147, 155],
  [147, 159],
  [147, 161],
  [147, 165],
  [149, 153],
  [149, 159],
  [149, 161],
  [149, 163],
  [153, 155],
  [153, 159],
  [153, 161],
  [153, 165],
  [155, 159],
  [155, 161],
  [155, 163],
  [159, 161],
  [159, 163],
  [159, 165],
  [161, 163]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [161, 165],
  [163, 165],
  [229, 237],
  [231, 237],
  [231, 243],
  [231, 245],
  [231, 247],
  [231, 251],
  [235, 237],
  [235, 243],
  [235, 245],
  [235, 247],
  [237, 239],
  [237, 243],
  [237, 245],
  [237, 247],
  [237, 249],
  [237, 251],
  [243, 245],
  [243, 247]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [243, 251],
  [245, 247],
  [245, 251],
  [247, 251],
  [253, 261],
  [253, 267],
  [253, 269],
  [253, 277],
  [259, 261],
  [259, 267],
  [259, 269],
  [259, 277],
  [261, 263],
  [261, 265],
  [261, 267],
  [261, 273],
  [261, 275],
  [261, 277],
  [261, 279],
  [263, 267]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [263, 269],
  [263, 277],
  [265, 267],
  [265, 269],
  [265, 277],
  [267, 269],
  [267, 273],
  [267, 275],
  [267, 279],
  [269, 273],
  [269, 275],
  [269, 277],
  [269, 279],
  [273, 277],
  [275, 277],
  [277, 279],
  [281, 289],
  [281, 293],
  [281, 295],
  [281, 297]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [281, 299],
  [281, 305],
  [287, 289],
  [287, 293],
  [287, 295],
  [287, 297],
  [287, 299],
  [287, 305],
  [289, 291],
  [289, 293],
  [289, 299],
  [289, 307],
  [291, 293],
  [291, 295],
  [291, 297],
  [291, 299],
  [291, 305],
  [293, 295],
  [293, 297],
  [293, 305]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [293, 307],
  [295, 299],
  [295, 307],
  [297, 299],
  [297, 307],
  [299, 305],
  [299, 307],
  [305, 307],
  [309, 317],
  [309, 319],
  [309, 321],
  [309, 323],
  [309, 325],
  [309, 327],
  [309, 329],
  [309, 333],
  [309, 335],
  [317, 319],
  [317, 321],
  [317, 327]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [317, 335],
  [319, 321],
  [319, 323],
  [319, 325],
  [319, 327],
  [319, 329],
  [319, 333],
  [319, 335],
  [321, 323],
  [321, 325],
  [321, 329],
  [321, 333],
  [321, 335],
  [323, 327],
  [323, 335],
  [325, 327],
  [325, 335],
  [327, 329],
  [327, 333],
  [327, 335]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [329, 335],
  [333, 335],
  [367, 369],
  [367, 373],
  [367, 379],
  [367, 383],
  [367, 385],
  [367, 389],
  [369, 371],
  [369, 373],
  [369, 377],
  [369, 379],
  [369, 383],
  [369, 385],
  [369, 387],
  [371, 373],
  [371, 383],
  [371, 389],
  [373, 377],
  [373, 379]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [373, 383],
  [373, 385],
  [373, 387],
  [373, 389],
  [377, 379],
  [377, 383],
  [377, 385],
  [377, 389],
  [379, 383],
  [379, 385],
  [379, 387],
  [379, 389],
  [383, 385],
  [383, 387],
  [383, 389],
  [385, 387],
  [385, 389],
  [387, 389],
  [58, 64, 66, 72, 76, 78, 80, 82],
  [260, 266, 268, 272, 276]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [236, 242, 244, 250, 286, 288, 290, 294, 296, 304],
  [6, 10, 18, 20, 22, 26, 368, 372, 378, 388],
  [34, 38, 40, 46, 50, 54, 366, 372, 378, 388],
  [58, 64, 72, 76, 78, 80],
  [4, 8, 16, 18, 20, 22, 56, 66, 80, 82],
  [4, 8, 16, 18, 20, 56, 66, 78, 80, 82],
  [88, 98, 100, 108, 110, 230, 236, 242, 244, 246],
  [88, 98, 108, 140, 142, 146, 152, 158, 160, 162],
  [18, 28, 34, 36, 38, 42, 44, 50, 52, 54],
  [28, 34, 38, 40, 46, 50, 54],
  [6, 18, 20, 22, 84, 88, 98, 100, 108, 110],
  [88, 98, 108, 110, 366, 370, 376, 382, 384, 386],
  [6, 10, 18, 20, 22, 140, 144, 148, 154, 164],
  [280, 286, 290, 292, 298, 306],
  [40, 46, 50, 56, 58, 64, 66, 72, 80, 82],
  [4, 18, 20, 56, 64, 66, 72, 78, 80, 82],
  [28, 34, 40, 46, 50, 54, 86, 98, 100, 108],
  [230, 234, 236, 244, 246, 250],
  [142, 148, 154, 160, 162, 164, 308, 318, 320, 326],
  [86, 98, 100, 104, 106, 108, 308, 320, 326, 334]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [318, 322, 332, 334, 366, 372, 376, 382, 384, 386],
  [18, 20, 280, 286, 288, 290, 294, 296, 304, 306],
  [56, 58, 64, 66, 72, 76, 80, 82, 292, 298],
  [18, 22, 28, 34, 36, 38, 42, 44, 52, 54, 308, 316, 318, 322, 324, 328, 332, 334],
  [308, 318, 320, 326, 334],
  [84, 86, 98, 100, 104, 106, 108, 110, 320, 326],
  [316, 318, 322, 332, 334, 366, 376, 382, 384, 386],
  [4, 8, 16, 18, 20, 22, 24, 56, 66, 82],
  [4, 8, 16, 18, 24, 56, 66, 76, 78, 82],
  [6, 10, 18, 22, 28, 36, 42, 44, 52, 54, 140, 144, 148, 154, 160, 164],
  [84, 86, 88, 96, 100, 102, 104, 106, 108, 110],
  [56, 58, 66, 76, 78, 82, 230, 234, 238, 244, 246, 250],
  [66, 82, 366, 368, 372, 376, 382, 384, 386, 388],
  [6, 10, 20, 22, 140, 144, 148, 154, 158, 164],
  [36, 42, 44, 52, 230, 234, 236, 242, 246, 250],
  [6, 20, 22, 84, 88, 98, 100, 102, 108, 110],
  [318, 320, 326, 334, 366, 372, 378, 384, 386, 388],
  [34, 38, 42, 54, 318, 322, 328, 334, 366, 372, 376, 382, 386, 388],
  [6, 10, 18, 22, 26, 28, 36, 42, 44, 52, 368, 372, 378, 384, 388],
  [84, 86, 96, 100, 102, 104, 106, 110, 322, 332]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [34, 42, 84, 86, 96, 100, 102, 106, 108, 110, 322, 328],
  [6, 16, 18, 22, 28, 36, 38, 42, 52, 54, 84, 88, 98, 104, 108, 110],
  [36, 38, 42, 52, 88, 98, 104, 108, 140, 142, 146, 152, 158, 162],
  [6, 10, 20, 22, 26, 368, 372, 378, 382, 388],
  [20, 22, 308, 316, 318, 322, 324, 326, 332, 334],
  [88, 98, 102, 108, 140, 142, 146, 152, 160, 162],
  [6, 16, 20, 22, 26, 84, 88, 98, 102, 108, 142, 146, 152, 160, 162],
  [88, 98, 102, 108, 110, 366, 370, 376, 384, 386],
  [74, 80, 84, 86, 88, 96, 100, 104, 106, 110, 252, 260, 262, 264, 268, 272, 274, 278],
  [228, 230, 234, 238, 244, 246, 248, 250, 252, 258, 262, 266, 272, 274, 276, 278],
  [260, 266, 268, 276],
  [236, 242, 244, 246, 250, 316, 318, 322, 324, 332],
  [230, 234, 236, 244, 250, 288, 294, 296, 298, 304],
  [19, 20, 368, 372, 378, 382, 388],
  [67],
  [323],
  [111, 334, 308, 320, 326],
  [109, 332],
  [89, 332],
  [295]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [27, 56, 18, 20, 16, 80, 82, 22],
  [56, 372, 18, 20, 16, 80, 82, 368, 6, 22, 388, 378],
  [57],
  [23, 76, 78, 82],
  [333],
  [379, 82],
  [289],
  [305],
  [27, 76, 78, 82],
  [16, 82, 18, 378, 20, 368, 22, 372, 6, 388],
  [17, 6, 368, 20, 22, 372, 378, 388, 382],
  [83],
  [110, 102, 386, 370, 376, 384, 366],
  [53],
  [145, 308, 318, 320, 326],
  [165, 98, 102],
  [319, 106, 98, 100, 86, 104],
  [45],
  [43],
  [37]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [325],
  [317],
  [163, 20, 22, 6, 10],
  [47, 18],
  [386, 388, 110, 384, 366, 102, 326, 318, 334, 320, 98],
  [388, 384, 6, 22, 26, 18, 28, 10, 110, 366, 102, 326, 318, 334, 320, 98],
  [384, 366, 110, 98, 102, 6, 22, 26, 18, 28, 10, 326, 318, 334, 320],
  [81, 244, 250, 234, 246, 238, 230],
  [41, 18],
  [77, 46, 50, 40],
  [367, 19],
  [385, 19],
  [383, 102, 110, 98],
  [6, 22, 18, 20, 368, 372, 388, 382],
  [22, 20, 18, 368, 372, 388, 382],
  [21, 368, 28, 388, 384, 372],
  [299, 20, 18],
  [297],
  [247, 298],
  [59, 4, 18, 20]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [293, 20, 18],
  [155, 98, 38, 104],
  [140, 104, 146, 38, 98, 18, 10, 22, 6, 20, 144, 164],
  [369, 110],
  [103, 320, 308, 326],
  [373, 110, 102],
  [23, 80, 64],
  [110, 102, 18, 20, 22, 388],
  [39, 86, 100, 98],
  [335, 164, 318, 10, 146, 98, 18, 38, 22, 6, 20, 104],
  [377, 22, 20, 18],
  [372, 98, 10, 146, 318, 18, 38, 22, 6, 20, 164, 382, 368],
  [98, 318, 10, 146, 164, 18, 38, 22, 6, 20, 382, 368],
  [99],
  [102, 110, 18, 20, 22],
  [7],
  [110, 20, 18, 22],
  [10, 144, 22, 20, 18, 382, 368],
  [11],
  [368, 382, 22, 20, 18]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [335, 20, 22, 18],
  [382, 20, 22, 18],
  [20, 18, 22],
  [383, 46, 40, 21],
  [50, 18, 16, 4, 24, 8],
  [105, 328, 34],
  [161, 104, 38],
  [319, 18, 22],
  [388, 372, 334, 328, 18, 22, 368],
  [110, 334, 328, 18, 22],
  [389, 334, 318],
  [372, 334, 328, 18, 22],
  [334, 328, 18, 22],
  [142, 162, 38, 104, 308, 326, 320, 318],
  [143, 18, 22],
  [335, 154, 18, 22, 164],
  [334, 18, 22],
  [18, 22],
  [143, 22],
  [148, 140, 154, 22, 164, 326, 320, 318, 308]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [140, 326, 22, 164, 154, 320, 318, 308],
  [335, 164, 154, 22],
  [308, 320, 334, 22, 326],
  [373, 318, 334],
  [320, 326, 334, 22],
  [326, 334, 22],
  [382, 334, 22],
  [141, 102, 22, 84],
  [153, 22],
  [147, 22],
  [263],
  [80, 100, 110, 264, 104, 106, 84, 86, 96, 260, 252, 268, 272, 274, 278],
  [246, 230, 244, 250, 234, 81],
  [247],
  [243, 81],
  [319, 22],
  [81, 250, 244],
  [85, 383],
  [102, 383, 22],
  [279]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [244, 100, 110, 81],
  [100, 104, 264, 110, 84, 260, 268, 252, 274, 272, 22],
  [102, 22, 84, 110],
  [22, 264, 110, 84, 260, 268, 252, 274, 272],
  [81, 23],
  [23],
  [382, 388, 110],
  [245],
  [250, 276, 266, 252, 272, 274, 258, 242],
  [251, 100, 110],
  [259, 84, 110],
  [265, 242, 250],
  [277, 264, 84, 110, 252, 274, 272],
  [242, 274, 84, 252, 110, 272],
  [243],
  [110, 272, 252, 274, 388],
  [111],
  [275],
  [273],
  [269]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [252],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 280 then (if i < 140 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 100 then (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []) else (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []))) else (if i < 200 then (if i < 160 then rowsAtPart7[i-140]?.getD [] else (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD [])) else (if i < 240 then (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD []) else (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD [])))) else (if i < 420 then (if i < 340 then (if i < 300 then rowsAtPart14[i-280]?.getD [] else (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD [])) else (if i < 380 then (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD []) else (if i < 400 then rowsAtPart19[i-380]?.getD [] else rowsAtPart20[i-400]?.getD []))) else (if i < 480 then (if i < 440 then rowsAtPart21[i-420]?.getD [] else (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD [])) else (if i < 520 then (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD []) else (if i < 540 then rowsAtPart26[i-520]?.getD [] else rowsAtPart27[i-540]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 3),
  (1, 0, 2, 5),
  (1, 0, 2, 10),
  (1, 0, 2, 11),
  (1, 0, 2, 13),
  (1, 0, 3, 4),
  (1, 0, 3, 8),
  (1, 0, 3, 9),
  (1, 0, 3, 10),
  (1, 0, 3, 11),
  (1, 0, 3, 12),
  (1, 0, 4, 5),
  (1, 0, 4, 10),
  (1, 0, 4, 11),
  (1, 0, 4, 13),
  (1, 0, 5, 8),
  (1, 0, 5, 9),
  (1, 0, 5, 10),
  (1, 0, 5, 11),
  (1, 0, 5, 12)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 8, 9),
  (1, 0, 8, 10),
  (1, 0, 8, 11),
  (1, 0, 8, 13),
  (1, 0, 9, 10),
  (1, 0, 9, 11),
  (1, 0, 9, 13),
  (1, 0, 10, 11),
  (1, 0, 10, 12),
  (1, 0, 10, 13),
  (1, 0, 11, 12),
  (1, 0, 12, 13),
  (1, 1, 0, 3),
  (1, 1, 0, 4),
  (1, 1, 0, 5),
  (1, 1, 0, 6),
  (1, 1, 0, 7),
  (1, 1, 0, 8),
  (1, 1, 0, 9),
  (1, 1, 0, 11)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 0, 12),
  (1, 1, 0, 13),
  (1, 1, 3, 4),
  (1, 1, 3, 5),
  (1, 1, 3, 6),
  (1, 1, 3, 7),
  (1, 1, 3, 8),
  (1, 1, 3, 9),
  (1, 1, 3, 11),
  (1, 1, 3, 12),
  (1, 1, 4, 5),
  (1, 1, 4, 6),
  (1, 1, 4, 9),
  (1, 1, 4, 11),
  (1, 1, 4, 13),
  (1, 1, 5, 6),
  (1, 1, 5, 7),
  (1, 1, 5, 8),
  (1, 1, 5, 9),
  (1, 1, 5, 11)
]

def keysAtPart3 : Array (Key) := #[
  (1, 1, 5, 12),
  (1, 1, 5, 13),
  (1, 1, 6, 7),
  (1, 1, 6, 8),
  (1, 1, 6, 11),
  (1, 1, 6, 12),
  (1, 1, 6, 13),
  (1, 1, 7, 9),
  (1, 1, 7, 11),
  (1, 1, 7, 13),
  (1, 1, 8, 9),
  (1, 1, 8, 11),
  (1, 1, 8, 13),
  (1, 1, 9, 11),
  (1, 1, 9, 12),
  (1, 1, 9, 13),
  (1, 1, 11, 12),
  (1, 1, 11, 13),
  (1, 1, 12, 13),
  (1, 2, 0, 1)
]

def keysAtPart4 : Array (Key) := #[
  (1, 2, 0, 4),
  (1, 2, 0, 8),
  (1, 2, 0, 10),
  (1, 2, 0, 11),
  (1, 2, 0, 12),
  (1, 2, 1, 4),
  (1, 2, 1, 5),
  (1, 2, 1, 8),
  (1, 2, 1, 9),
  (1, 2, 1, 10),
  (1, 2, 1, 11),
  (1, 2, 1, 12),
  (1, 2, 1, 13),
  (1, 2, 4, 5),
  (1, 2, 4, 9),
  (1, 2, 4, 10),
  (1, 2, 4, 11),
  (1, 2, 4, 13),
  (1, 2, 5, 8),
  (1, 2, 5, 10)
]

def keysAtPart5 : Array (Key) := #[
  (1, 2, 5, 11),
  (1, 2, 5, 12),
  (1, 2, 8, 9),
  (1, 2, 8, 10),
  (1, 2, 8, 11),
  (1, 2, 8, 13),
  (1, 2, 9, 10),
  (1, 2, 9, 11),
  (1, 2, 10, 11),
  (1, 2, 10, 12),
  (1, 2, 10, 13),
  (1, 2, 11, 12),
  (1, 2, 11, 13),
  (1, 2, 12, 13),
  (1, 3, 0, 1),
  (1, 3, 0, 2),
  (1, 3, 0, 7),
  (1, 3, 0, 8),
  (1, 3, 0, 9),
  (1, 3, 0, 10)
]

def keysAtPart6 : Array (Key) := #[
  (1, 3, 0, 11),
  (1, 3, 0, 12),
  (1, 3, 0, 13),
  (1, 3, 1, 2),
  (1, 3, 1, 7),
  (1, 3, 1, 9),
  (1, 3, 1, 10),
  (1, 3, 1, 12),
  (1, 3, 1, 13),
  (1, 3, 2, 6),
  (1, 3, 2, 8),
  (1, 3, 2, 9),
  (1, 3, 2, 10),
  (1, 3, 2, 11),
  (1, 3, 2, 13),
  (1, 3, 6, 7),
  (1, 3, 6, 9),
  (1, 3, 6, 10),
  (1, 3, 6, 12),
  (1, 3, 7, 8)
]

def keysAtPart7 : Array (Key) := #[
  (1, 3, 7, 9),
  (1, 3, 7, 10),
  (1, 3, 7, 11),
  (1, 3, 7, 13),
  (1, 3, 8, 9),
  (1, 3, 8, 10),
  (1, 3, 8, 12),
  (1, 3, 8, 13),
  (1, 3, 9, 10),
  (1, 3, 9, 11),
  (1, 3, 9, 12),
  (1, 3, 9, 13),
  (1, 3, 10, 11),
  (1, 3, 10, 12),
  (1, 3, 10, 13),
  (1, 3, 11, 12),
  (1, 3, 11, 13),
  (1, 3, 12, 13),
  (1, 5, 0, 1),
  (1, 5, 0, 2)
]

def keysAtPart8 : Array (Key) := #[
  (1, 5, 0, 3),
  (1, 5, 0, 4),
  (1, 5, 0, 6),
  (1, 5, 0, 7),
  (1, 5, 0, 10),
  (1, 5, 0, 11),
  (1, 5, 0, 12),
  (1, 5, 1, 2),
  (1, 5, 1, 4),
  (1, 5, 1, 7),
  (1, 5, 1, 9),
  (1, 5, 1, 10),
  (1, 5, 1, 12),
  (1, 5, 2, 3),
  (1, 5, 2, 4),
  (1, 5, 2, 6),
  (1, 5, 2, 7),
  (1, 5, 2, 10),
  (1, 5, 2, 11),
  (1, 5, 2, 12)
]

def keysAtPart9 : Array (Key) := #[
  (1, 5, 3, 4),
  (1, 5, 3, 7),
  (1, 5, 3, 9),
  (1, 5, 3, 10),
  (1, 5, 3, 12),
  (1, 5, 4, 6),
  (1, 5, 4, 9),
  (1, 5, 4, 10),
  (1, 5, 4, 11),
  (1, 5, 6, 7),
  (1, 5, 6, 9),
  (1, 5, 6, 10),
  (1, 5, 6, 12),
  (1, 5, 7, 9),
  (1, 5, 7, 10),
  (1, 5, 7, 11),
  (1, 5, 9, 10),
  (1, 5, 9, 11),
  (1, 5, 9, 12),
  (1, 5, 10, 11)
]

def keysAtPart10 : Array (Key) := #[
  (1, 5, 10, 12),
  (1, 5, 11, 12),
  (1, 8, 2, 6),
  (1, 8, 3, 6),
  (1, 8, 3, 9),
  (1, 8, 3, 10),
  (1, 8, 3, 11),
  (1, 8, 3, 13),
  (1, 8, 5, 6),
  (1, 8, 5, 9),
  (1, 8, 5, 10),
  (1, 8, 5, 11),
  (1, 8, 6, 7),
  (1, 8, 6, 9),
  (1, 8, 6, 10),
  (1, 8, 6, 11),
  (1, 8, 6, 12),
  (1, 8, 6, 13),
  (1, 8, 9, 10),
  (1, 8, 9, 11)
]

def keysAtPart11 : Array (Key) := #[
  (1, 8, 9, 13),
  (1, 8, 10, 11),
  (1, 8, 10, 13),
  (1, 8, 11, 13),
  (1, 9, 0, 4),
  (1, 9, 0, 7),
  (1, 9, 0, 8),
  (1, 9, 0, 12),
  (1, 9, 3, 4),
  (1, 9, 3, 7),
  (1, 9, 3, 8),
  (1, 9, 3, 12),
  (1, 9, 4, 5),
  (1, 9, 4, 6),
  (1, 9, 4, 7),
  (1, 9, 4, 10),
  (1, 9, 4, 11),
  (1, 9, 4, 12),
  (1, 9, 4, 13),
  (1, 9, 5, 7)
]

def keysAtPart12 : Array (Key) := #[
  (1, 9, 5, 8),
  (1, 9, 5, 12),
  (1, 9, 6, 7),
  (1, 9, 6, 8),
  (1, 9, 6, 12),
  (1, 9, 7, 8),
  (1, 9, 7, 10),
  (1, 9, 7, 11),
  (1, 9, 7, 13),
  (1, 9, 8, 10),
  (1, 9, 8, 11),
  (1, 9, 8, 12),
  (1, 9, 8, 13),
  (1, 9, 10, 12),
  (1, 9, 11, 12),
  (1, 9, 12, 13),
  (1, 10, 0, 4),
  (1, 10, 0, 6),
  (1, 10, 0, 7),
  (1, 10, 0, 8)
]

def keysAtPart13 : Array (Key) := #[
  (1, 10, 0, 9),
  (1, 10, 0, 12),
  (1, 10, 3, 4),
  (1, 10, 3, 6),
  (1, 10, 3, 7),
  (1, 10, 3, 8),
  (1, 10, 3, 9),
  (1, 10, 3, 12),
  (1, 10, 4, 5),
  (1, 10, 4, 6),
  (1, 10, 4, 9),
  (1, 10, 4, 13),
  (1, 10, 5, 6),
  (1, 10, 5, 7),
  (1, 10, 5, 8),
  (1, 10, 5, 9),
  (1, 10, 5, 12),
  (1, 10, 6, 7),
  (1, 10, 6, 8),
  (1, 10, 6, 12)
]

def keysAtPart14 : Array (Key) := #[
  (1, 10, 6, 13),
  (1, 10, 7, 9),
  (1, 10, 7, 13),
  (1, 10, 8, 9),
  (1, 10, 8, 13),
  (1, 10, 9, 12),
  (1, 10, 9, 13),
  (1, 10, 12, 13),
  (1, 11, 0, 4),
  (1, 11, 0, 5),
  (1, 11, 0, 6),
  (1, 11, 0, 7),
  (1, 11, 0, 8),
  (1, 11, 0, 9),
  (1, 11, 0, 10),
  (1, 11, 0, 12),
  (1, 11, 0, 13),
  (1, 11, 4, 5),
  (1, 11, 4, 6),
  (1, 11, 4, 9)
]

def keysAtPart15 : Array (Key) := #[
  (1, 11, 4, 13),
  (1, 11, 5, 6),
  (1, 11, 5, 7),
  (1, 11, 5, 8),
  (1, 11, 5, 9),
  (1, 11, 5, 10),
  (1, 11, 5, 12),
  (1, 11, 5, 13),
  (1, 11, 6, 7),
  (1, 11, 6, 8),
  (1, 11, 6, 10),
  (1, 11, 6, 12),
  (1, 11, 6, 13),
  (1, 11, 7, 9),
  (1, 11, 7, 13),
  (1, 11, 8, 9),
  (1, 11, 8, 13),
  (1, 11, 9, 10),
  (1, 11, 9, 12),
  (1, 11, 9, 13)
]

def keysAtPart16 : Array (Key) := #[
  (1, 11, 10, 13),
  (1, 11, 12, 13),
  (1, 13, 1, 2),
  (1, 13, 1, 4),
  (1, 13, 1, 7),
  (1, 13, 1, 9),
  (1, 13, 1, 10),
  (1, 13, 1, 12),
  (1, 13, 2, 3),
  (1, 13, 2, 4),
  (1, 13, 2, 6),
  (1, 13, 2, 7),
  (1, 13, 2, 9),
  (1, 13, 2, 10),
  (1, 13, 2, 11),
  (1, 13, 3, 4),
  (1, 13, 3, 9),
  (1, 13, 3, 12),
  (1, 13, 4, 6),
  (1, 13, 4, 7)
]

def keysAtPart17 : Array (Key) := #[
  (1, 13, 4, 9),
  (1, 13, 4, 10),
  (1, 13, 4, 11),
  (1, 13, 4, 12),
  (1, 13, 6, 7),
  (1, 13, 6, 9),
  (1, 13, 6, 10),
  (1, 13, 6, 12),
  (1, 13, 7, 9),
  (1, 13, 7, 10),
  (1, 13, 7, 11),
  (1, 13, 7, 12),
  (1, 13, 9, 10),
  (1, 13, 9, 11),
  (1, 13, 9, 12),
  (1, 13, 10, 11),
  (1, 13, 10, 12),
  (1, 13, 11, 12),
  (2, 581, 0, 0),
  (2, 10857, 0, 0)
]

def keysAtPart18 : Array (Key) := #[
  (2, 9795, 0, 0),
  (2, 11882, 0, 0),
  (2, 11884, 0, 0),
  (2, 8805, 0, 0),
  (2, 3926, 0, 0),
  (2, 1878, 0, 0),
  (2, 3659, 0, 0),
  (2, 12107, 0, 0),
  (2, 578, 0, 0),
  (2, 11885, 0, 0),
  (2, 3658, 0, 0),
  (2, 3915, 0, 0),
  (2, 3690, 0, 0),
  (2, 10861, 0, 0),
  (2, 3652, 0, 0),
  (2, 1606, 0, 0),
  (2, 11853, 0, 0),
  (2, 11371, 0, 0),
  (2, 621, 0, 0),
  (2, 8781, 0, 0)
]

def keysAtPart19 : Array (Key) := #[
  (2, 3923, 0, 0),
  (2, 1602, 0, 0),
  (2, 2628, 0, 0),
  (2, 2626, 0, 0),
  (2, 8813, 0, 0),
  (2, 588, 0, 0),
  (2, 3907, 0, 0),
  (2, 8022, 0, 0),
  (2, 4950, 0, 0),
  (2, 2666, 0, 0),
  (2, 16247, 0, 0),
  (2, 4948, 0, 0),
  (2, 8023, 0, 0),
  (2, 3178, 0, 0),
  (2, 10859, 0, 0),
  (2, 3146, 0, 0),
  (2, 8812, 0, 0),
  (2, 6995, 0, 0),
  (2, 10858, 0, 0),
  (2, 12147, 0, 0)
]

def keysAtPart20 : Array (Key) := #[
  (2, 15219, 0, 0),
  (2, 2890, 0, 0),
  (2, 11083, 0, 0),
  (2, 11370, 0, 0),
  (2, 3138, 0, 0),
  (2, 11595, 0, 0),
  (2, 11594, 0, 0),
  (2, 3403, 0, 0),
  (2, 11639, 0, 0),
  (2, 848, 0, 0),
  (2, 11881, 0, 0),
  (2, 11843, 0, 0),
  (2, 9323, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 200 then (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 140 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0))))) else (if i < 300 then (if i < 240 then (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)))) else (if i < 360 then (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else keysAtPart17[i-340]?.getD (3,0,0,0))) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else keysAtPart20[i-400]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(7, 7), (16, 11), (25, 23), (26, 27), (403, 0)],
  [(86, 59), (93, 65), (98, 73), (99, 77), (100, 79), (101, 81), (363, 0)],
  [(291, 309), (302, 319), (308, 321), (313, 327), (314, 335), (384, 0)],
  [(128, 87), (143, 99), (147, 101), (154, 105), (156, 107), (157, 109), (379, 0)],
  [(415, 323), (121, 85), (127, 87), (138, 97), (146, 101), (150, 103), (153, 105), (155, 107), (157, 111), (399, 0)],
  [(415, 323), (115, 85), (123, 87), (129, 97), (130, 101), (131, 103), (132, 105), (133, 107), (134, 111), (399, 0)],
  [(258, 281), (264, 287), (273, 291), (277, 293), (281, 299), (282, 307), (373, 0)],
  [(414, 67), (4, 5), (14, 9), (364, 0)],
  [(414, 67), (420, 27), (361, 10), (1, 5), (11, 9), (364, 0)],
  [(79, 59), (80, 65), (81, 73), (82, 77), (83, 79), (84, 81), (363, 0)],
  [(414, 67), (422, 57), (3, 5), (13, 9), (22, 17), (25, 19), (30, 25), (388, 0)],
  [(295, 309), (306, 319), (311, 321), (318, 327), (321, 335), (384, 0)],
  [(414, 67), (324, 367), (331, 369), (339, 373), (344, 377), (348, 383), (349, 385), (350, 387), (351, 389), (392, 0)],
  [(256, 281), (262, 287), (268, 291), (269, 293), (270, 299), (271, 307), (373, 0)],
  [(261, 281), (267, 287), (276, 291), (279, 293), (285, 299), (287, 307), (373, 0)],
  [(414, 67), (422, 57), (4, 5), (14, 9), (23, 17), (26, 19), (31, 25), (388, 0)],
  [(414, 67), (422, 57), (421, 80), (109, 77), (111, 79), (428, 27), (361, 10), (1, 5), (11, 9), (19, 25), (387, 0)],
  [(15, 11), (23, 27), (403, 0)],
  [(92, 59), (97, 65), (105, 73), (110, 77), (112, 79), (113, 81), (363, 0)],
  [(424, 333), (417, 109), (418, 89), (407, 98), (116, 85), (124, 87), (135, 97), (139, 101), (141, 105), (142, 107), (390, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(40, 29), (49, 35), (60, 39), (65, 41), (74, 47), (76, 51), (78, 55), (369, 0)],
  [(167, 143), (174, 149), (176, 155), (177, 161), (178, 163), (179, 165), (378, 0)],
  [(424, 333), (166, 141), (172, 143), (184, 147), (192, 153), (198, 159), (200, 161), (201, 163), (417, 109), (418, 89), (367, 0)],
  [(424, 333), (289, 309), (301, 321), (304, 327), (307, 335), (417, 109), (379, 0)],
  [(37, 29), (46, 35), (57, 39), (63, 41), (70, 47), (71, 51), (72, 55), (369, 0)],
  [(36, 29), (45, 35), (56, 39), (62, 41), (67, 47), (68, 51), (69, 55), (369, 0)],
  [(33, 29), (42, 35), (50, 39), (51, 41), (52, 47), (53, 51), (54, 55), (369, 0)],
  [(292, 309), (303, 319), (309, 321), (315, 327), (316, 335), (384, 0)],
  [(288, 309), (297, 319), (298, 321), (299, 327), (300, 335), (384, 0)],
  [(165, 141), (178, 145), (188, 149), (195, 155), (197, 159), (201, 165), (393, 0)],
  [(433, 53), (437, 45), (438, 43), (439, 37), (38, 29), (47, 35), (58, 39), (73, 51), (75, 55), (368, 0)],
  [(424, 333), (431, 83), (417, 109), (418, 89), (425, 379), (396, 372), (335, 371), (338, 377), (407, 0)],
  [(431, 83), (433, 53), (437, 45), (438, 43), (439, 37), (444, 386), (425, 379), (334, 369), (342, 373), (398, 0)],
  [(424, 333), (445, 388), (417, 109), (418, 89), (337, 371), (347, 377), (357, 387), (407, 0)],
  [(414, 67), (422, 57), (431, 83), (91, 59), (109, 77), (111, 79), (391, 0)],
  [(433, 53), (437, 45), (438, 43), (439, 37), (35, 29), (44, 35), (55, 39), (64, 51), (66, 55), (368, 0)],
  [(414, 67), (422, 57), (431, 83), (89, 59), (95, 65), (103, 73), (109, 81), (374, 0)],
  [(322, 369), (323, 373), (324, 379), (325, 383), (327, 389), (24, 21), (413, 0)],
  [(333, 369), (341, 373), (349, 379), (352, 383), (356, 389), (24, 21), (413, 0)],
  [(325, 367), (336, 371), (345, 377), (352, 385), (353, 387), (432, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(431, 83), (425, 379), (429, 16), (430, 0)],
  [(414, 67), (422, 57), (431, 83), (453, 6), (0, 5), (5, 9), (6, 17), (10, 25), (387, 0)],
  [(431, 83), (433, 53), (437, 45), (438, 43), (439, 37), (8, 7), (17, 11), (24, 19), (27, 23), (29, 27), (425, 379), (398, 0)],
  [(419, 295), (426, 289), (427, 305), (260, 281), (266, 287), (275, 291), (283, 297), (286, 307), (381, 0)],
  [(259, 281), (265, 287), (274, 291), (278, 293), (283, 299), (284, 307), (373, 0)],
  [(419, 295), (426, 289), (427, 305), (457, 297), (206, 231), (211, 235), (215, 237), (221, 245), (223, 251), (412, 0)],
  [(414, 67), (422, 57), (431, 83), (85, 65), (87, 73), (90, 79), (91, 81), (375, 0)],
  [(419, 295), (426, 289), (427, 305), (457, 297), (257, 281), (263, 287), (272, 291), (280, 307), (381, 0)],
  [(424, 333), (163, 141), (169, 143), (181, 147), (189, 153), (193, 159), (194, 161), (195, 163), (417, 109), (418, 89), (367, 0)],
  [(424, 333), (433, 53), (438, 43), (439, 37), (461, 155), (442, 163), (417, 109), (418, 89), (372, 148), (168, 143), (185, 153), (186, 159), (402, 0)],
  [(424, 333), (322, 367), (328, 371), (330, 377), (332, 383), (333, 385), (334, 387), (417, 109), (418, 89), (432, 102), (371, 98), (140, 0)],
  [(118, 85), (125, 87), (140, 99), (144, 101), (148, 105), (149, 107), (150, 109), (151, 111), (385, 0)],
  [(323, 367), (335, 371), (338, 377), (341, 385), (342, 387), (432, 0)],
  [(414, 67), (422, 57), (431, 83), (3, 5), (13, 9), (22, 17), (25, 19), (27, 21), (365, 78), (456, 299), (459, 59), (460, 293), (104, 73), (108, 77), (382, 0)],
  [(463, 369), (465, 373), (454, 382), (325, 367), (336, 371), (345, 377), (352, 385), (353, 387), (432, 0)],
  [(424, 333), (34, 29), (43, 35), (55, 41), (58, 47), (59, 51), (61, 55), (417, 109), (376, 0)],
  [(296, 309), (312, 321), (319, 327), (442, 163), (461, 155), (434, 145), (462, 140), (158, 143), (161, 149), (164, 161), (378, 0)],
  [(330, 369), (338, 373), (345, 383), (347, 389), (454, 0)],
  [(415, 323), (424, 333), (470, 377), (453, 388), (417, 109), (418, 89), (327, 367), (337, 371), (356, 385), (357, 387), (371, 110), (380, 334), (154, 105), (469, 0)],
  [(415, 323), (424, 333), (441, 317), (470, 377), (471, 372), (417, 109), (418, 89), (323, 367), (335, 371), (341, 385), (342, 387), (371, 110), (386, 334), (154, 105), (469, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(415, 323), (424, 333), (116, 85), (124, 87), (135, 97), (139, 101), (140, 103), (141, 105), (142, 107), (143, 111), (399, 0)],
  [(424, 333), (473, 99), (467, 388), (470, 377), (417, 109), (418, 89), (452, 383), (327, 367), (337, 371), (356, 385), (357, 387), (371, 0)],
  [(414, 67), (422, 57), (431, 83), (0, 5), (5, 9), (6, 17), (7, 19), (8, 21), (9, 23), (10, 25), (387, 0)],
  [(424, 333), (473, 99), (475, 7), (474, 102), (417, 109), (418, 89), (118, 85), (144, 101), (370, 0)],
  [(473, 99), (475, 7), (476, 110), (128, 87), (147, 101), (151, 103), (154, 105), (156, 107), (468, 39), (435, 165), (436, 319), (461, 155), (472, 146), (160, 141), (180, 149), (372, 0)],
  [(414, 67), (422, 57), (431, 83), (1, 5), (11, 9), (15, 17), (16, 19), (17, 21), (18, 23), (19, 25), (387, 0)],
  [(424, 333), (473, 99), (475, 7), (478, 11), (476, 110), (417, 109), (418, 89), (442, 163), (477, 144), (151, 103), (159, 141), (167, 143), (173, 147), (175, 153), (177, 161), (405, 0)],
  [(473, 99), (475, 7), (478, 11), (296, 309), (307, 319), (312, 321), (319, 327), (476, 110), (434, 145), (464, 103), (128, 87), (147, 101), (154, 105), (435, 165), (468, 39), (461, 155), (469, 146), (160, 141), (180, 149), (372, 0)],
  [(415, 323), (424, 333), (473, 99), (470, 377), (476, 110), (479, 368), (480, 335), (128, 87), (147, 101), (154, 105), (156, 107), (322, 367), (329, 373), (333, 385), (334, 387), (436, 319), (380, 0)],
  [(431, 83), (475, 7), (478, 11), (481, 382), (425, 379), (332, 369), (340, 373), (354, 389), (361, 26), (429, 16), (23, 0)],
  [(325, 367), (332, 369), (340, 373), (348, 379), (352, 385), (354, 389), (455, 28), (32, 35), (34, 39), (39, 51), (41, 55), (362, 0)],
  [(414, 67), (422, 57), (431, 83), (443, 47), (448, 41), (449, 77), (388, 78), (90, 59), (96, 65), (104, 73), (111, 81), (374, 0)],
  [(415, 323), (438, 43), (119, 85), (126, 87), (137, 97), (145, 101), (148, 103), (152, 107), (153, 109), (154, 111), (400, 0)],
  [(424, 333), (433, 53), (438, 43), (439, 37), (473, 99), (164, 141), (171, 143), (183, 147), (191, 153), (196, 159), (199, 163), (417, 109), (418, 89), (402, 0)],
  [(424, 333), (433, 53), (438, 43), (439, 37), (473, 99), (475, 7), (289, 309), (301, 321), (304, 327), (305, 329), (307, 335), (482, 20), (417, 109), (418, 89), (416, 111), (2, 5), (12, 9), (21, 17), (28, 25), (484, 50), (39, 29), (48, 35), (59, 39), (77, 55), (485, 105), (401, 84), (114, 87), (117, 101), (120, 107), (379, 0)],
  [(415, 323), (431, 83), (433, 53), (437, 45), (438, 43), (439, 37), (475, 7), (478, 11), (443, 47), (448, 41), (482, 20), (487, 319), (425, 379), (2, 5), (12, 9), (21, 17), (28, 25), (29, 27), (483, 383), (484, 50), (39, 29), (48, 35), (59, 39), (77, 55), (398, 384), (326, 367), (346, 377), (355, 387), (397, 0)],
  [(415, 323), (424, 333), (433, 53), (437, 45), (438, 43), (439, 37), (440, 325), (441, 317), (473, 99), (475, 7), (478, 11), (463, 369), (476, 20), (487, 319), (417, 109), (418, 89), (2, 5), (12, 9), (21, 17), (28, 25), (29, 27), (484, 50), (39, 29), (48, 35), (59, 39), (77, 55), (485, 105), (383, 308), (401, 84), (290, 321), (293, 327), (118, 103), (465, 373), (488, 388), (327, 367), (356, 385), (446, 0)],
  [(415, 323), (424, 333), (327, 367), (343, 373), (347, 377), (354, 383), (356, 385), (357, 387), (380, 0)],
  [(415, 323), (438, 43), (473, 99), (443, 47), (448, 41), (482, 20), (487, 319), (489, 110), (2, 5), (12, 9), (21, 17), (28, 25), (483, 383), (490, 389), (128, 87), (147, 101), (484, 50), (488, 368), (468, 39), (48, 35), (77, 55), (322, 367), (330, 377), (334, 387), (397, 0)],
  [(415, 323), (424, 333), (441, 317), (443, 47), (448, 41), (482, 20), (487, 319), (491, 372), (483, 383), (323, 367), (338, 377), (341, 385), (342, 387), (386, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(424, 333), (473, 99), (486, 161), (464, 103), (417, 109), (418, 89), (461, 155), (435, 165), (378, 148), (161, 141), (180, 147), (185, 153), (405, 0)],
  [(433, 53), (437, 45), (438, 43), (439, 37), (475, 7), (478, 11), (158, 141), (167, 145), (168, 149), (169, 155), (171, 161), (172, 165), (482, 20), (2, 5), (12, 9), (21, 17), (28, 25), (484, 50), (39, 29), (77, 55), (389, 0)],
  [(433, 53), (437, 45), (438, 43), (439, 37), (475, 7), (478, 11), (296, 309), (307, 319), (312, 321), (319, 327), (320, 329), (480, 20), (494, 143), (434, 145), (2, 5), (12, 9), (21, 17), (28, 25), (484, 50), (39, 29), (48, 35), (59, 39), (77, 55), (485, 105), (486, 161), (493, 162), (165, 141), (188, 149), (389, 0)],
  [(487, 319), (492, 328), (294, 309), (310, 321), (317, 327), (384, 0)],
  [(473, 99), (482, 20), (496, 334), (2, 5), (12, 9), (21, 17), (28, 25), (296, 309), (312, 321), (319, 327), (320, 329), (484, 50), (464, 103), (48, 35), (59, 39), (435, 165), (485, 105), (495, 154), (461, 0)],
  [(475, 7), (478, 11), (158, 141), (167, 145), (168, 149), (169, 155), (170, 159), (172, 165), (494, 18), (393, 20), (24, 0)],
  [(475, 7), (478, 11), (497, 18), (498, 143), (434, 145), (24, 21), (393, 158), (442, 163), (196, 161), (378, 0)],
  [(424, 333), (473, 99), (498, 143), (499, 148), (417, 109), (418, 89), (180, 147), (185, 153), (186, 159), (187, 161), (188, 163), (367, 0)],
  [(296, 309), (307, 319), (312, 321), (319, 327), (498, 143), (500, 140), (161, 149), (164, 161), (165, 163), (378, 0)],
  [(424, 333), (431, 83), (473, 99), (475, 7), (478, 11), (496, 18), (416, 111), (464, 103), (417, 109), (418, 89), (425, 379), (24, 21), (26, 27), (450, 367), (451, 385), (463, 369), (452, 383), (465, 373), (403, 388), (337, 371), (347, 377), (357, 387), (371, 0)],
  [(415, 323), (424, 333), (441, 317), (323, 367), (338, 377), (340, 383), (341, 385), (342, 387), (386, 0)],
  [(431, 83), (475, 7), (478, 11), (496, 18), (502, 308), (425, 379), (24, 21), (26, 27), (450, 367), (451, 385), (289, 319), (490, 389), (503, 373), (396, 386), (334, 369), (353, 383), (403, 0)],
  [(415, 323), (424, 333), (440, 325), (441, 317), (496, 18), (504, 320), (24, 21), (290, 309), (301, 319), (404, 0)],
  [(415, 323), (424, 333), (431, 83), (475, 7), (478, 11), (496, 18), (505, 326), (425, 379), (24, 21), (26, 27), (450, 367), (451, 385), (304, 319), (490, 389), (503, 373), (403, 368), (330, 377), (334, 387), (380, 0)],
  [(424, 333), (473, 99), (475, 7), (158, 143), (160, 147), (162, 153), (164, 161), (165, 163), (497, 18), (417, 109), (418, 89), (20, 17), (24, 21), (26, 27), (406, 0)],
  [(475, 7), (478, 11), (162, 141), (175, 145), (185, 149), (189, 155), (190, 159), (192, 165), (497, 18), (393, 20), (24, 0)],
  [(475, 7), (478, 11), (160, 141), (173, 145), (180, 149), (181, 155), (182, 159), (184, 165), (497, 18), (393, 20), (24, 0)],
  [(232, 261), (239, 267), (240, 269), (241, 277), (410, 0)],
  [(414, 67), (424, 333), (431, 83), (510, 263), (418, 89), (408, 74), (88, 59), (94, 65), (102, 73), (106, 77), (107, 79), (358, 0)],
  [(377, 236), (447, 238), (212, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(419, 295), (426, 289), (427, 305), (457, 297), (215, 237), (219, 243), (221, 245), (223, 251), (458, 298), (266, 287), (275, 291), (360, 0)],
  [(513, 247), (204, 231), (209, 235), (213, 237), (218, 245), (220, 251), (377, 0)],
  [(289, 309), (301, 321), (304, 327), (307, 335), (502, 0)],
  [(415, 323), (424, 333), (431, 83), (440, 325), (441, 317), (513, 247), (109, 77), (111, 79), (514, 243), (423, 23), (515, 319), (411, 236), (203, 231), (208, 235), (512, 0)],
  [(473, 99), (118, 103), (122, 111), (452, 0)],
  [(424, 333), (473, 99), (475, 7), (478, 11), (517, 85), (497, 18), (498, 143), (508, 153), (509, 147), (417, 109), (418, 89), (452, 110), (507, 141), (24, 21), (128, 87), (147, 101), (154, 105), (442, 163), (468, 39), (405, 160), (486, 0)],
  [(238, 261), (248, 267), (252, 269), (255, 277), (410, 0)],
  [(424, 333), (473, 99), (513, 247), (514, 243), (516, 250), (417, 109), (418, 89), (207, 231), (217, 237), (366, 0)],
  [(424, 333), (433, 53), (437, 45), (438, 43), (439, 37), (473, 99), (475, 7), (513, 247), (519, 279), (497, 18), (417, 109), (418, 89), (24, 21), (395, 102), (125, 87), (136, 97), (149, 107), (511, 80), (514, 243), (520, 244), (205, 231), (210, 235), (214, 237), (222, 251), (394, 0)],
  [(424, 333), (473, 99), (475, 7), (478, 11), (497, 18), (498, 143), (508, 153), (509, 147), (518, 383), (507, 141), (417, 109), (418, 89), (435, 165), (24, 21), (506, 334), (442, 163), (501, 154), (405, 160), (194, 0)],
  [(522, 102), (144, 101), (148, 105), (521, 0)],
  [(431, 83), (109, 77), (111, 79), (423, 0)],
  [(414, 67), (422, 57), (431, 83), (3, 5), (13, 9), (22, 17), (25, 19), (27, 21), (524, 81), (365, 78), (466, 64), (96, 0)],
  [(431, 83), (525, 23), (463, 369), (425, 379), (497, 18), (506, 334), (24, 21), (296, 309), (312, 321), (319, 327), (413, 372), (464, 103), (465, 0)],
  [(433, 53), (437, 45), (438, 43), (439, 37), (513, 247), (205, 231), (210, 235), (214, 237), (218, 243), (222, 251), (394, 0)],
  [(415, 323), (424, 333), (440, 325), (441, 317), (510, 263), (513, 247), (519, 279), (525, 23), (527, 245), (515, 319), (411, 236), (202, 229), (203, 231), (208, 235), (212, 239), (216, 249), (409, 0)],
  [(424, 333), (473, 99), (513, 247), (527, 245), (207, 231), (217, 237), (220, 243), (417, 109), (418, 89), (366, 0)],
  [(228, 261), (229, 267), (230, 269), (231, 277), (410, 0)],
  [(233, 261), (242, 267), (243, 269), (244, 277), (410, 0)],
  [(525, 23), (237, 261), (251, 269), (523, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(415, 323), (424, 333), (440, 325), (441, 317), (510, 263), (513, 247), (519, 279), (525, 23), (527, 245), (530, 259), (515, 319), (522, 102), (125, 87), (136, 97), (144, 101), (148, 105), (149, 107), (520, 81), (529, 251), (411, 236), (531, 265), (202, 229), (203, 231), (208, 235), (212, 239), (216, 249), (532, 277), (409, 266), (234, 261), (245, 269), (511, 0)],
  [(513, 247), (527, 245), (204, 231), (209, 235), (213, 237), (220, 251), (377, 0)],
  [(534, 243), (526, 382), (533, 84), (517, 0)],
  [(473, 99), (525, 23), (128, 87), (147, 101), (151, 103), (154, 105), (468, 39), (435, 165), (518, 383), (461, 155), (506, 334), (501, 0)],
  [(236, 261), (247, 267), (250, 269), (254, 277), (410, 0)],
  [(235, 261), (246, 267), (249, 269), (253, 277), (410, 0)],
  [(534, 243), (536, 111), (537, 275), (538, 273), (226, 253), (230, 259), (245, 267), (251, 277), (533, 84), (528, 250), (117, 101), (529, 0)],
  [(424, 333), (473, 99), (525, 23), (534, 243), (536, 111), (537, 275), (538, 273), (417, 109), (418, 89), (497, 18), (533, 84), (535, 388), (450, 367), (451, 385), (517, 383), (337, 371), (347, 377), (357, 387), (371, 0)],
  [(538, 273), (539, 269), (540, 252), (224, 261), (225, 267), (227, 277), (359, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 473 then (if i < 433 then hintsAtPart0[i-413]?.getD [] else (if i < 453 then hintsAtPart1[i-433]?.getD [] else hintsAtPart2[i-453]?.getD [])) else (if i < 513 then (if i < 493 then hintsAtPart3[i-473]?.getD [] else hintsAtPart4[i-493]?.getD []) else (if i < 533 then hintsAtPart5[i-513]?.getD [] else hintsAtPart6[i-533]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (413+i)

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
theorem allSeedsChunk400 : (List.range' 400 13).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 413) : testSeed i = true := by
  have partition : List.range 413 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 13) := by decide +kernel
  have all : (List.range 413).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400]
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
theorem allRupChunk120 : (List.range' 120 9).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 129) : testRup i = true := by
  have partition : List.range 129 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 9) := by decide +kernel
  have all : (List.range 129).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 413 541 allSeeds
  · intro j lo hi
    have check := allRup (j-413) (by omega)
    have e : 413+(j-413) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29957_aux

theorem PEqualNP.Outside.L_lib_29957 :
    let N : List (List ℕ) := [[1, 6], [2, 10], [3, 7], [4, 5], [5, 8], [8, 13], [1, 9], [3, 12], [0, 1], [1, 2], [2, 11], [2, 3], [3, 4], [0, 8]]
    ∀ M : List (List ℕ), M.length = 14 →
      (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 7 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29957_aux.verified M hM
