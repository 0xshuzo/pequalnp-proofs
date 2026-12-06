import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30178_aux
def base : List (List ℕ) := [[1, 7], [2, 13], [3, 10], [6, 14], [0, 5], [0, 1], [4, 15], [1, 8], [2, 9], [1, 2], [3, 11], [6, 12], [3, 6], [2, 3], [4, 6], [4, 5]]
def n : ℕ := 16
def s : ℕ := 6
def t : ℕ := 13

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
  [5, 9],
  [5, 27],
  [5, 29],
  [7, 11],
  [7, 13],
  [7, 17],
  [7, 19],
  [7, 21],
  [7, 23],
  [7, 25],
  [7, 31],
  [9, 11],
  [9, 13],
  [9, 17],
  [9, 19],
  [9, 21],
  [9, 23],
  [9, 25],
  [9, 31]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [11, 27],
  [11, 29],
  [13, 27],
  [13, 29],
  [17, 27],
  [17, 29],
  [19, 27],
  [19, 29],
  [21, 27],
  [21, 29],
  [23, 27],
  [23, 29],
  [25, 27],
  [25, 29],
  [27, 31],
  [29, 31],
  [33, 39],
  [33, 41],
  [33, 53],
  [33, 55]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [33, 57],
  [33, 61],
  [39, 41],
  [39, 47],
  [39, 49],
  [39, 51],
  [39, 53],
  [39, 55],
  [39, 57],
  [39, 61],
  [41, 47],
  [41, 49],
  [41, 51],
  [41, 53],
  [41, 55],
  [41, 57],
  [41, 61],
  [47, 53],
  [47, 55],
  [47, 57]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [47, 61],
  [49, 53],
  [49, 55],
  [49, 57],
  [49, 61],
  [51, 61],
  [53, 61],
  [55, 61],
  [57, 61],
  [65, 67],
  [65, 75],
  [65, 77],
  [65, 87],
  [65, 89],
  [65, 91],
  [65, 95],
  [67, 73],
  [67, 79],
  [67, 81],
  [67, 83]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [67, 87],
  [67, 89],
  [67, 91],
  [67, 93],
  [73, 75],
  [73, 77],
  [73, 83],
  [73, 87],
  [73, 89],
  [73, 91],
  [73, 93],
  [73, 95],
  [75, 79],
  [75, 81],
  [75, 83],
  [75, 87],
  [75, 89],
  [75, 91],
  [75, 93],
  [77, 79]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [77, 81],
  [77, 83],
  [77, 91],
  [77, 93],
  [79, 83],
  [79, 87],
  [79, 89],
  [79, 91],
  [79, 95],
  [81, 83],
  [81, 87],
  [81, 89],
  [81, 91],
  [81, 95],
  [83, 87],
  [83, 89],
  [83, 91],
  [83, 93],
  [83, 95],
  [87, 91]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [87, 93],
  [87, 95],
  [89, 91],
  [89, 93],
  [89, 95],
  [91, 93],
  [91, 95],
  [93, 95],
  [97, 99],
  [97, 107],
  [97, 117],
  [97, 119],
  [97, 121],
  [97, 127],
  [99, 101],
  [99, 105],
  [99, 111],
  [99, 113],
  [99, 119],
  [99, 121]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [101, 107],
  [101, 117],
  [101, 119],
  [101, 127],
  [105, 107],
  [105, 117],
  [105, 119],
  [105, 121],
  [105, 127],
  [107, 111],
  [107, 113],
  [107, 115],
  [107, 119],
  [107, 121],
  [111, 117],
  [111, 119],
  [111, 121],
  [111, 127],
  [113, 117],
  [113, 119]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [113, 121],
  [113, 127],
  [115, 117],
  [115, 119],
  [115, 121],
  [117, 127],
  [119, 127],
  [121, 127],
  [131, 141],
  [131, 143],
  [131, 149],
  [131, 151],
  [131, 159],
  [133, 141],
  [133, 143],
  [133, 145],
  [133, 147],
  [133, 149],
  [133, 151],
  [133, 153]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [133, 159],
  [135, 141],
  [135, 149],
  [135, 151],
  [135, 159],
  [141, 143],
  [141, 145],
  [141, 147],
  [141, 149],
  [141, 151],
  [141, 153],
  [141, 155],
  [141, 157],
  [143, 145],
  [143, 147],
  [143, 149],
  [143, 151],
  [143, 153],
  [143, 159],
  [145, 147]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [145, 149],
  [145, 151],
  [145, 153],
  [145, 159],
  [147, 149],
  [147, 151],
  [147, 159],
  [149, 151],
  [149, 153],
  [149, 155],
  [149, 157],
  [149, 159],
  [151, 153],
  [151, 155],
  [151, 157],
  [151, 159],
  [153, 159],
  [155, 159],
  [157, 159],
  [229, 231]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [229, 233],
  [229, 243],
  [229, 251],
  [229, 253],
  [231, 235],
  [231, 237],
  [231, 243],
  [231, 245],
  [231, 247],
  [231, 255],
  [233, 235],
  [233, 237],
  [233, 243],
  [233, 245],
  [233, 247],
  [233, 255],
  [235, 251],
  [235, 253],
  [237, 251],
  [237, 253]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [243, 251],
  [243, 253],
  [245, 251],
  [245, 253],
  [247, 251],
  [247, 253],
  [251, 255],
  [253, 255],
  [295, 299],
  [295, 301],
  [295, 309],
  [295, 311],
  [295, 313],
  [295, 319],
  [297, 299],
  [297, 301],
  [297, 309],
  [297, 311],
  [297, 313],
  [297, 319]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [299, 305],
  [299, 309],
  [299, 315],
  [299, 317],
  [301, 305],
  [301, 309],
  [301, 315],
  [301, 317],
  [305, 309],
  [305, 311],
  [305, 313],
  [305, 319],
  [309, 311],
  [309, 313],
  [309, 315],
  [309, 317],
  [309, 319],
  [311, 315],
  [311, 317],
  [313, 315]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [313, 317],
  [315, 319],
  [317, 319],
  [323, 345],
  [323, 347],
  [323, 349],
  [329, 345],
  [331, 345],
  [331, 347],
  [331, 349],
  [333, 347],
  [333, 349],
  [345, 347],
  [345, 349],
  [345, 351],
  [347, 351],
  [349, 351],
  [353, 355],
  [353, 359],
  [353, 363]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [353, 371],
  [353, 383],
  [355, 357],
  [355, 363],
  [355, 367],
  [355, 369],
  [355, 371],
  [355, 373],
  [355, 383],
  [357, 359],
  [357, 363],
  [357, 383],
  [359, 367],
  [359, 369],
  [359, 371],
  [359, 373],
  [359, 383],
  [361, 363],
  [361, 371],
  [361, 383]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [363, 367],
  [363, 369],
  [363, 371],
  [363, 373],
  [363, 383],
  [367, 371],
  [367, 383],
  [369, 383],
  [371, 381],
  [371, 383],
  [373, 383],
  [449, 451],
  [449, 453],
  [449, 459],
  [449, 463],
  [449, 465],
  [449, 467],
  [449, 469],
  [449, 471],
  [449, 473]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [449, 479],
  [451, 453],
  [451, 463],
  [451, 465],
  [451, 469],
  [451, 471],
  [453, 459],
  [453, 463],
  [453, 465],
  [453, 467],
  [453, 469],
  [453, 471],
  [453, 473],
  [453, 479],
  [459, 463],
  [459, 465],
  [459, 469],
  [459, 471],
  [459, 473],
  [463, 467]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [463, 469],
  [463, 471],
  [463, 473],
  [463, 479],
  [465, 467],
  [465, 469],
  [465, 471],
  [465, 473],
  [465, 479],
  [467, 469],
  [467, 471],
  [467, 473],
  [469, 471],
  [469, 473],
  [469, 479],
  [471, 473],
  [471, 479],
  [473, 479],
  [132, 140, 142, 144, 148, 150, 152, 158],
  [298, 300, 308, 310, 312, 318]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [38, 48, 50, 96, 98, 104, 106, 110, 116, 118, 120, 126],
  [32, 46, 48, 66, 72, 74, 76, 82, 86, 88, 92, 94],
  [32, 46, 48, 50, 66, 72, 74, 76, 86, 88, 92, 94],
  [140, 142, 144, 146, 148, 150, 152, 158, 294, 296, 314, 316],
  [448, 452, 462, 464, 468, 470, 472],
  [32, 40, 46, 48, 66, 74, 76, 82, 86, 88, 92, 94],
  [344, 346, 348, 448, 450, 452, 458, 462, 464, 466, 468, 478],
  [66, 74, 86, 88, 90, 92, 448, 452, 462, 464, 466, 478],
  [6, 8, 26, 28, 132, 140, 144, 146, 148, 150, 152, 158],
  [4, 10, 12, 16, 18, 20, 22, 24, 30],
  [130, 134, 142, 144, 146, 154, 156, 452, 468, 470, 472, 478],
  [32, 38, 40, 46, 48, 60],
  [66, 82, 90, 92, 448, 452, 458, 462, 464, 470, 472, 478],
  [130, 132, 134, 142, 144, 146, 148, 150, 152, 154, 156, 478],
  [132, 140, 142, 144, 148, 150, 158],
  [140, 142, 144, 146, 150, 152, 158, 294, 296, 308, 314, 316],
  [64, 72, 78, 80, 82, 90, 92, 298, 300, 310, 312, 318],
  [38, 60, 448, 450, 458, 462, 464, 466, 468, 470, 472, 478],
  [72, 86, 88, 90, 92, 130, 132, 140, 142, 144, 146, 158],
  [32, 40, 46, 48, 60, 66, 74, 76, 82, 86, 88, 94]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [32, 38, 40, 46, 48, 50, 98, 106, 116, 118, 120, 126],
  [66, 74, 82, 90, 94, 96, 100, 104, 110, 112, 118, 120],
  [96, 100, 104, 106, 110, 112, 116, 118, 120, 126],
  [64, 66, 72, 74, 76, 78, 80, 82, 86, 88, 92, 94],
  [294, 308, 314, 316, 448, 458, 462, 464, 466, 470, 472, 478],
  [66, 74, 86, 88, 90, 96, 100, 104, 110, 112, 114, 126],
  [38, 52, 54, 56, 96, 98, 104, 106, 110, 112, 114, 126],
  [32, 38, 46, 48, 50, 52, 54, 56, 60, 450, 458, 478],
  [38, 40, 52, 54, 56, 60, 130, 140, 142, 144, 146, 158],
  [130, 134, 146, 154, 156, 452, 462, 464, 468, 470, 472, 478],
  [130, 134, 142, 146, 154, 156, 452, 464, 468, 470, 472, 478],
  [38, 52, 60, 448, 450, 458, 462, 464, 466, 470, 472, 478],
  [86, 88, 90, 92, 448, 450, 452, 458, 462, 464, 466, 478],
  [140, 142, 146, 148, 150, 152, 158, 228, 230, 232, 250, 252, 294, 296, 304, 314, 316],
  [132, 140, 142, 144, 146, 148, 152, 158, 322, 328, 346, 348, 352, 356, 362, 366, 368, 370, 372, 382],
  [48, 50, 52, 54, 352, 354, 358, 360, 362, 366, 380, 382],
  [228, 234, 236, 242, 244, 246, 254],
  [32, 40, 46, 48, 50, 52, 60, 322, 330, 332, 344, 350],
  [448, 452, 462, 464, 468, 470, 478],
  [32, 40, 46, 48, 52, 54, 60, 354, 358, 362, 370, 382]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [322, 330, 346, 348, 350, 352, 356, 360, 366, 368, 370, 372, 448, 452, 462, 464, 466, 468, 472],
  [132, 140, 142, 148, 150, 152, 158, 230, 232, 242, 250, 252],
  [127, 82, 90, 94, 96, 66, 74, 110, 118],
  [127, 66, 74, 82, 94, 90],
  [449, 154, 146, 156, 130, 134],
  [309, 80, 92, 82, 90, 72, 64, 78],
  [299, 448, 462, 478, 458, 464, 466, 470, 472],
  [319, 472, 478, 448, 462, 458, 464, 466, 470],
  [295],
  [459],
  [467],
  [313, 308, 462, 448, 464, 470, 472, 478],
  [315],
  [479],
  [308, 464, 448, 470, 472, 462],
  [92, 90, 82, 470, 448, 462, 464, 452, 472],
  [39, 76, 66, 74, 82, 86, 88, 94],
  [60, 48, 46, 40, 38, 448, 450, 462, 464, 470, 472],
  [101, 104, 48, 50, 96, 38, 110, 118, 120, 126],
  [104, 120, 48, 50, 96, 110, 118, 38, 94, 74, 82, 66, 90]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [120, 96, 46, 48, 32, 40, 118, 50, 38, 110, 94, 74, 82, 66, 90],
  [96, 118, 54, 52, 56, 110, 46, 48, 32, 40, 38, 50, 94, 74, 82, 66, 90],
  [118, 110, 46, 48, 32, 40, 50, 54, 52, 56, 38, 94, 74, 82, 66, 90],
  [110, 54, 38, 52, 56, 46, 48, 32, 40, 50, 94, 74, 82, 66, 90],
  [48, 40, 46, 38, 94, 74, 82, 66, 90, 448, 450, 462, 464, 470, 472],
  [49, 38, 448, 450, 462, 464, 470, 472],
  [53, 38, 94, 74, 82, 66, 90, 448, 450, 462, 464, 470, 472],
  [90, 82, 448, 462, 464, 470, 472, 452],
  [82, 452, 462, 464, 470, 472, 448],
  [452, 464, 462, 448, 470, 472],
  [38, 76, 92, 66, 72, 74, 86, 88, 94, 448, 462, 464, 470, 472],
  [83, 464, 462, 448, 470, 472],
  [77, 309],
  [89, 312, 300, 310, 318, 298],
  [87, 312, 300, 310, 318, 298],
  [79, 72, 92, 448, 462, 464, 470, 472],
  [95, 312, 300, 310, 318, 298],
  [81, 39],
  [39, 90, 88, 86, 94, 309, 92, 82, 72, 78],
  [65, 38, 72, 92, 448, 462, 464, 470, 472]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [90, 72, 92, 448, 462, 464, 470, 472],
  [72, 92, 448, 462, 464, 470, 472],
  [73, 464, 462, 448, 470, 472],
  [464, 448, 462, 470, 472],
  [147],
  [229, 132, 148, 150, 152, 158, 140, 142],
  [242, 252, 148, 150, 152, 158, 140, 132, 232, 230, 142],
  [243, 250, 140, 148, 158, 152, 150, 228, 304, 142, 296, 316],
  [253],
  [317],
  [231],
  [117, 66, 90, 86, 74, 88],
  [96, 110, 66, 126, 112, 104, 90, 100, 82, 86, 74, 88],
  [27],
  [159],
  [144, 132, 134, 130, 148, 150, 152, 154, 142],
  [242, 140, 152, 148, 142, 132, 150],
  [305],
  [296, 140, 152, 150, 148, 142],
  [297]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [148, 152, 150, 142],
  [40, 46, 140, 60, 130, 144, 76, 94, 66, 82, 88, 74, 86, 48, 142],
  [451],
  [464, 472, 130, 154, 134, 156, 470, 142],
  [472, 470, 134, 154, 156, 144, 130, 142],
  [470, 134, 154, 156, 144, 130, 142],
  [46, 48, 60, 140, 130, 144, 76, 94, 66, 82, 88, 74, 86, 142],
  [47, 144, 140, 142, 130],
  [60, 40, 140, 142, 130, 144, 76, 94, 66, 82, 88, 74, 86],
  [40, 144, 74, 94, 82, 66, 90, 140, 142, 130, 118, 76, 88, 86],
  [150, 152, 130, 94, 66, 82, 88, 74, 86, 142, 90, 118, 140],
  [151, 118, 130, 94, 66, 82, 88, 74, 86, 142, 90, 140],
  [118, 90, 140, 130, 94, 66, 82, 88, 74, 86, 142],
  [90, 94, 86, 66, 74, 88, 140, 130, 82, 142],
  [94, 82, 66, 74, 86, 88, 140, 130, 142],
  [133],
  [145],
  [83, 130, 140, 142],
  [150, 90, 86, 88, 140, 130, 142],
  [90, 88, 86, 140, 130, 142]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [88, 86, 140, 130, 142],
  [57],
  [33, 60, 140, 40, 38, 142, 130],
  [60, 38, 140, 40, 142, 130],
  [38, 40, 74, 94, 66, 90, 140, 142, 130],
  [150, 308, 142, 140],
  [331, 464, 452, 448, 462, 468],
  [349, 48, 46, 40, 52, 32, 50, 60],
  [344, 40, 46, 52, 32, 50, 60, 48, 464, 452, 448, 462, 468],
  [353, 40, 46, 52, 48, 32, 54, 60],
  [370, 362, 350, 346, 322, 448, 452, 462, 464, 468, 472, 46, 40, 52, 48, 32, 54, 60, 358, 354, 348],
  [362, 354, 48, 50, 54, 358, 52, 448, 452, 462, 464, 468, 472, 46, 40, 32, 60],
  [363, 348, 350, 346, 322, 472, 448, 452, 462, 464, 468],
  [359, 382, 140, 152, 148, 346, 348, 328, 322, 352, 362, 370, 366, 142],
  [383, 48, 50, 54, 52, 448, 452, 462, 464, 468, 472, 46, 40, 32, 60],
  [355, 346, 140, 152, 148, 142, 348, 328, 322],
  [40, 60, 152, 148, 142, 448, 452, 462, 464, 468, 472, 140, 74, 94, 66, 90, 130],
  [60, 152, 148, 142, 448, 452, 462, 464, 468, 472, 140, 74, 94, 66, 90, 130],
  [89, 130, 140, 142],
  [130, 140, 142]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [131],
  [142],
  [19],
  [7],
  [9],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 260 then (if i < 120 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 80 then rowsAtPart3[i-60]?.getD [] else (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []))) else (if i < 180 then (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])) else (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD [])))) else (if i < 400 then (if i < 320 then (if i < 280 then rowsAtPart13[i-260]?.getD [] else (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD [])) else (if i < 360 then (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD []) else (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD []))) else (if i < 460 then (if i < 420 then rowsAtPart20[i-400]?.getD [] else (if i < 440 then rowsAtPart21[i-420]?.getD [] else rowsAtPart22[i-440]?.getD [])) else (if i < 500 then (if i < 480 then rowsAtPart23[i-460]?.getD [] else rowsAtPart24[i-480]?.getD []) else (if i < 520 then rowsAtPart25[i-500]?.getD [] else rowsAtPart26[i-520]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 3),
  (1, 0, 2, 4),
  (1, 0, 2, 13),
  (1, 0, 2, 14),
  (1, 0, 3, 5),
  (1, 0, 3, 6),
  (1, 0, 3, 8),
  (1, 0, 3, 9),
  (1, 0, 3, 10),
  (1, 0, 3, 11),
  (1, 0, 3, 12),
  (1, 0, 3, 15),
  (1, 0, 4, 5),
  (1, 0, 4, 6),
  (1, 0, 4, 8),
  (1, 0, 4, 9),
  (1, 0, 4, 10),
  (1, 0, 4, 11),
  (1, 0, 4, 12),
  (1, 0, 4, 15)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 5, 13),
  (1, 0, 5, 14),
  (1, 0, 6, 13),
  (1, 0, 6, 14),
  (1, 0, 8, 13),
  (1, 0, 8, 14),
  (1, 0, 9, 13),
  (1, 0, 9, 14),
  (1, 0, 10, 13),
  (1, 0, 10, 14),
  (1, 0, 11, 13),
  (1, 0, 11, 14),
  (1, 0, 12, 13),
  (1, 0, 12, 14),
  (1, 0, 13, 15),
  (1, 0, 14, 15),
  (1, 1, 0, 3),
  (1, 1, 0, 4),
  (1, 1, 0, 10),
  (1, 1, 0, 11)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 0, 12),
  (1, 1, 0, 14),
  (1, 1, 3, 4),
  (1, 1, 3, 7),
  (1, 1, 3, 8),
  (1, 1, 3, 9),
  (1, 1, 3, 10),
  (1, 1, 3, 11),
  (1, 1, 3, 12),
  (1, 1, 3, 14),
  (1, 1, 4, 7),
  (1, 1, 4, 8),
  (1, 1, 4, 9),
  (1, 1, 4, 10),
  (1, 1, 4, 11),
  (1, 1, 4, 12),
  (1, 1, 4, 14),
  (1, 1, 7, 10),
  (1, 1, 7, 11),
  (1, 1, 7, 12)
]

def keysAtPart3 : Array (Key) := #[
  (1, 1, 7, 14),
  (1, 1, 8, 10),
  (1, 1, 8, 11),
  (1, 1, 8, 12),
  (1, 1, 8, 14),
  (1, 1, 9, 14),
  (1, 1, 10, 14),
  (1, 1, 11, 14),
  (1, 1, 12, 14),
  (1, 2, 0, 1),
  (1, 2, 0, 5),
  (1, 2, 0, 6),
  (1, 2, 0, 11),
  (1, 2, 0, 12),
  (1, 2, 0, 13),
  (1, 2, 0, 15),
  (1, 2, 1, 4),
  (1, 2, 1, 7),
  (1, 2, 1, 8),
  (1, 2, 1, 9)
]

def keysAtPart4 : Array (Key) := #[
  (1, 2, 1, 11),
  (1, 2, 1, 12),
  (1, 2, 1, 13),
  (1, 2, 1, 14),
  (1, 2, 4, 5),
  (1, 2, 4, 6),
  (1, 2, 4, 9),
  (1, 2, 4, 11),
  (1, 2, 4, 12),
  (1, 2, 4, 13),
  (1, 2, 4, 14),
  (1, 2, 4, 15),
  (1, 2, 5, 7),
  (1, 2, 5, 8),
  (1, 2, 5, 9),
  (1, 2, 5, 11),
  (1, 2, 5, 12),
  (1, 2, 5, 13),
  (1, 2, 5, 14),
  (1, 2, 6, 7)
]

def keysAtPart5 : Array (Key) := #[
  (1, 2, 6, 8),
  (1, 2, 6, 9),
  (1, 2, 6, 13),
  (1, 2, 6, 14),
  (1, 2, 7, 9),
  (1, 2, 7, 11),
  (1, 2, 7, 12),
  (1, 2, 7, 13),
  (1, 2, 7, 15),
  (1, 2, 8, 9),
  (1, 2, 8, 11),
  (1, 2, 8, 12),
  (1, 2, 8, 13),
  (1, 2, 8, 15),
  (1, 2, 9, 11),
  (1, 2, 9, 12),
  (1, 2, 9, 13),
  (1, 2, 9, 14),
  (1, 2, 9, 15),
  (1, 2, 11, 13)
]

def keysAtPart6 : Array (Key) := #[
  (1, 2, 11, 14),
  (1, 2, 11, 15),
  (1, 2, 12, 13),
  (1, 2, 12, 14),
  (1, 2, 12, 15),
  (1, 2, 13, 14),
  (1, 2, 13, 15),
  (1, 2, 14, 15),
  (1, 3, 0, 1),
  (1, 3, 0, 5),
  (1, 3, 0, 10),
  (1, 3, 0, 11),
  (1, 3, 0, 12),
  (1, 3, 0, 15),
  (1, 3, 1, 2),
  (1, 3, 1, 4),
  (1, 3, 1, 7),
  (1, 3, 1, 8),
  (1, 3, 1, 11),
  (1, 3, 1, 12)
]

def keysAtPart7 : Array (Key) := #[
  (1, 3, 2, 5),
  (1, 3, 2, 10),
  (1, 3, 2, 11),
  (1, 3, 2, 15),
  (1, 3, 4, 5),
  (1, 3, 4, 10),
  (1, 3, 4, 11),
  (1, 3, 4, 12),
  (1, 3, 4, 15),
  (1, 3, 5, 7),
  (1, 3, 5, 8),
  (1, 3, 5, 9),
  (1, 3, 5, 11),
  (1, 3, 5, 12),
  (1, 3, 7, 10),
  (1, 3, 7, 11),
  (1, 3, 7, 12),
  (1, 3, 7, 15),
  (1, 3, 8, 10),
  (1, 3, 8, 11)
]

def keysAtPart8 : Array (Key) := #[
  (1, 3, 8, 12),
  (1, 3, 8, 15),
  (1, 3, 9, 10),
  (1, 3, 9, 11),
  (1, 3, 9, 12),
  (1, 3, 10, 15),
  (1, 3, 11, 15),
  (1, 3, 12, 15),
  (1, 4, 1, 6),
  (1, 4, 1, 7),
  (1, 4, 1, 10),
  (1, 4, 1, 11),
  (1, 4, 1, 15),
  (1, 4, 2, 6),
  (1, 4, 2, 7),
  (1, 4, 2, 8),
  (1, 4, 2, 9),
  (1, 4, 2, 10),
  (1, 4, 2, 11),
  (1, 4, 2, 12)
]

def keysAtPart9 : Array (Key) := #[
  (1, 4, 2, 15),
  (1, 4, 3, 6),
  (1, 4, 3, 10),
  (1, 4, 3, 11),
  (1, 4, 3, 15),
  (1, 4, 6, 7),
  (1, 4, 6, 8),
  (1, 4, 6, 9),
  (1, 4, 6, 10),
  (1, 4, 6, 11),
  (1, 4, 6, 12),
  (1, 4, 6, 13),
  (1, 4, 6, 14),
  (1, 4, 7, 8),
  (1, 4, 7, 9),
  (1, 4, 7, 10),
  (1, 4, 7, 11),
  (1, 4, 7, 12),
  (1, 4, 7, 15),
  (1, 4, 8, 9)
]

def keysAtPart10 : Array (Key) := #[
  (1, 4, 8, 10),
  (1, 4, 8, 11),
  (1, 4, 8, 12),
  (1, 4, 8, 15),
  (1, 4, 9, 10),
  (1, 4, 9, 11),
  (1, 4, 9, 15),
  (1, 4, 10, 11),
  (1, 4, 10, 12),
  (1, 4, 10, 13),
  (1, 4, 10, 14),
  (1, 4, 10, 15),
  (1, 4, 11, 12),
  (1, 4, 11, 13),
  (1, 4, 11, 14),
  (1, 4, 11, 15),
  (1, 4, 12, 15),
  (1, 4, 13, 15),
  (1, 4, 14, 15),
  (1, 7, 2, 3)
]

def keysAtPart11 : Array (Key) := #[
  (1, 7, 2, 4),
  (1, 7, 2, 9),
  (1, 7, 2, 13),
  (1, 7, 2, 14),
  (1, 7, 3, 5),
  (1, 7, 3, 6),
  (1, 7, 3, 9),
  (1, 7, 3, 10),
  (1, 7, 3, 11),
  (1, 7, 3, 15),
  (1, 7, 4, 5),
  (1, 7, 4, 6),
  (1, 7, 4, 9),
  (1, 7, 4, 10),
  (1, 7, 4, 11),
  (1, 7, 4, 15),
  (1, 7, 5, 13),
  (1, 7, 5, 14),
  (1, 7, 6, 13),
  (1, 7, 6, 14)
]

def keysAtPart12 : Array (Key) := #[
  (1, 7, 9, 13),
  (1, 7, 9, 14),
  (1, 7, 10, 13),
  (1, 7, 10, 14),
  (1, 7, 11, 13),
  (1, 7, 11, 14),
  (1, 7, 13, 15),
  (1, 7, 14, 15),
  (1, 9, 3, 5),
  (1, 9, 3, 6),
  (1, 9, 3, 10),
  (1, 9, 3, 11),
  (1, 9, 3, 12),
  (1, 9, 3, 15),
  (1, 9, 4, 5),
  (1, 9, 4, 6),
  (1, 9, 4, 10),
  (1, 9, 4, 11),
  (1, 9, 4, 12),
  (1, 9, 4, 15)
]

def keysAtPart13 : Array (Key) := #[
  (1, 9, 5, 8),
  (1, 9, 5, 10),
  (1, 9, 5, 13),
  (1, 9, 5, 14),
  (1, 9, 6, 8),
  (1, 9, 6, 10),
  (1, 9, 6, 13),
  (1, 9, 6, 14),
  (1, 9, 8, 10),
  (1, 9, 8, 11),
  (1, 9, 8, 12),
  (1, 9, 8, 15),
  (1, 9, 10, 11),
  (1, 9, 10, 12),
  (1, 9, 10, 13),
  (1, 9, 10, 14),
  (1, 9, 10, 15),
  (1, 9, 11, 13),
  (1, 9, 11, 14),
  (1, 9, 12, 13)
]

def keysAtPart14 : Array (Key) := #[
  (1, 9, 12, 14),
  (1, 9, 13, 15),
  (1, 9, 14, 15),
  (1, 10, 1, 12),
  (1, 10, 1, 13),
  (1, 10, 1, 14),
  (1, 10, 4, 12),
  (1, 10, 5, 12),
  (1, 10, 5, 13),
  (1, 10, 5, 14),
  (1, 10, 6, 13),
  (1, 10, 6, 14),
  (1, 10, 12, 13),
  (1, 10, 12, 14),
  (1, 10, 12, 15),
  (1, 10, 13, 15),
  (1, 10, 14, 15),
  (1, 11, 0, 1),
  (1, 11, 0, 3),
  (1, 11, 0, 5)
]

def keysAtPart15 : Array (Key) := #[
  (1, 11, 0, 9),
  (1, 11, 0, 15),
  (1, 11, 1, 2),
  (1, 11, 1, 5),
  (1, 11, 1, 7),
  (1, 11, 1, 8),
  (1, 11, 1, 9),
  (1, 11, 1, 10),
  (1, 11, 1, 15),
  (1, 11, 2, 3),
  (1, 11, 2, 5),
  (1, 11, 2, 15),
  (1, 11, 3, 7),
  (1, 11, 3, 8),
  (1, 11, 3, 9),
  (1, 11, 3, 10),
  (1, 11, 3, 15),
  (1, 11, 4, 5),
  (1, 11, 4, 9),
  (1, 11, 4, 15)
]

def keysAtPart16 : Array (Key) := #[
  (1, 11, 5, 7),
  (1, 11, 5, 8),
  (1, 11, 5, 9),
  (1, 11, 5, 10),
  (1, 11, 5, 15),
  (1, 11, 7, 9),
  (1, 11, 7, 15),
  (1, 11, 8, 15),
  (1, 11, 9, 14),
  (1, 11, 9, 15),
  (1, 11, 10, 15),
  (1, 14, 0, 1),
  (1, 14, 0, 2),
  (1, 14, 0, 5),
  (1, 14, 0, 7),
  (1, 14, 0, 8),
  (1, 14, 0, 9),
  (1, 14, 0, 10),
  (1, 14, 0, 11),
  (1, 14, 0, 12)
]

def keysAtPart17 : Array (Key) := #[
  (1, 14, 0, 15),
  (1, 14, 1, 2),
  (1, 14, 1, 7),
  (1, 14, 1, 8),
  (1, 14, 1, 10),
  (1, 14, 1, 11),
  (1, 14, 2, 5),
  (1, 14, 2, 7),
  (1, 14, 2, 8),
  (1, 14, 2, 9),
  (1, 14, 2, 10),
  (1, 14, 2, 11),
  (1, 14, 2, 12),
  (1, 14, 2, 15),
  (1, 14, 5, 7),
  (1, 14, 5, 8),
  (1, 14, 5, 10),
  (1, 14, 5, 11),
  (1, 14, 5, 12),
  (1, 14, 7, 9)
]

def keysAtPart18 : Array (Key) := #[
  (1, 14, 7, 10),
  (1, 14, 7, 11),
  (1, 14, 7, 12),
  (1, 14, 7, 15),
  (1, 14, 8, 9),
  (1, 14, 8, 10),
  (1, 14, 8, 11),
  (1, 14, 8, 12),
  (1, 14, 8, 15),
  (1, 14, 9, 10),
  (1, 14, 9, 11),
  (1, 14, 9, 12),
  (1, 14, 10, 11),
  (1, 14, 10, 12),
  (1, 14, 10, 15),
  (1, 14, 11, 12),
  (1, 14, 11, 15),
  (1, 14, 12, 15),
  (2, 40421, 0, 0),
  (2, 40038, 0, 0)
]

def keysAtPart19 : Array (Key) := #[
  (2, 56563, 0, 0),
  (2, 56954, 0, 0),
  (2, 56442, 0, 0),
  (2, 40929, 0, 0),
  (2, 7637, 0, 0),
  (2, 56938, 0, 0),
  (2, 34807, 0, 0),
  (2, 33749, 0, 0),
  (2, 40805, 0, 0),
  (2, 40934, 0, 0),
  (2, 40020, 0, 0),
  (2, 40546, 0, 0),
  (2, 39413, 0, 0),
  (2, 32848, 0, 0),
  (2, 36325, 0, 0),
  (2, 39905, 0, 0),
  (2, 39014, 0, 0),
  (2, 40947, 0, 0),
  (2, 33767, 0, 0),
  (2, 40554, 0, 0)
]

def keysAtPart20 : Array (Key) := #[
  (2, 56418, 0, 0),
  (2, 22997, 0, 0),
  (2, 56821, 0, 0),
  (2, 57339, 0, 0),
  (2, 39921, 0, 0),
  (2, 50133, 0, 0),
  (2, 50163, 0, 0),
  (2, 32882, 0, 0),
  (2, 33763, 0, 0),
  (2, 40404, 0, 0),
  (2, 40276, 0, 0),
  (2, 39923, 0, 0),
  (2, 33783, 0, 0),
  (2, 40673, 0, 0),
  (2, 38885, 0, 0),
  (2, 53499, 0, 0),
  (2, 36710, 0, 0),
  (2, 39018, 0, 0),
  (2, 36309, 0, 0),
  (2, 37482, 0, 0)
]

def keysAtPart21 : Array (Key) := #[
  (2, 6101, 0, 0),
  (2, 40165, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 220 then (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 160 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else keysAtPart7[i-140]?.getD (3,0,0,0))) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0))))) else (if i < 320 then (if i < 260 then (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0)) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else keysAtPart15[i-300]?.getD (3,0,0,0)))) else (if i < 380 then (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else keysAtPart18[i-360]?.getD (3,0,0,0))) else (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else keysAtPart21[i-420]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(143, 101), (148, 105), (161, 113), (167, 121), (401, 0)],
  [(133, 97), (157, 111), (166, 119), (422, 0)],
  [(332, 453), (334, 463), (335, 465), (337, 469), (338, 471), (339, 473), (340, 479), (409, 0)],
  [(261, 299), (265, 301), (272, 311), (273, 313), (276, 319), (396, 0)],
  [(248, 295), (261, 309), (262, 315), (263, 317), (404, 0)],
  [(253, 295), (276, 309), (281, 315), (282, 317), (404, 0)],
  [(248, 299), (249, 301), (250, 309), (251, 311), (252, 313), (253, 319), (379, 0)],
  [(333, 449), (346, 453), (354, 463), (355, 465), (356, 469), (357, 471), (358, 473), (384, 0)],
  [(336, 449), (349, 453), (359, 463), (364, 465), (369, 469), (370, 471), (371, 473), (384, 0)],
  [(428, 295), (429, 459), (430, 467), (279, 315), (280, 317), (404, 0)],
  [(262, 299), (266, 301), (274, 309), (277, 311), (279, 313), (281, 319), (379, 0)],
  [(340, 449), (353, 453), (363, 463), (368, 465), (374, 469), (376, 471), (377, 473), (384, 0)],
  [(428, 295), (429, 459), (430, 467), (432, 315), (433, 479), (404, 316), (426, 299), (427, 319), (431, 313), (267, 301), (278, 311), (379, 0)],
  [(429, 459), (430, 467), (433, 479), (434, 308), (392, 66), (426, 299), (427, 319), (265, 301), (272, 311), (273, 313), (69, 65), (76, 73), (77, 79), (78, 81), (396, 0)],
  [(36, 33), (42, 41), (43, 47), (44, 49), (49, 61), (399, 0)],
  [(429, 459), (430, 467), (433, 479), (391, 32), (411, 52), (38, 0)],
  [(134, 99), (140, 107), (141, 117), (380, 0)],
  [(422, 127), (438, 101), (401, 112), (137, 99), (150, 107), (158, 117), (380, 0)],
  [(422, 127), (439, 104), (135, 99), (144, 107), (145, 117), (400, 0)],
  [(422, 127), (440, 120), (139, 99), (147, 105), (153, 107), (160, 113), (164, 115), (406, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(423, 127), (441, 96), (128, 99), (129, 107), (130, 117), (132, 121), (400, 0)],
  [(423, 127), (442, 118), (131, 97), (138, 99), (146, 105), (152, 107), (159, 113), (163, 115), (406, 0)],
  [(423, 127), (437, 60), (41, 33), (65, 51), (66, 53), (67, 55), (68, 57), (443, 110), (136, 99), (149, 107), (154, 117), (155, 119), (156, 121), (400, 0)],
  [(429, 459), (430, 467), (433, 479), (61, 53), (64, 61), (411, 0)],
  [(53, 41), (57, 47), (61, 49), (444, 0)],
  [(429, 459), (430, 467), (433, 479), (384, 468), (435, 92), (344, 451), (83, 67), (98, 75), (103, 77), (120, 87), (123, 89), (127, 95), (436, 39), (445, 49), (446, 53), (411, 60), (56, 41), (60, 47), (444, 0)],
  [(447, 90), (74, 65), (82, 67), (89, 73), (97, 75), (102, 77), (107, 79), (112, 81), (119, 87), (122, 89), (125, 93), (126, 95), (403, 0)],
  [(430, 467), (433, 479), (448, 82), (79, 67), (94, 75), (114, 87), (115, 89), (116, 91), (117, 93), (387, 0)],
  [(429, 459), (430, 467), (433, 479), (449, 452), (341, 451), (350, 469), (445, 49), (397, 60), (41, 33), (60, 47), (65, 51), (382, 0)],
  [(79, 67), (86, 73), (94, 75), (101, 77), (114, 87), (115, 89), (117, 93), (118, 95), (450, 38), (36, 33), (43, 47), (44, 49), (45, 51), (382, 0)],
  [(71, 65), (85, 73), (99, 79), (100, 81), (101, 83), (102, 91), (103, 93), (425, 0)],
  [(73, 65), (88, 73), (106, 79), (111, 81), (115, 83), (122, 91), (123, 93), (396, 0)],
  [(72, 65), (87, 73), (105, 79), (110, 81), (114, 83), (119, 91), (120, 93), (396, 0)],
  [(77, 67), (92, 75), (99, 77), (104, 83), (105, 87), (106, 89), (108, 95), (436, 39), (450, 0)],
  [(75, 65), (91, 73), (108, 79), (113, 81), (118, 83), (126, 91), (127, 93), (396, 0)],
  [(78, 67), (93, 75), (100, 77), (109, 83), (110, 87), (111, 89), (113, 95), (436, 0)],
  [(36, 33), (43, 47), (44, 49), (457, 81), (452, 77), (425, 64), (69, 67), (70, 75), (381, 0)],
  [(69, 67), (70, 75), (71, 77), (72, 87), (73, 89), (75, 95), (450, 0)],
  [(429, 459), (430, 467), (433, 479), (434, 308), (449, 452), (451, 83), (455, 79), (426, 299), (427, 319), (265, 301), (272, 311), (273, 313), (452, 77), (341, 451), (350, 469), (453, 89), (454, 87), (456, 95), (458, 39), (397, 60), (445, 49), (459, 65), (41, 33), (60, 47), (396, 80), (78, 67), (93, 75), (381, 0)],
  [(434, 308), (451, 83), (455, 79), (460, 90), (452, 77), (74, 65), (82, 67), (97, 75), (112, 81), (119, 87), (122, 89), (126, 95), (403, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(429, 459), (430, 467), (433, 479), (76, 67), (84, 75), (85, 77), (86, 83), (87, 87), (88, 89), (90, 93), (91, 95), (449, 452), (436, 39), (341, 451), (350, 469), (445, 49), (397, 60), (41, 33), (56, 41), (60, 47), (385, 0)],
  [(429, 459), (430, 467), (433, 479), (434, 308), (449, 452), (451, 83), (462, 73), (426, 299), (427, 319), (265, 301), (272, 311), (273, 313), (452, 77), (341, 451), (350, 469), (461, 92), (453, 89), (454, 87), (456, 95), (83, 67), (98, 75), (125, 91), (436, 39), (397, 60), (445, 49), (56, 41), (60, 47), (444, 0)],
  [(176, 133), (187, 141), (194, 143), (199, 145), (204, 149), (205, 151), (206, 159), (394, 0)],
  [(219, 231), (220, 233), (221, 243), (222, 251), (223, 253), (421, 0)],
  [(421, 250), (465, 229), (236, 235), (238, 237), (242, 245), (244, 247), (246, 255), (416, 0)],
  [(428, 295), (432, 315), (464, 147), (226, 231), (232, 233), (241, 253), (413, 0)],
  [(223, 229), (237, 235), (239, 237), (241, 243), (243, 245), (245, 247), (247, 255), (416, 0)],
  [(263, 299), (267, 301), (275, 309), (278, 311), (280, 313), (282, 319), (379, 0)],
  [(219, 229), (224, 235), (225, 237), (226, 243), (227, 245), (228, 247), (229, 255), (416, 0)],
  [(130, 97), (141, 101), (145, 105), (154, 111), (158, 113), (162, 115), (165, 127), (405, 0)],
  [(405, 114), (471, 117), (151, 107), (163, 119), (164, 121), (402, 0)],
  [(2, 5), (20, 11), (22, 13), (24, 17), (26, 19), (28, 21), (30, 23), (32, 25), (34, 31), (389, 0)],
  [(433, 479), (464, 147), (172, 131), (180, 133), (184, 135), (198, 143), (203, 145), (211, 149), (215, 151), (216, 153), (217, 155), (218, 157), (393, 0)],
  [(433, 479), (464, 147), (474, 159), (393, 156), (378, 140), (192, 0)],
  [(468, 253), (470, 231), (474, 159), (465, 229), (466, 232), (230, 235), (231, 237), (233, 245), (234, 247), (235, 255), (416, 0)],
  [(260, 299), (264, 301), (268, 309), (269, 311), (270, 313), (271, 319), (379, 0)],
  [(428, 295), (432, 315), (464, 147), (469, 317), (474, 159), (477, 305), (383, 144), (175, 133), (465, 229), (476, 242), (240, 251), (467, 0)],
  [(254, 299), (255, 301), (256, 309), (257, 311), (258, 313), (259, 319), (379, 0)],
  [(479, 297), (478, 140), (168, 131), (173, 133), (181, 135), (186, 145), (191, 155), (475, 0)],
  [(464, 147), (474, 159), (436, 39), (399, 32), (38, 53), (39, 55), (40, 57), (408, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(433, 479), (331, 449), (341, 453), (342, 463), (343, 465), (344, 469), (345, 471), (418, 0)],
  [(433, 479), (464, 147), (424, 449), (463, 462), (347, 453), (360, 469), (410, 0)],
  [(433, 479), (464, 147), (483, 464), (348, 453), (365, 469), (390, 0)],
  [(433, 479), (464, 147), (484, 472), (424, 449), (352, 453), (362, 463), (367, 465), (373, 469), (418, 0)],
  [(429, 459), (433, 479), (482, 451), (436, 39), (481, 40), (37, 33), (52, 51), (53, 53), (54, 55), (55, 57), (407, 0)],
  [(464, 147), (474, 159), (43, 39), (50, 41), (57, 53), (58, 55), (59, 57), (60, 61), (408, 0)],
  [(464, 147), (474, 159), (487, 47), (436, 39), (481, 48), (61, 53), (62, 55), (63, 57), (408, 0)],
  [(423, 127), (487, 47), (436, 39), (471, 117), (488, 60), (41, 33), (64, 49), (65, 51), (66, 53), (67, 55), (68, 57), (442, 110), (136, 99), (149, 107), (156, 121), (400, 0)],
  [(428, 295), (432, 315), (464, 147), (469, 317), (474, 159), (479, 297), (480, 148), (200, 145), (395, 308), (487, 47), (452, 77), (489, 40), (51, 49), (56, 61), (486, 0)],
  [(430, 467), (433, 479), (464, 147), (183, 135), (201, 145), (213, 155), (214, 157), (487, 47), (424, 449), (485, 470), (351, 453), (361, 463), (366, 465), (387, 92), (103, 77), (489, 40), (51, 49), (56, 61), (486, 0)],
  [(474, 159), (491, 151), (490, 152), (179, 133), (202, 145), (208, 149), (394, 0)],
  [(423, 127), (492, 118), (131, 97), (142, 101), (146, 105), (155, 111), (159, 113), (472, 0)],
  [(493, 90), (74, 65), (89, 73), (102, 77), (107, 79), (112, 81), (125, 93), (403, 0)],
  [(428, 295), (432, 315), (464, 147), (469, 317), (474, 159), (479, 297), (173, 141), (174, 143), (175, 145), (177, 149), (178, 151), (179, 153), (383, 0)],
  [(479, 297), (186, 141), (193, 143), (200, 149), (201, 151), (202, 153), (478, 0)],
  [(464, 147), (474, 159), (495, 133), (496, 145), (86, 73), (114, 87), (115, 89), (116, 91), (117, 93), (398, 0)],
  [(428, 295), (429, 459), (430, 467), (432, 315), (433, 479), (464, 147), (469, 317), (474, 159), (479, 297), (482, 451), (495, 133), (496, 145), (497, 83), (394, 148), (182, 135), (208, 153), (209, 155), (210, 157), (395, 308), (424, 449), (485, 470), (261, 299), (265, 301), (272, 311), (273, 313), (276, 319), (351, 453), (361, 463), (366, 465), (456, 95), (412, 92), (83, 67), (98, 75), (493, 0)],
  [(429, 459), (430, 467), (433, 479), (464, 147), (482, 451), (496, 145), (497, 83), (498, 150), (183, 135), (213, 155), (214, 157), (424, 449), (485, 470), (351, 453), (361, 463), (366, 465), (412, 92), (83, 67), (98, 75), (127, 95), (493, 0)],
  [(497, 83), (499, 90), (82, 67), (97, 75), (126, 95), (494, 0)],
  [(40, 33), (48, 39), (55, 41), (59, 47), (63, 49), (68, 61), (391, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(464, 147), (474, 159), (496, 145), (501, 57), (38, 53), (39, 55), (408, 0)],
  [(464, 147), (474, 159), (496, 145), (501, 57), (502, 33), (487, 47), (391, 48), (61, 53), (62, 55), (408, 0)],
  [(496, 145), (501, 57), (497, 83), (503, 60), (487, 47), (423, 127), (41, 33), (64, 49), (65, 51), (66, 53), (67, 55), (443, 110), (136, 99), (149, 107), (154, 117), (155, 119), (156, 121), (400, 0)],
  [(428, 295), (432, 315), (464, 147), (469, 317), (474, 159), (479, 297), (495, 133), (496, 145), (394, 148), (395, 152), (208, 0)],
  [(429, 459), (430, 467), (433, 479), (482, 451), (287, 345), (288, 347), (289, 349), (386, 0)],
  [(285, 323), (289, 331), (291, 333), (293, 345), (296, 351), (417, 0)],
  [(429, 459), (430, 467), (433, 479), (482, 451), (507, 349), (506, 331), (386, 346), (284, 323), (290, 333), (295, 351), (417, 0)],
  [(297, 355), (298, 359), (299, 363), (300, 371), (301, 383), (419, 0)],
  [(430, 467), (506, 331), (509, 353), (419, 382), (311, 357), (319, 361), (326, 367), (327, 369), (330, 373), (420, 0)],
  [(507, 349), (508, 344), (509, 353), (283, 323), (292, 347), (294, 351), (510, 370), (318, 361), (325, 367), (328, 381), (329, 383), (415, 0)],
  [(430, 467), (299, 353), (310, 357), (317, 361), (320, 367), (321, 369), (322, 371), (323, 373), (506, 331), (420, 0)],
  [(464, 147), (474, 159), (495, 133), (496, 145), (309, 357), (313, 369), (315, 373), (414, 0)],
  [(308, 355), (316, 359), (324, 363), (511, 0)],
  [(464, 147), (474, 159), (495, 133), (496, 145), (297, 353), (302, 357), (303, 363), (304, 367), (305, 369), (306, 371), (307, 373), (308, 383), (414, 0)],
  [(496, 145), (503, 38), (487, 47), (36, 33), (44, 49), (45, 51), (46, 53), (47, 55), (507, 349), (508, 344), (509, 353), (514, 383), (283, 323), (286, 329), (292, 347), (294, 351), (515, 355), (512, 363), (511, 358), (312, 367), (314, 371), (513, 0)],
  [(429, 459), (433, 479), (482, 451), (496, 145), (501, 57), (516, 40), (487, 47), (37, 33), (42, 39), (51, 49), (52, 51), (53, 53), (54, 55), (407, 0)],
  [(464, 147), (496, 145), (73, 65), (81, 67), (88, 73), (96, 75), (106, 79), (111, 81), (115, 83), (122, 91), (123, 93), (124, 95), (425, 309), (505, 150), (183, 135), (207, 149), (212, 153), (213, 155), (214, 157), (424, 449), (485, 470), (351, 453), (361, 463), (366, 465), (372, 469), (375, 473), (517, 60), (49, 39), (56, 41), (504, 0)],
  [(464, 147), (496, 145), (497, 83), (518, 89), (500, 86), (72, 65), (80, 67), (87, 73), (95, 75), (105, 79), (110, 81), (119, 91), (120, 93), (121, 95), (425, 309), (505, 150), (183, 135), (207, 149), (212, 153), (213, 155), (214, 157), (424, 449), (485, 470), (351, 453), (361, 463), (366, 465), (372, 469), (375, 473), (517, 60), (49, 39), (56, 41), (504, 0)],
  [(474, 159), (495, 133), (496, 145), (168, 141), (169, 143), (170, 149), (171, 151), (394, 0)],
  [(520, 131), (519, 140), (188, 149), (189, 151), (190, 153), (480, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(464, 147), (473, 27), (474, 159), (495, 133), (496, 145), (521, 142), (7, 7), (15, 9), (27, 29), (185, 141), (195, 149), (196, 151), (197, 153), (388, 0)],
  [(522, 19), (0, 5), (4, 11), (5, 13), (6, 17), (8, 21), (9, 23), (10, 25), (11, 31), (389, 0)],
  [(522, 19), (1, 5), (12, 11), (13, 13), (14, 17), (16, 21), (17, 23), (18, 25), (19, 31), (389, 0)],
  [(464, 147), (473, 27), (474, 159), (495, 133), (496, 145), (521, 142), (522, 19), (523, 7), (524, 9), (185, 141), (195, 149), (196, 151), (197, 153), (388, 28), (3, 5), (21, 11), (23, 13), (25, 17), (29, 21), (31, 23), (33, 25), (35, 31), (389, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 482 then (if i < 442 then hintsAtPart0[i-422]?.getD [] else (if i < 462 then hintsAtPart1[i-442]?.getD [] else hintsAtPart2[i-462]?.getD [])) else (if i < 502 then hintsAtPart3[i-482]?.getD [] else (if i < 522 then hintsAtPart4[i-502]?.getD [] else hintsAtPart5[i-522]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (422+i)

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
theorem allSeedsChunk416 : (List.range' 416 6).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 422) : testSeed i = true := by
  have partition : List.range 422 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 6) := by decide +kernel
  have all : (List.range 422).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416]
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
theorem allRupChunk96 : (List.range' 96 8).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 104) : testRup i = true := by
  have partition : List.range 104 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 8) := by decide +kernel
  have all : (List.range 104).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 422 525 allSeeds
  · intro j lo hi
    have check := allRup (j-422) (by omega)
    have e : 422+(j-422) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30178_aux

theorem PEqualNP.Outside.L_lib_30178 :
    let N : List (List ℕ) := [[1, 7], [2, 13], [3, 10], [6, 14], [0, 5], [0, 1], [4, 15], [1, 8], [2, 9], [1, 2], [3, 11], [6, 12], [3, 6], [2, 3], [4, 6], [4, 5]]
    ∀ M : List (List ℕ), M.length = 16 →
      (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 13 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30178_aux.verified M hM
