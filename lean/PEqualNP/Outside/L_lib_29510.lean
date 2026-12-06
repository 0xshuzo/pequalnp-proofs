import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29510_aux
def base : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 5], [5, 6], [6, 7], [15, 16], [8, 9], [9, 10], [17, 18], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [7, 8, 16], [7, 8], [0, 10, 18], [0, 10]]
def n : ℕ := 19
def s : ℕ := 0
def t : ℕ := 4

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
  [79, 87],
  [79, 89],
  [79, 91],
  [79, 93],
  [79, 95],
  [79, 97],
  [79, 101],
  [79, 103],
  [79, 105],
  [79, 107],
  [79, 109],
  [79, 111],
  [87, 89],
  [87, 93],
  [87, 97],
  [87, 101],
  [87, 103],
  [87, 109],
  [89, 91],
  [89, 93]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [89, 95],
  [89, 97],
  [89, 99],
  [89, 101],
  [89, 103],
  [89, 105],
  [89, 107],
  [89, 109],
  [89, 111],
  [89, 113],
  [91, 93],
  [91, 97],
  [91, 101],
  [91, 109],
  [93, 95],
  [93, 97],
  [93, 99],
  [93, 101],
  [93, 103],
  [93, 105]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [93, 107],
  [93, 109],
  [93, 111],
  [93, 113],
  [95, 97],
  [97, 99],
  [97, 101],
  [97, 103],
  [97, 105],
  [97, 107],
  [97, 109],
  [97, 111],
  [97, 113],
  [101, 103],
  [101, 105],
  [101, 107],
  [103, 105],
  [103, 109],
  [105, 109],
  [107, 109]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [119, 127],
  [119, 129],
  [119, 131],
  [119, 133],
  [119, 135],
  [119, 145],
  [119, 147],
  [119, 149],
  [127, 129],
  [127, 133],
  [127, 139],
  [127, 141],
  [127, 145],
  [127, 151],
  [129, 131],
  [129, 135],
  [129, 139],
  [129, 141],
  [131, 133],
  [131, 139]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [131, 141],
  [131, 145],
  [131, 151],
  [133, 135],
  [133, 139],
  [133, 141],
  [133, 145],
  [135, 139],
  [135, 141],
  [135, 145],
  [135, 151],
  [139, 145],
  [139, 147],
  [139, 149],
  [141, 145],
  [141, 147],
  [141, 149],
  [145, 147],
  [145, 149],
  [145, 151]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [191, 195],
  [191, 199],
  [191, 215],
  [191, 217],
  [191, 223],
  [193, 195],
  [193, 199],
  [193, 217],
  [195, 197],
  [195, 207],
  [195, 209],
  [195, 211],
  [195, 213],
  [195, 215],
  [195, 217],
  [195, 219],
  [195, 221],
  [195, 223],
  [195, 225],
  [195, 227]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [197, 199],
  [197, 217],
  [199, 207],
  [199, 209],
  [199, 211],
  [199, 213],
  [199, 215],
  [199, 217],
  [199, 219],
  [199, 221],
  [199, 223],
  [199, 225],
  [199, 227],
  [207, 209],
  [207, 215],
  [207, 217],
  [207, 219],
  [207, 227],
  [209, 211],
  [209, 215]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [209, 217],
  [209, 219],
  [209, 221],
  [209, 223],
  [211, 217],
  [211, 219],
  [211, 227],
  [213, 215],
  [213, 217],
  [213, 223],
  [215, 217],
  [215, 219],
  [215, 221],
  [215, 223],
  [215, 225],
  [215, 227],
  [217, 219],
  [217, 221],
  [217, 223],
  [217, 225]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [217, 227],
  [219, 221],
  [219, 223],
  [219, 227],
  [221, 223],
  [221, 227],
  [223, 225],
  [223, 227],
  [267, 271],
  [267, 275],
  [267, 279],
  [267, 287],
  [267, 291],
  [267, 293],
  [267, 295],
  [267, 299],
  [267, 301],
  [267, 303],
  [269, 271],
  [269, 279]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [269, 295],
  [269, 297],
  [269, 299],
  [271, 273],
  [271, 277],
  [271, 287],
  [271, 289],
  [271, 291],
  [271, 295],
  [271, 297],
  [271, 299],
  [271, 301],
  [271, 303],
  [273, 279],
  [273, 299],
  [275, 287],
  [275, 289],
  [275, 301],
  [275, 303],
  [277, 279]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [277, 291],
  [277, 293],
  [277, 299],
  [279, 287],
  [279, 289],
  [279, 291],
  [279, 295],
  [279, 297],
  [279, 299],
  [279, 301],
  [279, 303],
  [287, 291],
  [287, 293],
  [287, 295],
  [287, 297],
  [287, 299],
  [287, 301],
  [287, 303],
  [289, 291],
  [289, 293]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [289, 295],
  [289, 297],
  [289, 299],
  [289, 301],
  [289, 303],
  [291, 295],
  [291, 297],
  [291, 299],
  [291, 301],
  [291, 303],
  [293, 295],
  [293, 301],
  [293, 303],
  [295, 297],
  [295, 299],
  [295, 301],
  [295, 303],
  [297, 299],
  [297, 303],
  [299, 301]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [299, 303],
  [301, 303],
  [385, 391],
  [385, 395],
  [385, 399],
  [387, 391],
  [387, 395],
  [387, 399],
  [387, 403],
  [387, 409],
  [387, 413],
  [387, 415],
  [387, 417],
  [391, 395],
  [391, 399],
  [391, 403],
  [391, 405],
  [391, 407],
  [391, 409],
  [391, 411]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [391, 413],
  [391, 415],
  [391, 417],
  [395, 399],
  [395, 403],
  [395, 405],
  [395, 407],
  [395, 409],
  [395, 415],
  [395, 417],
  [399, 403],
  [399, 405],
  [399, 407],
  [399, 409],
  [399, 411],
  [399, 415],
  [399, 417],
  [403, 405],
  [403, 409],
  [403, 413]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [403, 415],
  [405, 411],
  [405, 417],
  [407, 409],
  [409, 411],
  [409, 415],
  [411, 413],
  [411, 415],
  [413, 417],
  [415, 417],
  [533, 541],
  [533, 545],
  [533, 549],
  [533, 553],
  [533, 557],
  [533, 559],
  [533, 563],
  [533, 565],
  [541, 543],
  [541, 547]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [541, 551],
  [541, 569],
  [543, 545],
  [543, 549],
  [543, 553],
  [543, 557],
  [543, 559],
  [543, 563],
  [545, 547],
  [545, 551],
  [545, 569],
  [547, 549],
  [547, 553],
  [547, 557],
  [547, 559],
  [547, 563],
  [547, 565],
  [549, 551],
  [549, 569],
  [551, 553]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [551, 557],
  [551, 559],
  [551, 563],
  [553, 555],
  [553, 557],
  [553, 559],
  [553, 567],
  [555, 557],
  [555, 563],
  [557, 559],
  [557, 563],
  [557, 567],
  [559, 563],
  [559, 569],
  [563, 567],
  [565, 569],
  [687, 689],
  [687, 697],
  [687, 701],
  [687, 717]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [689, 691],
  [689, 695],
  [689, 697],
  [689, 699],
  [689, 701],
  [689, 707],
  [689, 709],
  [689, 711],
  [689, 713],
  [689, 715],
  [689, 717],
  [689, 719],
  [691, 697],
  [691, 701],
  [691, 717],
  [695, 697],
  [695, 701],
  [695, 717],
  [697, 699],
  [697, 707]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [697, 713],
  [697, 715],
  [697, 719],
  [699, 701],
  [699, 717],
  [701, 707],
  [701, 709],
  [701, 711],
  [701, 713],
  [701, 715],
  [701, 719],
  [707, 709],
  [707, 713],
  [707, 717],
  [707, 719],
  [713, 717],
  [713, 719],
  [715, 717],
  [717, 719],
  [386, 390, 394, 398, 402, 406, 410, 414]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [390, 394, 398, 402, 408, 412, 414, 416, 540, 544, 548, 552, 556, 558, 562],
  [78, 88, 92, 96, 100, 102, 108],
  [532, 542, 546, 550, 554, 556, 558, 566],
  [194, 198, 208, 218, 222, 226, 686, 690, 694, 700, 706, 708, 710, 714, 718],
  [78, 86, 92, 96, 100, 102, 108, 190, 194, 208, 212, 218, 220, 224, 226],
  [86, 90, 102, 106, 266, 268, 270, 278, 286, 288, 290, 294, 298, 300, 302],
  [78, 86, 88, 92, 96, 100, 104, 108],
  [386, 390, 394, 398, 402, 408, 410, 416],
  [86, 88, 90, 92, 94, 96, 104, 106, 108, 110, 384, 402, 404, 406, 416],
  [86, 90, 102, 108, 266, 268, 270, 278, 286, 288, 290, 294, 296, 300, 302],
  [78, 86, 88, 92, 96, 100, 104, 106],
  [532, 542, 546, 550, 556, 562, 568],
  [86, 90, 104, 266, 268, 270, 278, 286, 288, 290, 292, 296, 298, 300, 302],
  [194, 198, 214, 216, 222, 266, 268, 272, 276, 286, 288, 294, 296, 300, 302],
  [78, 86, 88, 90, 94, 100, 102, 104, 108, 112, 688, 700, 706, 714, 718],
  [532, 542, 546, 550, 554, 558, 566],
  [118, 140, 190, 192, 196, 206, 208, 210, 212, 214, 218, 220, 222, 224, 226],
  [78, 86, 90, 100, 102, 266, 270, 278, 286, 288, 294, 296, 298, 300, 302],
  [126, 128, 130, 132, 134, 144, 146, 148, 384, 386, 402, 404, 406, 408, 416],
  [78, 86, 96, 100, 102, 190, 194, 206, 208, 212, 218, 220, 222, 224, 226]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [78, 86, 90, 96, 100, 102, 106, 110, 266, 270, 278, 288, 294, 298, 302],
  [78, 86, 88, 92, 96, 102, 106],
  [386, 390, 394, 398, 404, 408, 412, 414],
  [118, 126, 130, 134, 138, 140, 144, 386, 394, 398, 402, 408, 412, 414, 416],
  [118, 126, 130, 134, 138, 140, 146, 148, 386, 394, 398, 402, 408, 410, 416],
  [394, 398, 402, 408, 410, 414, 416, 540, 542, 544, 548, 552, 556, 558, 564],
  [78, 86, 88, 90, 94, 98, 102, 106, 110, 112, 688, 700, 708, 712, 716],
  [270, 274, 278, 290, 292, 298, 302, 686, 690, 694, 698, 706, 712, 714, 718],
  [118, 128, 132, 138, 140, 150, 686, 690, 696, 700, 706, 712, 714, 716, 718],
  [86, 88, 90, 92, 94, 106, 108, 112, 686, 688, 706, 708, 710, 712, 718],
  [78, 86, 90, 96, 100, 102, 112, 266, 270, 278, 288, 294, 296, 298, 300],
  [78, 86, 88, 90, 96, 100, 102, 106, 266, 270, 288, 294, 298, 300, 302],
  [78, 86, 90, 96, 98, 102, 106, 266, 270, 278, 290, 294, 298, 300, 302],
  [194, 198, 206, 210, 214, 216, 220, 222, 386, 390, 398, 402, 408, 414, 416],
  [78, 86, 90, 94, 100, 102, 106, 110, 112, 688, 696, 700, 706, 712, 716],
  [78, 86, 90, 94, 100, 102, 104, 106, 112, 688, 696, 700, 706, 716, 718],
  [78, 86, 90, 94, 98, 102, 104, 106, 112, 688, 696, 700, 708, 716, 718],
  [194, 198, 208, 214, 216, 220, 226, 686, 690, 694, 700, 706, 712, 716, 718],
  [270, 274, 278, 286, 290, 292, 298, 300, 386, 390, 394, 402, 408, 410, 416],
  [194, 198, 214, 216, 220, 266, 268, 272, 276, 286, 288, 294, 298, 300, 302]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [145, 190, 192, 196, 206, 208, 210, 212, 214, 218, 220, 222, 224, 226],
  [141, 144, 384, 386, 402, 404, 406, 408, 416],
  [195, 206, 386, 402, 404, 406, 408, 416, 384, 208, 210, 212, 214, 218, 220, 222, 224, 226],
  [206, 208, 386, 402, 404, 406, 408, 416, 384, 210, 212, 214, 218, 220, 222, 224, 226, 216, 390, 398, 414],
  [119, 144, 384, 386, 402, 404, 406, 408, 416],
  [105],
  [718, 706, 78, 86, 106, 112, 90, 94, 688, 700, 102, 88, 108, 100],
  [706, 700, 78, 100, 86, 106, 110, 112, 90, 94, 688, 102, 88, 108],
  [700, 688, 78, 98, 86, 106, 112, 90, 94, 102, 100, 110, 88, 108],
  [271, 276, 216, 222, 198, 214, 194, 286, 288, 294, 296, 300, 302],
  [270, 278, 96, 78, 86, 106, 90, 98, 102, 290, 294, 298, 300, 302, 686, 292, 690, 694, 698, 706, 712, 714, 718],
  [271, 286, 222, 198, 214, 194, 216, 288, 294, 296, 300, 302],
  [291, 294, 88, 96, 78, 102, 106, 86, 298, 300, 302],
  [303, 112, 96, 78, 86, 102, 90, 100],
  [691, 98, 78, 86, 106, 112, 90, 94, 102, 100, 110, 88, 108],
  [687, 98, 78, 86, 106, 112, 90, 94, 102, 100, 110, 88, 108],
  [695, 98, 78, 86, 106, 112, 90, 94, 102, 100, 110, 88, 108],
  [294, 278, 78, 86, 106, 102, 270, 698, 300, 298, 96, 706, 712, 714, 718, 88],
  [278, 298, 270, 86, 300, 78, 106, 102, 698, 96, 706, 712, 714, 718, 88],
  [298, 300, 88, 96, 78, 102, 106, 86, 270, 698, 706, 712, 714, 718]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [300, 698, 86, 270, 88, 96, 78, 106, 102, 706, 712, 714, 718],
  [301, 270, 96, 78, 86, 106, 110, 90, 100, 302, 102],
  [699, 98, 78, 86, 106, 112, 90, 94, 102, 100, 110, 88, 108],
  [715, 98, 78, 86, 106, 112, 90, 94, 102, 100, 110, 88, 108],
  [701, 270, 88, 96, 78, 106, 102, 86],
  [270, 106, 88, 96, 78, 86, 102],
  [199, 222, 96, 86, 100, 194, 78, 102],
  [217, 208, 96, 86, 100, 194, 78, 102, 222],
  [553],
  [394, 544, 402, 398, 414, 408, 416, 562, 548, 390, 540, 556, 558],
  [195, 386, 408, 404, 406, 402, 416, 384],
  [86, 78, 296, 270, 266, 298, 286, 288, 290, 292, 268, 278, 300, 302],
  [78, 296, 270, 266, 298, 286, 288, 290, 292, 268, 278, 300, 302],
  [296, 272, 286, 288, 268, 300, 302, 194, 222, 214, 198, 216, 294, 266],
  [79, 384, 416, 402, 404, 406],
  [106, 92, 88, 96, 86, 78, 270],
  [92, 88, 96, 78, 86, 270],
  [93, 90, 286, 86, 270, 78, 302, 266, 300, 294, 296, 298, 278, 288],
  [101, 270],
  [89, 270, 286, 86, 78, 302, 266, 300, 294, 296, 298, 278, 288]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [97, 270, 286, 86, 78, 302, 266, 300, 294, 296, 298, 278, 288],
  [269, 286, 86, 78, 302, 266, 300, 288],
  [93, 270],
  [278, 298, 266, 286, 288, 270, 78, 296, 300, 302, 86, 96],
  [217, 96, 86, 100, 102, 78],
  [215, 96, 100, 78, 92, 86, 102, 108],
  [279, 296, 288, 268, 300, 302, 194, 216, 214, 198, 222, 286, 266],
  [296, 222, 288, 300, 302, 194, 286, 266, 270, 78, 86, 96],
  [297, 96, 78, 86, 270, 302, 300, 266],
  [96, 270, 78, 194, 288, 300, 302, 286, 266, 86],
  [298, 278, 266, 286, 288, 270, 296, 78, 300, 302, 86, 90, 102],
  [278, 296, 86, 270, 266, 300, 90, 108, 288, 286, 102, 302, 78],
  [223, 272, 268, 194, 294, 266, 286, 288, 298, 276, 300, 302],
  [214, 198, 384, 402, 404, 406, 408, 416, 288, 268, 300, 302, 279, 386, 296, 286, 266],
  [700, 706, 226, 218, 222, 208, 198, 718, 194, 78, 98, 86, 106, 112, 90, 94, 102, 100, 110, 88, 108],
  [706, 718, 90, 94, 106, 108, 112, 92, 86, 88, 226, 218, 222, 208, 198, 194, 78, 98, 102, 100, 110],
  [707, 98, 78, 86, 106, 112, 90, 94, 102, 100, 110, 88, 108],
  [688, 88, 90, 94, 106, 108, 112, 92, 86, 78, 98, 102, 100, 110],
  [219, 198, 222, 194, 386, 390, 398, 402, 408, 414, 416],
  [295, 270, 286, 288, 266, 78, 300, 302, 86, 90, 102]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [215, 198, 222, 218, 700, 718, 194, 78, 98, 86, 106, 112, 90, 94, 102, 100, 110, 88, 108],
  [227, 214, 222, 194, 198, 386, 390, 398, 402, 408, 414, 416],
  [198, 222, 194, 386, 390, 398, 402, 408, 414, 416, 700, 218, 718, 78, 98, 86, 106, 112, 90, 94, 102, 100, 110, 88, 108],
  [222, 218, 386, 404, 406, 416, 384, 390, 402, 408, 398, 414, 700, 718, 98, 86, 106, 112, 90, 94, 102, 100, 110, 88, 108],
  [223, 718, 690, 686, 700, 706, 694, 712, 716],
  [103],
  [92, 208, 226, 108, 86, 88, 222, 218, 198, 194, 78, 100],
  [267, 718, 706, 686, 694, 698, 714, 690, 712],
  [287, 718, 706, 686, 694, 698, 714, 690, 712],
  [289, 718, 706, 686, 694, 698, 714, 690, 712],
  [398, 390, 386, 402, 408, 416, 194, 98, 106, 198, 222, 218, 78, 700, 86, 718, 112, 90, 94, 100, 110, 88, 108],
  [390, 386, 286, 290, 292, 298, 300, 270, 278, 274, 402, 408, 416, 194, 98, 106, 198, 222, 218, 78, 700, 86, 718, 112, 90, 94, 100, 110, 88, 108],
  [129, 144, 412, 118, 140, 394, 386, 398, 402, 408, 414, 416],
  [130, 126, 134, 144, 384, 386, 402, 404, 406, 408, 416, 394, 412, 118, 140, 398, 414],
  [131, 718, 716, 714, 686, 690, 696, 700, 706, 712],
  [151, 384, 130, 386, 402, 404, 406, 408, 416, 394, 412, 118, 140, 398, 414],
  [386, 408, 402, 416, 118, 140, 128, 138, 696, 700, 712, 716, 718, 290, 292, 298, 300, 270, 278, 274, 194, 98, 106, 198, 222, 218, 78, 86, 112, 90, 94, 100, 110, 88, 108],
  [563],
  [559],
  [533, 390, 394, 408, 416, 414, 402, 398, 556]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [390, 414, 394, 408, 416, 402, 398, 556, 546, 550, 542],
  [569, 414, 408, 416, 394, 402, 398, 410, 556, 542],
  [414, 394, 408, 416, 402, 398, 556, 542, 546, 550],
  [394, 398, 402, 408, 416, 556, 542, 546, 550],
  [88, 106, 700, 688, 86, 78, 718, 706, 100, 96],
  [106, 86, 696, 716, 100, 78, 700, 706, 688, 718, 96],
  [107],
  [414, 398, 416, 402, 408, 394, 542, 547],
  [409],
  [390, 404, 394, 386, 398, 414, 402, 416],
  [557],
  [415],
  [390, 386, 398, 394, 402, 416],
  [542, 550, 398, 394, 416, 402],
  [217, 226, 218, 222, 214, 404, 402, 384, 406, 386, 416],
  [97, 688, 700],
  [88, 96, 78, 270],
  [717, 267],
  [707, 270, 78],
  [717, 714, 270, 194, 302, 286, 96, 718, 78]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [714, 688, 270, 194, 302, 286, 96, 718, 696, 78],
  [688, 696, 78, 96, 718, 270, 194, 302, 286],
  [689, 718, 270, 194, 302, 286, 96, 78],
  [718, 96, 270, 194, 302, 286, 78],
  [96, 270, 78, 194, 302, 286],
  [278, 300, 270, 266, 288, 90, 86, 286, 302, 108, 78],
  [214, 268, 404, 402, 384, 406, 386, 416, 288, 222, 300, 302, 279, 286, 266],
  [215, 700, 88, 108, 98, 78, 86, 718, 112, 90, 94, 100, 110],
  [300, 270, 402, 384, 406, 386, 416, 302, 286, 404],
  [270, 286, 402, 384, 406, 386, 416, 302, 404],
  [217, 386, 416, 404, 402, 384, 406],
  [214, 222, 404, 402, 384, 406, 386, 416, 271],
  [97, 198, 218, 226, 222, 194, 208],
  [86, 96, 78, 194, 218, 190, 222, 220, 226, 206, 212, 224, 208],
  [286, 302, 402, 384, 406, 386, 416, 404],
  [87, 270],
  [96, 298, 78, 266, 294, 270, 302, 300, 278, 290],
  [302, 384, 402, 406, 386, 416, 404],
  [144, 198, 402, 386, 416, 398, 98, 394, 218, 112, 90, 94, 110, 88, 108],
  [198, 218, 416, 386, 98, 402, 112, 90, 94, 110, 88, 108, 398, 394]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [218, 98, 386, 416, 402, 112, 90, 94, 110, 88, 108, 398, 394],
  [97, 386, 416, 402, 398, 394],
  [386, 416, 402, 398, 394],
  [543, 416, 402, 394, 398],
  [416, 394, 402, 398],
  [394, 398, 402],
  [96, 303, 78],
  [398, 402],
  [402],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 280 then (if i < 140 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 100 then (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []) else (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []))) else (if i < 200 then (if i < 160 then rowsAtPart7[i-140]?.getD [] else (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD [])) else (if i < 240 then (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD []) else (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD [])))) else (if i < 420 then (if i < 340 then (if i < 300 then rowsAtPart14[i-280]?.getD [] else (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD [])) else (if i < 380 then (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD []) else (if i < 400 then rowsAtPart19[i-380]?.getD [] else rowsAtPart20[i-400]?.getD []))) else (if i < 480 then (if i < 440 then rowsAtPart21[i-420]?.getD [] else (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD [])) else (if i < 520 then (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD []) else (if i < 540 then rowsAtPart26[i-520]?.getD [] else rowsAtPart27[i-540]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 2, 1, 5),
  (1, 2, 1, 6),
  (1, 2, 1, 7),
  (1, 2, 1, 8),
  (1, 2, 1, 9),
  (1, 2, 1, 10),
  (1, 2, 1, 12),
  (1, 2, 1, 13),
  (1, 2, 1, 14),
  (1, 2, 1, 15),
  (1, 2, 1, 16),
  (1, 2, 1, 17),
  (1, 2, 5, 6),
  (1, 2, 5, 8),
  (1, 2, 5, 10),
  (1, 2, 5, 12),
  (1, 2, 5, 13),
  (1, 2, 5, 16),
  (1, 2, 6, 7),
  (1, 2, 6, 8)
]

def keysAtPart1 : Array (Key) := #[
  (1, 2, 6, 9),
  (1, 2, 6, 10),
  (1, 2, 6, 11),
  (1, 2, 6, 12),
  (1, 2, 6, 13),
  (1, 2, 6, 14),
  (1, 2, 6, 15),
  (1, 2, 6, 16),
  (1, 2, 6, 17),
  (1, 2, 6, 18),
  (1, 2, 7, 8),
  (1, 2, 7, 10),
  (1, 2, 7, 12),
  (1, 2, 7, 16),
  (1, 2, 8, 9),
  (1, 2, 8, 10),
  (1, 2, 8, 11),
  (1, 2, 8, 12),
  (1, 2, 8, 13),
  (1, 2, 8, 14)
]

def keysAtPart2 : Array (Key) := #[
  (1, 2, 8, 15),
  (1, 2, 8, 16),
  (1, 2, 8, 17),
  (1, 2, 8, 18),
  (1, 2, 9, 10),
  (1, 2, 10, 11),
  (1, 2, 10, 12),
  (1, 2, 10, 13),
  (1, 2, 10, 14),
  (1, 2, 10, 15),
  (1, 2, 10, 16),
  (1, 2, 10, 17),
  (1, 2, 10, 18),
  (1, 2, 12, 13),
  (1, 2, 12, 14),
  (1, 2, 12, 15),
  (1, 2, 13, 14),
  (1, 2, 13, 16),
  (1, 2, 14, 16),
  (1, 2, 15, 16)
]

def keysAtPart3 : Array (Key) := #[
  (1, 3, 2, 6),
  (1, 3, 2, 7),
  (1, 3, 2, 8),
  (1, 3, 2, 9),
  (1, 3, 2, 10),
  (1, 3, 2, 15),
  (1, 3, 2, 16),
  (1, 3, 2, 17),
  (1, 3, 6, 7),
  (1, 3, 6, 9),
  (1, 3, 6, 12),
  (1, 3, 6, 13),
  (1, 3, 6, 15),
  (1, 3, 6, 18),
  (1, 3, 7, 8),
  (1, 3, 7, 10),
  (1, 3, 7, 12),
  (1, 3, 7, 13),
  (1, 3, 8, 9),
  (1, 3, 8, 12)
]

def keysAtPart4 : Array (Key) := #[
  (1, 3, 8, 13),
  (1, 3, 8, 15),
  (1, 3, 8, 18),
  (1, 3, 9, 10),
  (1, 3, 9, 12),
  (1, 3, 9, 13),
  (1, 3, 9, 15),
  (1, 3, 10, 12),
  (1, 3, 10, 13),
  (1, 3, 10, 15),
  (1, 3, 10, 18),
  (1, 3, 12, 15),
  (1, 3, 12, 16),
  (1, 3, 12, 17),
  (1, 3, 13, 15),
  (1, 3, 13, 16),
  (1, 3, 13, 17),
  (1, 3, 15, 16),
  (1, 3, 15, 17),
  (1, 3, 15, 18)
]

def keysAtPart5 : Array (Key) := #[
  (1, 5, 0, 2),
  (1, 5, 0, 4),
  (1, 5, 0, 12),
  (1, 5, 0, 13),
  (1, 5, 0, 16),
  (1, 5, 1, 2),
  (1, 5, 1, 4),
  (1, 5, 1, 13),
  (1, 5, 2, 3),
  (1, 5, 2, 8),
  (1, 5, 2, 9),
  (1, 5, 2, 10),
  (1, 5, 2, 11),
  (1, 5, 2, 12),
  (1, 5, 2, 13),
  (1, 5, 2, 14),
  (1, 5, 2, 15),
  (1, 5, 2, 16),
  (1, 5, 2, 17),
  (1, 5, 2, 18)
]

def keysAtPart6 : Array (Key) := #[
  (1, 5, 3, 4),
  (1, 5, 3, 13),
  (1, 5, 4, 8),
  (1, 5, 4, 9),
  (1, 5, 4, 10),
  (1, 5, 4, 11),
  (1, 5, 4, 12),
  (1, 5, 4, 13),
  (1, 5, 4, 14),
  (1, 5, 4, 15),
  (1, 5, 4, 16),
  (1, 5, 4, 17),
  (1, 5, 4, 18),
  (1, 5, 8, 9),
  (1, 5, 8, 12),
  (1, 5, 8, 13),
  (1, 5, 8, 14),
  (1, 5, 8, 18),
  (1, 5, 9, 10),
  (1, 5, 9, 12)
]

def keysAtPart7 : Array (Key) := #[
  (1, 5, 9, 13),
  (1, 5, 9, 14),
  (1, 5, 9, 15),
  (1, 5, 9, 16),
  (1, 5, 10, 13),
  (1, 5, 10, 14),
  (1, 5, 10, 18),
  (1, 5, 11, 12),
  (1, 5, 11, 13),
  (1, 5, 11, 16),
  (1, 5, 12, 13),
  (1, 5, 12, 14),
  (1, 5, 12, 15),
  (1, 5, 12, 16),
  (1, 5, 12, 17),
  (1, 5, 12, 18),
  (1, 5, 13, 14),
  (1, 5, 13, 15),
  (1, 5, 13, 16),
  (1, 5, 13, 17)
]

def keysAtPart8 : Array (Key) := #[
  (1, 5, 13, 18),
  (1, 5, 14, 15),
  (1, 5, 14, 16),
  (1, 5, 14, 18),
  (1, 5, 15, 16),
  (1, 5, 15, 18),
  (1, 5, 16, 17),
  (1, 5, 16, 18),
  (1, 7, 0, 2),
  (1, 7, 0, 4),
  (1, 7, 0, 6),
  (1, 7, 0, 10),
  (1, 7, 0, 12),
  (1, 7, 0, 13),
  (1, 7, 0, 14),
  (1, 7, 0, 16),
  (1, 7, 0, 17),
  (1, 7, 0, 18),
  (1, 7, 1, 2),
  (1, 7, 1, 6)
]

def keysAtPart9 : Array (Key) := #[
  (1, 7, 1, 14),
  (1, 7, 1, 15),
  (1, 7, 1, 16),
  (1, 7, 2, 3),
  (1, 7, 2, 5),
  (1, 7, 2, 10),
  (1, 7, 2, 11),
  (1, 7, 2, 12),
  (1, 7, 2, 14),
  (1, 7, 2, 15),
  (1, 7, 2, 16),
  (1, 7, 2, 17),
  (1, 7, 2, 18),
  (1, 7, 3, 6),
  (1, 7, 3, 16),
  (1, 7, 4, 10),
  (1, 7, 4, 11),
  (1, 7, 4, 17),
  (1, 7, 4, 18),
  (1, 7, 5, 6)
]

def keysAtPart10 : Array (Key) := #[
  (1, 7, 5, 12),
  (1, 7, 5, 13),
  (1, 7, 5, 16),
  (1, 7, 6, 10),
  (1, 7, 6, 11),
  (1, 7, 6, 12),
  (1, 7, 6, 14),
  (1, 7, 6, 15),
  (1, 7, 6, 16),
  (1, 7, 6, 17),
  (1, 7, 6, 18),
  (1, 7, 10, 12),
  (1, 7, 10, 13),
  (1, 7, 10, 14),
  (1, 7, 10, 15),
  (1, 7, 10, 16),
  (1, 7, 10, 17),
  (1, 7, 10, 18),
  (1, 7, 11, 12),
  (1, 7, 11, 13)
]

def keysAtPart11 : Array (Key) := #[
  (1, 7, 11, 14),
  (1, 7, 11, 15),
  (1, 7, 11, 16),
  (1, 7, 11, 17),
  (1, 7, 11, 18),
  (1, 7, 12, 14),
  (1, 7, 12, 15),
  (1, 7, 12, 16),
  (1, 7, 12, 17),
  (1, 7, 12, 18),
  (1, 7, 13, 14),
  (1, 7, 13, 17),
  (1, 7, 13, 18),
  (1, 7, 14, 15),
  (1, 7, 14, 16),
  (1, 7, 14, 17),
  (1, 7, 14, 18),
  (1, 7, 15, 16),
  (1, 7, 15, 18),
  (1, 7, 16, 17)
]

def keysAtPart12 : Array (Key) := #[
  (1, 7, 16, 18),
  (1, 7, 17, 18),
  (1, 10, 2, 5),
  (1, 10, 2, 7),
  (1, 10, 2, 9),
  (1, 10, 3, 5),
  (1, 10, 3, 7),
  (1, 10, 3, 9),
  (1, 10, 3, 11),
  (1, 10, 3, 14),
  (1, 10, 3, 16),
  (1, 10, 3, 17),
  (1, 10, 3, 18),
  (1, 10, 5, 7),
  (1, 10, 5, 9),
  (1, 10, 5, 11),
  (1, 10, 5, 12),
  (1, 10, 5, 13),
  (1, 10, 5, 14),
  (1, 10, 5, 15)
]

def keysAtPart13 : Array (Key) := #[
  (1, 10, 5, 16),
  (1, 10, 5, 17),
  (1, 10, 5, 18),
  (1, 10, 7, 9),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 7, 13),
  (1, 10, 7, 14),
  (1, 10, 7, 17),
  (1, 10, 7, 18),
  (1, 10, 9, 11),
  (1, 10, 9, 12),
  (1, 10, 9, 13),
  (1, 10, 9, 14),
  (1, 10, 9, 15),
  (1, 10, 9, 17),
  (1, 10, 9, 18),
  (1, 10, 11, 12),
  (1, 10, 11, 14),
  (1, 10, 11, 16)
]

def keysAtPart14 : Array (Key) := #[
  (1, 10, 11, 17),
  (1, 10, 12, 15),
  (1, 10, 12, 18),
  (1, 10, 13, 14),
  (1, 10, 14, 15),
  (1, 10, 14, 17),
  (1, 10, 15, 16),
  (1, 10, 15, 17),
  (1, 10, 16, 18),
  (1, 10, 17, 18),
  (1, 14, 0, 4),
  (1, 14, 0, 6),
  (1, 14, 0, 8),
  (1, 14, 0, 10),
  (1, 14, 0, 12),
  (1, 14, 0, 13),
  (1, 14, 0, 15),
  (1, 14, 0, 16),
  (1, 14, 4, 5),
  (1, 14, 4, 7)
]

def keysAtPart15 : Array (Key) := #[
  (1, 14, 4, 9),
  (1, 14, 4, 18),
  (1, 14, 5, 6),
  (1, 14, 5, 8),
  (1, 14, 5, 10),
  (1, 14, 5, 12),
  (1, 14, 5, 13),
  (1, 14, 5, 15),
  (1, 14, 6, 7),
  (1, 14, 6, 9),
  (1, 14, 6, 18),
  (1, 14, 7, 8),
  (1, 14, 7, 10),
  (1, 14, 7, 12),
  (1, 14, 7, 13),
  (1, 14, 7, 15),
  (1, 14, 7, 16),
  (1, 14, 8, 9),
  (1, 14, 8, 18),
  (1, 14, 9, 10)
]

def keysAtPart16 : Array (Key) := #[
  (1, 14, 9, 12),
  (1, 14, 9, 13),
  (1, 14, 9, 15),
  (1, 14, 10, 11),
  (1, 14, 10, 12),
  (1, 14, 10, 13),
  (1, 14, 10, 17),
  (1, 14, 11, 12),
  (1, 14, 11, 15),
  (1, 14, 12, 13),
  (1, 14, 12, 15),
  (1, 14, 12, 17),
  (1, 14, 13, 15),
  (1, 14, 13, 18),
  (1, 14, 15, 17),
  (1, 14, 16, 18),
  (1, 18, 1, 2),
  (1, 18, 1, 6),
  (1, 18, 1, 8),
  (1, 18, 1, 16)
]

def keysAtPart17 : Array (Key) := #[
  (1, 18, 2, 3),
  (1, 18, 2, 5),
  (1, 18, 2, 6),
  (1, 18, 2, 7),
  (1, 18, 2, 8),
  (1, 18, 2, 11),
  (1, 18, 2, 12),
  (1, 18, 2, 13),
  (1, 18, 2, 14),
  (1, 18, 2, 15),
  (1, 18, 2, 16),
  (1, 18, 2, 17),
  (1, 18, 3, 6),
  (1, 18, 3, 8),
  (1, 18, 3, 16),
  (1, 18, 5, 6),
  (1, 18, 5, 8),
  (1, 18, 5, 16),
  (1, 18, 6, 7),
  (1, 18, 6, 11)
]

def keysAtPart18 : Array (Key) := #[
  (1, 18, 6, 14),
  (1, 18, 6, 15),
  (1, 18, 6, 17),
  (1, 18, 7, 8),
  (1, 18, 7, 16),
  (1, 18, 8, 11),
  (1, 18, 8, 12),
  (1, 18, 8, 13),
  (1, 18, 8, 14),
  (1, 18, 8, 15),
  (1, 18, 8, 17),
  (1, 18, 11, 12),
  (1, 18, 11, 14),
  (1, 18, 11, 16),
  (1, 18, 11, 17),
  (1, 18, 14, 16),
  (1, 18, 14, 17),
  (1, 18, 15, 16),
  (1, 18, 16, 17),
  (2, 174763, 0, 0)
]

def keysAtPart19 : Array (Key) := #[
  (2, 477859, 0, 0),
  (2, 445093, 0, 0),
  (2, 146093, 0, 0),
  (2, 179499, 0, 0),
  (2, 445125, 0, 0),
  (2, 483143, 0, 0),
  (2, 436869, 0, 0),
  (2, 314027, 0, 0),
  (2, 276487, 0, 0),
  (2, 450375, 0, 0),
  (2, 469637, 0, 0),
  (2, 299693, 0, 0),
  (2, 507719, 0, 0),
  (2, 446251, 0, 0),
  (2, 167173, 0, 0),
  (2, 141997, 0, 0),
  (2, 516043, 0, 0),
  (2, 511813, 0, 0),
  (2, 292879, 0, 0),
  (2, 510917, 0, 0)
]

def keysAtPart20 : Array (Key) := #[
  (2, 346949, 0, 0),
  (2, 481925, 0, 0),
  (2, 217771, 0, 0),
  (2, 477835, 0, 0),
  (2, 313995, 0, 0),
  (2, 445059, 0, 0),
  (2, 87301, 0, 0),
  (2, 183467, 0, 0),
  (2, 249163, 0, 0),
  (2, 162823, 0, 0),
  (2, 248645, 0, 0),
  (2, 477957, 0, 0),
  (2, 480069, 0, 0),
  (2, 412203, 0, 0),
  (2, 85317, 0, 0),
  (2, 200005, 0, 0),
  (2, 202053, 0, 0),
  (2, 216363, 0, 0),
  (2, 313515, 0, 0),
  (2, 479019, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 200 then (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 140 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0))))) else (if i < 300 then (if i < 240 then (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)))) else (if i < 360 then (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else keysAtPart17[i-340]?.getD (3,0,0,0))) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else keysAtPart20[i-400]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(65, 119), (94, 141), (396, 0)],
  [(71, 127), (77, 129), (80, 131), (85, 133), (88, 135), (95, 147), (96, 149), (398, 0)],
  [(100, 191), (105, 193), (108, 197), (420, 145), (421, 141), (396, 118), (60, 127), (61, 129), (62, 131), (63, 133), (64, 135), (66, 147), (67, 149), (398, 0)],
  [(422, 195), (413, 198), (101, 191), (106, 193), (120, 197), (420, 145), (421, 141), (396, 118), (60, 127), (61, 129), (62, 131), (63, 133), (64, 135), (66, 147), (67, 149), (398, 0)],
  [(60, 127), (61, 129), (62, 131), (63, 133), (64, 135), (66, 147), (67, 149), (398, 0)],
  [(8, 79), (25, 89), (39, 93), (48, 97), (54, 101), (56, 103), (58, 109), (381, 0)],
  [(425, 105), (394, 714), (361, 697), (377, 717), (415, 0)],
  [(426, 718), (362, 697), (376, 713), (378, 717), (414, 0)],
  [(427, 706), (371, 709), (372, 713), (373, 717), (406, 0)],
  [(168, 267), (178, 269), (183, 273), (393, 0)],
  [(412, 266), (407, 274), (169, 0)],
  [(184, 277), (429, 0)],
  [(172, 267), (187, 271), (205, 279), (211, 287), (218, 289), (226, 297), (401, 92), (30, 91), (37, 101), (397, 0)],
  [(177, 267), (192, 271), (210, 279), (224, 289), (236, 295), (238, 297), (240, 299), (241, 301), (410, 0)],
  [(340, 689), (353, 701), (428, 0)],
  [(336, 689), (338, 701), (428, 0)],
  [(341, 689), (356, 701), (428, 0)],
  [(401, 92), (30, 91), (34, 95), (36, 99), (37, 101), (41, 109), (42, 111), (43, 113), (433, 303), (434, 691), (435, 687), (436, 695), (432, 291), (412, 266), (430, 292), (173, 0)],
  [(425, 105), (401, 92), (437, 294), (30, 91), (174, 267), (180, 269), (213, 287), (220, 289), (225, 291), (230, 293), (233, 297), (236, 303), (392, 0)],
  [(401, 92), (438, 278), (30, 91), (37, 101), (170, 267), (204, 289), (206, 295), (210, 303), (411, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(401, 92), (439, 298), (30, 91), (41, 109), (175, 267), (182, 269), (208, 279), (215, 287), (222, 289), (227, 291), (234, 295), (237, 297), (240, 303), (389, 0)],
  [(176, 267), (209, 279), (223, 289), (235, 295), (239, 299), (400, 0)],
  [(343, 689), (363, 701), (428, 0)],
  [(349, 689), (369, 701), (428, 0)],
  [(363, 699), (365, 707), (368, 713), (369, 715), (370, 719), (401, 92), (440, 300), (30, 91), (37, 101), (42, 111), (241, 303), (441, 0)],
  [(401, 92), (444, 701), (30, 91), (34, 95), (36, 99), (37, 101), (41, 109), (42, 111), (43, 113), (428, 688), (433, 303), (442, 699), (443, 715), (345, 707), (348, 713), (351, 719), (441, 301), (440, 0)],
  [(101, 191), (122, 207), (123, 209), (125, 213), (128, 219), (129, 221), (131, 225), (132, 227), (399, 0)],
  [(103, 191), (135, 207), (148, 213), (156, 219), (157, 221), (159, 225), (160, 227), (399, 0)],
  [(293, 533), (304, 543), (312, 547), (319, 551), (323, 555), (324, 557), (325, 559), (326, 567), (382, 0)],
  [(448, 553), (380, 412), (250, 387), (286, 411), (387, 0)],
  [(109, 207), (110, 209), (111, 211), (112, 213), (113, 215), (115, 219), (116, 221), (117, 223), (118, 225), (119, 227), (422, 0)],
  [(425, 105), (392, 90), (18, 89), (30, 93), (31, 97), (32, 101), (33, 109), (386, 0)],
  [(451, 86), (12, 89), (13, 93), (14, 97), (15, 101), (16, 103), (17, 109), (381, 0)],
  [(425, 105), (431, 271), (393, 276), (199, 279), (200, 291), (201, 293), (202, 299), (452, 78), (0, 87), (2, 91), (392, 0)],
  [(425, 105), (0, 87), (1, 89), (2, 91), (3, 93), (4, 95), (5, 97), (9, 107), (10, 109), (11, 111), (388, 0)],
  [(425, 105), (401, 102), (390, 100), (53, 0)],
  [(425, 105), (455, 106), (55, 101), (59, 109), (386, 0)],
  [(37, 101), (38, 103), (397, 0)],
  [(6, 79), (15, 87), (23, 89), (37, 93), (46, 97), (456, 0)],
  [(18, 91), (23, 101), (24, 103), (397, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(31, 91), (46, 101), (47, 103), (397, 0)],
  [(178, 271), (179, 279), (180, 295), (181, 297), (182, 299), (459, 89), (460, 97), (456, 92), (30, 91), (457, 0)],
  [(3, 79), (13, 87), (19, 89), (35, 97), (38, 103), (40, 107), (445, 0)],
  [(425, 105), (462, 93), (461, 269), (456, 88), (18, 91), (459, 294), (225, 291), (230, 293), (392, 0)],
  [(114, 195), (140, 209), (158, 223), (447, 0)],
  [(102, 191), (113, 195), (139, 209), (147, 213), (151, 219), (152, 221), (154, 225), (155, 227), (384, 0)],
  [(193, 273), (206, 295), (453, 0)],
  [(458, 101), (462, 93), (461, 269), (456, 88), (24, 103), (27, 109), (446, 199), (464, 217), (465, 215), (466, 279), (463, 298), (194, 273), (234, 295), (453, 0)],
  [(181, 269), (207, 279), (214, 287), (221, 289), (226, 291), (233, 295), (237, 299), (462, 93), (456, 88), (18, 91), (24, 103), (26, 107), (385, 0)],
  [(458, 101), (462, 93), (468, 297), (456, 88), (467, 222), (24, 103), (27, 109), (104, 191), (143, 209), (149, 213), (162, 219), (164, 221), (166, 225), (167, 227), (384, 0)],
  [(425, 105), (458, 101), (461, 269), (397, 294), (225, 291), (230, 293), (392, 0)],
  [(461, 269), (470, 298), (227, 291), (234, 295), (389, 0)],
  [(130, 199), (153, 215), (158, 217), (164, 221), (419, 0)],
  [(193, 273), (199, 277), (206, 295), (208, 299), (450, 195), (472, 223), (393, 216), (103, 191), (107, 193), (121, 197), (135, 207), (140, 209), (144, 211), (148, 213), (156, 219), (157, 221), (159, 225), (160, 227), (420, 145), (421, 141), (424, 119), (396, 0)],
  [(426, 688), (434, 691), (435, 687), (436, 695), (443, 715), (346, 709), (347, 711), (383, 0)],
  [(435, 687), (474, 700), (344, 689), (366, 709), (367, 711), (368, 713), (409, 0)],
  [(345, 689), (365, 701), (428, 0)],
  [(428, 700), (435, 687), (476, 707), (366, 709), (367, 711), (368, 713), (370, 719), (409, 0)],
  [(136, 207), (145, 211), (151, 215), (156, 217), (161, 221), (413, 0)],
  [(425, 105), (180, 269), (206, 279), (225, 291), (230, 293), (233, 297), (234, 299), (392, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(139, 209), (155, 227), (476, 707), (474, 0)],
  [(137, 207), (146, 211), (160, 217), (165, 221), (413, 0)],
  [(428, 688), (434, 691), (435, 687), (436, 695), (443, 715), (476, 707), (480, 215), (346, 709), (347, 711), (481, 227), (383, 208), (133, 207), (138, 211), (140, 217), (142, 221), (413, 0)],
  [(454, 79), (450, 195), (482, 198), (122, 207), (123, 209), (124, 211), (125, 213), (126, 215), (127, 217), (129, 221), (131, 225), (132, 227), (423, 0)],
  [(117, 195), (130, 199), (143, 209), (153, 215), (158, 217), (164, 221), (167, 227), (417, 0)],
  [(425, 105), (7, 79), (16, 87), (24, 89), (38, 93), (47, 97), (53, 101), (57, 109), (386, 0)],
  [(425, 105), (485, 103), (386, 96), (31, 91), (44, 95), (45, 99), (49, 107), (51, 111), (52, 113), (476, 707), (477, 688), (475, 718), (351, 0)],
  [(168, 271), (169, 275), (170, 279), (172, 291), (173, 293), (175, 299), (177, 303), (407, 0)],
  [(185, 271), (195, 275), (203, 279), (211, 291), (212, 293), (215, 299), (217, 303), (407, 0)],
  [(186, 271), (196, 275), (204, 279), (218, 291), (219, 293), (222, 299), (224, 303), (407, 0)],
  [(485, 103), (482, 414), (268, 395), (287, 411), (387, 0)],
  [(490, 398), (263, 395), (274, 411), (418, 0)],
  [(68, 127), (74, 131), (75, 135), (76, 139), (403, 0)],
  [(403, 138), (492, 129), (84, 133), (92, 147), (93, 149), (398, 0)],
  [(62, 119), (74, 129), (78, 133), (79, 139), (80, 141), (82, 151), (408, 0)],
  [(73, 127), (90, 135), (99, 145), (493, 0)],
  [(485, 103), (434, 691), (435, 687), (436, 695), (442, 699), (443, 715), (476, 707), (488, 287), (494, 131), (491, 390), (242, 385), (253, 395), (254, 399), (256, 405), (257, 407), (260, 413), (261, 415), (495, 151), (408, 132), (69, 127), (83, 135), (86, 145), (403, 0)],
  [(296, 533), (307, 543), (315, 547), (322, 551), (328, 555), (330, 557), (332, 559), (334, 567), (382, 0)],
  [(497, 563), (295, 533), (306, 543), (314, 547), (321, 551), (329, 557), (333, 569), (391, 0)],
  [(497, 563), (498, 559), (290, 541), (291, 545), (292, 549), (449, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(497, 563), (498, 559), (499, 533), (391, 568), (301, 541), (310, 545), (318, 549), (449, 0)],
  [(448, 553), (498, 559), (301, 541), (310, 545), (318, 549), (335, 565), (405, 0)],
  [(448, 553), (497, 563), (498, 559), (500, 390), (259, 411), (501, 569), (391, 532), (290, 541), (291, 545), (292, 549), (297, 565), (405, 0)],
  [(502, 414), (251, 387), (261, 391), (287, 411), (387, 0)],
  [(425, 105), (485, 103), (390, 92), (30, 91), (34, 95), (41, 109), (43, 113), (426, 0)],
  [(425, 105), (485, 103), (504, 88), (18, 91), (20, 95), (29, 113), (415, 0)],
  [(485, 103), (9, 79), (26, 89), (40, 93), (49, 97), (55, 101), (59, 109), (381, 0)],
  [(448, 553), (497, 563), (498, 559), (299, 541), (308, 545), (311, 549), (313, 557), (316, 565), (449, 390), (405, 410), (259, 0)],
  [(249, 387), (258, 391), (267, 395), (273, 399), (278, 403), (283, 407), (284, 411), (285, 415), (379, 0)],
  [(508, 409), (387, 410), (402, 412), (286, 0)],
  [(498, 559), (294, 533), (305, 543), (313, 547), (320, 551), (327, 555), (331, 567), (395, 0)],
  [(508, 409), (251, 387), (261, 391), (268, 395), (275, 399), (280, 403), (287, 411), (289, 417), (387, 0)],
  [(508, 409), (511, 415), (387, 410), (509, 404), (281, 0)],
  [(508, 409), (510, 557), (511, 415), (503, 546), (507, 0)],
  [(508, 409), (103, 191), (107, 193), (121, 197), (135, 207), (140, 209), (144, 211), (148, 213), (157, 221), (159, 225), (420, 145), (421, 141), (424, 119), (396, 0)],
  [(485, 103), (506, 107), (5, 79), (14, 87), (21, 89), (31, 91), (44, 95), (45, 99), (46, 101), (50, 109), (51, 111), (52, 113), (428, 0)],
  [(485, 103), (506, 107), (458, 101), (462, 93), (445, 86), (381, 108), (17, 0)],
  [(339, 687), (354, 691), (357, 695), (364, 699), (373, 707), (375, 713), (377, 715), (378, 719), (487, 0)],
  [(425, 105), (485, 103), (506, 107), (345, 689), (359, 697), (365, 701), (371, 709), (373, 717), (374, 719), (515, 97), (516, 88), (12, 87), (18, 91), (20, 95), (22, 99), (29, 113), (416, 0)],
  [(485, 103), (506, 107), (339, 687), (354, 691), (357, 695), (364, 699), (373, 707), (375, 713), (517, 267), (458, 101), (516, 88), (489, 289), (12, 87), (18, 91), (28, 111), (469, 300), (441, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(485, 103), (506, 107), (458, 101), (516, 88), (518, 707), (519, 717), (12, 87), (18, 91), (28, 111), (505, 700), (441, 301), (338, 687), (353, 691), (356, 695), (363, 699), (368, 713), (487, 267), (489, 289), (469, 0)],
  [(425, 105), (485, 103), (506, 107), (458, 101), (516, 88), (518, 707), (520, 714), (12, 87), (18, 91), (20, 95), (29, 113), (369, 701), (377, 717), (415, 0)],
  [(485, 103), (506, 107), (336, 687), (340, 691), (341, 695), (343, 699), (345, 707), (348, 713), (349, 715), (458, 101), (516, 88), (487, 267), (489, 289), (12, 87), (18, 91), (28, 111), (469, 300), (441, 0)],
  [(485, 103), (506, 107), (458, 101), (516, 88), (518, 707), (522, 689), (12, 87), (18, 91), (28, 111), (521, 696), (441, 301), (337, 687), (352, 691), (355, 695), (358, 699), (360, 713), (361, 715), (487, 267), (489, 289), (469, 0)],
  [(485, 103), (506, 107), (458, 101), (516, 88), (518, 707), (523, 718), (12, 87), (18, 91), (20, 95), (28, 111), (29, 113), (351, 689), (362, 697), (370, 701), (376, 713), (378, 717), (414, 0)],
  [(485, 103), (506, 107), (461, 269), (471, 296), (479, 295), (226, 291), (237, 299), (385, 0)],
  [(508, 409), (207, 297), (473, 198), (101, 191), (106, 193), (120, 197), (122, 207), (123, 209), (124, 211), (125, 213), (128, 219), (129, 221), (131, 225), (132, 227), (420, 145), (421, 141), (424, 119), (396, 0)],
  [(485, 103), (506, 107), (113, 195), (126, 199), (151, 219), (153, 223), (480, 0)],
  [(485, 103), (506, 107), (508, 409), (458, 101), (462, 93), (454, 79), (450, 195), (518, 707), (524, 96), (14, 87), (21, 89), (31, 91), (44, 95), (45, 99), (50, 109), (51, 111), (52, 113), (434, 691), (435, 687), (436, 695), (442, 699), (443, 715), (477, 688), (344, 701), (348, 713), (350, 717), (351, 719), (484, 223), (487, 267), (489, 289), (527, 215), (461, 269), (525, 278), (526, 0)],
  [(485, 103), (506, 107), (508, 409), (458, 101), (462, 93), (454, 79), (528, 300), (450, 195), (518, 707), (197, 275), (209, 279), (228, 291), (231, 293), (239, 299), (524, 96), (14, 87), (21, 89), (31, 91), (44, 95), (45, 99), (50, 109), (51, 111), (52, 113), (434, 691), (435, 687), (436, 695), (442, 699), (443, 715), (477, 688), (348, 713), (351, 719), (407, 0)],
  [(150, 215), (156, 219), (158, 223), (160, 227), (514, 0)],
  [(508, 409), (530, 217), (168, 267), (178, 269), (183, 273), (184, 277), (185, 287), (186, 289), (188, 295), (189, 297), (191, 301), (192, 303), (450, 195), (393, 198), (101, 191), (106, 193), (120, 197), (122, 207), (123, 209), (124, 211), (125, 213), (128, 219), (129, 221), (131, 225), (132, 227), (420, 145), (421, 141), (424, 119), (396, 0)],
  [(5, 79), (14, 87), (21, 89), (35, 93), (46, 101), (50, 109), (486, 0)],
  [(485, 103), (506, 107), (399, 100), (23, 89), (37, 93), (401, 0)],
  [(485, 103), (508, 409), (454, 79), (529, 270), (450, 195), (168, 267), (178, 269), (183, 273), (184, 277), (186, 289), (188, 295), (190, 299), (191, 301), (472, 223), (531, 214), (102, 191), (126, 199), (134, 207), (139, 209), (147, 213), (151, 219), (152, 221), (154, 225), (155, 227), (532, 97), (533, 86), (12, 89), (13, 93), (15, 101), (17, 109), (381, 0)],
  [(0, 79), (12, 89), (14, 97), (516, 0)],
  [(485, 103), (506, 107), (516, 88), (535, 87), (18, 91), (22, 99), (412, 0)],
  [(485, 103), (506, 107), (454, 79), (534, 286), (171, 267), (185, 271), (195, 275), (203, 279), (211, 291), (212, 293), (213, 295), (215, 299), (216, 301), (458, 101), (462, 93), (518, 707), (535, 87), (536, 96), (21, 89), (31, 91), (44, 95), (45, 99), (50, 109), (51, 111), (52, 113), (434, 691), (435, 687), (436, 695), (442, 699), (443, 715), (477, 688), (348, 713), (351, 719), (407, 0)],
  [(485, 103), (506, 107), (508, 409), (511, 415), (512, 390), (242, 385), (256, 405), (257, 407), (260, 413), (421, 141), (424, 119), (450, 195), (454, 79), (537, 302), (492, 129), (192, 271), (198, 275), (210, 279), (229, 291), (232, 293), (240, 299), (241, 301), (458, 101), (462, 93), (518, 707), (535, 87), (434, 691), (435, 687), (436, 695), (443, 715), (477, 688), (342, 697), (344, 701), (348, 713), (350, 717), (351, 719), (484, 223), (494, 131), (496, 138), (70, 127), (87, 135), (493, 0)],
  [(508, 409), (512, 390), (538, 144), (259, 411), (65, 119), (72, 127), (81, 131), (89, 135), (91, 139), (94, 141), (97, 147), (98, 149), (404, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(508, 409), (512, 390), (539, 198), (242, 385), (256, 405), (257, 407), (101, 191), (106, 193), (120, 197), (122, 207), (123, 209), (124, 211), (125, 213), (126, 215), (129, 221), (130, 223), (131, 225), (132, 227), (420, 145), (421, 141), (424, 119), (396, 0)],
  [(485, 103), (506, 107), (5, 79), (14, 87), (21, 89), (31, 91), (35, 93), (44, 95), (45, 99), (46, 101), (50, 109), (51, 111), (52, 113), (434, 691), (435, 687), (436, 695), (476, 707), (477, 688), (540, 218), (344, 701), (348, 713), (350, 717), (351, 719), (115, 195), (128, 199), (141, 209), (151, 215), (156, 217), (161, 221), (163, 227), (417, 0)],
  [(485, 103), (512, 390), (541, 97), (242, 385), (256, 405), (257, 407), (454, 79), (537, 302), (177, 267), (192, 271), (210, 279), (224, 289), (236, 295), (238, 297), (240, 299), (241, 301), (458, 101), (516, 88), (535, 87), (18, 91), (29, 113), (410, 0)],
  [(497, 563), (498, 559), (508, 409), (510, 557), (511, 415), (298, 541), (302, 545), (303, 549), (542, 386), (449, 390), (245, 0)],
  [(448, 553), (497, 563), (498, 559), (508, 409), (510, 557), (511, 415), (542, 386), (543, 543), (245, 391), (250, 413), (513, 550), (300, 541), (309, 545), (317, 549), (380, 0)],
  [(508, 409), (511, 415), (544, 416), (252, 387), (262, 391), (282, 405), (288, 413), (402, 0)],
  [(485, 103), (177, 267), (192, 271), (210, 279), (224, 289), (236, 295), (238, 297), (240, 299), (241, 301), (458, 101), (516, 88), (535, 87), (18, 91), (29, 113), (410, 0)],
  [(485, 103), (506, 107), (508, 409), (511, 415), (545, 394), (243, 385), (246, 387), (253, 391), (265, 405), (266, 407), (269, 417), (450, 195), (454, 79), (537, 302), (192, 271), (546, 96), (458, 101), (462, 93), (518, 707), (535, 87), (21, 89), (31, 91), (44, 95), (45, 99), (50, 109), (51, 111), (52, 113), (434, 691), (435, 687), (436, 695), (477, 688), (344, 701), (348, 713), (350, 717), (351, 719), (484, 223), (483, 218), (128, 199), (478, 0)],
  [(508, 409), (547, 398), (244, 385), (247, 387), (254, 391), (263, 395), (271, 405), (272, 407), (274, 411), (276, 417), (537, 302), (192, 271), (198, 275), (210, 279), (217, 287), (229, 291), (232, 293), (240, 299), (241, 301), (418, 0)],
  [(508, 409), (511, 415), (548, 402), (248, 387), (255, 391), (264, 395), (270, 399), (277, 405), (279, 413), (402, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 480 then (if i < 440 then hintsAtPart0[i-420]?.getD [] else (if i < 460 then hintsAtPart1[i-440]?.getD [] else hintsAtPart2[i-460]?.getD [])) else (if i < 520 then (if i < 500 then hintsAtPart3[i-480]?.getD [] else hintsAtPart4[i-500]?.getD []) else (if i < 540 then hintsAtPart5[i-520]?.getD [] else hintsAtPart6[i-540]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (420+i)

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
theorem allSeedsChunk416 : (List.range' 416 4).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 420) : testSeed i = true := by
  have partition : List.range 420 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 4) := by decide +kernel
  have all : (List.range 420).all testSeed = true := by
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
theorem allRupChunk96 : (List.range' 96 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk108 : (List.range' 108 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk120 : (List.range' 120 10).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 130) : testRup i = true := by
  have partition : List.range 130 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 10) := by decide +kernel
  have all : (List.range 130).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 420 549 allSeeds
  · intro j lo hi
    have check := allRup (j-420) (by omega)
    have e : 420+(j-420) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29510_aux

theorem PEqualNP.Outside.L_lib_29510 :
    let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 5], [5, 6], [6, 7], [15, 16], [8, 9], [9, 10], [17, 18], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [7, 8, 16], [7, 8], [0, 10, 18], [0, 10]]
    ∀ M : List (List ℕ), M.length = 19 →
      (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29510_aux.verified M hM
