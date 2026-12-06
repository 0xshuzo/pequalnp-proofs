import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30654_aux
def base : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 5], [5, 15], [6, 7], [16, 17], [8, 9], [9, 18], [10, 19], [0, 20], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [5, 6], [7, 8, 17], [7, 8], [9, 10], [0, 10], [0, 1]]
def n : ℕ := 21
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
  [43, 47],
  [43, 67],
  [47, 49],
  [47, 53],
  [47, 57],
  [47, 61],
  [47, 65],
  [47, 67],
  [47, 77],
  [47, 81],
  [49, 67],
  [53, 67],
  [57, 67],
  [61, 67],
  [65, 67],
  [67, 81],
  [85, 87],
  [85, 97],
  [85, 101],
  [85, 105]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [85, 109],
  [85, 113],
  [85, 115],
  [85, 119],
  [85, 121],
  [85, 125],
  [87, 95],
  [87, 97],
  [87, 99],
  [87, 103],
  [87, 107],
  [87, 109],
  [87, 111],
  [87, 113],
  [87, 115],
  [87, 117],
  [87, 123],
  [95, 101],
  [95, 105],
  [95, 107]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [95, 109],
  [95, 111],
  [95, 113],
  [95, 117],
  [95, 121],
  [95, 125],
  [97, 99],
  [97, 101],
  [97, 103],
  [97, 105],
  [97, 107],
  [97, 109],
  [97, 111],
  [97, 113],
  [97, 115],
  [97, 117],
  [97, 121],
  [97, 123],
  [97, 125],
  [99, 101]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [99, 105],
  [99, 109],
  [99, 113],
  [99, 115],
  [99, 117],
  [99, 119],
  [99, 121],
  [99, 125],
  [101, 103],
  [101, 107],
  [101, 109],
  [101, 111],
  [101, 113],
  [101, 115],
  [101, 117],
  [101, 123],
  [101, 125],
  [103, 105],
  [103, 109],
  [103, 113]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [103, 115],
  [103, 117],
  [103, 119],
  [103, 121],
  [103, 125],
  [105, 107],
  [105, 109],
  [105, 111],
  [105, 113],
  [105, 115],
  [105, 117],
  [105, 119],
  [105, 123],
  [105, 125],
  [107, 109],
  [107, 113],
  [107, 115],
  [107, 119],
  [107, 121],
  [107, 125]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [109, 111],
  [109, 113],
  [109, 115],
  [109, 117],
  [109, 119],
  [109, 121],
  [109, 123],
  [109, 125],
  [111, 113],
  [111, 115],
  [111, 117],
  [111, 119],
  [111, 121],
  [111, 125],
  [113, 115],
  [113, 117],
  [113, 119],
  [113, 121],
  [113, 123],
  [113, 125]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [115, 117],
  [115, 121],
  [115, 123],
  [115, 125],
  [117, 119],
  [117, 121],
  [117, 123],
  [117, 125],
  [119, 123],
  [119, 125],
  [121, 123],
  [121, 125],
  [123, 125],
  [127, 131],
  [127, 147],
  [127, 151],
  [127, 153],
  [127, 157],
  [127, 161],
  [127, 165]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [131, 139],
  [131, 141],
  [131, 143],
  [131, 145],
  [131, 147],
  [131, 151],
  [131, 157],
  [131, 159],
  [131, 161],
  [131, 163],
  [131, 165],
  [131, 167],
  [139, 149],
  [139, 153],
  [141, 147],
  [141, 151],
  [141, 153],
  [141, 157],
  [141, 161],
  [141, 165]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [143, 149],
  [143, 153],
  [145, 147],
  [145, 151],
  [145, 153],
  [145, 157],
  [145, 161],
  [147, 149],
  [147, 153],
  [147, 165],
  [149, 151],
  [149, 157],
  [149, 159],
  [149, 161],
  [149, 163],
  [151, 153],
  [151, 165],
  [153, 157],
  [153, 159],
  [153, 161]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [153, 163],
  [153, 165],
  [157, 165],
  [161, 165],
  [169, 171],
  [169, 175],
  [169, 181],
  [169, 183],
  [169, 185],
  [169, 189],
  [169, 197],
  [169, 201],
  [169, 203],
  [169, 205],
  [169, 209],
  [171, 173],
  [171, 183],
  [171, 187],
  [171, 191],
  [171, 195]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [171, 203],
  [171, 207],
  [173, 175],
  [173, 181],
  [173, 183],
  [173, 185],
  [173, 189],
  [173, 197],
  [173, 201],
  [173, 203],
  [173, 205],
  [173, 209],
  [175, 183],
  [175, 187],
  [175, 191],
  [175, 193],
  [175, 195],
  [175, 203],
  [175, 207],
  [181, 183]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [181, 187],
  [181, 191],
  [181, 193],
  [181, 195],
  [181, 203],
  [181, 207],
  [183, 185],
  [183, 189],
  [183, 191],
  [183, 193],
  [183, 195],
  [183, 197],
  [183, 205],
  [183, 207],
  [183, 209],
  [185, 187],
  [185, 191],
  [185, 193],
  [185, 195],
  [185, 203]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [185, 207],
  [187, 189],
  [187, 193],
  [187, 197],
  [187, 205],
  [187, 209],
  [189, 191],
  [189, 195],
  [189, 203],
  [189, 207],
  [191, 197],
  [191, 201],
  [191, 203],
  [191, 205],
  [191, 209],
  [193, 201],
  [193, 205],
  [193, 209],
  [195, 197],
  [195, 201]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [195, 203],
  [195, 205],
  [195, 209],
  [197, 203],
  [197, 207],
  [201, 203],
  [201, 207],
  [203, 205],
  [203, 207],
  [203, 209],
  [205, 207],
  [207, 209],
  [211, 213],
  [211, 215],
  [211, 217],
  [211, 219],
  [211, 227],
  [211, 229],
  [211, 231],
  [211, 233]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [211, 235],
  [211, 239],
  [211, 241],
  [211, 243],
  [211, 245],
  [211, 247],
  [211, 249],
  [211, 251],
  [213, 215],
  [213, 219],
  [213, 233],
  [213, 239],
  [213, 241],
  [213, 243],
  [215, 217],
  [215, 227],
  [215, 229],
  [215, 231],
  [215, 233],
  [215, 235]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [215, 239],
  [215, 243],
  [215, 245],
  [215, 247],
  [215, 249],
  [215, 251],
  [217, 219],
  [217, 229],
  [217, 233],
  [217, 241],
  [217, 249],
  [219, 227],
  [219, 229],
  [219, 231],
  [219, 233],
  [219, 235],
  [219, 239],
  [219, 243],
  [219, 245],
  [219, 247]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [219, 249],
  [219, 251],
  [227, 241],
  [229, 233],
  [229, 235],
  [229, 239],
  [229, 241],
  [229, 243],
  [231, 241],
  [233, 235],
  [233, 239],
  [233, 241],
  [233, 243],
  [233, 249],
  [235, 241],
  [235, 243],
  [235, 249],
  [239, 241],
  [239, 243],
  [239, 249]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [241, 243],
  [241, 245],
  [241, 247],
  [241, 249],
  [241, 251],
  [243, 245],
  [243, 249],
  [295, 297],
  [295, 301],
  [295, 305],
  [295, 315],
  [295, 317],
  [295, 319],
  [295, 321],
  [295, 323],
  [295, 325],
  [295, 327],
  [295, 329],
  [295, 331],
  [295, 333]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [295, 335],
  [297, 299],
  [297, 303],
  [297, 307],
  [297, 317],
  [297, 323],
  [297, 325],
  [297, 327],
  [297, 333],
  [299, 301],
  [299, 305],
  [299, 315],
  [299, 319],
  [299, 321],
  [299, 327],
  [299, 329],
  [299, 331],
  [299, 333],
  [299, 335],
  [301, 303]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [301, 307],
  [301, 317],
  [301, 323],
  [301, 325],
  [301, 327],
  [301, 333],
  [303, 305],
  [303, 315],
  [303, 319],
  [303, 321],
  [303, 327],
  [303, 329],
  [303, 331],
  [303, 333],
  [303, 335],
  [305, 307],
  [305, 317],
  [305, 323],
  [305, 325],
  [305, 327]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [305, 333],
  [307, 315],
  [307, 319],
  [307, 321],
  [307, 327],
  [307, 329],
  [307, 331],
  [307, 333],
  [307, 335],
  [315, 317],
  [315, 323],
  [315, 325],
  [315, 327],
  [317, 319],
  [317, 321],
  [317, 327],
  [317, 329],
  [317, 331],
  [317, 333],
  [317, 335]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [319, 325],
  [319, 327],
  [321, 323],
  [321, 325],
  [321, 327],
  [321, 333],
  [323, 329],
  [323, 331],
  [323, 335],
  [325, 327],
  [325, 329],
  [325, 331],
  [325, 333],
  [325, 335],
  [327, 329],
  [327, 331],
  [327, 333],
  [327, 335],
  [329, 333],
  [331, 333]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [379, 381],
  [379, 385],
  [379, 389],
  [379, 393],
  [379, 403],
  [379, 405],
  [379, 407],
  [379, 419],
  [381, 383],
  [381, 387],
  [381, 391],
  [381, 395],
  [381, 409],
  [381, 411],
  [381, 413],
  [381, 415],
  [383, 385],
  [383, 389],
  [383, 393],
  [383, 403]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [383, 405],
  [383, 407],
  [383, 419],
  [385, 387],
  [385, 391],
  [385, 395],
  [385, 409],
  [385, 411],
  [385, 413],
  [385, 415],
  [387, 389],
  [387, 393],
  [387, 401],
  [387, 403],
  [387, 405],
  [387, 407],
  [387, 419],
  [389, 391],
  [389, 395],
  [389, 409]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [389, 411],
  [389, 413],
  [389, 415],
  [391, 393],
  [391, 401],
  [391, 403],
  [391, 405],
  [391, 407],
  [391, 419],
  [393, 395],
  [393, 401],
  [393, 409],
  [393, 411],
  [393, 413],
  [393, 415],
  [395, 403],
  [395, 405],
  [395, 407],
  [395, 419],
  [401, 403]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [401, 405],
  [401, 419],
  [403, 409],
  [403, 411],
  [403, 413],
  [403, 415],
  [405, 409],
  [405, 411],
  [405, 413],
  [405, 415],
  [407, 409],
  [407, 411],
  [407, 413],
  [407, 415],
  [409, 419],
  [411, 419],
  [413, 419],
  [415, 419],
  [511, 513],
  [511, 517]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [511, 521],
  [511, 525],
  [511, 535],
  [511, 537],
  [511, 539],
  [511, 541],
  [511, 545],
  [513, 531],
  [513, 533],
  [517, 527],
  [517, 531],
  [517, 533],
  [521, 527],
  [521, 531],
  [521, 533],
  [525, 527],
  [525, 531],
  [525, 533],
  [527, 531],
  [527, 533]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [527, 535],
  [527, 539],
  [527, 541],
  [527, 545],
  [531, 533],
  [531, 535],
  [531, 537],
  [531, 539],
  [531, 541],
  [531, 545],
  [533, 535],
  [533, 537],
  [533, 539],
  [533, 541],
  [533, 545],
  [631, 633],
  [631, 637],
  [631, 647],
  [631, 651],
  [631, 659]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [631, 667],
  [631, 671],
  [633, 635],
  [633, 645],
  [633, 649],
  [633, 653],
  [633, 655],
  [633, 663],
  [633, 665],
  [633, 669],
  [635, 637],
  [635, 647],
  [635, 651],
  [635, 659],
  [635, 667],
  [635, 671],
  [637, 645],
  [637, 649],
  [637, 653],
  [637, 655]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [637, 663],
  [637, 665],
  [637, 669],
  [645, 647],
  [645, 651],
  [645, 659],
  [645, 667],
  [645, 671],
  [647, 649],
  [647, 653],
  [647, 655],
  [647, 659],
  [647, 663],
  [647, 665],
  [647, 669],
  [649, 651],
  [649, 659],
  [649, 667],
  [649, 671],
  [651, 653]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [651, 655],
  [651, 663],
  [651, 665],
  [651, 669],
  [653, 659],
  [653, 663],
  [653, 667],
  [653, 671],
  [655, 659],
  [655, 667],
  [655, 671],
  [659, 663],
  [659, 665],
  [659, 667],
  [659, 669],
  [659, 671],
  [663, 665],
  [663, 667],
  [663, 671],
  [665, 667]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [665, 671],
  [667, 669],
  [669, 671],
  [801, 803],
  [801, 807],
  [801, 811],
  [801, 815],
  [801, 821],
  [801, 823],
  [801, 827],
  [801, 829],
  [801, 831],
  [801, 835],
  [803, 805],
  [803, 809],
  [803, 823],
  [803, 825],
  [803, 827],
  [803, 839],
  [805, 807]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [805, 811],
  [805, 815],
  [805, 821],
  [805, 827],
  [805, 829],
  [805, 831],
  [805, 835],
  [807, 809],
  [807, 823],
  [807, 825],
  [807, 827],
  [807, 839],
  [809, 811],
  [809, 815],
  [809, 821],
  [809, 823],
  [809, 827],
  [809, 829],
  [809, 831],
  [809, 835]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [811, 823],
  [811, 825],
  [811, 827],
  [811, 839],
  [815, 823],
  [815, 825],
  [815, 827],
  [815, 839],
  [821, 823],
  [821, 825],
  [821, 827],
  [821, 839],
  [823, 827],
  [823, 829],
  [823, 831],
  [823, 833],
  [823, 835],
  [825, 827],
  [825, 829],
  [825, 831]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [825, 835],
  [827, 829],
  [827, 831],
  [827, 833],
  [827, 835],
  [827, 839],
  [829, 839],
  [831, 839],
  [835, 839],
  [86, 96, 100, 104, 108, 112, 114, 116, 118, 120, 124],
  [170, 174, 180, 182, 184, 188, 196, 200, 202, 204, 208],
  [512, 516, 520, 524, 526, 532, 534, 536, 538, 540, 544],
  [632, 636, 646, 650, 652, 658, 664, 666, 670],
  [802, 806, 810, 814, 820, 822, 828, 830, 832, 834, 838],
  [84, 94, 96, 98, 100, 102, 104, 106, 108, 114, 116, 118, 120, 122, 124, 530, 532],
  [84, 94, 98, 102, 106, 108, 110, 116, 122, 516, 520, 524, 532, 534, 538, 540, 544],
  [86, 100, 104, 110, 114, 120, 124, 630, 634, 644, 648, 652, 654, 658, 662, 664, 668],
  [802, 806, 810, 814, 820, 822, 826, 828, 830, 834],
  [126, 130, 140, 144, 148, 152, 164],
  [126, 130, 150, 152, 212, 216, 226, 228, 230, 232, 238, 240, 242, 244, 246, 248, 250]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [210, 214, 218, 228, 232, 240, 242, 248],
  [210, 214, 218, 228, 234, 240, 242, 248],
  [126, 130, 140, 150, 152, 296, 300, 306, 314, 316, 322, 324, 326, 328, 330, 332, 334],
  [86, 94, 96, 100, 104, 108, 112, 114, 118, 120, 124],
  [632, 636, 646, 650, 658, 662, 666, 670],
  [294, 298, 302, 306, 316, 322, 324, 326, 332],
  [84, 86, 94, 96, 98, 100, 102, 104, 106, 112, 114, 116, 118, 120, 122, 124],
  [86, 104, 108, 110, 112, 124, 168, 172, 180, 182, 184, 186, 190, 200, 202, 204, 206],
  [294, 298, 302, 306, 314, 316, 324, 328, 330, 332, 334],
  [210, 214, 218, 228, 232, 238, 240, 244, 248],
  [130, 150, 152, 156, 210, 212, 216, 226, 228, 230, 232, 238, 242, 244, 246, 248, 250],
  [210, 214, 218, 232, 238, 240, 242, 296, 300, 304, 314, 318, 320, 328, 330, 332, 334],
  [126, 130, 138, 140, 142, 144, 146, 150, 156, 158, 160, 162, 164],
  [294, 298, 302, 306, 316, 324, 326, 328, 330, 380, 384, 388, 392, 402, 404, 406, 418],
  [378, 382, 386, 390, 394, 402, 408, 410, 412, 414, 418],
  [46, 66, 84, 86, 94, 96, 98, 100, 102, 104, 106, 114, 116, 118, 120, 122, 124],
  [42, 46, 48, 52, 56, 60, 64, 80],
  [110, 168, 170, 172, 180, 182, 184, 186, 188, 190, 192, 196, 200, 202, 204, 206, 208],
  [170, 174, 180, 184, 188, 192, 196, 202, 204, 208],
  [802, 806, 810, 814, 820, 826, 828, 830, 832, 834]
]

def rowsAtPart36 : Array (List ℕ) := #[
  [84, 94, 96, 98, 100, 102, 106, 108, 112, 114, 116, 118, 120, 122, 524, 530, 544],
  [378, 382, 386, 390, 394, 400, 408, 410, 412, 414],
  [86, 104, 108, 110, 112, 114, 124, 630, 634, 644, 646, 648, 652, 662, 664, 666, 668],
  [214, 218, 226, 228, 232, 240, 242, 244, 246, 248, 800, 804, 808, 822, 824, 826, 838],
  [86, 96, 100, 104, 112, 116, 120, 124, 168, 172, 182, 186, 190, 192, 194, 202, 206],
  [86, 106, 110, 124, 168, 172, 180, 182, 184, 186, 188, 192, 196, 200, 202, 204, 206],
  [42, 48, 52, 56, 60, 64, 66, 76, 80, 512, 516, 520, 524, 534, 536, 540, 544],
  [170, 174, 180, 184, 188, 196, 200, 204, 208],
  [302, 306, 324, 326, 330, 378, 380, 382, 384, 388, 392, 400, 402, 404, 406, 412, 418],
  [84, 94, 96, 98, 100, 102, 104, 106, 108, 114, 116, 118, 120, 122, 530, 532, 544],
  [126, 138, 140, 142, 144, 146, 150, 156, 158, 160, 162, 164, 166, 510, 526, 530, 532],
  [84, 94, 96, 98, 102, 108, 112, 114, 116, 122, 520, 524, 526, 530, 538, 540, 544],
  [157],
  [164, 144, 140, 130, 126, 152],
  [248, 246, 228, 232, 242, 152, 130, 150, 216, 212, 226, 230, 238, 244, 210],
  [295, 306, 130, 140, 126, 150, 152],
  [393],
  [389, 410, 378, 394, 402, 412, 414, 418],
  [387, 382, 330, 326, 306, 324, 302, 388, 378, 402, 412, 418],
  [382, 408, 330, 326, 306, 324, 302, 402, 412, 418, 410, 394, 378, 414]
]

def rowsAtPart37 : Array (List ℕ) := #[
  [383, 388, 316, 324, 326, 328, 330, 294, 302, 298, 306, 402, 418],
  [410, 302, 330, 326, 306, 324, 378, 402, 412, 418, 394, 414, 316, 328, 294, 298],
  [333, 306, 330, 326, 378, 324, 402, 412, 418, 394, 414, 316, 328, 294],
  [219, 210, 130, 150, 152, 228, 232, 242],
  [213, 334, 304, 330, 318, 328, 332, 320, 300, 296, 314],
  [215, 238, 130, 150, 212, 210, 228, 232, 152, 242],
  [238, 318, 130, 150, 210, 228, 232, 242, 152, 332, 300, 296, 314, 320, 328, 330, 304, 334],
  [239],
  [130, 152, 228, 232, 242, 216, 244, 212, 248, 226, 230, 246, 210],
  [405],
  [161],
  [403, 410, 378, 382, 400, 390, 414],
  [419],
  [212, 248, 232, 242, 130, 228, 152, 150, 210],
  [248, 228, 232, 210, 242, 130, 152, 150],
  [321],
  [305],
  [298, 294, 306, 302, 316, 324, 332, 326],
  [233, 240, 210, 248, 218, 242, 214],
  [297]
]

def rowsAtPart38 : Array (List ℕ) := #[
  [301],
  [130, 228, 232, 242, 244, 216, 212, 248, 226, 230, 246, 210],
  [531],
  [329],
  [413, 402, 316, 326, 306, 294, 302, 298, 324],
  [402, 378, 316, 326, 306, 294, 302, 298, 324, 414],
  [378, 414, 316, 326, 306, 294, 302, 298, 324],
  [379, 324, 316, 326, 306, 294, 302, 298],
  [324, 326, 316, 306, 294, 302, 298],
  [229, 318, 332, 334, 314, 330],
  [532, 526, 140, 144, 162, 150, 158, 126, 142, 166, 138, 146, 164],
  [195],
  [209, 124, 184, 86, 106, 110, 182, 180, 188, 196, 200, 202, 204],
  [124, 110, 184, 86, 106, 180, 182, 188, 196, 200, 202, 204, 170],
  [544, 94, 98, 100, 102, 104, 106, 108, 84, 116, 118, 120, 122, 96, 114, 112],
  [146, 162, 532, 140, 144, 158, 150, 142, 126, 138, 510, 164, 526],
  [147],
  [130, 164, 144, 140, 126],
  [125, 544],
  [545, 164, 144, 126, 140]
]

def rowsAtPart39 : Array (List ℕ) := #[
  [111, 532],
  [85, 120, 104, 100, 116, 118, 124, 108],
  [120, 118, 100, 116, 104, 108, 532, 106, 544, 98, 102, 94, 520, 524, 534, 538, 540, 516],
  [121, 116, 106, 544, 98, 102, 532, 94, 520, 524, 108, 534, 538, 540, 516],
  [116, 100, 106, 544, 98, 102, 94, 520, 524, 108, 534, 538, 540, 516, 532, 104],
  [100, 104, 108, 94, 106, 544, 98, 102, 520, 524, 534, 538, 540, 516, 532],
  [101, 102, 106, 544, 98, 532, 94, 520, 524, 108, 534, 538, 540, 516],
  [102, 94, 544, 98, 524, 106, 108, 520, 534, 538, 540, 516, 532],
  [103],
  [671, 114, 124, 100, 120, 110, 104, 86],
  [653],
  [637, 658, 100, 120, 110, 114, 124, 86, 104, 662],
  [665],
  [633, 110, 120, 104, 114, 124, 86, 100, 658, 662],
  [655],
  [111, 86, 124, 100, 114, 120, 104],
  [667, 86, 100, 104, 114, 124, 120, 658, 662],
  [645, 666, 636, 658, 662, 632, 670],
  [647, 86, 100, 104, 114, 124, 120, 644, 658, 662],
  [86, 124, 100, 104, 114, 120, 658, 662, 670, 636, 632]
]

def rowsAtPart40 : Array (List ℕ) := #[
  [242, 210, 248, 130, 152, 228, 150],
  [210, 248, 228, 130, 152, 150],
  [248, 228, 150, 152, 126, 212, 130],
  [325, 126, 130, 150, 152],
  [319],
  [327, 218, 240, 242, 232, 214, 210],
  [315],
  [303, 214, 242, 232, 218, 210, 332, 240],
  [335],
  [86, 114, 120, 100, 658, 662, 104, 124],
  [185, 116, 100, 124, 120, 104, 96, 112, 86],
  [191],
  [205, 116, 124, 120, 104, 96, 112, 86, 182, 100, 202],
  [173],
  [175, 116, 120, 104, 124, 96, 86, 182, 112, 100, 202],
  [169],
  [107, 112, 104, 100, 124, 86, 120],
  [111],
  [658, 114, 100, 86, 120, 104, 124],
  [114, 112, 100, 104, 86, 120, 124]
]

def rowsAtPart41 : Array (List ℕ) := #[
  [181, 112, 100, 104, 124, 86, 182, 120, 202],
  [206, 186, 86, 104, 112, 182, 202, 124, 120, 100],
  [207, 106, 124, 86],
  [112, 202, 182, 124, 86, 104, 120, 100],
  [47, 544, 540, 512, 516, 520, 524, 534, 536],
  [113],
  [203],
  [183],
  [235],
  [131, 545],
  [307, 240, 242, 232, 210, 218, 214],
  [332, 294, 324, 242, 232, 218, 210, 214, 240],
  [249, 210, 242, 140, 130, 126, 150, 152],
  [210, 242, 140, 130, 126, 150, 152],
  [211, 152, 130, 126, 150],
  [165],
  [243],
  [333],
  [100, 120, 540, 526, 524, 86, 544],
  [101, 524, 544, 526, 538, 540, 520]
]

def rowsAtPart42 : Array (List ℕ) := #[
  [109],
  [131, 532, 526],
  [805, 822, 820, 814, 830, 834, 838],
  [821, 228, 214, 226, 218, 248, 246, 244, 232, 240],
  [809],
  [214, 218, 228, 800, 248, 232, 240, 822, 804, 824, 826, 838],
  [123],
  [99],
  [117],
  [526, 131, 94, 84, 114, 96],
  [131, 121],
  [215, 130],
  [217],
  [219, 130],
  [130, 210, 228, 248, 232],
  [526, 131, 94],
  [131, 94],
  [815, 824, 228, 248, 232, 240, 822, 218, 214],
  [801],
  [249]
]

def rowsAtPart43 : Array (List ℕ) := #[
  [331],
  [815, 240, 232, 214, 218],
  [826, 834, 214, 822, 218, 240, 824, 838, 226, 232, 246, 244],
  [834, 824, 838, 214, 218, 240, 822, 226, 232, 246, 244],
  [824, 838, 214, 822, 218, 240, 232, 226, 246, 244],
  [838, 822, 214, 218, 240, 232, 226, 246, 244],
  [822, 240, 218, 214, 232, 226, 246, 244],
  [131],
  [823],
  [232],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 440 then (if i < 220 then (if i < 100 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []))) else (if i < 160 then (if i < 120 then rowsAtPart5[i-100]?.getD [] else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD [])) else (if i < 180 then rowsAtPart8[i-160]?.getD [] else (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD [])))) else (if i < 320 then (if i < 260 then (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD []) else (if i < 280 then rowsAtPart13[i-260]?.getD [] else (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD []))) else (if i < 380 then (if i < 340 then rowsAtPart16[i-320]?.getD [] else (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD [])) else (if i < 400 then rowsAtPart19[i-380]?.getD [] else (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD []))))) else (if i < 660 then (if i < 540 then (if i < 480 then (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []) else (if i < 500 then rowsAtPart24[i-480]?.getD [] else (if i < 520 then rowsAtPart25[i-500]?.getD [] else rowsAtPart26[i-520]?.getD []))) else (if i < 600 then (if i < 560 then rowsAtPart27[i-540]?.getD [] else (if i < 580 then rowsAtPart28[i-560]?.getD [] else rowsAtPart29[i-580]?.getD [])) else (if i < 620 then rowsAtPart30[i-600]?.getD [] else (if i < 640 then rowsAtPart31[i-620]?.getD [] else rowsAtPart32[i-640]?.getD [])))) else (if i < 760 then (if i < 700 then (if i < 680 then rowsAtPart33[i-660]?.getD [] else rowsAtPart34[i-680]?.getD []) else (if i < 720 then rowsAtPart35[i-700]?.getD [] else (if i < 740 then rowsAtPart36[i-720]?.getD [] else rowsAtPart37[i-740]?.getD []))) else (if i < 820 then (if i < 780 then rowsAtPart38[i-760]?.getD [] else (if i < 800 then rowsAtPart39[i-780]?.getD [] else rowsAtPart40[i-800]?.getD [])) else (if i < 840 then rowsAtPart41[i-820]?.getD [] else (if i < 860 then rowsAtPart42[i-840]?.getD [] else rowsAtPart43[i-860]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 1, 0, 2),
  (1, 1, 0, 12),
  (1, 1, 2, 3),
  (1, 1, 2, 5),
  (1, 1, 2, 7),
  (1, 1, 2, 9),
  (1, 1, 2, 11),
  (1, 1, 2, 12),
  (1, 1, 2, 17),
  (1, 1, 2, 19),
  (1, 1, 3, 12),
  (1, 1, 5, 12),
  (1, 1, 7, 12),
  (1, 1, 9, 12),
  (1, 1, 11, 12),
  (1, 1, 12, 19),
  (1, 2, 0, 1),
  (1, 2, 0, 6),
  (1, 2, 0, 8),
  (1, 2, 0, 10)
]

def keysAtPart1 : Array (Key) := #[
  (1, 2, 0, 12),
  (1, 2, 0, 14),
  (1, 2, 0, 15),
  (1, 2, 0, 17),
  (1, 2, 0, 18),
  (1, 2, 0, 20),
  (1, 2, 1, 5),
  (1, 2, 1, 6),
  (1, 2, 1, 7),
  (1, 2, 1, 9),
  (1, 2, 1, 11),
  (1, 2, 1, 12),
  (1, 2, 1, 13),
  (1, 2, 1, 14),
  (1, 2, 1, 15),
  (1, 2, 1, 16),
  (1, 2, 1, 19),
  (1, 2, 5, 8),
  (1, 2, 5, 10),
  (1, 2, 5, 11)
]

def keysAtPart2 : Array (Key) := #[
  (1, 2, 5, 12),
  (1, 2, 5, 13),
  (1, 2, 5, 14),
  (1, 2, 5, 16),
  (1, 2, 5, 18),
  (1, 2, 5, 20),
  (1, 2, 6, 7),
  (1, 2, 6, 8),
  (1, 2, 6, 9),
  (1, 2, 6, 10),
  (1, 2, 6, 11),
  (1, 2, 6, 12),
  (1, 2, 6, 13),
  (1, 2, 6, 14),
  (1, 2, 6, 15),
  (1, 2, 6, 16),
  (1, 2, 6, 18),
  (1, 2, 6, 19),
  (1, 2, 6, 20),
  (1, 2, 7, 8)
]

def keysAtPart3 : Array (Key) := #[
  (1, 2, 7, 10),
  (1, 2, 7, 12),
  (1, 2, 7, 14),
  (1, 2, 7, 15),
  (1, 2, 7, 16),
  (1, 2, 7, 17),
  (1, 2, 7, 18),
  (1, 2, 7, 20),
  (1, 2, 8, 9),
  (1, 2, 8, 11),
  (1, 2, 8, 12),
  (1, 2, 8, 13),
  (1, 2, 8, 14),
  (1, 2, 8, 15),
  (1, 2, 8, 16),
  (1, 2, 8, 19),
  (1, 2, 8, 20),
  (1, 2, 9, 10),
  (1, 2, 9, 12),
  (1, 2, 9, 14)
]

def keysAtPart4 : Array (Key) := #[
  (1, 2, 9, 15),
  (1, 2, 9, 16),
  (1, 2, 9, 17),
  (1, 2, 9, 18),
  (1, 2, 9, 20),
  (1, 2, 10, 11),
  (1, 2, 10, 12),
  (1, 2, 10, 13),
  (1, 2, 10, 14),
  (1, 2, 10, 15),
  (1, 2, 10, 16),
  (1, 2, 10, 17),
  (1, 2, 10, 19),
  (1, 2, 10, 20),
  (1, 2, 11, 12),
  (1, 2, 11, 14),
  (1, 2, 11, 15),
  (1, 2, 11, 17),
  (1, 2, 11, 18),
  (1, 2, 11, 20)
]

def keysAtPart5 : Array (Key) := #[
  (1, 2, 12, 13),
  (1, 2, 12, 14),
  (1, 2, 12, 15),
  (1, 2, 12, 16),
  (1, 2, 12, 17),
  (1, 2, 12, 18),
  (1, 2, 12, 19),
  (1, 2, 12, 20),
  (1, 2, 13, 14),
  (1, 2, 13, 15),
  (1, 2, 13, 16),
  (1, 2, 13, 17),
  (1, 2, 13, 18),
  (1, 2, 13, 20),
  (1, 2, 14, 15),
  (1, 2, 14, 16),
  (1, 2, 14, 17),
  (1, 2, 14, 18),
  (1, 2, 14, 19),
  (1, 2, 14, 20)
]

def keysAtPart6 : Array (Key) := #[
  (1, 2, 15, 16),
  (1, 2, 15, 18),
  (1, 2, 15, 19),
  (1, 2, 15, 20),
  (1, 2, 16, 17),
  (1, 2, 16, 18),
  (1, 2, 16, 19),
  (1, 2, 16, 20),
  (1, 2, 17, 19),
  (1, 2, 17, 20),
  (1, 2, 18, 19),
  (1, 2, 18, 20),
  (1, 2, 19, 20),
  (1, 3, 0, 2),
  (1, 3, 0, 10),
  (1, 3, 0, 12),
  (1, 3, 0, 13),
  (1, 3, 0, 15),
  (1, 3, 0, 17),
  (1, 3, 0, 19)
]

def keysAtPart7 : Array (Key) := #[
  (1, 3, 2, 6),
  (1, 3, 2, 7),
  (1, 3, 2, 8),
  (1, 3, 2, 9),
  (1, 3, 2, 10),
  (1, 3, 2, 12),
  (1, 3, 2, 15),
  (1, 3, 2, 16),
  (1, 3, 2, 17),
  (1, 3, 2, 18),
  (1, 3, 2, 19),
  (1, 3, 2, 20),
  (1, 3, 6, 11),
  (1, 3, 6, 13),
  (1, 3, 7, 10),
  (1, 3, 7, 12),
  (1, 3, 7, 13),
  (1, 3, 7, 15),
  (1, 3, 7, 17),
  (1, 3, 7, 19)
]

def keysAtPart8 : Array (Key) := #[
  (1, 3, 8, 11),
  (1, 3, 8, 13),
  (1, 3, 9, 10),
  (1, 3, 9, 12),
  (1, 3, 9, 13),
  (1, 3, 9, 15),
  (1, 3, 9, 17),
  (1, 3, 10, 11),
  (1, 3, 10, 13),
  (1, 3, 10, 19),
  (1, 3, 11, 12),
  (1, 3, 11, 15),
  (1, 3, 11, 16),
  (1, 3, 11, 17),
  (1, 3, 11, 18),
  (1, 3, 12, 13),
  (1, 3, 12, 19),
  (1, 3, 13, 15),
  (1, 3, 13, 16),
  (1, 3, 13, 17)
]

def keysAtPart9 : Array (Key) := #[
  (1, 3, 13, 18),
  (1, 3, 13, 19),
  (1, 3, 15, 19),
  (1, 3, 17, 19),
  (1, 4, 0, 1),
  (1, 4, 0, 3),
  (1, 4, 0, 6),
  (1, 4, 0, 7),
  (1, 4, 0, 8),
  (1, 4, 0, 10),
  (1, 4, 0, 14),
  (1, 4, 0, 16),
  (1, 4, 0, 17),
  (1, 4, 0, 18),
  (1, 4, 0, 20),
  (1, 4, 1, 2),
  (1, 4, 1, 7),
  (1, 4, 1, 9),
  (1, 4, 1, 11),
  (1, 4, 1, 13)
]

def keysAtPart10 : Array (Key) := #[
  (1, 4, 1, 17),
  (1, 4, 1, 19),
  (1, 4, 2, 3),
  (1, 4, 2, 6),
  (1, 4, 2, 7),
  (1, 4, 2, 8),
  (1, 4, 2, 10),
  (1, 4, 2, 14),
  (1, 4, 2, 16),
  (1, 4, 2, 17),
  (1, 4, 2, 18),
  (1, 4, 2, 20),
  (1, 4, 3, 7),
  (1, 4, 3, 9),
  (1, 4, 3, 11),
  (1, 4, 3, 12),
  (1, 4, 3, 13),
  (1, 4, 3, 17),
  (1, 4, 3, 19),
  (1, 4, 6, 7)
]

def keysAtPart11 : Array (Key) := #[
  (1, 4, 6, 9),
  (1, 4, 6, 11),
  (1, 4, 6, 12),
  (1, 4, 6, 13),
  (1, 4, 6, 17),
  (1, 4, 6, 19),
  (1, 4, 7, 8),
  (1, 4, 7, 10),
  (1, 4, 7, 11),
  (1, 4, 7, 12),
  (1, 4, 7, 13),
  (1, 4, 7, 14),
  (1, 4, 7, 18),
  (1, 4, 7, 19),
  (1, 4, 7, 20),
  (1, 4, 8, 9),
  (1, 4, 8, 11),
  (1, 4, 8, 12),
  (1, 4, 8, 13),
  (1, 4, 8, 17)
]

def keysAtPart12 : Array (Key) := #[
  (1, 4, 8, 19),
  (1, 4, 9, 10),
  (1, 4, 9, 12),
  (1, 4, 9, 14),
  (1, 4, 9, 18),
  (1, 4, 9, 20),
  (1, 4, 10, 11),
  (1, 4, 10, 13),
  (1, 4, 10, 17),
  (1, 4, 10, 19),
  (1, 4, 11, 14),
  (1, 4, 11, 16),
  (1, 4, 11, 17),
  (1, 4, 11, 18),
  (1, 4, 11, 20),
  (1, 4, 12, 16),
  (1, 4, 12, 18),
  (1, 4, 12, 20),
  (1, 4, 13, 14),
  (1, 4, 13, 16)
]

def keysAtPart13 : Array (Key) := #[
  (1, 4, 13, 17),
  (1, 4, 13, 18),
  (1, 4, 13, 20),
  (1, 4, 14, 17),
  (1, 4, 14, 19),
  (1, 4, 16, 17),
  (1, 4, 16, 19),
  (1, 4, 17, 18),
  (1, 4, 17, 19),
  (1, 4, 17, 20),
  (1, 4, 18, 19),
  (1, 4, 19, 20),
  (1, 5, 0, 1),
  (1, 5, 0, 2),
  (1, 5, 0, 3),
  (1, 5, 0, 4),
  (1, 5, 0, 8),
  (1, 5, 0, 9),
  (1, 5, 0, 10),
  (1, 5, 0, 11)
]

def keysAtPart14 : Array (Key) := #[
  (1, 5, 0, 12),
  (1, 5, 0, 14),
  (1, 5, 0, 15),
  (1, 5, 0, 16),
  (1, 5, 0, 17),
  (1, 5, 0, 18),
  (1, 5, 0, 19),
  (1, 5, 0, 20),
  (1, 5, 1, 2),
  (1, 5, 1, 4),
  (1, 5, 1, 11),
  (1, 5, 1, 14),
  (1, 5, 1, 15),
  (1, 5, 1, 16),
  (1, 5, 2, 3),
  (1, 5, 2, 8),
  (1, 5, 2, 9),
  (1, 5, 2, 10),
  (1, 5, 2, 11),
  (1, 5, 2, 12)
]

def keysAtPart15 : Array (Key) := #[
  (1, 5, 2, 14),
  (1, 5, 2, 16),
  (1, 5, 2, 17),
  (1, 5, 2, 18),
  (1, 5, 2, 19),
  (1, 5, 2, 20),
  (1, 5, 3, 4),
  (1, 5, 3, 9),
  (1, 5, 3, 11),
  (1, 5, 3, 15),
  (1, 5, 3, 19),
  (1, 5, 4, 8),
  (1, 5, 4, 9),
  (1, 5, 4, 10),
  (1, 5, 4, 11),
  (1, 5, 4, 12),
  (1, 5, 4, 14),
  (1, 5, 4, 16),
  (1, 5, 4, 17),
  (1, 5, 4, 18)
]

def keysAtPart16 : Array (Key) := #[
  (1, 5, 4, 19),
  (1, 5, 4, 20),
  (1, 5, 8, 15),
  (1, 5, 9, 11),
  (1, 5, 9, 12),
  (1, 5, 9, 14),
  (1, 5, 9, 15),
  (1, 5, 9, 16),
  (1, 5, 10, 15),
  (1, 5, 11, 12),
  (1, 5, 11, 14),
  (1, 5, 11, 15),
  (1, 5, 11, 16),
  (1, 5, 11, 19),
  (1, 5, 12, 15),
  (1, 5, 12, 16),
  (1, 5, 12, 19),
  (1, 5, 14, 15),
  (1, 5, 14, 16),
  (1, 5, 14, 19)
]

def keysAtPart17 : Array (Key) := #[
  (1, 5, 15, 16),
  (1, 5, 15, 17),
  (1, 5, 15, 18),
  (1, 5, 15, 19),
  (1, 5, 15, 20),
  (1, 5, 16, 17),
  (1, 5, 16, 19),
  (1, 7, 0, 1),
  (1, 7, 0, 3),
  (1, 7, 0, 5),
  (1, 7, 0, 10),
  (1, 7, 0, 11),
  (1, 7, 0, 12),
  (1, 7, 0, 13),
  (1, 7, 0, 14),
  (1, 7, 0, 15),
  (1, 7, 0, 16),
  (1, 7, 0, 17),
  (1, 7, 0, 18),
  (1, 7, 0, 19)
]

def keysAtPart18 : Array (Key) := #[
  (1, 7, 0, 20),
  (1, 7, 1, 2),
  (1, 7, 1, 4),
  (1, 7, 1, 6),
  (1, 7, 1, 11),
  (1, 7, 1, 14),
  (1, 7, 1, 15),
  (1, 7, 1, 16),
  (1, 7, 1, 19),
  (1, 7, 2, 3),
  (1, 7, 2, 5),
  (1, 7, 2, 10),
  (1, 7, 2, 12),
  (1, 7, 2, 13),
  (1, 7, 2, 16),
  (1, 7, 2, 17),
  (1, 7, 2, 18),
  (1, 7, 2, 19),
  (1, 7, 2, 20),
  (1, 7, 3, 4)
]

def keysAtPart19 : Array (Key) := #[
  (1, 7, 3, 6),
  (1, 7, 3, 11),
  (1, 7, 3, 14),
  (1, 7, 3, 15),
  (1, 7, 3, 16),
  (1, 7, 3, 19),
  (1, 7, 4, 5),
  (1, 7, 4, 10),
  (1, 7, 4, 12),
  (1, 7, 4, 13),
  (1, 7, 4, 16),
  (1, 7, 4, 17),
  (1, 7, 4, 18),
  (1, 7, 4, 19),
  (1, 7, 4, 20),
  (1, 7, 5, 6),
  (1, 7, 5, 11),
  (1, 7, 5, 14),
  (1, 7, 5, 15),
  (1, 7, 5, 16)
]

def keysAtPart20 : Array (Key) := #[
  (1, 7, 5, 19),
  (1, 7, 6, 10),
  (1, 7, 6, 12),
  (1, 7, 6, 13),
  (1, 7, 6, 16),
  (1, 7, 6, 17),
  (1, 7, 6, 18),
  (1, 7, 6, 19),
  (1, 7, 6, 20),
  (1, 7, 10, 11),
  (1, 7, 10, 14),
  (1, 7, 10, 15),
  (1, 7, 10, 16),
  (1, 7, 11, 12),
  (1, 7, 11, 13),
  (1, 7, 11, 16),
  (1, 7, 11, 17),
  (1, 7, 11, 18),
  (1, 7, 11, 19),
  (1, 7, 11, 20)
]

def keysAtPart21 : Array (Key) := #[
  (1, 7, 12, 15),
  (1, 7, 12, 16),
  (1, 7, 13, 14),
  (1, 7, 13, 15),
  (1, 7, 13, 16),
  (1, 7, 13, 19),
  (1, 7, 14, 17),
  (1, 7, 14, 18),
  (1, 7, 14, 20),
  (1, 7, 15, 16),
  (1, 7, 15, 17),
  (1, 7, 15, 18),
  (1, 7, 15, 19),
  (1, 7, 15, 20),
  (1, 7, 16, 17),
  (1, 7, 16, 18),
  (1, 7, 16, 19),
  (1, 7, 16, 20),
  (1, 7, 17, 19),
  (1, 7, 18, 19)
]

def keysAtPart22 : Array (Key) := #[
  (1, 9, 0, 1),
  (1, 9, 0, 3),
  (1, 9, 0, 5),
  (1, 9, 0, 7),
  (1, 9, 0, 12),
  (1, 9, 0, 13),
  (1, 9, 0, 14),
  (1, 9, 0, 20),
  (1, 9, 1, 2),
  (1, 9, 1, 4),
  (1, 9, 1, 6),
  (1, 9, 1, 8),
  (1, 9, 1, 15),
  (1, 9, 1, 16),
  (1, 9, 1, 17),
  (1, 9, 1, 18),
  (1, 9, 2, 3),
  (1, 9, 2, 5),
  (1, 9, 2, 7),
  (1, 9, 2, 12)
]

def keysAtPart23 : Array (Key) := #[
  (1, 9, 2, 13),
  (1, 9, 2, 14),
  (1, 9, 2, 20),
  (1, 9, 3, 4),
  (1, 9, 3, 6),
  (1, 9, 3, 8),
  (1, 9, 3, 15),
  (1, 9, 3, 16),
  (1, 9, 3, 17),
  (1, 9, 3, 18),
  (1, 9, 4, 5),
  (1, 9, 4, 7),
  (1, 9, 4, 11),
  (1, 9, 4, 12),
  (1, 9, 4, 13),
  (1, 9, 4, 14),
  (1, 9, 4, 20),
  (1, 9, 5, 6),
  (1, 9, 5, 8),
  (1, 9, 5, 15)
]

def keysAtPart24 : Array (Key) := #[
  (1, 9, 5, 16),
  (1, 9, 5, 17),
  (1, 9, 5, 18),
  (1, 9, 6, 7),
  (1, 9, 6, 11),
  (1, 9, 6, 12),
  (1, 9, 6, 13),
  (1, 9, 6, 14),
  (1, 9, 6, 20),
  (1, 9, 7, 8),
  (1, 9, 7, 11),
  (1, 9, 7, 15),
  (1, 9, 7, 16),
  (1, 9, 7, 17),
  (1, 9, 7, 18),
  (1, 9, 8, 12),
  (1, 9, 8, 13),
  (1, 9, 8, 14),
  (1, 9, 8, 20),
  (1, 9, 11, 12)
]

def keysAtPart25 : Array (Key) := #[
  (1, 9, 11, 13),
  (1, 9, 11, 20),
  (1, 9, 12, 15),
  (1, 9, 12, 16),
  (1, 9, 12, 17),
  (1, 9, 12, 18),
  (1, 9, 13, 15),
  (1, 9, 13, 16),
  (1, 9, 13, 17),
  (1, 9, 13, 18),
  (1, 9, 14, 15),
  (1, 9, 14, 16),
  (1, 9, 14, 17),
  (1, 9, 14, 18),
  (1, 9, 15, 20),
  (1, 9, 16, 20),
  (1, 9, 17, 20),
  (1, 9, 18, 20),
  (1, 12, 3, 4),
  (1, 12, 3, 6)
]

def keysAtPart26 : Array (Key) := #[
  (1, 12, 3, 8),
  (1, 12, 3, 10),
  (1, 12, 3, 15),
  (1, 12, 3, 16),
  (1, 12, 3, 17),
  (1, 12, 3, 18),
  (1, 12, 3, 20),
  (1, 12, 4, 13),
  (1, 12, 4, 14),
  (1, 12, 6, 11),
  (1, 12, 6, 13),
  (1, 12, 6, 14),
  (1, 12, 8, 11),
  (1, 12, 8, 13),
  (1, 12, 8, 14),
  (1, 12, 10, 11),
  (1, 12, 10, 13),
  (1, 12, 10, 14),
  (1, 12, 11, 13),
  (1, 12, 11, 14)
]

def keysAtPart27 : Array (Key) := #[
  (1, 12, 11, 15),
  (1, 12, 11, 17),
  (1, 12, 11, 18),
  (1, 12, 11, 20),
  (1, 12, 13, 14),
  (1, 12, 13, 15),
  (1, 12, 13, 16),
  (1, 12, 13, 17),
  (1, 12, 13, 18),
  (1, 12, 13, 20),
  (1, 12, 14, 15),
  (1, 12, 14, 16),
  (1, 12, 14, 17),
  (1, 12, 14, 18),
  (1, 12, 14, 20),
  (1, 15, 0, 1),
  (1, 15, 0, 3),
  (1, 15, 0, 8),
  (1, 15, 0, 10),
  (1, 15, 0, 14)
]

def keysAtPart28 : Array (Key) := #[
  (1, 15, 0, 18),
  (1, 15, 0, 20),
  (1, 15, 1, 2),
  (1, 15, 1, 7),
  (1, 15, 1, 9),
  (1, 15, 1, 11),
  (1, 15, 1, 12),
  (1, 15, 1, 16),
  (1, 15, 1, 17),
  (1, 15, 1, 19),
  (1, 15, 2, 3),
  (1, 15, 2, 8),
  (1, 15, 2, 10),
  (1, 15, 2, 14),
  (1, 15, 2, 18),
  (1, 15, 2, 20),
  (1, 15, 3, 7),
  (1, 15, 3, 9),
  (1, 15, 3, 11),
  (1, 15, 3, 12)
]

def keysAtPart29 : Array (Key) := #[
  (1, 15, 3, 16),
  (1, 15, 3, 17),
  (1, 15, 3, 19),
  (1, 15, 7, 8),
  (1, 15, 7, 10),
  (1, 15, 7, 14),
  (1, 15, 7, 18),
  (1, 15, 7, 20),
  (1, 15, 8, 9),
  (1, 15, 8, 11),
  (1, 15, 8, 12),
  (1, 15, 8, 14),
  (1, 15, 8, 16),
  (1, 15, 8, 17),
  (1, 15, 8, 19),
  (1, 15, 9, 10),
  (1, 15, 9, 14),
  (1, 15, 9, 18),
  (1, 15, 9, 20),
  (1, 15, 10, 11)
]

def keysAtPart30 : Array (Key) := #[
  (1, 15, 10, 12),
  (1, 15, 10, 16),
  (1, 15, 10, 17),
  (1, 15, 10, 19),
  (1, 15, 11, 14),
  (1, 15, 11, 16),
  (1, 15, 11, 18),
  (1, 15, 11, 20),
  (1, 15, 12, 14),
  (1, 15, 12, 18),
  (1, 15, 12, 20),
  (1, 15, 14, 16),
  (1, 15, 14, 17),
  (1, 15, 14, 18),
  (1, 15, 14, 19),
  (1, 15, 14, 20),
  (1, 15, 16, 17),
  (1, 15, 16, 18),
  (1, 15, 16, 20),
  (1, 15, 17, 18)
]

def keysAtPart31 : Array (Key) := #[
  (1, 15, 17, 20),
  (1, 15, 18, 19),
  (1, 15, 19, 20),
  (1, 19, 1, 2),
  (1, 19, 1, 4),
  (1, 19, 1, 6),
  (1, 19, 1, 8),
  (1, 19, 1, 11),
  (1, 19, 1, 12),
  (1, 19, 1, 14),
  (1, 19, 1, 15),
  (1, 19, 1, 16),
  (1, 19, 1, 18),
  (1, 19, 2, 3),
  (1, 19, 2, 5),
  (1, 19, 2, 12),
  (1, 19, 2, 13),
  (1, 19, 2, 14),
  (1, 19, 2, 20),
  (1, 19, 3, 4)
]

def keysAtPart32 : Array (Key) := #[
  (1, 19, 3, 6),
  (1, 19, 3, 8),
  (1, 19, 3, 11),
  (1, 19, 3, 14),
  (1, 19, 3, 15),
  (1, 19, 3, 16),
  (1, 19, 3, 18),
  (1, 19, 4, 5),
  (1, 19, 4, 12),
  (1, 19, 4, 13),
  (1, 19, 4, 14),
  (1, 19, 4, 20),
  (1, 19, 5, 6),
  (1, 19, 5, 8),
  (1, 19, 5, 11),
  (1, 19, 5, 12),
  (1, 19, 5, 14),
  (1, 19, 5, 15),
  (1, 19, 5, 16),
  (1, 19, 5, 18)
]

def keysAtPart33 : Array (Key) := #[
  (1, 19, 6, 12),
  (1, 19, 6, 13),
  (1, 19, 6, 14),
  (1, 19, 6, 20),
  (1, 19, 8, 12),
  (1, 19, 8, 13),
  (1, 19, 8, 14),
  (1, 19, 8, 20),
  (1, 19, 11, 12),
  (1, 19, 11, 13),
  (1, 19, 11, 14),
  (1, 19, 11, 20),
  (1, 19, 12, 14),
  (1, 19, 12, 15),
  (1, 19, 12, 16),
  (1, 19, 12, 17),
  (1, 19, 12, 18),
  (1, 19, 13, 14),
  (1, 19, 13, 15),
  (1, 19, 13, 16)
]

def keysAtPart34 : Array (Key) := #[
  (1, 19, 13, 18),
  (1, 19, 14, 15),
  (1, 19, 14, 16),
  (1, 19, 14, 17),
  (1, 19, 14, 18),
  (1, 19, 14, 20),
  (1, 19, 15, 20),
  (1, 19, 16, 20),
  (1, 19, 18, 20),
  (2, 1561946, 0, 0),
  (2, 1557994, 0, 0),
  (2, 1559894, 0, 0),
  (2, 1461610, 0, 0),
  (2, 1547605, 0, 0),
  (2, 2072569, 0, 0),
  (2, 1492294, 0, 0),
  (2, 744165, 0, 0),
  (2, 384341, 0, 0),
  (2, 1561930, 0, 0),
  (2, 2084810, 0, 0)
]

def keysAtPart35 : Array (Key) := #[
  (2, 625365, 0, 0),
  (2, 627413, 0, 0),
  (2, 2084682, 0, 0),
  (2, 1496442, 0, 0),
  (2, 1394026, 0, 0),
  (2, 641877, 0, 0),
  (2, 2084859, 0, 0),
  (2, 1018853, 0, 0),
  (2, 2002773, 0, 0),
  (2, 707285, 0, 0),
  (2, 2052043, 0, 0),
  (2, 116949, 0, 0),
  (2, 1021941, 0, 0),
  (2, 494421, 0, 0),
  (2, 2069845, 0, 0),
  (2, 2068475, 0, 0),
  (2, 1545554, 0, 0),
  (2, 2088935, 0, 0),
  (2, 1496426, 0, 0),
  (2, 511317, 0, 0)
]

def keysAtPart36 : Array (Key) := #[
  (2, 1039353, 0, 0),
  (2, 1019221, 0, 0),
  (2, 986085, 0, 0),
  (2, 1018836, 0, 0),
  (2, 1394010, 0, 0),
  (2, 1038309, 0, 0),
  (2, 1410390, 0, 0),
  (2, 1426794, 0, 0),
  (2, 361296, 0, 0),
  (2, 1023993, 0, 0),
  (2, 2070513, 0, 0),
  (2, 643833, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 360 then (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))))) else (if i < 260 then (if i < 220 then (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0)) else (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0))) else (if i < 300 then (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)) else (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else keysAtPart17[i-340]?.getD (3,0,0,0)))))) else (if i < 540 then (if i < 440 then (if i < 400 then (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0)) else (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else keysAtPart21[i-420]?.getD (3,0,0,0))) else (if i < 480 then (if i < 460 then keysAtPart22[i-440]?.getD (3,0,0,0) else keysAtPart23[i-460]?.getD (3,0,0,0)) else (if i < 500 then keysAtPart24[i-480]?.getD (3,0,0,0) else (if i < 520 then keysAtPart25[i-500]?.getD (3,0,0,0) else keysAtPart26[i-520]?.getD (3,0,0,0))))) else (if i < 640 then (if i < 580 then (if i < 560 then keysAtPart27[i-540]?.getD (3,0,0,0) else keysAtPart28[i-560]?.getD (3,0,0,0)) else (if i < 600 then keysAtPart29[i-580]?.getD (3,0,0,0) else (if i < 620 then keysAtPart30[i-600]?.getD (3,0,0,0) else keysAtPart31[i-620]?.getD (3,0,0,0)))) else (if i < 680 then (if i < 660 then keysAtPart32[i-640]?.getD (3,0,0,0) else keysAtPart33[i-660]?.getD (3,0,0,0)) else (if i < 700 then keysAtPart34[i-680]?.getD (3,0,0,0) else (if i < 720 then keysAtPart35[i-700]?.getD (3,0,0,0) else keysAtPart36[i-720]?.getD (3,0,0,0)))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(137, 127), (146, 131), (157, 141), (165, 145), (171, 149), (177, 153), (182, 165), (698, 0)],
  [(732, 157), (698, 148), (152, 139), (160, 143), (167, 147), (170, 151), (172, 159), (173, 161), (174, 163), (712, 0)],
  [(732, 157), (710, 250), (305, 215), (321, 219), (344, 241), (700, 0)],
  [(347, 297), (348, 301), (350, 315), (351, 317), (354, 323), (355, 325), (356, 327), (357, 329), (358, 331), (359, 333), (360, 335), (702, 0)],
  [(443, 379), (458, 383), (471, 387), (483, 391), (489, 395), (490, 401), (491, 409), (492, 411), (493, 413), (494, 415), (721, 0)],
  [(457, 383), (470, 387), (477, 391), (479, 409), (714, 0)],
  [(736, 393), (449, 381), (463, 385), (472, 401), (474, 405), (475, 407), (728, 0)],
  [(736, 393), (737, 389), (738, 387), (714, 390), (450, 381), (464, 385), (484, 401), (486, 405), (487, 407), (728, 0)],
  [(736, 393), (448, 381), (456, 385), (460, 405), (461, 407), (713, 0)],
  [(736, 393), (737, 389), (740, 383), (739, 408), (452, 381), (466, 385), (506, 405), (510, 407), (713, 0)],
  [(736, 393), (377, 299), (393, 303), (741, 410), (453, 381), (467, 385), (480, 389), (507, 405), (511, 407), (713, 0)],
  [(289, 213), (306, 217), (311, 227), (313, 231), (316, 239), (318, 245), (319, 247), (320, 249), (734, 0)],
  [(272, 211), (288, 215), (289, 219), (290, 233), (291, 239), (292, 241), (293, 243), (711, 0)],
  [(294, 217), (295, 227), (297, 231), (302, 245), (303, 247), (304, 249), (734, 0)],
  [(743, 219), (744, 213), (745, 215), (711, 240), (309, 217), (322, 227), (328, 231), (341, 245), (342, 247), (343, 249), (734, 0)],
  [(281, 211), (300, 215), (316, 219), (325, 229), (330, 233), (337, 241), (338, 243), (339, 249), (700, 0)],
  [(747, 239), (734, 150), (135, 127), (155, 141), (163, 145), (176, 165), (733, 0)],
  [(445, 379), (460, 383), (474, 387), (486, 391), (496, 395), (500, 401), (506, 409), (507, 411), (508, 413), (509, 415), (721, 0)],
  [(138, 127), (148, 131), (158, 141), (166, 145), (173, 149), (179, 153), (183, 165), (698, 0)],
  [(473, 387), (495, 395), (502, 409), (504, 413), (721, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(447, 379), (462, 383), (476, 387), (488, 391), (498, 395), (501, 401), (514, 409), (515, 411), (516, 413), (517, 415), (721, 0)],
  [(747, 239), (743, 219), (745, 215), (700, 240), (309, 217), (322, 227), (328, 231), (341, 245), (342, 247), (734, 0)],
  [(743, 219), (753, 212), (288, 215), (292, 241), (700, 0)],
  [(353, 295), (373, 299), (389, 303), (403, 307), (414, 317), (422, 323), (423, 325), (424, 327), (425, 333), (705, 0)],
  [(349, 295), (370, 299), (386, 303), (395, 307), (396, 317), (397, 323), (398, 325), (399, 327), (400, 333), (705, 0)],
  [(705, 322), (410, 315), (426, 329), (427, 331), (428, 335), (708, 0)],
  [(323, 229), (329, 235), (701, 0)],
  [(347, 295), (361, 299), (362, 303), (363, 307), (364, 317), (365, 323), (366, 325), (367, 327), (368, 333), (705, 0)],
  [(348, 295), (369, 299), (379, 303), (380, 307), (381, 317), (382, 323), (383, 325), (384, 327), (385, 333), (705, 0)],
  [(732, 157), (750, 161), (748, 152), (136, 127), (153, 139), (156, 141), (161, 143), (164, 145), (168, 147), (175, 151), (178, 159), (180, 163), (181, 165), (712, 0)],
  [(527, 513), (530, 517), (533, 521), (536, 525), (538, 527), (544, 533), (545, 535), (546, 537), (547, 539), (548, 541), (549, 545), (691, 0)],
  [(357, 295), (375, 299), (391, 303), (405, 307), (416, 317), (426, 323), (430, 325), (434, 327), (438, 333), (705, 0)],
  [(736, 393), (749, 405), (752, 419), (763, 329), (454, 381), (468, 385), (481, 389), (512, 407), (757, 332), (713, 330), (439, 0)],
  [(736, 393), (749, 405), (752, 419), (763, 329), (757, 332), (764, 413), (439, 331), (742, 394), (451, 381), (465, 385), (478, 389), (497, 407), (713, 0)],
  [(765, 402), (459, 383), (485, 391), (499, 401), (503, 411), (751, 0)],
  [(736, 393), (749, 405), (752, 419), (763, 329), (440, 381), (441, 385), (442, 389), (444, 403), (446, 407), (757, 332), (713, 330), (439, 0)],
  [(736, 393), (749, 405), (752, 419), (763, 329), (757, 332), (767, 379), (439, 331), (766, 414), (455, 381), (469, 385), (482, 389), (505, 403), (513, 407), (713, 0)],
  [(747, 239), (755, 321), (756, 305), (759, 297), (760, 301), (763, 329), (277, 211), (296, 215), (312, 219), (323, 233), (326, 241), (327, 243), (711, 0)],
  [(732, 157), (750, 161), (762, 531), (730, 510), (518, 513), (519, 517), (520, 521), (521, 525), (522, 535), (523, 537), (524, 539), (525, 541), (526, 545), (691, 0)],
  [(199, 171), (216, 175), (223, 181), (230, 183), (238, 185), (247, 189), (258, 197), (259, 201), (260, 203), (261, 205), (262, 209), (690, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(194, 169), (211, 173), (245, 187), (257, 193), (271, 207), (725, 0)],
  [(772, 209), (690, 174), (185, 169), (202, 173), (213, 187), (214, 191), (215, 193), (218, 207), (717, 0)],
  [(762, 531), (720, 524), (729, 532), (537, 0)],
  [(732, 157), (750, 161), (770, 166), (712, 130), (151, 0)],
  [(134, 127), (144, 131), (154, 141), (162, 145), (167, 149), (168, 153), (169, 165), (698, 0)],
  [(732, 157), (750, 161), (776, 147), (733, 152), (153, 139), (161, 143), (175, 151), (178, 159), (180, 163), (712, 0)],
  [(25, 85), (45, 95), (58, 97), (67, 99), (76, 101), (84, 103), (93, 105), (99, 107), (107, 109), (119, 113), (123, 115), (127, 117), (129, 119), (131, 121), (132, 123), (774, 0)],
  [(776, 147), (526, 511), (543, 527), (554, 533), (777, 130), (140, 139), (142, 143), (145, 151), (147, 159), (149, 163), (775, 0)],
  [(32, 87), (52, 97), (71, 101), (87, 105), (100, 109), (108, 113), (109, 115), (110, 117), (111, 119), (112, 121), (113, 125), (689, 0)],
  [(16, 87), (17, 97), (21, 113), (22, 115), (689, 0)],
  [(780, 111), (778, 125), (781, 85), (695, 122), (36, 87), (57, 97), (118, 113), (122, 115), (689, 0)],
  [(24, 85), (112, 111), (130, 123), (695, 0)],
  [(780, 111), (783, 121), (782, 118), (23, 85), (128, 123), (695, 0)],
  [(778, 125), (784, 116), (35, 87), (55, 97), (115, 113), (120, 115), (124, 119), (125, 121), (703, 0)],
  [(18, 85), (71, 111), (74, 117), (75, 123), (695, 0)],
  [(780, 111), (786, 101), (785, 104), (19, 85), (90, 117), (92, 123), (695, 0)],
  [(29, 87), (48, 97), (68, 101), (77, 105), (78, 109), (79, 113), (80, 115), (81, 117), (82, 119), (83, 121), (84, 125), (689, 0)],
  [(561, 631), (575, 635), (587, 645), (598, 649), (607, 653), (610, 655), (615, 659), (618, 663), (620, 665), (622, 669), (696, 0)],
  [(565, 633), (578, 637), (589, 647), (599, 651), (604, 659), (605, 663), (606, 667), (607, 671), (704, 0)],
  [(790, 653), (556, 631), (570, 635), (576, 645), (577, 649), (579, 655), (581, 665), (582, 669), (696, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(568, 633), (581, 637), (593, 647), (602, 651), (612, 659), (616, 663), (619, 667), (620, 671), (704, 0)],
  [(790, 653), (792, 665), (555, 631), (562, 635), (563, 645), (564, 649), (566, 655), (569, 669), (696, 0)],
  [(790, 653), (792, 665), (566, 633), (579, 637), (590, 647), (600, 651), (608, 659), (609, 667), (610, 671), (692, 0)],
  [(41, 95), (52, 97), (100, 109), (108, 113), (111, 119), (703, 0)],
  [(790, 653), (792, 665), (794, 655), (560, 631), (574, 635), (586, 645), (597, 649), (621, 669), (795, 111), (696, 0)],
  [(790, 653), (792, 665), (583, 647), (584, 651), (692, 0)],
  [(790, 653), (792, 665), (794, 655), (557, 631), (571, 635), (588, 649), (594, 669), (795, 111), (696, 0)],
  [(790, 653), (792, 665), (794, 655), (795, 111), (796, 667), (797, 645), (798, 647), (692, 650), (558, 631), (572, 635), (595, 649), (603, 669), (696, 0)],
  [(754, 232), (298, 215), (314, 219), (331, 241), (758, 0)],
  [(747, 239), (800, 242), (301, 215), (317, 219), (332, 233), (340, 241), (345, 245), (709, 0)],
  [(747, 239), (801, 210), (274, 217), (276, 227), (278, 231), (279, 233), (282, 241), (283, 243), (284, 245), (285, 247), (287, 251), (699, 0)],
  [(747, 239), (755, 321), (756, 305), (759, 297), (760, 301), (763, 329), (411, 315), (420, 319), (431, 331), (432, 333), (433, 335), (744, 213), (769, 229), (802, 248), (286, 211), (333, 233), (346, 243), (746, 0)],
  [(352, 295), (372, 299), (388, 303), (402, 307), (413, 317), (420, 325), (421, 327), (768, 0)],
  [(763, 329), (356, 295), (374, 299), (390, 303), (404, 307), (412, 315), (415, 317), (429, 325), (435, 331), (436, 333), (437, 335), (708, 0)],
  [(350, 295), (371, 299), (387, 303), (401, 307), (409, 317), (411, 325), (412, 327), (768, 0)],
  [(747, 239), (755, 321), (756, 305), (759, 297), (760, 301), (763, 329), (804, 319), (806, 315), (392, 331), (394, 335), (711, 0)],
  [(360, 295), (378, 299), (394, 303), (408, 307), (419, 317), (433, 325), (437, 327), (768, 0)],
  [(795, 111), (789, 671), (791, 637), (793, 633), (799, 0)],
  [(771, 195), (188, 169), (205, 173), (226, 183), (235, 187), (236, 191), (237, 193), (239, 203), (240, 207), (724, 0)],
  [(198, 171), (214, 175), (221, 181), (228, 183), (236, 185), (246, 189), (250, 197), (251, 201), (252, 203), (253, 205), (254, 209), (690, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(771, 195), (811, 191), (193, 169), (210, 173), (244, 187), (256, 193), (270, 207), (724, 0)],
  [(195, 171), (202, 175), (203, 181), (204, 183), (205, 185), (206, 189), (207, 197), (208, 201), (209, 203), (210, 205), (211, 209), (690, 0)],
  [(771, 195), (811, 191), (813, 173), (185, 169), (213, 187), (215, 193), (218, 207), (724, 0)],
  [(184, 171), (185, 175), (186, 181), (187, 183), (188, 185), (189, 189), (190, 197), (191, 201), (192, 203), (193, 205), (194, 209), (690, 0)],
  [(39, 95), (50, 97), (94, 109), (96, 115), (97, 119), (703, 0)],
  [(32, 87), (52, 97), (71, 101), (87, 105), (100, 109), (108, 113), (109, 115), (110, 117), (111, 119), (112, 121), (113, 125), (689, 0)],
  [(790, 653), (792, 665), (817, 111), (809, 662), (789, 671), (567, 633), (580, 637), (592, 647), (601, 651), (617, 667), (692, 0)],
  [(788, 103), (790, 653), (792, 665), (817, 111), (816, 107), (818, 658), (559, 631), (573, 635), (585, 645), (591, 647), (596, 649), (611, 663), (613, 667), (614, 669), (722, 108), (20, 85), (40, 95), (51, 97), (61, 99), (103, 117), (104, 119), (106, 123), (706, 0)],
  [(771, 195), (811, 191), (813, 173), (815, 169), (220, 187), (222, 193), (225, 207), (819, 114), (54, 97), (120, 117), (724, 0)],
  [(771, 195), (811, 191), (813, 173), (815, 169), (817, 111), (819, 114), (820, 181), (54, 97), (102, 109), (120, 117), (724, 192), (810, 185), (812, 205), (255, 201), (707, 0)],
  [(817, 111), (201, 171), (225, 181), (233, 183), (240, 185), (249, 189), (264, 197), (266, 201), (268, 203), (270, 205), (773, 0)],
  [(816, 107), (819, 114), (820, 181), (822, 207), (54, 97), (120, 117), (821, 186), (810, 185), (812, 205), (814, 175), (197, 171), (241, 189), (242, 193), (243, 197), (245, 209), (718, 0)],
  [(0, 43), (2, 49), (3, 53), (4, 57), (5, 61), (6, 65), (7, 67), (8, 77), (9, 81), (726, 0)],
  [(762, 531), (788, 103), (21, 85), (33, 87), (42, 95), (53, 97), (62, 99), (72, 101), (88, 105), (95, 107), (101, 109), (114, 115), (115, 117), (116, 119), (117, 121), (118, 123), (119, 125), (694, 532), (528, 513), (531, 517), (534, 521), (537, 525), (550, 535), (551, 537), (553, 541), (554, 545), (824, 47), (715, 66), (1, 43), (10, 49), (11, 53), (12, 57), (13, 61), (14, 65), (15, 81), (716, 0)],
  [(200, 171), (217, 175), (224, 181), (239, 185), (248, 189), (263, 197), (265, 201), (267, 205), (269, 209), (727, 0)],
  [(826, 203), (196, 171), (212, 175), (219, 181), (226, 185), (227, 189), (229, 193), (231, 197), (232, 205), (234, 209), (718, 0)],
  [(280, 211), (299, 215), (315, 219), (324, 229), (329, 233), (334, 241), (335, 243), (336, 249), (700, 0)],
  [(133, 127), (141, 141), (143, 145), (150, 165), (779, 0)],
  [(747, 239), (755, 321), (756, 305), (759, 297), (760, 301), (763, 329), (804, 319), (806, 315), (808, 335), (406, 331), (407, 333), (711, 0)],
  [(747, 239), (755, 321), (756, 305), (759, 297), (760, 301), (763, 329), (804, 319), (806, 315), (808, 335), (805, 327), (807, 303), (830, 307), (711, 330), (376, 299), (417, 317), (757, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(304, 215), (320, 219), (333, 233), (343, 241), (803, 325), (805, 327), (830, 307), (735, 295), (831, 332), (377, 299), (393, 303), (418, 317), (768, 0)],
  [(803, 325), (832, 249), (800, 228), (296, 215), (312, 219), (323, 233), (326, 241), (805, 327), (830, 307), (735, 295), (831, 332), (377, 299), (393, 303), (418, 317), (768, 0)],
  [(272, 213), (277, 229), (286, 249), (802, 0)],
  [(139, 127), (150, 131), (159, 141), (176, 151), (181, 153), (834, 211), (833, 242), (327, 229), (346, 249), (801, 0)],
  [(747, 239), (283, 211), (301, 215), (317, 219), (327, 229), (332, 233), (340, 241), (345, 245), (346, 249), (709, 0)],
  [(359, 295), (377, 299), (393, 303), (407, 307), (418, 317), (432, 325), (436, 327), (768, 0)],
  [(762, 531), (788, 103), (825, 113), (826, 203), (827, 183), (778, 125), (823, 104), (19, 85), (38, 95), (49, 97), (60, 99), (85, 107), (86, 109), (89, 115), (90, 117), (91, 119), (92, 123), (720, 0)],
  [(762, 531), (788, 103), (825, 113), (18, 85), (37, 95), (47, 97), (59, 99), (70, 109), (73, 115), (74, 117), (75, 123), (731, 0)],
  [(825, 113), (31, 87), (70, 101), (86, 105), (102, 115), (105, 121), (107, 125), (819, 0)],
  [(776, 147), (835, 165), (133, 127), (140, 139), (141, 141), (142, 143), (143, 145), (145, 151), (147, 159), (149, 163), (151, 167), (770, 0)],
  [(633, 803), (639, 807), (640, 811), (643, 827), (644, 829), (697, 0)],
  [(836, 243), (627, 801), (642, 805), (654, 809), (668, 823), (669, 825), (670, 827), (671, 839), (723, 0)],
  [(634, 803), (647, 807), (652, 811), (653, 815), (654, 821), (655, 823), (656, 827), (657, 829), (658, 831), (659, 835), (697, 0)],
  [(836, 243), (844, 809), (700, 210), (276, 227), (284, 245), (285, 247), (723, 0)],
  [(825, 113), (840, 109), (36, 87), (57, 97), (75, 101), (92, 105), (122, 115), (126, 117), (128, 119), (130, 121), (132, 125), (689, 0)],
  [(825, 113), (840, 109), (28, 87), (46, 97), (59, 101), (60, 105), (63, 115), (64, 117), (65, 119), (66, 121), (67, 125), (689, 0)],
  [(825, 113), (840, 109), (35, 87), (43, 95), (55, 97), (74, 101), (90, 105), (120, 115), (124, 119), (125, 121), (127, 125), (703, 0)],
  [(762, 531), (788, 103), (825, 113), (840, 109), (846, 123), (847, 99), (848, 117), (829, 545), (841, 532), (534, 521), (537, 525), (552, 539), (553, 541), (731, 0)],
  [(788, 103), (817, 111), (840, 109), (846, 123), (847, 99), (848, 117), (829, 545), (24, 85), (44, 95), (56, 97), (98, 107), (121, 115), (849, 526), (529, 517), (532, 521), (535, 525), (539, 533), (540, 535), (541, 539), (542, 541), (695, 0)],
  [(836, 243), (273, 211), (288, 213), (294, 217), (295, 227), (296, 229), (297, 231), (298, 233), (302, 245), (303, 247), (304, 249), (761, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(836, 243), (274, 211), (294, 215), (306, 219), (307, 229), (308, 233), (309, 241), (310, 249), (700, 0)],
  [(836, 243), (852, 217), (275, 211), (289, 213), (311, 227), (312, 229), (313, 231), (314, 233), (318, 245), (319, 247), (320, 249), (761, 0)],
  [(836, 243), (852, 217), (851, 215), (853, 219), (700, 240), (292, 213), (322, 227), (328, 231), (341, 245), (342, 247), (761, 0)],
  [(762, 531), (788, 103), (825, 113), (840, 109), (846, 123), (847, 99), (848, 117), (829, 545), (841, 532), (850, 121), (534, 521), (537, 525), (552, 539), (553, 541), (839, 101), (838, 86), (16, 85), (27, 97), (34, 115), (731, 0)],
  [(788, 103), (825, 113), (840, 109), (847, 99), (829, 545), (850, 121), (855, 526), (778, 125), (529, 517), (532, 521), (535, 525), (539, 533), (540, 535), (541, 539), (542, 541), (787, 106), (30, 87), (69, 101), (85, 105), (816, 0)],
  [(626, 801), (641, 805), (666, 827), (667, 839), (845, 0)],
  [(623, 803), (624, 807), (625, 811), (626, 815), (627, 821), (628, 823), (629, 827), (630, 829), (631, 831), (632, 835), (697, 0)],
  [(747, 239), (755, 321), (756, 305), (759, 297), (760, 301), (763, 329), (804, 319), (806, 315), (808, 335), (836, 243), (837, 333), (286, 211), (304, 215), (320, 219), (333, 233), (343, 241), (711, 330), (358, 295), (431, 325), (831, 0)],
  [(837, 333), (358, 295), (376, 299), (392, 303), (406, 307), (417, 317), (427, 323), (431, 325), (435, 327), (705, 0)],
  [(804, 319), (806, 315), (808, 335), (837, 333), (859, 249), (860, 331), (664, 823), (665, 825), (769, 229), (857, 0)],
  [(804, 319), (806, 315), (808, 335), (836, 243), (837, 333), (844, 809), (858, 801), (859, 249), (860, 331), (861, 815), (769, 229), (723, 804), (843, 821), (645, 831), (842, 0)],
  [(861, 815), (862, 826), (637, 803), (650, 807), (662, 811), (670, 821), (681, 829), (682, 831), (683, 833), (693, 0)],
  [(804, 319), (806, 315), (808, 335), (836, 243), (837, 333), (844, 809), (858, 801), (859, 249), (860, 331), (863, 834), (769, 229), (646, 805), (684, 827), (723, 0)],
  [(861, 815), (864, 824), (636, 803), (649, 807), (661, 811), (669, 821), (677, 827), (678, 829), (679, 831), (680, 835), (697, 0)],
  [(861, 815), (865, 838), (638, 803), (651, 807), (663, 811), (671, 821), (685, 827), (686, 829), (687, 831), (688, 835), (697, 0)],
  [(825, 113), (826, 203), (827, 183), (829, 545), (850, 121), (856, 94), (778, 125), (26, 87), (37, 101), (38, 105), (823, 0)],
  [(635, 803), (648, 807), (660, 811), (664, 815), (668, 821), (672, 827), (673, 829), (674, 831), (675, 833), (676, 835), (719, 0)],
  [(804, 319), (806, 315), (808, 335), (837, 333), (859, 249), (860, 331), (867, 131), (868, 823), (769, 229), (851, 215), (853, 219), (854, 210), (276, 227), (282, 241), (284, 245), (285, 247), (866, 0)],
  [(804, 319), (806, 315), (808, 335), (828, 235), (836, 243), (837, 333), (859, 249), (860, 331), (867, 131), (869, 232), (769, 229), (851, 215), (853, 219), (279, 211), (331, 241), (701, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 792 then (if i < 752 then hintsAtPart0[i-732]?.getD [] else (if i < 772 then hintsAtPart1[i-752]?.getD [] else hintsAtPart2[i-772]?.getD [])) else (if i < 832 then (if i < 812 then hintsAtPart3[i-792]?.getD [] else hintsAtPart4[i-812]?.getD []) else (if i < 852 then hintsAtPart5[i-832]?.getD [] else hintsAtPart6[i-852]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (732+i)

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
theorem allSeedsChunk592 : (List.range' 592 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk608 : (List.range' 608 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk624 : (List.range' 624 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk640 : (List.range' 640 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk656 : (List.range' 656 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk672 : (List.range' 672 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk688 : (List.range' 688 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk704 : (List.range' 704 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk720 : (List.range' 720 12).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 732) : testSeed i = true := by
  have partition : List.range 732 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 16) ++ (List.range' 576 16) ++ (List.range' 592 16) ++ (List.range' 608 16) ++ (List.range' 624 16) ++ (List.range' 640 16) ++ (List.range' 656 16) ++ (List.range' 672 16) ++ (List.range' 688 16) ++ (List.range' 704 16) ++ (List.range' 720 12) := by decide +kernel
  have all : (List.range 732).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528, allSeedsChunk544, allSeedsChunk560, allSeedsChunk576, allSeedsChunk592, allSeedsChunk608, allSeedsChunk624, allSeedsChunk640, allSeedsChunk656, allSeedsChunk672, allSeedsChunk688, allSeedsChunk704, allSeedsChunk720]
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
theorem allRupChunk120 : (List.range' 120 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk132 : (List.range' 132 7).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 139) : testRup i = true := by
  have partition : List.range 139 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 7) := by decide +kernel
  have all : (List.range 139).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 732 870 allSeeds
  · intro j lo hi
    have check := allRup (j-732) (by omega)
    have e : 732+(j-732) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30654_aux

theorem PEqualNP.Outside.L_lib_30654 :
    let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 5], [5, 15], [6, 7], [16, 17], [8, 9], [9, 18], [10, 19], [0, 20], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [5, 6], [7, 8, 17], [7, 8], [9, 10], [0, 10], [0, 1]]
    ∀ M : List (List ℕ), M.length = 21 →
      (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 13 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30654_aux.verified M hM
