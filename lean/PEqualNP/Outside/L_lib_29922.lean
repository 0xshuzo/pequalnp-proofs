import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29922_aux
def base : List (List ℕ) := [[1, 8], [2, 3], [3, 11], [4, 5], [5, 13], [7, 14], [0, 1], [0, 6], [1, 9], [2, 10], [1, 2], [3, 12], [3, 4], [5, 7], [0, 7]]
def n : ℕ := 15
def s : ℕ := 3
def t : ℕ := 6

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
  [5, 13],
  [5, 19],
  [5, 21],
  [5, 29],
  [7, 9],
  [7, 13],
  [7, 15],
  [7, 19],
  [7, 21],
  [7, 23],
  [7, 25],
  [7, 27],
  [9, 11],
  [9, 13],
  [9, 19],
  [9, 21],
  [9, 29],
  [11, 13]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [11, 15],
  [11, 19],
  [11, 21],
  [11, 23],
  [11, 25],
  [11, 27],
  [13, 15],
  [13, 19],
  [13, 21],
  [13, 23],
  [13, 25],
  [13, 27],
  [13, 29],
  [15, 19],
  [15, 21],
  [15, 27],
  [15, 29],
  [19, 21],
  [19, 23],
  [19, 25]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [19, 27],
  [19, 29],
  [21, 23],
  [21, 25],
  [21, 27],
  [21, 29],
  [23, 29],
  [25, 29],
  [27, 29],
  [31, 39],
  [31, 41],
  [31, 45],
  [31, 47],
  [31, 49],
  [31, 51],
  [31, 53],
  [31, 55],
  [31, 57],
  [31, 59],
  [39, 41]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [39, 47],
  [39, 49],
  [39, 59],
  [41, 45],
  [41, 47],
  [41, 49],
  [41, 51],
  [41, 53],
  [41, 55],
  [41, 57],
  [41, 59],
  [45, 47],
  [45, 49],
  [45, 59],
  [47, 49],
  [47, 51],
  [47, 53],
  [47, 55],
  [47, 57],
  [47, 59]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [49, 51],
  [49, 53],
  [49, 55],
  [49, 57],
  [49, 59],
  [51, 59],
  [53, 59],
  [55, 59],
  [57, 59],
  [61, 63],
  [61, 69],
  [61, 75],
  [61, 77],
  [61, 85],
  [61, 87],
  [63, 71],
  [63, 77],
  [63, 79],
  [63, 81],
  [63, 89]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [69, 71],
  [69, 75],
  [69, 77],
  [69, 79],
  [69, 81],
  [69, 89],
  [71, 75],
  [71, 77],
  [71, 81],
  [71, 85],
  [71, 87],
  [75, 77],
  [75, 79],
  [75, 81],
  [75, 85],
  [75, 89],
  [77, 79],
  [77, 81],
  [77, 85],
  [77, 87]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [77, 89],
  [79, 85],
  [79, 87],
  [81, 85],
  [81, 87],
  [81, 89],
  [85, 89],
  [87, 89],
  [121, 123],
  [121, 127],
  [121, 135],
  [121, 137],
  [121, 141],
  [123, 127],
  [123, 135],
  [123, 137],
  [123, 139],
  [123, 141],
  [123, 149],
  [127, 133]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [127, 135],
  [127, 137],
  [127, 139],
  [127, 141],
  [127, 149],
  [133, 137],
  [133, 141],
  [133, 149],
  [135, 137],
  [135, 139],
  [135, 141],
  [135, 149],
  [137, 139],
  [137, 141],
  [137, 149],
  [141, 149],
  [213, 215],
  [213, 219],
  [213, 221],
  [213, 227]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [213, 229],
  [213, 231],
  [213, 233],
  [213, 235],
  [213, 237],
  [213, 239],
  [215, 221],
  [215, 227],
  [215, 239],
  [219, 221],
  [219, 227],
  [219, 239],
  [221, 227],
  [221, 229],
  [221, 231],
  [221, 233],
  [221, 235],
  [221, 237],
  [227, 229],
  [227, 231]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [227, 233],
  [227, 235],
  [227, 237],
  [227, 239],
  [229, 237],
  [229, 239],
  [231, 237],
  [231, 239],
  [233, 239],
  [235, 239],
  [237, 239],
  [245, 247],
  [245, 251],
  [245, 253],
  [245, 261],
  [245, 269],
  [247, 249],
  [247, 253],
  [247, 255],
  [247, 261]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [247, 263],
  [247, 265],
  [247, 267],
  [249, 251],
  [249, 253],
  [249, 261],
  [249, 269],
  [251, 253],
  [251, 255],
  [251, 261],
  [251, 263],
  [251, 265],
  [251, 267],
  [253, 255],
  [253, 261],
  [253, 263],
  [253, 265],
  [253, 267],
  [253, 269],
  [255, 261]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [255, 269],
  [261, 263],
  [261, 265],
  [261, 267],
  [261, 269],
  [263, 269],
  [265, 269],
  [267, 269],
  [271, 273],
  [271, 279],
  [271, 283],
  [271, 285],
  [271, 293],
  [271, 295],
  [271, 297],
  [273, 277],
  [273, 281],
  [273, 287],
  [273, 299],
  [277, 279]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [277, 283],
  [277, 285],
  [277, 293],
  [277, 295],
  [277, 297],
  [279, 281],
  [279, 287],
  [279, 299],
  [281, 283],
  [281, 285],
  [281, 293],
  [281, 295],
  [281, 297],
  [283, 287],
  [283, 299],
  [285, 287],
  [285, 299],
  [287, 293],
  [287, 295],
  [287, 297]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [293, 299],
  [295, 299],
  [297, 299],
  [301, 323],
  [307, 309],
  [307, 313],
  [307, 315],
  [307, 323],
  [307, 325],
  [307, 327],
  [309, 311],
  [309, 313],
  [309, 315],
  [309, 317],
  [309, 319],
  [309, 323],
  [309, 325],
  [309, 327],
  [309, 329],
  [311, 313]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [311, 315],
  [311, 323],
  [311, 325],
  [311, 327],
  [313, 315],
  [313, 317],
  [313, 319],
  [313, 323],
  [313, 325],
  [313, 327],
  [313, 329],
  [315, 317],
  [315, 319],
  [315, 323],
  [315, 325],
  [315, 327],
  [315, 329],
  [317, 323],
  [317, 325],
  [317, 327]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [319, 323],
  [319, 325],
  [319, 327],
  [323, 325],
  [323, 327],
  [323, 329],
  [325, 327],
  [325, 329],
  [327, 329],
  [331, 333],
  [331, 339],
  [331, 347],
  [331, 357],
  [333, 339],
  [333, 341],
  [333, 347],
  [333, 349],
  [333, 351],
  [333, 359],
  [339, 341]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [339, 347],
  [339, 349],
  [339, 351],
  [339, 357],
  [339, 359],
  [341, 347],
  [341, 357],
  [345, 347],
  [345, 351],
  [347, 349],
  [347, 351],
  [347, 357],
  [347, 359],
  [349, 357],
  [351, 357],
  [357, 359],
  [361, 363],
  [361, 375],
  [361, 377],
  [361, 387]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [363, 371],
  [363, 375],
  [363, 377],
  [363, 379],
  [363, 381],
  [363, 387],
  [363, 389],
  [371, 375],
  [371, 377],
  [371, 387],
  [375, 379],
  [375, 381],
  [375, 389],
  [377, 379],
  [377, 381],
  [377, 387],
  [377, 389],
  [379, 387],
  [381, 387],
  [387, 389]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [391, 393],
  [391, 397],
  [391, 407],
  [391, 419],
  [393, 395],
  [393, 397],
  [393, 403],
  [393, 407],
  [393, 409],
  [393, 411],
  [393, 413],
  [393, 415],
  [393, 419],
  [395, 407],
  [395, 419],
  [397, 403],
  [397, 407],
  [397, 409],
  [397, 411],
  [397, 419]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [403, 407],
  [403, 419],
  [407, 409],
  [407, 411],
  [407, 413],
  [407, 419],
  [409, 419],
  [411, 419],
  [423, 425],
  [423, 429],
  [423, 433],
  [423, 437],
  [423, 439],
  [423, 441],
  [423, 443],
  [423, 445],
  [423, 447],
  [425, 427],
  [425, 429],
  [425, 431]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [425, 433],
  [425, 437],
  [425, 439],
  [425, 441],
  [425, 443],
  [425, 445],
  [425, 447],
  [427, 429],
  [427, 433],
  [427, 437],
  [427, 439],
  [427, 441],
  [427, 443],
  [427, 445],
  [427, 447],
  [429, 431],
  [429, 437],
  [429, 439],
  [429, 441],
  [431, 433]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [431, 437],
  [431, 439],
  [431, 441],
  [431, 443],
  [431, 445],
  [431, 447],
  [433, 437],
  [433, 439],
  [433, 441],
  [433, 443],
  [433, 445],
  [437, 439],
  [437, 441],
  [437, 443],
  [437, 445],
  [437, 447],
  [439, 441],
  [439, 443],
  [439, 445],
  [439, 447]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [441, 443],
  [441, 445],
  [441, 447],
  [443, 447],
  [445, 447],
  [424, 428, 432, 436, 438, 440, 442, 444, 446],
  [308, 312, 314, 322, 324, 326],
  [272, 278, 282, 284, 292, 294, 296],
  [244, 248, 252, 254, 260, 262, 264, 266],
  [38, 44, 52, 54, 56, 212, 220, 226, 228, 230, 238],
  [30, 40, 46, 48, 58],
  [12, 14, 18, 20, 30, 38, 40, 52, 54, 56, 58],
  [12, 18, 20, 30, 38, 40, 44, 52, 54, 56, 58],
  [4, 6, 8, 10, 14, 18, 20, 22, 24, 26, 238],
  [212, 214, 218, 226, 228, 230, 232, 234, 236, 238, 396],
  [38, 40, 44, 52, 54, 56, 212, 226, 228, 230, 238],
  [312, 314, 322, 326, 330, 338, 340, 346, 348, 350, 358],
  [60, 70, 76, 78, 80, 88, 308, 312, 314, 324, 326],
  [30, 38, 46, 48, 52, 54, 56, 58, 392, 402, 410],
  [214, 218, 226, 228, 230, 232, 234, 236, 238, 392, 396]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [308, 312, 322, 324, 326, 390, 396, 406, 408, 410, 418],
  [220, 226, 228, 230, 238, 306, 308, 314, 322, 324, 326],
  [306, 308, 310, 322, 324, 328, 432, 436, 438, 440, 446],
  [424, 428, 432, 436, 438, 442, 444, 446],
  [38, 44, 48, 50, 52, 54, 56, 212, 220, 226, 238],
  [312, 314, 322, 324, 360, 370, 376, 378, 380, 386, 388],
  [312, 322, 324, 360, 370, 374, 376, 378, 380, 386, 388],
  [12, 14, 30, 38, 40, 48, 50, 52, 54, 56, 58],
  [38, 40, 44, 52, 54, 56, 58, 212, 226, 228, 230],
  [30, 38, 40, 44, 46, 52, 54, 56, 58, 252, 260],
  [38, 52, 54, 56, 390, 392, 402, 406, 408, 410, 418],
  [312, 314, 322, 324, 326, 360, 370, 376, 378, 380, 388],
  [362, 386, 390, 394, 402, 406, 408, 410, 412, 414, 418],
  [30, 40, 46, 50, 52, 58, 248, 252, 254, 264, 266, 270, 276, 280, 286, 292, 298],
  [6, 10, 14, 214, 218, 228, 230, 232, 234, 236, 238, 392, 396, 406],
  [38, 52, 54, 120, 122, 132, 134, 136, 138, 140, 148],
  [38, 40, 44, 46, 48, 52, 54, 56, 58, 212, 230],
  [4, 8, 12, 14, 18, 20, 22, 24, 26],
  [122, 126, 134, 140, 214, 218, 226, 228, 232, 234, 238],
  [120, 126, 134, 136, 138, 140, 148, 308, 312, 322, 324]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [30, 38, 46, 48, 52, 54, 122, 132, 134, 140, 148],
  [38, 44, 46, 48, 50, 52, 54, 56, 212, 220, 238],
  [226, 244, 246, 248, 250, 254, 260, 262, 264, 266, 268],
  [214, 218, 226, 228, 230, 232, 234, 236, 392, 396, 418],
  [212, 214, 226, 228, 230, 232, 234, 370, 374, 386, 388],
  [30, 40, 44, 46, 48, 390, 394, 396, 406, 408, 424, 426, 430, 436, 438],
  [62, 68, 74, 84, 86, 214, 220, 226, 228, 230, 238],
  [62, 68, 70, 84, 88, 424, 432, 436, 438, 440, 446],
  [38, 40, 52, 54, 56, 58, 422, 432, 436, 438, 440],
  [308, 312, 314, 322, 326, 330, 340, 346, 348, 350, 358],
  [332, 338, 356, 390, 394, 402, 406, 408, 410, 412, 418],
  [60, 68, 70, 76, 78, 80, 84, 88, 312, 314, 326],
  [120, 126, 136, 138, 140, 148, 308, 312, 314, 322, 324],
  [38, 46, 48, 50, 52, 54, 120, 122, 132, 134, 148],
  [122, 126, 134, 140, 148, 214, 218, 226, 228, 232, 234],
  [62, 68, 80, 84, 86, 390, 394, 402, 406, 408, 418],
  [306, 310, 328, 428, 432, 436, 438, 440, 442, 444, 446],
  [4, 6, 10, 18, 28, 306, 310, 316, 318, 328, 428, 432, 440, 442, 444, 446],
  [68, 70, 74, 84, 86, 88, 212, 214, 226, 228, 230],
  [6, 10, 20, 28, 424, 428, 432, 438, 442, 444, 446]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [246, 250, 260, 268, 424, 428, 432, 436, 442, 444, 446],
  [30, 40, 46, 50, 58, 248, 252, 254, 262, 264, 266, 270, 276, 280, 286, 298],
  [68, 74, 76, 78, 80, 84, 86, 212, 214, 220, 238, 300, 310, 312, 328],
  [6, 8, 14, 24, 26, 214, 220, 228, 230, 232, 238, 332, 338, 344, 346, 356],
  [6, 8, 14, 26, 214, 220, 228, 230, 232, 234, 238, 362, 374, 376, 386],
  [6, 8, 14, 22, 24, 26, 62, 68, 74, 76, 84, 86, 214, 220, 228, 230, 238],
  [4, 12, 60, 68, 70, 74, 78, 80, 84, 86, 88, 312, 316],
  [4, 12, 14, 22, 24, 26, 312, 314, 316, 322, 324, 326, 360, 370, 378, 380, 388],
  [4, 12, 22, 312, 316, 322, 330, 338, 340, 344, 348, 350, 356, 358],
  [244, 246, 250, 262, 268, 306, 310, 318, 322, 328, 428, 432, 436, 440, 444, 446],
  [226, 228, 230, 306, 308, 310, 314, 322, 324, 326, 328],
  [30, 38, 46, 48, 52, 54, 58, 122, 132, 134, 140],
  [244, 246, 250, 268, 306, 310, 318, 328, 428, 432, 436, 440, 442, 444, 446],
  [6, 10, 14, 26, 122, 126, 134, 136, 214, 218, 228, 230, 232, 234, 238],
  [4, 6, 8, 22, 24, 120, 132, 134, 138, 140, 148, 306, 308, 316, 322, 324],
  [4, 6, 8, 14, 22, 24, 26, 220, 228, 230, 238, 306, 308, 314, 316, 322, 324, 326],
  [6, 8, 24, 26, 332, 338, 346, 356, 390, 394, 402, 408, 410, 412, 418],
  [4, 6, 8, 22, 24, 26, 306, 308, 316, 322, 324, 326, 390, 402, 408, 410, 418],
  [307],
  [55]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [127, 38, 52],
  [407, 226, 228, 230, 232, 234, 236, 218, 214],
  [431, 424, 432, 436, 438, 440, 442],
  [427, 424, 432, 436, 438, 440, 442],
  [40, 56, 426, 46, 48, 394, 44, 406, 408, 424, 390, 396, 436, 438, 52, 430, 38, 212, 230],
  [56, 52, 46, 48, 38, 392, 402, 410, 426, 394, 44, 406, 408, 424, 390, 396, 436, 438, 430, 212, 230],
  [45],
  [226, 228, 418, 230, 232, 396, 392, 38, 56, 40, 52, 212],
  [227, 50, 48, 46, 52, 56, 38],
  [238, 212, 56, 40, 52, 230, 38, 46, 48, 50],
  [431],
  [427],
  [419, 396, 48, 406, 38, 52, 46, 436, 438, 56, 424, 40, 212, 230],
  [396, 40, 48, 406, 38, 52, 436, 438, 56, 424, 46, 212, 230, 226, 232, 228],
  [397, 52, 38, 56],
  [423],
  [326, 322, 226, 314, 230, 228, 340, 358, 330, 346, 348, 350, 338],
  [386, 234, 228, 230, 232, 226, 212, 214, 418, 394, 402, 406, 408, 410, 412, 414, 390],
  [71, 408, 418, 390, 394, 402, 406],
  [315, 390, 418, 396, 406, 408, 410]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [89, 408, 418, 406, 390, 394, 402],
  [87, 324, 314, 88, 80, 312, 308, 70, 326],
  [324, 308, 80, 312, 314, 326, 68, 84, 390, 394, 402, 406, 408, 418],
  [432, 40, 436, 438, 52, 56, 38, 424, 58],
  [299],
  [297, 30, 40, 58, 46, 261],
  [271],
  [293, 30, 58, 46, 261, 40],
  [277],
  [30, 286, 58, 248, 262, 264, 266, 252, 254, 46, 40, 280],
  [231, 52, 48, 38, 56, 50],
  [69, 312, 314, 308, 326, 324],
  [80, 312, 314, 324, 308, 326, 390, 394, 402, 406, 408, 418],
  [324, 308, 238, 220, 226, 214, 230, 314, 228, 326, 390, 394, 402, 406, 408, 418],
  [141, 48, 46, 38, 50, 52],
  [123, 308, 314, 322, 324, 312],
  [327, 126, 140, 238, 214, 218, 226, 228, 232, 234],
  [349, 408, 418, 394, 402, 406, 390, 410, 412],
  [339, 312, 326, 314, 308, 322],
  [331, 408, 418, 394, 402, 406, 390, 410, 412]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [323, 238, 220, 226, 214, 230, 418, 228, 408, 390, 394, 402, 406],
  [357, 228, 314, 326, 230, 226, 322],
  [338, 228, 314, 326, 230, 226, 322, 408, 418, 394, 402, 406, 390, 410, 412],
  [308, 326, 314, 339, 238, 220, 226, 214, 230, 228, 390, 394, 402, 406, 408, 418],
  [387, 314, 326, 312, 322, 324],
  [31],
  [57],
  [363, 312, 324, 322],
  [53],
  [39],
  [238, 46, 48, 40],
  [261, 428, 446, 432, 318, 322, 328, 310, 436, 440, 444],
  [21, 446, 444, 310, 316, 318, 328, 428, 432, 440, 442],
  [7],
  [29],
  [311],
  [317],
  [319],
  [441],
  [329]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [269],
  [247],
  [251],
  [11],
  [40, 238, 424, 432, 436, 438],
  [227, 424, 432, 436, 438],
  [212, 232, 238, 226, 228, 48, 50],
  [233, 48, 50],
  [212, 238, 226, 48, 50],
  [238, 140, 226, 48, 50],
  [393, 386, 230, 232, 226, 228, 214, 212, 234],
  [392, 46, 436, 438, 48, 424, 212, 230, 234, 236, 232, 228, 226, 214, 218],
  [309, 387],
  [322, 326, 308, 436, 438, 432, 446, 228, 408, 230, 226, 418, 394, 402, 406, 390, 410, 412],
  [326, 308, 432, 436, 438, 446, 424, 390, 394, 402, 406, 408, 418, 228, 230, 410, 412],
  [41, 436, 438, 432, 446, 424],
  [443],
  [239, 392, 418],
  [237],
  [41, 392, 402, 410]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [407, 232, 230, 228, 226],
  [14, 122, 134, 136, 214, 218, 228, 230, 232, 234, 238, 40, 48],
  [48, 40, 214, 218, 228, 230, 232, 234, 238, 226],
  [15, 40, 58],
  [27, 40, 58],
  [141, 14, 26, 214, 218, 228, 230, 232, 234, 238],
  [309, 418, 402, 394, 406, 408, 410, 414, 412, 390],
  [326, 390, 226, 238, 308, 214, 230, 228, 220, 394, 402, 406, 408, 418, 410, 412],
  [40, 141, 214, 218, 228, 230, 232, 234, 238, 226],
  [213],
  [41, 238],
  [48, 238],
  [13, 238],
  [136, 322, 324, 308, 312, 314, 214, 228, 230, 238],
  [327, 314, 24, 4, 8, 308, 22, 214, 228, 230, 238],
  [333, 312, 322, 314, 326, 308],
  [322, 326, 308, 408, 418, 394, 402, 406, 390, 410, 412, 22, 26, 24, 4, 8],
  [406, 308, 22, 8, 214, 228, 230, 238, 24, 4],
  [81, 68, 22, 8, 24, 214, 228, 230, 238],
  [75, 312, 314, 326, 308]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [87, 326, 314, 312, 308, 324],
  [76, 84, 68, 312, 74, 86, 238, 300, 214, 24, 22, 8, 228, 230],
  [84, 312, 4, 74, 68, 86, 238, 300, 214, 24, 22, 8, 228, 230],
  [323, 308, 4, 238, 214, 24, 22, 8, 228, 230],
  [351, 338, 228, 230, 8, 214, 238, 24, 332],
  [357, 314, 322, 12, 4, 312, 22, 308, 326],
  [314, 312, 4, 22, 308, 24, 8, 228, 230, 214, 238],
  [315, 418, 26, 24, 4, 22, 410, 8, 390, 402, 408],
  [308, 4, 22, 24, 8, 228, 230, 214, 238],
  [377, 4, 14, 322, 26, 24, 314, 326, 312, 22, 324, 12],
  [19, 238, 230, 214, 228],
  [238, 214, 230, 228],
  [137, 46, 48],
  [444, 428, 432, 446, 436, 322],
  [445, 392, 214, 230, 228],
  [425, 322],
  [40, 438, 230, 226, 436, 424, 232, 228],
  [134, 122, 48, 58, 46, 140, 239],
  [324, 312, 322, 308, 140, 314, 48, 58, 46, 239],
  [312, 308, 322, 228, 230, 418, 408, 394, 402, 390, 410, 412, 140, 48, 58, 46, 239]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [438, 436, 228, 322, 230, 214],
  [436, 444, 322, 228, 230, 214],
  [444, 322, 228, 230, 214],
  [322, 214, 230, 228],
  [393, 214, 228, 230],
  [438, 436, 444, 406, 392, 408, 410, 394, 390, 48, 402, 46, 230],
  [436, 444, 406, 392, 408, 410, 394, 390, 48, 402, 46, 230],
  [214, 228, 230],
  [228, 230],
  [260, 226, 40, 58, 46],
  [273, 58, 266, 248, 264, 262, 254, 46, 40, 252],
  [287, 254, 252, 58, 40, 46, 248, 262, 264, 266],
  [229],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 320 then (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD []))) else (if i < 240 then (if i < 200 then (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD []) else (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD [])) else (if i < 280 then (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD []) else (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD [])))) else (if i < 480 then (if i < 400 then (if i < 360 then (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD []) else (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD [])) else (if i < 440 then (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD []) else (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []))) else (if i < 560 then (if i < 520 then (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD []) else (if i < 540 then rowsAtPart26[i-520]?.getD [] else rowsAtPart27[i-540]?.getD [])) else (if i < 600 then (if i < 580 then rowsAtPart28[i-560]?.getD [] else rowsAtPart29[i-580]?.getD []) else (if i < 620 then rowsAtPart30[i-600]?.getD [] else (if i < 640 then rowsAtPart31[i-620]?.getD [] else rowsAtPart32[i-640]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 3),
  (1, 0, 2, 5),
  (1, 0, 2, 6),
  (1, 0, 2, 9),
  (1, 0, 2, 10),
  (1, 0, 2, 14),
  (1, 0, 3, 4),
  (1, 0, 3, 6),
  (1, 0, 3, 7),
  (1, 0, 3, 9),
  (1, 0, 3, 10),
  (1, 0, 3, 11),
  (1, 0, 3, 12),
  (1, 0, 3, 13),
  (1, 0, 4, 5),
  (1, 0, 4, 6),
  (1, 0, 4, 9),
  (1, 0, 4, 10),
  (1, 0, 4, 14),
  (1, 0, 5, 6)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 5, 7),
  (1, 0, 5, 9),
  (1, 0, 5, 10),
  (1, 0, 5, 11),
  (1, 0, 5, 12),
  (1, 0, 5, 13),
  (1, 0, 6, 7),
  (1, 0, 6, 9),
  (1, 0, 6, 10),
  (1, 0, 6, 11),
  (1, 0, 6, 12),
  (1, 0, 6, 13),
  (1, 0, 6, 14),
  (1, 0, 7, 9),
  (1, 0, 7, 10),
  (1, 0, 7, 13),
  (1, 0, 7, 14),
  (1, 0, 9, 10),
  (1, 0, 9, 11),
  (1, 0, 9, 12)
]

def keysAtPart2 : Array (Key) := #[
  (1, 0, 9, 13),
  (1, 0, 9, 14),
  (1, 0, 10, 11),
  (1, 0, 10, 12),
  (1, 0, 10, 13),
  (1, 0, 10, 14),
  (1, 0, 11, 14),
  (1, 0, 12, 14),
  (1, 0, 13, 14),
  (1, 1, 0, 4),
  (1, 1, 0, 5),
  (1, 1, 0, 7),
  (1, 1, 0, 8),
  (1, 1, 0, 9),
  (1, 1, 0, 10),
  (1, 1, 0, 11),
  (1, 1, 0, 12),
  (1, 1, 0, 13),
  (1, 1, 0, 14),
  (1, 1, 4, 5)
]

def keysAtPart3 : Array (Key) := #[
  (1, 1, 4, 8),
  (1, 1, 4, 9),
  (1, 1, 4, 14),
  (1, 1, 5, 7),
  (1, 1, 5, 8),
  (1, 1, 5, 9),
  (1, 1, 5, 10),
  (1, 1, 5, 11),
  (1, 1, 5, 12),
  (1, 1, 5, 13),
  (1, 1, 5, 14),
  (1, 1, 7, 8),
  (1, 1, 7, 9),
  (1, 1, 7, 14),
  (1, 1, 8, 9),
  (1, 1, 8, 10),
  (1, 1, 8, 11),
  (1, 1, 8, 12),
  (1, 1, 8, 13),
  (1, 1, 8, 14)
]

def keysAtPart4 : Array (Key) := #[
  (1, 1, 9, 10),
  (1, 1, 9, 11),
  (1, 1, 9, 12),
  (1, 1, 9, 13),
  (1, 1, 9, 14),
  (1, 1, 10, 14),
  (1, 1, 11, 14),
  (1, 1, 12, 14),
  (1, 1, 13, 14),
  (1, 2, 0, 1),
  (1, 2, 0, 4),
  (1, 2, 0, 7),
  (1, 2, 0, 8),
  (1, 2, 0, 12),
  (1, 2, 0, 13),
  (1, 2, 1, 5),
  (1, 2, 1, 8),
  (1, 2, 1, 9),
  (1, 2, 1, 10),
  (1, 2, 1, 14)
]

def keysAtPart5 : Array (Key) := #[
  (1, 2, 4, 5),
  (1, 2, 4, 7),
  (1, 2, 4, 8),
  (1, 2, 4, 9),
  (1, 2, 4, 10),
  (1, 2, 4, 14),
  (1, 2, 5, 7),
  (1, 2, 5, 8),
  (1, 2, 5, 10),
  (1, 2, 5, 12),
  (1, 2, 5, 13),
  (1, 2, 7, 8),
  (1, 2, 7, 9),
  (1, 2, 7, 10),
  (1, 2, 7, 12),
  (1, 2, 7, 14),
  (1, 2, 8, 9),
  (1, 2, 8, 10),
  (1, 2, 8, 12),
  (1, 2, 8, 13)
]

def keysAtPart6 : Array (Key) := #[
  (1, 2, 8, 14),
  (1, 2, 9, 12),
  (1, 2, 9, 13),
  (1, 2, 10, 12),
  (1, 2, 10, 13),
  (1, 2, 10, 14),
  (1, 2, 12, 14),
  (1, 2, 13, 14),
  (1, 4, 0, 1),
  (1, 4, 0, 3),
  (1, 4, 0, 7),
  (1, 4, 0, 8),
  (1, 4, 0, 10),
  (1, 4, 1, 3),
  (1, 4, 1, 7),
  (1, 4, 1, 8),
  (1, 4, 1, 9),
  (1, 4, 1, 10),
  (1, 4, 1, 14),
  (1, 4, 3, 6)
]

def keysAtPart7 : Array (Key) := #[
  (1, 4, 3, 7),
  (1, 4, 3, 8),
  (1, 4, 3, 9),
  (1, 4, 3, 10),
  (1, 4, 3, 14),
  (1, 4, 6, 8),
  (1, 4, 6, 10),
  (1, 4, 6, 14),
  (1, 4, 7, 8),
  (1, 4, 7, 9),
  (1, 4, 7, 10),
  (1, 4, 7, 14),
  (1, 4, 8, 9),
  (1, 4, 8, 10),
  (1, 4, 8, 14),
  (1, 4, 10, 14),
  (1, 7, 1, 2),
  (1, 7, 1, 4),
  (1, 7, 1, 5),
  (1, 7, 1, 8)
]

def keysAtPart8 : Array (Key) := #[
  (1, 7, 1, 9),
  (1, 7, 1, 10),
  (1, 7, 1, 11),
  (1, 7, 1, 12),
  (1, 7, 1, 13),
  (1, 7, 1, 14),
  (1, 7, 2, 5),
  (1, 7, 2, 8),
  (1, 7, 2, 14),
  (1, 7, 4, 5),
  (1, 7, 4, 8),
  (1, 7, 4, 14),
  (1, 7, 5, 8),
  (1, 7, 5, 9),
  (1, 7, 5, 10),
  (1, 7, 5, 11),
  (1, 7, 5, 12),
  (1, 7, 5, 13),
  (1, 7, 8, 9),
  (1, 7, 8, 10)
]

def keysAtPart9 : Array (Key) := #[
  (1, 7, 8, 11),
  (1, 7, 8, 12),
  (1, 7, 8, 13),
  (1, 7, 8, 14),
  (1, 7, 9, 13),
  (1, 7, 9, 14),
  (1, 7, 10, 13),
  (1, 7, 10, 14),
  (1, 7, 11, 14),
  (1, 7, 12, 14),
  (1, 7, 13, 14),
  (1, 8, 2, 3),
  (1, 8, 2, 5),
  (1, 8, 2, 6),
  (1, 8, 2, 10),
  (1, 8, 2, 14),
  (1, 8, 3, 4),
  (1, 8, 3, 6),
  (1, 8, 3, 7),
  (1, 8, 3, 10)
]

def keysAtPart10 : Array (Key) := #[
  (1, 8, 3, 11),
  (1, 8, 3, 12),
  (1, 8, 3, 13),
  (1, 8, 4, 5),
  (1, 8, 4, 6),
  (1, 8, 4, 10),
  (1, 8, 4, 14),
  (1, 8, 5, 6),
  (1, 8, 5, 7),
  (1, 8, 5, 10),
  (1, 8, 5, 11),
  (1, 8, 5, 12),
  (1, 8, 5, 13),
  (1, 8, 6, 7),
  (1, 8, 6, 10),
  (1, 8, 6, 11),
  (1, 8, 6, 12),
  (1, 8, 6, 13),
  (1, 8, 6, 14),
  (1, 8, 7, 10)
]

def keysAtPart11 : Array (Key) := #[
  (1, 8, 7, 14),
  (1, 8, 10, 11),
  (1, 8, 10, 12),
  (1, 8, 10, 13),
  (1, 8, 10, 14),
  (1, 8, 11, 14),
  (1, 8, 12, 14),
  (1, 8, 13, 14),
  (1, 9, 0, 1),
  (1, 9, 0, 4),
  (1, 9, 0, 6),
  (1, 9, 0, 7),
  (1, 9, 0, 11),
  (1, 9, 0, 12),
  (1, 9, 0, 13),
  (1, 9, 1, 3),
  (1, 9, 1, 5),
  (1, 9, 1, 8),
  (1, 9, 1, 14),
  (1, 9, 3, 4)
]

def keysAtPart12 : Array (Key) := #[
  (1, 9, 3, 6),
  (1, 9, 3, 7),
  (1, 9, 3, 11),
  (1, 9, 3, 12),
  (1, 9, 3, 13),
  (1, 9, 4, 5),
  (1, 9, 4, 8),
  (1, 9, 4, 14),
  (1, 9, 5, 6),
  (1, 9, 5, 7),
  (1, 9, 5, 11),
  (1, 9, 5, 12),
  (1, 9, 5, 13),
  (1, 9, 6, 8),
  (1, 9, 6, 14),
  (1, 9, 7, 8),
  (1, 9, 7, 14),
  (1, 9, 8, 11),
  (1, 9, 8, 12),
  (1, 9, 8, 13)
]

def keysAtPart13 : Array (Key) := #[
  (1, 9, 11, 14),
  (1, 9, 12, 14),
  (1, 9, 13, 14),
  (1, 10, 0, 11),
  (1, 10, 3, 4),
  (1, 10, 3, 6),
  (1, 10, 3, 7),
  (1, 10, 3, 11),
  (1, 10, 3, 12),
  (1, 10, 3, 13),
  (1, 10, 4, 5),
  (1, 10, 4, 6),
  (1, 10, 4, 7),
  (1, 10, 4, 8),
  (1, 10, 4, 9),
  (1, 10, 4, 11),
  (1, 10, 4, 12),
  (1, 10, 4, 13),
  (1, 10, 4, 14),
  (1, 10, 5, 6)
]

def keysAtPart14 : Array (Key) := #[
  (1, 10, 5, 7),
  (1, 10, 5, 11),
  (1, 10, 5, 12),
  (1, 10, 5, 13),
  (1, 10, 6, 7),
  (1, 10, 6, 8),
  (1, 10, 6, 9),
  (1, 10, 6, 11),
  (1, 10, 6, 12),
  (1, 10, 6, 13),
  (1, 10, 6, 14),
  (1, 10, 7, 8),
  (1, 10, 7, 9),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 7, 13),
  (1, 10, 7, 14),
  (1, 10, 8, 11),
  (1, 10, 8, 12),
  (1, 10, 8, 13)
]

def keysAtPart15 : Array (Key) := #[
  (1, 10, 9, 11),
  (1, 10, 9, 12),
  (1, 10, 9, 13),
  (1, 10, 11, 12),
  (1, 10, 11, 13),
  (1, 10, 11, 14),
  (1, 10, 12, 13),
  (1, 10, 12, 14),
  (1, 10, 13, 14),
  (1, 11, 0, 1),
  (1, 11, 0, 4),
  (1, 11, 0, 8),
  (1, 11, 0, 13),
  (1, 11, 1, 4),
  (1, 11, 1, 5),
  (1, 11, 1, 8),
  (1, 11, 1, 9),
  (1, 11, 1, 10),
  (1, 11, 1, 14),
  (1, 11, 4, 5)
]

def keysAtPart16 : Array (Key) := #[
  (1, 11, 4, 8),
  (1, 11, 4, 9),
  (1, 11, 4, 10),
  (1, 11, 4, 13),
  (1, 11, 4, 14),
  (1, 11, 5, 8),
  (1, 11, 5, 13),
  (1, 11, 7, 8),
  (1, 11, 7, 10),
  (1, 11, 8, 9),
  (1, 11, 8, 10),
  (1, 11, 8, 13),
  (1, 11, 8, 14),
  (1, 11, 9, 13),
  (1, 11, 10, 13),
  (1, 11, 13, 14),
  (1, 12, 0, 1),
  (1, 12, 0, 7),
  (1, 12, 0, 8),
  (1, 12, 0, 13)
]

def keysAtPart17 : Array (Key) := #[
  (1, 12, 1, 5),
  (1, 12, 1, 7),
  (1, 12, 1, 8),
  (1, 12, 1, 9),
  (1, 12, 1, 10),
  (1, 12, 1, 13),
  (1, 12, 1, 14),
  (1, 12, 5, 7),
  (1, 12, 5, 8),
  (1, 12, 5, 13),
  (1, 12, 7, 9),
  (1, 12, 7, 10),
  (1, 12, 7, 14),
  (1, 12, 8, 9),
  (1, 12, 8, 10),
  (1, 12, 8, 13),
  (1, 12, 8, 14),
  (1, 12, 9, 13),
  (1, 12, 10, 13),
  (1, 12, 13, 14)
]

def keysAtPart18 : Array (Key) := #[
  (1, 13, 0, 1),
  (1, 13, 0, 3),
  (1, 13, 0, 8),
  (1, 13, 0, 14),
  (1, 13, 1, 2),
  (1, 13, 1, 3),
  (1, 13, 1, 6),
  (1, 13, 1, 8),
  (1, 13, 1, 9),
  (1, 13, 1, 10),
  (1, 13, 1, 11),
  (1, 13, 1, 12),
  (1, 13, 1, 14),
  (1, 13, 2, 8),
  (1, 13, 2, 14),
  (1, 13, 3, 6),
  (1, 13, 3, 8),
  (1, 13, 3, 9),
  (1, 13, 3, 10),
  (1, 13, 3, 14)
]

def keysAtPart19 : Array (Key) := #[
  (1, 13, 6, 8),
  (1, 13, 6, 14),
  (1, 13, 8, 9),
  (1, 13, 8, 10),
  (1, 13, 8, 11),
  (1, 13, 8, 14),
  (1, 13, 9, 14),
  (1, 13, 10, 14),
  (1, 14, 1, 2),
  (1, 14, 1, 4),
  (1, 14, 1, 6),
  (1, 14, 1, 8),
  (1, 14, 1, 9),
  (1, 14, 1, 10),
  (1, 14, 1, 11),
  (1, 14, 1, 12),
  (1, 14, 1, 13),
  (1, 14, 2, 3),
  (1, 14, 2, 4),
  (1, 14, 2, 5)
]

def keysAtPart20 : Array (Key) := #[
  (1, 14, 2, 6),
  (1, 14, 2, 8),
  (1, 14, 2, 9),
  (1, 14, 2, 10),
  (1, 14, 2, 11),
  (1, 14, 2, 12),
  (1, 14, 2, 13),
  (1, 14, 3, 4),
  (1, 14, 3, 6),
  (1, 14, 3, 8),
  (1, 14, 3, 9),
  (1, 14, 3, 10),
  (1, 14, 3, 11),
  (1, 14, 3, 12),
  (1, 14, 3, 13),
  (1, 14, 4, 5),
  (1, 14, 4, 8),
  (1, 14, 4, 9),
  (1, 14, 4, 10),
  (1, 14, 5, 6)
]

def keysAtPart21 : Array (Key) := #[
  (1, 14, 5, 8),
  (1, 14, 5, 9),
  (1, 14, 5, 10),
  (1, 14, 5, 11),
  (1, 14, 5, 12),
  (1, 14, 5, 13),
  (1, 14, 6, 8),
  (1, 14, 6, 9),
  (1, 14, 6, 10),
  (1, 14, 6, 11),
  (1, 14, 6, 12),
  (1, 14, 8, 9),
  (1, 14, 8, 10),
  (1, 14, 8, 11),
  (1, 14, 8, 12),
  (1, 14, 8, 13),
  (1, 14, 9, 10),
  (1, 14, 9, 11),
  (1, 14, 9, 12),
  (1, 14, 9, 13)
]

def keysAtPart22 : Array (Key) := #[
  (1, 14, 10, 11),
  (1, 14, 10, 12),
  (1, 14, 10, 13),
  (1, 14, 11, 13),
  (1, 14, 12, 13),
  (2, 16426, 0, 0),
  (2, 18217, 0, 0),
  (2, 17193, 0, 0),
  (2, 16681, 0, 0),
  (2, 14492, 0, 0),
  (2, 17197, 0, 0),
  (2, 30781, 0, 0),
  (2, 30909, 0, 0),
  (2, 16318, 0, 0),
  (2, 168, 0, 0),
  (2, 14524, 0, 0),
  (2, 22329, 0, 0),
  (2, 20265, 0, 0),
  (2, 31517, 0, 0),
  (2, 170, 0, 0)
]

def keysAtPart23 : Array (Key) := #[
  (2, 18345, 0, 0),
  (2, 14494, 0, 0),
  (2, 22590, 0, 0),
  (2, 17450, 0, 0),
  (2, 16028, 0, 0),
  (2, 26425, 0, 0),
  (2, 26553, 0, 0),
  (2, 32317, 0, 0),
  (2, 30908, 0, 0),
  (2, 31165, 0, 0),
  (2, 14364, 0, 0),
  (2, 18233, 0, 0),
  (2, 8218, 0, 0),
  (2, 19757, 0, 0),
  (2, 426, 0, 0),
  (2, 6172, 0, 0),
  (2, 31676, 0, 0),
  (2, 16425, 0, 0),
  (2, 9386, 0, 0),
  (2, 26537, 0, 0)
]

def keysAtPart24 : Array (Key) := #[
  (2, 6941, 0, 0),
  (2, 16284, 0, 0),
  (2, 32446, 0, 0),
  (2, 16554, 0, 0),
  (2, 24760, 0, 0),
  (2, 941, 0, 0),
  (2, 14490, 0, 0),
  (2, 22586, 0, 0),
  (2, 30780, 0, 0),
  (2, 22313, 0, 0),
  (2, 12314, 0, 0),
  (2, 24377, 0, 0),
  (2, 26409, 0, 0),
  (2, 7964, 0, 0),
  (2, 25770, 0, 0),
  (2, 15386, 0, 0),
  (2, 16430, 0, 0),
  (2, 17198, 0, 0),
  (2, 30904, 0, 0),
  (2, 17706, 0, 0)
]

def keysAtPart25 : Array (Key) := #[
  (2, 17962, 0, 0),
  (2, 17709, 0, 0),
  (2, 16280, 0, 0),
  (2, 12698, 0, 0),
  (2, 8602, 0, 0),
  (2, 14746, 0, 0),
  (2, 32441, 0, 0),
  (2, 17977, 0, 0),
  (2, 30393, 0, 0),
  (2, 18990, 0, 0),
  (2, 30910, 0, 0),
  (2, 23325, 0, 0),
  (2, 16942, 0, 0),
  (2, 8618, 0, 0),
  (2, 6430, 0, 0),
  (2, 14750, 0, 0),
  (2, 12570, 0, 0),
  (2, 14622, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 260 then (if i < 120 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)))) else (if i < 180 then (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))) else (if i < 220 then (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0)) else (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0))))) else (if i < 380 then (if i < 320 then (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else keysAtPart15[i-300]?.getD (3,0,0,0))) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else keysAtPart18[i-360]?.getD (3,0,0,0)))) else (if i < 440 then (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else keysAtPart21[i-420]?.getD (3,0,0,0))) else (if i < 480 then (if i < 460 then keysAtPart22[i-440]?.getD (3,0,0,0) else keysAtPart23[i-460]?.getD (3,0,0,0)) else (if i < 500 then keysAtPart24[i-480]?.getD (3,0,0,0) else keysAtPart25[i-500]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(264, 309), (265, 313), (266, 315), (267, 323), (268, 325), (269, 327), (446, 0)],
  [(56, 31), (68, 41), (77, 47), (82, 49), (87, 59), (450, 0)],
  [(519, 55), (129, 121), (133, 123), (139, 133), (140, 135), (141, 137), (142, 139), (143, 141), (144, 149), (475, 0)],
  [(367, 393), (376, 397), (385, 419), (483, 0)],
  [(415, 429), (424, 445), (425, 447), (445, 0)],
  [(407, 429), (413, 445), (414, 447), (445, 0)],
  [(519, 55), (485, 30), (476, 58), (58, 0)],
  [(519, 55), (524, 40), (50, 31), (70, 59), (458, 0)],
  [(51, 31), (63, 41), (71, 47), (72, 49), (73, 59), (450, 0)],
  [(519, 55), (526, 45), (455, 238), (168, 215), (171, 219), (189, 235), (190, 237), (483, 0)],
  [(519, 55), (526, 45), (159, 213), (172, 221), (183, 239), (481, 0)],
  [(519, 55), (526, 45), (528, 227), (481, 220), (455, 228), (173, 0)],
  [(399, 425), (419, 433), (420, 437), (421, 439), (422, 441), (423, 443), (522, 0)],
  [(397, 425), (408, 433), (409, 437), (410, 439), (411, 441), (412, 443), (523, 0)],
  [(526, 45), (530, 431), (531, 427), (363, 391), (374, 395), (386, 409), (524, 0)],
  [(519, 55), (526, 45), (530, 431), (531, 427), (532, 419), (468, 58), (527, 392), (58, 31), (360, 391), (364, 395), (368, 409), (485, 0)],
  [(519, 55), (361, 391), (365, 393), (375, 403), (376, 407), (377, 409), (378, 411), (379, 419), (470, 0)],
  [(388, 425), (389, 429), (390, 433), (391, 437), (392, 439), (393, 441), (394, 443), (395, 445), (396, 447), (445, 0)],
  [(518, 307), (456, 312), (271, 309), (279, 311), (288, 325), (290, 329), (510, 0)],
  [(472, 362), (340, 371), (341, 375), (346, 389), (484, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(95, 63), (100, 69), (108, 81), (109, 85), (110, 87), (495, 0)],
  [(272, 309), (284, 313), (293, 323), (294, 325), (295, 327), (460, 0)],
  [(99, 63), (105, 69), (125, 81), (126, 85), (127, 87), (495, 0)],
  [(94, 61), (119, 77), (122, 79), (457, 0)],
  [(538, 71), (540, 89), (541, 87), (495, 62), (89, 61), (96, 77), (97, 79), (457, 0)],
  [(519, 55), (535, 423), (488, 440), (418, 429), (440, 443), (441, 445), (442, 447), (463, 0)],
  [(238, 273), (247, 279), (254, 283), (256, 285), (260, 293), (261, 295), (262, 297), (447, 0)],
  [(544, 299), (234, 271), (244, 277), (252, 281), (259, 287), (450, 48), (205, 249), (214, 253), (219, 255), (221, 263), (222, 265), (223, 267), (80, 51), (501, 0)],
  [(228, 273), (229, 279), (230, 283), (231, 285), (232, 293), (233, 295), (234, 297), (447, 0)],
  [(544, 299), (546, 271), (242, 277), (250, 281), (257, 287), (205, 249), (214, 253), (219, 255), (221, 263), (222, 265), (223, 267), (450, 48), (501, 50), (80, 0)],
  [(235, 273), (239, 279), (240, 283), (241, 285), (242, 293), (243, 295), (244, 297), (447, 0)],
  [(544, 299), (546, 271), (548, 277), (450, 48), (501, 50), (80, 0)],
  [(519, 55), (526, 45), (161, 213), (174, 221), (179, 227), (187, 239), (464, 0)],
  [(90, 61), (100, 71), (102, 77), (103, 79), (104, 81), (105, 89), (457, 0)],
  [(551, 69), (538, 71), (540, 89), (542, 84), (93, 61), (118, 77), (121, 79), (457, 0)],
  [(518, 307), (461, 322), (287, 313), (551, 69), (552, 80), (98, 63), (113, 75), (123, 85), (124, 87), (486, 0)],
  [(519, 55), (132, 121), (137, 123), (146, 133), (150, 135), (155, 149), (493, 0)],
  [(128, 121), (133, 127), (134, 135), (135, 137), (136, 139), (137, 141), (138, 149), (479, 0)],
  [(277, 309), (289, 313), (295, 315), (304, 323), (306, 325), (555, 123), (478, 134), (130, 121), (148, 137), (149, 139), (151, 149), (492, 0)],
  [(316, 333), (321, 339), (333, 357), (490, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(310, 331), (319, 341), (320, 347), (321, 349), (322, 351), (324, 359), (489, 0)],
  [(309, 333), (310, 339), (312, 357), (490, 0)],
  [(275, 309), (293, 315), (303, 325), (304, 327), (553, 0)],
  [(312, 331), (323, 339), (326, 341), (331, 347), (333, 349), (334, 351), (335, 359), (536, 0)],
  [(561, 357), (557, 349), (559, 331), (490, 332), (314, 341), (315, 347), (317, 351), (318, 359), (536, 0)],
  [(310, 331), (319, 341), (320, 347), (321, 349), (322, 351), (324, 359), (553, 324), (560, 323), (288, 313), (489, 0)],
  [(339, 361), (349, 371), (355, 377), (357, 379), (358, 381), (359, 389), (471, 0)],
  [(519, 55), (526, 45), (49, 39), (50, 41), (52, 47), (53, 49), (54, 51), (55, 53), (57, 57), (58, 59), (520, 127), (554, 141), (528, 227), (534, 397), (550, 231), (476, 212), (156, 215), (157, 219), (158, 221), (160, 229), (162, 233), (163, 235), (164, 237), (165, 239), (521, 407), (459, 392), (556, 327), (360, 391), (364, 395), (366, 403), (368, 409), (369, 411), (370, 413), (371, 415), (372, 419), (539, 315), (560, 323), (562, 338), (563, 308), (271, 313), (276, 325), (564, 387), (472, 362), (336, 361), (340, 371), (342, 377), (343, 379), (344, 381), (346, 389), (465, 0)],
  [(565, 31), (69, 41), (78, 47), (83, 49), (88, 59), (450, 0)],
  [(336, 361), (340, 371), (341, 375), (342, 377), (343, 379), (344, 381), (345, 387), (346, 389), (466, 0)],
  [(565, 31), (67, 41), (76, 47), (81, 49), (86, 59), (450, 0)],
  [(565, 31), (59, 41), (60, 47), (61, 49), (62, 59), (450, 0)],
  [(565, 31), (566, 57), (568, 53), (569, 39), (450, 58), (520, 127), (534, 397), (85, 51), (528, 227), (550, 231), (554, 141), (529, 212), (156, 215), (157, 219), (158, 221), (160, 229), (162, 233), (163, 235), (164, 237), (556, 327), (459, 392), (521, 407), (360, 391), (364, 395), (366, 403), (368, 409), (369, 411), (370, 413), (371, 415), (372, 419), (539, 315), (560, 323), (562, 338), (563, 308), (271, 313), (276, 325), (564, 387), (567, 363), (472, 0)],
  [(518, 307), (194, 245), (199, 247), (209, 251), (221, 263), (224, 269), (509, 0)],
  [(518, 307), (4, 5), (10, 7), (22, 11), (37, 19), (45, 29), (497, 0)],
  [(0, 5), (6, 9), (7, 13), (8, 15), (9, 19), (10, 21), (11, 23), (12, 25), (13, 27), (477, 0)],
  [(5, 5), (18, 9), (32, 13), (36, 15), (41, 19), (45, 21), (46, 23), (47, 25), (48, 27), (477, 0)],
  [(270, 309), (279, 313), (280, 315), (281, 323), (282, 325), (283, 327), (446, 0)],
  [(273, 309), (285, 313), (291, 315), (297, 323), (298, 325), (299, 327), (446, 0)],
  [(274, 309), (286, 313), (292, 315), (300, 323), (301, 325), (302, 327), (446, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(403, 425), (418, 429), (428, 433), (432, 437), (436, 439), (440, 443), (441, 445), (442, 447), (463, 0)],
  [(278, 309), (290, 313), (296, 315), (305, 323), (307, 325), (308, 327), (446, 0)],
  [(195, 245), (206, 249), (218, 253), (220, 255), (224, 261), (225, 263), (226, 265), (227, 267), (448, 0)],
  [(191, 245), (196, 249), (197, 253), (198, 255), (199, 261), (200, 263), (201, 265), (202, 267), (448, 0)],
  [(192, 245), (203, 249), (207, 253), (208, 255), (209, 261), (210, 263), (211, 265), (212, 267), (448, 0)],
  [(1, 5), (14, 9), (19, 13), (20, 15), (21, 19), (22, 21), (23, 23), (24, 25), (25, 27), (477, 0)],
  [(566, 57), (568, 53), (569, 39), (543, 58), (79, 47), (84, 49), (570, 0)],
  [(519, 55), (526, 45), (566, 57), (568, 53), (569, 39), (159, 213), (172, 221), (183, 239), (584, 40), (64, 47), (65, 49), (66, 51), (481, 0)],
  [(519, 55), (526, 45), (566, 57), (568, 53), (569, 39), (464, 220), (534, 397), (550, 231), (166, 215), (169, 219), (176, 235), (177, 237), (454, 0)],
  [(519, 55), (526, 45), (566, 57), (568, 53), (569, 39), (162, 213), (175, 221), (180, 227), (188, 239), (464, 0)],
  [(519, 55), (526, 45), (566, 57), (568, 53), (569, 39), (587, 233), (464, 220), (586, 228), (173, 0)],
  [(566, 57), (568, 53), (569, 39), (587, 233), (588, 212), (520, 127), (534, 397), (550, 231), (156, 215), (157, 219), (158, 221), (160, 229), (163, 235), (164, 237), (556, 327), (459, 392), (521, 407), (360, 391), (364, 395), (366, 403), (368, 409), (369, 411), (370, 413), (371, 415), (372, 419), (539, 315), (560, 323), (562, 338), (563, 308), (271, 313), (276, 325), (564, 387), (567, 363), (472, 0)],
  [(360, 391), (364, 395), (366, 403), (367, 407), (368, 409), (369, 411), (370, 413), (371, 415), (372, 419), (537, 0)],
  [(526, 45), (530, 431), (531, 427), (566, 57), (568, 53), (569, 39), (521, 407), (534, 397), (483, 418), (363, 391), (374, 395), (381, 403), (386, 409), (387, 411), (525, 0)],
  [(271, 313), (272, 315), (275, 323), (276, 325), (277, 327), (564, 0)],
  [(518, 307), (566, 57), (568, 53), (569, 39), (575, 311), (578, 441), (579, 329), (534, 397), (462, 324), (539, 315), (288, 313), (562, 338), (558, 0)],
  [(566, 57), (568, 53), (569, 39), (578, 441), (585, 227), (538, 71), (540, 89), (534, 397), (593, 322), (539, 315), (287, 313), (303, 325), (551, 69), (552, 80), (98, 63), (123, 85), (487, 0)],
  [(518, 307), (566, 57), (568, 53), (569, 39), (575, 311), (578, 441), (579, 329), (64, 47), (65, 49), (66, 51), (585, 227), (550, 231), (554, 141), (587, 233), (589, 238), (165, 213), (168, 215), (171, 219), (185, 229), (189, 235), (190, 237), (521, 407), (591, 392), (360, 391), (364, 395), (366, 403), (368, 409), (369, 411), (370, 413), (372, 419), (590, 386), (592, 309), (594, 326), (304, 323), (306, 325), (462, 0)],
  [(519, 55), (535, 423), (566, 57), (568, 53), (569, 39), (578, 441), (404, 425), (429, 433), (433, 437), (437, 439), (443, 447), (534, 397), (585, 227), (595, 41), (488, 58), (584, 238), (79, 47), (84, 49), (165, 213), (168, 215), (171, 219), (185, 229), (187, 231), (188, 233), (189, 235), (190, 237), (533, 406), (521, 0)],
  [(566, 57), (568, 53), (569, 39), (168, 215), (171, 219), (183, 227), (185, 229), (187, 231), (188, 233), (189, 235), (190, 237), (534, 397), (483, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(519, 55), (526, 45), (566, 57), (568, 53), (569, 39), (164, 213), (177, 221), (182, 227), (184, 229), (186, 231), (190, 239), (449, 0)],
  [(519, 55), (565, 31), (566, 57), (568, 53), (569, 39), (64, 47), (65, 49), (70, 59), (458, 0)],
  [(566, 57), (568, 53), (569, 39), (598, 237), (367, 393), (376, 397), (380, 403), (383, 411), (385, 419), (599, 41), (597, 239), (527, 212), (156, 215), (157, 219), (163, 235), (459, 0)],
  [(519, 55), (565, 31), (566, 57), (568, 53), (569, 39), (573, 7), (583, 11), (570, 46), (520, 127), (75, 51), (79, 59), (513, 26), (467, 12), (31, 0)],
  [(519, 55), (526, 45), (565, 31), (566, 57), (568, 53), (569, 39), (570, 46), (75, 51), (79, 59), (589, 140), (137, 123), (150, 135), (153, 137), (601, 14), (26, 13), (33, 19), (34, 21), (452, 0)],
  [(519, 55), (526, 45), (565, 31), (566, 57), (568, 53), (569, 39), (26, 13), (33, 19), (34, 21), (452, 0)],
  [(519, 55), (565, 31), (566, 57), (568, 53), (569, 39), (31, 13), (35, 15), (40, 19), (44, 21), (451, 0)],
  [(573, 7), (583, 11), (137, 123), (143, 127), (150, 135), (153, 137), (513, 0)],
  [(271, 313), (275, 323), (276, 325), (592, 387), (567, 363), (472, 0)],
  [(566, 57), (568, 53), (569, 39), (560, 323), (534, 397), (539, 315), (562, 338), (563, 0)],
  [(573, 7), (583, 11), (137, 123), (143, 127), (150, 135), (153, 137), (602, 48), (84, 59), (603, 15), (604, 27), (513, 0)],
  [(519, 55), (566, 57), (568, 53), (569, 39), (598, 237), (156, 215), (157, 219), (158, 221), (159, 227), (160, 229), (161, 231), (162, 233), (163, 235), (165, 239), (520, 127), (534, 397), (600, 407), (459, 392), (360, 391), (364, 395), (366, 403), (368, 409), (369, 411), (370, 413), (371, 415), (372, 419), (539, 315), (560, 323), (606, 309), (607, 326), (289, 313), (306, 325), (556, 140), (555, 123), (132, 121), (146, 133), (150, 135), (155, 149), (608, 40), (64, 47), (65, 49), (66, 51), (493, 0)],
  [(566, 57), (568, 53), (569, 39), (609, 213), (64, 47), (65, 49), (66, 51), (528, 227), (588, 0)],
  [(519, 55), (565, 31), (566, 57), (568, 53), (569, 39), (573, 7), (583, 11), (610, 41), (570, 46), (75, 51), (79, 59), (603, 15), (604, 27), (467, 12), (2, 5), (15, 9), (27, 19), (28, 21), (29, 23), (30, 25), (453, 0)],
  [(573, 7), (583, 11), (2, 5), (15, 9), (26, 15), (27, 19), (28, 21), (29, 23), (30, 25), (31, 27), (453, 0)],
  [(519, 55), (526, 45), (566, 57), (568, 53), (569, 39), (573, 7), (583, 11), (609, 213), (555, 123), (610, 41), (611, 48), (520, 127), (455, 226), (84, 59), (170, 219), (180, 233), (181, 235), (603, 15), (604, 27), (513, 134), (605, 141), (130, 121), (149, 139), (151, 149), (492, 0)],
  [(518, 307), (573, 7), (576, 317), (289, 313), (304, 323), (306, 325), (613, 136), (131, 121), (145, 133), (148, 135), (152, 139), (153, 141), (154, 149), (514, 0)],
  [(309, 331), (313, 339), (314, 341), (315, 347), (316, 349), (317, 351), (318, 359), (456, 0)],
  [(518, 307), (566, 57), (568, 53), (569, 39), (573, 7), (576, 317), (557, 349), (559, 331), (534, 397), (517, 324), (539, 315), (288, 313), (558, 339), (615, 333), (490, 356), (326, 341), (331, 347), (334, 351), (335, 359), (456, 0)],
  [(519, 55), (526, 45), (566, 57), (568, 53), (569, 39), (573, 7), (583, 11), (598, 237), (609, 213), (610, 41), (611, 48), (534, 397), (455, 226), (84, 59), (170, 219), (172, 221), (180, 233), (181, 235), (603, 15), (604, 27), (474, 392), (360, 391), (364, 395), (366, 403), (368, 409), (369, 411), (370, 413), (372, 419), (539, 315), (614, 327), (616, 322), (287, 313), (303, 325), (551, 69), (552, 80), (98, 63), (113, 75), (117, 77), (123, 85), (124, 87), (505, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(573, 7), (609, 213), (98, 63), (108, 71), (113, 75), (117, 77), (123, 85), (124, 87), (125, 89), (610, 41), (611, 48), (498, 226), (84, 59), (172, 221), (603, 15), (604, 27), (505, 0)],
  [(91, 61), (101, 69), (106, 71), (111, 77), (112, 79), (113, 81), (114, 85), (115, 89), (491, 0)],
  [(94, 61), (110, 71), (119, 77), (122, 79), (124, 81), (127, 89), (457, 0)],
  [(519, 55), (526, 45), (566, 57), (568, 53), (569, 39), (573, 7), (575, 311), (579, 329), (609, 213), (610, 41), (611, 48), (618, 81), (455, 226), (84, 59), (172, 221), (603, 15), (604, 27), (502, 78), (505, 62), (97, 0)],
  [(576, 317), (612, 13), (618, 81), (621, 76), (92, 61), (107, 71), (116, 79), (120, 89), (506, 0)],
  [(263, 301), (287, 313), (293, 315), (303, 325), (304, 327), (551, 69), (619, 75), (620, 87), (618, 81), (622, 84), (93, 61), (109, 71), (118, 77), (121, 79), (126, 89), (457, 0)],
  [(519, 55), (526, 45), (566, 57), (568, 53), (569, 39), (573, 7), (609, 213), (328, 345), (330, 347), (334, 357), (610, 41), (611, 48), (455, 226), (84, 59), (172, 221), (180, 233), (603, 15), (604, 27), (503, 0)],
  [(312, 331), (323, 339), (326, 341), (331, 347), (333, 349), (334, 351), (335, 359), (456, 0)],
  [(573, 7), (576, 317), (610, 41), (611, 48), (612, 13), (614, 327), (617, 406), (623, 323), (84, 59), (362, 391), (373, 395), (380, 403), (382, 409), (383, 411), (384, 413), (385, 419), (558, 339), (615, 333), (625, 357), (604, 27), (624, 351), (516, 346), (311, 331), (325, 341), (327, 345), (329, 349), (332, 359), (508, 0)],
  [(518, 307), (573, 7), (576, 317), (272, 309), (293, 323), (294, 325), (295, 327), (517, 0)],
  [(518, 307), (519, 55), (526, 45), (566, 57), (568, 53), (569, 39), (573, 7), (576, 317), (609, 213), (610, 41), (611, 48), (617, 406), (623, 323), (455, 226), (84, 59), (362, 391), (380, 403), (382, 409), (383, 411), (385, 419), (172, 221), (603, 15), (604, 27), (627, 315), (614, 327), (626, 312), (515, 324), (288, 0)],
  [(576, 317), (338, 361), (348, 371), (353, 379), (354, 381), (356, 389), (507, 0)],
  [(519, 55), (526, 45), (566, 57), (568, 53), (569, 39), (573, 7), (609, 213), (3, 5), (16, 9), (27, 13), (33, 15), (38, 23), (39, 25), (40, 27), (610, 41), (628, 308), (455, 226), (271, 313), (272, 315), (275, 323), (276, 325), (277, 327), (592, 387), (172, 221), (180, 233), (181, 235), (567, 363), (629, 377), (504, 374), (337, 361), (347, 371), (350, 379), (351, 381), (352, 389), (465, 0)],
  [(519, 55), (526, 45), (565, 31), (566, 57), (568, 53), (569, 39), (573, 7), (609, 213), (610, 41), (611, 48), (612, 13), (630, 19), (455, 226), (84, 59), (172, 221), (180, 233), (181, 235), (452, 20), (603, 15), (604, 27), (4, 5), (17, 9), (42, 23), (43, 25), (628, 308), (271, 313), (272, 315), (275, 323), (276, 325), (277, 327), (592, 387), (567, 363), (629, 377), (504, 374), (337, 361), (347, 371), (350, 379), (351, 381), (352, 389), (465, 0)],
  [(519, 55), (565, 31), (568, 53), (569, 39), (135, 123), (145, 133), (148, 135), (153, 141), (154, 149), (480, 0)],
  [(518, 307), (575, 311), (577, 319), (578, 441), (579, 329), (580, 269), (581, 247), (582, 251), (596, 443), (571, 261), (496, 438), (500, 424), (402, 0)],
  [(519, 55), (526, 45), (530, 431), (531, 427), (565, 31), (566, 57), (568, 53), (569, 39), (609, 213), (405, 425), (430, 433), (434, 437), (438, 439), (444, 447), (631, 238), (534, 397), (585, 227), (595, 41), (188, 233), (597, 418), (468, 58), (600, 407), (363, 391), (374, 395), (386, 409), (79, 47), (84, 49), (485, 0)],
  [(518, 307), (575, 311), (578, 441), (579, 329), (596, 443), (398, 429), (400, 433), (401, 437), (402, 439), (405, 445), (406, 447), (496, 0)],
  [(519, 55), (526, 45), (566, 57), (568, 53), (569, 39), (609, 213), (600, 407), (534, 397), (468, 58), (79, 47), (84, 49), (533, 0)],
  [(519, 55), (565, 31), (568, 53), (569, 39), (168, 215), (171, 219), (183, 227), (185, 229), (188, 233), (189, 235), (511, 132), (520, 127), (147, 149), (494, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(568, 53), (569, 39), (555, 123), (632, 137), (520, 127), (637, 134), (130, 121), (149, 139), (151, 149), (492, 0)],
  [(566, 57), (568, 53), (569, 39), (183, 227), (188, 233), (534, 397), (600, 407), (539, 315), (638, 324), (306, 327), (558, 339), (562, 0)],
  [(518, 307), (566, 57), (568, 53), (569, 39), (575, 311), (579, 329), (598, 237), (609, 213), (635, 425), (631, 238), (534, 397), (171, 219), (183, 227), (188, 233), (189, 235), (600, 407), (636, 40), (64, 47), (65, 49), (66, 51), (70, 59), (591, 392), (554, 141), (360, 391), (364, 395), (366, 403), (368, 409), (369, 411), (370, 413), (371, 415), (372, 419), (539, 315), (606, 309), (639, 312), (288, 325), (289, 327), (510, 0)],
  [(640, 438), (417, 429), (427, 433), (439, 447), (633, 0)],
  [(573, 7), (574, 29), (575, 311), (576, 317), (577, 319), (578, 441), (579, 329), (583, 11), (596, 443), (635, 425), (641, 436), (416, 429), (426, 433), (431, 439), (435, 447), (499, 20), (572, 0)],
  [(642, 444), (434, 437), (438, 439), (640, 0)],
  [(609, 213), (360, 391), (364, 395), (365, 397), (366, 403), (367, 407), (368, 409), (369, 411), (370, 413), (371, 415), (372, 419), (631, 238), (643, 322), (538, 71), (539, 315), (540, 89), (606, 309), (183, 227), (287, 313), (303, 325), (304, 327), (551, 69), (552, 80), (619, 75), (620, 87), (123, 85), (498, 0)],
  [(518, 307), (526, 45), (530, 431), (531, 427), (565, 31), (566, 57), (568, 53), (569, 39), (575, 311), (578, 441), (579, 329), (596, 443), (599, 41), (534, 397), (485, 424), (398, 429), (400, 433), (406, 447), (496, 0)],
  [(518, 307), (575, 311), (577, 319), (578, 441), (579, 329), (580, 269), (581, 247), (582, 251), (596, 443), (645, 438), (402, 425), (417, 429), (427, 433), (439, 447), (500, 260), (512, 244), (194, 0)],
  [(519, 55), (526, 45), (566, 57), (568, 53), (569, 39), (573, 7), (574, 29), (575, 311), (576, 317), (577, 319), (578, 441), (579, 329), (583, 11), (596, 443), (609, 213), (631, 238), (644, 393), (183, 227), (188, 233), (597, 418), (634, 445), (600, 407), (363, 391), (374, 395), (381, 403), (386, 409), (387, 411), (599, 41), (468, 58), (79, 47), (84, 49), (646, 436), (401, 425), (416, 429), (426, 433), (431, 439), (435, 447), (499, 20), (572, 0)],
  [(519, 55), (526, 45), (566, 57), (568, 53), (569, 39), (609, 213), (647, 214), (166, 221), (167, 227), (168, 239), (449, 0)],
  [(519, 55), (526, 45), (565, 31), (566, 57), (568, 53), (569, 39), (580, 269), (581, 247), (582, 251), (469, 252), (193, 245), (204, 249), (213, 255), (215, 263), (216, 265), (217, 267), (482, 0)],
  [(565, 31), (236, 281), (237, 287), (549, 0)],
  [(237, 273), (246, 279), (253, 283), (255, 285), (257, 293), (258, 295), (259, 297), (447, 0)],
  [(544, 299), (546, 271), (548, 277), (565, 31), (568, 53), (178, 227), (185, 239), (610, 41), (611, 48), (74, 47), (80, 51), (84, 59), (649, 260), (205, 249), (214, 253), (219, 255), (221, 263), (222, 265), (223, 267), (545, 297), (547, 293), (650, 273), (651, 287), (473, 280), (245, 279), (248, 283), (249, 285), (251, 295), (447, 0)],
  [(544, 299), (546, 271), (548, 277), (565, 31), (568, 53), (652, 229), (648, 230), (179, 227), (187, 239), (610, 41), (611, 48), (74, 47), (80, 51), (84, 59), (649, 260), (205, 249), (214, 253), (219, 255), (221, 263), (222, 265), (223, 267), (545, 297), (547, 293), (650, 273), (651, 287), (473, 280), (245, 279), (248, 283), (249, 285), (251, 295), (447, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 578 then (if i < 538 then hintsAtPart0[i-518]?.getD [] else (if i < 558 then hintsAtPart1[i-538]?.getD [] else hintsAtPart2[i-558]?.getD [])) else (if i < 618 then (if i < 598 then hintsAtPart3[i-578]?.getD [] else hintsAtPart4[i-598]?.getD []) else (if i < 638 then hintsAtPart5[i-618]?.getD [] else hintsAtPart6[i-638]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (518+i)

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
theorem allSeedsChunk512 : (List.range' 512 6).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 518) : testSeed i = true := by
  have partition : List.range 518 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 6) := by decide +kernel
  have all : (List.range 518).all testSeed = true := by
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
theorem allRupChunk108 : (List.range' 108 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk120 : (List.range' 120 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk132 : (List.range' 132 4).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 136) : testRup i = true := by
  have partition : List.range 136 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 4) := by decide +kernel
  have all : (List.range 136).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 518 653 allSeeds
  · intro j lo hi
    have check := allRup (j-518) (by omega)
    have e : 518+(j-518) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29922_aux

theorem PEqualNP.Outside.L_lib_29922 :
    let N : List (List ℕ) := [[1, 8], [2, 3], [3, 11], [4, 5], [5, 13], [7, 14], [0, 1], [0, 6], [1, 9], [2, 10], [1, 2], [3, 12], [3, 4], [5, 7], [0, 7]]
    ∀ M : List (List ℕ), M.length = 15 →
      (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 6 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29922_aux.verified M hM
