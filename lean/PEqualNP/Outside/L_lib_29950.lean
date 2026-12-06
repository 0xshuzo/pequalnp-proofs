import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29950_aux
def base : List (List ℕ) := [[7, 8], [2, 9], [10, 11], [4, 5], [5, 12], [6, 13], [0, 1], [1, 2, 8], [1, 2], [2, 3], [3, 4, 11], [3, 4], [5, 6], [0, 6]]
def n : ℕ := 14
def s : ℕ := 0
def t : ℕ := 8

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
  [3, 5],
  [3, 9],
  [3, 11],
  [3, 13],
  [3, 19],
  [3, 21],
  [3, 23],
  [3, 25],
  [5, 7],
  [5, 11],
  [5, 19],
  [5, 21],
  [5, 27],
  [7, 9],
  [7, 13],
  [7, 25],
  [9, 11],
  [9, 19],
  [9, 21],
  [9, 27]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [11, 13],
  [11, 19],
  [11, 21],
  [11, 25],
  [13, 19],
  [13, 21],
  [13, 27],
  [19, 21],
  [19, 23],
  [19, 25],
  [21, 23],
  [21, 25],
  [25, 27],
  [29, 35],
  [29, 37],
  [29, 39],
  [29, 41],
  [29, 45],
  [29, 49],
  [29, 51]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [29, 53],
  [35, 37],
  [35, 39],
  [35, 41],
  [35, 45],
  [35, 49],
  [35, 51],
  [35, 53],
  [37, 39],
  [37, 43],
  [37, 55],
  [39, 41],
  [39, 43],
  [39, 51],
  [39, 53],
  [39, 55],
  [41, 43],
  [41, 55],
  [43, 45],
  [43, 49]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [43, 51],
  [43, 53],
  [45, 55],
  [49, 51],
  [49, 55],
  [51, 55],
  [53, 55],
  [85, 87],
  [85, 89],
  [85, 97],
  [85, 101],
  [85, 103],
  [85, 105],
  [85, 107],
  [85, 109],
  [85, 111],
  [87, 89],
  [87, 99],
  [89, 97],
  [89, 99]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [89, 101],
  [89, 103],
  [89, 105],
  [89, 107],
  [89, 109],
  [89, 111],
  [97, 99],
  [97, 101],
  [97, 107],
  [99, 101],
  [99, 103],
  [99, 105],
  [99, 107],
  [99, 109],
  [99, 111],
  [101, 111],
  [105, 107],
  [105, 111],
  [107, 109],
  [107, 111]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [109, 111],
  [141, 143],
  [141, 145],
  [141, 147],
  [141, 149],
  [141, 157],
  [141, 159],
  [141, 161],
  [141, 165],
  [143, 145],
  [143, 149],
  [143, 155],
  [143, 163],
  [143, 165],
  [145, 147],
  [145, 155],
  [145, 159],
  [145, 161],
  [145, 163],
  [147, 149]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [147, 155],
  [147, 163],
  [147, 165],
  [149, 155],
  [149, 159],
  [149, 161],
  [155, 157],
  [155, 159],
  [155, 161],
  [155, 165],
  [159, 163],
  [159, 165],
  [161, 163],
  [163, 165],
  [175, 179],
  [175, 183],
  [175, 187],
  [175, 195],
  [179, 183],
  [179, 187]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [179, 195],
  [183, 187],
  [183, 195],
  [187, 195],
  [191, 195],
  [253, 261],
  [253, 263],
  [253, 265],
  [253, 267],
  [253, 269],
  [253, 273],
  [253, 275],
  [253, 277],
  [253, 279],
  [261, 267],
  [263, 267],
  [263, 269],
  [263, 273],
  [263, 275],
  [265, 267]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [267, 269],
  [267, 273],
  [267, 275],
  [267, 277],
  [267, 279],
  [269, 279],
  [273, 275],
  [273, 279],
  [275, 279],
  [367, 369],
  [367, 373],
  [367, 385],
  [367, 387],
  [367, 389],
  [369, 379],
  [369, 383],
  [373, 379],
  [373, 383],
  [379, 387],
  [379, 389]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [383, 385],
  [383, 387],
  [383, 389],
  [368, 372, 378, 384, 386, 388],
  [34, 36, 38, 40, 44, 48, 50, 52, 182, 194],
  [260, 262, 268, 272, 274, 276, 278, 366, 378, 382],
  [252, 262, 266, 274, 278],
  [28, 34, 38, 42, 50, 54],
  [28, 34, 38, 42, 48, 54],
  [4, 8, 12, 20, 22, 24, 174, 178, 186, 194],
  [144, 148, 156, 160, 164, 174, 178, 182, 186, 190],
  [140, 144, 148, 154, 162, 164],
  [86, 96, 100, 102, 104, 108, 110, 252, 266, 274],
  [84, 88, 98, 106, 142, 146, 156, 158, 160, 164],
  [2, 4, 8, 12, 18, 22, 24],
  [2, 4, 8, 12, 20, 22, 24],
  [28, 34, 42, 50, 54, 86, 96, 100, 104, 108],
  [88, 100, 106, 140, 142, 146, 154, 158, 160, 164],
  [84, 88, 96, 98, 104, 108, 110],
  [36, 40, 44, 48, 50, 52, 174, 178, 182, 194]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [84, 88, 98, 106, 108, 110],
  [84, 88, 98, 106, 110],
  [2, 4, 8, 12, 18, 20, 24],
  [28, 34, 42, 50, 86, 96, 100, 104, 108, 110],
  [88, 100, 104, 108, 140, 142, 146, 154, 158, 162],
  [178, 182, 186, 194, 260, 264, 268, 272, 274, 276],
  [252, 262, 266, 272, 278],
  [88, 96, 100, 104, 106, 108, 174, 182, 186, 194],
  [2, 18, 252, 260, 262, 264, 272, 274, 276, 278],
  [2, 6, 10, 18, 20, 26, 368, 372, 386, 388],
  [84, 86, 96, 98, 102, 106, 108, 110, 268, 272],
  [262, 266, 274, 278, 268, 272, 276, 366, 378, 382],
  [99, 266, 274, 252],
  [165, 158, 108, 100, 88, 142, 146, 104],
  [158, 156, 108, 100, 88, 142, 146, 98, 106, 84, 104],
  [159],
  [147],
  [266, 252, 108, 86, 100, 102, 104, 96, 110],
  [267, 98, 96, 86, 102, 108, 84, 106, 110],
  [89]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [162, 140, 154, 164, 104, 100, 108],
  [140, 154, 106, 100, 164, 104, 108],
  [182, 186, 160, 164, 144, 148, 174, 156, 96, 100, 104, 108, 106],
  [378, 366, 278, 268, 272, 276, 262, 274, 266],
  [3, 194, 186, 178, 174],
  [379, 18, 2, 20, 26, 6, 10],
  [13, 274, 266, 278, 268, 272, 276, 262],
  [378, 278, 268, 272, 276, 262, 274, 266],
  [11],
  [25, 379],
  [19],
  [9, 379],
  [379, 12, 20, 2],
  [262, 278, 272, 268, 378, 274, 266],
  [85, 96, 252, 108, 100, 104, 274, 266],
  [141, 84, 106, 98],
  [84, 106, 164, 98, 100, 104, 108],
  [85, 100, 108, 252, 104, 274, 266],
  [165, 100, 108, 104],
  [100, 104, 108, 252, 274, 266]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [104, 108, 252, 274, 266],
  [108, 252, 272, 268, 274, 266],
  [252, 274, 268, 272, 266],
  [274, 268, 272, 378, 266],
  [275],
  [272, 252, 266],
  [252, 266],
  [109],
  [106, 84, 98],
  [84, 98],
  [51],
  [29, 194, 182],
  [53],
  [145, 106, 100, 104],
  [155, 106, 186, 174, 96, 100, 104, 182],
  [106, 100, 186, 174, 96, 182, 104],
  [107],
  [253, 186, 182, 178, 194],
  [186, 182, 100, 96, 104],
  [35, 182, 178, 194, 174]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [41],
  [37],
  [38, 194, 34, 182, 54],
  [97],
  [85, 28, 34, 42],
  [39],
  [252, 2],
  [2],
  [183],
  [34, 194],
  [101],
  [187],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 140 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 100 then (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []) else (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []))) else (if i < 200 then (if i < 160 then rowsAtPart7[i-140]?.getD [] else (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD [])) else (if i < 240 then (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD []) else (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD []))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 1, 2),
  (1, 0, 1, 4),
  (1, 0, 1, 5),
  (1, 0, 1, 6),
  (1, 0, 1, 9),
  (1, 0, 1, 10),
  (1, 0, 1, 11),
  (1, 0, 1, 12),
  (1, 0, 2, 3),
  (1, 0, 2, 5),
  (1, 0, 2, 9),
  (1, 0, 2, 10),
  (1, 0, 2, 13),
  (1, 0, 3, 4),
  (1, 0, 3, 6),
  (1, 0, 3, 12),
  (1, 0, 4, 5),
  (1, 0, 4, 9),
  (1, 0, 4, 10),
  (1, 0, 4, 13)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 5, 6),
  (1, 0, 5, 9),
  (1, 0, 5, 10),
  (1, 0, 5, 12),
  (1, 0, 6, 9),
  (1, 0, 6, 10),
  (1, 0, 6, 13),
  (1, 0, 9, 10),
  (1, 0, 9, 11),
  (1, 0, 9, 12),
  (1, 0, 10, 11),
  (1, 0, 10, 12),
  (1, 0, 12, 13),
  (1, 1, 0, 3),
  (1, 1, 0, 4),
  (1, 1, 0, 5),
  (1, 1, 0, 6),
  (1, 1, 0, 8),
  (1, 1, 0, 10),
  (1, 1, 0, 11)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 0, 12),
  (1, 1, 3, 4),
  (1, 1, 3, 5),
  (1, 1, 3, 6),
  (1, 1, 3, 8),
  (1, 1, 3, 10),
  (1, 1, 3, 11),
  (1, 1, 3, 12),
  (1, 1, 4, 5),
  (1, 1, 4, 7),
  (1, 1, 4, 13),
  (1, 1, 5, 6),
  (1, 1, 5, 7),
  (1, 1, 5, 11),
  (1, 1, 5, 12),
  (1, 1, 5, 13),
  (1, 1, 6, 7),
  (1, 1, 6, 13),
  (1, 1, 7, 8),
  (1, 1, 7, 10)
]

def keysAtPart3 : Array (Key) := #[
  (1, 1, 7, 11),
  (1, 1, 7, 12),
  (1, 1, 8, 13),
  (1, 1, 10, 11),
  (1, 1, 10, 13),
  (1, 1, 11, 13),
  (1, 1, 12, 13),
  (1, 3, 0, 1),
  (1, 3, 0, 2),
  (1, 3, 0, 6),
  (1, 3, 0, 8),
  (1, 3, 0, 9),
  (1, 3, 0, 10),
  (1, 3, 0, 11),
  (1, 3, 0, 12),
  (1, 3, 0, 13),
  (1, 3, 1, 2),
  (1, 3, 1, 7),
  (1, 3, 2, 6),
  (1, 3, 2, 7)
]

def keysAtPart4 : Array (Key) := #[
  (1, 3, 2, 8),
  (1, 3, 2, 9),
  (1, 3, 2, 10),
  (1, 3, 2, 11),
  (1, 3, 2, 12),
  (1, 3, 2, 13),
  (1, 3, 6, 7),
  (1, 3, 6, 8),
  (1, 3, 6, 11),
  (1, 3, 7, 8),
  (1, 3, 7, 9),
  (1, 3, 7, 10),
  (1, 3, 7, 11),
  (1, 3, 7, 12),
  (1, 3, 7, 13),
  (1, 3, 8, 13),
  (1, 3, 10, 11),
  (1, 3, 10, 13),
  (1, 3, 11, 12),
  (1, 3, 11, 13)
]

def keysAtPart5 : Array (Key) := #[
  (1, 3, 12, 13),
  (1, 5, 0, 1),
  (1, 5, 0, 2),
  (1, 5, 0, 3),
  (1, 5, 0, 4),
  (1, 5, 0, 8),
  (1, 5, 0, 9),
  (1, 5, 0, 10),
  (1, 5, 0, 12),
  (1, 5, 1, 2),
  (1, 5, 1, 4),
  (1, 5, 1, 7),
  (1, 5, 1, 11),
  (1, 5, 1, 12),
  (1, 5, 2, 3),
  (1, 5, 2, 7),
  (1, 5, 2, 9),
  (1, 5, 2, 10),
  (1, 5, 2, 11),
  (1, 5, 3, 4)
]

def keysAtPart6 : Array (Key) := #[
  (1, 5, 3, 7),
  (1, 5, 3, 11),
  (1, 5, 3, 12),
  (1, 5, 4, 7),
  (1, 5, 4, 9),
  (1, 5, 4, 10),
  (1, 5, 7, 8),
  (1, 5, 7, 9),
  (1, 5, 7, 10),
  (1, 5, 7, 12),
  (1, 5, 9, 11),
  (1, 5, 9, 12),
  (1, 5, 10, 11),
  (1, 5, 11, 12),
  (1, 6, 3, 5),
  (1, 6, 3, 7),
  (1, 6, 3, 9),
  (1, 6, 3, 13),
  (1, 6, 5, 7),
  (1, 6, 5, 9)
]

def keysAtPart7 : Array (Key) := #[
  (1, 6, 5, 13),
  (1, 6, 7, 9),
  (1, 6, 7, 13),
  (1, 6, 9, 13),
  (1, 6, 11, 13),
  (1, 9, 0, 4),
  (1, 9, 0, 5),
  (1, 9, 0, 6),
  (1, 9, 0, 7),
  (1, 9, 0, 8),
  (1, 9, 0, 10),
  (1, 9, 0, 11),
  (1, 9, 0, 12),
  (1, 9, 0, 13),
  (1, 9, 4, 7),
  (1, 9, 5, 7),
  (1, 9, 5, 8),
  (1, 9, 5, 10),
  (1, 9, 5, 11),
  (1, 9, 6, 7)
]

def keysAtPart8 : Array (Key) := #[
  (1, 9, 7, 8),
  (1, 9, 7, 10),
  (1, 9, 7, 11),
  (1, 9, 7, 12),
  (1, 9, 7, 13),
  (1, 9, 8, 13),
  (1, 9, 10, 11),
  (1, 9, 10, 13),
  (1, 9, 11, 13),
  (1, 13, 1, 2),
  (1, 13, 1, 4),
  (1, 13, 1, 10),
  (1, 13, 1, 11),
  (1, 13, 1, 12),
  (1, 13, 2, 7),
  (1, 13, 2, 9),
  (1, 13, 4, 7),
  (1, 13, 4, 9),
  (1, 13, 7, 11),
  (1, 13, 7, 12)
]

def keysAtPart9 : Array (Key) := #[
  (1, 13, 9, 10),
  (1, 13, 9, 11),
  (1, 13, 9, 12),
  (2, 7381, 0, 0),
  (2, 8323, 0, 0),
  (2, 707, 0, 0),
  (2, 10413, 0, 0),
  (2, 10925, 0, 0),
  (2, 9901, 0, 0),
  (2, 8747, 0, 0),
  (2, 2731, 0, 0),
  (2, 14549, 0, 0),
  (2, 2189, 0, 0),
  (2, 2229, 0, 0),
  (2, 9257, 0, 0),
  (2, 8745, 0, 0),
  (2, 10893, 0, 0),
  (2, 14027, 0, 0),
  (2, 13557, 0, 0),
  (2, 8363, 0, 0)
]

def keysAtPart10 : Array (Key) := #[
  (2, 14517, 0, 0),
  (2, 10421, 0, 0),
  (2, 10281, 0, 0),
  (2, 2701, 0, 0),
  (2, 10955, 0, 0),
  (2, 8867, 0, 0),
  (2, 9389, 0, 0),
  (2, 8843, 0, 0),
  (2, 15485, 0, 0),
  (2, 6229, 0, 0),
  (2, 15091, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 160 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else keysAtPart7[i-140]?.getD (3,0,0,0))) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(186, 252), (185, 260), (145, 0)],
  [(77, 87), (86, 97), (89, 101), (90, 103), (91, 105), (93, 109), (94, 111), (192, 0)],
  [(108, 141), (129, 155), (133, 163), (204, 0)],
  [(213, 165), (193, 160), (107, 141), (117, 145), (125, 149), (128, 155), (132, 163), (191, 0)],
  [(106, 141), (116, 145), (124, 149), (127, 155), (130, 163), (131, 165), (191, 0)],
  [(103, 141), (114, 145), (119, 149), (120, 155), (121, 163), (122, 165), (191, 0)],
  [(192, 274), (158, 263), (166, 273), (168, 279), (206, 0)],
  [(160, 269), (161, 273), (210, 0)],
  [(68, 85), (76, 87), (78, 97), (79, 99), (80, 101), (81, 103), (82, 105), (83, 107), (84, 109), (85, 111), (218, 267), (217, 252), (149, 269), (150, 273), (210, 0)],
  [(215, 159), (216, 147), (219, 89), (204, 142), (109, 145), (110, 149), (191, 0)],
  [(215, 159), (216, 147), (219, 89), (220, 162), (112, 143), (132, 161), (197, 0)],
  [(219, 89), (207, 194), (140, 179), (144, 191), (190, 0)],
  [(211, 382), (175, 369), (177, 373), (180, 385), (181, 387), (182, 389), (183, 0)],
  [(0, 5), (1, 9), (3, 13), (5, 21), (6, 23), (7, 25), (189, 0)],
  [(174, 369), (176, 373), (178, 387), (179, 389), (209, 0)],
  [(3, 3), (14, 7), (20, 11), (24, 19), (25, 21), (26, 27), (225, 379), (223, 366), (169, 369), (170, 373), (171, 385), (172, 387), (173, 389), (183, 0)],
  [(223, 366), (169, 369), (170, 373), (171, 385), (172, 387), (173, 389), (183, 0)],
  [(2, 3), (9, 5), (16, 9), (20, 13), (21, 19), (22, 21), (23, 25), (202, 0)],
  [(228, 11), (7, 3), (15, 7), (29, 19), (31, 21), (32, 27), (225, 0)],
  [(4, 3), (10, 5), (17, 9), (24, 13), (27, 21), (28, 23), (29, 25), (195, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(228, 11), (230, 19), (1, 3), (13, 7), (18, 21), (19, 27), (225, 0)],
  [(228, 11), (230, 19), (174, 369), (176, 373), (178, 387), (179, 389), (229, 25), (231, 9), (202, 4), (8, 7), (12, 27), (209, 0)],
  [(186, 252), (227, 276), (152, 0)],
  [(67, 87), (71, 103), (75, 111), (192, 0)],
  [(215, 159), (216, 147), (219, 89), (101, 143), (105, 157), (107, 161), (108, 165), (193, 0)],
  [(215, 159), (216, 147), (219, 89), (235, 141), (221, 154), (111, 143), (126, 157), (214, 0)],
  [(69, 97), (234, 0)],
  [(215, 159), (216, 147), (219, 89), (113, 143), (213, 0)],
  [(219, 89), (238, 165), (212, 99), (237, 85), (236, 106), (88, 97), (99, 111), (198, 0)],
  [(219, 89), (212, 99), (239, 100), (70, 85), (87, 97), (95, 111), (198, 0)],
  [(219, 89), (212, 99), (240, 104), (72, 85), (96, 107), (97, 111), (200, 0)],
  [(219, 89), (212, 99), (241, 108), (74, 85), (98, 107), (100, 111), (201, 0)],
  [(242, 252), (146, 263), (153, 279), (233, 0)],
  [(151, 253), (158, 263), (162, 267), (166, 273), (168, 279), (206, 0)],
  [(244, 275), (242, 268), (156, 263), (165, 279), (186, 0)],
  [(244, 275), (245, 272), (157, 263), (167, 279), (186, 0)],
  [(219, 89), (74, 85), (93, 99), (98, 107), (100, 111), (201, 0)],
  [(219, 89), (247, 109), (201, 110), (95, 101), (97, 105), (236, 164), (238, 0)],
  [(219, 89), (247, 109), (248, 106), (88, 97), (96, 105), (99, 111), (198, 0)],
  [(39, 29), (46, 35), (53, 39), (60, 43), (63, 49), (65, 55), (188, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(250, 51), (33, 35), (34, 37), (35, 39), (36, 41), (37, 45), (38, 49), (40, 53), (184, 0)],
  [(250, 51), (40, 29), (47, 35), (54, 39), (61, 43), (66, 55), (187, 0)],
  [(215, 159), (216, 147), (219, 89), (247, 109), (102, 141), (109, 143), (115, 155), (118, 163), (204, 0)],
  [(247, 109), (115, 145), (123, 149), (126, 157), (128, 161), (129, 165), (222, 0)],
  [(219, 89), (247, 109), (253, 145), (254, 155), (207, 194), (238, 165), (140, 179), (144, 191), (221, 140), (104, 149), (105, 157), (107, 161), (190, 0)],
  [(73, 85), (92, 99), (249, 0)],
  [(244, 275), (145, 261), (147, 265), (149, 269), (150, 273), (152, 277), (205, 0)],
  [(244, 275), (247, 109), (256, 107), (255, 174), (134, 179), (137, 195), (257, 253), (239, 266), (154, 261), (159, 265), (160, 269), (161, 273), (163, 277), (205, 0)],
  [(250, 51), (252, 53), (41, 37), (43, 41), (44, 45), (45, 49), (199, 0)],
  [(250, 51), (36, 29), (43, 35), (51, 39), (56, 43), (57, 55), (187, 0)],
  [(250, 51), (34, 29), (41, 35), (48, 39), (49, 43), (50, 55), (187, 0)],
  [(250, 51), (252, 53), (260, 41), (261, 37), (251, 29), (187, 42), (58, 45), (59, 49), (184, 0)],
  [(256, 107), (69, 85), (86, 99), (248, 0)],
  [(247, 109), (250, 51), (263, 97), (67, 87), (70, 101), (72, 105), (75, 111), (203, 0)],
  [(247, 109), (250, 51), (256, 107), (263, 97), (35, 29), (42, 35), (52, 43), (55, 55), (264, 85), (248, 98), (77, 87), (89, 101), (91, 105), (196, 0)],
  [(230, 19), (244, 275), (246, 266), (154, 261), (155, 263), (159, 265), (161, 273), (163, 277), (164, 279), (208, 0)],
  [(230, 19), (244, 275), (266, 252), (146, 263), (148, 267), (149, 269), (150, 273), (152, 277), (153, 279), (243, 378), (226, 13), (229, 25), (231, 9), (232, 20), (11, 5), (30, 23), (194, 0)],
  [(267, 2), (135, 175), (138, 179), (141, 187), (142, 195), (224, 0)],
  [(250, 51), (252, 53), (260, 41), (261, 37), (265, 39), (268, 183), (262, 54), (62, 45), (64, 49), (184, 0)],
  [(256, 107), (70, 85), (89, 99), (248, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(268, 183), (136, 175), (139, 179), (143, 195), (259, 35), (269, 0)],
  [(256, 107), (263, 97), (268, 183), (270, 101), (271, 187), (258, 104), (72, 85), (91, 99), (248, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 251 then (if i < 231 then hintsAtPart0[i-211]?.getD [] else hintsAtPart1[i-231]?.getD []) else (if i < 271 then hintsAtPart2[i-251]?.getD [] else hintsAtPart3[i-271]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (211+i)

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
theorem allSeedsChunk208 : (List.range' 208 3).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 211) : testSeed i = true := by
  have partition : List.range 211 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 3) := by decide +kernel
  have all : (List.range 211).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208]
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
theorem allRupChunk60 : (List.range' 60 2).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 62) : testRup i = true := by
  have partition : List.range 62 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 2) := by decide +kernel
  have all : (List.range 62).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 211 272 allSeeds
  · intro j lo hi
    have check := allRup (j-211) (by omega)
    have e : 211+(j-211) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29950_aux

theorem PEqualNP.Outside.L_lib_29950 :
    let N : List (List ℕ) := [[7, 8], [2, 9], [10, 11], [4, 5], [5, 12], [6, 13], [0, 1], [1, 2, 8], [1, 2], [2, 3], [3, 4, 11], [3, 4], [5, 6], [0, 6]]
    ∀ M : List (List ℕ), M.length = 14 →
      (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 8 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29950_aux.verified M hM
