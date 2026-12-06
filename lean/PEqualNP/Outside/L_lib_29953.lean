import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29953_aux
def base : List (List ℕ) := [[1, 6], [2, 8], [3, 10], [4, 5], [5, 11], [11, 12], [1, 7], [1, 2], [2, 9], [2, 3], [3, 4], [0, 1], [11, 13], [0, 11]]
def n : ℕ := 14
def s : ℕ := 2
def t : ℕ := 11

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
  [5, 17],
  [5, 19],
  [5, 23],
  [7, 9],
  [7, 15],
  [7, 21],
  [9, 17],
  [9, 19],
  [9, 23],
  [15, 17],
  [15, 19],
  [15, 23],
  [17, 21],
  [19, 21],
  [21, 23],
  [29, 35],
  [29, 37],
  [29, 47],
  [29, 49]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [35, 37],
  [35, 41],
  [35, 43],
  [35, 49],
  [35, 53],
  [35, 55],
  [37, 39],
  [37, 41],
  [37, 43],
  [37, 47],
  [37, 53],
  [37, 55],
  [39, 49],
  [41, 47],
  [41, 49],
  [43, 47],
  [43, 49],
  [47, 49],
  [47, 53],
  [47, 55]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [49, 53],
  [49, 55],
  [85, 89],
  [85, 97],
  [85, 99],
  [85, 105],
  [85, 109],
  [85, 111],
  [87, 89],
  [87, 105],
  [89, 97],
  [89, 99],
  [89, 101],
  [89, 103],
  [89, 107],
  [89, 109],
  [89, 111],
  [97, 99],
  [97, 105],
  [97, 109]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [97, 111],
  [99, 105],
  [99, 109],
  [99, 111],
  [101, 105],
  [103, 105],
  [105, 107],
  [105, 109],
  [105, 111],
  [109, 111],
  [113, 115],
  [113, 119],
  [113, 129],
  [113, 131],
  [115, 119],
  [115, 125],
  [115, 127],
  [115, 129],
  [115, 131],
  [115, 137]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [115, 139],
  [119, 125],
  [119, 127],
  [119, 129],
  [119, 131],
  [119, 137],
  [119, 139],
  [125, 129],
  [125, 131],
  [127, 129],
  [127, 131],
  [129, 131],
  [129, 137],
  [129, 139],
  [131, 137],
  [131, 139],
  [141, 143],
  [141, 147],
  [141, 157],
  [141, 159]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [143, 149],
  [143, 153],
  [143, 155],
  [143, 161],
  [143, 167],
  [147, 149],
  [147, 153],
  [147, 155],
  [147, 161],
  [147, 167],
  [149, 157],
  [149, 159],
  [153, 157],
  [153, 159],
  [155, 157],
  [155, 159],
  [157, 161],
  [157, 167],
  [159, 161],
  [159, 167]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [173, 175],
  [173, 185],
  [173, 187],
  [173, 191],
  [175, 177],
  [175, 189],
  [177, 185],
  [177, 187],
  [177, 191],
  [185, 189],
  [187, 189],
  [189, 191],
  [203, 205],
  [203, 207],
  [203, 217],
  [203, 221],
  [205, 207],
  [205, 213],
  [205, 215],
  [205, 221]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [205, 223],
  [207, 213],
  [207, 215],
  [207, 217],
  [213, 217],
  [213, 221],
  [215, 217],
  [215, 221],
  [217, 221],
  [217, 223],
  [225, 231],
  [225, 233],
  [225, 245],
  [231, 233],
  [231, 237],
  [231, 239],
  [231, 245],
  [231, 249],
  [231, 251],
  [233, 235]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [233, 237],
  [233, 239],
  [233, 249],
  [233, 251],
  [235, 245],
  [237, 245],
  [239, 245],
  [245, 249],
  [245, 251],
  [253, 261],
  [253, 273],
  [261, 263],
  [261, 265],
  [261, 267],
  [261, 277],
  [261, 279],
  [263, 273],
  [265, 273],
  [267, 273],
  [273, 277]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [273, 279],
  [337, 339],
  [337, 343],
  [337, 353],
  [337, 355],
  [339, 345],
  [339, 349],
  [339, 351],
  [339, 357],
  [343, 345],
  [343, 349],
  [343, 351],
  [343, 357],
  [345, 353],
  [345, 355],
  [349, 353],
  [349, 355],
  [351, 353],
  [351, 355],
  [353, 357]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [355, 357],
  [367, 373],
  [367, 377],
  [367, 379],
  [367, 385],
  [371, 373],
  [371, 377],
  [371, 379],
  [371, 385],
  [373, 381],
  [373, 383],
  [377, 381],
  [377, 383],
  [379, 381],
  [379, 383],
  [381, 385],
  [383, 385],
  [112, 118, 124, 128, 130, 136, 138, 172, 176, 188],
  [34, 36, 46, 48, 112, 114, 124, 126, 136, 138],
  [112, 124, 126, 136, 138, 202, 204, 212, 214, 216]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [112, 114, 124, 126, 128, 136, 138, 230, 232, 244],
  [224, 230, 234, 236, 238, 248, 250],
  [112, 114, 124, 126, 128, 130, 136, 138, 260, 272],
  [252, 262, 264, 266, 276, 278],
  [114, 118, 128, 224, 232, 236, 238, 244, 248, 250],
  [28, 36, 40, 42, 48, 52, 54, 114, 118, 130],
  [28, 34, 38, 40, 42, 46, 52, 54],
  [114, 118, 128, 130],
  [84, 88, 96, 98, 104, 108, 110],
  [202, 206, 212, 214, 220, 222, 372, 376, 378, 384],
  [140, 148, 152, 154, 160, 166, 202, 206, 212, 214],
  [4, 8, 14, 20, 112, 118, 128, 130, 136, 138],
  [112, 118, 124, 126, 128, 130, 136, 138, 204, 216],
  [84, 88, 96, 98, 104, 110, 142, 146, 156, 158],
  [88, 96, 98, 104, 108, 110, 366, 370, 380, 382],
  [84, 88, 96, 104, 108, 110, 174, 184, 186, 190],
  [6, 16, 18, 22, 84, 88, 98, 104, 108, 110],
  [84, 86, 96, 98, 100, 102, 106, 108, 110, 272],
  [84, 88, 96, 98, 104, 108, 338, 342, 352, 354],
  [202, 206, 212, 214, 216, 220, 222, 372, 376, 378]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [202, 206, 212, 214, 220, 336, 344, 348, 350, 356],
  [113],
  [217, 384, 376, 378, 372],
  [384, 372, 376, 378, 118, 128, 130],
  [185, 130, 128, 118],
  [191, 130, 128, 118],
  [383, 130, 128, 118],
  [371, 130, 128, 118],
  [355, 202, 214, 220, 206, 212],
  [357, 98, 88, 104, 108, 84, 96],
  [343, 202, 214, 220, 206, 212],
  [17, 130, 128, 118],
  [23, 130, 128, 118],
  [349, 354, 342, 88, 104, 84, 108, 98, 96],
  [339, 206, 214, 220, 202, 212, 356, 348],
  [206, 214, 202, 220, 212, 96, 342, 88, 104, 84, 108, 98],
  [207, 130, 128, 118],
  [220, 202, 214, 206, 212, 96, 88, 104, 84, 108, 98],
  [221, 130, 128, 118],
  [215, 130, 128, 118]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [7, 130, 118, 128],
  [19, 130, 118, 128],
  [205, 84, 206, 214, 220, 96, 88, 104, 108, 98],
  [84, 98, 104, 108, 88, 118, 128, 130],
  [381, 212, 202, 220, 214, 222, 206],
  [217, 110, 382, 370, 104, 108, 88, 98, 96],
  [98, 108, 104, 88, 118, 128, 130],
  [159, 202, 206, 212, 214],
  [155, 104, 88, 98, 110, 96, 84],
  [143, 202, 214, 206, 212],
  [161, 104, 88, 98, 110, 96, 84],
  [147, 202, 212, 214, 206],
  [202, 212, 206, 214, 88, 104, 98, 110, 96, 84],
  [203, 130, 128, 118],
  [98, 104, 88, 212, 118, 128, 130],
  [187, 130, 128, 118],
  [175, 130, 128, 118],
  [104, 88, 212, 118, 128, 130],
  [273],
  [105]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [108, 130, 84, 96, 98, 118, 128, 110],
  [130, 128, 118, 84, 96, 98, 110],
  [231, 128, 118, 114],
  [233],
  [131],
  [213, 128, 118],
  [128, 118],
  [29, 114, 138, 136, 124, 126],
  [46, 48, 114, 34, 124, 126, 136, 138],
  [48, 34, 118],
  [34, 118],
  [118],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 140 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 100 then (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []) else (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []))) else (if i < 220 then (if i < 180 then (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD []) else (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD [])) else (if i < 260 then (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD []) else (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD []))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 3),
  (1, 0, 2, 8),
  (1, 0, 2, 9),
  (1, 0, 2, 11),
  (1, 0, 3, 4),
  (1, 0, 3, 7),
  (1, 0, 3, 10),
  (1, 0, 4, 8),
  (1, 0, 4, 9),
  (1, 0, 4, 11),
  (1, 0, 7, 8),
  (1, 0, 7, 9),
  (1, 0, 7, 11),
  (1, 0, 8, 10),
  (1, 0, 9, 10),
  (1, 0, 10, 11),
  (1, 1, 0, 3),
  (1, 1, 0, 4),
  (1, 1, 0, 9),
  (1, 1, 0, 10)
]

def keysAtPart1 : Array (Key) := #[
  (1, 1, 3, 4),
  (1, 1, 3, 6),
  (1, 1, 3, 7),
  (1, 1, 3, 10),
  (1, 1, 3, 12),
  (1, 1, 3, 13),
  (1, 1, 4, 5),
  (1, 1, 4, 6),
  (1, 1, 4, 7),
  (1, 1, 4, 9),
  (1, 1, 4, 12),
  (1, 1, 4, 13),
  (1, 1, 5, 10),
  (1, 1, 6, 9),
  (1, 1, 6, 10),
  (1, 1, 7, 9),
  (1, 1, 7, 10),
  (1, 1, 9, 10),
  (1, 1, 9, 12),
  (1, 1, 9, 13)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 10, 12),
  (1, 1, 10, 13),
  (1, 3, 0, 2),
  (1, 3, 0, 6),
  (1, 3, 0, 7),
  (1, 3, 0, 10),
  (1, 3, 0, 12),
  (1, 3, 0, 13),
  (1, 3, 1, 2),
  (1, 3, 1, 10),
  (1, 3, 2, 6),
  (1, 3, 2, 7),
  (1, 3, 2, 8),
  (1, 3, 2, 9),
  (1, 3, 2, 11),
  (1, 3, 2, 12),
  (1, 3, 2, 13),
  (1, 3, 6, 7),
  (1, 3, 6, 10),
  (1, 3, 6, 12)
]

def keysAtPart3 : Array (Key) := #[
  (1, 3, 6, 13),
  (1, 3, 7, 10),
  (1, 3, 7, 12),
  (1, 3, 7, 13),
  (1, 3, 8, 10),
  (1, 3, 9, 10),
  (1, 3, 10, 11),
  (1, 3, 10, 12),
  (1, 3, 10, 13),
  (1, 3, 12, 13),
  (1, 4, 0, 1),
  (1, 4, 0, 3),
  (1, 4, 0, 8),
  (1, 4, 0, 9),
  (1, 4, 1, 3),
  (1, 4, 1, 6),
  (1, 4, 1, 7),
  (1, 4, 1, 8),
  (1, 4, 1, 9),
  (1, 4, 1, 12)
]

def keysAtPart4 : Array (Key) := #[
  (1, 4, 1, 13),
  (1, 4, 3, 6),
  (1, 4, 3, 7),
  (1, 4, 3, 8),
  (1, 4, 3, 9),
  (1, 4, 3, 12),
  (1, 4, 3, 13),
  (1, 4, 6, 8),
  (1, 4, 6, 9),
  (1, 4, 7, 8),
  (1, 4, 7, 9),
  (1, 4, 8, 9),
  (1, 4, 8, 12),
  (1, 4, 8, 13),
  (1, 4, 9, 12),
  (1, 4, 9, 13),
  (1, 5, 0, 1),
  (1, 5, 0, 3),
  (1, 5, 0, 8),
  (1, 5, 0, 9)
]

def keysAtPart5 : Array (Key) := #[
  (1, 5, 1, 4),
  (1, 5, 1, 6),
  (1, 5, 1, 7),
  (1, 5, 1, 10),
  (1, 5, 1, 13),
  (1, 5, 3, 4),
  (1, 5, 3, 6),
  (1, 5, 3, 7),
  (1, 5, 3, 10),
  (1, 5, 3, 13),
  (1, 5, 4, 8),
  (1, 5, 4, 9),
  (1, 5, 6, 8),
  (1, 5, 6, 9),
  (1, 5, 7, 8),
  (1, 5, 7, 9),
  (1, 5, 8, 10),
  (1, 5, 8, 13),
  (1, 5, 9, 10),
  (1, 5, 9, 13)
]

def keysAtPart6 : Array (Key) := #[
  (1, 6, 2, 3),
  (1, 6, 2, 8),
  (1, 6, 2, 9),
  (1, 6, 2, 11),
  (1, 6, 3, 4),
  (1, 6, 3, 10),
  (1, 6, 4, 8),
  (1, 6, 4, 9),
  (1, 6, 4, 11),
  (1, 6, 8, 10),
  (1, 6, 9, 10),
  (1, 6, 10, 11),
  (1, 7, 3, 4),
  (1, 7, 3, 5),
  (1, 7, 3, 10),
  (1, 7, 3, 12),
  (1, 7, 4, 5),
  (1, 7, 4, 8),
  (1, 7, 4, 9),
  (1, 7, 4, 12)
]

def keysAtPart7 : Array (Key) := #[
  (1, 7, 4, 13),
  (1, 7, 5, 8),
  (1, 7, 5, 9),
  (1, 7, 5, 10),
  (1, 7, 8, 10),
  (1, 7, 8, 12),
  (1, 7, 9, 10),
  (1, 7, 9, 12),
  (1, 7, 10, 12),
  (1, 7, 10, 13),
  (1, 8, 0, 3),
  (1, 8, 0, 4),
  (1, 8, 0, 10),
  (1, 8, 3, 4),
  (1, 8, 3, 6),
  (1, 8, 3, 7),
  (1, 8, 3, 10),
  (1, 8, 3, 12),
  (1, 8, 3, 13),
  (1, 8, 4, 5)
]

def keysAtPart8 : Array (Key) := #[
  (1, 8, 4, 6),
  (1, 8, 4, 7),
  (1, 8, 4, 12),
  (1, 8, 4, 13),
  (1, 8, 5, 10),
  (1, 8, 6, 10),
  (1, 8, 7, 10),
  (1, 8, 10, 12),
  (1, 8, 10, 13),
  (1, 9, 0, 4),
  (1, 9, 0, 10),
  (1, 9, 4, 5),
  (1, 9, 4, 6),
  (1, 9, 4, 7),
  (1, 9, 4, 12),
  (1, 9, 4, 13),
  (1, 9, 5, 10),
  (1, 9, 6, 10),
  (1, 9, 7, 10),
  (1, 9, 10, 12)
]

def keysAtPart9 : Array (Key) := #[
  (1, 9, 10, 13),
  (1, 12, 0, 1),
  (1, 12, 0, 3),
  (1, 12, 0, 8),
  (1, 12, 0, 9),
  (1, 12, 1, 4),
  (1, 12, 1, 6),
  (1, 12, 1, 7),
  (1, 12, 1, 10),
  (1, 12, 3, 4),
  (1, 12, 3, 6),
  (1, 12, 3, 7),
  (1, 12, 3, 10),
  (1, 12, 4, 8),
  (1, 12, 4, 9),
  (1, 12, 6, 8),
  (1, 12, 6, 9),
  (1, 12, 7, 8),
  (1, 12, 7, 9),
  (1, 12, 8, 10)
]

def keysAtPart10 : Array (Key) := #[
  (1, 12, 9, 10),
  (1, 13, 1, 4),
  (1, 13, 1, 6),
  (1, 13, 1, 7),
  (1, 13, 1, 10),
  (1, 13, 3, 4),
  (1, 13, 3, 6),
  (1, 13, 3, 7),
  (1, 13, 3, 10),
  (1, 13, 4, 8),
  (1, 13, 4, 9),
  (1, 13, 6, 8),
  (1, 13, 6, 9),
  (1, 13, 7, 8),
  (1, 13, 7, 9),
  (1, 13, 8, 10),
  (1, 13, 9, 10),
  (2, 1174, 0, 0),
  (2, 1820, 0, 0),
  (2, 1822, 0, 0)
]

def keysAtPart11 : Array (Key) := #[
  (2, 1564, 0, 0),
  (2, 13037, 0, 0),
  (2, 1052, 0, 0),
  (2, 12525, 0, 0),
  (2, 14037, 0, 0),
  (2, 13781, 0, 0),
  (2, 13293, 0, 0),
  (2, 13525, 0, 0),
  (2, 13557, 0, 0),
  (2, 13102, 0, 0),
  (2, 814, 0, 0),
  (2, 1238, 0, 0),
  (2, 1046, 0, 0),
  (2, 9461, 0, 0),
  (2, 13556, 0, 0),
  (2, 13429, 0, 0),
  (2, 13493, 0, 0),
  (2, 1036, 0, 0),
  (2, 5365, 0, 0),
  (2, 14126, 0, 0)
]

def keysAtPart12 : Array (Key) := #[
  (2, 4910, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 120 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)))) else (if i < 180 then (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))) else (if i < 220 then (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0)) else (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(70, 115), (71, 119), (72, 129), (73, 131), (227, 0)],
  [(134, 203), (143, 207), (144, 213), (146, 215), (148, 221), (149, 223), (229, 0)],
  [(241, 113), (242, 217), (227, 114), (75, 125), (76, 127), (79, 137), (80, 139), (232, 204), (132, 203), (136, 207), (137, 213), (138, 215), (139, 221), (140, 223), (229, 0)],
  [(241, 113), (121, 173), (126, 177), (129, 189), (227, 114), (75, 125), (79, 137), (80, 139), (217, 0)],
  [(241, 113), (123, 173), (128, 177), (131, 189), (227, 114), (75, 125), (79, 137), (80, 139), (217, 0)],
  [(210, 373), (212, 377), (214, 379), (216, 385), (243, 0)],
  [(205, 373), (206, 377), (207, 379), (208, 385), (243, 0)],
  [(184, 337), (194, 345), (196, 349), (198, 351), (200, 357), (240, 0)],
  [(188, 339), (192, 343), (199, 353), (200, 355), (238, 0)],
  [(182, 337), (189, 345), (190, 349), (191, 351), (192, 357), (240, 0)],
  [(241, 113), (1, 5), (7, 9), (10, 15), (13, 21), (227, 114), (79, 137), (80, 139), (231, 0)],
  [(241, 113), (3, 5), (9, 9), (12, 15), (15, 21), (227, 114), (79, 137), (80, 139), (231, 0)],
  [(186, 339), (195, 353), (238, 0)],
  [(181, 337), (185, 345), (187, 351), (240, 0)],
  [(248, 355), (249, 357), (253, 349), (254, 339), (238, 352), (183, 337), (193, 345), (197, 351), (240, 0)],
  [(241, 113), (133, 203), (136, 205), (141, 213), (142, 215), (143, 217), (227, 114), (75, 125), (76, 127), (79, 137), (80, 139), (219, 0)],
  [(250, 343), (255, 0)],
  [(241, 113), (135, 203), (139, 205), (145, 213), (147, 215), (148, 217), (227, 114), (75, 125), (76, 127), (79, 137), (80, 139), (219, 0)],
  [(241, 113), (138, 205), (146, 217), (227, 114), (75, 125), (76, 127), (79, 137), (80, 139), (232, 0)],
  [(241, 113), (0, 5), (4, 9), (5, 15), (6, 21), (227, 114), (79, 137), (80, 139), (231, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(241, 113), (2, 5), (8, 9), (11, 15), (14, 21), (227, 114), (79, 137), (80, 139), (231, 0)],
  [(132, 203), (137, 213), (257, 0)],
  [(241, 113), (227, 114), (251, 17), (252, 23), (256, 207), (258, 221), (259, 215), (260, 7), (261, 19), (75, 125), (76, 127), (79, 137), (80, 139), (236, 110), (60, 97), (262, 205), (232, 216), (134, 203), (144, 213), (257, 0)],
  [(209, 373), (211, 377), (213, 379), (215, 385), (229, 0)],
  [(134, 203), (143, 207), (144, 213), (146, 215), (148, 221), (149, 223), (264, 381), (234, 366), (201, 373), (202, 377), (203, 379), (204, 385), (229, 0)],
  [(241, 113), (227, 114), (246, 383), (247, 371), (256, 207), (258, 221), (259, 215), (263, 84), (75, 125), (76, 127), (79, 137), (80, 139), (43, 97), (47, 111), (265, 217), (232, 204), (132, 203), (137, 213), (140, 223), (264, 381), (234, 366), (201, 373), (202, 377), (203, 379), (239, 0)],
  [(99, 141), (111, 149), (113, 153), (115, 155), (118, 161), (119, 167), (230, 0)],
  [(102, 143), (107, 147), (114, 157), (115, 159), (233, 0)],
  [(96, 141), (100, 149), (101, 153), (102, 155), (103, 161), (104, 167), (230, 0)],
  [(103, 143), (108, 147), (116, 157), (118, 159), (233, 0)],
  [(97, 141), (105, 149), (106, 153), (107, 155), (108, 161), (109, 167), (230, 0)],
  [(267, 159), (269, 143), (271, 147), (268, 155), (270, 161), (233, 156), (98, 141), (110, 149), (112, 153), (117, 167), (230, 0)],
  [(241, 113), (132, 205), (134, 217), (227, 114), (75, 125), (76, 127), (79, 137), (80, 139), (232, 0)],
  [(256, 207), (259, 215), (266, 108), (273, 203), (46, 85), (59, 97), (69, 111), (272, 0)],
  [(241, 113), (122, 173), (127, 177), (130, 189), (227, 114), (75, 125), (79, 137), (80, 139), (217, 0)],
  [(241, 113), (120, 173), (124, 177), (125, 189), (227, 114), (75, 125), (79, 137), (80, 139), (217, 0)],
  [(244, 185), (245, 191), (274, 98), (275, 187), (276, 175), (44, 85), (57, 97), (62, 109), (63, 111), (235, 0)],
  [(170, 253), (176, 263), (177, 265), (178, 267), (179, 277), (180, 279), (223, 0)],
  [(278, 273), (45, 85), (49, 87), (58, 97), (61, 99), (64, 101), (65, 103), (66, 107), (67, 109), (68, 111), (237, 0)],
  [(278, 273), (279, 105), (228, 88), (48, 87), (52, 101), (53, 103), (54, 107), (237, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(241, 113), (279, 105), (227, 114), (256, 207), (259, 215), (273, 203), (280, 108), (75, 125), (76, 127), (79, 137), (80, 139), (55, 89), (272, 212), (137, 205), (144, 217), (232, 0)],
  [(150, 225), (153, 233), (154, 237), (155, 239), (156, 245), (157, 249), (158, 251), (224, 0)],
  [(151, 225), (153, 231), (159, 235), (160, 237), (161, 239), (162, 249), (163, 251), (221, 0)],
  [(241, 113), (283, 233), (78, 115), (84, 119), (88, 125), (90, 127), (91, 129), (94, 137), (95, 139), (282, 231), (220, 244), (152, 225), (164, 235), (165, 237), (166, 239), (167, 249), (168, 251), (221, 0)],
  [(241, 113), (284, 131), (137, 205), (144, 217), (227, 114), (75, 125), (76, 127), (79, 137), (80, 139), (232, 0)],
  [(279, 105), (284, 131), (285, 213), (277, 88), (42, 85), (50, 97), (51, 99), (56, 111), (281, 0)],
  [(241, 113), (16, 35), (17, 37), (18, 47), (19, 49), (218, 0)],
  [(241, 113), (287, 29), (218, 36), (26, 39), (27, 41), (28, 43), (30, 53), (31, 55), (226, 0)],
  [(284, 131), (286, 128), (77, 115), (87, 125), (89, 127), (92, 137), (93, 139), (287, 29), (288, 46), (29, 37), (33, 41), (35, 43), (38, 53), (39, 55), (225, 0)],
  [(289, 48), (19, 29), (32, 39), (34, 41), (36, 43), (37, 47), (40, 53), (41, 55), (226, 0)],
  [(284, 131), (286, 128), (290, 34), (77, 115), (16, 29), (20, 37), (21, 41), (22, 43), (23, 49), (24, 53), (25, 55), (225, 0)],
  [(241, 113), (278, 273), (284, 131), (291, 118), (74, 115), (81, 125), (82, 127), (83, 129), (85, 137), (86, 139), (222, 260), (169, 253), (171, 263), (172, 265), (173, 267), (174, 277), (175, 279), (223, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 261 then hintsAtPart0[i-241]?.getD [] else (if i < 281 then hintsAtPart1[i-261]?.getD [] else hintsAtPart2[i-281]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (241+i)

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
theorem allSeedsChunk240 : (List.range' 240 1).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 241) : testSeed i = true := by
  have partition : List.range 241 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 1) := by decide +kernel
  have all : (List.range 241).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240]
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
theorem allRupChunk48 : (List.range' 48 4).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 52) : testRup i = true := by
  have partition : List.range 52 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 4) := by decide +kernel
  have all : (List.range 52).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 241 292 allSeeds
  · intro j lo hi
    have check := allRup (j-241) (by omega)
    have e : 241+(j-241) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29953_aux

theorem PEqualNP.Outside.L_lib_29953 :
    let N : List (List ℕ) := [[1, 6], [2, 8], [3, 10], [4, 5], [5, 11], [11, 12], [1, 7], [1, 2], [2, 9], [2, 3], [3, 4], [0, 1], [11, 13], [0, 11]]
    ∀ M : List (List ℕ), M.length = 14 →
      (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 11 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29953_aux.verified M hM
