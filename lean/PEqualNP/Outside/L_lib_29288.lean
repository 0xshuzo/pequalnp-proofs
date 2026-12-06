import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29288_aux
def base : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [16, 17], [5, 6], [18, 19], [20, 21], [8, 9], [9, 10], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5, 17], [4, 5], [6, 7, 19], [6, 7], [7, 8, 21], [7, 8]]
def n : ℕ := 22
def s : ℕ := 6
def t : ℕ := 12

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
  [177, 179],
  [177, 183],
  [177, 193],
  [177, 197],
  [179, 181],
  [179, 191],
  [179, 195],
  [179, 199],
  [179, 205],
  [179, 207],
  [179, 209],
  [179, 213],
  [179, 215],
  [179, 217],
  [179, 219],
  [181, 183],
  [181, 193],
  [181, 197],
  [181, 199],
  [181, 209]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [181, 215],
  [183, 191],
  [183, 193],
  [183, 195],
  [183, 197],
  [183, 199],
  [183, 205],
  [183, 207],
  [183, 209],
  [183, 213],
  [183, 215],
  [183, 217],
  [183, 219],
  [191, 193],
  [191, 197],
  [191, 199],
  [191, 205],
  [191, 209],
  [191, 211],
  [191, 217]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [193, 195],
  [193, 199],
  [193, 205],
  [193, 207],
  [193, 209],
  [193, 213],
  [193, 215],
  [193, 217],
  [193, 219],
  [195, 197],
  [195, 199],
  [195, 205],
  [195, 209],
  [195, 211],
  [195, 217],
  [197, 199],
  [197, 205],
  [197, 207],
  [197, 209],
  [197, 213]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [197, 215],
  [197, 217],
  [197, 219],
  [199, 205],
  [199, 211],
  [199, 213],
  [199, 215],
  [199, 217],
  [199, 219],
  [203, 205],
  [205, 209],
  [205, 211],
  [205, 213],
  [205, 215],
  [205, 217],
  [205, 219],
  [209, 211],
  [209, 215],
  [209, 217],
  [209, 219]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [211, 213],
  [211, 215],
  [211, 219],
  [213, 215],
  [213, 217],
  [215, 217],
  [217, 219],
  [309, 311],
  [309, 313],
  [309, 317],
  [309, 321],
  [309, 329],
  [309, 337],
  [309, 341],
  [309, 347],
  [309, 349],
  [311, 313],
  [311, 317],
  [311, 321],
  [311, 329]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [311, 331],
  [311, 339],
  [311, 343],
  [311, 345],
  [311, 349],
  [313, 317],
  [313, 321],
  [313, 329],
  [313, 331],
  [313, 337],
  [313, 341],
  [313, 347],
  [313, 349],
  [317, 329],
  [317, 331],
  [317, 333],
  [317, 335],
  [317, 337],
  [317, 339],
  [317, 351]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [321, 329],
  [321, 331],
  [321, 333],
  [321, 335],
  [321, 337],
  [321, 339],
  [321, 351],
  [329, 331],
  [329, 339],
  [329, 341],
  [329, 343],
  [329, 347],
  [329, 349],
  [331, 337],
  [331, 341],
  [331, 347],
  [331, 349],
  [331, 351],
  [333, 347],
  [333, 349]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [335, 341],
  [335, 347],
  [335, 349],
  [337, 339],
  [337, 343],
  [337, 347],
  [337, 349],
  [339, 341],
  [339, 347],
  [339, 349],
  [339, 351],
  [343, 351],
  [345, 351],
  [349, 351],
  [399, 401],
  [399, 405],
  [399, 409],
  [399, 413],
  [399, 419],
  [399, 427]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [399, 435],
  [399, 437],
  [401, 421],
  [401, 423],
  [401, 425],
  [401, 431],
  [401, 439],
  [405, 421],
  [405, 423],
  [405, 425],
  [405, 431],
  [405, 439],
  [409, 421],
  [409, 423],
  [409, 425],
  [409, 431],
  [409, 439],
  [413, 421],
  [413, 423],
  [413, 425]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [413, 431],
  [413, 439],
  [419, 421],
  [419, 423],
  [419, 425],
  [419, 431],
  [419, 439],
  [421, 427],
  [421, 435],
  [421, 437],
  [423, 425],
  [423, 427],
  [423, 429],
  [423, 433],
  [423, 435],
  [423, 437],
  [425, 427],
  [425, 431],
  [425, 435],
  [425, 437]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [425, 439],
  [427, 431],
  [427, 439],
  [429, 431],
  [429, 439],
  [431, 433],
  [431, 437],
  [433, 439],
  [437, 439],
  [617, 625],
  [617, 627],
  [617, 629],
  [617, 631],
  [617, 633],
  [617, 635],
  [617, 639],
  [617, 647],
  [617, 649],
  [617, 651],
  [617, 653]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [617, 655],
  [617, 657],
  [617, 659],
  [625, 627],
  [625, 631],
  [625, 635],
  [625, 639],
  [625, 641],
  [625, 643],
  [625, 647],
  [625, 649],
  [625, 651],
  [625, 653],
  [625, 659],
  [627, 631],
  [627, 635],
  [627, 639],
  [627, 641],
  [627, 643],
  [627, 647]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [627, 651],
  [629, 641],
  [629, 643],
  [631, 635],
  [631, 641],
  [631, 643],
  [631, 647],
  [631, 649],
  [631, 651],
  [631, 655],
  [633, 641],
  [633, 643],
  [635, 639],
  [635, 641],
  [635, 643],
  [635, 647],
  [635, 651],
  [635, 653],
  [635, 659],
  [639, 641]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [639, 643],
  [639, 649],
  [639, 655],
  [641, 647],
  [641, 649],
  [641, 651],
  [641, 653],
  [641, 655],
  [641, 657],
  [641, 659],
  [643, 647],
  [643, 649],
  [643, 651],
  [643, 653],
  [643, 655],
  [643, 657],
  [643, 659],
  [647, 649],
  [647, 653],
  [647, 659]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [649, 651],
  [651, 653],
  [651, 659],
  [663, 671],
  [663, 673],
  [663, 675],
  [663, 693],
  [663, 695],
  [663, 697],
  [663, 699],
  [663, 701],
  [671, 673],
  [671, 677],
  [671, 681],
  [671, 687],
  [671, 695],
  [671, 701],
  [673, 675],
  [673, 677],
  [673, 681]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [673, 685],
  [673, 687],
  [673, 689],
  [673, 695],
  [673, 699],
  [673, 703],
  [675, 677],
  [675, 681],
  [675, 687],
  [675, 695],
  [675, 701],
  [677, 685],
  [677, 687],
  [677, 689],
  [677, 693],
  [677, 695],
  [677, 697],
  [677, 699],
  [677, 701],
  [681, 685]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [681, 687],
  [681, 689],
  [681, 693],
  [681, 695],
  [681, 697],
  [681, 699],
  [681, 701],
  [683, 685],
  [683, 687],
  [683, 695],
  [683, 699],
  [683, 701],
  [685, 693],
  [685, 697],
  [685, 701],
  [687, 689],
  [687, 693],
  [687, 697],
  [687, 701],
  [689, 695]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [689, 699],
  [689, 701],
  [693, 695],
  [693, 699],
  [693, 703],
  [695, 697],
  [695, 701],
  [697, 699],
  [697, 701],
  [699, 701],
  [701, 703],
  [749, 751],
  [749, 761],
  [749, 763],
  [749, 765],
  [749, 769],
  [749, 771],
  [749, 777],
  [749, 781],
  [749, 785]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [749, 787],
  [749, 789],
  [749, 791],
  [751, 753],
  [751, 763],
  [751, 767],
  [751, 779],
  [753, 761],
  [753, 763],
  [753, 765],
  [753, 769],
  [753, 771],
  [753, 777],
  [753, 781],
  [753, 785],
  [753, 787],
  [753, 789],
  [753, 791],
  [761, 763],
  [761, 767]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [761, 773],
  [761, 779],
  [761, 791],
  [763, 765],
  [763, 767],
  [763, 769],
  [763, 771],
  [763, 773],
  [763, 775],
  [763, 777],
  [763, 779],
  [763, 781],
  [763, 785],
  [763, 787],
  [763, 789],
  [763, 791],
  [765, 767],
  [765, 779],
  [767, 769],
  [767, 771]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [767, 777],
  [767, 781],
  [767, 785],
  [767, 787],
  [767, 789],
  [767, 791],
  [769, 779],
  [771, 773],
  [771, 779],
  [773, 781],
  [773, 785],
  [773, 787],
  [773, 789],
  [773, 791],
  [775, 785],
  [775, 791],
  [777, 779],
  [779, 781],
  [779, 785],
  [779, 787]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [779, 789],
  [779, 791],
  [781, 791],
  [785, 787],
  [785, 791],
  [789, 791],
  [837, 839],
  [837, 843],
  [837, 853],
  [837, 857],
  [837, 865],
  [837, 869],
  [837, 871],
  [837, 873],
  [837, 877],
  [837, 879],
  [839, 841],
  [839, 845],
  [839, 855],
  [839, 859]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [839, 867],
  [839, 873],
  [841, 853],
  [841, 857],
  [841, 865],
  [841, 873],
  [841, 877],
  [841, 879],
  [843, 855],
  [843, 859],
  [845, 853],
  [845, 857],
  [845, 865],
  [845, 873],
  [845, 877],
  [845, 879],
  [853, 855],
  [853, 859],
  [853, 865],
  [853, 867]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [853, 871],
  [853, 873],
  [853, 877],
  [855, 857],
  [855, 865],
  [855, 869],
  [855, 871],
  [855, 873],
  [855, 877],
  [855, 879],
  [857, 859],
  [857, 867],
  [859, 865],
  [859, 869],
  [859, 871],
  [859, 873],
  [859, 877],
  [859, 879],
  [865, 867],
  [865, 869]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [865, 873],
  [865, 877],
  [865, 879],
  [867, 873],
  [867, 877],
  [867, 879],
  [869, 873],
  [869, 877],
  [871, 879],
  [873, 877],
  [873, 879],
  [877, 879],
  [178, 182, 190, 192, 194, 196, 198, 202, 208, 210, 212, 214, 216, 218],
  [400, 404, 408, 412, 418, 422, 426, 430, 434, 436, 438],
  [308, 312, 316, 320, 328, 330, 334, 338, 346, 348],
  [400, 404, 408, 412, 418, 424, 426, 428, 432, 436],
  [308, 312, 316, 320, 330, 338, 342, 346, 348, 350],
  [308, 312, 316, 320, 330, 338, 342, 344, 348],
  [178, 182, 192, 196, 198, 204, 208, 212, 214, 218],
  [178, 182, 192, 196, 198, 204, 208, 210, 212, 216]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [178, 182, 192, 196, 204, 210, 212, 214, 216],
  [178, 182, 192, 196, 198, 204, 210, 214, 216],
  [398, 420, 422, 424, 624, 626, 628, 630, 632, 634, 638, 646, 648, 650, 652, 654, 656, 658],
  [308, 310, 312, 328, 330, 332, 334, 336, 338, 350, 670, 672, 674, 692, 694, 696, 698, 700],
  [662, 672, 676, 680, 686, 694, 698, 700],
  [662, 672, 676, 680, 682, 688, 692, 696, 700],
  [662, 672, 676, 680, 682, 688, 694, 696, 702],
  [176, 180, 190, 192, 194, 196, 198, 206, 212, 214, 216, 218, 662, 684, 686, 688, 692, 694],
  [616, 626, 630, 634, 640, 642, 648, 652, 658],
  [748, 752, 760, 762, 766, 770, 778, 780, 784, 786, 790],
  [748, 752, 762, 766, 772, 778, 784, 790],
  [748, 752, 762, 766, 772, 774, 778, 786, 790],
  [748, 752, 762, 766, 772, 774, 778, 780, 784, 788],
  [616, 630, 634, 638, 640, 642, 646, 650, 750, 760, 764, 768, 776, 780, 784, 786, 788, 790],
  [308, 310, 316, 320, 328, 330, 336, 340, 346, 348, 626, 630, 640, 642, 646, 650, 652, 658],
  [176, 180, 190, 194, 198, 206, 208, 212, 214, 216, 662, 676, 680, 684, 686, 688, 694, 702],
  [310, 316, 320, 328, 336, 340, 346, 348, 616, 626, 630, 638, 640, 642, 646, 650, 652, 658],
  [616, 634, 640, 642, 646, 650, 750, 760, 762, 764, 768, 770, 776, 780, 784, 786, 788, 790],
  [836, 840, 844, 852, 854, 858, 864, 866, 872, 876, 878],
  [836, 840, 844, 854, 858, 864, 866, 870, 872, 876]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [836, 840, 844, 854, 858, 864, 866, 868, 872, 878],
  [836, 840, 844, 852, 854, 858, 866, 868, 872, 876, 878],
  [624, 626, 640, 642, 646, 648, 650, 654, 836, 838, 852, 854, 856, 858, 864, 872, 876, 878],
  [836, 840, 844, 852, 854, 858, 864, 866, 868, 876, 878],
  [748, 752, 766, 770, 772, 774, 778, 786, 838, 842, 852, 856, 864, 868, 870, 872, 876, 878],
  [399, 422, 426, 430, 434, 436, 438],
  [422, 424, 430, 434, 436, 438, 426, 624, 626, 628, 630, 632, 634, 638, 646, 648, 650, 652, 654, 656, 658],
  [422, 424, 624, 626, 628, 630, 632, 634, 638, 646, 648, 650, 652, 654, 656, 658, 430, 434, 436, 438],
  [785],
  [761],
  [748, 790, 762, 766, 786, 778, 752],
  [853, 840, 844, 854, 858, 864, 866],
  [625, 790, 788, 786, 750, 762, 764, 768, 770, 776, 780],
  [435, 424, 630, 628, 634, 626, 624, 632, 638, 646, 648, 650, 652, 654, 656, 658],
  [422, 424, 630, 628, 634, 626, 624, 632, 638, 646, 648, 650, 652, 654, 656, 658, 430, 438],
  [439],
  [753, 788, 640, 646, 650, 616, 642, 762, 770, 776, 780, 786, 634],
  [779, 788, 640, 646, 650, 616, 642, 762, 770, 776, 780, 786, 634],
  [789],
  [431]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [617, 422, 634, 424, 624, 646, 650],
  [639, 616, 750, 646, 650, 764, 634, 762, 768, 770, 776, 780, 786, 790],
  [643, 422, 634, 424, 624, 638, 646, 650],
  [422, 750, 634, 646, 650, 424, 764, 762, 768, 770, 776, 780, 786, 790],
  [423],
  [765, 778, 762, 790, 786, 780, 752, 770],
  [749, 764, 650, 424, 646, 762, 634, 770, 776, 780, 786, 790],
  [776, 790, 650, 424, 646, 762, 770, 780, 786, 634, 616, 642, 640],
  [790, 640, 762, 786, 770, 650, 424, 646, 634, 616, 642, 780],
  [791],
  [766, 752, 778, 748, 762],
  [839, 878, 852, 854, 858, 864, 836, 876],
  [878, 836, 854, 858, 864, 852, 876, 640, 642, 646, 648, 650, 654, 624, 626, 872],
  [836, 858, 854, 876, 864, 872, 852, 640, 642, 646, 648, 650, 654, 624, 626],
  [331, 340, 316, 310, 320, 346, 348, 616, 626, 630, 638, 640, 642, 646, 650, 652, 658],
  [340, 342, 316, 310, 346, 348, 616, 626, 630, 638, 640, 642, 646, 650, 652, 658, 312, 308, 320, 350],
  [341, 346, 320, 312, 308, 316, 348],
  [346, 348, 320, 312, 308, 316, 310, 616, 626, 630, 638, 640, 642, 646, 650, 652, 658, 350],
  [347, 350, 310, 308, 312, 670, 672, 674, 692, 694, 696, 698, 700],
  [350, 308, 310, 312, 670, 672, 674, 692, 694, 696, 698, 700, 320, 316, 616, 626, 630, 638, 640, 642, 646, 650, 652, 658]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [308, 310, 320, 316, 626, 630, 640, 642, 646, 650, 652, 658, 312, 670, 672, 674, 692, 694, 696, 698, 700, 616, 638],
  [310, 312, 316, 616, 626, 630, 638, 640, 642, 646, 650, 652, 658, 320, 670, 672, 674, 692, 694, 696, 698, 700],
  [312, 316, 320, 616, 626, 630, 638, 640, 642, 646, 650, 652, 658, 670, 672, 674, 692, 694, 696, 698, 700],
  [316, 320, 626, 630, 640, 642, 646, 650, 652, 658, 616, 638, 670, 672, 674, 692, 694, 696, 698, 700],
  [213],
  [673, 180, 194, 198, 206, 208, 214, 176, 190, 216],
  [688, 684, 194, 198, 206, 208, 214, 176, 190, 216, 662, 680, 686, 676, 694, 180, 196, 218, 192],
  [689, 676, 662, 680, 686, 694, 672],
  [676, 686, 680, 694, 194, 198, 206, 208, 214, 176, 190, 216, 662, 180, 196, 218, 192],
  [686, 680, 190, 194, 196, 198, 206, 214, 176, 218, 192, 216, 662, 694, 180, 208],
  [680, 662, 694, 190, 194, 196, 198, 206, 214, 176, 218, 192, 216, 180, 208],
  [662, 694, 190, 194, 196, 198, 206, 214, 176, 218, 192, 216, 180, 208],
  [767, 762, 646, 650, 640, 616, 634, 642],
  [425],
  [316, 328, 630, 652, 670, 642, 646, 650, 640, 626, 616, 638, 658, 672, 674, 692, 694, 696, 698, 700],
  [328, 630, 672, 674, 692, 694, 696, 698, 700, 670, 652, 642, 646, 650, 640, 626, 616, 638, 658],
  [635, 616, 640, 642, 646, 650, 672, 674, 692, 694, 696, 698, 700, 670],
  [205],
  [196, 192, 182, 214, 198, 178, 216],
  [195]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [191],
  [219],
  [781],
  [651],
  [699],
  [787],
  [647],
  [762, 616, 640, 642, 634],
  [859, 766, 778, 770, 748, 774, 772, 752],
  [837, 842, 778, 770, 748, 774, 772, 752, 852, 766, 864, 872, 876, 878],
  [877],
  [853],
  [643],
  [631, 640, 872, 836, 858, 854, 864, 624],
  [640, 836, 764, 768, 776, 750, 872, 634, 858, 854, 864, 624],
  [641],
  [872, 854, 634, 864, 624],
  [854, 864, 634, 624],
  [864, 634, 624],
  [634, 624]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [671],
  [677, 635],
  [675],
  [662, 680, 672, 676, 694, 700],
  [663, 635],
  [635, 700, 672, 694],
  [634],
  [672, 694],
  [197, 673],
  [181],
  [183],
  [192, 198, 214, 196, 216],
  [672],
  [198, 216, 214],
  [216, 214],
  [214],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 300 then (if i < 140 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 100 then (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []) else (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []))) else (if i < 220 then (if i < 180 then (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD []) else (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD [])) else (if i < 260 then (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD []) else (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD [])))) else (if i < 460 then (if i < 380 then (if i < 340 then (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD []) else (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD [])) else (if i < 420 then (if i < 400 then rowsAtPart19[i-380]?.getD [] else rowsAtPart20[i-400]?.getD []) else (if i < 440 then rowsAtPart21[i-420]?.getD [] else rowsAtPart22[i-440]?.getD []))) else (if i < 540 then (if i < 500 then (if i < 480 then rowsAtPart23[i-460]?.getD [] else rowsAtPart24[i-480]?.getD []) else (if i < 520 then rowsAtPart25[i-500]?.getD [] else rowsAtPart26[i-520]?.getD [])) else (if i < 580 then (if i < 560 then rowsAtPart27[i-540]?.getD [] else rowsAtPart28[i-560]?.getD []) else (if i < 600 then rowsAtPart29[i-580]?.getD [] else rowsAtPart30[i-600]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 4, 0, 1),
  (1, 4, 0, 3),
  (1, 4, 0, 8),
  (1, 4, 0, 10),
  (1, 4, 1, 2),
  (1, 4, 1, 7),
  (1, 4, 1, 9),
  (1, 4, 1, 11),
  (1, 4, 1, 14),
  (1, 4, 1, 15),
  (1, 4, 1, 16),
  (1, 4, 1, 18),
  (1, 4, 1, 19),
  (1, 4, 1, 20),
  (1, 4, 1, 21),
  (1, 4, 2, 3),
  (1, 4, 2, 8),
  (1, 4, 2, 10),
  (1, 4, 2, 11),
  (1, 4, 2, 16)
]

def keysAtPart1 : Array (Key) := #[
  (1, 4, 2, 19),
  (1, 4, 3, 7),
  (1, 4, 3, 8),
  (1, 4, 3, 9),
  (1, 4, 3, 10),
  (1, 4, 3, 11),
  (1, 4, 3, 14),
  (1, 4, 3, 15),
  (1, 4, 3, 16),
  (1, 4, 3, 18),
  (1, 4, 3, 19),
  (1, 4, 3, 20),
  (1, 4, 3, 21),
  (1, 4, 7, 8),
  (1, 4, 7, 10),
  (1, 4, 7, 11),
  (1, 4, 7, 14),
  (1, 4, 7, 16),
  (1, 4, 7, 17),
  (1, 4, 7, 20)
]

def keysAtPart2 : Array (Key) := #[
  (1, 4, 8, 9),
  (1, 4, 8, 11),
  (1, 4, 8, 14),
  (1, 4, 8, 15),
  (1, 4, 8, 16),
  (1, 4, 8, 18),
  (1, 4, 8, 19),
  (1, 4, 8, 20),
  (1, 4, 8, 21),
  (1, 4, 9, 10),
  (1, 4, 9, 11),
  (1, 4, 9, 14),
  (1, 4, 9, 16),
  (1, 4, 9, 17),
  (1, 4, 9, 20),
  (1, 4, 10, 11),
  (1, 4, 10, 14),
  (1, 4, 10, 15),
  (1, 4, 10, 16),
  (1, 4, 10, 18)
]

def keysAtPart3 : Array (Key) := #[
  (1, 4, 10, 19),
  (1, 4, 10, 20),
  (1, 4, 10, 21),
  (1, 4, 11, 14),
  (1, 4, 11, 17),
  (1, 4, 11, 18),
  (1, 4, 11, 19),
  (1, 4, 11, 20),
  (1, 4, 11, 21),
  (1, 4, 13, 14),
  (1, 4, 14, 16),
  (1, 4, 14, 17),
  (1, 4, 14, 18),
  (1, 4, 14, 19),
  (1, 4, 14, 20),
  (1, 4, 14, 21),
  (1, 4, 16, 17),
  (1, 4, 16, 19),
  (1, 4, 16, 20),
  (1, 4, 16, 21)
]

def keysAtPart4 : Array (Key) := #[
  (1, 4, 17, 18),
  (1, 4, 17, 19),
  (1, 4, 17, 21),
  (1, 4, 18, 19),
  (1, 4, 18, 20),
  (1, 4, 19, 20),
  (1, 4, 20, 21),
  (1, 7, 0, 1),
  (1, 7, 0, 2),
  (1, 7, 0, 4),
  (1, 7, 0, 6),
  (1, 7, 0, 10),
  (1, 7, 0, 14),
  (1, 7, 0, 16),
  (1, 7, 0, 19),
  (1, 7, 0, 20),
  (1, 7, 1, 2),
  (1, 7, 1, 4),
  (1, 7, 1, 6),
  (1, 7, 1, 10)
]

def keysAtPart5 : Array (Key) := #[
  (1, 7, 1, 11),
  (1, 7, 1, 15),
  (1, 7, 1, 17),
  (1, 7, 1, 18),
  (1, 7, 1, 20),
  (1, 7, 2, 4),
  (1, 7, 2, 6),
  (1, 7, 2, 10),
  (1, 7, 2, 11),
  (1, 7, 2, 14),
  (1, 7, 2, 16),
  (1, 7, 2, 19),
  (1, 7, 2, 20),
  (1, 7, 4, 10),
  (1, 7, 4, 11),
  (1, 7, 4, 12),
  (1, 7, 4, 13),
  (1, 7, 4, 14),
  (1, 7, 4, 15),
  (1, 7, 4, 21)
]

def keysAtPart6 : Array (Key) := #[
  (1, 7, 6, 10),
  (1, 7, 6, 11),
  (1, 7, 6, 12),
  (1, 7, 6, 13),
  (1, 7, 6, 14),
  (1, 7, 6, 15),
  (1, 7, 6, 21),
  (1, 7, 10, 11),
  (1, 7, 10, 15),
  (1, 7, 10, 16),
  (1, 7, 10, 17),
  (1, 7, 10, 19),
  (1, 7, 10, 20),
  (1, 7, 11, 14),
  (1, 7, 11, 16),
  (1, 7, 11, 19),
  (1, 7, 11, 20),
  (1, 7, 11, 21),
  (1, 7, 12, 19),
  (1, 7, 12, 20)
]

def keysAtPart7 : Array (Key) := #[
  (1, 7, 13, 16),
  (1, 7, 13, 19),
  (1, 7, 13, 20),
  (1, 7, 14, 15),
  (1, 7, 14, 17),
  (1, 7, 14, 19),
  (1, 7, 14, 20),
  (1, 7, 15, 16),
  (1, 7, 15, 19),
  (1, 7, 15, 20),
  (1, 7, 15, 21),
  (1, 7, 17, 21),
  (1, 7, 18, 21),
  (1, 7, 20, 21),
  (1, 9, 1, 2),
  (1, 9, 1, 4),
  (1, 9, 1, 6),
  (1, 9, 1, 8),
  (1, 9, 1, 11),
  (1, 9, 1, 15)
]

def keysAtPart8 : Array (Key) := #[
  (1, 9, 1, 19),
  (1, 9, 1, 20),
  (1, 9, 2, 12),
  (1, 9, 2, 13),
  (1, 9, 2, 14),
  (1, 9, 2, 17),
  (1, 9, 2, 21),
  (1, 9, 4, 12),
  (1, 9, 4, 13),
  (1, 9, 4, 14),
  (1, 9, 4, 17),
  (1, 9, 4, 21),
  (1, 9, 6, 12),
  (1, 9, 6, 13),
  (1, 9, 6, 14),
  (1, 9, 6, 17),
  (1, 9, 6, 21),
  (1, 9, 8, 12),
  (1, 9, 8, 13),
  (1, 9, 8, 14)
]

def keysAtPart9 : Array (Key) := #[
  (1, 9, 8, 17),
  (1, 9, 8, 21),
  (1, 9, 11, 12),
  (1, 9, 11, 13),
  (1, 9, 11, 14),
  (1, 9, 11, 17),
  (1, 9, 11, 21),
  (1, 9, 12, 15),
  (1, 9, 12, 19),
  (1, 9, 12, 20),
  (1, 9, 13, 14),
  (1, 9, 13, 15),
  (1, 9, 13, 16),
  (1, 9, 13, 18),
  (1, 9, 13, 19),
  (1, 9, 13, 20),
  (1, 9, 14, 15),
  (1, 9, 14, 17),
  (1, 9, 14, 19),
  (1, 9, 14, 20)
]

def keysAtPart10 : Array (Key) := #[
  (1, 9, 14, 21),
  (1, 9, 15, 17),
  (1, 9, 15, 21),
  (1, 9, 16, 17),
  (1, 9, 16, 21),
  (1, 9, 17, 18),
  (1, 9, 17, 20),
  (1, 9, 18, 21),
  (1, 9, 20, 21),
  (1, 14, 0, 4),
  (1, 14, 0, 5),
  (1, 14, 0, 6),
  (1, 14, 0, 7),
  (1, 14, 0, 8),
  (1, 14, 0, 9),
  (1, 14, 0, 11),
  (1, 14, 0, 15),
  (1, 14, 0, 16),
  (1, 14, 0, 17),
  (1, 14, 0, 18)
]

def keysAtPart11 : Array (Key) := #[
  (1, 14, 0, 19),
  (1, 14, 0, 20),
  (1, 14, 0, 21),
  (1, 14, 4, 5),
  (1, 14, 4, 7),
  (1, 14, 4, 9),
  (1, 14, 4, 11),
  (1, 14, 4, 12),
  (1, 14, 4, 13),
  (1, 14, 4, 15),
  (1, 14, 4, 16),
  (1, 14, 4, 17),
  (1, 14, 4, 18),
  (1, 14, 4, 21),
  (1, 14, 5, 7),
  (1, 14, 5, 9),
  (1, 14, 5, 11),
  (1, 14, 5, 12),
  (1, 14, 5, 13),
  (1, 14, 5, 15)
]

def keysAtPart12 : Array (Key) := #[
  (1, 14, 5, 17),
  (1, 14, 6, 12),
  (1, 14, 6, 13),
  (1, 14, 7, 9),
  (1, 14, 7, 12),
  (1, 14, 7, 13),
  (1, 14, 7, 15),
  (1, 14, 7, 16),
  (1, 14, 7, 17),
  (1, 14, 7, 19),
  (1, 14, 8, 12),
  (1, 14, 8, 13),
  (1, 14, 9, 11),
  (1, 14, 9, 12),
  (1, 14, 9, 13),
  (1, 14, 9, 15),
  (1, 14, 9, 17),
  (1, 14, 9, 18),
  (1, 14, 9, 21),
  (1, 14, 11, 12)
]

def keysAtPart13 : Array (Key) := #[
  (1, 14, 11, 13),
  (1, 14, 11, 16),
  (1, 14, 11, 19),
  (1, 14, 12, 15),
  (1, 14, 12, 16),
  (1, 14, 12, 17),
  (1, 14, 12, 18),
  (1, 14, 12, 19),
  (1, 14, 12, 20),
  (1, 14, 12, 21),
  (1, 14, 13, 15),
  (1, 14, 13, 16),
  (1, 14, 13, 17),
  (1, 14, 13, 18),
  (1, 14, 13, 19),
  (1, 14, 13, 20),
  (1, 14, 13, 21),
  (1, 14, 15, 16),
  (1, 14, 15, 18),
  (1, 14, 15, 21)
]

def keysAtPart14 : Array (Key) := #[
  (1, 14, 16, 17),
  (1, 14, 17, 18),
  (1, 14, 17, 21),
  (1, 15, 1, 5),
  (1, 15, 1, 6),
  (1, 15, 1, 7),
  (1, 15, 1, 16),
  (1, 15, 1, 17),
  (1, 15, 1, 18),
  (1, 15, 1, 19),
  (1, 15, 1, 20),
  (1, 15, 5, 6),
  (1, 15, 5, 8),
  (1, 15, 5, 10),
  (1, 15, 5, 13),
  (1, 15, 5, 17),
  (1, 15, 5, 20),
  (1, 15, 6, 7),
  (1, 15, 6, 8),
  (1, 15, 6, 10)
]

def keysAtPart15 : Array (Key) := #[
  (1, 15, 6, 12),
  (1, 15, 6, 13),
  (1, 15, 6, 14),
  (1, 15, 6, 17),
  (1, 15, 6, 19),
  (1, 15, 6, 21),
  (1, 15, 7, 8),
  (1, 15, 7, 10),
  (1, 15, 7, 13),
  (1, 15, 7, 17),
  (1, 15, 7, 20),
  (1, 15, 8, 12),
  (1, 15, 8, 13),
  (1, 15, 8, 14),
  (1, 15, 8, 16),
  (1, 15, 8, 17),
  (1, 15, 8, 18),
  (1, 15, 8, 19),
  (1, 15, 8, 20),
  (1, 15, 10, 12)
]

def keysAtPart16 : Array (Key) := #[
  (1, 15, 10, 13),
  (1, 15, 10, 14),
  (1, 15, 10, 16),
  (1, 15, 10, 17),
  (1, 15, 10, 18),
  (1, 15, 10, 19),
  (1, 15, 10, 20),
  (1, 15, 11, 12),
  (1, 15, 11, 13),
  (1, 15, 11, 17),
  (1, 15, 11, 19),
  (1, 15, 11, 20),
  (1, 15, 12, 16),
  (1, 15, 12, 18),
  (1, 15, 12, 20),
  (1, 15, 13, 14),
  (1, 15, 13, 16),
  (1, 15, 13, 18),
  (1, 15, 13, 20),
  (1, 15, 14, 17)
]

def keysAtPart17 : Array (Key) := #[
  (1, 15, 14, 19),
  (1, 15, 14, 20),
  (1, 15, 16, 17),
  (1, 15, 16, 19),
  (1, 15, 16, 21),
  (1, 15, 17, 18),
  (1, 15, 17, 20),
  (1, 15, 18, 19),
  (1, 15, 18, 20),
  (1, 15, 19, 20),
  (1, 15, 20, 21),
  (1, 17, 0, 1),
  (1, 17, 0, 6),
  (1, 17, 0, 7),
  (1, 17, 0, 8),
  (1, 17, 0, 10),
  (1, 17, 0, 11),
  (1, 17, 0, 14),
  (1, 17, 0, 16),
  (1, 17, 0, 18)
]

def keysAtPart18 : Array (Key) := #[
  (1, 17, 0, 19),
  (1, 17, 0, 20),
  (1, 17, 0, 21),
  (1, 17, 1, 2),
  (1, 17, 1, 7),
  (1, 17, 1, 9),
  (1, 17, 1, 15),
  (1, 17, 2, 6),
  (1, 17, 2, 7),
  (1, 17, 2, 8),
  (1, 17, 2, 10),
  (1, 17, 2, 11),
  (1, 17, 2, 14),
  (1, 17, 2, 16),
  (1, 17, 2, 18),
  (1, 17, 2, 19),
  (1, 17, 2, 20),
  (1, 17, 2, 21),
  (1, 17, 6, 7),
  (1, 17, 6, 9)
]

def keysAtPart19 : Array (Key) := #[
  (1, 17, 6, 12),
  (1, 17, 6, 15),
  (1, 17, 6, 21),
  (1, 17, 7, 8),
  (1, 17, 7, 9),
  (1, 17, 7, 10),
  (1, 17, 7, 11),
  (1, 17, 7, 12),
  (1, 17, 7, 13),
  (1, 17, 7, 14),
  (1, 17, 7, 15),
  (1, 17, 7, 16),
  (1, 17, 7, 18),
  (1, 17, 7, 19),
  (1, 17, 7, 20),
  (1, 17, 7, 21),
  (1, 17, 8, 9),
  (1, 17, 8, 15),
  (1, 17, 9, 10),
  (1, 17, 9, 11)
]

def keysAtPart20 : Array (Key) := #[
  (1, 17, 9, 14),
  (1, 17, 9, 16),
  (1, 17, 9, 18),
  (1, 17, 9, 19),
  (1, 17, 9, 20),
  (1, 17, 9, 21),
  (1, 17, 10, 15),
  (1, 17, 11, 12),
  (1, 17, 11, 15),
  (1, 17, 12, 16),
  (1, 17, 12, 18),
  (1, 17, 12, 19),
  (1, 17, 12, 20),
  (1, 17, 12, 21),
  (1, 17, 13, 18),
  (1, 17, 13, 21),
  (1, 17, 14, 15),
  (1, 17, 15, 16),
  (1, 17, 15, 18),
  (1, 17, 15, 19)
]

def keysAtPart21 : Array (Key) := #[
  (1, 17, 15, 20),
  (1, 17, 15, 21),
  (1, 17, 16, 21),
  (1, 17, 18, 19),
  (1, 17, 18, 21),
  (1, 17, 20, 21),
  (1, 19, 0, 1),
  (1, 19, 0, 3),
  (1, 19, 0, 8),
  (1, 19, 0, 10),
  (1, 19, 0, 14),
  (1, 19, 0, 16),
  (1, 19, 0, 17),
  (1, 19, 0, 18),
  (1, 19, 0, 20),
  (1, 19, 0, 21),
  (1, 19, 1, 2),
  (1, 19, 1, 4),
  (1, 19, 1, 9),
  (1, 19, 1, 11)
]

def keysAtPart22 : Array (Key) := #[
  (1, 19, 1, 15),
  (1, 19, 1, 18),
  (1, 19, 2, 8),
  (1, 19, 2, 10),
  (1, 19, 2, 14),
  (1, 19, 2, 18),
  (1, 19, 2, 20),
  (1, 19, 2, 21),
  (1, 19, 3, 9),
  (1, 19, 3, 11),
  (1, 19, 4, 8),
  (1, 19, 4, 10),
  (1, 19, 4, 14),
  (1, 19, 4, 18),
  (1, 19, 4, 20),
  (1, 19, 4, 21),
  (1, 19, 8, 9),
  (1, 19, 8, 11),
  (1, 19, 8, 14),
  (1, 19, 8, 15)
]

def keysAtPart23 : Array (Key) := #[
  (1, 19, 8, 17),
  (1, 19, 8, 18),
  (1, 19, 8, 20),
  (1, 19, 9, 10),
  (1, 19, 9, 14),
  (1, 19, 9, 16),
  (1, 19, 9, 17),
  (1, 19, 9, 18),
  (1, 19, 9, 20),
  (1, 19, 9, 21),
  (1, 19, 10, 11),
  (1, 19, 10, 15),
  (1, 19, 11, 14),
  (1, 19, 11, 16),
  (1, 19, 11, 17),
  (1, 19, 11, 18),
  (1, 19, 11, 20),
  (1, 19, 11, 21),
  (1, 19, 14, 15),
  (1, 19, 14, 16)
]

def keysAtPart24 : Array (Key) := #[
  (1, 19, 14, 18),
  (1, 19, 14, 20),
  (1, 19, 14, 21),
  (1, 19, 15, 18),
  (1, 19, 15, 20),
  (1, 19, 15, 21),
  (1, 19, 16, 18),
  (1, 19, 16, 20),
  (1, 19, 17, 21),
  (1, 19, 18, 20),
  (1, 19, 18, 21),
  (1, 19, 20, 21),
  (2, 4141034, 0, 0),
  (2, 3845461, 0, 0),
  (2, 1617749, 0, 0),
  (2, 1428821, 0, 0),
  (2, 3836757, 0, 0),
  (2, 1477461, 0, 0),
  (2, 2968938, 0, 0),
  (2, 1527146, 0, 0)
]

def keysAtPart25 : Array (Key) := #[
  (2, 1983850, 0, 0),
  (2, 1723754, 0, 0),
  (2, 4164604, 0, 0),
  (2, 2031864, 0, 0),
  (2, 1713498, 0, 0),
  (2, 1396058, 0, 0),
  (2, 2510170, 0, 0),
  (2, 3968997, 0, 0),
  (2, 1756498, 0, 0),
  (2, 2984693, 0, 0),
  (2, 1797450, 0, 0),
  (2, 1527114, 0, 0),
  (2, 2772298, 0, 0),
  (2, 4015474, 0, 0),
  (2, 1658707, 0, 0),
  (2, 1936101, 0, 0),
  (2, 1656658, 0, 0),
  (2, 4017650, 0, 0),
  (2, 3460053, 0, 0),
  (2, 1493717, 0, 0)
]

def keysAtPart26 : Array (Key) := #[
  (2, 2476757, 0, 0),
  (2, 3509205, 0, 0),
  (2, 3428291, 0, 0),
  (2, 3263445, 0, 0),
  (2, 3622346, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 260 then (if i < 120 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)))) else (if i < 180 then (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))) else (if i < 220 then (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0)) else (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0))))) else (if i < 400 then (if i < 320 then (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else keysAtPart15[i-300]?.getD (3,0,0,0))) else (if i < 360 then (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else keysAtPart17[i-340]?.getD (3,0,0,0)) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0)))) else (if i < 460 then (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else (if i < 440 then keysAtPart21[i-420]?.getD (3,0,0,0) else keysAtPart22[i-440]?.getD (3,0,0,0))) else (if i < 500 then (if i < 480 then keysAtPart23[i-460]?.getD (3,0,0,0) else keysAtPart24[i-480]?.getD (3,0,0,0)) else (if i < 520 then keysAtPart25[i-500]?.getD (3,0,0,0) else keysAtPart26[i-520]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(154, 401), (155, 405), (156, 409), (157, 413), (158, 419), (493, 0)],
  [(525, 399), (502, 420), (162, 401), (167, 405), (172, 409), (177, 413), (182, 419), (493, 0)],
  [(526, 426), (159, 399), (187, 421), (502, 0)],
  [(359, 749), (374, 753), (392, 763), (402, 767), (410, 773), (414, 775), (418, 779), (423, 787), (424, 791), (511, 0)],
  [(528, 785), (352, 749), (367, 753), (378, 763), (379, 767), (380, 773), (381, 779), (382, 791), (510, 0)],
  [(528, 785), (529, 761), (510, 772), (407, 771), (409, 781), (509, 0)],
  [(428, 837), (460, 871), (461, 873), (462, 877), (519, 0)],
  [(528, 785), (529, 761), (209, 617), (224, 631), (225, 635), (226, 639), (227, 641), (228, 643), (229, 647), (231, 651), (513, 0)],
  [(160, 399), (188, 421), (194, 423), (502, 0)],
  [(533, 435), (527, 436), (161, 399), (189, 421), (502, 0)],
  [(166, 401), (171, 405), (176, 409), (181, 413), (186, 419), (200, 425), (202, 427), (204, 429), (207, 433), (208, 437), (495, 0)],
  [(528, 785), (529, 761), (363, 751), (369, 765), (370, 769), (377, 791), (517, 0)],
  [(528, 785), (529, 761), (366, 751), (397, 765), (406, 769), (421, 791), (517, 0)],
  [(528, 785), (361, 749), (376, 753), (394, 763), (404, 767), (412, 773), (420, 779), (425, 791), (510, 0)],
  [(165, 401), (170, 405), (175, 409), (180, 413), (185, 419), (197, 425), (201, 427), (203, 429), (205, 433), (206, 437), (495, 0)],
  [(535, 439), (539, 431), (210, 627), (211, 629), (212, 631), (213, 633), (215, 639), (217, 649), (219, 653), (220, 655), (221, 657), (222, 659), (534, 0)],
  [(528, 785), (529, 761), (538, 789), (259, 641), (260, 643), (517, 0)],
  [(535, 439), (539, 431), (238, 627), (242, 629), (245, 631), (251, 633), (271, 649), (273, 653), (274, 655), (275, 657), (276, 659), (534, 0)],
  [(528, 785), (529, 761), (535, 439), (538, 789), (539, 431), (532, 625), (540, 617), (541, 639), (542, 643), (517, 640), (237, 627), (241, 629), (244, 631), (250, 633), (264, 649), (266, 653), (267, 655), (268, 657), (269, 659), (534, 0)],
  [(163, 401), (168, 405), (173, 409), (178, 413), (183, 419), (190, 425), (191, 427), (192, 429), (193, 433), (195, 437), (495, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(528, 785), (529, 761), (354, 749), (396, 767), (509, 0)],
  [(544, 423), (351, 751), (355, 769), (543, 0)],
  [(528, 785), (529, 761), (538, 789), (536, 753), (537, 779), (545, 765), (546, 749), (509, 766), (365, 751), (398, 769), (517, 0)],
  [(528, 785), (529, 761), (547, 776), (357, 749), (372, 753), (400, 767), (416, 779), (509, 0)],
  [(528, 785), (538, 789), (362, 749), (377, 753), (395, 763), (405, 767), (413, 773), (415, 775), (421, 779), (422, 781), (512, 0)],
  [(528, 785), (549, 791), (510, 772), (530, 786), (411, 0)],
  [(436, 841), (437, 845), (440, 867), (441, 873), (518, 0)],
  [(551, 839), (522, 856), (443, 841), (451, 845), (471, 867), (518, 0)],
  [(552, 878), (447, 841), (455, 845), (485, 867), (488, 871), (519, 0)],
  [(127, 329), (133, 337), (516, 0)],
  [(554, 331), (496, 338), (128, 329), (143, 337), (514, 0)],
  [(129, 329), (134, 331), (140, 335), (147, 339), (494, 0)],
  [(556, 341), (554, 331), (555, 342), (130, 329), (144, 337), (514, 0)],
  [(131, 329), (135, 331), (138, 333), (141, 335), (145, 337), (148, 339), (503, 0)],
  [(558, 347), (557, 348), (132, 329), (136, 331), (139, 333), (142, 335), (146, 337), (149, 339), (503, 0)],
  [(559, 350), (137, 331), (150, 339), (151, 343), (152, 345), (153, 349), (497, 0)],
  [(560, 308), (91, 329), (92, 337), (93, 341), (94, 347), (95, 349), (516, 0)],
  [(561, 310), (87, 309), (100, 331), (101, 339), (102, 343), (103, 345), (104, 349), (497, 0)],
  [(562, 312), (88, 309), (96, 311), (107, 329), (108, 331), (109, 337), (110, 341), (111, 347), (112, 349), (514, 0)],
  [(11, 179), (29, 183), (45, 193), (59, 197), (65, 199), (72, 205), (80, 211), (83, 215), (84, 217), (501, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(564, 213), (284, 663), (298, 677), (299, 681), (300, 685), (301, 687), (302, 689), (303, 695), (305, 703), (515, 0)],
  [(564, 213), (507, 692), (515, 702), (344, 0)],
  [(340, 699), (341, 701), (504, 0)],
  [(565, 673), (567, 689), (566, 684), (327, 683), (332, 693), (333, 697), (334, 701), (505, 0)],
  [(564, 213), (568, 676), (311, 685), (313, 689), (314, 693), (507, 0)],
  [(565, 673), (569, 686), (312, 677), (328, 683), (335, 689), (336, 693), (337, 697), (338, 701), (505, 0)],
  [(564, 213), (570, 680), (319, 685), (320, 687), (321, 689), (322, 693), (507, 0)],
  [(528, 785), (529, 761), (538, 789), (549, 791), (365, 751), (396, 765), (398, 769), (399, 771), (400, 777), (401, 781), (403, 787), (517, 0)],
  [(535, 439), (539, 431), (544, 423), (164, 401), (169, 405), (174, 409), (179, 413), (184, 419), (196, 427), (198, 435), (199, 437), (493, 0)],
  [(563, 320), (90, 309), (98, 311), (106, 313), (121, 331), (122, 333), (123, 335), (124, 337), (125, 339), (126, 351), (503, 0)],
  [(574, 316), (89, 309), (97, 311), (105, 313), (114, 331), (115, 333), (116, 335), (117, 337), (118, 339), (119, 351), (503, 0)],
  [(235, 627), (243, 631), (252, 639), (257, 653), (258, 659), (575, 328), (91, 309), (99, 311), (107, 313), (113, 317), (120, 321), (560, 0)],
  [(564, 213), (8, 179), (26, 183), (36, 191), (42, 193), (51, 195), (56, 197), (63, 199), (69, 203), (70, 209), (71, 211), (73, 215), (74, 217), (75, 219), (492, 0)],
  [(564, 213), (577, 205), (500, 210), (76, 209), (82, 219), (498, 0)],
  [(564, 213), (577, 205), (6, 179), (23, 183), (40, 193), (49, 197), (50, 199), (52, 209), (53, 211), (54, 217), (499, 0)],
  [(564, 213), (577, 205), (5, 179), (21, 183), (33, 193), (34, 197), (35, 199), (37, 209), (38, 211), (39, 217), (499, 0)],
  [(564, 213), (577, 205), (14, 179), (32, 183), (48, 193), (62, 197), (68, 199), (79, 209), (82, 211), (86, 217), (499, 0)],
  [(358, 749), (373, 753), (391, 763), (401, 767), (417, 779), (550, 0)],
  [(218, 617), (240, 627), (248, 631), (256, 635), (265, 641), (272, 643), (280, 649), (281, 653), (282, 659), (508, 0)],
  [(289, 663), (304, 673), (317, 677), (325, 681), (330, 683), (340, 689), (343, 693), (347, 697), (349, 701), (505, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(360, 749), (375, 753), (393, 763), (403, 767), (419, 779), (550, 0)],
  [(216, 617), (239, 627), (246, 631), (255, 635), (263, 641), (270, 643), (277, 649), (278, 653), (279, 659), (508, 0)],
  [(549, 791), (573, 425), (582, 781), (583, 651), (585, 787), (586, 647), (548, 770), (572, 767), (356, 749), (371, 753), (408, 779), (530, 0)],
  [(585, 787), (439, 839), (449, 843), (457, 853), (470, 857), (472, 865), (473, 869), (474, 871), (475, 873), (476, 877), (477, 879), (524, 0)],
  [(585, 787), (426, 839), (429, 857), (431, 869), (432, 871), (524, 0)],
  [(434, 837), (446, 841), (454, 845), (468, 855), (476, 859), (481, 865), (484, 867), (487, 869), (489, 873), (491, 879), (520, 0)],
  [(442, 841), (450, 845), (456, 855), (457, 859), (458, 865), (459, 867), (531, 0)],
  [(544, 423), (573, 425), (583, 651), (586, 647), (228, 625), (254, 635), (260, 639), (542, 0)],
  [(583, 651), (586, 647), (590, 877), (591, 853), (592, 643), (234, 627), (247, 649), (249, 655), (553, 0)],
  [(528, 785), (529, 761), (538, 789), (544, 423), (549, 791), (573, 425), (582, 781), (583, 651), (585, 787), (586, 647), (590, 877), (591, 853), (592, 643), (593, 631), (540, 617), (513, 638), (236, 627), (261, 649), (262, 655), (553, 0)],
  [(535, 439), (539, 431), (544, 423), (573, 425), (583, 651), (586, 647), (227, 625), (237, 627), (241, 629), (244, 631), (250, 633), (253, 635), (259, 639), (264, 649), (266, 653), (267, 655), (268, 657), (269, 659), (534, 0)],
  [(544, 423), (573, 425), (583, 651), (586, 647), (590, 877), (591, 853), (592, 643), (595, 641), (540, 617), (587, 762), (353, 749), (364, 751), (368, 753), (383, 765), (384, 767), (385, 769), (386, 771), (387, 773), (388, 775), (389, 777), (390, 779), (588, 859), (594, 836), (427, 843), (435, 879), (589, 0)],
  [(590, 877), (591, 853), (596, 872), (433, 837), (445, 841), (453, 845), (475, 859), (483, 867), (486, 869), (490, 879), (523, 0)],
  [(544, 423), (573, 425), (583, 651), (585, 787), (586, 647), (590, 877), (591, 853), (592, 643), (595, 641), (597, 854), (540, 617), (438, 839), (448, 843), (463, 857), (465, 869), (466, 871), (467, 873), (469, 879), (587, 762), (353, 749), (368, 753), (384, 767), (386, 771), (387, 773), (388, 775), (390, 779), (524, 0)],
  [(590, 877), (591, 853), (598, 864), (430, 837), (444, 841), (452, 845), (464, 855), (472, 859), (478, 867), (479, 869), (480, 873), (482, 879), (521, 0)],
  [(584, 699), (283, 663), (291, 673), (292, 677), (293, 681), (294, 687), (295, 695), (296, 701), (504, 0)],
  [(583, 651), (584, 699), (586, 647), (592, 643), (595, 641), (600, 671), (298, 673), (306, 675), (314, 693), (315, 695), (316, 697), (318, 701), (214, 617), (576, 0)],
  [(584, 699), (285, 663), (297, 673), (306, 677), (307, 681), (308, 687), (309, 695), (310, 701), (504, 0)],
  [(584, 699), (504, 686), (328, 683), (335, 689), (336, 693), (337, 697), (505, 0)],
  [(583, 651), (584, 699), (586, 647), (592, 643), (595, 641), (600, 671), (602, 675), (284, 673), (286, 693), (287, 695), (288, 697), (290, 701), (214, 617), (576, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(583, 651), (584, 699), (586, 647), (592, 643), (595, 641), (600, 671), (602, 675), (214, 617), (601, 677), (604, 663), (603, 680), (322, 693), (324, 697), (576, 0)],
  [(592, 643), (595, 641), (599, 624), (209, 617), (223, 627), (224, 631), (230, 649), (232, 653), (233, 659), (508, 0)],
  [(606, 634), (601, 677), (604, 663), (605, 700), (326, 681), (331, 683), (341, 689), (348, 697), (350, 703), (506, 0)],
  [(579, 195), (580, 191), (3, 177), (17, 181), (55, 199), (57, 207), (58, 209), (60, 215), (61, 217), (565, 0)],
  [(564, 213), (577, 205), (581, 219), (4, 179), (15, 183), (16, 193), (17, 197), (18, 199), (19, 209), (20, 215), (498, 0)],
  [(579, 195), (580, 191), (581, 219), (606, 634), (609, 181), (1, 177), (22, 193), (24, 197), (25, 199), (27, 207), (28, 209), (30, 215), (31, 217), (601, 677), (604, 663), (565, 673), (571, 694), (323, 681), (329, 683), (339, 689), (342, 693), (345, 697), (346, 701), (505, 0)],
  [(579, 195), (580, 191), (581, 219), (606, 634), (609, 181), (610, 183), (601, 677), (604, 663), (578, 178), (0, 177), (9, 207), (10, 209), (565, 673), (571, 694), (323, 681), (329, 683), (339, 689), (342, 693), (345, 697), (346, 701), (505, 0)],
  [(606, 634), (607, 694), (601, 677), (604, 663), (323, 681), (329, 683), (339, 689), (342, 693), (345, 697), (346, 701), (505, 0)],
  [(564, 213), (579, 195), (580, 191), (606, 634), (609, 181), (612, 672), (601, 677), (604, 663), (299, 681), (300, 685), (301, 687), (302, 689), (303, 695), (305, 703), (608, 197), (611, 192), (2, 177), (43, 207), (44, 209), (515, 0)],
  [(564, 213), (577, 205), (610, 183), (612, 672), (613, 198), (608, 197), (7, 179), (41, 193), (64, 211), (500, 0)],
  [(564, 213), (577, 205), (581, 219), (610, 183), (612, 672), (614, 216), (608, 197), (13, 179), (47, 193), (67, 199), (78, 209), (498, 0)],
  [(564, 213), (577, 205), (610, 183), (612, 672), (615, 214), (608, 197), (12, 179), (46, 193), (66, 199), (77, 209), (81, 211), (85, 217), (499, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 565 then (if i < 545 then hintsAtPart0[i-525]?.getD [] else hintsAtPart1[i-545]?.getD []) else (if i < 585 then hintsAtPart2[i-565]?.getD [] else (if i < 605 then hintsAtPart3[i-585]?.getD [] else hintsAtPart4[i-605]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (525+i)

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
theorem allSeedsChunk512 : (List.range' 512 13).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 525) : testSeed i = true := by
  have partition : List.range 525 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 13) := by decide +kernel
  have all : (List.range 525).all testSeed = true := by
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
theorem allRupChunk84 : (List.range' 84 8).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 92) : testRup i = true := by
  have partition : List.range 92 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 8) := by decide +kernel
  have all : (List.range 92).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 525 616 allSeeds
  · intro j lo hi
    have check := allRup (j-525) (by omega)
    have e : 525+(j-525) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29288_aux

theorem PEqualNP.Outside.L_lib_29288 :
    let N : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [16, 17], [5, 6], [18, 19], [20, 21], [8, 9], [9, 10], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5, 17], [4, 5], [6, 7, 19], [6, 7], [7, 8, 21], [7, 8]]
    ∀ M : List (List ℕ), M.length = 22 →
      (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 12 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29288_aux.verified M hM
