import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30739_aux
def base : List (List ℕ) := [[1, 2], [9, 10], [11, 12], [13, 14], [16, 17], [6, 19], [7, 20], [21, 22], [0, 24], [2, 3, 10], [2, 3], [3, 4, 12], [3, 4], [4, 5, 14, 15], [4, 5, 15], [4, 5], [5, 6, 17, 18], [5, 6, 18], [5, 6], [6, 7], [7, 8], [0, 8, 22, 23], [0, 8, 23], [0, 8], [0, 1]]
def n : ℕ := 25
def s : ℕ := 0
def t : ℕ := 15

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
  [301, 303],
  [301, 307],
  [301, 311],
  [301, 317],
  [301, 319],
  [301, 323],
  [301, 325],
  [301, 327],
  [301, 329],
  [301, 331],
  [301, 335],
  [301, 337],
  [301, 339],
  [301, 349],
  [303, 305],
  [303, 309],
  [303, 319],
  [303, 321],
  [303, 325],
  [303, 327]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [303, 335],
  [303, 337],
  [303, 339],
  [303, 343],
  [303, 345],
  [303, 347],
  [305, 311],
  [305, 317],
  [305, 327],
  [305, 339],
  [305, 349],
  [307, 319],
  [307, 321],
  [307, 325],
  [307, 327],
  [307, 333],
  [307, 339],
  [307, 343],
  [307, 345],
  [307, 347]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [307, 349],
  [309, 311],
  [309, 317],
  [309, 327],
  [309, 339],
  [309, 349],
  [311, 319],
  [311, 321],
  [311, 325],
  [311, 327],
  [311, 335],
  [311, 337],
  [311, 339],
  [311, 343],
  [311, 345],
  [311, 347],
  [317, 321],
  [317, 325],
  [317, 327],
  [317, 335]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [317, 337],
  [317, 339],
  [317, 343],
  [317, 345],
  [317, 347],
  [319, 321],
  [319, 323],
  [319, 327],
  [319, 329],
  [319, 331],
  [319, 333],
  [319, 337],
  [319, 339],
  [319, 343],
  [319, 345],
  [319, 347],
  [319, 349],
  [321, 323],
  [321, 329],
  [321, 331]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [321, 335],
  [321, 337],
  [321, 339],
  [321, 343],
  [321, 349],
  [323, 333],
  [323, 339],
  [323, 343],
  [323, 345],
  [323, 347],
  [325, 327],
  [325, 335],
  [325, 339],
  [325, 349],
  [327, 329],
  [327, 335],
  [327, 337],
  [327, 339],
  [327, 343],
  [327, 345]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [327, 347],
  [327, 349],
  [329, 333],
  [329, 343],
  [329, 345],
  [329, 347],
  [329, 349],
  [331, 333],
  [331, 343],
  [331, 345],
  [331, 347],
  [331, 349],
  [333, 335],
  [333, 337],
  [333, 339],
  [333, 349],
  [335, 345],
  [335, 347],
  [335, 349],
  [337, 339]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [337, 345],
  [337, 347],
  [337, 349],
  [339, 343],
  [339, 345],
  [339, 347],
  [339, 349],
  [343, 345],
  [343, 349],
  [345, 349],
  [347, 349],
  [403, 405],
  [403, 409],
  [403, 411],
  [403, 413],
  [403, 419],
  [403, 421],
  [403, 423],
  [403, 425],
  [403, 427]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [403, 433],
  [403, 435],
  [403, 441],
  [403, 445],
  [403, 447],
  [405, 407],
  [405, 411],
  [405, 415],
  [405, 419],
  [405, 427],
  [405, 439],
  [405, 445],
  [407, 409],
  [407, 413],
  [407, 419],
  [407, 421],
  [407, 423],
  [407, 425],
  [407, 427],
  [407, 433]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [407, 435],
  [407, 441],
  [407, 445],
  [407, 447],
  [409, 411],
  [409, 415],
  [409, 419],
  [409, 427],
  [409, 439],
  [409, 445],
  [411, 413],
  [411, 419],
  [411, 421],
  [411, 423],
  [411, 425],
  [411, 427],
  [411, 433],
  [411, 435],
  [411, 441],
  [411, 445]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [411, 447],
  [413, 415],
  [413, 419],
  [413, 427],
  [413, 439],
  [413, 445],
  [415, 419],
  [415, 421],
  [415, 423],
  [415, 425],
  [415, 427],
  [415, 429],
  [415, 433],
  [415, 435],
  [415, 441],
  [415, 445],
  [415, 447],
  [419, 421],
  [419, 423],
  [419, 425]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [419, 427],
  [419, 429],
  [419, 433],
  [419, 435],
  [419, 437],
  [419, 439],
  [419, 441],
  [419, 443],
  [419, 445],
  [419, 447],
  [421, 429],
  [421, 439],
  [421, 443],
  [421, 445],
  [423, 429],
  [423, 439],
  [423, 443],
  [423, 445],
  [425, 427],
  [425, 429]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [425, 439],
  [425, 443],
  [425, 445],
  [427, 429],
  [427, 433],
  [427, 437],
  [427, 439],
  [427, 441],
  [427, 443],
  [427, 445],
  [427, 447],
  [429, 433],
  [429, 435],
  [429, 437],
  [429, 439],
  [429, 443],
  [429, 445],
  [433, 439],
  [433, 443],
  [433, 445]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [435, 439],
  [435, 443],
  [435, 447],
  [439, 441],
  [439, 445],
  [439, 447],
  [441, 445],
  [443, 445],
  [445, 447],
  [501, 509],
  [501, 513],
  [501, 519],
  [501, 523],
  [501, 525],
  [501, 527],
  [501, 529],
  [501, 531],
  [501, 533],
  [501, 535],
  [501, 537]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [509, 511],
  [509, 515],
  [509, 529],
  [509, 539],
  [511, 513],
  [511, 519],
  [511, 523],
  [511, 525],
  [511, 527],
  [511, 529],
  [511, 531],
  [511, 533],
  [511, 535],
  [511, 537],
  [513, 515],
  [513, 529],
  [513, 539],
  [515, 519],
  [515, 523],
  [515, 525]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [515, 527],
  [515, 529],
  [515, 531],
  [515, 533],
  [515, 535],
  [515, 537],
  [519, 525],
  [519, 527],
  [519, 539],
  [519, 543],
  [519, 545],
  [523, 525],
  [523, 529],
  [523, 539],
  [525, 527],
  [525, 529],
  [525, 535],
  [525, 537],
  [525, 539],
  [525, 543]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [525, 545],
  [525, 547],
  [527, 529],
  [527, 539],
  [527, 545],
  [527, 547],
  [529, 531],
  [529, 535],
  [529, 537],
  [529, 539],
  [529, 543],
  [529, 547],
  [531, 539],
  [533, 539],
  [535, 539],
  [537, 539],
  [543, 545],
  [543, 547],
  [545, 547],
  [901, 903]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [901, 907],
  [901, 917],
  [901, 919],
  [901, 923],
  [901, 927],
  [901, 929],
  [901, 931],
  [901, 939],
  [901, 941],
  [901, 949],
  [903, 907],
  [903, 915],
  [903, 917],
  [903, 919],
  [903, 921],
  [903, 923],
  [903, 927],
  [903, 929],
  [903, 931],
  [903, 933]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [903, 935],
  [903, 939],
  [903, 941],
  [903, 943],
  [903, 945],
  [903, 947],
  [903, 949],
  [905, 923],
  [905, 929],
  [905, 931],
  [907, 915],
  [907, 917],
  [907, 921],
  [907, 923],
  [907, 933],
  [907, 935],
  [907, 939],
  [907, 941],
  [907, 943],
  [907, 945]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [907, 947],
  [907, 949],
  [915, 919],
  [915, 923],
  [915, 927],
  [915, 929],
  [915, 931],
  [917, 919],
  [917, 921],
  [917, 923],
  [917, 927],
  [917, 929],
  [917, 931],
  [917, 933],
  [917, 935],
  [917, 939],
  [917, 941],
  [917, 943],
  [917, 945],
  [917, 947]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [919, 921],
  [919, 923],
  [919, 929],
  [919, 933],
  [919, 935],
  [919, 941],
  [919, 943],
  [919, 945],
  [919, 947],
  [919, 949],
  [921, 923],
  [921, 927],
  [921, 929],
  [921, 931],
  [921, 939],
  [921, 941],
  [921, 949],
  [923, 925],
  [923, 927],
  [923, 933]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [923, 935],
  [923, 941],
  [923, 943],
  [923, 945],
  [923, 947],
  [923, 949],
  [925, 929],
  [925, 931],
  [925, 939],
  [927, 933],
  [927, 935],
  [927, 939],
  [927, 941],
  [927, 943],
  [927, 945],
  [927, 947],
  [927, 949],
  [929, 933],
  [929, 935],
  [929, 939]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [929, 941],
  [929, 943],
  [929, 945],
  [929, 947],
  [929, 949],
  [931, 933],
  [931, 935],
  [931, 939],
  [931, 941],
  [931, 943],
  [931, 945],
  [931, 947],
  [931, 949],
  [933, 939],
  [933, 941],
  [933, 949],
  [935, 941],
  [935, 949],
  [939, 941],
  [939, 943]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [939, 945],
  [939, 947],
  [939, 949],
  [941, 943],
  [941, 945],
  [941, 947],
  [941, 949],
  [943, 949],
  [945, 949],
  [947, 949],
  [1001, 1003],
  [1001, 1007],
  [1001, 1011],
  [1001, 1019],
  [1001, 1021],
  [1001, 1023],
  [1001, 1025],
  [1001, 1027],
  [1001, 1029],
  [1001, 1031]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [1001, 1035],
  [1001, 1037],
  [1001, 1039],
  [1003, 1005],
  [1003, 1007],
  [1003, 1009],
  [1003, 1011],
  [1003, 1019],
  [1003, 1025],
  [1003, 1029],
  [1003, 1035],
  [1003, 1037],
  [1003, 1039],
  [1003, 1043],
  [1003, 1045],
  [1003, 1047],
  [1003, 1049],
  [1005, 1007],
  [1005, 1011],
  [1005, 1021]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [1005, 1029],
  [1005, 1039],
  [1007, 1009],
  [1007, 1011],
  [1007, 1019],
  [1007, 1025],
  [1007, 1029],
  [1007, 1035],
  [1007, 1037],
  [1007, 1039],
  [1007, 1043],
  [1007, 1045],
  [1007, 1047],
  [1007, 1049],
  [1009, 1011],
  [1009, 1021],
  [1009, 1029],
  [1009, 1039],
  [1011, 1019],
  [1011, 1021]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [1011, 1023],
  [1011, 1025],
  [1011, 1029],
  [1011, 1035],
  [1011, 1037],
  [1011, 1043],
  [1011, 1045],
  [1011, 1047],
  [1011, 1049],
  [1019, 1021],
  [1019, 1031],
  [1019, 1039],
  [1019, 1043],
  [1019, 1047],
  [1021, 1025],
  [1021, 1029],
  [1021, 1035],
  [1021, 1037],
  [1021, 1039],
  [1021, 1045]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [1021, 1047],
  [1021, 1049],
  [1023, 1031],
  [1023, 1039],
  [1023, 1043],
  [1023, 1047],
  [1025, 1029],
  [1025, 1039],
  [1027, 1043],
  [1027, 1047],
  [1029, 1033],
  [1029, 1037],
  [1029, 1039],
  [1029, 1043],
  [1029, 1045],
  [1029, 1047],
  [1029, 1049],
  [1031, 1043],
  [1031, 1045],
  [1031, 1047]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [1031, 1049],
  [1033, 1049],
  [1035, 1039],
  [1035, 1043],
  [1035, 1045],
  [1035, 1047],
  [1035, 1049],
  [1037, 1039],
  [1037, 1043],
  [1037, 1045],
  [1037, 1047],
  [1037, 1049],
  [1039, 1043],
  [1039, 1045],
  [1039, 1047],
  [1039, 1049],
  [1043, 1045],
  [1043, 1049],
  [1045, 1049],
  [1205, 1207]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [1205, 1211],
  [1205, 1215],
  [1205, 1221],
  [1205, 1227],
  [1205, 1239],
  [1205, 1243],
  [1207, 1209],
  [1207, 1221],
  [1207, 1225],
  [1207, 1233],
  [1207, 1235],
  [1207, 1237],
  [1207, 1243],
  [1207, 1247],
  [1209, 1211],
  [1209, 1215],
  [1209, 1239],
  [1211, 1221],
  [1211, 1225],
  [1211, 1233]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [1211, 1235],
  [1211, 1237],
  [1211, 1243],
  [1211, 1247],
  [1215, 1221],
  [1215, 1225],
  [1215, 1233],
  [1215, 1235],
  [1215, 1237],
  [1215, 1243],
  [1215, 1247],
  [1219, 1221],
  [1219, 1227],
  [1219, 1243],
  [1221, 1229],
  [1221, 1235],
  [1221, 1237],
  [1221, 1239],
  [1221, 1245],
  [1221, 1247]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [1225, 1227],
  [1225, 1239],
  [1225, 1243],
  [1227, 1229],
  [1227, 1245],
  [1227, 1247],
  [1229, 1243],
  [1233, 1239],
  [1235, 1239],
  [1237, 1239],
  [1239, 1243],
  [1239, 1247],
  [1243, 1245],
  [1243, 1247],
  [302, 306, 310, 316, 318, 322, 326, 328, 330, 334, 336, 338, 342, 348],
  [902, 906, 916, 918, 922, 926, 928, 930, 938, 940, 948],
  [1002, 1006, 1010, 1018, 1022, 1026, 1028, 1030, 1034, 1036, 1038, 1044, 1048],
  [1206, 1210, 1214, 1220, 1226, 1238, 1242],
  [1204, 1206, 1210, 1214, 1218, 1220, 1224, 1228, 1238, 1244, 1246],
  [1206, 1210, 1214, 1218, 1228, 1234, 1236, 1238, 1244, 1246]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [500, 510, 514, 524, 528, 538, 544, 546],
  [300, 302, 306, 310, 316, 318, 328, 334, 336, 338, 342, 344, 346, 348],
  [402, 406, 410, 414, 418, 428, 434, 436, 438, 442, 444],
  [402, 404, 406, 410, 414, 418, 420, 422, 424, 426, 432, 436, 438, 442, 444, 446],
  [402, 406, 410, 414, 420, 422, 426, 434, 436, 438, 442, 444, 446],
  [302, 306, 310, 316, 320, 322, 326, 328, 330, 336, 338, 342, 346, 348],
  [302, 306, 310, 316, 318, 320, 322, 326, 328, 330, 338, 344, 348],
  [402, 406, 410, 414, 418, 426, 434, 438, 444],
  [900, 902, 904, 906, 914, 916, 918, 920, 924, 926, 938, 940, 942, 944, 946, 948],
  [902, 906, 920, 922, 926, 930, 932, 940, 1000, 1004, 1008, 1018, 1024, 1028, 1034, 1036, 1038, 1042, 1044, 1046, 1048],
  [402, 404, 406, 408, 412, 418, 420, 422, 424, 426, 434, 440, 442, 446, 1010, 1028, 1030, 1032, 1036, 1038, 1044],
  [306, 310, 316, 318, 324, 326, 328, 330, 332, 336, 338, 342, 402, 404, 408, 412, 420, 422, 434, 444, 446],
  [310, 316, 326, 330, 334, 336, 338, 342, 402, 404, 406, 408, 412, 418, 420, 422, 424, 428, 432, 444, 446],
  [500, 510, 514, 522, 528, 534, 536, 538, 542, 544, 546],
  [500, 510, 514, 518, 524, 526, 538, 542, 546],
  [302, 306, 310, 316, 318, 324, 326, 328, 330, 334, 336, 338, 342, 404, 408, 412, 420, 422, 432, 444, 446],
  [402, 406, 410, 414, 418, 428, 438, 442, 446],
  [300, 304, 308, 320, 324, 334, 336, 338, 342, 344, 346, 902, 906, 916, 918, 922, 926, 928, 930, 932, 948],
  [902, 906, 916, 920, 924, 926, 928, 930, 932, 940, 948],
  [1000, 1002, 1006, 1010, 1020, 1028, 1038, 1042, 1044, 1046, 1048]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [900, 902, 906, 914, 916, 920, 928, 938, 940, 942, 944, 946, 948],
  [300, 302, 306, 310, 316, 318, 326, 334, 336, 338, 342, 344, 346, 348],
  [300, 302, 304, 306, 308, 316, 318, 320, 322, 324, 326, 332, 336, 342, 344, 346, 348, 928, 930, 934, 938],
  [404, 408, 412, 418, 422, 424, 426, 432, 440, 444, 446, 1002, 1006, 1010, 1020, 1028, 1030, 1034, 1036, 1038, 1042],
  [300, 302, 310, 316, 320, 332, 338, 342, 344, 346, 348, 508, 512, 518, 522, 524, 526, 528, 530, 534, 536],
  [508, 518, 522, 524, 526, 528, 530, 532, 536, 900, 902, 914, 916, 920, 934, 938, 940, 942, 944, 946, 948],
  [906, 918, 922, 926, 928, 930, 934, 940, 1000, 1002, 1004, 1008, 1020, 1024, 1032, 1036, 1038, 1042, 1044, 1046, 1048],
  [500, 510, 514, 524, 526, 538, 542, 544],
  [906, 914, 916, 918, 922, 926, 928, 930, 938, 940, 944, 946, 948, 1204, 1208, 1220, 1224, 1232, 1234, 1236, 1242],
  [926, 930, 932, 938, 940, 1000, 1002, 1004, 1006, 1008, 1018, 1020, 1022, 1024, 1028, 1034, 1036, 1042, 1044, 1046, 1048],
  [943, 948, 902, 922, 938, 940, 916],
  [947],
  [915, 916, 902, 922, 938, 940, 948],
  [931, 926, 902, 914, 916, 906, 918, 938, 940, 942, 948],
  [926, 906, 902, 916, 918, 938, 940, 948, 922],
  [519],
  [501, 528, 524, 900, 902, 914, 916, 920, 934, 938, 940, 942, 944, 948],
  [527],
  [544, 538, 524, 514, 510, 500, 528],
  [538, 510, 524, 514, 500, 528]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [935, 944, 914, 916, 920, 900, 938, 940, 942, 902, 948],
  [539, 944, 528, 900, 902, 914, 916, 920, 938, 940, 942, 524, 948],
  [515, 944, 528, 900, 902, 914, 916, 920, 938, 940, 942, 524, 948],
  [944, 920, 528, 900, 902, 914, 916, 524, 938, 940, 942, 948, 500],
  [945],
  [900, 920, 902, 914, 916, 524, 938, 940, 942, 948, 528, 934],
  [901],
  [921],
  [923, 906, 902, 916, 938, 940, 948],
  [906, 926, 916, 938, 940, 948, 902],
  [524, 914, 902, 938, 940, 916, 948, 942, 934],
  [525],
  [942, 914, 938, 940, 916, 902, 948],
  [943],
  [948, 902, 916, 938, 940],
  [1021, 1024, 902, 926, 922, 940, 906, 932, 930, 1028, 1034, 1036, 1038, 1042, 1044, 1046, 1048],
  [435],
  [410, 426, 414, 422, 402, 406, 438, 442, 446, 428],
  [917, 930, 1048, 1018, 940, 1044, 1042, 1000, 1028, 1004, 1036, 1038, 1024, 1034, 1046, 1008],
  [535]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [301, 326, 318, 310, 316, 332, 342, 402, 404, 408, 412, 420, 422, 444, 446],
  [347, 306, 316, 318, 326, 342, 302, 338, 310],
  [311, 948, 902, 906, 916, 918, 922, 926, 928, 930, 932],
  [537],
  [531],
  [513],
  [939, 932, 948, 902, 928, 930, 926, 916, 906],
  [300, 302, 338, 320, 346, 336, 324, 344, 902, 906, 916, 918, 922, 926, 928, 930, 932, 948, 310, 316, 326, 318, 348, 342, 508, 522, 528],
  [413],
  [349, 346, 338, 320, 342, 344, 902, 906, 916, 926, 928, 930, 932, 948],
  [324, 300, 338, 320, 346, 336, 342, 344, 902, 906, 916, 926, 928, 930, 932, 948, 316, 326, 318, 508, 522, 528],
  [300, 336, 320, 344, 326, 342, 318, 346, 928, 930, 508, 522, 528, 338, 316, 902, 906, 916, 926, 932, 948],
  [301, 348, 338, 316, 320, 344, 326, 318, 310],
  [346, 338, 320, 344, 326, 342, 318, 928, 930, 508, 522, 528, 316, 902, 906, 916, 926, 932, 948],
  [338, 342, 318, 326, 316, 320, 344, 928, 930, 508, 522, 528, 902, 906, 916, 926, 932, 948],
  [342, 508, 320, 344, 326, 318, 928, 930, 316, 522, 528, 902, 906, 916, 926, 932, 948],
  [343, 318, 316, 320, 344, 326, 310],
  [509],
  [523],
  [933]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [941, 342, 320, 326, 316, 344, 528, 318, 902, 916, 948],
  [939],
  [318, 316, 320, 326, 528, 344, 902, 916, 948],
  [316, 326, 320, 528, 344, 902, 916, 948],
  [317, 948, 916, 902],
  [528, 320, 342, 344, 902, 916, 948],
  [529],
  [327],
  [404, 408, 316, 342, 318, 324, 332, 336, 338, 306, 328, 330, 310, 420, 422, 444, 446, 334, 302],
  [405],
  [411, 446, 316, 324, 332, 336, 338, 306, 328, 330, 310, 318, 342, 334, 302],
  [409],
  [415, 428, 338, 342, 310, 402, 336, 330, 334, 406, 418, 316, 446],
  [428, 442, 338, 342, 310, 402, 336, 330, 334, 406, 418, 446, 410, 316],
  [442, 418, 338, 342, 310, 402, 336, 330, 334, 406, 446, 410, 316],
  [418, 406, 338, 342, 310, 402, 336, 330, 334, 316, 446, 410],
  [406, 334, 410, 446, 338, 342, 310, 336, 330, 402, 316],
  [407, 320, 316, 332, 338, 310, 344, 342, 302, 336, 402, 306, 330, 318, 328, 446],
  [320, 344, 316, 338, 310, 332, 342, 302, 410, 446, 336, 330, 402, 306, 318, 328],
  [307, 332, 316, 338, 310, 342, 302]
]

def rowsAtPart36 : Array (List ℕ) := #[
  [321, 336, 316, 310, 342, 306, 348, 328, 338, 302],
  [320, 348, 338, 344, 316, 310, 332, 342, 302, 346],
  [348, 344, 310, 342, 338, 302, 316, 332, 346],
  [344, 346, 316, 310, 338, 302, 446, 332, 342],
  [345, 306, 316, 310, 342, 338, 302],
  [332, 302, 342, 316, 338, 310, 446],
  [302, 310, 316, 338, 342, 446],
  [1049, 1042, 403, 1028, 1034, 1036, 1038, 446],
  [1205],
  [1247],
  [1210, 1238, 1220, 1214, 1206, 1242],
  [447],
  [935],
  [1011, 940, 926, 930],
  [1000, 1046, 926, 930, 1002, 1042, 1044, 1048, 940, 1022, 1028, 1036, 1018, 1034, 1020, 1006],
  [1001, 1022, 1048, 1002, 1010, 1028, 1044, 1034, 1006, 1036, 1018],
  [1022, 1018, 1002, 1028, 1044, 1034, 1006, 1036, 1048, 926, 930, 1042, 940, 1020],
  [1023, 1006, 426, 422, 432, 440, 444, 418, 424, 1002, 1028, 1020, 1034, 1036, 1010, 1042],
  [1006, 1048, 422, 432, 440, 444, 418, 424, 1002, 1028, 1020, 1034, 1036, 1042, 1044, 426, 926, 930, 940],
  [1049, 403]
]

def rowsAtPart37 : Array (List ℕ) := #[
  [1020, 1006, 1038, 1002, 1028, 1034, 1036, 403, 1042, 922, 930, 926, 906, 918, 928, 940],
  [1242, 1238, 948, 926, 914, 918, 930, 906, 916, 940, 922, 1220, 1210, 1206, 928],
  [1238, 1210, 1220, 1206, 948, 926, 914, 918, 930, 906, 916, 940, 922, 928],
  [1239, 1220, 948, 926, 914, 918, 930, 906, 916, 940, 922, 928],
  [1220, 1206, 948, 926, 914, 918, 930, 906, 916, 940, 922, 928],
  [1206, 948, 926, 914, 918, 930, 906, 916, 940, 922, 928],
  [922, 918, 926, 928, 930, 906, 940, 1003, 1028, 1034, 1036, 1038, 1042, 1044, 1048],
  [923],
  [1006, 1020, 1002, 1028, 1048, 1044, 1038, 1046, 1042, 1034, 1036, 926, 930, 940, 1018],
  [1024, 1046, 930, 940, 926, 906, 1044, 1042, 1048, 1028, 1018, 1036, 1038, 1034, 902, 1002],
  [1046, 1018, 1002, 1028, 1048, 1044, 1038, 930, 940, 926, 906, 1042, 1036, 1034, 902],
  [1018, 1002, 1028, 1044, 1034, 1036, 1048, 926, 930, 1042, 940, 1038, 906, 902],
  [1048, 1042, 1038, 930, 926, 906, 918, 928, 940, 1044, 1036, 1028, 1034, 902],
  [441],
  [439, 426, 1030, 1002, 1010, 444, 418, 1038, 1028, 1020, 1034, 1036, 1006, 1042],
  [425],
  [415, 1030, 1002, 426, 444, 418, 1010, 1038, 1028, 1020, 1034, 1036, 1006, 1042],
  [433],
  [1010, 422, 1002, 1028, 1006, 1038, 1020, 426, 444, 418, 1042, 1034, 1036],
  [343]
]

def rowsAtPart38 : Array (List ℕ) := #[
  [321],
  [941],
  [426, 418, 1010, 1002, 1030, 444, 1038, 1028, 1020, 1034, 1036, 1006, 1042],
  [418, 444, 402, 1010, 1002, 1030, 1038, 1028, 1020, 1034, 1036, 1006, 1042],
  [419],
  [931],
  [1007, 906, 926, 902],
  [1028, 1048, 1002, 1042, 1044, 1038, 926, 918, 928, 902, 1036, 906],
  [1048, 1044, 906, 918, 928, 1036, 1038, 1042, 926, 1002, 902],
  [1049, 1002, 1006, 1038, 1036, 1010, 1042],
  [1002, 1042, 1036, 1038, 926, 906, 928, 918, 902],
  [1042, 1038, 926, 906, 1036, 902, 928, 918],
  [1038, 1036, 926, 906, 902, 928, 918],
  [1036, 906, 926, 902, 928, 918],
  [949],
  [1037],
  [902],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 380 then (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])))) else (if i < 280 then (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD []))) else (if i < 320 then (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD []) else (if i < 340 then rowsAtPart16[i-320]?.getD [] else (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD []))))) else (if i < 580 then (if i < 480 then (if i < 420 then (if i < 400 then rowsAtPart19[i-380]?.getD [] else rowsAtPart20[i-400]?.getD []) else (if i < 440 then rowsAtPart21[i-420]?.getD [] else (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []))) else (if i < 520 then (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD []) else (if i < 540 then rowsAtPart26[i-520]?.getD [] else (if i < 560 then rowsAtPart27[i-540]?.getD [] else rowsAtPart28[i-560]?.getD [])))) else (if i < 680 then (if i < 620 then (if i < 600 then rowsAtPart29[i-580]?.getD [] else rowsAtPart30[i-600]?.getD []) else (if i < 640 then rowsAtPart31[i-620]?.getD [] else (if i < 660 then rowsAtPart32[i-640]?.getD [] else rowsAtPart33[i-660]?.getD []))) else (if i < 720 then (if i < 700 then rowsAtPart34[i-680]?.getD [] else rowsAtPart35[i-700]?.getD []) else (if i < 740 then rowsAtPart36[i-720]?.getD [] else (if i < 760 then rowsAtPart37[i-740]?.getD [] else rowsAtPart38[i-760]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 6, 0, 1),
  (1, 6, 0, 3),
  (1, 6, 0, 5),
  (1, 6, 0, 8),
  (1, 6, 0, 9),
  (1, 6, 0, 11),
  (1, 6, 0, 12),
  (1, 6, 0, 13),
  (1, 6, 0, 14),
  (1, 6, 0, 15),
  (1, 6, 0, 17),
  (1, 6, 0, 18),
  (1, 6, 0, 19),
  (1, 6, 0, 24),
  (1, 6, 1, 2),
  (1, 6, 1, 4),
  (1, 6, 1, 9),
  (1, 6, 1, 10),
  (1, 6, 1, 12),
  (1, 6, 1, 13)
]

def keysAtPart1 : Array (Key) := #[
  (1, 6, 1, 17),
  (1, 6, 1, 18),
  (1, 6, 1, 19),
  (1, 6, 1, 21),
  (1, 6, 1, 22),
  (1, 6, 1, 23),
  (1, 6, 2, 5),
  (1, 6, 2, 8),
  (1, 6, 2, 13),
  (1, 6, 2, 19),
  (1, 6, 2, 24),
  (1, 6, 3, 9),
  (1, 6, 3, 10),
  (1, 6, 3, 12),
  (1, 6, 3, 13),
  (1, 6, 3, 16),
  (1, 6, 3, 19),
  (1, 6, 3, 21),
  (1, 6, 3, 22),
  (1, 6, 3, 23)
]

def keysAtPart2 : Array (Key) := #[
  (1, 6, 3, 24),
  (1, 6, 4, 5),
  (1, 6, 4, 8),
  (1, 6, 4, 13),
  (1, 6, 4, 19),
  (1, 6, 4, 24),
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 12),
  (1, 6, 5, 13),
  (1, 6, 5, 17),
  (1, 6, 5, 18),
  (1, 6, 5, 19),
  (1, 6, 5, 21),
  (1, 6, 5, 22),
  (1, 6, 5, 23),
  (1, 6, 8, 10),
  (1, 6, 8, 12),
  (1, 6, 8, 13),
  (1, 6, 8, 17)
]

def keysAtPart3 : Array (Key) := #[
  (1, 6, 8, 18),
  (1, 6, 8, 19),
  (1, 6, 8, 21),
  (1, 6, 8, 22),
  (1, 6, 8, 23),
  (1, 6, 9, 10),
  (1, 6, 9, 11),
  (1, 6, 9, 13),
  (1, 6, 9, 14),
  (1, 6, 9, 15),
  (1, 6, 9, 16),
  (1, 6, 9, 18),
  (1, 6, 9, 19),
  (1, 6, 9, 21),
  (1, 6, 9, 22),
  (1, 6, 9, 23),
  (1, 6, 9, 24),
  (1, 6, 10, 11),
  (1, 6, 10, 14),
  (1, 6, 10, 15)
]

def keysAtPart4 : Array (Key) := #[
  (1, 6, 10, 17),
  (1, 6, 10, 18),
  (1, 6, 10, 19),
  (1, 6, 10, 21),
  (1, 6, 10, 24),
  (1, 6, 11, 16),
  (1, 6, 11, 19),
  (1, 6, 11, 21),
  (1, 6, 11, 22),
  (1, 6, 11, 23),
  (1, 6, 12, 13),
  (1, 6, 12, 17),
  (1, 6, 12, 19),
  (1, 6, 12, 24),
  (1, 6, 13, 14),
  (1, 6, 13, 17),
  (1, 6, 13, 18),
  (1, 6, 13, 19),
  (1, 6, 13, 21),
  (1, 6, 13, 22)
]

def keysAtPart5 : Array (Key) := #[
  (1, 6, 13, 23),
  (1, 6, 13, 24),
  (1, 6, 14, 16),
  (1, 6, 14, 21),
  (1, 6, 14, 22),
  (1, 6, 14, 23),
  (1, 6, 14, 24),
  (1, 6, 15, 16),
  (1, 6, 15, 21),
  (1, 6, 15, 22),
  (1, 6, 15, 23),
  (1, 6, 15, 24),
  (1, 6, 16, 17),
  (1, 6, 16, 18),
  (1, 6, 16, 19),
  (1, 6, 16, 24),
  (1, 6, 17, 22),
  (1, 6, 17, 23),
  (1, 6, 17, 24),
  (1, 6, 18, 19)
]

def keysAtPart6 : Array (Key) := #[
  (1, 6, 18, 22),
  (1, 6, 18, 23),
  (1, 6, 18, 24),
  (1, 6, 19, 21),
  (1, 6, 19, 22),
  (1, 6, 19, 23),
  (1, 6, 19, 24),
  (1, 6, 21, 22),
  (1, 6, 21, 24),
  (1, 6, 22, 24),
  (1, 6, 23, 24),
  (1, 8, 1, 2),
  (1, 8, 1, 4),
  (1, 8, 1, 5),
  (1, 8, 1, 6),
  (1, 8, 1, 9),
  (1, 8, 1, 10),
  (1, 8, 1, 11),
  (1, 8, 1, 12),
  (1, 8, 1, 13)
]

def keysAtPart7 : Array (Key) := #[
  (1, 8, 1, 16),
  (1, 8, 1, 17),
  (1, 8, 1, 20),
  (1, 8, 1, 22),
  (1, 8, 1, 23),
  (1, 8, 2, 3),
  (1, 8, 2, 5),
  (1, 8, 2, 7),
  (1, 8, 2, 9),
  (1, 8, 2, 13),
  (1, 8, 2, 19),
  (1, 8, 2, 22),
  (1, 8, 3, 4),
  (1, 8, 3, 6),
  (1, 8, 3, 9),
  (1, 8, 3, 10),
  (1, 8, 3, 11),
  (1, 8, 3, 12),
  (1, 8, 3, 13),
  (1, 8, 3, 16)
]

def keysAtPart8 : Array (Key) := #[
  (1, 8, 3, 17),
  (1, 8, 3, 20),
  (1, 8, 3, 22),
  (1, 8, 3, 23),
  (1, 8, 4, 5),
  (1, 8, 4, 7),
  (1, 8, 4, 9),
  (1, 8, 4, 13),
  (1, 8, 4, 19),
  (1, 8, 4, 22),
  (1, 8, 5, 6),
  (1, 8, 5, 9),
  (1, 8, 5, 10),
  (1, 8, 5, 11),
  (1, 8, 5, 12),
  (1, 8, 5, 13),
  (1, 8, 5, 16),
  (1, 8, 5, 17),
  (1, 8, 5, 20),
  (1, 8, 5, 22)
]

def keysAtPart9 : Array (Key) := #[
  (1, 8, 5, 23),
  (1, 8, 6, 7),
  (1, 8, 6, 9),
  (1, 8, 6, 13),
  (1, 8, 6, 19),
  (1, 8, 6, 22),
  (1, 8, 7, 9),
  (1, 8, 7, 10),
  (1, 8, 7, 11),
  (1, 8, 7, 12),
  (1, 8, 7, 13),
  (1, 8, 7, 14),
  (1, 8, 7, 16),
  (1, 8, 7, 17),
  (1, 8, 7, 20),
  (1, 8, 7, 22),
  (1, 8, 7, 23),
  (1, 8, 9, 10),
  (1, 8, 9, 11),
  (1, 8, 9, 12)
]

def keysAtPart10 : Array (Key) := #[
  (1, 8, 9, 13),
  (1, 8, 9, 14),
  (1, 8, 9, 16),
  (1, 8, 9, 17),
  (1, 8, 9, 18),
  (1, 8, 9, 19),
  (1, 8, 9, 20),
  (1, 8, 9, 21),
  (1, 8, 9, 22),
  (1, 8, 9, 23),
  (1, 8, 10, 14),
  (1, 8, 10, 19),
  (1, 8, 10, 21),
  (1, 8, 10, 22),
  (1, 8, 11, 14),
  (1, 8, 11, 19),
  (1, 8, 11, 21),
  (1, 8, 11, 22),
  (1, 8, 12, 13),
  (1, 8, 12, 14)
]

def keysAtPart11 : Array (Key) := #[
  (1, 8, 12, 19),
  (1, 8, 12, 21),
  (1, 8, 12, 22),
  (1, 8, 13, 14),
  (1, 8, 13, 16),
  (1, 8, 13, 18),
  (1, 8, 13, 19),
  (1, 8, 13, 20),
  (1, 8, 13, 21),
  (1, 8, 13, 22),
  (1, 8, 13, 23),
  (1, 8, 14, 16),
  (1, 8, 14, 17),
  (1, 8, 14, 18),
  (1, 8, 14, 19),
  (1, 8, 14, 21),
  (1, 8, 14, 22),
  (1, 8, 16, 19),
  (1, 8, 16, 21),
  (1, 8, 16, 22)
]

def keysAtPart12 : Array (Key) := #[
  (1, 8, 17, 19),
  (1, 8, 17, 21),
  (1, 8, 17, 23),
  (1, 8, 19, 20),
  (1, 8, 19, 22),
  (1, 8, 19, 23),
  (1, 8, 20, 22),
  (1, 8, 21, 22),
  (1, 8, 22, 23),
  (1, 10, 0, 4),
  (1, 10, 0, 6),
  (1, 10, 0, 9),
  (1, 10, 0, 11),
  (1, 10, 0, 12),
  (1, 10, 0, 13),
  (1, 10, 0, 14),
  (1, 10, 0, 15),
  (1, 10, 0, 16),
  (1, 10, 0, 17),
  (1, 10, 0, 18)
]

def keysAtPart13 : Array (Key) := #[
  (1, 10, 4, 5),
  (1, 10, 4, 7),
  (1, 10, 4, 14),
  (1, 10, 4, 19),
  (1, 10, 5, 6),
  (1, 10, 5, 9),
  (1, 10, 5, 11),
  (1, 10, 5, 12),
  (1, 10, 5, 13),
  (1, 10, 5, 14),
  (1, 10, 5, 15),
  (1, 10, 5, 16),
  (1, 10, 5, 17),
  (1, 10, 5, 18),
  (1, 10, 6, 7),
  (1, 10, 6, 14),
  (1, 10, 6, 19),
  (1, 10, 7, 9),
  (1, 10, 7, 11),
  (1, 10, 7, 12)
]

def keysAtPart14 : Array (Key) := #[
  (1, 10, 7, 13),
  (1, 10, 7, 14),
  (1, 10, 7, 15),
  (1, 10, 7, 16),
  (1, 10, 7, 17),
  (1, 10, 7, 18),
  (1, 10, 9, 12),
  (1, 10, 9, 13),
  (1, 10, 9, 19),
  (1, 10, 9, 21),
  (1, 10, 9, 22),
  (1, 10, 11, 12),
  (1, 10, 11, 14),
  (1, 10, 11, 19),
  (1, 10, 12, 13),
  (1, 10, 12, 14),
  (1, 10, 12, 17),
  (1, 10, 12, 18),
  (1, 10, 12, 19),
  (1, 10, 12, 21)
]

def keysAtPart15 : Array (Key) := #[
  (1, 10, 12, 22),
  (1, 10, 12, 23),
  (1, 10, 13, 14),
  (1, 10, 13, 19),
  (1, 10, 13, 22),
  (1, 10, 13, 23),
  (1, 10, 14, 15),
  (1, 10, 14, 17),
  (1, 10, 14, 18),
  (1, 10, 14, 19),
  (1, 10, 14, 21),
  (1, 10, 14, 23),
  (1, 10, 15, 19),
  (1, 10, 16, 19),
  (1, 10, 17, 19),
  (1, 10, 18, 19),
  (1, 10, 21, 22),
  (1, 10, 21, 23),
  (1, 10, 22, 23),
  (1, 18, 0, 1)
]

def keysAtPart16 : Array (Key) := #[
  (1, 18, 0, 3),
  (1, 18, 0, 8),
  (1, 18, 0, 9),
  (1, 18, 0, 11),
  (1, 18, 0, 13),
  (1, 18, 0, 14),
  (1, 18, 0, 15),
  (1, 18, 0, 19),
  (1, 18, 0, 20),
  (1, 18, 0, 24),
  (1, 18, 1, 3),
  (1, 18, 1, 7),
  (1, 18, 1, 8),
  (1, 18, 1, 9),
  (1, 18, 1, 10),
  (1, 18, 1, 11),
  (1, 18, 1, 13),
  (1, 18, 1, 14),
  (1, 18, 1, 15),
  (1, 18, 1, 16)
]

def keysAtPart17 : Array (Key) := #[
  (1, 18, 1, 17),
  (1, 18, 1, 19),
  (1, 18, 1, 20),
  (1, 18, 1, 21),
  (1, 18, 1, 22),
  (1, 18, 1, 23),
  (1, 18, 1, 24),
  (1, 18, 2, 11),
  (1, 18, 2, 14),
  (1, 18, 2, 15),
  (1, 18, 3, 7),
  (1, 18, 3, 8),
  (1, 18, 3, 10),
  (1, 18, 3, 11),
  (1, 18, 3, 16),
  (1, 18, 3, 17),
  (1, 18, 3, 19),
  (1, 18, 3, 20),
  (1, 18, 3, 21),
  (1, 18, 3, 22)
]

def keysAtPart18 : Array (Key) := #[
  (1, 18, 3, 23),
  (1, 18, 3, 24),
  (1, 18, 7, 9),
  (1, 18, 7, 11),
  (1, 18, 7, 13),
  (1, 18, 7, 14),
  (1, 18, 7, 15),
  (1, 18, 8, 9),
  (1, 18, 8, 10),
  (1, 18, 8, 11),
  (1, 18, 8, 13),
  (1, 18, 8, 14),
  (1, 18, 8, 15),
  (1, 18, 8, 16),
  (1, 18, 8, 17),
  (1, 18, 8, 19),
  (1, 18, 8, 20),
  (1, 18, 8, 21),
  (1, 18, 8, 22),
  (1, 18, 8, 23)
]

def keysAtPart19 : Array (Key) := #[
  (1, 18, 9, 10),
  (1, 18, 9, 11),
  (1, 18, 9, 14),
  (1, 18, 9, 16),
  (1, 18, 9, 17),
  (1, 18, 9, 20),
  (1, 18, 9, 21),
  (1, 18, 9, 22),
  (1, 18, 9, 23),
  (1, 18, 9, 24),
  (1, 18, 10, 11),
  (1, 18, 10, 13),
  (1, 18, 10, 14),
  (1, 18, 10, 15),
  (1, 18, 10, 19),
  (1, 18, 10, 20),
  (1, 18, 10, 24),
  (1, 18, 11, 12),
  (1, 18, 11, 13),
  (1, 18, 11, 16)
]

def keysAtPart20 : Array (Key) := #[
  (1, 18, 11, 17),
  (1, 18, 11, 20),
  (1, 18, 11, 21),
  (1, 18, 11, 22),
  (1, 18, 11, 23),
  (1, 18, 11, 24),
  (1, 18, 12, 14),
  (1, 18, 12, 15),
  (1, 18, 12, 19),
  (1, 18, 13, 16),
  (1, 18, 13, 17),
  (1, 18, 13, 19),
  (1, 18, 13, 20),
  (1, 18, 13, 21),
  (1, 18, 13, 22),
  (1, 18, 13, 23),
  (1, 18, 13, 24),
  (1, 18, 14, 16),
  (1, 18, 14, 17),
  (1, 18, 14, 19)
]

def keysAtPart21 : Array (Key) := #[
  (1, 18, 14, 20),
  (1, 18, 14, 21),
  (1, 18, 14, 22),
  (1, 18, 14, 23),
  (1, 18, 14, 24),
  (1, 18, 15, 16),
  (1, 18, 15, 17),
  (1, 18, 15, 19),
  (1, 18, 15, 20),
  (1, 18, 15, 21),
  (1, 18, 15, 22),
  (1, 18, 15, 23),
  (1, 18, 15, 24),
  (1, 18, 16, 19),
  (1, 18, 16, 20),
  (1, 18, 16, 24),
  (1, 18, 17, 20),
  (1, 18, 17, 24),
  (1, 18, 19, 20),
  (1, 18, 19, 21)
]

def keysAtPart22 : Array (Key) := #[
  (1, 18, 19, 22),
  (1, 18, 19, 23),
  (1, 18, 19, 24),
  (1, 18, 20, 21),
  (1, 18, 20, 22),
  (1, 18, 20, 23),
  (1, 18, 20, 24),
  (1, 18, 21, 24),
  (1, 18, 22, 24),
  (1, 18, 23, 24),
  (1, 20, 0, 1),
  (1, 20, 0, 3),
  (1, 20, 0, 5),
  (1, 20, 0, 9),
  (1, 20, 0, 10),
  (1, 20, 0, 11),
  (1, 20, 0, 12),
  (1, 20, 0, 13),
  (1, 20, 0, 14),
  (1, 20, 0, 15)
]

def keysAtPart23 : Array (Key) := #[
  (1, 20, 0, 17),
  (1, 20, 0, 18),
  (1, 20, 0, 19),
  (1, 20, 1, 2),
  (1, 20, 1, 3),
  (1, 20, 1, 4),
  (1, 20, 1, 5),
  (1, 20, 1, 9),
  (1, 20, 1, 12),
  (1, 20, 1, 14),
  (1, 20, 1, 17),
  (1, 20, 1, 18),
  (1, 20, 1, 19),
  (1, 20, 1, 21),
  (1, 20, 1, 22),
  (1, 20, 1, 23),
  (1, 20, 1, 24),
  (1, 20, 2, 3),
  (1, 20, 2, 5),
  (1, 20, 2, 10)
]

def keysAtPart24 : Array (Key) := #[
  (1, 20, 2, 14),
  (1, 20, 2, 19),
  (1, 20, 3, 4),
  (1, 20, 3, 5),
  (1, 20, 3, 9),
  (1, 20, 3, 12),
  (1, 20, 3, 14),
  (1, 20, 3, 17),
  (1, 20, 3, 18),
  (1, 20, 3, 19),
  (1, 20, 3, 21),
  (1, 20, 3, 22),
  (1, 20, 3, 23),
  (1, 20, 3, 24),
  (1, 20, 4, 5),
  (1, 20, 4, 10),
  (1, 20, 4, 14),
  (1, 20, 4, 19),
  (1, 20, 5, 9),
  (1, 20, 5, 10)
]

def keysAtPart25 : Array (Key) := #[
  (1, 20, 5, 11),
  (1, 20, 5, 12),
  (1, 20, 5, 14),
  (1, 20, 5, 17),
  (1, 20, 5, 18),
  (1, 20, 5, 21),
  (1, 20, 5, 22),
  (1, 20, 5, 23),
  (1, 20, 5, 24),
  (1, 20, 9, 10),
  (1, 20, 9, 15),
  (1, 20, 9, 19),
  (1, 20, 9, 21),
  (1, 20, 9, 23),
  (1, 20, 10, 12),
  (1, 20, 10, 14),
  (1, 20, 10, 17),
  (1, 20, 10, 18),
  (1, 20, 10, 19),
  (1, 20, 10, 22)
]

def keysAtPart26 : Array (Key) := #[
  (1, 20, 10, 23),
  (1, 20, 10, 24),
  (1, 20, 11, 15),
  (1, 20, 11, 19),
  (1, 20, 11, 21),
  (1, 20, 11, 23),
  (1, 20, 12, 14),
  (1, 20, 12, 19),
  (1, 20, 13, 21),
  (1, 20, 13, 23),
  (1, 20, 14, 16),
  (1, 20, 14, 18),
  (1, 20, 14, 19),
  (1, 20, 14, 21),
  (1, 20, 14, 22),
  (1, 20, 14, 23),
  (1, 20, 14, 24),
  (1, 20, 15, 21),
  (1, 20, 15, 22),
  (1, 20, 15, 23)
]

def keysAtPart27 : Array (Key) := #[
  (1, 20, 15, 24),
  (1, 20, 16, 24),
  (1, 20, 17, 19),
  (1, 20, 17, 21),
  (1, 20, 17, 22),
  (1, 20, 17, 23),
  (1, 20, 17, 24),
  (1, 20, 18, 19),
  (1, 20, 18, 21),
  (1, 20, 18, 22),
  (1, 20, 18, 23),
  (1, 20, 18, 24),
  (1, 20, 19, 21),
  (1, 20, 19, 22),
  (1, 20, 19, 23),
  (1, 20, 19, 24),
  (1, 20, 21, 22),
  (1, 20, 21, 24),
  (1, 20, 22, 24),
  (1, 24, 2, 3)
]

def keysAtPart28 : Array (Key) := #[
  (1, 24, 2, 5),
  (1, 24, 2, 7),
  (1, 24, 2, 10),
  (1, 24, 2, 13),
  (1, 24, 2, 19),
  (1, 24, 2, 21),
  (1, 24, 3, 4),
  (1, 24, 3, 10),
  (1, 24, 3, 12),
  (1, 24, 3, 16),
  (1, 24, 3, 17),
  (1, 24, 3, 18),
  (1, 24, 3, 21),
  (1, 24, 3, 23),
  (1, 24, 4, 5),
  (1, 24, 4, 7),
  (1, 24, 4, 19),
  (1, 24, 5, 10),
  (1, 24, 5, 12),
  (1, 24, 5, 16)
]

def keysAtPart29 : Array (Key) := #[
  (1, 24, 5, 17),
  (1, 24, 5, 18),
  (1, 24, 5, 21),
  (1, 24, 5, 23),
  (1, 24, 7, 10),
  (1, 24, 7, 12),
  (1, 24, 7, 16),
  (1, 24, 7, 17),
  (1, 24, 7, 18),
  (1, 24, 7, 21),
  (1, 24, 7, 23),
  (1, 24, 9, 10),
  (1, 24, 9, 13),
  (1, 24, 9, 21),
  (1, 24, 10, 14),
  (1, 24, 10, 17),
  (1, 24, 10, 18),
  (1, 24, 10, 19),
  (1, 24, 10, 22),
  (1, 24, 10, 23)
]

def keysAtPart30 : Array (Key) := #[
  (1, 24, 12, 13),
  (1, 24, 12, 19),
  (1, 24, 12, 21),
  (1, 24, 13, 14),
  (1, 24, 13, 22),
  (1, 24, 13, 23),
  (1, 24, 14, 21),
  (1, 24, 16, 19),
  (1, 24, 17, 19),
  (1, 24, 18, 19),
  (1, 24, 19, 21),
  (1, 24, 19, 23),
  (1, 24, 21, 22),
  (1, 24, 21, 23),
  (2, 12653653, 0, 0),
  (2, 15144085, 0, 0),
  (2, 11605077, 0, 0),
  (2, 2630827, 0, 0),
  (2, 13129391, 0, 0),
  (2, 13517483, 0, 0)
]

def keysAtPart31 : Array (Key) := #[
  (2, 13127853, 0, 0),
  (2, 33440683, 0, 0),
  (2, 24003243, 0, 0),
  (2, 32325295, 0, 0),
  (2, 32386219, 0, 0),
  (2, 4395605, 0, 0),
  (2, 10948693, 0, 0),
  (2, 21635755, 0, 0),
  (2, 33044463, 0, 0),
  (2, 32396181, 0, 0),
  (2, 28458591, 0, 0),
  (2, 29494359, 0, 0),
  (2, 29449823, 0, 0),
  (2, 15616173, 0, 0),
  (2, 11023021, 0, 0),
  (2, 29428821, 0, 0),
  (2, 27804331, 0, 0),
  (2, 16651413, 0, 0),
  (2, 15600277, 0, 0),
  (2, 31999403, 0, 0)
]

def keysAtPart32 : Array (Key) := #[
  (2, 33048043, 0, 0),
  (2, 33432491, 0, 0),
  (2, 32849823, 0, 0),
  (2, 30489173, 0, 0),
  (2, 33097123, 0, 0),
  (2, 33162723, 0, 0),
  (2, 32314775, 0, 0),
  (2, 6828205, 0, 0),
  (2, 2561047, 0, 0),
  (2, 31874975, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 320 then (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else keysAtPart7[i-140]?.getD (3,0,0,0)))) else (if i < 240 then (if i < 200 then (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0)) else (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0))) else (if i < 280 then (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0)) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else keysAtPart15[i-300]?.getD (3,0,0,0))))) else (if i < 480 then (if i < 400 then (if i < 360 then (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else keysAtPart17[i-340]?.getD (3,0,0,0)) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0))) else (if i < 440 then (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else keysAtPart21[i-420]?.getD (3,0,0,0)) else (if i < 460 then keysAtPart22[i-440]?.getD (3,0,0,0) else keysAtPart23[i-460]?.getD (3,0,0,0)))) else (if i < 560 then (if i < 520 then (if i < 500 then keysAtPart24[i-480]?.getD (3,0,0,0) else keysAtPart25[i-500]?.getD (3,0,0,0)) else (if i < 540 then keysAtPart26[i-520]?.getD (3,0,0,0) else keysAtPart27[i-540]?.getD (3,0,0,0))) else (if i < 600 then (if i < 580 then keysAtPart28[i-560]?.getD (3,0,0,0) else keysAtPart29[i-580]?.getD (3,0,0,0)) else (if i < 620 then keysAtPart30[i-600]?.getD (3,0,0,0) else (if i < 640 then keysAtPart31[i-620]?.getD (3,0,0,0) else keysAtPart32[i-640]?.getD (3,0,0,0)))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(358, 907), (386, 919), (413, 927), (421, 929), (429, 931), (615, 0)],
  [(345, 903), (360, 907), (379, 917), (388, 919), (404, 923), (415, 927), (423, 929), (431, 931), (441, 939), (445, 941), (449, 949), (615, 0)],
  [(350, 907), (362, 919), (364, 927), (365, 929), (366, 931), (615, 0)],
  [(651, 947), (326, 901), (349, 905), (393, 921), (407, 925), (430, 945), (628, 0)],
  [(651, 947), (650, 943), (652, 915), (653, 931), (615, 928), (325, 901), (348, 905), (392, 921), (406, 925), (422, 945), (628, 0)],
  [(251, 501), (265, 511), (277, 515), (286, 525), (287, 527), (288, 539), (289, 543), (290, 545), (647, 0)],
  [(651, 947), (655, 519), (249, 509), (252, 523), (254, 527), (256, 531), (257, 533), (259, 537), (645, 0)],
  [(254, 501), (268, 511), (280, 515), (294, 525), (302, 529), (303, 539), (304, 545), (305, 547), (620, 0)],
  [(657, 527), (620, 546), (647, 542), (317, 0)],
  [(655, 519), (657, 527), (658, 544), (316, 543), (318, 547), (634, 0)],
  [(651, 947), (355, 907), (418, 929), (640, 0)],
  [(651, 947), (655, 519), (657, 527), (263, 509), (293, 523), (312, 531), (313, 533), (315, 537), (660, 935), (645, 0)],
  [(651, 947), (655, 519), (657, 527), (261, 509), (278, 523), (282, 531), (283, 533), (285, 537), (660, 935), (645, 0)],
  [(651, 947), (655, 519), (657, 527), (660, 935), (661, 539), (662, 515), (659, 510), (260, 509), (266, 523), (270, 531), (271, 533), (273, 537), (645, 0)],
  [(344, 903), (359, 907), (378, 917), (387, 919), (403, 923), (414, 927), (422, 929), (430, 931), (440, 939), (444, 941), (448, 949), (615, 0)],
  [(664, 945), (656, 501), (663, 0)],
  [(319, 903), (320, 907), (321, 917), (322, 919), (323, 923), (324, 927), (325, 929), (326, 931), (327, 939), (328, 941), (329, 949), (615, 0)],
  [(334, 903), (352, 907), (368, 917), (380, 919), (390, 923), (391, 927), (392, 929), (393, 931), (394, 939), (395, 941), (396, 949), (615, 0)],
  [(651, 947), (664, 945), (666, 901), (667, 921), (347, 905), (363, 915), (381, 919), (397, 925), (398, 927), (402, 943), (628, 0)],
  [(651, 947), (664, 945), (666, 901), (667, 921), (668, 923), (650, 943), (652, 915), (654, 918), (640, 928), (382, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(655, 519), (657, 527), (666, 901), (667, 921), (665, 528), (255, 501), (269, 511), (281, 515), (309, 539), (310, 543), (311, 547), (634, 0)],
  [(253, 501), (267, 511), (279, 515), (291, 523), (295, 529), (296, 535), (297, 537), (298, 539), (299, 543), (300, 545), (301, 547), (633, 0)],
  [(664, 945), (666, 901), (667, 921), (671, 525), (660, 935), (670, 0)],
  [(343, 903), (358, 907), (377, 917), (386, 919), (402, 923), (413, 927), (421, 929), (429, 931), (439, 939), (443, 941), (447, 949), (615, 0)],
  [(673, 943), (672, 914), (363, 923), (652, 0)],
  [(667, 921), (454, 1001), (479, 1005), (495, 1009), (509, 1019), (629, 0)],
  [(141, 403), (160, 407), (177, 411), (193, 415), (203, 419), (232, 429), (240, 439), (241, 443), (242, 447), (636, 0)],
  [(676, 435), (636, 418), (197, 421), (204, 437), (208, 445), (624, 0)],
  [(667, 921), (332, 903), (351, 907), (369, 923), (370, 927), (373, 933), (629, 0)],
  [(671, 525), (258, 501), (272, 511), (284, 515), (307, 529), (314, 539), (659, 0)],
  [(676, 435), (1, 307), (6, 325), (8, 329), (9, 331), (11, 337), (12, 339), (631, 0)],
  [(89, 323), (105, 329), (110, 331), (117, 335), (121, 337), (130, 349), (614, 0)],
  [(2, 301), (26, 305), (41, 309), (47, 321), (48, 325), (50, 335), (51, 337), (52, 339), (53, 343), (54, 345), (55, 347), (637, 0)],
  [(671, 525), (259, 501), (273, 511), (285, 515), (308, 529), (315, 539), (659, 0)],
  [(671, 525), (256, 501), (270, 511), (282, 515), (306, 529), (312, 539), (659, 0)],
  [(671, 525), (250, 501), (264, 511), (274, 515), (275, 529), (276, 539), (659, 0)],
  [(667, 921), (408, 925), (438, 941), (638, 0)],
  [(655, 519), (657, 527), (671, 525), (679, 535), (683, 537), (684, 531), (685, 513), (644, 332), (35, 307), (112, 335), (641, 0)],
  [(676, 435), (134, 403), (153, 407), (170, 411), (181, 415), (182, 419), (183, 427), (184, 439), (185, 445), (627, 0)],
  [(13, 301), (30, 305), (45, 309), (93, 325), (118, 335), (122, 337), (686, 939), (669, 940), (385, 919), (401, 923), (637, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(686, 939), (689, 349), (669, 940), (385, 919), (401, 923), (682, 311), (687, 302), (14, 305), (15, 309), (20, 335), (637, 0)],
  [(689, 349), (690, 324), (18, 303), (33, 307), (48, 311), (91, 335), (641, 0)],
  [(0, 303), (1, 307), (5, 323), (8, 329), (9, 331), (626, 0)],
  [(655, 519), (657, 527), (671, 525), (679, 535), (683, 537), (684, 531), (685, 513), (686, 939), (689, 349), (669, 940), (385, 919), (401, 923), (682, 311), (692, 301), (691, 336), (21, 303), (113, 333), (644, 0)],
  [(693, 346), (25, 303), (39, 307), (55, 311), (681, 0)],
  [(686, 939), (694, 338), (669, 940), (12, 301), (22, 303), (29, 305), (36, 307), (44, 309), (86, 323), (92, 325), (114, 333), (119, 337), (125, 347), (126, 349), (436, 935), (642, 0)],
  [(23, 303), (37, 307), (87, 323), (103, 329), (108, 331), (123, 339), (128, 349), (626, 0)],
  [(671, 525), (249, 501), (260, 511), (261, 515), (262, 529), (263, 539), (659, 0)],
  [(671, 525), (252, 501), (266, 511), (278, 515), (292, 529), (293, 539), (659, 0)],
  [(339, 903), (354, 907), (373, 917), (383, 919), (399, 923), (409, 927), (417, 929), (425, 931), (433, 939), (434, 941), (435, 949), (615, 0)],
  [(697, 509), (698, 523), (699, 933), (357, 907), (412, 927), (420, 929), (428, 931), (695, 0)],
  [(699, 933), (341, 903), (356, 907), (375, 917), (411, 927), (419, 929), (427, 931), (442, 949), (686, 0)],
  [(699, 933), (701, 939), (674, 940), (357, 907), (385, 919), (401, 923), (412, 927), (420, 929), (428, 931), (700, 342), (682, 311), (696, 0)],
  [(702, 318), (16, 303), (31, 307), (46, 311), (66, 323), (68, 329), (69, 331), (71, 337), (72, 339), (73, 343), (75, 347), (76, 349), (625, 0)],
  [(699, 933), (701, 939), (3, 301), (27, 305), (42, 309), (56, 321), (57, 325), (59, 335), (60, 337), (61, 339), (62, 343), (63, 345), (64, 347), (674, 940), (357, 907), (385, 919), (401, 923), (412, 927), (420, 929), (428, 931), (637, 0)],
  [(699, 933), (701, 939), (704, 317), (674, 940), (703, 326), (357, 907), (385, 919), (401, 923), (412, 927), (420, 929), (428, 931), (7, 301), (28, 305), (43, 309), (90, 325), (95, 335), (96, 337), (97, 339), (100, 347), (637, 0)],
  [(655, 519), (657, 527), (671, 525), (255, 501), (269, 511), (281, 515), (309, 539), (310, 543), (311, 547), (634, 0)],
  [(7, 301), (19, 303), (34, 307), (49, 311), (58, 317), (67, 319), (94, 329), (95, 335), (96, 337), (97, 339), (98, 343), (99, 345), (100, 347), (101, 349), (621, 0)],
  [(676, 435), (688, 413), (707, 327), (631, 402), (635, 432), (140, 0)],
  [(676, 435), (131, 403), (145, 407), (146, 411), (147, 415), (148, 419), (149, 427), (150, 439), (151, 445), (627, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(676, 435), (688, 413), (707, 327), (709, 405), (133, 403), (164, 409), (172, 421), (173, 423), (179, 445), (631, 0)],
  [(676, 435), (132, 403), (152, 407), (164, 411), (165, 415), (166, 419), (167, 427), (168, 439), (169, 445), (627, 0)],
  [(688, 413), (707, 327), (709, 405), (711, 409), (187, 421), (188, 423), (189, 425), (192, 433), (195, 445), (632, 0)],
  [(688, 413), (707, 327), (709, 405), (711, 409), (712, 415), (636, 438), (211, 421), (215, 423), (220, 425), (237, 433), (244, 445), (632, 0)],
  [(709, 405), (713, 428), (191, 415), (210, 421), (214, 423), (219, 425), (223, 427), (231, 433), (233, 437), (234, 439), (236, 445), (623, 0)],
  [(688, 413), (707, 327), (709, 405), (711, 409), (714, 442), (212, 421), (216, 423), (221, 425), (235, 429), (238, 433), (247, 445), (632, 0)],
  [(715, 418), (186, 415), (198, 423), (200, 427), (201, 429), (205, 439), (207, 443), (677, 0)],
  [(655, 519), (657, 527), (671, 525), (676, 435), (679, 535), (683, 537), (684, 531), (685, 513), (688, 413), (697, 509), (698, 523), (706, 529), (707, 327), (709, 405), (711, 409), (155, 421), (156, 423), (162, 445), (681, 347), (631, 324), (680, 301), (93, 349), (644, 0)],
  [(655, 519), (657, 527), (671, 525), (679, 535), (683, 537), (684, 531), (685, 513), (697, 509), (698, 523), (706, 529), (707, 327), (717, 407), (681, 347), (716, 334), (10, 301), (118, 349), (644, 0)],
  [(655, 519), (657, 527), (671, 525), (679, 535), (683, 537), (684, 531), (685, 513), (697, 509), (698, 523), (706, 529), (1, 301), (32, 321), (38, 345), (39, 347), (40, 349), (644, 0)],
  [(707, 327), (65, 319), (77, 323), (79, 331), (80, 335), (614, 0)],
  [(655, 519), (657, 527), (671, 525), (679, 535), (683, 537), (684, 531), (685, 513), (697, 509), (698, 523), (706, 529), (707, 327), (644, 300), (4, 319), (692, 0)],
  [(719, 307), (721, 320), (78, 329), (81, 337), (720, 0)],
  [(709, 405), (711, 409), (719, 307), (722, 348), (76, 319), (84, 321), (93, 325), (106, 329), (111, 331), (118, 335), (122, 337), (710, 411), (718, 402), (136, 421), (137, 423), (143, 445), (708, 0)],
  [(707, 327), (74, 319), (88, 323), (104, 329), (109, 331), (116, 335), (120, 337), (129, 349), (614, 0)],
  [(707, 327), (719, 307), (724, 345), (723, 346), (75, 319), (681, 0)],
  [(707, 327), (725, 332), (35, 307), (70, 319), (85, 323), (102, 329), (107, 331), (112, 335), (113, 337), (115, 349), (614, 0)],
  [(688, 413), (709, 405), (711, 409), (476, 1003), (493, 1007), (508, 1011), (521, 1021), (540, 1031), (135, 419), (137, 423), (138, 425), (139, 427), (140, 433), (142, 441), (143, 445), (643, 0)],
  [(559, 1207), (560, 1211), (561, 1215), (562, 1221), (563, 1227), (564, 1239), (565, 1243), (617, 0)],
  [(573, 1207), (583, 1211), (590, 1215), (599, 1221), (605, 1227), (611, 1239), (613, 1243), (617, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(728, 1205), (729, 1247), (617, 1226), (592, 1219), (600, 1225), (603, 1229), (604, 1245), (618, 0)],
  [(676, 435), (144, 403), (163, 407), (180, 411), (196, 415), (209, 419), (230, 427), (245, 439), (248, 445), (627, 0)],
  [(701, 939), (340, 903), (355, 907), (374, 917), (384, 919), (400, 923), (410, 927), (418, 929), (426, 931), (436, 941), (437, 949), (615, 0)],
  [(699, 933), (701, 939), (452, 1001), (466, 1003), (478, 1005), (483, 1007), (494, 1009), (498, 1019), (499, 1021), (500, 1023), (501, 1025), (502, 1029), (503, 1035), (504, 1037), (505, 1043), (506, 1045), (507, 1047), (508, 1049), (649, 0)],
  [(699, 933), (701, 939), (733, 1011), (639, 1038), (481, 1005), (497, 1009), (527, 1025), (649, 0)],
  [(457, 1027), (459, 1031), (462, 1039), (616, 0)],
  [(733, 1011), (735, 1001), (734, 1046), (529, 1027), (539, 1031), (554, 1039), (616, 0)],
  [(688, 413), (709, 405), (711, 409), (731, 447), (522, 1031), (523, 1039), (643, 0)],
  [(688, 413), (709, 405), (711, 409), (731, 447), (733, 1011), (737, 1023), (736, 1018), (510, 1031), (511, 1039), (643, 0)],
  [(731, 447), (536, 1029), (546, 1035), (551, 1037), (555, 1039), (557, 1043), (727, 0)],
  [(688, 413), (709, 405), (711, 409), (731, 447), (135, 419), (137, 423), (138, 425), (139, 427), (140, 433), (142, 441), (143, 445), (739, 1049), (733, 1011), (738, 1044), (643, 1030), (538, 0)],
  [(651, 947), (664, 945), (701, 939), (728, 1205), (730, 1214), (575, 1209), (585, 1225), (586, 1233), (587, 1235), (588, 1237), (648, 0)],
  [(728, 1205), (729, 1247), (741, 1242), (589, 1215), (593, 1219), (602, 1225), (606, 1229), (612, 1245), (618, 0)],
  [(651, 947), (664, 945), (701, 939), (728, 1205), (576, 1209), (601, 1225), (607, 1233), (608, 1235), (609, 1237), (610, 1243), (648, 0)],
  [(651, 947), (664, 945), (701, 939), (728, 1205), (743, 1239), (742, 1210), (574, 1209), (578, 1225), (579, 1233), (580, 1235), (581, 1237), (582, 1243), (648, 0)],
  [(729, 1247), (744, 1220), (577, 1211), (584, 1215), (591, 1219), (594, 1229), (595, 1235), (596, 1237), (597, 1239), (598, 1245), (619, 0)],
  [(651, 947), (664, 945), (667, 921), (699, 933), (701, 939), (728, 1205), (450, 1001), (463, 1005), (465, 1009), (467, 1019), (468, 1025), (475, 1047), (629, 902), (678, 917), (331, 915), (346, 949), (745, 1206), (566, 1209), (567, 1221), (568, 1225), (569, 1233), (570, 1235), (571, 1237), (572, 1243), (648, 0)],
  [(651, 947), (664, 945), (666, 901), (667, 921), (673, 943), (701, 939), (335, 903), (347, 905), (353, 907), (363, 915), (369, 917), (381, 919), (397, 925), (398, 927), (401, 941), (405, 949), (628, 0)],
  [(733, 1011), (736, 1022), (639, 1000), (455, 0)],
  [(667, 921), (699, 933), (747, 923), (675, 1021), (748, 1006), (451, 1001), (477, 1005), (482, 1009), (629, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(733, 1011), (749, 1024), (456, 1001), (485, 1007), (514, 1021), (639, 0)],
  [(750, 1046), (492, 1007), (520, 1021), (525, 1023), (736, 0)],
  [(747, 923), (733, 1011), (746, 1003), (751, 1018), (453, 1001), (484, 1007), (509, 1021), (513, 1047), (639, 0)],
  [(676, 435), (142, 403), (161, 407), (178, 411), (194, 415), (206, 419), (227, 427), (243, 439), (246, 445), (627, 0)],
  [(688, 413), (709, 405), (711, 409), (731, 447), (753, 441), (215, 423), (220, 425), (237, 433), (643, 0)],
  [(676, 435), (138, 403), (157, 407), (174, 411), (189, 415), (199, 419), (218, 427), (220, 439), (222, 445), (627, 0)],
  [(688, 413), (709, 405), (711, 409), (731, 447), (753, 441), (755, 425), (188, 423), (192, 433), (643, 0)],
  [(676, 435), (140, 403), (159, 407), (176, 411), (192, 415), (202, 419), (224, 427), (237, 439), (239, 445), (627, 0)],
  [(688, 413), (709, 405), (711, 409), (731, 447), (753, 441), (755, 425), (757, 433), (643, 1030), (459, 1001), (538, 1045), (539, 1047), (540, 1049), (639, 0)],
  [(707, 327), (53, 311), (62, 317), (73, 319), (83, 321), (127, 345), (696, 0)],
  [(731, 447), (759, 343), (17, 303), (47, 311), (56, 317), (82, 339), (726, 0)],
  [(699, 933), (706, 529), (731, 447), (747, 923), (759, 343), (760, 321), (342, 903), (357, 907), (376, 917), (385, 919), (412, 927), (420, 929), (428, 931), (446, 949), (682, 311), (704, 317), (705, 344), (24, 303), (124, 339), (726, 0)],
  [(676, 435), (754, 439), (756, 415), (758, 422), (137, 403), (156, 407), (173, 411), (627, 0)],
  [(676, 435), (762, 426), (158, 407), (175, 411), (190, 415), (223, 429), (225, 437), (226, 439), (228, 443), (622, 0)],
  [(731, 447), (135, 403), (154, 407), (171, 411), (186, 415), (198, 423), (200, 427), (201, 429), (205, 439), (207, 443), (677, 0)],
  [(666, 901), (667, 921), (671, 525), (673, 943), (701, 939), (706, 529), (732, 935), (761, 941), (338, 903), (366, 915), (372, 917), (432, 949), (665, 0)],
  [(761, 941), (765, 931), (464, 1003), (484, 1019), (486, 1029), (487, 1035), (488, 1037), (489, 1039), (490, 1043), (491, 1045), (493, 1049), (751, 0)],
  [(761, 941), (765, 931), (766, 1007), (733, 1011), (752, 1034), (460, 1001), (516, 1021), (545, 1047), (639, 0)],
  [(732, 935), (747, 923), (761, 941), (765, 931), (767, 1028), (458, 1001), (480, 1005), (496, 1009), (515, 1021), (526, 1025), (530, 1033), (535, 1047), (646, 0)],
  [(676, 435), (688, 413), (709, 405), (711, 409), (731, 447), (753, 441), (755, 425), (764, 419), (521, 1021), (536, 1029), (540, 1031), (541, 1033), (546, 1035), (558, 1045), (739, 403), (763, 444), (162, 407), (213, 421), (217, 423), (229, 427), (247, 443), (630, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(731, 447), (747, 923), (761, 941), (764, 419), (765, 931), (766, 1007), (733, 1011), (769, 1049), (768, 1044), (519, 1021), (534, 1029), (538, 1031), (544, 1035), (740, 403), (763, 444), (162, 407), (179, 411), (195, 415), (236, 429), (244, 439), (247, 443), (636, 0)],
  [(747, 923), (761, 941), (765, 931), (770, 1002), (469, 1029), (470, 1035), (474, 1045), (476, 1049), (746, 0)],
  [(761, 941), (765, 931), (766, 1007), (771, 1042), (733, 1011), (473, 1003), (512, 1019), (524, 1023), (528, 1027), (533, 1029), (537, 1031), (543, 1035), (556, 1045), (557, 1049), (616, 0)],
  [(761, 941), (765, 931), (766, 1007), (772, 1038), (472, 1003), (511, 1019), (518, 1021), (523, 1023), (532, 1029), (542, 1035), (552, 1043), (553, 1045), (555, 1049), (736, 0)],
  [(761, 941), (765, 931), (346, 903), (361, 907), (389, 919), (416, 927), (424, 929), (733, 1011), (766, 1007), (773, 1036), (461, 1001), (471, 1003), (517, 1021), (531, 1029), (547, 1039), (548, 1043), (549, 1045), (550, 1047), (551, 1049), (639, 0)],
  [(461, 1001), (471, 1003), (488, 1007), (504, 1011), (517, 1021), (531, 1029), (547, 1039), (548, 1043), (549, 1045), (550, 1047), (551, 1049), (639, 0)],
  [(701, 939), (761, 941), (774, 949), (775, 1037), (674, 916), (351, 907), (367, 919), (370, 927), (371, 929), (773, 0)],
  [(651, 947), (664, 945), (701, 939), (728, 1205), (747, 923), (761, 941), (765, 931), (774, 949), (776, 902), (330, 907), (331, 915), (332, 917), (333, 919), (336, 927), (337, 929), (745, 1206), (566, 1209), (567, 1221), (568, 1225), (569, 1233), (570, 1235), (571, 1237), (572, 1243), (648, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 710 then (if i < 670 then hintsAtPart0[i-650]?.getD [] else (if i < 690 then hintsAtPart1[i-670]?.getD [] else hintsAtPart2[i-690]?.getD [])) else (if i < 750 then (if i < 730 then hintsAtPart3[i-710]?.getD [] else hintsAtPart4[i-730]?.getD []) else (if i < 770 then hintsAtPart5[i-750]?.getD [] else hintsAtPart6[i-770]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (650+i)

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
theorem allSeedsChunk640 : (List.range' 640 10).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 650) : testSeed i = true := by
  have partition : List.range 650 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 16) ++ (List.range' 576 16) ++ (List.range' 592 16) ++ (List.range' 608 16) ++ (List.range' 624 16) ++ (List.range' 640 10) := by decide +kernel
  have all : (List.range 650).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528, allSeedsChunk544, allSeedsChunk560, allSeedsChunk576, allSeedsChunk592, allSeedsChunk608, allSeedsChunk624, allSeedsChunk640]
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
theorem allRupChunk120 : (List.range' 120 8).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 128) : testRup i = true := by
  have partition : List.range 128 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 8) := by decide +kernel
  have all : (List.range 128).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 650 777 allSeeds
  · intro j lo hi
    have check := allRup (j-650) (by omega)
    have e : 650+(j-650) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30739_aux

theorem PEqualNP.Outside.L_lib_30739 :
    let N : List (List ℕ) := [[1, 2], [9, 10], [11, 12], [13, 14], [16, 17], [6, 19], [7, 20], [21, 22], [0, 24], [2, 3, 10], [2, 3], [3, 4, 12], [3, 4], [4, 5, 14, 15], [4, 5, 15], [4, 5], [5, 6, 17, 18], [5, 6, 18], [5, 6], [6, 7], [7, 8], [0, 8, 22, 23], [0, 8, 23], [0, 8], [0, 1]]
    ∀ M : List (List ℕ), M.length = 25 →
      (∀ v : ℕ, v < 25 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 25 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 15 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30739_aux.verified M hM
