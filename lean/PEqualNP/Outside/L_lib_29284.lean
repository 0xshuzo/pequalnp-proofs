import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29284_aux
def base : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [16, 17], [5, 18], [6, 7], [7, 8], [19, 20], [9, 21], [10, 22], [0, 23], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5, 17], [4, 5], [5, 6], [8, 9, 20], [8, 9], [9, 10], [0, 10], [0, 1]]
def n : ℕ := 24
def s : ℕ := 7
def t : ℕ := 14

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
  [193, 195],
  [193, 199],
  [193, 205],
  [193, 207],
  [193, 209],
  [193, 213],
  [193, 219],
  [193, 231],
  [193, 235],
  [193, 239],
  [195, 197],
  [195, 207],
  [195, 211],
  [195, 215],
  [195, 217],
  [195, 219],
  [195, 221],
  [195, 223],
  [195, 225],
  [195, 231]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [195, 233],
  [195, 237],
  [197, 199],
  [197, 205],
  [197, 207],
  [197, 209],
  [197, 213],
  [197, 219],
  [197, 231],
  [197, 235],
  [197, 239],
  [199, 207],
  [199, 211],
  [199, 215],
  [199, 217],
  [199, 219],
  [199, 221],
  [199, 223],
  [199, 225],
  [199, 231]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [199, 233],
  [199, 237],
  [205, 207],
  [205, 211],
  [205, 215],
  [205, 217],
  [205, 219],
  [205, 221],
  [205, 223],
  [205, 225],
  [205, 231],
  [205, 233],
  [205, 237],
  [207, 209],
  [207, 213],
  [207, 215],
  [207, 217],
  [207, 221],
  [207, 227],
  [207, 233]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [207, 235],
  [207, 237],
  [207, 239],
  [209, 211],
  [209, 215],
  [209, 217],
  [209, 219],
  [209, 221],
  [209, 223],
  [209, 225],
  [209, 231],
  [209, 233],
  [209, 237],
  [211, 213],
  [211, 219],
  [211, 235],
  [211, 239],
  [213, 215],
  [213, 217],
  [213, 219]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [213, 221],
  [213, 223],
  [213, 225],
  [213, 231],
  [213, 233],
  [213, 237],
  [215, 217],
  [215, 219],
  [215, 225],
  [215, 227],
  [215, 231],
  [215, 235],
  [215, 239],
  [217, 219],
  [217, 225],
  [217, 227],
  [217, 233],
  [217, 235],
  [217, 239],
  [219, 221]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [219, 227],
  [219, 231],
  [219, 233],
  [219, 235],
  [219, 237],
  [219, 239],
  [221, 225],
  [221, 231],
  [221, 235],
  [221, 239],
  [223, 227],
  [223, 235],
  [223, 239],
  [225, 227],
  [225, 235],
  [225, 239],
  [227, 231],
  [231, 233],
  [231, 235],
  [231, 237]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [231, 239],
  [233, 235],
  [233, 239],
  [235, 237],
  [237, 239],
  [289, 291],
  [289, 295],
  [289, 299],
  [289, 309],
  [289, 311],
  [289, 315],
  [289, 321],
  [289, 327],
  [289, 331],
  [289, 335],
  [291, 293],
  [291, 297],
  [291, 307],
  [291, 311],
  [291, 313]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [291, 319],
  [291, 323],
  [291, 325],
  [291, 327],
  [291, 329],
  [291, 331],
  [291, 333],
  [293, 295],
  [293, 299],
  [293, 309],
  [293, 311],
  [293, 315],
  [293, 321],
  [293, 327],
  [293, 331],
  [293, 335],
  [295, 297],
  [295, 307],
  [295, 309],
  [295, 311]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [295, 313],
  [295, 315],
  [295, 319],
  [295, 321],
  [295, 323],
  [295, 325],
  [295, 327],
  [295, 329],
  [295, 331],
  [295, 333],
  [295, 335],
  [297, 299],
  [297, 309],
  [297, 311],
  [297, 315],
  [297, 321],
  [297, 331],
  [297, 335],
  [299, 307],
  [299, 309]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [299, 311],
  [299, 313],
  [299, 319],
  [299, 323],
  [299, 325],
  [299, 327],
  [299, 329],
  [299, 331],
  [299, 333],
  [299, 335],
  [307, 309],
  [307, 311],
  [307, 315],
  [307, 321],
  [307, 325],
  [307, 335],
  [309, 313],
  [309, 315],
  [309, 319],
  [309, 323]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [309, 325],
  [309, 327],
  [309, 329],
  [309, 331],
  [309, 333],
  [311, 313],
  [311, 315],
  [311, 319],
  [311, 323],
  [311, 329],
  [311, 331],
  [311, 333],
  [313, 315],
  [313, 321],
  [313, 327],
  [313, 331],
  [313, 335],
  [315, 319],
  [315, 323],
  [315, 325]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [315, 327],
  [315, 329],
  [315, 331],
  [315, 333],
  [315, 335],
  [319, 321],
  [319, 327],
  [319, 331],
  [319, 335],
  [321, 323],
  [321, 327],
  [321, 329],
  [321, 331],
  [321, 333],
  [323, 331],
  [323, 335],
  [325, 335],
  [327, 329],
  [327, 331],
  [327, 335]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [329, 331],
  [329, 335],
  [331, 333],
  [331, 335],
  [333, 335],
  [385, 387],
  [385, 391],
  [385, 395],
  [385, 399],
  [385, 405],
  [385, 409],
  [385, 411],
  [385, 419],
  [385, 423],
  [385, 431],
  [387, 389],
  [387, 393],
  [387, 397],
  [387, 407],
  [387, 413]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [387, 415],
  [387, 421],
  [387, 429],
  [389, 391],
  [389, 395],
  [389, 399],
  [389, 405],
  [389, 409],
  [389, 411],
  [389, 419],
  [389, 423],
  [389, 431],
  [391, 393],
  [391, 397],
  [391, 407],
  [391, 413],
  [391, 415],
  [391, 421],
  [391, 429],
  [393, 395]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [393, 399],
  [393, 405],
  [393, 409],
  [393, 411],
  [393, 419],
  [393, 423],
  [393, 431],
  [395, 397],
  [395, 407],
  [395, 413],
  [395, 415],
  [395, 421],
  [395, 429],
  [397, 399],
  [397, 405],
  [397, 409],
  [397, 411],
  [397, 419],
  [397, 423],
  [397, 431]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [399, 407],
  [399, 413],
  [399, 415],
  [399, 421],
  [399, 429],
  [405, 407],
  [405, 413],
  [405, 415],
  [405, 421],
  [405, 425],
  [405, 429],
  [407, 409],
  [407, 411],
  [407, 419],
  [407, 423],
  [407, 431],
  [409, 413],
  [409, 415],
  [409, 421],
  [409, 429]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [411, 413],
  [411, 415],
  [411, 421],
  [411, 429],
  [413, 419],
  [413, 423],
  [413, 431],
  [415, 419],
  [415, 423],
  [415, 431],
  [419, 421],
  [419, 425],
  [419, 429],
  [421, 423],
  [421, 431],
  [423, 429],
  [429, 431],
  [483, 485],
  [483, 489],
  [483, 495]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [483, 499],
  [483, 503],
  [483, 505],
  [483, 507],
  [483, 511],
  [483, 515],
  [483, 517],
  [483, 519],
  [483, 521],
  [483, 525],
  [485, 487],
  [485, 491],
  [485, 495],
  [485, 499],
  [485, 507],
  [485, 515],
  [485, 519],
  [485, 525],
  [487, 489],
  [487, 495]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [487, 499],
  [487, 503],
  [487, 505],
  [487, 507],
  [487, 509],
  [487, 511],
  [487, 515],
  [487, 517],
  [487, 519],
  [487, 525],
  [489, 491],
  [489, 495],
  [489, 499],
  [489, 507],
  [489, 525],
  [491, 503],
  [491, 505],
  [491, 509],
  [491, 511],
  [491, 515]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [491, 517],
  [491, 519],
  [495, 503],
  [495, 505],
  [495, 507],
  [495, 509],
  [495, 511],
  [495, 517],
  [495, 519],
  [499, 503],
  [499, 505],
  [499, 507],
  [499, 509],
  [499, 511],
  [499, 517],
  [499, 519],
  [503, 505],
  [503, 507],
  [503, 513],
  [503, 521]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [503, 525],
  [505, 507],
  [505, 515],
  [505, 519],
  [505, 525],
  [507, 511],
  [507, 515],
  [507, 517],
  [507, 519],
  [507, 521],
  [507, 525],
  [509, 525],
  [511, 515],
  [511, 519],
  [511, 525],
  [513, 515],
  [513, 519],
  [515, 521],
  [517, 525],
  [519, 521]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [519, 525],
  [723, 731],
  [723, 735],
  [723, 747],
  [723, 749],
  [723, 753],
  [723, 755],
  [723, 757],
  [723, 761],
  [731, 733],
  [731, 737],
  [731, 741],
  [731, 745],
  [731, 749],
  [731, 755],
  [731, 757],
  [731, 763],
  [731, 767],
  [733, 735],
  [733, 747]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [733, 749],
  [733, 753],
  [733, 755],
  [733, 757],
  [733, 761],
  [735, 737],
  [735, 741],
  [735, 745],
  [735, 747],
  [735, 749],
  [735, 753],
  [735, 757],
  [735, 763],
  [735, 767],
  [737, 747],
  [737, 749],
  [737, 753],
  [737, 755],
  [737, 757],
  [737, 761]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [741, 747],
  [741, 749],
  [741, 753],
  [741, 755],
  [741, 757],
  [741, 761],
  [745, 747],
  [745, 753],
  [745, 755],
  [745, 757],
  [745, 761],
  [747, 749],
  [747, 755],
  [747, 757],
  [747, 763],
  [747, 767],
  [749, 753],
  [749, 755],
  [749, 757],
  [749, 759]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [749, 761],
  [749, 763],
  [749, 767],
  [753, 755],
  [753, 757],
  [753, 763],
  [753, 767],
  [755, 757],
  [755, 761],
  [755, 763],
  [755, 767],
  [757, 761],
  [757, 763],
  [757, 767],
  [761, 763],
  [761, 767],
  [865, 871],
  [865, 893],
  [867, 871],
  [867, 879]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [867, 881],
  [867, 883],
  [867, 885],
  [867, 891],
  [867, 899],
  [867, 903],
  [867, 905],
  [867, 907],
  [867, 909],
  [867, 911],
  [869, 871],
  [869, 893],
  [871, 879],
  [871, 881],
  [871, 883],
  [871, 885],
  [871, 887],
  [871, 889],
  [871, 891],
  [871, 895]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [871, 903],
  [871, 905],
  [871, 907],
  [871, 909],
  [871, 911],
  [879, 893],
  [879, 911],
  [881, 885],
  [881, 887],
  [881, 891],
  [881, 893],
  [881, 897],
  [881, 899],
  [881, 907],
  [881, 911],
  [883, 893],
  [883, 911],
  [885, 891],
  [885, 893],
  [885, 897]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [885, 899],
  [885, 905],
  [885, 907],
  [885, 911],
  [887, 891],
  [887, 893],
  [887, 903],
  [887, 907],
  [887, 911],
  [889, 893],
  [891, 893],
  [891, 899],
  [891, 907],
  [891, 911],
  [893, 895],
  [893, 899],
  [893, 903],
  [893, 905],
  [893, 907],
  [893, 909]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [893, 911],
  [897, 899],
  [897, 907],
  [897, 911],
  [899, 907],
  [899, 911],
  [903, 911],
  [905, 911],
  [907, 911],
  [909, 911],
  [1009, 1011],
  [1009, 1015],
  [1009, 1019],
  [1009, 1023],
  [1009, 1035],
  [1009, 1041],
  [1009, 1043],
  [1009, 1053],
  [1009, 1055],
  [1011, 1013]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [1011, 1017],
  [1011, 1023],
  [1011, 1031],
  [1011, 1033],
  [1011, 1039],
  [1011, 1045],
  [1011, 1047],
  [1011, 1053],
  [1013, 1015],
  [1013, 1019],
  [1013, 1023],
  [1013, 1035],
  [1013, 1041],
  [1013, 1043],
  [1013, 1047],
  [1013, 1055],
  [1015, 1017],
  [1015, 1023],
  [1015, 1031],
  [1015, 1033]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [1015, 1039],
  [1015, 1045],
  [1015, 1047],
  [1015, 1053],
  [1017, 1019],
  [1017, 1023],
  [1017, 1035],
  [1017, 1041],
  [1017, 1043],
  [1017, 1053],
  [1017, 1055],
  [1019, 1031],
  [1019, 1033],
  [1019, 1039],
  [1019, 1045],
  [1019, 1047],
  [1019, 1053],
  [1021, 1023],
  [1023, 1031],
  [1023, 1033]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [1023, 1035],
  [1023, 1037],
  [1023, 1039],
  [1023, 1041],
  [1023, 1045],
  [1023, 1047],
  [1023, 1053],
  [1023, 1055],
  [1031, 1035],
  [1031, 1041],
  [1031, 1043],
  [1031, 1047],
  [1031, 1055],
  [1033, 1035],
  [1033, 1041],
  [1033, 1043],
  [1033, 1047],
  [1033, 1055],
  [1035, 1039],
  [1035, 1045]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [1035, 1047],
  [1035, 1053],
  [1039, 1041],
  [1039, 1043],
  [1039, 1053],
  [1039, 1055],
  [1041, 1045],
  [1041, 1053],
  [1043, 1045],
  [1043, 1047],
  [1043, 1053],
  [1045, 1047],
  [1045, 1055],
  [1047, 1049],
  [1047, 1055],
  [1053, 1055],
  [1109, 1111],
  [1109, 1115],
  [1109, 1119],
  [1109, 1123]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [1109, 1131],
  [1109, 1137],
  [1109, 1139],
  [1109, 1145],
  [1109, 1149],
  [1111, 1113],
  [1111, 1123],
  [1111, 1127],
  [1111, 1129],
  [1111, 1131],
  [1111, 1133],
  [1111, 1135],
  [1111, 1137],
  [1111, 1141],
  [1111, 1149],
  [1113, 1115],
  [1113, 1119],
  [1113, 1123],
  [1113, 1127],
  [1113, 1131]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [1113, 1137],
  [1113, 1139],
  [1113, 1145],
  [1113, 1149],
  [1115, 1127],
  [1115, 1129],
  [1115, 1133],
  [1115, 1135],
  [1115, 1137],
  [1115, 1141],
  [1119, 1123],
  [1119, 1127],
  [1119, 1129],
  [1119, 1133],
  [1119, 1135],
  [1119, 1137],
  [1119, 1141],
  [1123, 1127],
  [1123, 1129],
  [1123, 1131]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [1123, 1133],
  [1123, 1135],
  [1123, 1137],
  [1123, 1141],
  [1127, 1129],
  [1127, 1131],
  [1127, 1137],
  [1127, 1139],
  [1127, 1141],
  [1127, 1143],
  [1127, 1145],
  [1127, 1149],
  [1129, 1131],
  [1129, 1137],
  [1129, 1143],
  [1129, 1145],
  [1129, 1149],
  [1131, 1133],
  [1131, 1135],
  [1131, 1137]
]

def rowsAtPart36 : Array (List ℕ) := #[
  [1131, 1141],
  [1131, 1149],
  [1133, 1137],
  [1133, 1139],
  [1133, 1145],
  [1133, 1149],
  [1135, 1137],
  [1135, 1139],
  [1135, 1143],
  [1135, 1145],
  [1135, 1149],
  [1137, 1139],
  [1137, 1141],
  [1137, 1143],
  [1137, 1145],
  [1137, 1149],
  [1141, 1143],
  [1141, 1145],
  [1141, 1149],
  [194, 198, 204, 206, 208, 212, 216, 218, 224, 230, 234, 238]
]

def rowsAtPart37 : Array (List ℕ) := #[
  [290, 294, 298, 308, 310, 314, 320, 326, 330, 334],
  [386, 390, 394, 398, 404, 408, 410, 418, 422, 430],
  [866, 870, 880, 884, 890, 892, 898, 906, 910],
  [722, 732, 736, 740, 744, 746, 748, 752, 756, 762, 766],
  [1110, 1114, 1118, 1122, 1126, 1130, 1136, 1142, 1144, 1148],
  [194, 198, 204, 206, 208, 212, 214, 218, 224, 226, 232, 234, 238],
  [194, 198, 204, 208, 212, 214, 220, 226, 234, 238],
  [290, 294, 298, 306, 308, 314, 322, 326, 328, 330, 332, 334],
  [1010, 1014, 1018, 1022, 1034, 1040, 1042, 1046, 1054],
  [878, 880, 882, 884, 898, 902, 904, 906, 908, 910, 1108, 1110, 1112, 1126, 1128, 1130, 1132, 1134, 1136, 1140],
  [482, 486, 490, 494, 498, 502, 506, 514, 518, 524],
  [482, 486, 490, 494, 498, 504, 506, 512, 520, 524],
  [290, 294, 298, 308, 314, 320, 328, 330, 334],
  [290, 294, 298, 312, 314, 320, 326, 328, 334, 384, 388, 392, 396, 404, 406, 412, 414, 418, 420, 428],
  [290, 294, 298, 308, 312, 314, 320, 322, 326, 334, 384, 388, 392, 396, 406, 412, 414, 420, 424, 428],
  [722, 732, 736, 740, 744, 748, 754, 756, 762, 766],
  [298, 322, 328, 330, 1008, 1010, 1012, 1014, 1016, 1020, 1030, 1032, 1034, 1036, 1038, 1040, 1044, 1046, 1052, 1054],
  [1010, 1014, 1018, 1022, 1032, 1034, 1042, 1048, 1054],
  [722, 730, 732, 734, 736, 740, 746, 752, 754, 756, 758, 760, 762, 766],
  [482, 484, 488, 502, 504, 506, 508, 510, 516, 870, 878, 880, 882, 884, 896, 898, 902, 904, 906, 908]
]

def rowsAtPart38 : Array (List ℕ) := #[
  [866, 870, 880, 884, 890, 892, 896, 906, 910],
  [748, 752, 754, 756, 864, 866, 868, 878, 880, 882, 884, 886, 888, 890, 894, 902, 904, 906, 908, 910],
  [866, 870, 880, 884, 886, 892, 898, 906, 910],
  [870, 878, 880, 884, 898, 902, 904, 906, 910, 1108, 1112, 1122, 1126, 1128, 1130, 1132, 1134, 1136, 1140, 1148],
  [870, 878, 880, 884, 890, 898, 902, 904, 906, 910, 1108, 1112, 1122, 1126, 1128, 1132, 1134, 1136, 1140, 1148],
  [1110, 1114, 1118, 1122, 1126, 1130, 1138, 1142, 1144, 1148],
  [1110, 1114, 1118, 1122, 1128, 1130, 1136, 1138, 1142, 1144, 1148],
  [1110, 1114, 1118, 1122, 1126, 1130, 1138, 1144, 1148],
  [288, 292, 296, 306, 310, 312, 314, 318, 320, 324, 326, 328, 332, 866, 870, 884, 892, 898, 906, 910],
  [288, 292, 296, 306, 308, 310, 312, 318, 324, 326, 328, 330, 332, 334, 866, 870, 890, 892, 896, 898],
  [866, 870, 880, 890, 892, 896, 898, 904, 906, 910, 1008, 1012, 1016, 1022, 1030, 1032, 1038, 1044, 1046, 1052],
  [192, 196, 206, 210, 214, 218, 222, 230, 236, 722, 732, 736, 740, 744, 748, 752, 754, 760, 762, 766],
  [484, 488, 494, 498, 504, 506, 510, 514, 516, 518, 520, 524, 866, 870, 880, 884, 886, 892, 896, 906],
  [484, 488, 494, 498, 504, 510, 514, 516, 518, 520, 524, 866, 870, 880, 884, 886, 890, 892, 896, 906],
  [288, 292, 296, 306, 312, 314, 318, 324, 326, 328, 330, 332, 866, 870, 884, 886, 892, 896, 898, 910],
  [217],
  [319],
  [225],
  [289],
  [313]
]

def rowsAtPart39 : Array (List ℕ) := #[
  [731, 756, 740, 736, 722, 754, 732, 748, 766],
  [223, 194, 212, 214, 220, 226, 238],
  [221],
  [757, 752, 722, 736, 214, 218, 196, 222, 192, 206, 210, 740, 732, 748, 236, 754, 230, 766],
  [293],
  [329],
  [237],
  [327],
  [747, 756, 740, 736, 722, 754, 732, 748, 766],
  [195, 230, 218, 214, 722, 732, 736, 740, 744, 748, 752, 754, 760, 762, 766],
  [193],
  [407],
  [735],
  [761, 740, 748, 736, 722, 754, 732, 756, 766],
  [731],
  [385],
  [753, 740, 748, 736, 722, 754, 732, 756, 766],
  [413],
  [747],
  [753]
]

def rowsAtPart40 : Array (List ℕ) := #[
  [761],
  [749, 740, 732, 736, 754, 756, 722, 766],
  [429],
  [907, 866, 314, 324, 306, 332, 296, 330, 910],
  [233],
  [197],
  [207],
  [333],
  [323],
  [297],
  [231],
  [211],
  [1033],
  [754, 756, 884, 902, 910, 866, 878, 906, 868, 886, 864, 880, 882, 888, 894, 904, 890, 908],
  [756, 884, 902, 910, 866, 878, 906, 868, 886, 864, 880, 882, 888, 894, 904, 890, 908],
  [757, 214, 222, 218],
  [881, 306, 310, 314, 320, 324],
  [389],
  [1045],
  [1013]
]

def rowsAtPart41 : Array (List ℕ) := #[
  [1039, 1034, 1022, 1014, 1030, 1046, 1052],
  [1009, 1034, 1022, 1014, 1010, 1030, 1046, 1052],
  [749],
  [1017, 1034, 1022, 1010, 1030, 1046, 1052],
  [311, 1020, 1014, 1008, 1016, 1010, 1036, 1030, 1034, 1038, 1040, 1046, 1052, 1054],
  [405, 290, 294, 308, 314, 320, 298, 334],
  [392, 396, 294, 320, 298, 314, 334, 414, 290, 420, 308],
  [393],
  [397],
  [911, 308, 306, 334, 324, 310, 330],
  [227, 757],
  [214, 218, 757],
  [215],
  [415],
  [421],
  [331],
  [880, 890, 866, 906, 910, 884, 870, 892],
  [890, 870, 334, 324, 310, 308, 866, 892, 306, 906, 884],
  [870, 906, 892, 884, 866, 334, 324, 310, 308, 306],
  [219]
]

def rowsAtPart42 : Array (List ℕ) := #[
  [870, 324, 310, 306, 334, 308, 866, 892, 906],
  [295, 892, 866],
  [871],
  [325],
  [307],
  [755],
  [1111, 1126, 878, 906, 884, 898, 904, 880, 902, 1108, 910, 1128, 1132, 1134, 1136, 1140, 1148],
  [1127, 1138, 1128, 1136, 1118, 1142, 1148],
  [1131, 1126, 878, 906, 884, 904, 898, 890, 880, 902, 1108, 910, 1128, 1136, 1140, 1148],
  [1129],
  [1113, 1122, 1136, 1130, 1110, 1118, 1148],
  [1135, 1138, 1136, 1130, 1110, 1118, 1142, 1122, 1148],
  [899, 904, 884, 880, 906, 878, 910],
  [904, 880, 884, 910, 906, 878, 1148, 1112, 1134, 1132, 1108, 1126, 1130, 1136, 1140, 1122],
  [308, 334, 866, 896, 892, 890, 898],
  [1133, 1110, 1126, 1130, 1136, 1148, 1122],
  [1109, 1118, 1126, 1110, 1130, 1136, 1148, 1122],
  [503],
  [524, 520, 482, 486, 506, 494, 498, 504, 490],
  [1031]
]

def rowsAtPart43 : Array (List ℕ) := #[
  [1047],
  [1140, 1134, 1130, 1122, 1148, 910, 906, 878, 898, 904, 880, 902, 884, 1132, 1126, 1108, 1136, 890],
  [1141],
  [885, 1052, 1022, 1008, 1016, 1038],
  [1135, 1118, 1130, 1110, 1138, 1136, 1122, 1148],
  [1039],
  [1009],
  [1017],
  [866, 890, 910, 906, 880, 884],
  [1127],
  [1122, 1108, 1118, 1148, 884, 1132, 1136, 910, 906, 880, 890],
  [1108, 1132, 910, 906, 880, 1136, 884, 1118, 1148, 890],
  [1109],
  [1022, 885],
  [885],
  [1133],
  [483, 510, 866, 514, 494, 498, 880, 524, 488, 906, 504, 886, 890, 892, 896, 484],
  [511],
  [1113],
  [1135]
]

def rowsAtPart44 : Array (List ℕ) := #[
  [483, 866, 896, 892, 880, 890, 886, 906],
  [485],
  [491, 488, 882, 880, 902, 482, 504, 506, 896, 898, 878, 904, 906, 908],
  [488, 504, 882, 880, 902, 482, 506, 896, 898, 878, 904, 906, 908, 494, 518, 498, 514, 524],
  [489, 518, 494, 482, 506, 498, 514, 524],
  [907],
  [866, 890, 896, 910],
  [1148, 1136, 880, 890, 904, 898, 902, 878, 910],
  [1136, 902, 910, 908, 882, 904, 880, 898, 878, 890],
  [1137],
  [891],
  [880, 910],
  [910],
  [518, 488, 494, 498, 514, 524, 506],
  [519],
  [486, 490, 494, 506, 524, 498, 504],
  [487],
  [514, 498, 494, 524, 506],
  [498, 494, 524, 506],
  [499]
]

def rowsAtPart45 : Array (List ℕ) := #[
  [495],
  [506],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 460 then (if i < 220 then (if i < 100 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []))) else (if i < 160 then (if i < 120 then rowsAtPart5[i-100]?.getD [] else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD [])) else (if i < 180 then rowsAtPart8[i-160]?.getD [] else (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD [])))) else (if i < 340 then (if i < 280 then (if i < 240 then rowsAtPart11[i-220]?.getD [] else (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD [])) else (if i < 300 then rowsAtPart14[i-280]?.getD [] else (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD []))) else (if i < 400 then (if i < 360 then rowsAtPart17[i-340]?.getD [] else (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD [])) else (if i < 420 then rowsAtPart20[i-400]?.getD [] else (if i < 440 then rowsAtPart21[i-420]?.getD [] else rowsAtPart22[i-440]?.getD []))))) else (if i < 680 then (if i < 560 then (if i < 500 then (if i < 480 then rowsAtPart23[i-460]?.getD [] else rowsAtPart24[i-480]?.getD []) else (if i < 520 then rowsAtPart25[i-500]?.getD [] else (if i < 540 then rowsAtPart26[i-520]?.getD [] else rowsAtPart27[i-540]?.getD []))) else (if i < 620 then (if i < 580 then rowsAtPart28[i-560]?.getD [] else (if i < 600 then rowsAtPart29[i-580]?.getD [] else rowsAtPart30[i-600]?.getD [])) else (if i < 640 then rowsAtPart31[i-620]?.getD [] else (if i < 660 then rowsAtPart32[i-640]?.getD [] else rowsAtPart33[i-660]?.getD [])))) else (if i < 800 then (if i < 740 then (if i < 700 then rowsAtPart34[i-680]?.getD [] else (if i < 720 then rowsAtPart35[i-700]?.getD [] else rowsAtPart36[i-720]?.getD [])) else (if i < 760 then rowsAtPart37[i-740]?.getD [] else (if i < 780 then rowsAtPart38[i-760]?.getD [] else rowsAtPart39[i-780]?.getD []))) else (if i < 860 then (if i < 820 then rowsAtPart40[i-800]?.getD [] else (if i < 840 then rowsAtPart41[i-820]?.getD [] else rowsAtPart42[i-840]?.getD [])) else (if i < 880 then rowsAtPart43[i-860]?.getD [] else (if i < 900 then rowsAtPart44[i-880]?.getD [] else rowsAtPart45[i-900]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 4, 0, 1),
  (1, 4, 0, 3),
  (1, 4, 0, 6),
  (1, 4, 0, 7),
  (1, 4, 0, 8),
  (1, 4, 0, 10),
  (1, 4, 0, 13),
  (1, 4, 0, 19),
  (1, 4, 0, 21),
  (1, 4, 0, 23),
  (1, 4, 1, 2),
  (1, 4, 1, 7),
  (1, 4, 1, 9),
  (1, 4, 1, 11),
  (1, 4, 1, 12),
  (1, 4, 1, 13),
  (1, 4, 1, 14),
  (1, 4, 1, 15),
  (1, 4, 1, 16),
  (1, 4, 1, 19)
]

def keysAtPart1 : Array (Key) := #[
  (1, 4, 1, 20),
  (1, 4, 1, 22),
  (1, 4, 2, 3),
  (1, 4, 2, 6),
  (1, 4, 2, 7),
  (1, 4, 2, 8),
  (1, 4, 2, 10),
  (1, 4, 2, 13),
  (1, 4, 2, 19),
  (1, 4, 2, 21),
  (1, 4, 2, 23),
  (1, 4, 3, 7),
  (1, 4, 3, 9),
  (1, 4, 3, 11),
  (1, 4, 3, 12),
  (1, 4, 3, 13),
  (1, 4, 3, 14),
  (1, 4, 3, 15),
  (1, 4, 3, 16),
  (1, 4, 3, 19)
]

def keysAtPart2 : Array (Key) := #[
  (1, 4, 3, 20),
  (1, 4, 3, 22),
  (1, 4, 6, 7),
  (1, 4, 6, 9),
  (1, 4, 6, 11),
  (1, 4, 6, 12),
  (1, 4, 6, 13),
  (1, 4, 6, 14),
  (1, 4, 6, 15),
  (1, 4, 6, 16),
  (1, 4, 6, 19),
  (1, 4, 6, 20),
  (1, 4, 6, 22),
  (1, 4, 7, 8),
  (1, 4, 7, 10),
  (1, 4, 7, 11),
  (1, 4, 7, 12),
  (1, 4, 7, 14),
  (1, 4, 7, 17),
  (1, 4, 7, 20)
]

def keysAtPart3 : Array (Key) := #[
  (1, 4, 7, 21),
  (1, 4, 7, 22),
  (1, 4, 7, 23),
  (1, 4, 8, 9),
  (1, 4, 8, 11),
  (1, 4, 8, 12),
  (1, 4, 8, 13),
  (1, 4, 8, 14),
  (1, 4, 8, 15),
  (1, 4, 8, 16),
  (1, 4, 8, 19),
  (1, 4, 8, 20),
  (1, 4, 8, 22),
  (1, 4, 9, 10),
  (1, 4, 9, 13),
  (1, 4, 9, 21),
  (1, 4, 9, 23),
  (1, 4, 10, 11),
  (1, 4, 10, 12),
  (1, 4, 10, 13)
]

def keysAtPart4 : Array (Key) := #[
  (1, 4, 10, 14),
  (1, 4, 10, 15),
  (1, 4, 10, 16),
  (1, 4, 10, 19),
  (1, 4, 10, 20),
  (1, 4, 10, 22),
  (1, 4, 11, 12),
  (1, 4, 11, 13),
  (1, 4, 11, 16),
  (1, 4, 11, 17),
  (1, 4, 11, 19),
  (1, 4, 11, 21),
  (1, 4, 11, 23),
  (1, 4, 12, 13),
  (1, 4, 12, 16),
  (1, 4, 12, 17),
  (1, 4, 12, 20),
  (1, 4, 12, 21),
  (1, 4, 12, 23),
  (1, 4, 13, 14)
]

def keysAtPart5 : Array (Key) := #[
  (1, 4, 13, 17),
  (1, 4, 13, 19),
  (1, 4, 13, 20),
  (1, 4, 13, 21),
  (1, 4, 13, 22),
  (1, 4, 13, 23),
  (1, 4, 14, 16),
  (1, 4, 14, 19),
  (1, 4, 14, 21),
  (1, 4, 14, 23),
  (1, 4, 15, 17),
  (1, 4, 15, 21),
  (1, 4, 15, 23),
  (1, 4, 16, 17),
  (1, 4, 16, 21),
  (1, 4, 16, 23),
  (1, 4, 17, 19),
  (1, 4, 19, 20),
  (1, 4, 19, 21),
  (1, 4, 19, 22)
]

def keysAtPart6 : Array (Key) := #[
  (1, 4, 19, 23),
  (1, 4, 20, 21),
  (1, 4, 20, 23),
  (1, 4, 21, 22),
  (1, 4, 22, 23),
  (1, 6, 0, 1),
  (1, 6, 0, 3),
  (1, 6, 0, 5),
  (1, 6, 0, 10),
  (1, 6, 0, 11),
  (1, 6, 0, 13),
  (1, 6, 0, 16),
  (1, 6, 0, 19),
  (1, 6, 0, 21),
  (1, 6, 0, 23),
  (1, 6, 1, 2),
  (1, 6, 1, 4),
  (1, 6, 1, 9),
  (1, 6, 1, 11),
  (1, 6, 1, 12)
]

def keysAtPart7 : Array (Key) := #[
  (1, 6, 1, 15),
  (1, 6, 1, 17),
  (1, 6, 1, 18),
  (1, 6, 1, 19),
  (1, 6, 1, 20),
  (1, 6, 1, 21),
  (1, 6, 1, 22),
  (1, 6, 2, 3),
  (1, 6, 2, 5),
  (1, 6, 2, 10),
  (1, 6, 2, 11),
  (1, 6, 2, 13),
  (1, 6, 2, 16),
  (1, 6, 2, 19),
  (1, 6, 2, 21),
  (1, 6, 2, 23),
  (1, 6, 3, 4),
  (1, 6, 3, 9),
  (1, 6, 3, 10),
  (1, 6, 3, 11)
]

def keysAtPart8 : Array (Key) := #[
  (1, 6, 3, 12),
  (1, 6, 3, 13),
  (1, 6, 3, 15),
  (1, 6, 3, 16),
  (1, 6, 3, 17),
  (1, 6, 3, 18),
  (1, 6, 3, 19),
  (1, 6, 3, 20),
  (1, 6, 3, 21),
  (1, 6, 3, 22),
  (1, 6, 3, 23),
  (1, 6, 4, 5),
  (1, 6, 4, 10),
  (1, 6, 4, 11),
  (1, 6, 4, 13),
  (1, 6, 4, 16),
  (1, 6, 4, 21),
  (1, 6, 4, 23),
  (1, 6, 5, 9),
  (1, 6, 5, 10)
]

def keysAtPart9 : Array (Key) := #[
  (1, 6, 5, 11),
  (1, 6, 5, 12),
  (1, 6, 5, 15),
  (1, 6, 5, 17),
  (1, 6, 5, 18),
  (1, 6, 5, 19),
  (1, 6, 5, 20),
  (1, 6, 5, 21),
  (1, 6, 5, 22),
  (1, 6, 5, 23),
  (1, 6, 9, 10),
  (1, 6, 9, 11),
  (1, 6, 9, 13),
  (1, 6, 9, 16),
  (1, 6, 9, 18),
  (1, 6, 9, 23),
  (1, 6, 10, 12),
  (1, 6, 10, 13),
  (1, 6, 10, 15),
  (1, 6, 10, 17)
]

def keysAtPart10 : Array (Key) := #[
  (1, 6, 10, 18),
  (1, 6, 10, 19),
  (1, 6, 10, 20),
  (1, 6, 10, 21),
  (1, 6, 10, 22),
  (1, 6, 11, 12),
  (1, 6, 11, 13),
  (1, 6, 11, 15),
  (1, 6, 11, 17),
  (1, 6, 11, 20),
  (1, 6, 11, 21),
  (1, 6, 11, 22),
  (1, 6, 12, 13),
  (1, 6, 12, 16),
  (1, 6, 12, 19),
  (1, 6, 12, 21),
  (1, 6, 12, 23),
  (1, 6, 13, 15),
  (1, 6, 13, 17),
  (1, 6, 13, 18)
]

def keysAtPart11 : Array (Key) := #[
  (1, 6, 13, 19),
  (1, 6, 13, 20),
  (1, 6, 13, 21),
  (1, 6, 13, 22),
  (1, 6, 13, 23),
  (1, 6, 15, 16),
  (1, 6, 15, 19),
  (1, 6, 15, 21),
  (1, 6, 15, 23),
  (1, 6, 16, 17),
  (1, 6, 16, 19),
  (1, 6, 16, 20),
  (1, 6, 16, 21),
  (1, 6, 16, 22),
  (1, 6, 17, 21),
  (1, 6, 17, 23),
  (1, 6, 18, 23),
  (1, 6, 19, 20),
  (1, 6, 19, 21),
  (1, 6, 19, 23)
]

def keysAtPart12 : Array (Key) := #[
  (1, 6, 20, 21),
  (1, 6, 20, 23),
  (1, 6, 21, 22),
  (1, 6, 21, 23),
  (1, 6, 22, 23),
  (1, 8, 0, 1),
  (1, 8, 0, 3),
  (1, 8, 0, 5),
  (1, 8, 0, 7),
  (1, 8, 0, 10),
  (1, 8, 0, 12),
  (1, 8, 0, 13),
  (1, 8, 0, 17),
  (1, 8, 0, 19),
  (1, 8, 0, 23),
  (1, 8, 1, 2),
  (1, 8, 1, 4),
  (1, 8, 1, 6),
  (1, 8, 1, 11),
  (1, 8, 1, 14)
]

def keysAtPart13 : Array (Key) := #[
  (1, 8, 1, 15),
  (1, 8, 1, 18),
  (1, 8, 1, 22),
  (1, 8, 2, 3),
  (1, 8, 2, 5),
  (1, 8, 2, 7),
  (1, 8, 2, 10),
  (1, 8, 2, 12),
  (1, 8, 2, 13),
  (1, 8, 2, 17),
  (1, 8, 2, 19),
  (1, 8, 2, 23),
  (1, 8, 3, 4),
  (1, 8, 3, 6),
  (1, 8, 3, 11),
  (1, 8, 3, 14),
  (1, 8, 3, 15),
  (1, 8, 3, 18),
  (1, 8, 3, 22),
  (1, 8, 4, 5)
]

def keysAtPart14 : Array (Key) := #[
  (1, 8, 4, 7),
  (1, 8, 4, 10),
  (1, 8, 4, 12),
  (1, 8, 4, 13),
  (1, 8, 4, 17),
  (1, 8, 4, 19),
  (1, 8, 4, 23),
  (1, 8, 5, 6),
  (1, 8, 5, 11),
  (1, 8, 5, 14),
  (1, 8, 5, 15),
  (1, 8, 5, 18),
  (1, 8, 5, 22),
  (1, 8, 6, 7),
  (1, 8, 6, 10),
  (1, 8, 6, 12),
  (1, 8, 6, 13),
  (1, 8, 6, 17),
  (1, 8, 6, 19),
  (1, 8, 6, 23)
]

def keysAtPart15 : Array (Key) := #[
  (1, 8, 7, 11),
  (1, 8, 7, 14),
  (1, 8, 7, 15),
  (1, 8, 7, 18),
  (1, 8, 7, 22),
  (1, 8, 10, 11),
  (1, 8, 10, 14),
  (1, 8, 10, 15),
  (1, 8, 10, 18),
  (1, 8, 10, 20),
  (1, 8, 10, 22),
  (1, 8, 11, 12),
  (1, 8, 11, 13),
  (1, 8, 11, 17),
  (1, 8, 11, 19),
  (1, 8, 11, 23),
  (1, 8, 12, 14),
  (1, 8, 12, 15),
  (1, 8, 12, 18),
  (1, 8, 12, 22)
]

def keysAtPart16 : Array (Key) := #[
  (1, 8, 13, 14),
  (1, 8, 13, 15),
  (1, 8, 13, 18),
  (1, 8, 13, 22),
  (1, 8, 14, 17),
  (1, 8, 14, 19),
  (1, 8, 14, 23),
  (1, 8, 15, 17),
  (1, 8, 15, 19),
  (1, 8, 15, 23),
  (1, 8, 17, 18),
  (1, 8, 17, 20),
  (1, 8, 17, 22),
  (1, 8, 18, 19),
  (1, 8, 18, 23),
  (1, 8, 19, 22),
  (1, 8, 22, 23),
  (1, 10, 1, 2),
  (1, 10, 1, 4),
  (1, 10, 1, 7)
]

def keysAtPart17 : Array (Key) := #[
  (1, 10, 1, 9),
  (1, 10, 1, 11),
  (1, 10, 1, 12),
  (1, 10, 1, 13),
  (1, 10, 1, 15),
  (1, 10, 1, 17),
  (1, 10, 1, 18),
  (1, 10, 1, 19),
  (1, 10, 1, 20),
  (1, 10, 1, 22),
  (1, 10, 2, 3),
  (1, 10, 2, 5),
  (1, 10, 2, 7),
  (1, 10, 2, 9),
  (1, 10, 2, 13),
  (1, 10, 2, 17),
  (1, 10, 2, 19),
  (1, 10, 2, 22),
  (1, 10, 3, 4),
  (1, 10, 3, 7)
]

def keysAtPart18 : Array (Key) := #[
  (1, 10, 3, 9),
  (1, 10, 3, 11),
  (1, 10, 3, 12),
  (1, 10, 3, 13),
  (1, 10, 3, 14),
  (1, 10, 3, 15),
  (1, 10, 3, 17),
  (1, 10, 3, 18),
  (1, 10, 3, 19),
  (1, 10, 3, 22),
  (1, 10, 4, 5),
  (1, 10, 4, 7),
  (1, 10, 4, 9),
  (1, 10, 4, 13),
  (1, 10, 4, 22),
  (1, 10, 5, 11),
  (1, 10, 5, 12),
  (1, 10, 5, 14),
  (1, 10, 5, 15),
  (1, 10, 5, 17)
]

def keysAtPart19 : Array (Key) := #[
  (1, 10, 5, 18),
  (1, 10, 5, 19),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 7, 13),
  (1, 10, 7, 14),
  (1, 10, 7, 15),
  (1, 10, 7, 18),
  (1, 10, 7, 19),
  (1, 10, 9, 11),
  (1, 10, 9, 12),
  (1, 10, 9, 13),
  (1, 10, 9, 14),
  (1, 10, 9, 15),
  (1, 10, 9, 18),
  (1, 10, 9, 19),
  (1, 10, 11, 12),
  (1, 10, 11, 13),
  (1, 10, 11, 16),
  (1, 10, 11, 20)
]

def keysAtPart20 : Array (Key) := #[
  (1, 10, 11, 22),
  (1, 10, 12, 13),
  (1, 10, 12, 17),
  (1, 10, 12, 19),
  (1, 10, 12, 22),
  (1, 10, 13, 15),
  (1, 10, 13, 17),
  (1, 10, 13, 18),
  (1, 10, 13, 19),
  (1, 10, 13, 20),
  (1, 10, 13, 22),
  (1, 10, 14, 22),
  (1, 10, 15, 17),
  (1, 10, 15, 19),
  (1, 10, 15, 22),
  (1, 10, 16, 17),
  (1, 10, 16, 19),
  (1, 10, 17, 20),
  (1, 10, 18, 22),
  (1, 10, 19, 20)
]

def keysAtPart21 : Array (Key) := #[
  (1, 10, 19, 22),
  (1, 15, 1, 5),
  (1, 15, 1, 7),
  (1, 15, 1, 13),
  (1, 15, 1, 14),
  (1, 15, 1, 16),
  (1, 15, 1, 17),
  (1, 15, 1, 18),
  (1, 15, 1, 20),
  (1, 15, 5, 6),
  (1, 15, 5, 8),
  (1, 15, 5, 10),
  (1, 15, 5, 12),
  (1, 15, 5, 14),
  (1, 15, 5, 17),
  (1, 15, 5, 18),
  (1, 15, 5, 21),
  (1, 15, 5, 23),
  (1, 15, 6, 7),
  (1, 15, 6, 13)
]

def keysAtPart22 : Array (Key) := #[
  (1, 15, 6, 14),
  (1, 15, 6, 16),
  (1, 15, 6, 17),
  (1, 15, 6, 18),
  (1, 15, 6, 20),
  (1, 15, 7, 8),
  (1, 15, 7, 10),
  (1, 15, 7, 12),
  (1, 15, 7, 13),
  (1, 15, 7, 14),
  (1, 15, 7, 16),
  (1, 15, 7, 18),
  (1, 15, 7, 21),
  (1, 15, 7, 23),
  (1, 15, 8, 13),
  (1, 15, 8, 14),
  (1, 15, 8, 16),
  (1, 15, 8, 17),
  (1, 15, 8, 18),
  (1, 15, 8, 20)
]

def keysAtPart23 : Array (Key) := #[
  (1, 15, 10, 13),
  (1, 15, 10, 14),
  (1, 15, 10, 16),
  (1, 15, 10, 17),
  (1, 15, 10, 18),
  (1, 15, 10, 20),
  (1, 15, 12, 13),
  (1, 15, 12, 16),
  (1, 15, 12, 17),
  (1, 15, 12, 18),
  (1, 15, 12, 20),
  (1, 15, 13, 14),
  (1, 15, 13, 17),
  (1, 15, 13, 18),
  (1, 15, 13, 21),
  (1, 15, 13, 23),
  (1, 15, 14, 16),
  (1, 15, 14, 17),
  (1, 15, 14, 18),
  (1, 15, 14, 19)
]

def keysAtPart24 : Array (Key) := #[
  (1, 15, 14, 20),
  (1, 15, 14, 21),
  (1, 15, 14, 23),
  (1, 15, 16, 17),
  (1, 15, 16, 18),
  (1, 15, 16, 21),
  (1, 15, 16, 23),
  (1, 15, 17, 18),
  (1, 15, 17, 20),
  (1, 15, 17, 21),
  (1, 15, 17, 23),
  (1, 15, 18, 20),
  (1, 15, 18, 21),
  (1, 15, 18, 23),
  (1, 15, 20, 21),
  (1, 15, 20, 23),
  (1, 18, 0, 3),
  (1, 18, 0, 14),
  (1, 18, 1, 3),
  (1, 18, 1, 7)
]

def keysAtPart25 : Array (Key) := #[
  (1, 18, 1, 8),
  (1, 18, 1, 9),
  (1, 18, 1, 10),
  (1, 18, 1, 13),
  (1, 18, 1, 17),
  (1, 18, 1, 19),
  (1, 18, 1, 20),
  (1, 18, 1, 21),
  (1, 18, 1, 22),
  (1, 18, 1, 23),
  (1, 18, 2, 3),
  (1, 18, 2, 14),
  (1, 18, 3, 7),
  (1, 18, 3, 8),
  (1, 18, 3, 9),
  (1, 18, 3, 10),
  (1, 18, 3, 11),
  (1, 18, 3, 12),
  (1, 18, 3, 13),
  (1, 18, 3, 15)
]

def keysAtPart26 : Array (Key) := #[
  (1, 18, 3, 19),
  (1, 18, 3, 20),
  (1, 18, 3, 21),
  (1, 18, 3, 22),
  (1, 18, 3, 23),
  (1, 18, 7, 14),
  (1, 18, 7, 23),
  (1, 18, 8, 10),
  (1, 18, 8, 11),
  (1, 18, 8, 13),
  (1, 18, 8, 14),
  (1, 18, 8, 16),
  (1, 18, 8, 17),
  (1, 18, 8, 21),
  (1, 18, 8, 23),
  (1, 18, 9, 14),
  (1, 18, 9, 23),
  (1, 18, 10, 13),
  (1, 18, 10, 14),
  (1, 18, 10, 16)
]

def keysAtPart27 : Array (Key) := #[
  (1, 18, 10, 17),
  (1, 18, 10, 20),
  (1, 18, 10, 21),
  (1, 18, 10, 23),
  (1, 18, 11, 13),
  (1, 18, 11, 14),
  (1, 18, 11, 19),
  (1, 18, 11, 21),
  (1, 18, 11, 23),
  (1, 18, 12, 14),
  (1, 18, 13, 14),
  (1, 18, 13, 17),
  (1, 18, 13, 21),
  (1, 18, 13, 23),
  (1, 18, 14, 15),
  (1, 18, 14, 17),
  (1, 18, 14, 19),
  (1, 18, 14, 20),
  (1, 18, 14, 21),
  (1, 18, 14, 22)
]

def keysAtPart28 : Array (Key) := #[
  (1, 18, 14, 23),
  (1, 18, 16, 17),
  (1, 18, 16, 21),
  (1, 18, 16, 23),
  (1, 18, 17, 21),
  (1, 18, 17, 23),
  (1, 18, 19, 23),
  (1, 18, 20, 23),
  (1, 18, 21, 23),
  (1, 18, 22, 23),
  (1, 21, 0, 1),
  (1, 21, 0, 3),
  (1, 21, 0, 5),
  (1, 21, 0, 7),
  (1, 21, 0, 13),
  (1, 21, 0, 16),
  (1, 21, 0, 17),
  (1, 21, 0, 22),
  (1, 21, 0, 23),
  (1, 21, 1, 2)
]

def keysAtPart29 : Array (Key) := #[
  (1, 21, 1, 4),
  (1, 21, 1, 7),
  (1, 21, 1, 11),
  (1, 21, 1, 12),
  (1, 21, 1, 15),
  (1, 21, 1, 18),
  (1, 21, 1, 19),
  (1, 21, 1, 22),
  (1, 21, 2, 3),
  (1, 21, 2, 5),
  (1, 21, 2, 7),
  (1, 21, 2, 13),
  (1, 21, 2, 16),
  (1, 21, 2, 17),
  (1, 21, 2, 19),
  (1, 21, 2, 23),
  (1, 21, 3, 4),
  (1, 21, 3, 7),
  (1, 21, 3, 11),
  (1, 21, 3, 12)
]

def keysAtPart30 : Array (Key) := #[
  (1, 21, 3, 15),
  (1, 21, 3, 18),
  (1, 21, 3, 19),
  (1, 21, 3, 22),
  (1, 21, 4, 5),
  (1, 21, 4, 7),
  (1, 21, 4, 13),
  (1, 21, 4, 16),
  (1, 21, 4, 17),
  (1, 21, 4, 22),
  (1, 21, 4, 23),
  (1, 21, 5, 11),
  (1, 21, 5, 12),
  (1, 21, 5, 15),
  (1, 21, 5, 18),
  (1, 21, 5, 19),
  (1, 21, 5, 22),
  (1, 21, 6, 7),
  (1, 21, 7, 11),
  (1, 21, 7, 12)
]

def keysAtPart31 : Array (Key) := #[
  (1, 21, 7, 13),
  (1, 21, 7, 14),
  (1, 21, 7, 15),
  (1, 21, 7, 16),
  (1, 21, 7, 18),
  (1, 21, 7, 19),
  (1, 21, 7, 22),
  (1, 21, 7, 23),
  (1, 21, 11, 13),
  (1, 21, 11, 16),
  (1, 21, 11, 17),
  (1, 21, 11, 19),
  (1, 21, 11, 23),
  (1, 21, 12, 13),
  (1, 21, 12, 16),
  (1, 21, 12, 17),
  (1, 21, 12, 19),
  (1, 21, 12, 23),
  (1, 21, 13, 15),
  (1, 21, 13, 18)
]

def keysAtPart32 : Array (Key) := #[
  (1, 21, 13, 19),
  (1, 21, 13, 22),
  (1, 21, 15, 16),
  (1, 21, 15, 17),
  (1, 21, 15, 22),
  (1, 21, 15, 23),
  (1, 21, 16, 18),
  (1, 21, 16, 22),
  (1, 21, 17, 18),
  (1, 21, 17, 19),
  (1, 21, 17, 22),
  (1, 21, 18, 19),
  (1, 21, 18, 23),
  (1, 21, 19, 20),
  (1, 21, 19, 23),
  (1, 21, 22, 23),
  (1, 23, 2, 3),
  (1, 23, 2, 5),
  (1, 23, 2, 7),
  (1, 23, 2, 9)
]

def keysAtPart33 : Array (Key) := #[
  (1, 23, 2, 13),
  (1, 23, 2, 16),
  (1, 23, 2, 17),
  (1, 23, 2, 20),
  (1, 23, 2, 22),
  (1, 23, 3, 4),
  (1, 23, 3, 9),
  (1, 23, 3, 11),
  (1, 23, 3, 12),
  (1, 23, 3, 13),
  (1, 23, 3, 14),
  (1, 23, 3, 15),
  (1, 23, 3, 16),
  (1, 23, 3, 18),
  (1, 23, 3, 22),
  (1, 23, 4, 5),
  (1, 23, 4, 7),
  (1, 23, 4, 9),
  (1, 23, 4, 11),
  (1, 23, 4, 13)
]

def keysAtPart34 : Array (Key) := #[
  (1, 23, 4, 16),
  (1, 23, 4, 17),
  (1, 23, 4, 20),
  (1, 23, 4, 22),
  (1, 23, 5, 11),
  (1, 23, 5, 12),
  (1, 23, 5, 14),
  (1, 23, 5, 15),
  (1, 23, 5, 16),
  (1, 23, 5, 18),
  (1, 23, 7, 9),
  (1, 23, 7, 11),
  (1, 23, 7, 12),
  (1, 23, 7, 14),
  (1, 23, 7, 15),
  (1, 23, 7, 16),
  (1, 23, 7, 18),
  (1, 23, 9, 11),
  (1, 23, 9, 12),
  (1, 23, 9, 13)
]

def keysAtPart35 : Array (Key) := #[
  (1, 23, 9, 14),
  (1, 23, 9, 15),
  (1, 23, 9, 16),
  (1, 23, 9, 18),
  (1, 23, 11, 12),
  (1, 23, 11, 13),
  (1, 23, 11, 16),
  (1, 23, 11, 17),
  (1, 23, 11, 18),
  (1, 23, 11, 19),
  (1, 23, 11, 20),
  (1, 23, 11, 22),
  (1, 23, 12, 13),
  (1, 23, 12, 16),
  (1, 23, 12, 19),
  (1, 23, 12, 20),
  (1, 23, 12, 22),
  (1, 23, 13, 14),
  (1, 23, 13, 15),
  (1, 23, 13, 16)
]

def keysAtPart36 : Array (Key) := #[
  (1, 23, 13, 18),
  (1, 23, 13, 22),
  (1, 23, 14, 16),
  (1, 23, 14, 17),
  (1, 23, 14, 20),
  (1, 23, 14, 22),
  (1, 23, 15, 16),
  (1, 23, 15, 17),
  (1, 23, 15, 19),
  (1, 23, 15, 20),
  (1, 23, 15, 22),
  (1, 23, 16, 17),
  (1, 23, 16, 18),
  (1, 23, 16, 19),
  (1, 23, 16, 20),
  (1, 23, 16, 22),
  (1, 23, 18, 19),
  (1, 23, 18, 20),
  (1, 23, 18, 22),
  (2, 11351530, 0, 0)
]

def keysAtPart37 : Array (Key) := #[
  (2, 11087274, 0, 0),
  (2, 11155114, 0, 0),
  (2, 6134421, 0, 0),
  (2, 5933733, 0, 0),
  (2, 5843627, 0, 0),
  (2, 12004842, 0, 0),
  (2, 5878421, 0, 0),
  (2, 16394154, 0, 0),
  (2, 9119402, 0, 0),
  (2, 16386016, 0, 0),
  (2, 13249195, 0, 0),
  (2, 13709995, 0, 0),
  (2, 11609514, 0, 0),
  (2, 10039722, 0, 0),
  (2, 9123242, 0, 0),
  (2, 5876389, 0, 0),
  (2, 3277216, 0, 0),
  (2, 9582250, 0, 0),
  (2, 12527098, 0, 0),
  (2, 8062952, 0, 0)
]

def keysAtPart38 : Array (Key) := #[
  (2, 6199957, 0, 0),
  (2, 16302055, 0, 0),
  (2, 6140565, 0, 0),
  (2, 12191208, 0, 0),
  (2, 12199400, 0, 0),
  (2, 5909163, 0, 0),
  (2, 5976747, 0, 0),
  (2, 5384875, 0, 0),
  (2, 6142869, 0, 0),
  (2, 16555925, 0, 0),
  (2, 5021333, 0, 0),
  (2, 5024421, 0, 0),
  (2, 14594709, 0, 0),
  (2, 14586517, 0, 0),
  (2, 8172437, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 380 then (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))))) else (if i < 280 then (if i < 220 then (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0)) else (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0)))) else (if i < 320 then (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else keysAtPart15[i-300]?.getD (3,0,0,0)) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else keysAtPart18[i-360]?.getD (3,0,0,0)))))) else (if i < 580 then (if i < 480 then (if i < 420 then (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else keysAtPart20[i-400]?.getD (3,0,0,0)) else (if i < 440 then keysAtPart21[i-420]?.getD (3,0,0,0) else (if i < 460 then keysAtPart22[i-440]?.getD (3,0,0,0) else keysAtPart23[i-460]?.getD (3,0,0,0)))) else (if i < 520 then (if i < 500 then keysAtPart24[i-480]?.getD (3,0,0,0) else keysAtPart25[i-500]?.getD (3,0,0,0)) else (if i < 540 then keysAtPart26[i-520]?.getD (3,0,0,0) else (if i < 560 then keysAtPart27[i-540]?.getD (3,0,0,0) else keysAtPart28[i-560]?.getD (3,0,0,0))))) else (if i < 680 then (if i < 620 then (if i < 600 then keysAtPart29[i-580]?.getD (3,0,0,0) else keysAtPart30[i-600]?.getD (3,0,0,0)) else (if i < 640 then keysAtPart31[i-620]?.getD (3,0,0,0) else (if i < 660 then keysAtPart32[i-640]?.getD (3,0,0,0) else keysAtPart33[i-660]?.getD (3,0,0,0)))) else (if i < 720 then (if i < 700 then keysAtPart34[i-680]?.getD (3,0,0,0) else keysAtPart35[i-700]?.getD (3,0,0,0)) else (if i < 740 then keysAtPart36[i-720]?.getD (3,0,0,0) else (if i < 760 then keysAtPart37[i-740]?.getD (3,0,0,0) else keysAtPart38[i-760]?.getD (3,0,0,0)))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(14, 195), (34, 199), (45, 205), (56, 207), (65, 209), (78, 213), (86, 215), (93, 219), (94, 225), (95, 227), (96, 233), (97, 235), (98, 239), (745, 0)],
  [(140, 291), (162, 295), (182, 299), (198, 309), (207, 311), (217, 315), (225, 321), (226, 327), (227, 331), (228, 335), (740, 0)],
  [(18, 195), (38, 199), (49, 205), (69, 209), (82, 213), (88, 215), (106, 221), (113, 227), (114, 235), (115, 239), (746, 0)],
  [(125, 291), (126, 295), (127, 299), (128, 309), (129, 311), (130, 315), (131, 321), (132, 327), (133, 331), (134, 335), (740, 0)],
  [(139, 291), (160, 295), (181, 299), (196, 309), (205, 311), (212, 315), (213, 321), (214, 327), (215, 331), (216, 335), (740, 0)],
  [(432, 745), (436, 763), (755, 0)],
  [(37, 199), (48, 205), (68, 209), (111, 235), (746, 0)],
  [(775, 217), (777, 225), (16, 195), (36, 199), (47, 205), (57, 207), (67, 209), (80, 213), (99, 219), (107, 231), (108, 235), (109, 239), (739, 0)],
  [(469, 745), (491, 761), (492, 763), (771, 0)],
  [(135, 291), (147, 295), (148, 299), (149, 309), (150, 311), (151, 315), (152, 321), (153, 327), (154, 331), (155, 335), (740, 0)],
  [(144, 291), (167, 295), (186, 299), (202, 309), (209, 311), (221, 315), (231, 321), (237, 327), (240, 331), (241, 335), (740, 0)],
  [(775, 217), (777, 225), (21, 195), (41, 199), (52, 205), (61, 207), (72, 209), (85, 213), (104, 219), (119, 231), (123, 235), (124, 239), (739, 0)],
  [(785, 329), (143, 291), (166, 295), (185, 299), (201, 309), (220, 315), (230, 321), (238, 331), (239, 335), (752, 0)],
  [(466, 745), (474, 763), (755, 0)],
  [(786, 237), (0, 193), (10, 197), (11, 207), (12, 211), (17, 223), (771, 0)],
  [(775, 217), (777, 225), (0, 195), (1, 199), (2, 205), (3, 207), (4, 209), (5, 213), (6, 219), (7, 231), (8, 235), (9, 239), (739, 0)],
  [(258, 387), (274, 391), (288, 395), (300, 399), (305, 405), (311, 409), (312, 411), (313, 419), (314, 423), (315, 431), (741, 0)],
  [(422, 723), (438, 733), (445, 737), (446, 741), (447, 745), (448, 747), (449, 749), (450, 753), (451, 757), (452, 763), (453, 767), (743, 0)],
  [(470, 745), (494, 763), (755, 0)],
  [(421, 723), (429, 733), (430, 737), (431, 741), (433, 749), (434, 755), (435, 757), (437, 767), (780, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(245, 387), (246, 391), (247, 395), (248, 399), (249, 405), (250, 409), (251, 411), (252, 419), (253, 423), (254, 431), (741, 0)],
  [(467, 745), (485, 763), (755, 0)],
  [(259, 387), (275, 391), (289, 395), (301, 399), (306, 405), (316, 409), (320, 411), (324, 419), (325, 423), (326, 431), (741, 0)],
  [(423, 723), (439, 733), (454, 737), (460, 741), (471, 749), (472, 755), (473, 757), (475, 767), (788, 0)],
  [(425, 723), (441, 733), (456, 737), (462, 741), (476, 749), (483, 755), (484, 757), (486, 767), (796, 0)],
  [(428, 723), (444, 733), (459, 737), (465, 741), (480, 749), (488, 755), (491, 757), (495, 767), (793, 0)],
  [(792, 735), (794, 731), (798, 747), (799, 753), (800, 761), (479, 759), (481, 763), (758, 0)],
  [(262, 387), (278, 391), (292, 395), (304, 399), (310, 405), (319, 409), (323, 411), (332, 419), (335, 423), (336, 431), (741, 0)],
  [(776, 319), (778, 289), (779, 313), (784, 293), (785, 329), (787, 327), (522, 871), (542, 885), (547, 887), (558, 893), (562, 897), (564, 899), (774, 0)],
  [(775, 217), (777, 225), (20, 195), (40, 199), (51, 205), (59, 207), (71, 209), (84, 213), (102, 219), (117, 231), (121, 235), (122, 239), (739, 0)],
  [(775, 217), (777, 225), (10, 195), (22, 199), (23, 205), (24, 207), (25, 209), (26, 213), (27, 219), (28, 231), (29, 235), (30, 239), (739, 0)],
  [(782, 221), (11, 195), (31, 199), (42, 205), (53, 209), (54, 213), (55, 215), (58, 227), (60, 235), (62, 239), (746, 0)],
  [(787, 327), (146, 291), (169, 295), (188, 299), (204, 309), (211, 311), (223, 315), (233, 321), (242, 331), (244, 335), (740, 0)],
  [(787, 327), (141, 291), (164, 295), (183, 299), (199, 309), (208, 311), (218, 315), (229, 321), (234, 331), (235, 335), (740, 0)],
  [(787, 327), (136, 291), (156, 295), (171, 299), (172, 309), (173, 311), (174, 315), (175, 321), (176, 331), (177, 335), (740, 0)],
  [(777, 225), (804, 233), (806, 207), (19, 195), (39, 199), (50, 205), (70, 209), (83, 213), (90, 215), (101, 219), (116, 227), (118, 235), (120, 239), (745, 0)],
  [(775, 217), (777, 225), (806, 207), (810, 231), (12, 195), (32, 199), (43, 205), (63, 209), (73, 213), (74, 219), (75, 235), (76, 239), (739, 0)],
  [(583, 1011), (599, 1015), (612, 1019), (619, 1023), (633, 1035), (634, 1041), (635, 1043), (636, 1047), (637, 1055), (748, 0)],
  [(799, 753), (761, 748), (424, 723), (440, 733), (455, 737), (461, 741), (482, 767), (801, 0)],
  [(798, 747), (799, 753), (813, 754), (426, 723), (442, 733), (457, 737), (463, 741), (468, 745), (477, 749), (489, 763), (490, 767), (743, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(786, 237), (790, 193), (799, 753), (805, 197), (806, 207), (810, 231), (811, 211), (427, 723), (443, 733), (458, 737), (464, 741), (478, 749), (487, 755), (493, 767), (783, 0)],
  [(776, 319), (778, 289), (779, 313), (784, 293), (785, 329), (787, 327), (807, 333), (809, 297), (500, 867), (513, 871), (527, 885), (530, 893), (532, 899), (533, 907), (534, 911), (768, 0)],
  [(255, 387), (263, 391), (264, 395), (265, 399), (266, 405), (267, 409), (268, 411), (269, 419), (270, 423), (271, 431), (741, 0)],
  [(585, 1011), (601, 1015), (614, 1019), (624, 1023), (639, 1035), (646, 1041), (648, 1043), (651, 1047), (652, 1055), (748, 0)],
  [(579, 1011), (588, 1015), (589, 1019), (590, 1023), (591, 1035), (592, 1041), (593, 1043), (594, 1047), (595, 1055), (748, 0)],
  [(584, 1011), (613, 1019), (642, 1041), (643, 1043), (645, 1055), (748, 0)],
  [(572, 1019), (575, 1041), (576, 1043), (578, 1055), (748, 0)],
  [(424, 723), (440, 733), (455, 737), (461, 741), (477, 755), (478, 757), (482, 767), (801, 0)],
  [(596, 1015), (604, 1019), (607, 1041), (608, 1043), (610, 1055), (748, 0)],
  [(785, 329), (808, 323), (812, 1033), (818, 1045), (819, 1013), (180, 299), (210, 331), (756, 0)],
  [(779, 313), (787, 327), (791, 407), (795, 385), (797, 413), (802, 429), (808, 323), (817, 389), (281, 393), (294, 397), (307, 415), (308, 421), (309, 425), (754, 0)],
  [(779, 313), (785, 329), (787, 327), (791, 407), (795, 385), (797, 413), (802, 429), (808, 323), (817, 389), (825, 405), (754, 424), (753, 418), (331, 0)],
  [(256, 387), (272, 391), (279, 395), (280, 399), (281, 405), (282, 409), (283, 411), (284, 419), (285, 423), (286, 431), (741, 0)],
  [(257, 387), (273, 391), (287, 395), (293, 399), (294, 405), (295, 409), (296, 411), (297, 419), (298, 423), (299, 431), (741, 0)],
  [(776, 319), (778, 289), (779, 313), (784, 293), (785, 329), (787, 327), (807, 333), (809, 297), (509, 867), (524, 871), (553, 891), (560, 893), (563, 897), (565, 899), (769, 0)],
  [(89, 215), (100, 219), (110, 223), (815, 0)],
  [(782, 221), (799, 753), (800, 761), (810, 231), (822, 749), (427, 723), (443, 733), (458, 737), (464, 741), (469, 745), (487, 755), (492, 763), (493, 767), (815, 222), (830, 227), (789, 195), (81, 213), (112, 239), (781, 0)],
  [(775, 217), (777, 225), (806, 207), (810, 231), (13, 195), (33, 199), (44, 205), (64, 209), (77, 213), (87, 219), (91, 235), (92, 239), (739, 0)],
  [(260, 387), (276, 391), (290, 395), (302, 399), (307, 405), (317, 409), (321, 411), (327, 419), (328, 423), (329, 431), (741, 0)],
  [(261, 387), (277, 391), (291, 395), (303, 399), (308, 405), (318, 409), (322, 411), (330, 419), (333, 423), (334, 431), (741, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(827, 393), (828, 397), (833, 415), (834, 421), (145, 291), (168, 295), (187, 299), (203, 309), (222, 315), (232, 321), (243, 335), (826, 0)],
  [(742, 898), (760, 896), (561, 0)],
  [(776, 319), (778, 289), (779, 313), (784, 293), (785, 329), (787, 327), (807, 333), (809, 297), (835, 331), (829, 911), (836, 880), (531, 897), (532, 899), (769, 0)],
  [(835, 331), (837, 890), (829, 911), (529, 881), (544, 887), (551, 899), (762, 0)],
  [(782, 221), (832, 215), (15, 195), (35, 199), (46, 205), (66, 209), (79, 213), (100, 227), (103, 235), (105, 239), (746, 0)],
  [(776, 319), (778, 289), (779, 313), (784, 293), (785, 329), (787, 327), (807, 333), (809, 297), (835, 331), (838, 884), (537, 891), (539, 897), (540, 899), (769, 0)],
  [(807, 333), (809, 297), (832, 215), (835, 331), (839, 219), (157, 307), (158, 309), (159, 311), (161, 315), (163, 321), (165, 325), (170, 335), (831, 757), (816, 881), (829, 911), (803, 907), (840, 870), (496, 865), (510, 869), (512, 879), (514, 883), (515, 885), (516, 887), (517, 889), (518, 891), (519, 895), (520, 903), (521, 905), (523, 909), (814, 0)],
  [(832, 215), (839, 219), (496, 865), (498, 867), (510, 869), (512, 879), (513, 881), (514, 883), (515, 885), (516, 887), (517, 889), (518, 891), (519, 895), (520, 903), (521, 905), (522, 907), (523, 909), (524, 911), (831, 757), (814, 0)],
  [(785, 329), (787, 327), (807, 333), (808, 323), (835, 331), (142, 291), (165, 295), (184, 299), (194, 307), (200, 309), (219, 315), (236, 335), (747, 0)],
  [(787, 327), (835, 331), (137, 291), (157, 295), (178, 299), (190, 309), (191, 311), (192, 315), (193, 321), (195, 335), (740, 0)],
  [(798, 747), (799, 753), (822, 749), (426, 723), (442, 733), (457, 737), (463, 741), (468, 745), (487, 757), (489, 763), (490, 767), (743, 0)],
  [(842, 871), (665, 1113), (666, 1123), (669, 1131), (763, 0)],
  [(667, 1111), (684, 1115), (697, 1123), (705, 1131), (710, 1145), (766, 0)],
  [(842, 871), (679, 1113), (699, 1123), (717, 1133), (718, 1135), (764, 0)],
  [(668, 1111), (685, 1115), (692, 1119), (698, 1123), (704, 1127), (712, 1131), (713, 1137), (714, 1143), (715, 1145), (716, 1149), (744, 0)],
  [(675, 1115), (678, 1127), (681, 1139), (682, 1145), (767, 0)],
  [(849, 1129), (687, 1115), (729, 1145), (766, 0)],
  [(842, 871), (504, 867), (551, 891), (555, 893), (836, 0)],
  [(842, 871), (849, 1129), (852, 899), (763, 902), (505, 867), (546, 887), (556, 893), (762, 0)],
  [(776, 319), (778, 289), (779, 313), (784, 293), (785, 329), (787, 327), (807, 333), (808, 323), (809, 297), (835, 331), (842, 871), (843, 325), (844, 307), (841, 295), (769, 310), (138, 291), (180, 299), (206, 315), (747, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(686, 1115), (693, 1119), (723, 1139), (724, 1145), (767, 0)],
  [(657, 1115), (662, 1139), (663, 1145), (767, 0)],
  [(341, 483), (361, 487), (375, 491), (382, 495), (389, 499), (396, 505), (397, 507), (398, 513), (399, 521), (400, 525), (751, 0)],
  [(857, 503), (751, 512), (415, 515), (416, 519), (750, 0)],
  [(582, 1011), (598, 1015), (611, 1019), (618, 1023), (628, 1035), (629, 1041), (630, 1043), (631, 1047), (632, 1055), (748, 0)],
  [(812, 1033), (586, 1011), (602, 1015), (615, 1019), (625, 1023), (640, 1035), (649, 1043), (653, 1049), (654, 1055), (757, 0)],
  [(849, 1129), (853, 1112), (846, 1111), (676, 1119), (850, 0)],
  [(673, 1111), (689, 1115), (696, 1119), (703, 1123), (708, 1127), (720, 1131), (732, 1137), (736, 1143), (737, 1145), (738, 1149), (744, 0)],
  [(812, 1033), (818, 1045), (819, 1013), (842, 871), (859, 1031), (860, 1047), (502, 867), (527, 881), (537, 891), (538, 893), (539, 897), (540, 899), (541, 905), (542, 907), (543, 911), (770, 0)],
  [(728, 1143), (851, 0)],
  [(859, 1031), (860, 1047), (600, 1015), (622, 1023), (638, 1035), (644, 1053), (820, 0)],
  [(859, 1031), (860, 1047), (570, 1011), (571, 1015), (573, 1023), (574, 1035), (577, 1053), (821, 0)],
  [(859, 1031), (860, 1047), (580, 1011), (605, 1023), (606, 1035), (609, 1053), (823, 0)],
  [(799, 753), (822, 749), (832, 215), (839, 219), (842, 871), (845, 755), (831, 757), (836, 892), (497, 865), (511, 869), (525, 879), (535, 883), (545, 887), (549, 889), (554, 895), (556, 903), (557, 905), (559, 909), (761, 0)],
  [(849, 1129), (691, 1119), (706, 1137), (707, 1139), (709, 1143), (711, 1149), (847, 0)],
  [(849, 1129), (862, 1141), (869, 1127), (868, 866), (499, 879), (504, 899), (505, 903), (506, 905), (848, 1131), (861, 1134), (671, 1111), (727, 1139), (864, 0)],
  [(849, 1129), (862, 1141), (869, 1127), (868, 866), (870, 1122), (499, 879), (501, 883), (504, 899), (505, 903), (506, 905), (508, 909), (666, 1111), (677, 1113), (699, 1131), (701, 1135), (749, 0)],
  [(869, 1127), (656, 1111), (658, 1119), (659, 1123), (660, 1131), (661, 1137), (664, 1149), (856, 0)],
  [(860, 1047), (865, 1039), (866, 1009), (867, 1017), (863, 1052), (587, 1011), (603, 1015), (616, 1019), (641, 1035), (647, 1041), (650, 1043), (655, 1055), (748, 0)],
  [(776, 319), (778, 289), (779, 313), (784, 293), (785, 329), (787, 327), (807, 333), (808, 323), (809, 297), (812, 1033), (818, 1045), (819, 1013), (835, 331), (842, 871), (843, 325), (844, 307), (859, 1031), (860, 1047), (865, 1039), (866, 1009), (867, 1017), (502, 867), (537, 891), (538, 893), (539, 897), (540, 899), (873, 1022), (581, 1011), (597, 1015), (617, 1021), (620, 1035), (621, 1037), (623, 1041), (626, 1053), (627, 1055), (756, 298), (824, 311), (179, 309), (189, 335), (769, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(869, 1127), (670, 1111), (700, 1123), (717, 1131), (722, 1137), (725, 1149), (855, 0)],
  [(842, 871), (874, 885), (343, 507), (346, 517), (347, 519), (348, 521), (772, 0)],
  [(857, 503), (344, 483), (365, 487), (378, 491), (386, 495), (393, 499), (405, 507), (412, 515), (413, 519), (414, 525), (750, 0)],
  [(665, 1111), (676, 1119), (677, 1123), (679, 1131), (680, 1137), (683, 1149), (850, 0)],
  [(671, 1111), (694, 1119), (701, 1123), (718, 1131), (726, 1137), (727, 1139), (730, 1149), (864, 0)],
  [(877, 511), (337, 485), (338, 489), (339, 495), (340, 499), (342, 505), (345, 515), (349, 525), (876, 0)],
  [(857, 503), (337, 483), (350, 487), (351, 491), (352, 495), (353, 499), (354, 507), (355, 515), (356, 519), (357, 525), (750, 0)],
  [(842, 871), (857, 503), (874, 885), (877, 511), (881, 485), (377, 509), (380, 517), (759, 0)],
  [(842, 871), (857, 503), (874, 885), (877, 511), (881, 485), (882, 491), (750, 486), (364, 509), (367, 517), (759, 0)],
  [(857, 503), (358, 487), (370, 491), (750, 0)],
  [(776, 319), (778, 289), (779, 313), (784, 293), (785, 329), (787, 327), (807, 333), (809, 297), (835, 331), (842, 871), (843, 325), (844, 307), (874, 885), (507, 867), (547, 887), (552, 891), (558, 893), (562, 897), (564, 899), (568, 911), (774, 314), (197, 309), (224, 335), (854, 0)],
  [(776, 319), (778, 289), (779, 313), (784, 293), (785, 329), (787, 327), (807, 333), (809, 297), (835, 331), (842, 871), (843, 325), (844, 307), (874, 885), (885, 907), (868, 880), (528, 887), (530, 893), (532, 899), (774, 314), (197, 309), (224, 335), (854, 0)],
  [(842, 871), (849, 1129), (862, 1141), (869, 1127), (872, 1109), (874, 885), (875, 1133), (878, 1113), (879, 1135), (885, 907), (764, 1122), (871, 1118), (690, 0)],
  [(849, 1129), (862, 1141), (869, 1127), (872, 1109), (874, 885), (875, 1133), (878, 1113), (879, 1135), (885, 907), (887, 1148), (674, 1111), (721, 1131), (749, 0)],
  [(869, 1127), (672, 1111), (688, 1115), (695, 1119), (702, 1123), (719, 1131), (731, 1139), (733, 1143), (734, 1145), (735, 1149), (765, 0)],
  [(842, 871), (874, 885), (885, 907), (503, 867), (529, 881), (544, 887), (550, 893), (551, 899), (553, 911), (762, 0)],
  [(874, 885), (885, 907), (889, 1137), (890, 891), (868, 866), (499, 879), (501, 883), (504, 899), (505, 903), (506, 905), (508, 909), (888, 0)],
  [(890, 891), (891, 880), (500, 867), (531, 897), (886, 0)],
  [(857, 503), (885, 907), (890, 891), (892, 910), (509, 867), (526, 879), (534, 881), (536, 883), (548, 887), (560, 893), (563, 897), (565, 899), (566, 903), (567, 905), (569, 909), (880, 483), (883, 504), (362, 487), (376, 491), (750, 0)],
  [(347, 483), (368, 487), (381, 491), (388, 495), (395, 499), (403, 505), (408, 507), (416, 513), (419, 521), (420, 525), (751, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(857, 503), (885, 907), (890, 891), (892, 910), (894, 519), (509, 867), (534, 881), (548, 887), (560, 893), (563, 897), (880, 483), (750, 514), (858, 520), (417, 0)],
  [(894, 519), (358, 489), (359, 495), (360, 499), (363, 507), (366, 515), (369, 525), (893, 0)],
  [(885, 907), (890, 891), (892, 910), (894, 519), (509, 867), (534, 881), (548, 887), (560, 893), (563, 897), (893, 488), (880, 483), (884, 0)],
  [(896, 487), (897, 514), (379, 491), (402, 505), (895, 0)],
  [(842, 871), (857, 503), (874, 885), (877, 511), (881, 485), (885, 907), (892, 910), (340, 483), (372, 489), (390, 505), (391, 507), (392, 509), (394, 517), (526, 879), (534, 881), (536, 883), (563, 897), (565, 899), (566, 903), (567, 905), (569, 909), (759, 0)],
  [(842, 871), (857, 503), (874, 885), (877, 511), (881, 485), (885, 907), (892, 910), (339, 483), (371, 489), (383, 505), (384, 507), (385, 509), (387, 517), (526, 879), (534, 881), (536, 883), (563, 897), (565, 899), (566, 903), (567, 905), (569, 909), (759, 0)],
  [(842, 871), (857, 503), (874, 885), (877, 511), (881, 485), (885, 907), (890, 891), (892, 910), (899, 499), (900, 495), (509, 867), (526, 879), (534, 881), (536, 883), (548, 887), (560, 893), (563, 897), (565, 899), (566, 903), (567, 905), (569, 909), (898, 524), (880, 483), (374, 489), (404, 505), (411, 509), (418, 517), (759, 0)],
  [(842, 871), (874, 885), (877, 511), (881, 485), (885, 907), (890, 891), (892, 910), (894, 519), (899, 499), (900, 495), (901, 506), (509, 867), (534, 881), (548, 887), (560, 893), (563, 897), (373, 489), (401, 505), (406, 515), (407, 517), (409, 521), (410, 525), (773, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 835 then (if i < 795 then hintsAtPart0[i-775]?.getD [] else (if i < 815 then hintsAtPart1[i-795]?.getD [] else hintsAtPart2[i-815]?.getD [])) else (if i < 875 then (if i < 855 then hintsAtPart3[i-835]?.getD [] else hintsAtPart4[i-855]?.getD []) else (if i < 895 then hintsAtPart5[i-875]?.getD [] else hintsAtPart6[i-895]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (775+i)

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
theorem allSeedsChunk720 : (List.range' 720 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk736 : (List.range' 736 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk752 : (List.range' 752 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk768 : (List.range' 768 7).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 775) : testSeed i = true := by
  have partition : List.range 775 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 16) ++ (List.range' 576 16) ++ (List.range' 592 16) ++ (List.range' 608 16) ++ (List.range' 624 16) ++ (List.range' 640 16) ++ (List.range' 656 16) ++ (List.range' 672 16) ++ (List.range' 688 16) ++ (List.range' 704 16) ++ (List.range' 720 16) ++ (List.range' 736 16) ++ (List.range' 752 16) ++ (List.range' 768 7) := by decide +kernel
  have all : (List.range 775).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528, allSeedsChunk544, allSeedsChunk560, allSeedsChunk576, allSeedsChunk592, allSeedsChunk608, allSeedsChunk624, allSeedsChunk640, allSeedsChunk656, allSeedsChunk672, allSeedsChunk688, allSeedsChunk704, allSeedsChunk720, allSeedsChunk736, allSeedsChunk752, allSeedsChunk768]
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
  apply replayChecked M hM rowsAt keysAt hintsAt 775 902 allSeeds
  · intro j lo hi
    have check := allRup (j-775) (by omega)
    have e : 775+(j-775) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29284_aux

theorem PEqualNP.Outside.L_lib_29284 :
    let N : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [16, 17], [5, 18], [6, 7], [7, 8], [19, 20], [9, 21], [10, 22], [0, 23], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5, 17], [4, 5], [5, 6], [8, 9, 20], [8, 9], [9, 10], [0, 10], [0, 1]]
    ∀ M : List (List ℕ), M.length = 24 →
      (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 14 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29284_aux.verified M hM
