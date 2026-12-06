import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30684_aux
def base : List (List ℕ) := [[11, 12], [2, 13], [3, 4], [4, 14], [5, 15], [6, 16], [7, 17], [18, 19], [9, 20], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9, 19], [8, 9], [9, 10]]
def n : ℕ := 21
def s : ℕ := 4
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
  [85, 87],
  [85, 97],
  [85, 101],
  [85, 105],
  [85, 111],
  [85, 115],
  [85, 119],
  [85, 125],
  [87, 95],
  [87, 97],
  [87, 99],
  [87, 101],
  [87, 103],
  [87, 105],
  [87, 109],
  [87, 113],
  [87, 115],
  [87, 117],
  [87, 119],
  [87, 121]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [87, 123],
  [87, 125],
  [95, 97],
  [95, 101],
  [95, 105],
  [95, 109],
  [95, 111],
  [95, 115],
  [95, 119],
  [95, 121],
  [95, 125],
  [97, 99],
  [97, 103],
  [97, 105],
  [97, 109],
  [97, 111],
  [97, 113],
  [97, 117],
  [97, 121],
  [97, 123]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [97, 125],
  [99, 101],
  [99, 105],
  [99, 109],
  [99, 111],
  [99, 115],
  [99, 119],
  [99, 125],
  [101, 103],
  [101, 105],
  [101, 109],
  [101, 111],
  [101, 113],
  [101, 115],
  [101, 117],
  [101, 121],
  [101, 123],
  [103, 105],
  [103, 109],
  [103, 111]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [103, 115],
  [103, 119],
  [103, 125],
  [105, 109],
  [105, 111],
  [105, 113],
  [105, 115],
  [105, 117],
  [105, 119],
  [105, 121],
  [105, 123],
  [105, 125],
  [109, 111],
  [109, 113],
  [109, 115],
  [109, 119],
  [109, 123],
  [109, 125],
  [111, 113],
  [111, 115]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [111, 117],
  [111, 119],
  [111, 121],
  [111, 123],
  [111, 125],
  [113, 115],
  [113, 119],
  [113, 121],
  [113, 125],
  [115, 117],
  [115, 119],
  [115, 121],
  [115, 123],
  [115, 125],
  [117, 119],
  [117, 125],
  [119, 121],
  [119, 123],
  [119, 125],
  [121, 123]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [121, 125],
  [123, 125],
  [127, 129],
  [127, 139],
  [127, 141],
  [127, 143],
  [127, 147],
  [127, 153],
  [127, 157],
  [127, 161],
  [127, 163],
  [127, 165],
  [127, 167],
  [129, 131],
  [129, 137],
  [129, 141],
  [129, 145],
  [129, 151],
  [129, 159],
  [131, 139]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [131, 143],
  [131, 147],
  [131, 153],
  [131, 157],
  [131, 161],
  [131, 165],
  [131, 167],
  [137, 139],
  [137, 143],
  [137, 147],
  [137, 153],
  [137, 157],
  [137, 161],
  [137, 165],
  [137, 167],
  [139, 141],
  [139, 145],
  [139, 151],
  [139, 159],
  [141, 143]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [141, 147],
  [141, 153],
  [141, 157],
  [141, 161],
  [141, 165],
  [141, 167],
  [143, 145],
  [143, 151],
  [143, 159],
  [145, 147],
  [145, 153],
  [145, 157],
  [145, 161],
  [145, 165],
  [145, 167],
  [147, 151],
  [147, 159],
  [151, 153],
  [151, 157],
  [151, 161]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [151, 165],
  [151, 167],
  [153, 159],
  [157, 159],
  [157, 163],
  [159, 161],
  [159, 165],
  [159, 167],
  [163, 165],
  [211, 213],
  [211, 217],
  [211, 227],
  [211, 237],
  [211, 245],
  [211, 247],
  [211, 249],
  [211, 251],
  [213, 215],
  [213, 219],
  [213, 225]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [213, 229],
  [213, 235],
  [213, 241],
  [213, 249],
  [215, 217],
  [215, 227],
  [215, 231],
  [215, 233],
  [215, 237],
  [215, 239],
  [215, 245],
  [215, 247],
  [215, 249],
  [215, 251],
  [217, 219],
  [217, 225],
  [217, 229],
  [217, 235],
  [217, 241],
  [219, 227]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [219, 231],
  [219, 233],
  [219, 237],
  [219, 239],
  [219, 245],
  [219, 247],
  [219, 249],
  [219, 251],
  [225, 227],
  [225, 231],
  [225, 233],
  [225, 237],
  [225, 239],
  [225, 245],
  [225, 247],
  [225, 249],
  [225, 251],
  [227, 229],
  [227, 235],
  [227, 241]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [229, 231],
  [229, 233],
  [229, 237],
  [229, 239],
  [229, 245],
  [229, 247],
  [229, 249],
  [229, 251],
  [231, 235],
  [231, 241],
  [233, 235],
  [233, 241],
  [235, 237],
  [235, 239],
  [235, 245],
  [235, 247],
  [235, 249],
  [235, 251],
  [237, 241],
  [239, 241]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [241, 245],
  [241, 247],
  [241, 249],
  [241, 251],
  [247, 249],
  [381, 383],
  [381, 387],
  [381, 391],
  [381, 395],
  [381, 403],
  [381, 409],
  [381, 413],
  [381, 419],
  [383, 385],
  [383, 387],
  [383, 389],
  [383, 391],
  [383, 393],
  [383, 395],
  [383, 401]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [383, 403],
  [383, 405],
  [383, 407],
  [383, 409],
  [383, 411],
  [383, 413],
  [383, 415],
  [383, 417],
  [383, 419],
  [385, 387],
  [385, 391],
  [385, 395],
  [385, 403],
  [385, 409],
  [385, 413],
  [385, 419],
  [387, 389],
  [387, 393],
  [387, 401],
  [387, 405]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [387, 407],
  [387, 411],
  [387, 415],
  [387, 417],
  [389, 391],
  [389, 395],
  [389, 403],
  [389, 409],
  [389, 413],
  [389, 419],
  [391, 393],
  [391, 401],
  [391, 403],
  [391, 405],
  [391, 407],
  [391, 411],
  [391, 415],
  [391, 417],
  [393, 395],
  [393, 403]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [393, 409],
  [393, 413],
  [393, 419],
  [395, 401],
  [395, 403],
  [395, 405],
  [395, 407],
  [395, 411],
  [395, 415],
  [395, 417],
  [401, 403],
  [401, 409],
  [401, 413],
  [401, 419],
  [403, 405],
  [403, 407],
  [403, 409],
  [403, 411],
  [403, 413],
  [403, 415]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [403, 417],
  [403, 419],
  [405, 409],
  [405, 413],
  [405, 419],
  [407, 409],
  [407, 413],
  [407, 419],
  [409, 411],
  [409, 415],
  [409, 417],
  [411, 413],
  [411, 419],
  [413, 415],
  [413, 417],
  [415, 419],
  [417, 419],
  [511, 517],
  [511, 521],
  [511, 523]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [511, 525],
  [511, 527],
  [511, 535],
  [511, 539],
  [511, 543],
  [511, 545],
  [513, 515],
  [513, 521],
  [513, 523],
  [513, 525],
  [513, 527],
  [513, 531],
  [513, 533],
  [513, 539],
  [513, 541],
  [513, 545],
  [515, 517],
  [515, 521],
  [515, 525],
  [515, 535]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [515, 539],
  [515, 543],
  [515, 545],
  [517, 519],
  [517, 521],
  [517, 523],
  [517, 525],
  [517, 527],
  [517, 531],
  [517, 533],
  [517, 537],
  [517, 539],
  [517, 541],
  [517, 545],
  [519, 521],
  [519, 523],
  [519, 525],
  [519, 527],
  [519, 535],
  [519, 539]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [519, 543],
  [519, 545],
  [521, 523],
  [521, 527],
  [521, 531],
  [521, 533],
  [521, 535],
  [521, 537],
  [521, 541],
  [521, 543],
  [523, 525],
  [523, 531],
  [523, 533],
  [523, 535],
  [523, 537],
  [523, 539],
  [523, 543],
  [523, 545],
  [525, 527],
  [525, 531]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [525, 533],
  [525, 535],
  [525, 537],
  [525, 541],
  [525, 543],
  [527, 531],
  [527, 533],
  [527, 535],
  [527, 537],
  [527, 539],
  [527, 543],
  [527, 545],
  [531, 535],
  [531, 539],
  [531, 543],
  [531, 545],
  [533, 535],
  [533, 539],
  [533, 543],
  [533, 545]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [535, 537],
  [535, 539],
  [535, 541],
  [535, 545],
  [537, 539],
  [537, 543],
  [537, 545],
  [539, 541],
  [539, 543],
  [541, 543],
  [541, 545],
  [543, 545],
  [547, 555],
  [547, 557],
  [547, 559],
  [547, 561],
  [547, 563],
  [547, 565],
  [547, 571],
  [547, 575]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [547, 577],
  [547, 579],
  [547, 581],
  [547, 583],
  [547, 585],
  [547, 587],
  [555, 565],
  [555, 569],
  [555, 583],
  [557, 565],
  [557, 569],
  [557, 571],
  [557, 575],
  [557, 583],
  [561, 571],
  [561, 575],
  [565, 571],
  [565, 575],
  [565, 577],
  [565, 579]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [569, 571],
  [569, 575],
  [569, 577],
  [569, 579],
  [571, 575],
  [571, 579],
  [571, 583],
  [571, 585],
  [575, 579],
  [575, 583],
  [577, 583],
  [579, 583],
  [589, 591],
  [589, 601],
  [589, 603],
  [589, 605],
  [589, 609],
  [589, 615],
  [589, 619],
  [589, 621]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [589, 623],
  [589, 625],
  [589, 627],
  [589, 629],
  [591, 593],
  [591, 603],
  [591, 607],
  [591, 613],
  [591, 621],
  [591, 627],
  [593, 601],
  [593, 603],
  [593, 605],
  [593, 609],
  [593, 613],
  [593, 615],
  [593, 619],
  [593, 621],
  [593, 623],
  [593, 627]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [593, 629],
  [601, 607],
  [601, 613],
  [603, 607],
  [603, 609],
  [603, 613],
  [603, 615],
  [603, 619],
  [603, 621],
  [603, 625],
  [605, 607],
  [605, 613],
  [607, 609],
  [607, 613],
  [607, 615],
  [607, 619],
  [607, 621],
  [607, 623],
  [607, 627],
  [607, 629]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [609, 613],
  [609, 621],
  [609, 627],
  [613, 615],
  [613, 619],
  [613, 621],
  [613, 623],
  [613, 625],
  [613, 627],
  [613, 629],
  [615, 621],
  [615, 627],
  [619, 621],
  [619, 627],
  [621, 625],
  [621, 627],
  [625, 627],
  [673, 675],
  [673, 679],
  [673, 681]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [673, 689],
  [673, 691],
  [673, 693],
  [673, 695],
  [673, 699],
  [673, 701],
  [673, 703],
  [673, 707],
  [673, 709],
  [673, 711],
  [673, 713],
  [675, 677],
  [675, 681],
  [675, 691],
  [675, 697],
  [675, 703],
  [675, 709],
  [677, 679],
  [677, 681],
  [677, 689]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [677, 691],
  [677, 693],
  [677, 695],
  [677, 699],
  [677, 701],
  [677, 703],
  [677, 707],
  [677, 709],
  [677, 711],
  [677, 713],
  [679, 681],
  [679, 691],
  [679, 697],
  [679, 703],
  [679, 709],
  [681, 689],
  [681, 691],
  [681, 693],
  [681, 695],
  [681, 697]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [681, 699],
  [681, 701],
  [681, 707],
  [681, 709],
  [681, 711],
  [681, 713],
  [689, 691],
  [689, 697],
  [689, 703],
  [689, 709],
  [691, 693],
  [691, 695],
  [691, 697],
  [691, 699],
  [691, 701],
  [691, 703],
  [691, 707],
  [691, 711],
  [691, 713],
  [693, 697]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [693, 703],
  [693, 709],
  [695, 697],
  [695, 703],
  [695, 709],
  [697, 699],
  [697, 701],
  [697, 703],
  [697, 707],
  [697, 709],
  [697, 711],
  [697, 713],
  [699, 703],
  [699, 709],
  [701, 703],
  [701, 709],
  [703, 707],
  [703, 709],
  [703, 711],
  [703, 713]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [707, 709],
  [709, 711],
  [709, 713],
  [799, 801],
  [799, 807],
  [799, 811],
  [799, 821],
  [799, 825],
  [799, 827],
  [799, 829],
  [799, 833],
  [799, 839],
  [801, 803],
  [801, 807],
  [801, 811],
  [801, 823],
  [801, 829],
  [801, 833],
  [803, 807],
  [803, 811]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [803, 819],
  [803, 821],
  [803, 825],
  [803, 827],
  [803, 829],
  [803, 833],
  [803, 839],
  [805, 811],
  [805, 829],
  [805, 833],
  [807, 811],
  [807, 819],
  [807, 821],
  [807, 823],
  [807, 825],
  [807, 827],
  [807, 839],
  [809, 811],
  [809, 829],
  [809, 833]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [811, 819],
  [811, 821],
  [811, 823],
  [811, 825],
  [811, 827],
  [811, 831],
  [811, 833],
  [811, 835],
  [811, 839],
  [819, 829],
  [819, 833],
  [821, 823],
  [821, 829],
  [821, 833],
  [823, 825],
  [823, 827],
  [823, 829],
  [823, 833],
  [823, 839],
  [825, 829]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [825, 833],
  [827, 829],
  [827, 833],
  [829, 831],
  [829, 835],
  [829, 839],
  [831, 833],
  [833, 835],
  [833, 839],
  [382, 386, 390, 394, 402, 408, 412, 418],
  [512, 516, 520, 524, 534, 538, 542, 544],
  [214, 218, 224, 228, 234, 240, 246, 248, 380, 384, 388, 394, 400, 404, 406, 412, 418],
  [210, 214, 218, 224, 228, 234, 240, 248],
  [386, 390, 394, 402, 408, 412, 416, 418, 510, 514, 518, 522, 526, 530, 532, 536, 540],
  [510, 512, 514, 516, 518, 520, 524, 530, 532, 534, 536, 538, 540, 544],
  [84, 94, 98, 102, 108, 110, 112, 116, 120, 122, 516, 520, 524, 526, 534, 538, 544],
  [86, 96, 100, 104, 110, 112, 114, 118, 122, 124],
  [94, 98, 102, 112, 114, 116, 120, 122, 380, 382, 390, 394, 400, 402, 404, 412, 418],
  [94, 96, 98, 102, 112, 114, 116, 118, 120, 122, 380, 382, 394, 400, 402, 404, 418],
  [380, 382, 384, 388, 392, 400, 402, 404, 406, 410, 414, 416, 806, 810, 828, 832, 838]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [680, 702, 706, 710, 798, 800, 802, 804, 808, 818, 820, 822, 824, 826, 830, 834, 838],
  [672, 676, 680, 690, 696, 702, 708, 710],
  [126, 130, 136, 140, 144, 150, 156, 158, 164],
  [798, 802, 806, 810, 822, 828, 832],
  [126, 130, 136, 140, 144, 150, 158, 162],
  [212, 216, 226, 230, 232, 236, 238, 244, 250, 588, 592, 602, 606, 612, 618, 624, 626],
  [588, 592, 602, 606, 612, 620, 626],
  [86, 94, 98, 102, 108, 110, 112, 116, 120, 382, 390, 394, 400, 408, 412, 416, 418],
  [546, 564, 568, 570, 574, 582, 590, 600, 602, 604, 608, 614, 618, 620, 622, 626, 628],
  [84, 94, 96, 98, 102, 108, 112, 114, 116, 120, 122, 520, 524, 526, 530, 538, 544],
  [84, 94, 96, 98, 100, 102, 104, 108, 112, 114, 116, 118, 120, 122, 124, 526, 530],
  [84, 94, 96, 98, 102, 108, 110, 112, 114, 116, 118, 120, 122, 520, 524, 526, 544],
  [86, 94, 100, 104, 110, 112, 116, 118, 122, 124, 672, 676, 690, 694, 696, 702, 708],
  [128, 138, 142, 146, 152, 156, 160, 164, 166, 546, 556, 560, 564, 568, 570, 578, 582],
  [588, 592, 602, 606, 612, 618, 620, 624],
  [86, 94, 98, 104, 110, 112, 116, 120, 122, 124, 798, 802, 810, 820, 822, 828, 832],
  [546, 556, 560, 564, 568, 574, 578, 582, 584],
  [210, 214, 218, 224, 228, 234, 240, 246],
  [380, 384, 400, 402, 404, 406, 592, 600, 602, 604, 606, 618, 620, 622, 624, 626, 628],
  [86, 96, 100, 104, 108, 110, 114, 118, 120, 124]
]

def rowsAtPart36 : Array (List ℕ) := #[
  [218, 224, 226, 228, 240, 244, 246, 248, 250, 380, 382, 384, 388, 400, 402, 404, 406],
  [86, 94, 96, 98, 100, 102, 108, 110, 112, 114, 116, 118, 120, 122, 124, 382, 400],
  [212, 216, 224, 226, 230, 232, 236, 238, 244, 246, 248, 250, 588, 592, 606, 612, 618],
  [128, 136, 138, 140, 142, 144, 146, 150, 152, 156, 158, 160, 162, 164, 166, 546, 568],
  [510, 512, 514, 516, 518, 530, 532, 534, 536, 540, 542, 798, 818, 820, 822, 832, 838],
  [380, 400, 402, 404, 554, 556, 558, 560, 562, 564, 574, 576, 578, 580, 582, 584, 586],
  [128, 136, 138, 142, 146, 150, 152, 156, 158, 160, 164, 166, 546, 560, 564, 568, 582],
  [588, 592, 606, 612, 618, 620, 624, 674, 678, 688, 692, 694, 698, 700, 706, 710, 712],
  [86, 94, 104, 110, 112, 114, 116, 672, 676, 688, 690, 694, 696, 706, 708, 710, 712],
  [672, 676, 680, 690, 696, 702, 708],
  [546, 554, 556, 570, 574, 576, 578, 674, 688, 690, 692, 694, 698, 706, 708, 710, 712],
  [381],
  [157],
  [158, 144, 136, 126, 140, 150, 130],
  [159, 546, 556, 560, 564, 568, 570, 578, 582],
  [131, 582, 546, 556, 560, 564, 568, 570, 578],
  [167],
  [591],
  [613, 574, 570, 582, 568, 546, 602, 564, 620, 626],
  [609]
]

def rowsAtPart37 : Array (List ℕ) := #[
  [145, 164, 560, 546, 556, 564, 568, 570, 578, 582],
  [139],
  [140, 136, 144, 150, 158, 546, 568, 130],
  [607, 574, 570, 582, 568, 602, 546, 564, 620, 626],
  [615],
  [150, 136, 560, 158, 546, 564, 568, 582, 126, 130, 144],
  [151, 560, 546, 556, 564, 568, 570, 578, 582],
  [593, 574, 570, 568, 602, 546, 582, 564, 620, 626],
  [574, 582, 570, 568, 602, 546, 564, 620, 626, 612, 606],
  [571],
  [626, 620, 568, 546, 564, 582, 602, 574],
  [620, 602, 568, 546, 564, 582, 574],
  [137, 556, 578, 546, 564, 568, 560, 582],
  [144, 136, 150, 158, 546, 568, 130, 560, 564, 582],
  [556, 578, 546, 564, 568, 560, 582],
  [839],
  [711],
  [801],
  [833, 706, 702, 798, 680, 802, 822],
  [827]
]

def rowsAtPart38 : Array (List ℕ) := #[
  [702, 818, 798, 680, 802, 834, 822, 808, 824, 820, 830, 804],
  [213],
  [240, 234, 210, 224, 218, 228, 214],
  [621, 230, 224, 232, 236, 238, 244, 246, 248, 250, 216, 226],
  [565, 674, 688, 690, 692, 694, 698, 706, 708, 712],
  [401],
  [618, 592, 606, 402, 384, 404, 406, 224, 230, 232, 236, 238, 244, 246, 248, 250, 216, 226, 612],
  [592, 612, 606, 402, 384, 404, 406, 224, 230, 232, 236, 238, 244, 246, 248, 250, 216, 226],
  [589, 626, 592, 620, 402, 606, 602, 404, 618, 406, 384],
  [626, 602, 592, 620, 402, 606, 384, 404, 618, 406],
  [602, 618, 620, 606, 592, 402, 384, 404, 406],
  [227],
  [229, 224, 618, 592, 248, 606, 612, 588],
  [237],
  [241, 248, 224, 618, 592, 606, 612, 588],
  [245],
  [219, 612, 592, 618, 606, 224, 588],
  [251],
  [407],
  [385]
]

def rowsAtPart39 : Array (List ℕ) := #[
  [235, 612, 592, 606, 404, 224, 402],
  [247],
  [405],
  [613, 402],
  [382, 228, 402, 224, 218, 408, 248, 240],
  [248, 408, 606, 224, 592, 402, 618, 588],
  [249],
  [547, 402],
  [689],
  [697, 565],
  [699],
  [673, 565],
  [713],
  [677, 565],
  [695],
  [703, 565],
  [565, 708, 690],
  [569, 546, 674, 574, 706, 708, 690, 578, 692],
  [224, 228, 402, 588, 606, 618, 592],
  [225, 602, 612, 618, 606, 592, 588, 624, 626]
]

def rowsAtPart40 : Array (List ℕ) := #[
  [583, 546, 674, 574, 706, 708, 690, 578, 692],
  [217],
  [215, 602, 618, 606, 592, 612, 588, 624, 626],
  [224, 214, 592, 588, 606, 612, 618],
  [701],
  [679],
  [675],
  [574, 582, 706, 708, 690, 692, 620, 602, 546],
  [582, 546, 706, 708, 690, 692, 620, 602],
  [546, 602, 708, 690, 692, 620, 706],
  [825],
  [95],
  [390, 408, 98, 114, 116, 120, 112, 122, 382, 394, 412, 418, 110, 86, 108, 102],
  [692, 706, 620, 612, 546, 708, 690],
  [693],
  [621],
  [545, 390, 408, 418, 402, 386, 412, 394, 416],
  [541],
  [543, 408, 418, 402, 386, 412, 394, 416, 390],
  [515]
]

def rowsAtPart41 : Array (List ℕ) := #[
  [121],
  [109, 122, 96, 110, 114, 118, 86, 112],
  [525, 408, 402, 418, 412, 394, 416, 390, 386],
  [526, 116, 402, 412, 394, 118, 96, 110, 112, 114, 108, 418, 102, 122, 84, 98],
  [125, 108, 412, 394, 118, 96, 110, 112, 114, 402, 418, 122],
  [527],
  [103, 124, 96, 110, 114, 118, 122, 112],
  [117, 124, 96, 110, 114, 118, 122, 112],
  [101, 394, 412, 118, 96, 110, 112, 114, 108, 418, 402, 122],
  [85, 100, 96, 110, 114, 118, 112, 122, 124],
  [394, 418, 96, 110, 114, 118, 122, 402, 412, 108, 112],
  [99, 122, 96, 110, 114, 118, 112],
  [109, 122, 110, 114, 118, 96, 112],
  [124, 100, 110, 112, 114, 96, 118, 122, 524, 544, 520],
  [125, 122, 110, 112, 114, 96, 118, 520, 524, 544],
  [122, 118, 110, 112, 114, 96, 520, 524, 544],
  [118, 96, 114, 110, 112, 520, 524, 544],
  [538, 96, 542, 524, 520, 114, 112, 544, 102, 108, 122, 116, 98, 84],
  [811, 680, 702],
  [821]
]

def rowsAtPart42 : Array (List ℕ) := #[
  [703, 86, 112, 114, 110, 104, 116],
  [672, 676, 696, 708, 690, 110, 112, 114, 86, 104, 116],
  [673, 810, 798, 822, 802, 98, 112, 116, 122, 110, 86, 124, 104, 702],
  [681, 672, 110, 112, 114, 86, 104, 116],
  [829, 680, 702],
  [810, 798, 822, 802, 98, 112, 116, 122, 110, 86, 124, 104, 114],
  [681, 86, 112, 114, 110, 104, 116],
  [542, 520, 798, 822, 832, 96, 524, 818, 114, 112, 544, 102, 108, 122, 116, 98, 84],
  [520, 544, 524, 798, 822, 832, 96, 818, 114, 112, 102, 108, 122, 116, 98, 84],
  [521, 818, 798, 822, 832],
  [545, 818, 832, 822, 798],
  [822, 798, 96, 114, 112, 102, 108, 122, 116, 98, 84, 110, 86, 124, 104],
  [402, 706, 690, 708],
  [403, 86, 122, 114, 112, 116, 102, 110, 108, 98],
  [391, 806, 828, 832, 810],
  [419, 806, 828, 832, 810],
  [393],
  [103],
  [99],
  [117, 118, 110, 114, 96, 122, 112]
]

def rowsAtPart43 : Array (List ℕ) := #[
  [807, 832, 114, 96, 112, 110, 118],
  [799, 410, 402, 382, 416, 388, 414],
  [829, 832, 798, 114, 96, 112, 110, 118],
  [832, 410, 96, 112, 110, 118, 114, 402, 382, 416, 388, 414],
  [86, 810, 798, 112, 122, 110, 802, 124, 822, 114, 382, 96, 118],
  [531, 118, 96, 112, 110, 114],
  [124, 104, 96, 112, 114, 122, 118, 798, 110, 802, 810, 822, 382],
  [104, 834, 822, 798, 802, 808, 818, 830, 804, 112, 114, 110, 96, 122, 118, 810, 382],
  [833, 822, 112, 122, 110, 798, 114, 382, 96, 118],
  [823, 118, 112, 110, 96, 114, 402, 382, 122],
  [395, 832, 112, 110, 118, 114, 402, 382, 96],
  [832, 118, 112, 110, 96, 114, 402, 382, 122],
  [118, 382, 122, 110, 114, 112, 96, 402],
  [415],
  [413, 799],
  [799, 402, 382, 114, 116, 112, 122, 810, 832, 828],
  [395, 810, 806, 832, 828],
  [119, 122, 832, 114, 112, 382, 96, 110],
  [122, 832, 112, 114, 110, 96, 382],
  [123]
]

def rowsAtPart44 : Array (List ℕ) := #[
  [113],
  [118, 96, 114, 108, 110, 86],
  [523],
  [539, 418, 394, 386, 412, 416, 408, 390, 402],
  [521, 418, 394, 386, 412, 416, 408, 390, 402],
  [96, 110, 538, 520, 530, 114, 544, 108, 116, 524, 86],
  [533],
  [535, 416, 418, 412, 394, 408, 390, 402, 530, 386],
  [390, 412, 418, 394, 402, 530, 524, 538, 520, 108, 544, 116, 110, 84, 114],
  [807, 104, 124, 116, 110, 86, 114],
  [391, 104, 124, 116, 110, 86, 114],
  [833, 104, 124, 116, 110, 86, 114],
  [110, 116, 530, 524, 538, 520, 108, 544, 402, 114, 86],
  [117],
  [383, 96, 114, 110],
  [96, 110, 114],
  [524, 544, 538, 520, 110, 114],
  [382, 402, 806, 832, 828, 810, 114, 390],
  [110, 114],
  [531]
]

def rowsAtPart45 : Array (List ℕ) := #[
  [114],
  [383, 402, 418, 394, 524, 538, 520, 544],
  [832, 828, 810, 402, 382, 410, 388, 416],
  [833, 702],
  [409, 828, 832, 810],
  [829, 702],
  [417],
  [703, 402],
  [690, 708, 402],
  [413, 810],
  [411],
  [389],
  [681, 402],
  [402],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 460 then (if i < 220 then (if i < 100 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []))) else (if i < 160 then (if i < 120 then rowsAtPart5[i-100]?.getD [] else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD [])) else (if i < 180 then rowsAtPart8[i-160]?.getD [] else (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD [])))) else (if i < 340 then (if i < 280 then (if i < 240 then rowsAtPart11[i-220]?.getD [] else (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD [])) else (if i < 300 then rowsAtPart14[i-280]?.getD [] else (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD []))) else (if i < 400 then (if i < 360 then rowsAtPart17[i-340]?.getD [] else (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD [])) else (if i < 420 then rowsAtPart20[i-400]?.getD [] else (if i < 440 then rowsAtPart21[i-420]?.getD [] else rowsAtPart22[i-440]?.getD []))))) else (if i < 680 then (if i < 560 then (if i < 500 then (if i < 480 then rowsAtPart23[i-460]?.getD [] else rowsAtPart24[i-480]?.getD []) else (if i < 520 then rowsAtPart25[i-500]?.getD [] else (if i < 540 then rowsAtPart26[i-520]?.getD [] else rowsAtPart27[i-540]?.getD []))) else (if i < 620 then (if i < 580 then rowsAtPart28[i-560]?.getD [] else (if i < 600 then rowsAtPart29[i-580]?.getD [] else rowsAtPart30[i-600]?.getD [])) else (if i < 640 then rowsAtPart31[i-620]?.getD [] else (if i < 660 then rowsAtPart32[i-640]?.getD [] else rowsAtPart33[i-660]?.getD [])))) else (if i < 800 then (if i < 740 then (if i < 700 then rowsAtPart34[i-680]?.getD [] else (if i < 720 then rowsAtPart35[i-700]?.getD [] else rowsAtPart36[i-720]?.getD [])) else (if i < 760 then rowsAtPart37[i-740]?.getD [] else (if i < 780 then rowsAtPart38[i-760]?.getD [] else rowsAtPart39[i-780]?.getD []))) else (if i < 860 then (if i < 820 then rowsAtPart40[i-800]?.getD [] else (if i < 840 then rowsAtPart41[i-820]?.getD [] else rowsAtPart42[i-840]?.getD [])) else (if i < 880 then rowsAtPart43[i-860]?.getD [] else (if i < 900 then rowsAtPart44[i-880]?.getD [] else rowsAtPart45[i-900]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 2, 0, 1),
  (1, 2, 0, 6),
  (1, 2, 0, 8),
  (1, 2, 0, 10),
  (1, 2, 0, 13),
  (1, 2, 0, 15),
  (1, 2, 0, 17),
  (1, 2, 0, 20),
  (1, 2, 1, 5),
  (1, 2, 1, 6),
  (1, 2, 1, 7),
  (1, 2, 1, 8),
  (1, 2, 1, 9),
  (1, 2, 1, 10),
  (1, 2, 1, 12),
  (1, 2, 1, 14),
  (1, 2, 1, 15),
  (1, 2, 1, 16),
  (1, 2, 1, 17),
  (1, 2, 1, 18)
]

def keysAtPart1 : Array (Key) := #[
  (1, 2, 1, 19),
  (1, 2, 1, 20),
  (1, 2, 5, 6),
  (1, 2, 5, 8),
  (1, 2, 5, 10),
  (1, 2, 5, 12),
  (1, 2, 5, 13),
  (1, 2, 5, 15),
  (1, 2, 5, 17),
  (1, 2, 5, 18),
  (1, 2, 5, 20),
  (1, 2, 6, 7),
  (1, 2, 6, 9),
  (1, 2, 6, 10),
  (1, 2, 6, 12),
  (1, 2, 6, 13),
  (1, 2, 6, 14),
  (1, 2, 6, 16),
  (1, 2, 6, 18),
  (1, 2, 6, 19)
]

def keysAtPart2 : Array (Key) := #[
  (1, 2, 6, 20),
  (1, 2, 7, 8),
  (1, 2, 7, 10),
  (1, 2, 7, 12),
  (1, 2, 7, 13),
  (1, 2, 7, 15),
  (1, 2, 7, 17),
  (1, 2, 7, 20),
  (1, 2, 8, 9),
  (1, 2, 8, 10),
  (1, 2, 8, 12),
  (1, 2, 8, 13),
  (1, 2, 8, 14),
  (1, 2, 8, 15),
  (1, 2, 8, 16),
  (1, 2, 8, 18),
  (1, 2, 8, 19),
  (1, 2, 9, 10),
  (1, 2, 9, 12),
  (1, 2, 9, 13)
]

def keysAtPart3 : Array (Key) := #[
  (1, 2, 9, 15),
  (1, 2, 9, 17),
  (1, 2, 9, 20),
  (1, 2, 10, 12),
  (1, 2, 10, 13),
  (1, 2, 10, 14),
  (1, 2, 10, 15),
  (1, 2, 10, 16),
  (1, 2, 10, 17),
  (1, 2, 10, 18),
  (1, 2, 10, 19),
  (1, 2, 10, 20),
  (1, 2, 12, 13),
  (1, 2, 12, 14),
  (1, 2, 12, 15),
  (1, 2, 12, 17),
  (1, 2, 12, 19),
  (1, 2, 12, 20),
  (1, 2, 13, 14),
  (1, 2, 13, 15)
]

def keysAtPart4 : Array (Key) := #[
  (1, 2, 13, 16),
  (1, 2, 13, 17),
  (1, 2, 13, 18),
  (1, 2, 13, 19),
  (1, 2, 13, 20),
  (1, 2, 14, 15),
  (1, 2, 14, 17),
  (1, 2, 14, 18),
  (1, 2, 14, 20),
  (1, 2, 15, 16),
  (1, 2, 15, 17),
  (1, 2, 15, 18),
  (1, 2, 15, 19),
  (1, 2, 15, 20),
  (1, 2, 16, 17),
  (1, 2, 16, 20),
  (1, 2, 17, 18),
  (1, 2, 17, 19),
  (1, 2, 17, 20),
  (1, 2, 18, 19)
]

def keysAtPart5 : Array (Key) := #[
  (1, 2, 18, 20),
  (1, 2, 19, 20),
  (1, 3, 0, 1),
  (1, 3, 0, 6),
  (1, 3, 0, 7),
  (1, 3, 0, 8),
  (1, 3, 0, 10),
  (1, 3, 0, 13),
  (1, 3, 0, 15),
  (1, 3, 0, 17),
  (1, 3, 0, 18),
  (1, 3, 0, 19),
  (1, 3, 0, 20),
  (1, 3, 1, 2),
  (1, 3, 1, 5),
  (1, 3, 1, 7),
  (1, 3, 1, 9),
  (1, 3, 1, 12),
  (1, 3, 1, 16),
  (1, 3, 2, 6)
]

def keysAtPart6 : Array (Key) := #[
  (1, 3, 2, 8),
  (1, 3, 2, 10),
  (1, 3, 2, 13),
  (1, 3, 2, 15),
  (1, 3, 2, 17),
  (1, 3, 2, 19),
  (1, 3, 2, 20),
  (1, 3, 5, 6),
  (1, 3, 5, 8),
  (1, 3, 5, 10),
  (1, 3, 5, 13),
  (1, 3, 5, 15),
  (1, 3, 5, 17),
  (1, 3, 5, 19),
  (1, 3, 5, 20),
  (1, 3, 6, 7),
  (1, 3, 6, 9),
  (1, 3, 6, 12),
  (1, 3, 6, 16),
  (1, 3, 7, 8)
]

def keysAtPart7 : Array (Key) := #[
  (1, 3, 7, 10),
  (1, 3, 7, 13),
  (1, 3, 7, 15),
  (1, 3, 7, 17),
  (1, 3, 7, 19),
  (1, 3, 7, 20),
  (1, 3, 8, 9),
  (1, 3, 8, 12),
  (1, 3, 8, 16),
  (1, 3, 9, 10),
  (1, 3, 9, 13),
  (1, 3, 9, 15),
  (1, 3, 9, 17),
  (1, 3, 9, 19),
  (1, 3, 9, 20),
  (1, 3, 10, 12),
  (1, 3, 10, 16),
  (1, 3, 12, 13),
  (1, 3, 12, 15),
  (1, 3, 12, 17)
]

def keysAtPart8 : Array (Key) := #[
  (1, 3, 12, 19),
  (1, 3, 12, 20),
  (1, 3, 13, 16),
  (1, 3, 15, 16),
  (1, 3, 15, 18),
  (1, 3, 16, 17),
  (1, 3, 16, 19),
  (1, 3, 16, 20),
  (1, 3, 18, 19),
  (1, 5, 0, 1),
  (1, 5, 0, 3),
  (1, 5, 0, 8),
  (1, 5, 0, 13),
  (1, 5, 0, 17),
  (1, 5, 0, 18),
  (1, 5, 0, 19),
  (1, 5, 0, 20),
  (1, 5, 1, 2),
  (1, 5, 1, 4),
  (1, 5, 1, 7)
]

def keysAtPart9 : Array (Key) := #[
  (1, 5, 1, 9),
  (1, 5, 1, 12),
  (1, 5, 1, 15),
  (1, 5, 1, 19),
  (1, 5, 2, 3),
  (1, 5, 2, 8),
  (1, 5, 2, 10),
  (1, 5, 2, 11),
  (1, 5, 2, 13),
  (1, 5, 2, 14),
  (1, 5, 2, 17),
  (1, 5, 2, 18),
  (1, 5, 2, 19),
  (1, 5, 2, 20),
  (1, 5, 3, 4),
  (1, 5, 3, 7),
  (1, 5, 3, 9),
  (1, 5, 3, 12),
  (1, 5, 3, 15),
  (1, 5, 4, 8)
]

def keysAtPart10 : Array (Key) := #[
  (1, 5, 4, 10),
  (1, 5, 4, 11),
  (1, 5, 4, 13),
  (1, 5, 4, 14),
  (1, 5, 4, 17),
  (1, 5, 4, 18),
  (1, 5, 4, 19),
  (1, 5, 4, 20),
  (1, 5, 7, 8),
  (1, 5, 7, 10),
  (1, 5, 7, 11),
  (1, 5, 7, 13),
  (1, 5, 7, 14),
  (1, 5, 7, 17),
  (1, 5, 7, 18),
  (1, 5, 7, 19),
  (1, 5, 7, 20),
  (1, 5, 8, 9),
  (1, 5, 8, 12),
  (1, 5, 8, 15)
]

def keysAtPart11 : Array (Key) := #[
  (1, 5, 9, 10),
  (1, 5, 9, 11),
  (1, 5, 9, 13),
  (1, 5, 9, 14),
  (1, 5, 9, 17),
  (1, 5, 9, 18),
  (1, 5, 9, 19),
  (1, 5, 9, 20),
  (1, 5, 10, 12),
  (1, 5, 10, 15),
  (1, 5, 11, 12),
  (1, 5, 11, 15),
  (1, 5, 12, 13),
  (1, 5, 12, 14),
  (1, 5, 12, 17),
  (1, 5, 12, 18),
  (1, 5, 12, 19),
  (1, 5, 12, 20),
  (1, 5, 13, 15),
  (1, 5, 14, 15)
]

def keysAtPart12 : Array (Key) := #[
  (1, 5, 15, 17),
  (1, 5, 15, 18),
  (1, 5, 15, 19),
  (1, 5, 15, 20),
  (1, 5, 18, 19),
  (1, 9, 1, 2),
  (1, 9, 1, 4),
  (1, 9, 1, 6),
  (1, 9, 1, 8),
  (1, 9, 1, 12),
  (1, 9, 1, 15),
  (1, 9, 1, 17),
  (1, 9, 1, 20),
  (1, 9, 2, 3),
  (1, 9, 2, 4),
  (1, 9, 2, 5),
  (1, 9, 2, 6),
  (1, 9, 2, 7),
  (1, 9, 2, 8),
  (1, 9, 2, 11)
]

def keysAtPart13 : Array (Key) := #[
  (1, 9, 2, 12),
  (1, 9, 2, 13),
  (1, 9, 2, 14),
  (1, 9, 2, 15),
  (1, 9, 2, 16),
  (1, 9, 2, 17),
  (1, 9, 2, 18),
  (1, 9, 2, 19),
  (1, 9, 2, 20),
  (1, 9, 3, 4),
  (1, 9, 3, 6),
  (1, 9, 3, 8),
  (1, 9, 3, 12),
  (1, 9, 3, 15),
  (1, 9, 3, 17),
  (1, 9, 3, 20),
  (1, 9, 4, 5),
  (1, 9, 4, 7),
  (1, 9, 4, 11),
  (1, 9, 4, 13)
]

def keysAtPart14 : Array (Key) := #[
  (1, 9, 4, 14),
  (1, 9, 4, 16),
  (1, 9, 4, 18),
  (1, 9, 4, 19),
  (1, 9, 5, 6),
  (1, 9, 5, 8),
  (1, 9, 5, 12),
  (1, 9, 5, 15),
  (1, 9, 5, 17),
  (1, 9, 5, 20),
  (1, 9, 6, 7),
  (1, 9, 6, 11),
  (1, 9, 6, 12),
  (1, 9, 6, 13),
  (1, 9, 6, 14),
  (1, 9, 6, 16),
  (1, 9, 6, 18),
  (1, 9, 6, 19),
  (1, 9, 7, 8),
  (1, 9, 7, 12)
]

def keysAtPart15 : Array (Key) := #[
  (1, 9, 7, 15),
  (1, 9, 7, 17),
  (1, 9, 7, 20),
  (1, 9, 8, 11),
  (1, 9, 8, 12),
  (1, 9, 8, 13),
  (1, 9, 8, 14),
  (1, 9, 8, 16),
  (1, 9, 8, 18),
  (1, 9, 8, 19),
  (1, 9, 11, 12),
  (1, 9, 11, 15),
  (1, 9, 11, 17),
  (1, 9, 11, 20),
  (1, 9, 12, 13),
  (1, 9, 12, 14),
  (1, 9, 12, 15),
  (1, 9, 12, 16),
  (1, 9, 12, 17),
  (1, 9, 12, 18)
]

def keysAtPart16 : Array (Key) := #[
  (1, 9, 12, 19),
  (1, 9, 12, 20),
  (1, 9, 13, 15),
  (1, 9, 13, 17),
  (1, 9, 13, 20),
  (1, 9, 14, 15),
  (1, 9, 14, 17),
  (1, 9, 14, 20),
  (1, 9, 15, 16),
  (1, 9, 15, 18),
  (1, 9, 15, 19),
  (1, 9, 16, 17),
  (1, 9, 16, 20),
  (1, 9, 17, 18),
  (1, 9, 17, 19),
  (1, 9, 18, 20),
  (1, 9, 19, 20),
  (1, 12, 3, 6),
  (1, 12, 3, 8),
  (1, 12, 3, 9)
]

def keysAtPart17 : Array (Key) := #[
  (1, 12, 3, 10),
  (1, 12, 3, 11),
  (1, 12, 3, 15),
  (1, 12, 3, 17),
  (1, 12, 3, 19),
  (1, 12, 3, 20),
  (1, 12, 4, 5),
  (1, 12, 4, 8),
  (1, 12, 4, 9),
  (1, 12, 4, 10),
  (1, 12, 4, 11),
  (1, 12, 4, 13),
  (1, 12, 4, 14),
  (1, 12, 4, 17),
  (1, 12, 4, 18),
  (1, 12, 4, 20),
  (1, 12, 5, 6),
  (1, 12, 5, 8),
  (1, 12, 5, 10),
  (1, 12, 5, 15)
]

def keysAtPart18 : Array (Key) := #[
  (1, 12, 5, 17),
  (1, 12, 5, 19),
  (1, 12, 5, 20),
  (1, 12, 6, 7),
  (1, 12, 6, 8),
  (1, 12, 6, 9),
  (1, 12, 6, 10),
  (1, 12, 6, 11),
  (1, 12, 6, 13),
  (1, 12, 6, 14),
  (1, 12, 6, 16),
  (1, 12, 6, 17),
  (1, 12, 6, 18),
  (1, 12, 6, 20),
  (1, 12, 7, 8),
  (1, 12, 7, 9),
  (1, 12, 7, 10),
  (1, 12, 7, 11),
  (1, 12, 7, 15),
  (1, 12, 7, 17)
]

def keysAtPart19 : Array (Key) := #[
  (1, 12, 7, 19),
  (1, 12, 7, 20),
  (1, 12, 8, 9),
  (1, 12, 8, 11),
  (1, 12, 8, 13),
  (1, 12, 8, 14),
  (1, 12, 8, 15),
  (1, 12, 8, 16),
  (1, 12, 8, 18),
  (1, 12, 8, 19),
  (1, 12, 9, 10),
  (1, 12, 9, 13),
  (1, 12, 9, 14),
  (1, 12, 9, 15),
  (1, 12, 9, 16),
  (1, 12, 9, 17),
  (1, 12, 9, 19),
  (1, 12, 9, 20),
  (1, 12, 10, 11),
  (1, 12, 10, 13)
]

def keysAtPart20 : Array (Key) := #[
  (1, 12, 10, 14),
  (1, 12, 10, 15),
  (1, 12, 10, 16),
  (1, 12, 10, 18),
  (1, 12, 10, 19),
  (1, 12, 11, 13),
  (1, 12, 11, 14),
  (1, 12, 11, 15),
  (1, 12, 11, 16),
  (1, 12, 11, 17),
  (1, 12, 11, 19),
  (1, 12, 11, 20),
  (1, 12, 13, 15),
  (1, 12, 13, 17),
  (1, 12, 13, 19),
  (1, 12, 13, 20),
  (1, 12, 14, 15),
  (1, 12, 14, 17),
  (1, 12, 14, 19),
  (1, 12, 14, 20)
]

def keysAtPart21 : Array (Key) := #[
  (1, 12, 15, 16),
  (1, 12, 15, 17),
  (1, 12, 15, 18),
  (1, 12, 15, 20),
  (1, 12, 16, 17),
  (1, 12, 16, 19),
  (1, 12, 16, 20),
  (1, 12, 17, 18),
  (1, 12, 17, 19),
  (1, 12, 18, 19),
  (1, 12, 18, 20),
  (1, 12, 19, 20),
  (1, 13, 0, 4),
  (1, 13, 0, 5),
  (1, 13, 0, 6),
  (1, 13, 0, 7),
  (1, 13, 0, 8),
  (1, 13, 0, 9),
  (1, 13, 0, 12),
  (1, 13, 0, 14)
]

def keysAtPart22 : Array (Key) := #[
  (1, 13, 0, 15),
  (1, 13, 0, 16),
  (1, 13, 0, 17),
  (1, 13, 0, 18),
  (1, 13, 0, 19),
  (1, 13, 0, 20),
  (1, 13, 4, 9),
  (1, 13, 4, 11),
  (1, 13, 4, 18),
  (1, 13, 5, 9),
  (1, 13, 5, 11),
  (1, 13, 5, 12),
  (1, 13, 5, 14),
  (1, 13, 5, 18),
  (1, 13, 7, 12),
  (1, 13, 7, 14),
  (1, 13, 9, 12),
  (1, 13, 9, 14),
  (1, 13, 9, 15),
  (1, 13, 9, 16)
]

def keysAtPart23 : Array (Key) := #[
  (1, 13, 11, 12),
  (1, 13, 11, 14),
  (1, 13, 11, 15),
  (1, 13, 11, 16),
  (1, 13, 12, 14),
  (1, 13, 12, 16),
  (1, 13, 12, 18),
  (1, 13, 12, 19),
  (1, 13, 14, 16),
  (1, 13, 14, 18),
  (1, 13, 15, 18),
  (1, 13, 16, 18),
  (1, 14, 0, 1),
  (1, 14, 0, 6),
  (1, 14, 0, 7),
  (1, 14, 0, 8),
  (1, 14, 0, 10),
  (1, 14, 0, 13),
  (1, 14, 0, 15),
  (1, 14, 0, 16)
]

def keysAtPart24 : Array (Key) := #[
  (1, 14, 0, 17),
  (1, 14, 0, 18),
  (1, 14, 0, 19),
  (1, 14, 0, 20),
  (1, 14, 1, 2),
  (1, 14, 1, 7),
  (1, 14, 1, 9),
  (1, 14, 1, 12),
  (1, 14, 1, 16),
  (1, 14, 1, 19),
  (1, 14, 2, 6),
  (1, 14, 2, 7),
  (1, 14, 2, 8),
  (1, 14, 2, 10),
  (1, 14, 2, 12),
  (1, 14, 2, 13),
  (1, 14, 2, 15),
  (1, 14, 2, 16),
  (1, 14, 2, 17),
  (1, 14, 2, 19)
]

def keysAtPart25 : Array (Key) := #[
  (1, 14, 2, 20),
  (1, 14, 6, 9),
  (1, 14, 6, 12),
  (1, 14, 7, 9),
  (1, 14, 7, 10),
  (1, 14, 7, 12),
  (1, 14, 7, 13),
  (1, 14, 7, 15),
  (1, 14, 7, 16),
  (1, 14, 7, 18),
  (1, 14, 8, 9),
  (1, 14, 8, 12),
  (1, 14, 9, 10),
  (1, 14, 9, 12),
  (1, 14, 9, 13),
  (1, 14, 9, 15),
  (1, 14, 9, 16),
  (1, 14, 9, 17),
  (1, 14, 9, 19),
  (1, 14, 9, 20)
]

def keysAtPart26 : Array (Key) := #[
  (1, 14, 10, 12),
  (1, 14, 10, 16),
  (1, 14, 10, 19),
  (1, 14, 12, 13),
  (1, 14, 12, 15),
  (1, 14, 12, 16),
  (1, 14, 12, 17),
  (1, 14, 12, 18),
  (1, 14, 12, 19),
  (1, 14, 12, 20),
  (1, 14, 13, 16),
  (1, 14, 13, 19),
  (1, 14, 15, 16),
  (1, 14, 15, 19),
  (1, 14, 16, 18),
  (1, 14, 16, 19),
  (1, 14, 18, 19),
  (1, 16, 0, 1),
  (1, 16, 0, 3),
  (1, 16, 0, 4)
]

def keysAtPart27 : Array (Key) := #[
  (1, 16, 0, 8),
  (1, 16, 0, 9),
  (1, 16, 0, 10),
  (1, 16, 0, 11),
  (1, 16, 0, 13),
  (1, 16, 0, 14),
  (1, 16, 0, 15),
  (1, 16, 0, 17),
  (1, 16, 0, 18),
  (1, 16, 0, 19),
  (1, 16, 0, 20),
  (1, 16, 1, 2),
  (1, 16, 1, 4),
  (1, 16, 1, 9),
  (1, 16, 1, 12),
  (1, 16, 1, 15),
  (1, 16, 1, 18),
  (1, 16, 2, 3),
  (1, 16, 2, 4),
  (1, 16, 2, 8)
]

def keysAtPart28 : Array (Key) := #[
  (1, 16, 2, 9),
  (1, 16, 2, 10),
  (1, 16, 2, 11),
  (1, 16, 2, 13),
  (1, 16, 2, 14),
  (1, 16, 2, 15),
  (1, 16, 2, 17),
  (1, 16, 2, 18),
  (1, 16, 2, 19),
  (1, 16, 2, 20),
  (1, 16, 3, 4),
  (1, 16, 3, 9),
  (1, 16, 3, 12),
  (1, 16, 3, 15),
  (1, 16, 3, 18),
  (1, 16, 4, 8),
  (1, 16, 4, 9),
  (1, 16, 4, 10),
  (1, 16, 4, 11),
  (1, 16, 4, 12)
]

def keysAtPart29 : Array (Key) := #[
  (1, 16, 4, 13),
  (1, 16, 4, 14),
  (1, 16, 4, 17),
  (1, 16, 4, 18),
  (1, 16, 4, 19),
  (1, 16, 4, 20),
  (1, 16, 8, 9),
  (1, 16, 8, 12),
  (1, 16, 8, 15),
  (1, 16, 8, 18),
  (1, 16, 9, 10),
  (1, 16, 9, 11),
  (1, 16, 9, 12),
  (1, 16, 9, 13),
  (1, 16, 9, 14),
  (1, 16, 9, 15),
  (1, 16, 9, 17),
  (1, 16, 9, 19),
  (1, 16, 9, 20),
  (1, 16, 10, 12)
]

def keysAtPart30 : Array (Key) := #[
  (1, 16, 10, 15),
  (1, 16, 10, 18),
  (1, 16, 11, 12),
  (1, 16, 11, 15),
  (1, 16, 11, 18),
  (1, 16, 12, 13),
  (1, 16, 12, 14),
  (1, 16, 12, 15),
  (1, 16, 12, 17),
  (1, 16, 12, 18),
  (1, 16, 12, 19),
  (1, 16, 12, 20),
  (1, 16, 13, 15),
  (1, 16, 13, 18),
  (1, 16, 14, 15),
  (1, 16, 14, 18),
  (1, 16, 15, 17),
  (1, 16, 15, 18),
  (1, 16, 15, 19),
  (1, 16, 15, 20)
]

def keysAtPart31 : Array (Key) := #[
  (1, 16, 17, 18),
  (1, 16, 18, 19),
  (1, 16, 18, 20),
  (1, 19, 0, 1),
  (1, 19, 0, 4),
  (1, 19, 0, 6),
  (1, 19, 0, 11),
  (1, 19, 0, 13),
  (1, 19, 0, 14),
  (1, 19, 0, 15),
  (1, 19, 0, 17),
  (1, 19, 0, 20),
  (1, 19, 1, 2),
  (1, 19, 1, 4),
  (1, 19, 1, 6),
  (1, 19, 1, 12),
  (1, 19, 1, 15),
  (1, 19, 1, 17),
  (1, 19, 2, 4),
  (1, 19, 2, 6)
]

def keysAtPart32 : Array (Key) := #[
  (1, 19, 2, 10),
  (1, 19, 2, 11),
  (1, 19, 2, 13),
  (1, 19, 2, 14),
  (1, 19, 2, 15),
  (1, 19, 2, 17),
  (1, 19, 2, 20),
  (1, 19, 3, 6),
  (1, 19, 3, 15),
  (1, 19, 3, 17),
  (1, 19, 4, 6),
  (1, 19, 4, 10),
  (1, 19, 4, 11),
  (1, 19, 4, 12),
  (1, 19, 4, 13),
  (1, 19, 4, 14),
  (1, 19, 4, 20),
  (1, 19, 5, 6),
  (1, 19, 5, 15),
  (1, 19, 5, 17)
]

def keysAtPart33 : Array (Key) := #[
  (1, 19, 6, 10),
  (1, 19, 6, 11),
  (1, 19, 6, 12),
  (1, 19, 6, 13),
  (1, 19, 6, 14),
  (1, 19, 6, 16),
  (1, 19, 6, 17),
  (1, 19, 6, 18),
  (1, 19, 6, 20),
  (1, 19, 10, 15),
  (1, 19, 10, 17),
  (1, 19, 11, 12),
  (1, 19, 11, 15),
  (1, 19, 11, 17),
  (1, 19, 12, 13),
  (1, 19, 12, 14),
  (1, 19, 12, 15),
  (1, 19, 12, 17),
  (1, 19, 12, 20),
  (1, 19, 13, 15)
]

def keysAtPart34 : Array (Key) := #[
  (1, 19, 13, 17),
  (1, 19, 14, 15),
  (1, 19, 14, 17),
  (1, 19, 15, 16),
  (1, 19, 15, 18),
  (1, 19, 15, 20),
  (1, 19, 16, 17),
  (1, 19, 17, 18),
  (1, 19, 17, 20),
  (2, 1217877, 0, 0),
  (2, 1738070, 0, 0),
  (2, 889556, 0, 0),
  (2, 627413, 0, 0),
  (2, 1742161, 0, 0),
  (2, 1566206, 0, 0),
  (2, 881337, 0, 0),
  (2, 1762650, 0, 0),
  (2, 901816, 0, 0),
  (2, 1032952, 0, 0),
  (2, 1213264, 0, 0)
]

def keysAtPart35 : Array (Key) := #[
  (2, 688336, 0, 0),
  (2, 824021, 0, 0),
  (2, 643765, 0, 0),
  (2, 168789, 0, 0),
  (2, 348853, 0, 0),
  (2, 823989, 0, 0),
  (2, 594613, 0, 0),
  (2, 357050, 0, 0),
  (2, 1811954, 0, 0),
  (2, 905977, 0, 0),
  (2, 2086905, 0, 0),
  (2, 1045241, 0, 0),
  (2, 1795386, 0, 0),
  (2, 1762642, 0, 0),
  (2, 365237, 0, 0),
  (2, 1926330, 0, 0),
  (2, 1226066, 0, 0),
  (2, 365269, 0, 0),
  (2, 2065396, 0, 0),
  (2, 1488218, 0, 0)
]

def keysAtPart36 : Array (Key) := #[
  (2, 2065360, 0, 0),
  (2, 2094074, 0, 0),
  (2, 37429, 0, 0),
  (2, 2095090, 0, 0),
  (2, 909566, 0, 0),
  (2, 2081788, 0, 0),
  (2, 1832306, 0, 0),
  (2, 365109, 0, 0),
  (2, 123962, 0, 0),
  (2, 299733, 0, 0),
  (2, 118845, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 360 then (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))))) else (if i < 260 then (if i < 220 then (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0)) else (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0))) else (if i < 300 then (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)) else (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else keysAtPart17[i-340]?.getD (3,0,0,0)))))) else (if i < 540 then (if i < 440 then (if i < 400 then (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0)) else (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else keysAtPart21[i-420]?.getD (3,0,0,0))) else (if i < 480 then (if i < 460 then keysAtPart22[i-440]?.getD (3,0,0,0) else keysAtPart23[i-460]?.getD (3,0,0,0)) else (if i < 500 then keysAtPart24[i-480]?.getD (3,0,0,0) else (if i < 520 then keysAtPart25[i-500]?.getD (3,0,0,0) else keysAtPart26[i-520]?.getD (3,0,0,0))))) else (if i < 640 then (if i < 580 then (if i < 560 then keysAtPart27[i-540]?.getD (3,0,0,0) else keysAtPart28[i-560]?.getD (3,0,0,0)) else (if i < 600 then keysAtPart29[i-580]?.getD (3,0,0,0) else (if i < 620 then keysAtPart30[i-600]?.getD (3,0,0,0) else keysAtPart31[i-620]?.getD (3,0,0,0)))) else (if i < 680 then (if i < 660 then keysAtPart32[i-640]?.getD (3,0,0,0) else keysAtPart33[i-660]?.getD (3,0,0,0)) else (if i < 700 then keysAtPart34[i-680]?.getD (3,0,0,0) else (if i < 720 then keysAtPart35[i-700]?.getD (3,0,0,0) else keysAtPart36[i-720]?.getD (3,0,0,0)))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(245, 383), (246, 387), (247, 391), (248, 395), (249, 403), (250, 409), (251, 413), (252, 419), (689, 0)],
  [(108, 127), (123, 131), (131, 137), (142, 141), (151, 145), (158, 151), (163, 159), (164, 163), (704, 0)],
  [(732, 157), (704, 162), (702, 164), (168, 0)],
  [(732, 157), (118, 129), (138, 139), (148, 143), (156, 147), (162, 153), (165, 161), (166, 165), (167, 167), (713, 0)],
  [(732, 157), (113, 129), (119, 139), (120, 143), (121, 147), (122, 153), (124, 161), (125, 165), (126, 167), (713, 0)],
  [(112, 127), (126, 131), (134, 137), (145, 141), (154, 145), (161, 151), (167, 159), (733, 0)],
  [(472, 589), (484, 593), (485, 603), (486, 607), (487, 613), (488, 621), (489, 627), (706, 0)],
  [(737, 591), (502, 601), (511, 605), (520, 609), (523, 615), (524, 619), (526, 623), (529, 629), (708, 0)],
  [(476, 589), (493, 593), (504, 603), (512, 607), (520, 613), (521, 621), (522, 627), (706, 0)],
  [(732, 157), (736, 167), (116, 129), (136, 139), (146, 143), (149, 147), (150, 153), (152, 161), (713, 0)],
  [(103, 127), (119, 131), (127, 137), (135, 141), (136, 145), (137, 151), (138, 159), (733, 0)],
  [(732, 157), (736, 167), (741, 139), (733, 126), (102, 129), (105, 143), (106, 147), (107, 153), (109, 161), (110, 163), (111, 165), (723, 0)],
  [(737, 591), (739, 609), (501, 601), (510, 605), (514, 615), (515, 619), (517, 623), (519, 629), (708, 0)],
  [(477, 589), (495, 593), (506, 603), (514, 607), (523, 613), (530, 621), (531, 627), (706, 0)],
  [(732, 157), (736, 167), (741, 139), (733, 140), (115, 129), (139, 143), (140, 147), (141, 153), (143, 161), (144, 165), (726, 0)],
  [(732, 157), (736, 167), (741, 139), (117, 129), (147, 143), (155, 147), (157, 153), (159, 161), (160, 165), (713, 0)],
  [(737, 591), (739, 609), (744, 615), (490, 601), (492, 605), (496, 619), (498, 623), (500, 629), (708, 0)],
  [(737, 591), (739, 609), (744, 615), (747, 593), (706, 588), (473, 601), (475, 605), (478, 619), (480, 623), (483, 629), (708, 0)],
  [(438, 547), (451, 557), (454, 561), (456, 565), (460, 569), (464, 575), (465, 579), (466, 583), (467, 585), (716, 0)],
  [(749, 571), (738, 613), (743, 607), (748, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(750, 626), (482, 589), (499, 593), (518, 607), (528, 613), (533, 619), (536, 625), (714, 0)],
  [(732, 157), (736, 167), (741, 139), (749, 571), (114, 129), (128, 143), (129, 147), (130, 153), (132, 161), (133, 165), (713, 0)],
  [(742, 140), (745, 126), (104, 0)],
  [(749, 571), (752, 137), (734, 159), (735, 131), (746, 151), (753, 144), (153, 165), (740, 0)],
  [(631, 799), (646, 803), (656, 807), (668, 811), (678, 823), (685, 829), (688, 833), (703, 0)],
  [(549, 673), (568, 677), (584, 681), (597, 691), (610, 697), (618, 703), (621, 709), (729, 0)],
  [(623, 799), (632, 803), (633, 807), (634, 811), (635, 823), (636, 829), (637, 833), (703, 0)],
  [(755, 839), (756, 711), (757, 801), (649, 805), (659, 809), (670, 819), (673, 821), (680, 825), (682, 827), (686, 831), (687, 835), (700, 0)],
  [(628, 799), (643, 803), (655, 807), (664, 811), (675, 823), (681, 829), (682, 833), (703, 0)],
  [(755, 839), (756, 711), (757, 801), (759, 827), (700, 706), (547, 673), (566, 677), (596, 691), (608, 697), (620, 709), (701, 0)],
  [(169, 211), (177, 215), (178, 219), (179, 225), (180, 229), (181, 235), (182, 241), (183, 249), (692, 0)],
  [(692, 248), (717, 246), (244, 0)],
  [(761, 213), (479, 589), (497, 593), (516, 607), (525, 613), (532, 619), (722, 0)],
  [(749, 571), (756, 711), (437, 547), (446, 555), (449, 557), (457, 575), (458, 577), (459, 579), (730, 0)],
  [(259, 383), (278, 387), (291, 391), (303, 395), (310, 403), (311, 409), (312, 413), (313, 419), (689, 0)],
  [(731, 381), (761, 213), (765, 401), (763, 621), (722, 588), (473, 601), (474, 603), (475, 605), (480, 623), (481, 625), (482, 627), (483, 629), (718, 0)],
  [(763, 621), (766, 618), (478, 589), (507, 603), (533, 627), (706, 0)],
  [(731, 381), (765, 401), (473, 601), (475, 605), (480, 623), (481, 625), (483, 629), (718, 0)],
  [(731, 381), (765, 401), (768, 589), (706, 612), (502, 601), (511, 605), (526, 623), (527, 625), (529, 629), (718, 0)],
  [(769, 626), (482, 589), (528, 613), (536, 625), (714, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(171, 211), (185, 215), (199, 219), (208, 225), (217, 229), (218, 235), (219, 241), (762, 0)],
  [(761, 213), (771, 227), (196, 217), (220, 231), (221, 233), (222, 237), (223, 239), (224, 245), (225, 247), (227, 251), (722, 0)],
  [(172, 211), (188, 215), (202, 219), (211, 225), (222, 229), (232, 235), (238, 241), (762, 0)],
  [(761, 213), (771, 227), (773, 237), (198, 217), (229, 231), (231, 233), (239, 239), (240, 245), (241, 247), (243, 251), (722, 0)],
  [(173, 211), (190, 215), (204, 219), (213, 225), (224, 229), (234, 235), (240, 241), (762, 0)],
  [(761, 213), (771, 227), (773, 237), (775, 245), (194, 217), (200, 231), (201, 233), (203, 239), (205, 247), (206, 249), (207, 251), (722, 0)],
  [(176, 211), (193, 215), (207, 219), (216, 225), (227, 229), (237, 235), (243, 241), (762, 0)],
  [(262, 383), (280, 387), (294, 391), (306, 395), (315, 403), (325, 409), (326, 413), (327, 419), (689, 0)],
  [(253, 383), (269, 387), (270, 391), (271, 395), (272, 403), (273, 409), (274, 413), (275, 419), (689, 0)],
  [(771, 227), (773, 237), (775, 245), (777, 251), (778, 407), (779, 385), (197, 217), (228, 231), (230, 233), (233, 239), (235, 247), (236, 249), (767, 0)],
  [(174, 211), (191, 215), (205, 219), (214, 225), (225, 229), (235, 235), (241, 241), (762, 0)],
  [(261, 383), (279, 387), (293, 391), (305, 395), (314, 403), (322, 409), (323, 413), (324, 419), (689, 0)],
  [(778, 407), (779, 385), (782, 405), (494, 593), (505, 603), (513, 607), (524, 619), (525, 621), (770, 0)],
  [(731, 381), (765, 401), (771, 227), (775, 245), (777, 251), (778, 407), (779, 385), (781, 247), (782, 405), (720, 388), (276, 387), (284, 391), (285, 395), (288, 413), (289, 419), (689, 0)],
  [(731, 381), (761, 213), (765, 401), (771, 227), (773, 237), (775, 245), (777, 251), (778, 407), (779, 385), (781, 247), (782, 405), (783, 613), (772, 229), (774, 241), (776, 219), (780, 235), (784, 382), (255, 389), (258, 395), (265, 413), (268, 419), (691, 214), (184, 217), (186, 231), (187, 233), (189, 239), (722, 0)],
  [(781, 247), (175, 211), (192, 215), (206, 219), (215, 225), (226, 229), (236, 235), (242, 241), (717, 0)],
  [(731, 381), (765, 401), (782, 405), (432, 555), (433, 557), (434, 559), (435, 561), (436, 563), (437, 565), (439, 575), (440, 577), (441, 579), (442, 581), (443, 583), (444, 585), (445, 587), (725, 0)],
  [(756, 711), (540, 673), (559, 677), (575, 681), (586, 691), (587, 697), (588, 703), (589, 709), (701, 0)],
  [(788, 689), (554, 675), (592, 691), (599, 693), (602, 695), (605, 699), (608, 707), (609, 709), (611, 713), (764, 0)],
  [(756, 711), (544, 673), (563, 677), (580, 681), (593, 691), (605, 697), (612, 703), (613, 709), (701, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(788, 689), (790, 699), (537, 675), (541, 691), (542, 693), (543, 695), (547, 707), (548, 709), (550, 713), (764, 0)],
  [(756, 711), (550, 673), (569, 677), (585, 681), (598, 691), (611, 697), (619, 703), (622, 709), (701, 0)],
  [(788, 689), (790, 699), (792, 713), (551, 675), (560, 691), (561, 693), (562, 695), (566, 707), (567, 709), (764, 0)],
  [(756, 711), (543, 673), (562, 677), (578, 681), (591, 691), (602, 697), (603, 703), (604, 709), (701, 0)],
  [(788, 689), (790, 699), (792, 713), (794, 695), (555, 675), (595, 691), (600, 693), (616, 707), (617, 709), (764, 0)],
  [(749, 571), (756, 711), (788, 689), (790, 699), (792, 713), (794, 695), (437, 547), (446, 555), (449, 557), (457, 575), (458, 577), (459, 579), (789, 697), (791, 673), (793, 677), (795, 703), (701, 680), (552, 675), (577, 693), (582, 707), (730, 0)],
  [(749, 571), (756, 711), (788, 689), (790, 699), (792, 713), (794, 695), (447, 555), (450, 557), (462, 577), (730, 0)],
  [(731, 381), (765, 401), (771, 227), (775, 245), (777, 251), (778, 407), (779, 385), (781, 247), (782, 405), (786, 249), (783, 613), (785, 408), (774, 241), (776, 219), (263, 383), (287, 389), (720, 0)],
  [(761, 213), (771, 227), (773, 237), (775, 245), (777, 251), (195, 217), (209, 231), (210, 233), (212, 239), (705, 0)],
  [(749, 571), (756, 711), (788, 689), (790, 699), (792, 713), (794, 695), (448, 555), (453, 557), (470, 577), (730, 0)],
  [(786, 249), (170, 211), (184, 215), (194, 219), (195, 225), (196, 229), (197, 235), (198, 241), (692, 0)],
  [(761, 213), (771, 227), (773, 237), (775, 245), (777, 251), (801, 217), (186, 231), (187, 233), (189, 239), (705, 0)],
  [(731, 381), (761, 213), (765, 401), (771, 227), (773, 237), (775, 245), (777, 251), (778, 407), (779, 385), (781, 247), (782, 405), (786, 249), (801, 217), (776, 219), (772, 229), (774, 241), (798, 402), (286, 389), (304, 395), (318, 413), (321, 419), (691, 234), (228, 231), (230, 233), (233, 239), (722, 0)],
  [(756, 711), (545, 673), (564, 677), (581, 681), (594, 691), (606, 697), (614, 703), (615, 709), (701, 0)],
  [(756, 711), (538, 673), (557, 677), (570, 681), (571, 691), (572, 697), (573, 703), (574, 709), (701, 0)],
  [(756, 711), (537, 673), (551, 677), (552, 681), (553, 691), (554, 697), (555, 703), (556, 709), (701, 0)],
  [(806, 675), (796, 565), (751, 568), (463, 579), (797, 0)],
  [(796, 565), (807, 574), (452, 557), (455, 561), (461, 569), (468, 579), (754, 0)],
  [(806, 675), (808, 582), (469, 575), (471, 579), (800, 0)],
  [(627, 799), (642, 803), (654, 807), (663, 811), (674, 823), (679, 829), (680, 833), (703, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(8, 87), (22, 97), (23, 101), (24, 105), (25, 109), (26, 111), (27, 115), (28, 119), (29, 121), (30, 125), (719, 0)],
  [(731, 381), (765, 401), (782, 405), (811, 95), (697, 402), (707, 416), (320, 0)],
  [(756, 711), (788, 689), (790, 699), (792, 713), (794, 695), (804, 701), (805, 679), (806, 675), (809, 602), (474, 589), (491, 593), (503, 607), (507, 619), (509, 625), (727, 0)],
  [(756, 711), (542, 673), (561, 677), (577, 681), (590, 691), (599, 697), (600, 703), (601, 709), (701, 0)],
  [(479, 589), (497, 593), (508, 603), (516, 607), (525, 613), (532, 619), (534, 625), (535, 627), (799, 225), (802, 215), (803, 0)],
  [(345, 511), (362, 515), (381, 519), (397, 523), (411, 527), (415, 531), (419, 533), (426, 537), (430, 541), (693, 0)],
  [(354, 513), (372, 517), (388, 521), (403, 525), (422, 535), (427, 539), (429, 543), (430, 545), (690, 0)],
  [(817, 541), (344, 511), (361, 515), (380, 519), (396, 523), (410, 527), (414, 531), (418, 533), (425, 537), (693, 0)],
  [(346, 513), (356, 517), (357, 521), (358, 525), (359, 535), (360, 539), (361, 543), (362, 545), (690, 0)],
  [(19, 87), (38, 97), (55, 101), (69, 105), (82, 111), (87, 113), (91, 115), (96, 119), (99, 123), (100, 125), (696, 0)],
  [(50, 101), (63, 105), (77, 125), (696, 0)],
  [(817, 541), (819, 515), (340, 511), (376, 519), (390, 523), (398, 527), (399, 531), (400, 533), (402, 537), (693, 0)],
  [(731, 381), (765, 401), (782, 405), (811, 95), (817, 541), (819, 515), (820, 121), (698, 382), (254, 387), (256, 391), (263, 409), (267, 417), (816, 545), (822, 525), (711, 520), (338, 511), (374, 519), (382, 523), (384, 531), (385, 533), (387, 537), (693, 0)],
  [(817, 541), (819, 515), (7, 85), (47, 99), (62, 103), (95, 117), (823, 526), (341, 511), (350, 513), (367, 517), (377, 519), (383, 521), (398, 525), (405, 531), (406, 533), (407, 535), (408, 537), (409, 539), (411, 545), (694, 0)],
  [(817, 541), (819, 515), (341, 511), (350, 513), (367, 517), (377, 519), (383, 521), (398, 525), (405, 531), (406, 533), (407, 535), (408, 537), (409, 539), (411, 545), (694, 0)],
  [(12, 87), (48, 101), (57, 105), (696, 0)],
  [(17, 87), (54, 101), (67, 105), (696, 0)],
  [(825, 527), (2, 85), (41, 99), (48, 103), (54, 117), (823, 0)],
  [(0, 87), (3, 105), (696, 0)],
  [(825, 527), (824, 125), (828, 101), (826, 103), (827, 117), (829, 85), (823, 98), (10, 87), (42, 105), (696, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(10, 87), (41, 101), (42, 105), (47, 125), (696, 0)],
  [(14, 87), (821, 0)],
  [(811, 95), (820, 121), (825, 527), (826, 103), (827, 117), (829, 85), (831, 99), (832, 109), (711, 0)],
  [(811, 95), (820, 121), (825, 527), (7, 85), (47, 99), (62, 103), (77, 109), (95, 117), (711, 0)],
  [(811, 95), (820, 121), (825, 527), (831, 99), (832, 109), (834, 125), (826, 103), (827, 117), (833, 100), (711, 84), (2, 0)],
  [(820, 121), (835, 122), (20, 87), (56, 101), (70, 105), (76, 109), (101, 125), (719, 0)],
  [(811, 95), (820, 121), (825, 527), (709, 530), (351, 513), (368, 517), (412, 535), (690, 0)],
  [(810, 825), (625, 799), (639, 803), (647, 805), (657, 809), (660, 819), (661, 821), (662, 823), (665, 831), (667, 835), (760, 0)],
  [(626, 799), (641, 803), (652, 807), (661, 811), (671, 823), (672, 829), (673, 833), (703, 0)],
  [(756, 711), (788, 689), (792, 713), (794, 695), (811, 95), (546, 673), (565, 677), (595, 691), (607, 697), (616, 707), (617, 709), (728, 0)],
  [(756, 711), (788, 689), (792, 713), (794, 695), (811, 95), (840, 703), (728, 706), (701, 680), (582, 0)],
  [(755, 839), (756, 711), (757, 801), (759, 827), (810, 825), (811, 95), (820, 121), (839, 821), (539, 681), (547, 707), (758, 833), (715, 828), (648, 805), (658, 809), (669, 819), (683, 831), (684, 835), (700, 0)],
  [(558, 677), (576, 691), (579, 697), (583, 709), (841, 0)],
  [(810, 825), (839, 821), (629, 799), (644, 803), (648, 805), (658, 809), (669, 819), (676, 823), (683, 831), (684, 835), (760, 0)],
  [(810, 825), (811, 95), (820, 121), (839, 821), (840, 703), (842, 673), (843, 681), (844, 829), (715, 832), (649, 805), (659, 809), (670, 819), (686, 831), (687, 835), (760, 0)],
  [(539, 673), (843, 0)],
  [(755, 839), (817, 541), (819, 515), (839, 821), (837, 538), (343, 511), (353, 513), (371, 517), (379, 519), (413, 531), (417, 533), (421, 535), (424, 537), (724, 0)],
  [(811, 95), (820, 121), (825, 527), (847, 542), (414, 531), (428, 539), (709, 0)],
  [(755, 839), (817, 541), (819, 515), (839, 821), (338, 511), (347, 513), (364, 517), (374, 519), (384, 531), (385, 533), (386, 535), (387, 537), (389, 543), (724, 0)],
  [(755, 839), (817, 541), (819, 515), (839, 821), (345, 511), (355, 513), (373, 517), (381, 519), (415, 531), (419, 533), (423, 535), (426, 537), (431, 543), (724, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(755, 839), (817, 541), (819, 515), (839, 821), (840, 703), (846, 681), (838, 811), (845, 802), (640, 819), (645, 833), (849, 521), (850, 545), (848, 524), (340, 511), (349, 513), (366, 517), (376, 519), (399, 531), (400, 533), (401, 535), (402, 537), (404, 543), (724, 0)],
  [(814, 693), (815, 621), (783, 613), (787, 547), (813, 0)],
  [(820, 121), (260, 383), (292, 391), (304, 395), (316, 409), (318, 413), (321, 419), (812, 0)],
  [(731, 381), (755, 839), (765, 401), (778, 407), (779, 385), (782, 405), (256, 383), (284, 389), (290, 393), (292, 403), (295, 411), (296, 415), (297, 417), (699, 0)],
  [(731, 381), (755, 839), (765, 401), (778, 407), (779, 385), (782, 405), (268, 383), (289, 389), (302, 393), (321, 403), (332, 411), (335, 415), (336, 417), (699, 0)],
  [(257, 383), (277, 387), (290, 391), (298, 395), (299, 403), (300, 409), (301, 413), (302, 419), (689, 0)],
  [(820, 121), (12, 87), (32, 97), (48, 101), (57, 105), (58, 109), (59, 111), (60, 115), (61, 119), (62, 125), (719, 0)],
  [(820, 121), (10, 87), (31, 97), (41, 101), (42, 105), (43, 109), (44, 111), (45, 115), (46, 119), (47, 125), (719, 0)],
  [(95, 125), (827, 0)],
  [(755, 839), (817, 541), (819, 515), (839, 821), (624, 799), (651, 819), (653, 823), (849, 521), (850, 545), (836, 524), (340, 511), (349, 513), (366, 517), (376, 519), (399, 531), (400, 533), (401, 535), (402, 537), (404, 543), (724, 0)],
  [(731, 381), (755, 839), (765, 401), (778, 407), (779, 385), (782, 405), (856, 393), (624, 807), (625, 811), (629, 829), (630, 833), (699, 0)],
  [(755, 839), (817, 541), (819, 515), (839, 821), (669, 819), (676, 823), (849, 521), (850, 545), (836, 524), (340, 511), (349, 513), (366, 517), (376, 519), (399, 531), (400, 533), (401, 535), (402, 537), (404, 543), (724, 0)],
  [(731, 381), (755, 839), (765, 401), (778, 407), (779, 385), (782, 405), (817, 541), (819, 515), (839, 821), (856, 393), (860, 807), (861, 799), (862, 829), (699, 810), (660, 819), (662, 823), (849, 521), (850, 545), (836, 524), (340, 511), (349, 513), (366, 517), (376, 519), (399, 531), (400, 533), (401, 535), (402, 537), (404, 543), (724, 0)],
  [(765, 401), (811, 95), (820, 121), (857, 103), (858, 99), (821, 109), (827, 117), (721, 100), (845, 104), (49, 0)],
  [(384, 521), (399, 525), (415, 545), (836, 0)],
  [(811, 95), (820, 121), (825, 527), (857, 103), (858, 99), (827, 117), (832, 109), (865, 531), (864, 86), (0, 85), (11, 101), (710, 0)],
  [(810, 825), (839, 821), (859, 117), (866, 124), (21, 87), (840, 703), (846, 681), (760, 0)],
  [(645, 803), (649, 805), (659, 809), (666, 811), (670, 819), (686, 831), (687, 835), (867, 104), (13, 87), (71, 125), (864, 0)],
  [(731, 381), (755, 839), (765, 401), (778, 407), (779, 385), (782, 405), (811, 95), (820, 121), (856, 393), (857, 103), (858, 99), (653, 807), (662, 811), (676, 829), (677, 833), (859, 117), (855, 419), (698, 394), (285, 389), (307, 411), (308, 415), (309, 417), (699, 0)],
  [(285, 389), (307, 411), (308, 415), (309, 417), (863, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(731, 381), (765, 401), (782, 405), (811, 95), (820, 121), (857, 103), (858, 99), (870, 395), (859, 117), (698, 418), (289, 389), (332, 411), (335, 415), (336, 417), (863, 0)],
  [(869, 823), (871, 832), (630, 799), (868, 0)],
  [(266, 383), (282, 387), (296, 391), (308, 395), (319, 403), (329, 409), (333, 413), (335, 419), (689, 0)],
  [(873, 415), (265, 383), (288, 389), (318, 403), (331, 411), (334, 417), (861, 0)],
  [(731, 381), (755, 839), (765, 401), (778, 407), (779, 385), (782, 405), (811, 95), (820, 121), (856, 393), (857, 103), (858, 99), (873, 415), (624, 807), (874, 413), (854, 391), (855, 419), (697, 394), (285, 389), (307, 411), (309, 417), (699, 0)],
  [(731, 381), (755, 839), (765, 401), (778, 407), (779, 385), (782, 405), (856, 393), (873, 415), (258, 383), (285, 389), (304, 403), (307, 411), (309, 417), (699, 0)],
  [(731, 381), (755, 839), (765, 401), (778, 407), (779, 385), (782, 405), (811, 95), (820, 121), (856, 393), (857, 103), (858, 99), (873, 415), (6, 85), (18, 87), (68, 105), (75, 109), (94, 117), (98, 125), (840, 703), (846, 681), (853, 403), (838, 811), (844, 829), (875, 799), (851, 822), (653, 807), (854, 391), (855, 419), (876, 395), (697, 412), (288, 389), (331, 411), (334, 417), (699, 0)],
  [(811, 95), (820, 121), (825, 527), (857, 103), (858, 99), (877, 119), (832, 109), (859, 117), (865, 531), (871, 402), (853, 86), (0, 85), (11, 101), (13, 105), (21, 125), (710, 0)],
  [(820, 121), (20, 87), (39, 97), (56, 101), (70, 105), (76, 109), (83, 111), (92, 115), (97, 119), (101, 125), (719, 0)],
  [(820, 121), (15, 87), (36, 97), (52, 101), (65, 105), (73, 109), (78, 111), (85, 115), (86, 119), (88, 125), (719, 0)],
  [(857, 103), (858, 99), (879, 123), (880, 113), (859, 117), (853, 403), (872, 382), (258, 395), (265, 413), (268, 419), (830, 0)],
  [(817, 541), (819, 515), (339, 511), (348, 513), (365, 517), (375, 519), (382, 521), (390, 525), (391, 531), (392, 533), (393, 535), (394, 537), (395, 539), (397, 545), (694, 0)],
  [(817, 541), (819, 515), (825, 527), (882, 523), (343, 511), (379, 519), (413, 531), (417, 533), (424, 537), (693, 0)],
  [(817, 541), (819, 515), (825, 527), (882, 523), (338, 511), (374, 519), (384, 531), (385, 533), (387, 537), (693, 0)],
  [(811, 95), (820, 121), (825, 527), (857, 103), (858, 99), (879, 123), (880, 113), (881, 118), (709, 84), (6, 0)],
  [(352, 513), (369, 517), (385, 521), (400, 525), (416, 535), (417, 539), (418, 543), (419, 545), (690, 0)],
  [(817, 541), (819, 515), (825, 527), (882, 523), (886, 533), (342, 511), (378, 519), (420, 537), (693, 0)],
  [(731, 381), (765, 401), (782, 405), (811, 95), (817, 541), (819, 515), (820, 121), (825, 527), (857, 103), (858, 99), (879, 123), (880, 113), (882, 523), (886, 533), (697, 382), (254, 387), (263, 409), (267, 417), (887, 535), (695, 516), (337, 511), (363, 519), (370, 537), (693, 0)],
  [(858, 99), (879, 123), (880, 113), (624, 799), (638, 803), (650, 811), (653, 823), (845, 0)],
  [(731, 381), (755, 839), (765, 401), (778, 407), (779, 385), (782, 405), (856, 393), (858, 99), (873, 415), (879, 123), (880, 113), (256, 383), (284, 389), (292, 403), (295, 411), (297, 417), (889, 807), (840, 703), (846, 681), (861, 799), (838, 811), (844, 829), (699, 832), (645, 803), (677, 823), (845, 0)]
]

def hintsAtPart8 : Array (List (ℕ × ℕ)) := #[
  [(858, 99), (879, 123), (880, 113), (630, 799), (645, 803), (666, 811), (677, 823), (845, 0)],
  [(731, 381), (755, 839), (765, 401), (778, 407), (779, 385), (782, 405), (856, 393), (873, 415), (880, 113), (885, 96), (1, 85), (33, 105), (40, 125), (840, 703), (846, 681), (889, 807), (890, 391), (891, 833), (838, 811), (844, 829), (855, 419), (876, 395), (888, 412), (265, 383), (288, 389), (331, 411), (334, 417), (699, 0)],
  [(879, 123), (880, 113), (37, 97), (80, 111), (89, 115), (94, 119), (859, 0)],
  [(857, 103), (858, 99), (879, 123), (880, 113), (893, 117), (254, 387), (256, 391), (258, 395), (260, 403), (263, 409), (265, 413), (267, 417), (268, 419), (816, 545), (818, 543), (822, 525), (883, 539), (884, 521), (835, 118), (6, 85), (75, 109), (837, 0)],
  [(858, 99), (879, 123), (880, 113), (893, 117), (894, 383), (878, 832), (630, 799), (645, 803), (666, 811), (677, 823), (868, 118), (18, 87), (68, 105), (98, 125), (845, 0)],
  [(811, 95), (820, 121), (825, 527), (857, 103), (858, 99), (879, 123), (880, 113), (893, 117), (895, 96), (1, 85), (9, 87), (34, 109), (853, 403), (892, 530), (368, 517), (412, 535), (695, 0)],
  [(731, 381), (755, 839), (765, 401), (778, 407), (779, 385), (782, 405), (811, 95), (820, 121), (856, 393), (857, 103), (858, 99), (873, 415), (879, 123), (880, 113), (893, 117), (855, 419), (876, 395), (697, 412), (288, 389), (331, 411), (334, 417), (699, 0)],
  [(857, 103), (858, 99), (879, 123), (880, 113), (893, 117), (895, 96), (9, 87), (33, 105), (34, 109), (40, 125), (840, 703), (846, 681), (853, 403), (889, 807), (890, 391), (891, 833), (838, 811), (844, 829), (855, 419), (876, 395), (897, 382), (254, 387), (263, 409), (265, 413), (267, 417), (816, 545), (822, 525), (883, 539), (884, 521), (896, 0)],
  [(351, 513), (368, 517), (384, 521), (399, 525), (412, 535), (413, 539), (414, 543), (415, 545), (690, 0)],
  [(811, 95), (820, 121), (825, 527), (857, 103), (858, 99), (879, 123), (880, 113), (893, 117), (899, 531), (898, 110), (4, 85), (35, 97), (51, 101), (64, 105), (72, 109), (81, 119), (84, 125), (710, 0)],
  [(811, 95), (817, 541), (819, 515), (820, 121), (825, 527), (857, 103), (858, 99), (879, 123), (880, 113), (882, 523), (886, 533), (893, 117), (899, 531), (900, 114), (254, 387), (256, 391), (263, 409), (265, 413), (267, 417), (5, 85), (74, 109), (79, 111), (887, 535), (695, 516), (337, 511), (363, 519), (370, 537), (693, 0)],
  [(731, 381), (755, 839), (765, 401), (778, 407), (779, 385), (782, 405), (811, 95), (820, 121), (839, 821), (856, 393), (858, 99), (873, 415), (879, 123), (880, 113), (893, 117), (900, 114), (699, 806), (861, 799), (16, 87), (66, 105), (79, 111), (93, 125), (638, 803), (653, 823), (715, 0)],
  [(794, 695), (810, 825), (811, 95), (839, 821), (858, 99), (879, 123), (880, 113), (893, 117), (900, 114), (630, 799), (645, 803), (649, 805), (659, 809), (666, 811), (670, 819), (677, 823), (686, 831), (687, 835), (16, 87), (53, 101), (66, 105), (79, 111), (90, 119), (93, 125), (760, 680), (842, 673), (558, 677), (576, 691), (579, 697), (583, 709), (712, 0)],
  [(263, 383), (287, 389), (316, 403), (328, 411), (330, 417), (902, 0)],
  [(794, 695), (811, 95), (879, 123), (880, 113), (893, 117), (900, 114), (844, 680), (16, 87), (53, 101), (66, 105), (79, 111), (90, 119), (93, 125), (539, 673), (558, 677), (576, 691), (579, 697), (583, 709), (712, 0)],
  [(267, 383), (283, 387), (297, 391), (309, 395), (320, 403), (330, 409), (334, 413), (336, 419), (689, 0)],
  [(595, 691), (616, 707), (617, 709), (852, 0)],
  [(794, 695), (811, 95), (879, 123), (880, 113), (893, 117), (900, 114), (852, 706), (907, 703), (16, 87), (53, 101), (66, 105), (79, 111), (90, 119), (93, 125), (547, 673), (566, 677), (608, 697), (712, 0)],
  [(906, 417), (265, 383), (288, 389), (318, 403), (331, 411), (907, 703), (903, 833), (905, 829), (902, 0)],
  [(264, 383), (281, 387), (295, 391), (307, 395), (317, 403), (328, 409), (331, 413), (332, 419), (689, 0)]
]

def hintsAtPart9 : Array (List (ℕ × ℕ)) := #[
  [(255, 383), (276, 387), (284, 391), (285, 395), (286, 403), (287, 409), (288, 413), (289, 419), (689, 0)],
  [(576, 691), (583, 709), (908, 0)],
  [(906, 417), (910, 411), (911, 389), (907, 703), (912, 681), (903, 833), (905, 829), (838, 811), (902, 382), (904, 409), (909, 413), (254, 387), (256, 391), (258, 395), (268, 419), (816, 545), (822, 525), (883, 539), (884, 521), (901, 0)],
  [(765, 401), (811, 95), (820, 121), (857, 103), (858, 99), (880, 113), (893, 117), (900, 114), (906, 417), (913, 402), (16, 87), (74, 109), (79, 111), (260, 383), (292, 391), (304, 395), (316, 409), (318, 413), (321, 419), (707, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 831 then (if i < 771 then (if i < 751 then hintsAtPart0[i-731]?.getD [] else hintsAtPart1[i-751]?.getD []) else (if i < 791 then hintsAtPart2[i-771]?.getD [] else (if i < 811 then hintsAtPart3[i-791]?.getD [] else hintsAtPart4[i-811]?.getD []))) else (if i < 871 then (if i < 851 then hintsAtPart5[i-831]?.getD [] else hintsAtPart6[i-851]?.getD []) else (if i < 891 then hintsAtPart7[i-871]?.getD [] else (if i < 911 then hintsAtPart8[i-891]?.getD [] else hintsAtPart9[i-911]?.getD []))))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (731+i)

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
theorem allSeedsChunk720 : (List.range' 720 11).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 731) : testSeed i = true := by
  have partition : List.range 731 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 16) ++ (List.range' 576 16) ++ (List.range' 592 16) ++ (List.range' 608 16) ++ (List.range' 624 16) ++ (List.range' 640 16) ++ (List.range' 656 16) ++ (List.range' 672 16) ++ (List.range' 688 16) ++ (List.range' 704 16) ++ (List.range' 720 11) := by decide +kernel
  have all : (List.range 731).all testSeed = true := by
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
theorem allRupChunk132 : (List.range' 132 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk144 : (List.range' 144 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk156 : (List.range' 156 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk168 : (List.range' 168 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk180 : (List.range' 180 4).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 184) : testRup i = true := by
  have partition : List.range 184 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 12) ++ (List.range' 144 12) ++ (List.range' 156 12) ++ (List.range' 168 12) ++ (List.range' 180 4) := by decide +kernel
  have all : (List.range 184).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132, allRupChunk144, allRupChunk156, allRupChunk168, allRupChunk180]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 731 914 allSeeds
  · intro j lo hi
    have check := allRup (j-731) (by omega)
    have e : 731+(j-731) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30684_aux

theorem PEqualNP.Outside.L_lib_30684 :
    let N : List (List ℕ) := [[11, 12], [2, 13], [3, 4], [4, 14], [5, 15], [6, 16], [7, 17], [18, 19], [9, 20], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9, 19], [8, 9], [9, 10]]
    ∀ M : List (List ℕ), M.length = 21 →
      (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 11 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30684_aux.verified M hM
