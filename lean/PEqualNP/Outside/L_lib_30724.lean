import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30724_aux
def base : List (List ℕ) := [[1, 3], [2, 7], [0, 8], [1, 4], [2, 5], [1, 6], [1, 2], [0, 2], [0, 9], [1, 10], [0, 11], [1, 12], [0, 13], [1, 14], [0, 15], [1, 16], [0, 1]]
def n : ℕ := 17
def s : ℕ := 4
def t : ℕ := 16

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
  [5, 15],
  [5, 23],
  [9, 15],
  [9, 27],
  [9, 29],
  [9, 31],
  [9, 33],
  [11, 15],
  [11, 27],
  [11, 29],
  [11, 31],
  [11, 33],
  [13, 15],
  [13, 23],
  [15, 17],
  [15, 19],
  [15, 21],
  [15, 23],
  [15, 25],
  [15, 27]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [17, 23],
  [19, 23],
  [71, 75],
  [71, 77],
  [71, 79],
  [71, 81],
  [75, 83],
  [75, 87],
  [75, 89],
  [75, 91],
  [75, 93],
  [75, 95],
  [75, 97],
  [75, 99],
  [75, 101],
  [77, 83],
  [77, 87],
  [77, 89],
  [77, 91],
  [77, 93]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [77, 95],
  [77, 97],
  [77, 99],
  [77, 101],
  [79, 83],
  [79, 87],
  [79, 89],
  [79, 91],
  [79, 93],
  [79, 95],
  [79, 97],
  [79, 99],
  [79, 101],
  [81, 83],
  [81, 87],
  [81, 89],
  [81, 91],
  [81, 93],
  [81, 95],
  [81, 97]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [81, 99],
  [81, 101],
  [83, 87],
  [83, 89],
  [107, 113],
  [107, 117],
  [107, 123],
  [107, 125],
  [107, 127],
  [107, 129],
  [113, 117],
  [113, 119],
  [113, 121],
  [113, 123],
  [113, 125],
  [113, 127],
  [113, 129],
  [113, 131],
  [113, 133],
  [115, 117]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [115, 123],
  [115, 125],
  [115, 127],
  [115, 129],
  [117, 119],
  [117, 121],
  [119, 125],
  [119, 127],
  [119, 129],
  [121, 125],
  [121, 127],
  [121, 129],
  [205, 223],
  [211, 223],
  [213, 223],
  [213, 235],
  [213, 237],
  [219, 221],
  [219, 223],
  [219, 231]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [219, 233],
  [219, 235],
  [219, 237],
  [221, 223],
  [221, 225],
  [221, 227],
  [221, 229],
  [221, 231],
  [221, 233],
  [221, 235],
  [221, 237],
  [223, 225],
  [223, 227],
  [223, 229],
  [223, 231],
  [223, 233],
  [223, 235],
  [223, 237],
  [225, 235],
  [225, 237]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [227, 235],
  [227, 237],
  [241, 247],
  [245, 247],
  [245, 249],
  [245, 251],
  [245, 255],
  [245, 257],
  [245, 259],
  [245, 261],
  [245, 263],
  [245, 265],
  [245, 267],
  [245, 269],
  [245, 271],
  [247, 251],
  [247, 255],
  [247, 257],
  [247, 259],
  [247, 267]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [247, 269],
  [247, 271],
  [251, 255],
  [255, 259],
  [255, 261],
  [255, 263],
  [255, 271],
  [275, 279],
  [275, 281],
  [275, 283],
  [275, 285],
  [279, 281],
  [279, 283],
  [279, 285],
  [279, 287],
  [279, 293],
  [279, 295],
  [279, 297],
  [279, 299],
  [279, 301]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [279, 303],
  [279, 305],
  [281, 287],
  [281, 293],
  [281, 295],
  [281, 297],
  [281, 299],
  [281, 301],
  [281, 303],
  [281, 305],
  [283, 287],
  [283, 293],
  [283, 295],
  [283, 297],
  [283, 299],
  [283, 301],
  [283, 303],
  [283, 305],
  [285, 287],
  [285, 293]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [285, 295],
  [285, 297],
  [285, 299],
  [285, 301],
  [285, 303],
  [285, 305],
  [287, 293],
  [293, 295],
  [293, 297],
  [293, 299],
  [293, 301],
  [293, 303],
  [293, 305],
  [307, 311],
  [307, 323],
  [311, 313],
  [311, 321],
  [311, 329],
  [311, 331],
  [311, 333]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [311, 335],
  [311, 337],
  [311, 339],
  [313, 323],
  [315, 329],
  [315, 331],
  [315, 333],
  [315, 335],
  [315, 337],
  [315, 339],
  [321, 323],
  [321, 329],
  [321, 331],
  [321, 333],
  [321, 335],
  [321, 337],
  [321, 339],
  [323, 329],
  [323, 331],
  [323, 333]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [323, 335],
  [323, 337],
  [323, 339],
  [329, 331],
  [329, 333],
  [329, 335],
  [329, 337],
  [329, 339],
  [343, 347],
  [343, 349],
  [343, 351],
  [343, 353],
  [343, 359],
  [343, 365],
  [347, 355],
  [347, 365],
  [347, 367],
  [347, 369],
  [347, 371],
  [347, 373]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [349, 355],
  [349, 365],
  [349, 367],
  [349, 369],
  [349, 371],
  [349, 373],
  [351, 355],
  [351, 365],
  [351, 367],
  [351, 369],
  [351, 371],
  [351, 373],
  [353, 355],
  [353, 365],
  [353, 367],
  [353, 369],
  [353, 371],
  [353, 373],
  [355, 359],
  [355, 365]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [359, 365],
  [359, 367],
  [359, 369],
  [359, 371],
  [359, 373],
  [365, 367],
  [365, 369],
  [365, 371],
  [365, 373],
  [375, 379],
  [375, 391],
  [375, 395],
  [379, 381],
  [379, 389],
  [379, 401],
  [379, 403],
  [379, 405],
  [379, 407],
  [381, 391],
  [381, 395]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [383, 389],
  [383, 401],
  [383, 403],
  [383, 405],
  [383, 407],
  [389, 391],
  [389, 395],
  [389, 401],
  [391, 401],
  [391, 403],
  [391, 405],
  [391, 407],
  [395, 401],
  [395, 403],
  [395, 405],
  [395, 407],
  [401, 403],
  [401, 405],
  [401, 407],
  [411, 415]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [411, 417],
  [411, 419],
  [411, 421],
  [411, 427],
  [411, 431],
  [411, 437],
  [415, 423],
  [415, 437],
  [415, 439],
  [415, 441],
  [417, 423],
  [417, 437],
  [417, 439],
  [417, 441],
  [419, 423],
  [419, 437],
  [419, 439],
  [419, 441],
  [421, 423],
  [421, 437]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [421, 439],
  [421, 441],
  [423, 427],
  [423, 431],
  [423, 437],
  [427, 437],
  [427, 439],
  [427, 441],
  [431, 437],
  [431, 439],
  [431, 441],
  [437, 439],
  [437, 441],
  [443, 447],
  [443, 459],
  [443, 463],
  [443, 467],
  [447, 457],
  [447, 473],
  [447, 475]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [449, 463],
  [451, 457],
  [451, 475],
  [453, 463],
  [455, 463],
  [457, 459],
  [457, 463],
  [457, 467],
  [457, 473],
  [459, 473],
  [459, 475],
  [463, 473],
  [463, 475],
  [467, 473],
  [467, 475],
  [473, 475],
  [479, 483],
  [479, 485],
  [479, 487],
  [479, 489]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [479, 495],
  [479, 499],
  [479, 503],
  [481, 491],
  [483, 487],
  [483, 491],
  [483, 503],
  [483, 509],
  [485, 509],
  [487, 491],
  [487, 509],
  [489, 509],
  [491, 503],
  [495, 509],
  [499, 509],
  [503, 509],
  [511, 515],
  [511, 525],
  [511, 527],
  [511, 531]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [511, 535],
  [511, 539],
  [515, 517],
  [515, 525],
  [517, 521],
  [517, 523],
  [517, 525],
  [517, 527],
  [517, 531],
  [525, 527],
  [106, 112, 114, 118, 120, 122, 124],
  [220, 222, 230, 232, 234, 236],
  [74, 76, 78, 80, 86, 88, 90, 92, 218, 230, 232, 234, 236],
  [70, 82, 86, 88, 90, 92, 94, 96, 98, 100],
  [74, 76, 78, 80, 82, 222, 224, 226, 228, 230, 232, 234, 236],
  [4, 8, 10, 12, 16, 18, 20, 22, 24, 26],
  [4, 8, 10, 12, 14, 16, 18],
  [244, 246, 254],
  [244, 246, 250, 258, 260, 262],
  [14, 26, 28, 30, 32, 246, 248, 250, 254, 256, 258, 260, 262]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [112, 114, 116, 118, 120, 122, 124, 126, 128, 244, 266, 268, 270],
  [106, 112, 114, 118, 120],
  [220, 222, 234, 236],
  [8, 10, 14, 22, 250, 254, 256, 258, 262, 264, 266, 268, 270],
  [220, 224, 226, 228, 230, 232, 234, 236, 278, 280, 282, 284, 286, 310, 322, 328, 330, 332, 334, 336, 338],
  [112, 116, 124, 126, 128, 244, 250, 254, 256, 258, 266, 268, 270],
  [510, 516, 524],
  [106, 118, 120, 122, 124, 212, 220, 222, 224, 226],
  [204, 210, 220, 236, 240, 244, 254, 270, 510, 514, 516, 526],
  [510, 520, 522, 524],
  [106, 118, 122, 124, 212, 220, 224, 226, 278, 282, 284, 286, 296, 298, 300, 302, 304, 310, 314, 322, 328],
  [274, 278, 286, 292, 294, 296, 298, 300, 302, 304],
  [218, 220, 224, 230, 232, 234, 236, 278, 280, 282, 284, 294, 296, 310, 320, 322, 332, 334, 336, 338, 346, 348, 350, 352, 358, 364],
  [342, 354, 364, 366, 368, 370, 372],
  [306, 312, 320, 328, 330, 332, 334, 336, 338],
  [218, 220, 226, 228, 230, 232, 234, 236, 278, 280, 282, 284, 292],
  [274, 286, 292, 294, 296, 298, 300, 302, 304],
  [74, 76, 78, 80, 86, 88, 218, 226, 228, 230, 232, 234, 236],
  [218, 220, 224, 228, 230, 232, 234, 236, 278, 280, 282, 284, 294, 310, 320, 322, 330, 332, 334, 336, 338, 346, 348, 350, 352, 358, 378, 388, 390, 394, 400, 402, 404, 406],
  [374, 380, 388, 400, 402, 404, 406]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [106, 118, 122, 126, 128, 212, 220, 224, 228, 230, 278, 282, 284, 286, 294, 300, 302, 304, 310, 314, 322, 330, 332, 346, 350, 352, 354, 358, 368, 370, 372, 378, 382, 390, 394, 400],
  [218, 220, 224, 228, 232, 234, 236, 278, 280, 282, 284, 294, 298, 310, 320, 322, 330, 334, 336, 338, 346, 348, 350, 352, 358, 366, 378, 388, 390, 394, 402, 404, 406, 414, 416, 418, 420, 426, 430, 446, 456, 458, 462, 466, 472, 474],
  [478, 482, 490, 508],
  [478, 490, 508],
  [204, 210, 234, 236, 240, 244, 268, 270, 478, 480, 482, 508],
  [218, 220, 224, 228, 232, 236, 278, 280, 282, 284, 294, 298, 302, 310, 320, 322, 330, 334, 338, 346, 348, 350, 352, 358, 366, 370, 378, 388, 390, 394, 402, 406, 414, 416, 418, 420, 426, 430, 438, 446, 456, 458, 462, 466, 474, 482, 484, 486, 488, 494, 498, 502, 514, 524, 526, 530, 534, 538],
  [218, 220, 224, 228, 234, 236, 278, 280, 282, 284, 294, 298, 300, 310, 320, 322, 330, 336, 338, 346, 348, 350, 352, 358, 366, 368, 378, 388, 390, 394, 404, 406, 414, 416, 418, 420, 426, 430, 436],
  [442, 448, 452, 454, 456, 472, 474],
  [442, 456, 472, 474],
  [410, 422, 436, 438, 440],
  [106, 118, 122, 126, 130, 132, 212, 220, 224, 228, 232, 234, 278, 282, 284, 286, 294, 298, 304, 310, 314, 322, 330, 334, 336, 346, 350, 352, 354, 358, 366, 372, 378, 382, 390, 394, 402, 404, 414, 418, 420, 422, 426, 430, 440, 446, 450, 458, 462, 466, 472],
  [71, 86, 88, 90, 92, 218, 230, 232, 234, 236],
  [87, 222, 224, 226, 228, 230, 232, 234, 236],
  [78, 80, 74, 76, 218, 226, 228, 230, 232, 234, 236, 222, 224],
  [79],
  [219],
  [77, 88, 86, 230, 232, 234, 236],
  [75],
  [234, 232, 88, 90, 92, 98, 230, 86, 236],
  [8, 12, 10, 16, 18, 20, 22, 24, 250, 254, 256, 258, 262, 264, 266, 268, 270]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [9, 32, 246, 248, 250, 254, 256, 258, 260, 262],
  [9, 246, 248, 250, 254, 256, 258, 260, 262],
  [11, 32, 14, 246, 248, 250, 254, 256, 258, 260, 262],
  [10, 14, 8, 250, 254, 256, 258, 262, 264, 266, 268, 270],
  [14, 246, 248, 250, 254, 256, 258, 260, 262, 264, 266, 268, 270],
  [246, 248, 254, 256, 258, 262, 264, 266, 268, 270, 250, 260],
  [117],
  [115, 244, 124, 112, 250, 254, 256, 258, 266, 268, 270],
  [244, 118, 124, 250, 254, 256, 258, 266, 268, 270, 112, 120, 122],
  [127],
  [245, 270, 256, 258, 266, 268, 254, 250],
  [112, 124, 114, 250, 254, 256, 258, 266, 268, 270],
  [235, 118, 120, 122, 106, 124],
  [222, 220, 120, 122, 106, 124, 118, 224],
  [295, 230, 234, 232, 220, 236, 226, 228],
  [281],
  [283],
  [285],
  [271],
  [122, 118, 254, 124, 120, 244, 222, 224, 220]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [118, 120, 254, 124, 244, 222, 224, 220],
  [119, 244, 254],
  [124, 112, 254, 244],
  [112, 244, 254],
  [244, 254, 222, 224, 220],
  [254, 222, 224, 220],
  [255],
  [222, 220, 234],
  [292, 220, 234],
  [524, 526, 232, 220, 224, 294, 228, 302, 278, 298, 322, 330, 334, 338, 346, 348, 350, 352, 358, 366, 370, 378, 388, 390, 394, 402, 406, 414, 416, 418, 420, 426, 430, 438, 446, 456, 458, 462, 466, 474, 482, 484, 486, 488, 494, 498, 502, 514, 320, 310, 236, 534, 538],
  [526, 310, 220, 514, 322, 330, 334, 338, 346, 348, 350, 352, 358, 366, 370, 378, 388, 390, 394, 402, 406, 414, 416, 418, 420, 426, 430, 438, 446, 456, 458, 462, 466, 474, 482, 484, 486, 488, 494, 498, 502, 320, 244, 534, 538],
  [527],
  [395],
  [88, 76, 234, 226, 228, 230, 232, 86, 236],
  [328, 330, 320, 334, 338, 106, 124, 122, 220, 224, 118, 322, 310],
  [503],
  [419],
  [129],
  [245],
  [346, 352, 322, 330, 310, 220, 350, 358, 378, 390, 320, 338, 436, 348, 388, 406, 414, 416, 420, 426, 430, 334]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [347],
  [329, 310, 220, 334, 322, 338, 358, 348, 320, 352, 350, 364],
  [321, 220],
  [328, 322, 220, 310],
  [322, 310, 220, 358, 348, 352, 350, 364],
  [323],
  [311],
  [76, 228, 230, 232, 226, 236, 222, 224],
  [221],
  [359],
  [343],
  [351],
  [373],
  [349],
  [364],
  [405],
  [400, 378, 390],
  [415],
  [441, 390, 378],
  [421]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [411, 378, 390],
  [427],
  [378, 390, 416, 436, 430],
  [379],
  [400],
  [417],
  [436],
  [463],
  [472, 456, 474],
  [511, 484, 474, 456, 486, 488, 482, 494, 498],
  [515],
  [510],
  [487],
  [508, 478, 482],
  [509, 456, 474],
  [456, 474, 482],
  [457],
  [475],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 260 then (if i < 120 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 80 then rowsAtPart3[i-60]?.getD [] else (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []))) else (if i < 180 then (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])) else (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD [])))) else (if i < 380 then (if i < 320 then (if i < 280 then rowsAtPart13[i-260]?.getD [] else (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD [])) else (if i < 340 then rowsAtPart16[i-320]?.getD [] else (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD []))) else (if i < 440 then (if i < 400 then rowsAtPart19[i-380]?.getD [] else (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD [])) else (if i < 480 then (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []) else (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 7),
  (1, 0, 2, 11),
  (1, 0, 4, 7),
  (1, 0, 4, 13),
  (1, 0, 4, 14),
  (1, 0, 4, 15),
  (1, 0, 4, 16),
  (1, 0, 5, 7),
  (1, 0, 5, 13),
  (1, 0, 5, 14),
  (1, 0, 5, 15),
  (1, 0, 5, 16),
  (1, 0, 6, 7),
  (1, 0, 6, 11),
  (1, 0, 7, 8),
  (1, 0, 7, 9),
  (1, 0, 7, 10),
  (1, 0, 7, 11),
  (1, 0, 7, 12),
  (1, 0, 7, 13)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 8, 11),
  (1, 0, 9, 11),
  (1, 2, 1, 3),
  (1, 2, 1, 4),
  (1, 2, 1, 5),
  (1, 2, 1, 6),
  (1, 2, 3, 7),
  (1, 2, 3, 9),
  (1, 2, 3, 10),
  (1, 2, 3, 11),
  (1, 2, 3, 12),
  (1, 2, 3, 13),
  (1, 2, 3, 14),
  (1, 2, 3, 15),
  (1, 2, 3, 16),
  (1, 2, 4, 7),
  (1, 2, 4, 9),
  (1, 2, 4, 10),
  (1, 2, 4, 11),
  (1, 2, 4, 12)
]

def keysAtPart2 : Array (Key) := #[
  (1, 2, 4, 13),
  (1, 2, 4, 14),
  (1, 2, 4, 15),
  (1, 2, 4, 16),
  (1, 2, 5, 7),
  (1, 2, 5, 9),
  (1, 2, 5, 10),
  (1, 2, 5, 11),
  (1, 2, 5, 12),
  (1, 2, 5, 13),
  (1, 2, 5, 14),
  (1, 2, 5, 15),
  (1, 2, 5, 16),
  (1, 2, 6, 7),
  (1, 2, 6, 9),
  (1, 2, 6, 10),
  (1, 2, 6, 11),
  (1, 2, 6, 12),
  (1, 2, 6, 13),
  (1, 2, 6, 14)
]

def keysAtPart3 : Array (Key) := #[
  (1, 2, 6, 15),
  (1, 2, 6, 16),
  (1, 2, 7, 9),
  (1, 2, 7, 10),
  (1, 3, 2, 5),
  (1, 3, 2, 7),
  (1, 3, 2, 10),
  (1, 3, 2, 11),
  (1, 3, 2, 12),
  (1, 3, 2, 13),
  (1, 3, 5, 7),
  (1, 3, 5, 8),
  (1, 3, 5, 9),
  (1, 3, 5, 10),
  (1, 3, 5, 11),
  (1, 3, 5, 12),
  (1, 3, 5, 13),
  (1, 3, 5, 14),
  (1, 3, 5, 15),
  (1, 3, 6, 7)
]

def keysAtPart4 : Array (Key) := #[
  (1, 3, 6, 10),
  (1, 3, 6, 11),
  (1, 3, 6, 12),
  (1, 3, 6, 13),
  (1, 3, 7, 8),
  (1, 3, 7, 9),
  (1, 3, 8, 11),
  (1, 3, 8, 12),
  (1, 3, 8, 13),
  (1, 3, 9, 11),
  (1, 3, 9, 12),
  (1, 3, 9, 13),
  (1, 6, 0, 9),
  (1, 6, 3, 9),
  (1, 6, 4, 9),
  (1, 6, 4, 15),
  (1, 6, 4, 16),
  (1, 6, 7, 8),
  (1, 6, 7, 9),
  (1, 6, 7, 13)
]

def keysAtPart5 : Array (Key) := #[
  (1, 6, 7, 14),
  (1, 6, 7, 15),
  (1, 6, 7, 16),
  (1, 6, 8, 9),
  (1, 6, 8, 10),
  (1, 6, 8, 11),
  (1, 6, 8, 12),
  (1, 6, 8, 13),
  (1, 6, 8, 14),
  (1, 6, 8, 15),
  (1, 6, 8, 16),
  (1, 6, 9, 10),
  (1, 6, 9, 11),
  (1, 6, 9, 12),
  (1, 6, 9, 13),
  (1, 6, 9, 14),
  (1, 6, 9, 15),
  (1, 6, 9, 16),
  (1, 6, 10, 15),
  (1, 6, 10, 16)
]

def keysAtPart6 : Array (Key) := #[
  (1, 6, 11, 15),
  (1, 6, 11, 16),
  (1, 7, 1, 4),
  (1, 7, 3, 4),
  (1, 7, 3, 5),
  (1, 7, 3, 6),
  (1, 7, 3, 8),
  (1, 7, 3, 9),
  (1, 7, 3, 10),
  (1, 7, 3, 11),
  (1, 7, 3, 12),
  (1, 7, 3, 13),
  (1, 7, 3, 14),
  (1, 7, 3, 15),
  (1, 7, 3, 16),
  (1, 7, 4, 6),
  (1, 7, 4, 8),
  (1, 7, 4, 9),
  (1, 7, 4, 10),
  (1, 7, 4, 14)
]

def keysAtPart7 : Array (Key) := #[
  (1, 7, 4, 15),
  (1, 7, 4, 16),
  (1, 7, 6, 8),
  (1, 7, 8, 10),
  (1, 7, 8, 11),
  (1, 7, 8, 12),
  (1, 7, 8, 16),
  (1, 8, 1, 3),
  (1, 8, 1, 4),
  (1, 8, 1, 5),
  (1, 8, 1, 6),
  (1, 8, 3, 4),
  (1, 8, 3, 5),
  (1, 8, 3, 6),
  (1, 8, 3, 7),
  (1, 8, 3, 10),
  (1, 8, 3, 11),
  (1, 8, 3, 12),
  (1, 8, 3, 13),
  (1, 8, 3, 14)
]

def keysAtPart8 : Array (Key) := #[
  (1, 8, 3, 15),
  (1, 8, 3, 16),
  (1, 8, 4, 7),
  (1, 8, 4, 10),
  (1, 8, 4, 11),
  (1, 8, 4, 12),
  (1, 8, 4, 13),
  (1, 8, 4, 14),
  (1, 8, 4, 15),
  (1, 8, 4, 16),
  (1, 8, 5, 7),
  (1, 8, 5, 10),
  (1, 8, 5, 11),
  (1, 8, 5, 12),
  (1, 8, 5, 13),
  (1, 8, 5, 14),
  (1, 8, 5, 15),
  (1, 8, 5, 16),
  (1, 8, 6, 7),
  (1, 8, 6, 10)
]

def keysAtPart9 : Array (Key) := #[
  (1, 8, 6, 11),
  (1, 8, 6, 12),
  (1, 8, 6, 13),
  (1, 8, 6, 14),
  (1, 8, 6, 15),
  (1, 8, 6, 16),
  (1, 8, 7, 10),
  (1, 8, 10, 11),
  (1, 8, 10, 12),
  (1, 8, 10, 13),
  (1, 8, 10, 14),
  (1, 8, 10, 15),
  (1, 8, 10, 16),
  (1, 9, 0, 2),
  (1, 9, 0, 8),
  (1, 9, 2, 3),
  (1, 9, 2, 7),
  (1, 9, 2, 11),
  (1, 9, 2, 12),
  (1, 9, 2, 13)
]

def keysAtPart10 : Array (Key) := #[
  (1, 9, 2, 14),
  (1, 9, 2, 15),
  (1, 9, 2, 16),
  (1, 9, 3, 8),
  (1, 9, 4, 11),
  (1, 9, 4, 12),
  (1, 9, 4, 13),
  (1, 9, 4, 14),
  (1, 9, 4, 15),
  (1, 9, 4, 16),
  (1, 9, 7, 8),
  (1, 9, 7, 11),
  (1, 9, 7, 12),
  (1, 9, 7, 13),
  (1, 9, 7, 14),
  (1, 9, 7, 15),
  (1, 9, 7, 16),
  (1, 9, 8, 11),
  (1, 9, 8, 12),
  (1, 9, 8, 13)
]

def keysAtPart11 : Array (Key) := #[
  (1, 9, 8, 14),
  (1, 9, 8, 15),
  (1, 9, 8, 16),
  (1, 9, 11, 12),
  (1, 9, 11, 13),
  (1, 9, 11, 14),
  (1, 9, 11, 15),
  (1, 9, 11, 16),
  (1, 10, 1, 3),
  (1, 10, 1, 4),
  (1, 10, 1, 5),
  (1, 10, 1, 6),
  (1, 10, 1, 9),
  (1, 10, 1, 12),
  (1, 10, 3, 7),
  (1, 10, 3, 12),
  (1, 10, 3, 13),
  (1, 10, 3, 14),
  (1, 10, 3, 15),
  (1, 10, 3, 16)
]

def keysAtPart12 : Array (Key) := #[
  (1, 10, 4, 7),
  (1, 10, 4, 12),
  (1, 10, 4, 13),
  (1, 10, 4, 14),
  (1, 10, 4, 15),
  (1, 10, 4, 16),
  (1, 10, 5, 7),
  (1, 10, 5, 12),
  (1, 10, 5, 13),
  (1, 10, 5, 14),
  (1, 10, 5, 15),
  (1, 10, 5, 16),
  (1, 10, 6, 7),
  (1, 10, 6, 12),
  (1, 10, 6, 13),
  (1, 10, 6, 14),
  (1, 10, 6, 15),
  (1, 10, 6, 16),
  (1, 10, 7, 9),
  (1, 10, 7, 12)
]

def keysAtPart13 : Array (Key) := #[
  (1, 10, 9, 12),
  (1, 10, 9, 13),
  (1, 10, 9, 14),
  (1, 10, 9, 15),
  (1, 10, 9, 16),
  (1, 10, 12, 13),
  (1, 10, 12, 14),
  (1, 10, 12, 15),
  (1, 10, 12, 16),
  (1, 11, 0, 2),
  (1, 11, 0, 8),
  (1, 11, 0, 10),
  (1, 11, 2, 3),
  (1, 11, 2, 7),
  (1, 11, 2, 13),
  (1, 11, 2, 14),
  (1, 11, 2, 15),
  (1, 11, 2, 16),
  (1, 11, 3, 8),
  (1, 11, 3, 10)
]

def keysAtPart14 : Array (Key) := #[
  (1, 11, 4, 7),
  (1, 11, 4, 13),
  (1, 11, 4, 14),
  (1, 11, 4, 15),
  (1, 11, 4, 16),
  (1, 11, 7, 8),
  (1, 11, 7, 10),
  (1, 11, 7, 13),
  (1, 11, 8, 13),
  (1, 11, 8, 14),
  (1, 11, 8, 15),
  (1, 11, 8, 16),
  (1, 11, 10, 13),
  (1, 11, 10, 14),
  (1, 11, 10, 15),
  (1, 11, 10, 16),
  (1, 11, 13, 14),
  (1, 11, 13, 15),
  (1, 11, 13, 16),
  (1, 12, 1, 3)
]

def keysAtPart15 : Array (Key) := #[
  (1, 12, 1, 4),
  (1, 12, 1, 5),
  (1, 12, 1, 6),
  (1, 12, 1, 9),
  (1, 12, 1, 11),
  (1, 12, 1, 14),
  (1, 12, 3, 7),
  (1, 12, 3, 14),
  (1, 12, 3, 15),
  (1, 12, 3, 16),
  (1, 12, 4, 7),
  (1, 12, 4, 14),
  (1, 12, 4, 15),
  (1, 12, 4, 16),
  (1, 12, 5, 7),
  (1, 12, 5, 14),
  (1, 12, 5, 15),
  (1, 12, 5, 16),
  (1, 12, 6, 7),
  (1, 12, 6, 14)
]

def keysAtPart16 : Array (Key) := #[
  (1, 12, 6, 15),
  (1, 12, 6, 16),
  (1, 12, 7, 9),
  (1, 12, 7, 11),
  (1, 12, 7, 14),
  (1, 12, 9, 14),
  (1, 12, 9, 15),
  (1, 12, 9, 16),
  (1, 12, 11, 14),
  (1, 12, 11, 15),
  (1, 12, 11, 16),
  (1, 12, 14, 15),
  (1, 12, 14, 16),
  (1, 13, 0, 2),
  (1, 13, 0, 8),
  (1, 13, 0, 10),
  (1, 13, 0, 12),
  (1, 13, 2, 7),
  (1, 13, 2, 15),
  (1, 13, 2, 16)
]

def keysAtPart17 : Array (Key) := #[
  (1, 13, 3, 10),
  (1, 13, 4, 7),
  (1, 13, 4, 16),
  (1, 13, 5, 10),
  (1, 13, 6, 10),
  (1, 13, 7, 8),
  (1, 13, 7, 10),
  (1, 13, 7, 12),
  (1, 13, 7, 15),
  (1, 13, 8, 15),
  (1, 13, 8, 16),
  (1, 13, 10, 15),
  (1, 13, 10, 16),
  (1, 13, 12, 15),
  (1, 13, 12, 16),
  (1, 13, 15, 16),
  (1, 14, 1, 3),
  (1, 14, 1, 4),
  (1, 14, 1, 5),
  (1, 14, 1, 6)
]

def keysAtPart18 : Array (Key) := #[
  (1, 14, 1, 9),
  (1, 14, 1, 11),
  (1, 14, 1, 13),
  (1, 14, 2, 7),
  (1, 14, 3, 5),
  (1, 14, 3, 7),
  (1, 14, 3, 13),
  (1, 14, 3, 16),
  (1, 14, 4, 16),
  (1, 14, 5, 7),
  (1, 14, 5, 16),
  (1, 14, 6, 16),
  (1, 14, 7, 13),
  (1, 14, 9, 16),
  (1, 14, 11, 16),
  (1, 14, 13, 16),
  (1, 15, 0, 2),
  (1, 15, 0, 7),
  (1, 15, 0, 8),
  (1, 15, 0, 10)
]

def keysAtPart19 : Array (Key) := #[
  (1, 15, 0, 12),
  (1, 15, 0, 14),
  (1, 15, 2, 3),
  (1, 15, 2, 7),
  (1, 15, 3, 5),
  (1, 15, 3, 6),
  (1, 15, 3, 7),
  (1, 15, 3, 8),
  (1, 15, 3, 10),
  (1, 15, 7, 8),
  (2, 3958, 0, 0),
  (2, 7417, 0, 0),
  (2, 8057, 0, 0),
  (2, 124, 0, 0),
  (2, 505, 0, 0),
  (2, 16254, 0, 0),
  (2, 1022, 0, 0),
  (2, 285, 0, 0),
  (2, 7261, 0, 0),
  (2, 8053, 0, 0)
]

def keysAtPart20 : Array (Key) := #[
  (2, 16370, 0, 0),
  (2, 886, 0, 0),
  (2, 31993, 0, 0),
  (2, 2234, 0, 0),
  (2, 761, 0, 0),
  (2, 14514, 0, 0),
  (2, 65396, 0, 0),
  (2, 3862, 0, 0),
  (2, 65264, 0, 0),
  (2, 65308, 0, 0),
  (2, 3350, 0, 0),
  (2, 372, 0, 0),
  (2, 6777, 0, 0),
  (2, 1916, 0, 0),
  (2, 884, 0, 0),
  (2, 1657, 0, 0),
  (2, 380, 0, 0),
  (2, 1913, 0, 0),
  (2, 2681, 0, 0),
  (2, 3956, 0, 0)
]

def keysAtPart21 : Array (Key) := #[
  (2, 13590, 0, 0),
  (2, 10873, 0, 0),
  (2, 32628, 0, 0),
  (2, 32636, 0, 0),
  (2, 32752, 0, 0),
  (2, 43641, 0, 0),
  (2, 27257, 0, 0),
  (2, 16148, 0, 0),
  (2, 16252, 0, 0),
  (2, 8060, 0, 0),
  (2, 54550, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 220 then (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 160 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else keysAtPart7[i-140]?.getD (3,0,0,0))) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0))))) else (if i < 320 then (if i < 260 then (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0)) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else keysAtPart15[i-300]?.getD (3,0,0,0)))) else (if i < 380 then (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else keysAtPart18[i-360]?.getD (3,0,0,0))) else (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else keysAtPart21[i-420]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(22, 75), (23, 77), (24, 79), (25, 81), (392, 0)],
  [(27, 75), (36, 77), (45, 79), (54, 81), (62, 83), (394, 0)],
  [(394, 82), (432, 87), (63, 89), (417, 0)],
  [(24, 71), (44, 83), (45, 87), (46, 89), (47, 91), (48, 93), (49, 95), (50, 97), (51, 99), (52, 101), (393, 0)],
  [(97, 221), (98, 223), (99, 231), (100, 233), (101, 235), (102, 237), (391, 0)],
  [(23, 71), (35, 83), (38, 91), (39, 93), (40, 95), (41, 97), (42, 99), (43, 101), (393, 0)],
  [(22, 71), (26, 83), (27, 87), (28, 89), (29, 91), (30, 93), (31, 95), (32, 97), (33, 99), (34, 101), (393, 0)],
  [(434, 79), (435, 219), (437, 75), (436, 77), (431, 71), (392, 80), (53, 83), (58, 95), (59, 97), (61, 101), (393, 0)],
  [(403, 14), (0, 5), (19, 27), (395, 0)],
  [(2, 15), (3, 27), (4, 29), (5, 31), (399, 0)],
  [(6, 33), (440, 0)],
  [(8, 27), (9, 29), (10, 31), (399, 0)],
  [(403, 22), (1, 5), (13, 13), (20, 17), (21, 19), (396, 0)],
  [(441, 9), (443, 10), (11, 33), (442, 0)],
  [(441, 9), (444, 14), (7, 11), (12, 13), (14, 17), (15, 19), (16, 21), (17, 23), (18, 25), (439, 0)],
  [(65, 107), (70, 113), (79, 115), (84, 119), (85, 121), (401, 0)],
  [(446, 117), (82, 127), (83, 129), (405, 0)],
  [(446, 117), (447, 115), (390, 106), (68, 127), (69, 129), (400, 0)],
  [(68, 107), (75, 113), (82, 115), (87, 119), (90, 121), (401, 0)],
  [(123, 247), (124, 249), (129, 261), (130, 263), (131, 265), (445, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(446, 117), (449, 127), (450, 245), (405, 128), (69, 107), (88, 119), (91, 121), (401, 0)],
  [(95, 213), (109, 221), (116, 223), (118, 225), (120, 227), (407, 0)],
  [(452, 235), (402, 236), (96, 213), (121, 227), (407, 0)],
  [(435, 219), (156, 279), (164, 281), (172, 283), (180, 285), (187, 293), (415, 0)],
  [(148, 275), (151, 279), (162, 287), (163, 293), (164, 295), (165, 297), (166, 299), (167, 301), (168, 303), (169, 305), (411, 0)],
  [(149, 275), (152, 279), (170, 287), (171, 293), (172, 295), (173, 297), (174, 299), (175, 301), (176, 303), (177, 305), (411, 0)],
  [(150, 275), (153, 279), (178, 287), (179, 293), (180, 295), (181, 297), (182, 299), (183, 301), (184, 303), (185, 305), (411, 0)],
  [(134, 245), (141, 247), (146, 255), (397, 0)],
  [(458, 271), (397, 246), (453, 106), (135, 251), (137, 257), (138, 259), (139, 267), (140, 269), (64, 113), (448, 0)],
  [(459, 122), (66, 107), (73, 113), (80, 115), (401, 0)],
  [(446, 117), (449, 127), (458, 271), (71, 113), (86, 125), (88, 129), (397, 246), (135, 251), (137, 257), (138, 259), (139, 267), (140, 269), (405, 0)],
  [(458, 271), (397, 246), (135, 251), (137, 257), (138, 259), (139, 267), (140, 269), (447, 115), (451, 0)],
  [(461, 119), (462, 124), (67, 107), (81, 115), (89, 121), (401, 0)],
  [(461, 119), (463, 112), (72, 121), (74, 125), (460, 0)],
  [(458, 271), (464, 244), (123, 247), (124, 249), (125, 251), (127, 257), (128, 259), (129, 261), (130, 263), (131, 265), (132, 267), (133, 269), (445, 0)],
  [(126, 245), (136, 247), (142, 251), (143, 259), (144, 261), (145, 263), (398, 0)],
  [(466, 255), (402, 236), (465, 224), (119, 0)],
  [(435, 219), (455, 281), (456, 283), (457, 285), (467, 222), (112, 227), (113, 229), (114, 231), (115, 233), (117, 237), (415, 278), (454, 295), (147, 275), (154, 287), (157, 297), (158, 299), (159, 301), (160, 303), (161, 305), (416, 0)],
  [(435, 219), (455, 281), (456, 283), (457, 285), (425, 530), (379, 511), (388, 517), (406, 0)],
  [(458, 271), (466, 255), (397, 246), (461, 119), (463, 112), (122, 241), (64, 107), (72, 121), (73, 123), (74, 125), (452, 235), (467, 222), (468, 292), (92, 205), (93, 211), (111, 225), (113, 229), (115, 233), (117, 237), (155, 279), (187, 295), (189, 299), (191, 303), (469, 524), (377, 511), (386, 517), (408, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(378, 511), (387, 517), (389, 525), (406, 0)],
  [(271, 375), (279, 381), (286, 389), (292, 401), (293, 403), (294, 405), (295, 407), (419, 0)],
  [(434, 79), (435, 219), (437, 75), (417, 80), (56, 91), (57, 93), (60, 99), (438, 0)],
  [(455, 281), (456, 283), (457, 285), (466, 255), (465, 222), (94, 213), (112, 227), (113, 229), (114, 231), (115, 233), (116, 235), (117, 237), (468, 292), (155, 279), (186, 287), (188, 297), (189, 299), (190, 301), (191, 303), (192, 305), (410, 314), (206, 333), (208, 337), (404, 0)],
  [(362, 479), (366, 483), (372, 491), (375, 509), (422, 0)],
  [(301, 411), (314, 423), (315, 437), (316, 439), (317, 441), (429, 0)],
  [(69, 107), (76, 113), (83, 115), (88, 119), (91, 121), (401, 0)],
  [(458, 271), (466, 255), (123, 247), (124, 249), (125, 251), (127, 257), (128, 259), (129, 261), (130, 263), (131, 265), (132, 267), (133, 269), (445, 0)],
  [(435, 219), (449, 127), (455, 281), (456, 283), (457, 285), (466, 255), (472, 395), (476, 419), (477, 129), (478, 245), (461, 119), (463, 112), (64, 107), (72, 121), (73, 123), (74, 125), (452, 235), (467, 222), (468, 292), (94, 213), (111, 225), (113, 229), (114, 231), (115, 233), (117, 237), (155, 279), (186, 287), (187, 295), (188, 297), (189, 299), (190, 301), (191, 303), (192, 305), (474, 328), (204, 315), (224, 333), (226, 337), (412, 364), (259, 355), (265, 367), (266, 369), (267, 371), (268, 373), (426, 404), (283, 383), (297, 401), (420, 0)],
  [(228, 343), (234, 355), (235, 365), (236, 367), (237, 369), (238, 371), (239, 373), (413, 0)],
  [(435, 219), (455, 281), (456, 283), (457, 285), (466, 255), (478, 245), (480, 347), (224, 333), (226, 337), (461, 119), (463, 112), (64, 107), (72, 121), (73, 123), (74, 125), (452, 235), (467, 222), (468, 292), (111, 225), (114, 231), (115, 233), (117, 237), (155, 279), (187, 295), (188, 297), (412, 0)],
  [(455, 281), (456, 283), (457, 285), (466, 255), (478, 245), (196, 311), (210, 323), (211, 329), (212, 331), (213, 333), (214, 335), (215, 337), (216, 339), (461, 119), (463, 112), (64, 107), (72, 121), (73, 123), (74, 125), (452, 235), (467, 222), (468, 292), (111, 225), (112, 227), (113, 229), (114, 231), (115, 233), (117, 237), (155, 279), (186, 287), (404, 0)],
  [(456, 283), (457, 285), (466, 255), (478, 245), (482, 321), (461, 119), (463, 112), (64, 107), (72, 121), (73, 123), (74, 125), (452, 235), (467, 222), (468, 292), (94, 213), (111, 225), (112, 227), (155, 279), (186, 287), (188, 297), (189, 299), (190, 301), (191, 303), (192, 305), (410, 314), (205, 331), (207, 335), (209, 339), (474, 0)],
  [(482, 321), (483, 328), (225, 335), (227, 339), (481, 0)],
  [(194, 307), (203, 313), (210, 321), (217, 329), (218, 331), (219, 333), (220, 335), (221, 337), (222, 339), (414, 0)],
  [(193, 307), (195, 313), (196, 321), (197, 329), (198, 331), (199, 333), (200, 335), (201, 337), (202, 339), (414, 0)],
  [(434, 79), (435, 219), (437, 75), (466, 255), (465, 220), (109, 235), (432, 87), (433, 80), (473, 88), (55, 0)],
  [(103, 223), (104, 225), (105, 227), (106, 229), (107, 231), (108, 233), (109, 235), (110, 237), (432, 87), (487, 76), (37, 89), (436, 0)],
  [(232, 343), (258, 355), (260, 365), (261, 367), (262, 369), (263, 371), (264, 373), (413, 0)],
  [(485, 323), (486, 311), (488, 221), (489, 359), (229, 349), (230, 351), (231, 353), (233, 365), (484, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(490, 343), (246, 355), (247, 365), (248, 367), (249, 369), (250, 371), (251, 373), (413, 0)],
  [(485, 323), (486, 311), (488, 221), (489, 359), (491, 351), (245, 349), (257, 353), (268, 365), (484, 0)],
  [(490, 343), (492, 373), (240, 355), (241, 365), (242, 367), (243, 369), (244, 371), (413, 0)],
  [(485, 323), (486, 311), (488, 221), (489, 359), (490, 343), (491, 351), (492, 373), (493, 349), (484, 352), (252, 355), (254, 367), (255, 369), (256, 371), (413, 0)],
  [(449, 127), (456, 283), (457, 285), (466, 255), (472, 395), (477, 129), (478, 245), (480, 347), (485, 323), (486, 311), (488, 221), (489, 359), (491, 351), (492, 373), (494, 364), (276, 379), (283, 383), (290, 391), (297, 401), (461, 119), (463, 112), (483, 328), (253, 353), (259, 355), (266, 369), (267, 371), (64, 107), (72, 121), (73, 123), (74, 125), (204, 315), (223, 331), (224, 333), (452, 235), (467, 222), (468, 292), (94, 213), (111, 225), (113, 229), (114, 231), (155, 279), (186, 287), (187, 295), (190, 301), (191, 303), (192, 305), (420, 0)],
  [(435, 219), (449, 127), (455, 281), (456, 283), (457, 285), (466, 255), (472, 395), (477, 129), (478, 245), (480, 347), (485, 323), (486, 311), (488, 221), (489, 359), (491, 351), (492, 373), (493, 349), (494, 364), (495, 405), (461, 119), (463, 112), (482, 321), (483, 328), (253, 353), (259, 355), (266, 369), (267, 371), (64, 107), (72, 121), (73, 123), (74, 125), (204, 315), (223, 331), (224, 333), (225, 335), (226, 337), (227, 339), (452, 235), (467, 222), (468, 292), (94, 213), (111, 225), (113, 229), (114, 231), (115, 233), (117, 237), (155, 279), (186, 287), (187, 295), (190, 301), (191, 303), (192, 305), (420, 382), (280, 389), (282, 403), (284, 407), (418, 0)],
  [(299, 411), (306, 423), (307, 437), (308, 439), (309, 441), (429, 0)],
  [(480, 347), (485, 323), (486, 311), (488, 221), (489, 359), (491, 351), (493, 349), (494, 364), (497, 415), (313, 417), (321, 421), (327, 427), (330, 431), (332, 437), (496, 400), (482, 321), (483, 328), (253, 353), (287, 389), (298, 407), (223, 331), (225, 335), (227, 339), (479, 0)],
  [(302, 411), (318, 423), (319, 437), (320, 439), (321, 441), (429, 0)],
  [(480, 347), (485, 323), (486, 311), (488, 221), (489, 359), (491, 351), (493, 349), (494, 364), (497, 415), (499, 421), (300, 417), (303, 427), (304, 431), (305, 437), (496, 400), (482, 321), (483, 328), (253, 353), (287, 389), (298, 407), (223, 331), (225, 335), (227, 339), (479, 0)],
  [(303, 411), (322, 423), (325, 437), (326, 439), (327, 441), (429, 0)],
  [(480, 347), (485, 323), (486, 311), (488, 221), (489, 359), (491, 351), (493, 349), (494, 364), (497, 415), (499, 421), (501, 427), (496, 400), (482, 321), (483, 328), (253, 353), (287, 389), (298, 407), (223, 331), (225, 335), (227, 339), (479, 0)],
  [(495, 405), (269, 375), (272, 381), (273, 389), (274, 401), (275, 403), (277, 407), (419, 0)],
  [(495, 405), (503, 379), (496, 390), (270, 375), (278, 381), (285, 389), (289, 403), (291, 407), (419, 0)],
  [(300, 411), (310, 423), (311, 437), (312, 439), (313, 441), (429, 0)],
  [(503, 379), (504, 400), (505, 417), (288, 391), (498, 441), (500, 411), (502, 430), (323, 423), (329, 439), (429, 0)],
  [(335, 443), (340, 449), (343, 453), (344, 455), (346, 457), (351, 473), (352, 475), (427, 0)],
  [(435, 219), (455, 281), (456, 283), (457, 285), (466, 255), (472, 395), (476, 419), (478, 245), (480, 347), (485, 323), (486, 311), (488, 221), (489, 359), (491, 351), (493, 349), (494, 364), (495, 405), (497, 415), (499, 421), (501, 427), (503, 379), (504, 400), (505, 417), (506, 436), (507, 463), (428, 442), (461, 119), (463, 112), (482, 321), (483, 328), (253, 353), (265, 367), (287, 389), (288, 391), (296, 403), (298, 407), (328, 431), (333, 447), (334, 459), (336, 467), (64, 107), (72, 121), (73, 123), (74, 125), (223, 331), (225, 335), (226, 337), (227, 339), (452, 235), (467, 222), (468, 292), (111, 225), (113, 229), (115, 233), (117, 237), (155, 279), (187, 295), (189, 299), (421, 0)],
  [(471, 527), (472, 395), (475, 503), (476, 419), (478, 245), (480, 347), (485, 323), (486, 311), (488, 221), (489, 359), (491, 351), (493, 349), (494, 364), (497, 415), (499, 421), (501, 427), (503, 379), (504, 400), (505, 417), (506, 436), (507, 463), (376, 515), (380, 535), (381, 539), (508, 472), (482, 321), (483, 328), (253, 353), (265, 367), (267, 371), (287, 389), (288, 391), (296, 403), (298, 407), (328, 431), (331, 439), (338, 447), (349, 459), (353, 467), (223, 331), (225, 335), (227, 339), (470, 0)],
  [(376, 511), (382, 517), (383, 525), (406, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(458, 271), (466, 255), (471, 527), (478, 245), (488, 221), (510, 515), (397, 246), (461, 119), (463, 112), (122, 241), (64, 107), (72, 121), (73, 123), (74, 125), (452, 235), (467, 222), (92, 205), (93, 211), (117, 237), (408, 516), (384, 521), (385, 523), (386, 525), (409, 0)],
  [(358, 479), (364, 483), (369, 491), (370, 509), (422, 0)],
  [(458, 271), (466, 255), (478, 245), (488, 221), (423, 490), (397, 246), (461, 119), (463, 112), (363, 481), (122, 241), (140, 269), (64, 107), (72, 121), (73, 123), (74, 125), (452, 235), (467, 222), (92, 205), (93, 211), (117, 237), (424, 0)],
  [(511, 510), (512, 487), (367, 483), (368, 485), (371, 489), (373, 495), (374, 499), (509, 0)],
  [(471, 527), (472, 395), (475, 503), (476, 419), (478, 245), (480, 347), (485, 323), (486, 311), (488, 221), (489, 359), (491, 351), (493, 349), (494, 364), (497, 415), (499, 421), (501, 427), (503, 379), (504, 400), (505, 417), (506, 436), (507, 463), (510, 515), (511, 510), (512, 487), (508, 472), (514, 509), (482, 321), (483, 328), (253, 353), (265, 367), (267, 371), (287, 389), (288, 391), (296, 403), (298, 407), (328, 431), (331, 439), (380, 535), (381, 539), (338, 447), (349, 459), (353, 467), (513, 478), (223, 331), (225, 335), (227, 339), (357, 485), (359, 489), (360, 495), (361, 499), (470, 0)],
  [(449, 127), (456, 283), (457, 285), (466, 255), (472, 395), (476, 419), (478, 245), (480, 347), (485, 323), (486, 311), (488, 221), (489, 359), (491, 351), (492, 373), (494, 364), (495, 405), (497, 415), (499, 421), (501, 427), (503, 379), (504, 400), (506, 436), (507, 463), (337, 447), (341, 451), (345, 459), (347, 467), (348, 473), (461, 119), (463, 112), (483, 328), (253, 353), (259, 355), (265, 367), (281, 383), (288, 391), (296, 403), (324, 423), (328, 431), (332, 441), (64, 107), (72, 121), (73, 123), (74, 125), (77, 131), (78, 133), (204, 315), (223, 331), (225, 335), (226, 337), (452, 235), (467, 222), (468, 292), (94, 213), (111, 225), (113, 229), (115, 233), (155, 279), (186, 287), (187, 295), (189, 299), (192, 305), (430, 0)],
  [(449, 127), (456, 283), (457, 285), (466, 255), (472, 395), (476, 419), (478, 245), (480, 347), (485, 323), (486, 311), (488, 221), (489, 359), (491, 351), (492, 373), (494, 364), (495, 405), (497, 415), (499, 421), (501, 427), (503, 379), (504, 400), (506, 436), (507, 463), (339, 447), (342, 451), (350, 459), (354, 467), (355, 473), (461, 119), (463, 112), (483, 328), (253, 353), (259, 355), (265, 367), (281, 383), (288, 391), (296, 403), (324, 423), (328, 431), (332, 441), (64, 107), (72, 121), (73, 123), (74, 125), (77, 131), (78, 133), (204, 315), (223, 331), (225, 335), (226, 337), (452, 235), (467, 222), (468, 292), (94, 213), (111, 225), (113, 229), (115, 233), (155, 279), (186, 287), (187, 295), (189, 299), (192, 305), (430, 0)],
  [(516, 457), (517, 475), (514, 509), (515, 482), (356, 479), (365, 491), (423, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 471 then (if i < 451 then hintsAtPart0[i-431]?.getD [] else hintsAtPart1[i-451]?.getD []) else (if i < 491 then hintsAtPart2[i-471]?.getD [] else (if i < 511 then hintsAtPart3[i-491]?.getD [] else hintsAtPart4[i-511]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (431+i)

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
theorem allSeedsChunk416 : (List.range' 416 15).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 431) : testSeed i = true := by
  have partition : List.range 431 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 15) := by decide +kernel
  have all : (List.range 431).all testSeed = true := by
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
theorem allRupChunk84 : (List.range' 84 4).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 88) : testRup i = true := by
  have partition : List.range 88 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 4) := by decide +kernel
  have all : (List.range 88).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 431 518 allSeeds
  · intro j lo hi
    have check := allRup (j-431) (by omega)
    have e : 431+(j-431) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30724_aux

theorem PEqualNP.Outside.L_lib_30724 :
    let N : List (List ℕ) := [[1, 3], [2, 7], [0, 8], [1, 4], [2, 5], [1, 6], [1, 2], [0, 2], [0, 9], [1, 10], [0, 11], [1, 12], [0, 13], [1, 14], [0, 15], [1, 16], [0, 1]]
    ∀ M : List (List ℕ), M.length = 17 →
      (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 16 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30724_aux.verified M hM
