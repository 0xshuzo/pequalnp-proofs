import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29533_aux
def base : List (List ℕ) := [[11, 12], [2, 13], [3, 14], [4, 15], [16, 17], [6, 18], [7, 8], [8, 19], [20, 21], [0, 10], [0, 22], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6, 17], [5, 6], [6, 7], [8, 9], [9, 10, 21], [9, 10], [0, 1]]
def n : ℕ := 23
def s : ℕ := 3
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
  [3, 5],
  [3, 9],
  [3, 13],
  [3, 17],
  [3, 21],
  [3, 29],
  [3, 35],
  [3, 43],
  [3, 45],
  [5, 21],
  [5, 27],
  [5, 41],
  [5, 45],
  [9, 27],
  [9, 45],
  [13, 21],
  [13, 27],
  [13, 41],
  [13, 45],
  [17, 27]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [21, 27],
  [21, 29],
  [27, 29],
  [27, 35],
  [27, 43],
  [29, 41],
  [29, 45],
  [35, 45],
  [47, 53],
  [47, 55],
  [47, 57],
  [47, 59],
  [47, 69],
  [47, 71],
  [47, 75],
  [47, 77],
  [47, 79],
  [47, 81],
  [47, 83],
  [47, 87]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [53, 55],
  [53, 59],
  [53, 71],
  [53, 75],
  [53, 79],
  [53, 81],
  [53, 87],
  [55, 57],
  [55, 61],
  [55, 65],
  [55, 69],
  [55, 77],
  [55, 79],
  [55, 83],
  [55, 85],
  [55, 89],
  [57, 59],
  [57, 71],
  [57, 75],
  [57, 79]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [57, 81],
  [57, 87],
  [59, 61],
  [59, 65],
  [59, 69],
  [59, 77],
  [59, 83],
  [59, 85],
  [61, 71],
  [61, 75],
  [61, 79],
  [61, 81],
  [61, 87],
  [65, 71],
  [65, 75],
  [65, 79],
  [65, 81],
  [65, 87],
  [69, 71],
  [69, 75]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [69, 79],
  [69, 81],
  [69, 87],
  [71, 77],
  [71, 79],
  [71, 83],
  [71, 85],
  [71, 89],
  [75, 77],
  [75, 79],
  [75, 83],
  [75, 85],
  [75, 89],
  [77, 79],
  [77, 81],
  [77, 87],
  [79, 81],
  [79, 83],
  [79, 85],
  [79, 87]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [81, 83],
  [81, 85],
  [81, 89],
  [83, 87],
  [85, 87],
  [87, 89],
  [277, 279],
  [277, 283],
  [277, 287],
  [277, 297],
  [277, 303],
  [277, 307],
  [277, 313],
  [277, 315],
  [277, 321],
  [279, 281],
  [279, 283],
  [279, 287],
  [279, 295],
  [279, 297]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [279, 299],
  [279, 301],
  [279, 303],
  [279, 305],
  [279, 307],
  [279, 309],
  [279, 311],
  [279, 313],
  [279, 315],
  [279, 317],
  [279, 319],
  [279, 321],
  [281, 283],
  [281, 287],
  [281, 297],
  [281, 299],
  [281, 303],
  [281, 307],
  [281, 309],
  [281, 313]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [281, 321],
  [283, 295],
  [283, 297],
  [283, 299],
  [283, 301],
  [283, 303],
  [283, 305],
  [283, 311],
  [283, 315],
  [283, 317],
  [283, 319],
  [283, 321],
  [287, 295],
  [287, 297],
  [287, 299],
  [287, 301],
  [287, 303],
  [287, 305],
  [287, 315],
  [287, 317]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [287, 319],
  [287, 321],
  [295, 297],
  [295, 299],
  [295, 303],
  [295, 307],
  [295, 309],
  [295, 313],
  [295, 317],
  [295, 321],
  [297, 301],
  [297, 303],
  [297, 305],
  [297, 307],
  [297, 311],
  [297, 313],
  [297, 315],
  [297, 317],
  [297, 319],
  [297, 321]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [299, 301],
  [299, 303],
  [299, 307],
  [299, 311],
  [299, 313],
  [299, 319],
  [299, 321],
  [301, 303],
  [301, 307],
  [301, 309],
  [301, 313],
  [301, 321],
  [303, 305],
  [303, 307],
  [303, 309],
  [303, 311],
  [303, 313],
  [303, 315],
  [303, 317],
  [303, 319]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [303, 321],
  [305, 307],
  [305, 313],
  [305, 321],
  [307, 311],
  [307, 315],
  [307, 317],
  [307, 319],
  [307, 321],
  [309, 311],
  [309, 319],
  [309, 321],
  [311, 321],
  [313, 315],
  [313, 317],
  [313, 319],
  [313, 321],
  [315, 321],
  [317, 319],
  [317, 321]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [319, 321],
  [463, 465],
  [463, 467],
  [463, 469],
  [463, 471],
  [463, 473],
  [463, 475],
  [463, 477],
  [463, 485],
  [463, 489],
  [463, 493],
  [463, 495],
  [463, 501],
  [465, 467],
  [465, 471],
  [465, 475],
  [465, 479],
  [465, 483],
  [465, 487],
  [465, 491]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [465, 497],
  [465, 499],
  [467, 469],
  [467, 473],
  [467, 477],
  [467, 483],
  [467, 485],
  [467, 487],
  [467, 489],
  [467, 493],
  [467, 501],
  [467, 503],
  [469, 471],
  [469, 475],
  [469, 479],
  [469, 483],
  [469, 487],
  [469, 491],
  [469, 497],
  [469, 499]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [471, 473],
  [471, 477],
  [471, 483],
  [471, 485],
  [471, 487],
  [471, 489],
  [471, 493],
  [471, 501],
  [471, 503],
  [473, 475],
  [473, 479],
  [473, 483],
  [473, 487],
  [473, 491],
  [473, 497],
  [473, 499],
  [475, 477],
  [475, 483],
  [475, 485],
  [475, 487]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [475, 489],
  [475, 493],
  [475, 501],
  [475, 503],
  [477, 479],
  [477, 483],
  [477, 487],
  [477, 491],
  [477, 497],
  [477, 499],
  [479, 485],
  [479, 489],
  [479, 493],
  [479, 501],
  [479, 503],
  [483, 485],
  [483, 489],
  [483, 493],
  [483, 495],
  [483, 501]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [483, 503],
  [485, 487],
  [485, 491],
  [485, 497],
  [485, 499],
  [487, 489],
  [487, 495],
  [487, 501],
  [489, 491],
  [489, 493],
  [489, 497],
  [489, 499],
  [489, 503],
  [491, 493],
  [491, 501],
  [491, 503],
  [493, 495],
  [493, 497],
  [493, 499],
  [493, 501]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [497, 501],
  [497, 503],
  [499, 501],
  [499, 503],
  [501, 503],
  [599, 607],
  [599, 611],
  [599, 615],
  [599, 619],
  [599, 621],
  [599, 627],
  [599, 631],
  [599, 633],
  [599, 641],
  [599, 643],
  [607, 609],
  [607, 613],
  [607, 617],
  [607, 621],
  [607, 629]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [607, 635],
  [607, 637],
  [609, 611],
  [609, 615],
  [609, 617],
  [609, 619],
  [609, 621],
  [609, 627],
  [609, 631],
  [609, 633],
  [609, 635],
  [609, 639],
  [609, 641],
  [609, 643],
  [611, 613],
  [611, 617],
  [611, 621],
  [611, 629],
  [611, 635],
  [611, 637]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [613, 615],
  [613, 619],
  [613, 621],
  [613, 627],
  [613, 629],
  [613, 631],
  [613, 633],
  [613, 639],
  [613, 641],
  [613, 643],
  [615, 617],
  [615, 621],
  [615, 629],
  [615, 635],
  [615, 637],
  [617, 619],
  [617, 621],
  [617, 627],
  [617, 629],
  [617, 631]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [617, 633],
  [617, 641],
  [617, 643],
  [619, 621],
  [619, 629],
  [619, 635],
  [619, 637],
  [621, 627],
  [621, 629],
  [621, 631],
  [621, 633],
  [621, 635],
  [621, 637],
  [621, 641],
  [621, 643],
  [627, 629],
  [627, 635],
  [627, 637],
  [629, 631],
  [629, 633]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [629, 635],
  [629, 639],
  [629, 641],
  [629, 643],
  [631, 635],
  [631, 637],
  [633, 635],
  [633, 637],
  [635, 641],
  [635, 643],
  [637, 639],
  [637, 641],
  [637, 643],
  [645, 647],
  [645, 671],
  [647, 655],
  [647, 657],
  [647, 659],
  [647, 661],
  [647, 663]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [647, 665],
  [647, 671],
  [647, 675],
  [647, 677],
  [647, 679],
  [647, 681],
  [647, 683],
  [647, 685],
  [647, 687],
  [655, 657],
  [655, 661],
  [655, 665],
  [655, 667],
  [655, 671],
  [655, 685],
  [655, 689],
  [657, 659],
  [657, 661],
  [657, 665],
  [657, 667]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [657, 671],
  [657, 675],
  [657, 677],
  [657, 679],
  [657, 681],
  [657, 685],
  [657, 687],
  [657, 689],
  [659, 661],
  [659, 665],
  [659, 667],
  [659, 671],
  [659, 685],
  [659, 689],
  [661, 665],
  [661, 667],
  [661, 671],
  [661, 675],
  [661, 677],
  [661, 679]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [661, 681],
  [661, 685],
  [661, 689],
  [663, 671],
  [665, 671],
  [665, 675],
  [665, 677],
  [665, 679],
  [665, 681],
  [665, 683],
  [665, 685],
  [665, 687],
  [667, 671],
  [667, 675],
  [667, 677],
  [667, 679],
  [667, 681],
  [667, 683],
  [667, 687],
  [671, 675]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [671, 677],
  [671, 679],
  [671, 681],
  [671, 683],
  [671, 685],
  [671, 687],
  [671, 689],
  [675, 679],
  [675, 685],
  [675, 689],
  [677, 679],
  [677, 685],
  [677, 689],
  [679, 681],
  [679, 685],
  [679, 689],
  [681, 685],
  [681, 689],
  [683, 685],
  [683, 689]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [685, 687],
  [685, 689],
  [687, 689],
  [783, 785],
  [783, 789],
  [783, 799],
  [783, 803],
  [783, 809],
  [783, 813],
  [783, 823],
  [783, 825],
  [783, 827],
  [785, 787],
  [785, 797],
  [785, 801],
  [785, 805],
  [785, 807],
  [785, 811],
  [785, 815],
  [785, 819]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [785, 821],
  [785, 823],
  [785, 825],
  [787, 789],
  [787, 799],
  [787, 803],
  [787, 809],
  [787, 813],
  [787, 823],
  [787, 825],
  [787, 827],
  [789, 797],
  [789, 801],
  [789, 805],
  [789, 807],
  [789, 811],
  [789, 815],
  [789, 819],
  [789, 821],
  [789, 823]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [789, 825],
  [797, 799],
  [797, 803],
  [797, 809],
  [797, 813],
  [797, 823],
  [797, 825],
  [797, 827],
  [799, 801],
  [799, 807],
  [799, 811],
  [799, 815],
  [799, 819],
  [799, 821],
  [801, 803],
  [801, 809],
  [801, 813],
  [801, 823],
  [801, 825],
  [801, 827]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [803, 807],
  [803, 811],
  [803, 815],
  [803, 819],
  [803, 821],
  [805, 809],
  [805, 823],
  [805, 825],
  [805, 827],
  [807, 809],
  [807, 813],
  [807, 823],
  [807, 825],
  [807, 827],
  [809, 811],
  [809, 815],
  [809, 819],
  [809, 821],
  [809, 823],
  [809, 825]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [811, 813],
  [811, 823],
  [811, 825],
  [811, 827],
  [813, 815],
  [813, 819],
  [813, 821],
  [815, 823],
  [815, 825],
  [815, 827],
  [819, 823],
  [819, 825],
  [819, 827],
  [821, 825],
  [821, 827],
  [823, 825],
  [823, 827],
  [825, 827],
  [967, 969],
  [967, 973]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [967, 977],
  [967, 981],
  [967, 993],
  [967, 997],
  [967, 1003],
  [967, 1005],
  [967, 1011],
  [969, 971],
  [969, 973],
  [969, 975],
  [969, 977],
  [969, 979],
  [969, 981],
  [969, 989],
  [969, 991],
  [969, 995],
  [969, 997],
  [969, 999],
  [969, 1001],
  [969, 1003]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [969, 1005],
  [969, 1007],
  [971, 973],
  [971, 977],
  [971, 981],
  [971, 993],
  [971, 997],
  [971, 1003],
  [971, 1005],
  [971, 1011],
  [973, 975],
  [973, 989],
  [973, 991],
  [973, 995],
  [973, 1007],
  [973, 1011],
  [975, 977],
  [975, 981],
  [975, 993],
  [975, 997]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [975, 1003],
  [975, 1005],
  [975, 1011],
  [977, 989],
  [977, 991],
  [977, 995],
  [977, 1007],
  [977, 1011],
  [979, 1011],
  [981, 989],
  [981, 991],
  [981, 995],
  [981, 1007],
  [981, 1011],
  [989, 993],
  [989, 997],
  [989, 1003],
  [989, 1005],
  [989, 1011],
  [991, 993]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [991, 997],
  [991, 1003],
  [991, 1005],
  [991, 1011],
  [993, 995],
  [993, 1007],
  [993, 1011],
  [995, 997],
  [995, 1003],
  [995, 1005],
  [995, 1011],
  [997, 1007],
  [997, 1011],
  [999, 1011],
  [1001, 1011],
  [1003, 1007],
  [1003, 1011],
  [1005, 1007],
  [1005, 1011],
  [1007, 1011]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [1017, 1019],
  [1017, 1023],
  [1017, 1027],
  [1017, 1031],
  [1017, 1035],
  [1017, 1039],
  [1017, 1043],
  [1017, 1049],
  [1017, 1051],
  [1017, 1053],
  [1019, 1021],
  [1019, 1025],
  [1019, 1035],
  [1019, 1037],
  [1019, 1041],
  [1019, 1047],
  [1021, 1023],
  [1021, 1027],
  [1021, 1031],
  [1021, 1035]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [1021, 1039],
  [1021, 1043],
  [1021, 1049],
  [1021, 1051],
  [1021, 1053],
  [1023, 1025],
  [1023, 1035],
  [1023, 1037],
  [1023, 1041],
  [1023, 1047],
  [1025, 1027],
  [1025, 1031],
  [1025, 1035],
  [1025, 1039],
  [1025, 1043],
  [1025, 1049],
  [1025, 1051],
  [1025, 1053],
  [1027, 1035],
  [1027, 1037]
]

def rowsAtPart36 : Array (List ℕ) := #[
  [1027, 1041],
  [1027, 1047],
  [1031, 1035],
  [1031, 1037],
  [1031, 1041],
  [1031, 1047],
  [1035, 1037],
  [1035, 1039],
  [1035, 1041],
  [1035, 1043],
  [1035, 1045],
  [1035, 1047],
  [1035, 1049],
  [1035, 1051],
  [1035, 1053],
  [1035, 1055],
  [1037, 1039],
  [1037, 1043],
  [1037, 1049],
  [1037, 1051]
]

def rowsAtPart37 : Array (List ℕ) := #[
  [1037, 1053],
  [1039, 1041],
  [1039, 1047],
  [1041, 1043],
  [1041, 1049],
  [1041, 1051],
  [1041, 1053],
  [1043, 1047],
  [1047, 1049],
  [1047, 1051],
  [1047, 1053],
  [1018, 1022, 1026, 1030, 1034, 1038, 1042, 1048, 1050, 1052],
  [646, 654, 656, 658, 660, 664, 670, 674, 676, 678, 680, 682, 686, 688],
  [784, 788, 796, 798, 802, 808, 812, 814, 818, 820, 824, 826],
  [598, 608, 612, 616, 620, 628, 634, 636],
  [282, 286, 294, 296, 302, 306, 308, 312, 314, 316, 318, 320, 1016, 1020, 1024, 1034, 1036, 1040, 1046],
  [278, 282, 286, 296, 302, 306, 312, 318, 320],
  [278, 282, 286, 296, 298, 302, 306, 308, 312, 316, 320],
  [46, 52, 56, 60, 64, 68, 76, 78, 82, 84, 88],
  [46, 52, 56, 60, 64, 68, 76, 80, 82, 84, 86]
]

def rowsAtPart38 : Array (List ℕ) := #[
  [278, 282, 286, 294, 296, 298, 302, 306, 312, 314, 316, 318, 464, 468, 472, 484, 488, 492, 494],
  [462, 466, 470, 474, 478, 482, 486, 490, 492, 496, 498, 502],
  [462, 466, 470, 474, 478, 482, 486, 490, 494, 496, 498, 502],
  [968, 972, 976, 980, 992, 996, 1002, 1004, 1010],
  [646, 670, 678, 688, 782, 786, 796, 798, 800, 802, 804, 806, 810, 812, 814, 818, 820, 822, 824],
  [276, 280, 286, 294, 300, 304, 306, 310, 312, 314, 318, 646, 656, 664, 666, 670, 676, 684, 688],
  [654, 656, 658, 660, 670, 674, 676, 678, 680, 682, 686, 966, 968, 970, 988, 990, 994, 1006, 1010],
  [646, 656, 660, 664, 666, 670, 678, 684, 688],
  [462, 464, 468, 472, 476, 482, 484, 486, 488, 492, 500, 502, 972, 976, 980, 996, 1000, 1002, 1004],
  [276, 278, 280, 294, 296, 298, 300, 302, 304, 314, 316, 318, 320, 654, 656, 674, 676, 678, 680],
  [784, 788, 796, 798, 802, 808, 812, 814, 818, 824, 826],
  [784, 788, 796, 798, 802, 808, 812, 814, 818, 820, 822, 826],
  [646, 656, 660, 664, 666, 670, 674, 676, 684, 688],
  [46, 54, 58, 70, 74, 80, 278, 282, 286, 294, 296, 298, 306, 308, 312, 314, 316, 318, 320],
  [52, 54, 56, 58, 68, 74, 76, 78, 80, 82, 276, 278, 294, 296, 300, 314, 316, 318, 320],
  [462, 466, 470, 474, 478, 482, 486, 490, 496, 498, 500],
  [646, 660, 664, 666, 670, 674, 678, 684, 686, 688, 782, 786, 796, 800, 806, 810, 814, 818, 820],
  [784, 788, 798, 802, 808, 812, 822, 824, 826],
  [464, 468, 472, 476, 484, 488, 492, 500, 502, 968, 972, 976, 980, 988, 992, 996, 1000, 1002, 1004],
  [278, 282, 286, 302, 306, 312, 318, 320, 966, 970, 974, 978, 988, 990, 994, 998, 1000, 1004, 1006]
]

def rowsAtPart39 : Array (List ℕ) := #[
  [282, 286, 294, 296, 302, 306, 308, 312, 314, 316, 318, 462, 464, 468, 472, 482, 484, 488, 494],
  [276, 280, 286, 294, 296, 298, 300, 304, 310, 312, 314, 316, 318, 320, 646, 656, 670, 674, 676],
  [606, 608, 610, 614, 618, 620, 626, 628, 630, 632, 640, 642, 1026, 1030, 1036, 1038, 1048, 1050, 1052],
  [4, 8, 12, 16, 20, 28, 34, 42, 44, 1018, 1022, 1026, 1030, 1038, 1042, 1044, 1048, 1050, 1052],
  [70, 74, 644, 646, 654, 656, 658, 660, 662, 664, 666, 674, 676, 678, 680, 682, 684, 686, 688],
  [2, 20, 26, 40, 44, 598, 606, 608, 610, 612, 614, 616, 626, 628, 630, 632, 634, 636, 640],
  [606, 610, 614, 618, 620, 626, 628, 630, 638, 640, 642, 1022, 1026, 1030, 1036, 1038, 1046, 1048, 1050],
  [2, 4, 8, 12, 28, 34, 276, 282, 286, 294, 296, 302, 306, 308, 312, 314, 316, 318, 320],
  [2, 4, 26, 28, 44, 644, 654, 656, 658, 660, 662, 664, 674, 676, 678, 680, 682, 684, 686],
  [606, 610, 614, 618, 620, 626, 630, 638, 642, 1022, 1026, 1030, 1036, 1038, 1042, 1046, 1048, 1050, 1054],
  [681],
  [822, 820, 798, 802, 812, 814, 818, 796, 678, 670, 688, 646, 786, 782, 800, 804, 806, 810],
  [820, 818, 798, 802, 812, 814, 796, 678, 670, 688, 646, 786, 782, 800, 804, 806, 810],
  [818, 814, 798, 802, 812, 796, 678, 670, 688, 646, 786, 782, 800, 804, 806, 810],
  [819],
  [827, 822, 678, 688, 670, 646, 824, 798, 802, 812],
  [815],
  [789, 646, 812, 802, 678, 688, 670, 798],
  [807, 788, 802, 822, 812, 826, 824, 798],
  [785, 646, 812, 802, 678, 670, 688, 798, 806]
]

def rowsAtPart40 : Array (List ℕ) := #[
  [646, 670, 812, 802, 678, 798, 688, 822, 826, 824],
  [797],
  [822, 824, 688, 678, 798, 812, 802, 670, 646],
  [823, 670, 688, 678, 798, 802, 812, 646],
  [670, 812, 688, 678, 798, 802, 646],
  [655, 782, 670, 674, 678, 684, 688, 646, 786, 800, 806, 810, 820],
  [659, 660, 646, 670, 674, 678, 684, 688, 782, 786, 800, 806, 810, 820],
  [666, 664, 688, 660, 670, 678, 684, 646, 674, 782, 786, 800, 806, 810, 820],
  [664, 660, 670, 646, 674, 678, 688, 684, 782, 786, 800, 806, 810, 820],
  [821, 670, 678, 688, 646],
  [677],
  [801, 678, 688, 670, 646],
  [803, 674, 646, 678, 688, 684, 664, 670, 660],
  [811, 678, 688, 670, 646],
  [675, 678, 688, 660, 670, 646, 684],
  [813, 664, 646, 678, 688, 684, 670, 660],
  [664, 802, 646, 678, 688, 684, 660, 670],
  [295],
  [656, 670, 296, 278, 300, 302, 304, 314, 316, 318, 320, 280, 298, 674, 678, 286, 310, 312, 276],
  [670, 278, 674, 296, 678, 300, 302, 304, 314, 316, 318, 320, 280, 298, 286, 310, 312, 276]
]

def rowsAtPart41 : Array (List ℕ) := #[
  [278, 674, 296, 302, 318, 320, 276, 678, 286, 312, 306],
  [1047],
  [1021],
  [1017],
  [282, 1040, 296, 286, 312, 318, 320, 314, 316, 306, 1034, 302, 1036, 1024],
  [678, 276, 302, 318, 320, 306, 296, 286, 312, 278],
  [283, 306, 286, 312, 314, 316, 318, 320, 302, 296],
  [1025],
  [1043, 302, 312, 318, 320, 286, 316, 314, 1034, 296, 282, 306],
  [1041],
  [306, 1036, 318, 320, 286, 312, 314, 1034, 316, 302, 296],
  [674, 307, 302, 314, 316, 318, 320, 296, 678, 286, 312],
  [675],
  [1034, 302, 312, 286, 316, 318, 320, 314, 296, 306],
  [12, 16, 8, 4, 28, 34, 42, 286, 296, 302, 306, 312, 314, 316, 318, 320],
  [3, 12, 4, 28, 34, 286, 296, 302, 306, 312, 314, 316, 318, 320],
  [613, 640, 630, 610, 606, 628, 614, 626, 1022, 1026, 1030, 1036, 1038, 1048, 1050],
  [637, 640, 630, 610, 606, 628, 614, 626, 1022, 1026, 1030, 1036, 1038, 1048, 1050],
  [643, 612, 40, 2, 20, 606, 608, 610, 44, 614, 26, 626, 628, 630, 632, 636, 640],
  [617, 640, 626, 610, 614, 606, 628, 608, 632, 630, 642, 1026, 1030, 1036, 1038, 1048, 1050, 1052]
]

def rowsAtPart42 : Array (List ℕ) := #[
  [620, 612, 608, 636, 628, 630, 626, 610, 614, 606, 632, 640, 642, 1026, 1030, 1036, 1038, 1048, 1050, 1052],
  [640, 614, 40, 2, 20, 606, 608, 610, 44, 26, 626, 628, 630, 632, 1026, 1030, 1036, 1038, 1048, 1050, 1052, 1022],
  [615],
  [317],
  [315, 678, 296, 320, 318, 302, 286, 312],
  [608, 618, 628, 1026, 1052, 626, 606, 610, 640, 642, 620, 632, 1030, 1038, 1048, 1050, 1036],
  [618, 640, 1036, 626, 606, 610, 620, 642, 1030, 1022, 1038, 1042, 1048, 1050, 1054, 628, 1052, 1026, 632],
  [619],
  [679],
  [656, 646, 670, 684, 302, 296, 276, 300, 304, 314, 318, 320, 280, 298, 278],
  [646, 684, 670, 302, 296, 276, 300, 304, 314, 318, 320, 280, 298, 278],
  [647, 276, 296, 302, 300, 304, 314, 318, 320, 280, 298, 278],
  [656, 276, 296, 302, 300, 304, 314, 318, 320, 280, 298, 278],
  [313],
  [657],
  [281],
  [301],
  [286, 278, 296, 302, 318, 320],
  [278, 318, 296, 302, 320],
  [641]
]

def rowsAtPart43 : Array (List ℕ) := #[
  [635, 1022, 1030, 1036, 1026, 1038, 1042, 1048, 1050, 1054, 1052],
  [633],
  [617, 1030, 1052, 1050, 1026, 1036, 1038, 1048],
  [643],
  [1035, 610, 620, 626, 606, 628],
  [71],
  [671, 74],
  [688, 664, 646, 684, 660, 670],
  [287],
  [296, 318, 670, 646, 320, 302],
  [311],
  [320, 278, 302, 296],
  [685],
  [659],
  [315],
  [688, 646, 318, 670, 664, 306, 304, 276],
  [627],
  [655],
  [303, 646, 670],
  [75]
]

def rowsAtPart44 : Array (List ℕ) := #[
  [971],
  [607],
  [975],
  [307],
  [321, 646, 664, 688],
  [318, 646, 664, 688],
  [319],
  [647, 990, 988, 966, 968, 994, 1006, 1010],
  [683],
  [665, 990, 988, 966, 968, 994, 1006, 1010],
  [990, 966, 988, 968, 994, 1006, 1010, 646],
  [991],
  [967],
  [1006, 994, 988, 1010, 968],
  [1007, 980, 968, 996, 976, 1004, 1010],
  [981],
  [989],
  [995],
  [968, 1010],
  [55]
]

def rowsAtPart45 : Array (List ℕ) := #[
  [463, 278, 302, 296, 298, 282],
  [489],
  [321, 494, 482, 472, 462, 468, 464, 484],
  [296, 482, 302, 462, 468, 464, 484, 472, 494],
  [969, 1004, 482, 464, 472, 484, 486, 492, 500, 502, 468, 476, 462],
  [1004, 482, 462, 464, 472, 484, 486, 492, 500, 502, 468, 476],
  [1005],
  [501],
  [477],
  [467],
  [465],
  [475],
  [469],
  [471],
  [473],
  [485],
  [502, 486, 462, 482],
  [486, 482, 462],
  [302, 998, 978, 1000, 1006, 482, 462],
  [83, 282, 320, 296, 298, 308, 278]
]

def rowsAtPart46 : Array (List ℕ) := #[
  [81],
  [60, 84, 52, 56, 68, 76, 64, 82, 78, 46],
  [79],
  [979],
  [297, 998, 1006, 1000],
  [999],
  [321, 463],
  [969, 297],
  [87],
  [59],
  [303, 46],
  [620, 612, 628, 608, 1035],
  [613, 1022, 1050, 1030, 1026, 1036, 1038, 1048],
  [297],
  [968, 302, 462],
  [610, 628, 20, 2, 26, 44, 40, 1035],
  [628, 20, 1035, 2, 26, 44, 40],
  [629, 1026, 1042, 1036, 1038, 1048, 1030, 1022, 1050, 1054],
  [44, 20, 26, 2, 1035, 664, 28, 644, 660, 662, 686],
  [2, 26, 44, 1035, 664, 28, 644, 660, 662, 686]
]

def rowsAtPart47 : Array (List ℕ) := #[
  [321],
  [3, 302],
  [44, 12, 4, 2, 28, 1035, 664, 644, 660, 662, 686],
  [12, 28, 4, 302],
  [28, 4, 302],
  [29, 1035],
  [302],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 480 then (if i < 240 then (if i < 120 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 80 then rowsAtPart3[i-60]?.getD [] else (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []))) else (if i < 180 then (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])) else (if i < 200 then rowsAtPart9[i-180]?.getD [] else (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD [])))) else (if i < 360 then (if i < 300 then (if i < 260 then rowsAtPart12[i-240]?.getD [] else (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD [])) else (if i < 320 then rowsAtPart15[i-300]?.getD [] else (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD []))) else (if i < 420 then (if i < 380 then rowsAtPart18[i-360]?.getD [] else (if i < 400 then rowsAtPart19[i-380]?.getD [] else rowsAtPart20[i-400]?.getD [])) else (if i < 440 then rowsAtPart21[i-420]?.getD [] else (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []))))) else (if i < 720 then (if i < 600 then (if i < 540 then (if i < 500 then rowsAtPart24[i-480]?.getD [] else (if i < 520 then rowsAtPart25[i-500]?.getD [] else rowsAtPart26[i-520]?.getD [])) else (if i < 560 then rowsAtPart27[i-540]?.getD [] else (if i < 580 then rowsAtPart28[i-560]?.getD [] else rowsAtPart29[i-580]?.getD []))) else (if i < 660 then (if i < 620 then rowsAtPart30[i-600]?.getD [] else (if i < 640 then rowsAtPart31[i-620]?.getD [] else rowsAtPart32[i-640]?.getD [])) else (if i < 680 then rowsAtPart33[i-660]?.getD [] else (if i < 700 then rowsAtPart34[i-680]?.getD [] else rowsAtPart35[i-700]?.getD [])))) else (if i < 840 then (if i < 780 then (if i < 740 then rowsAtPart36[i-720]?.getD [] else (if i < 760 then rowsAtPart37[i-740]?.getD [] else rowsAtPart38[i-760]?.getD [])) else (if i < 800 then rowsAtPart39[i-780]?.getD [] else (if i < 820 then rowsAtPart40[i-800]?.getD [] else rowsAtPart41[i-820]?.getD []))) else (if i < 900 then (if i < 860 then rowsAtPart42[i-840]?.getD [] else (if i < 880 then rowsAtPart43[i-860]?.getD [] else rowsAtPart44[i-880]?.getD [])) else (if i < 920 then rowsAtPart45[i-900]?.getD [] else (if i < 940 then rowsAtPart46[i-920]?.getD [] else rowsAtPart47[i-940]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 1, 2),
  (1, 0, 1, 4),
  (1, 0, 1, 6),
  (1, 0, 1, 8),
  (1, 0, 1, 10),
  (1, 0, 1, 14),
  (1, 0, 1, 17),
  (1, 0, 1, 21),
  (1, 0, 1, 22),
  (1, 0, 2, 10),
  (1, 0, 2, 13),
  (1, 0, 2, 20),
  (1, 0, 2, 22),
  (1, 0, 4, 13),
  (1, 0, 4, 22),
  (1, 0, 6, 10),
  (1, 0, 6, 13),
  (1, 0, 6, 20),
  (1, 0, 6, 22),
  (1, 0, 8, 13)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 10, 13),
  (1, 0, 10, 14),
  (1, 0, 13, 14),
  (1, 0, 13, 17),
  (1, 0, 13, 21),
  (1, 0, 14, 20),
  (1, 0, 14, 22),
  (1, 0, 17, 22),
  (1, 1, 0, 3),
  (1, 1, 0, 4),
  (1, 1, 0, 5),
  (1, 1, 0, 6),
  (1, 1, 0, 11),
  (1, 1, 0, 12),
  (1, 1, 0, 14),
  (1, 1, 0, 15),
  (1, 1, 0, 16),
  (1, 1, 0, 17),
  (1, 1, 0, 18),
  (1, 1, 0, 20)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 3, 4),
  (1, 1, 3, 6),
  (1, 1, 3, 12),
  (1, 1, 3, 14),
  (1, 1, 3, 16),
  (1, 1, 3, 17),
  (1, 1, 3, 20),
  (1, 1, 4, 5),
  (1, 1, 4, 7),
  (1, 1, 4, 9),
  (1, 1, 4, 11),
  (1, 1, 4, 15),
  (1, 1, 4, 16),
  (1, 1, 4, 18),
  (1, 1, 4, 19),
  (1, 1, 4, 21),
  (1, 1, 5, 6),
  (1, 1, 5, 12),
  (1, 1, 5, 14),
  (1, 1, 5, 16)
]

def keysAtPart3 : Array (Key) := #[
  (1, 1, 5, 17),
  (1, 1, 5, 20),
  (1, 1, 6, 7),
  (1, 1, 6, 9),
  (1, 1, 6, 11),
  (1, 1, 6, 15),
  (1, 1, 6, 18),
  (1, 1, 6, 19),
  (1, 1, 7, 12),
  (1, 1, 7, 14),
  (1, 1, 7, 16),
  (1, 1, 7, 17),
  (1, 1, 7, 20),
  (1, 1, 9, 12),
  (1, 1, 9, 14),
  (1, 1, 9, 16),
  (1, 1, 9, 17),
  (1, 1, 9, 20),
  (1, 1, 11, 12),
  (1, 1, 11, 14)
]

def keysAtPart4 : Array (Key) := #[
  (1, 1, 11, 16),
  (1, 1, 11, 17),
  (1, 1, 11, 20),
  (1, 1, 12, 15),
  (1, 1, 12, 16),
  (1, 1, 12, 18),
  (1, 1, 12, 19),
  (1, 1, 12, 21),
  (1, 1, 14, 15),
  (1, 1, 14, 16),
  (1, 1, 14, 18),
  (1, 1, 14, 19),
  (1, 1, 14, 21),
  (1, 1, 15, 16),
  (1, 1, 15, 17),
  (1, 1, 15, 20),
  (1, 1, 16, 17),
  (1, 1, 16, 18),
  (1, 1, 16, 19),
  (1, 1, 16, 20)
]

def keysAtPart5 : Array (Key) := #[
  (1, 1, 17, 18),
  (1, 1, 17, 19),
  (1, 1, 17, 21),
  (1, 1, 18, 20),
  (1, 1, 19, 20),
  (1, 1, 20, 21),
  (1, 6, 0, 1),
  (1, 6, 0, 3),
  (1, 6, 0, 5),
  (1, 6, 0, 10),
  (1, 6, 0, 13),
  (1, 6, 0, 15),
  (1, 6, 0, 18),
  (1, 6, 0, 19),
  (1, 6, 0, 22),
  (1, 6, 1, 2),
  (1, 6, 1, 3),
  (1, 6, 1, 5),
  (1, 6, 1, 9),
  (1, 6, 1, 10)
]

def keysAtPart6 : Array (Key) := #[
  (1, 6, 1, 11),
  (1, 6, 1, 12),
  (1, 6, 1, 13),
  (1, 6, 1, 14),
  (1, 6, 1, 15),
  (1, 6, 1, 16),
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
  (1, 6, 2, 15),
  (1, 6, 2, 16),
  (1, 6, 2, 18)
]

def keysAtPart7 : Array (Key) := #[
  (1, 6, 2, 22),
  (1, 6, 3, 9),
  (1, 6, 3, 10),
  (1, 6, 3, 11),
  (1, 6, 3, 12),
  (1, 6, 3, 13),
  (1, 6, 3, 14),
  (1, 6, 3, 17),
  (1, 6, 3, 19),
  (1, 6, 3, 20),
  (1, 6, 3, 21),
  (1, 6, 3, 22),
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 11),
  (1, 6, 5, 12),
  (1, 6, 5, 13),
  (1, 6, 5, 14),
  (1, 6, 5, 19),
  (1, 6, 5, 20)
]

def keysAtPart8 : Array (Key) := #[
  (1, 6, 5, 21),
  (1, 6, 5, 22),
  (1, 6, 9, 10),
  (1, 6, 9, 11),
  (1, 6, 9, 13),
  (1, 6, 9, 15),
  (1, 6, 9, 16),
  (1, 6, 9, 18),
  (1, 6, 9, 20),
  (1, 6, 9, 22),
  (1, 6, 10, 12),
  (1, 6, 10, 13),
  (1, 6, 10, 14),
  (1, 6, 10, 15),
  (1, 6, 10, 17),
  (1, 6, 10, 18),
  (1, 6, 10, 19),
  (1, 6, 10, 20),
  (1, 6, 10, 21),
  (1, 6, 10, 22)
]

def keysAtPart9 : Array (Key) := #[
  (1, 6, 11, 12),
  (1, 6, 11, 13),
  (1, 6, 11, 15),
  (1, 6, 11, 17),
  (1, 6, 11, 18),
  (1, 6, 11, 21),
  (1, 6, 11, 22),
  (1, 6, 12, 13),
  (1, 6, 12, 15),
  (1, 6, 12, 16),
  (1, 6, 12, 18),
  (1, 6, 12, 22),
  (1, 6, 13, 14),
  (1, 6, 13, 15),
  (1, 6, 13, 16),
  (1, 6, 13, 17),
  (1, 6, 13, 18),
  (1, 6, 13, 19),
  (1, 6, 13, 20),
  (1, 6, 13, 21)
]

def keysAtPart10 : Array (Key) := #[
  (1, 6, 13, 22),
  (1, 6, 14, 15),
  (1, 6, 14, 18),
  (1, 6, 14, 22),
  (1, 6, 15, 17),
  (1, 6, 15, 19),
  (1, 6, 15, 20),
  (1, 6, 15, 21),
  (1, 6, 15, 22),
  (1, 6, 16, 17),
  (1, 6, 16, 21),
  (1, 6, 16, 22),
  (1, 6, 17, 22),
  (1, 6, 18, 19),
  (1, 6, 18, 20),
  (1, 6, 18, 21),
  (1, 6, 18, 22),
  (1, 6, 19, 22),
  (1, 6, 20, 21),
  (1, 6, 20, 22)
]

def keysAtPart11 : Array (Key) := #[
  (1, 6, 21, 22),
  (1, 10, 1, 2),
  (1, 10, 1, 3),
  (1, 10, 1, 4),
  (1, 10, 1, 5),
  (1, 10, 1, 6),
  (1, 10, 1, 7),
  (1, 10, 1, 8),
  (1, 10, 1, 12),
  (1, 10, 1, 14),
  (1, 10, 1, 16),
  (1, 10, 1, 17),
  (1, 10, 1, 20),
  (1, 10, 2, 3),
  (1, 10, 2, 5),
  (1, 10, 2, 7),
  (1, 10, 2, 9),
  (1, 10, 2, 11),
  (1, 10, 2, 13),
  (1, 10, 2, 15)
]

def keysAtPart12 : Array (Key) := #[
  (1, 10, 2, 18),
  (1, 10, 2, 19),
  (1, 10, 3, 4),
  (1, 10, 3, 6),
  (1, 10, 3, 8),
  (1, 10, 3, 11),
  (1, 10, 3, 12),
  (1, 10, 3, 13),
  (1, 10, 3, 14),
  (1, 10, 3, 16),
  (1, 10, 3, 20),
  (1, 10, 3, 21),
  (1, 10, 4, 5),
  (1, 10, 4, 7),
  (1, 10, 4, 9),
  (1, 10, 4, 11),
  (1, 10, 4, 13),
  (1, 10, 4, 15),
  (1, 10, 4, 18),
  (1, 10, 4, 19)
]

def keysAtPart13 : Array (Key) := #[
  (1, 10, 5, 6),
  (1, 10, 5, 8),
  (1, 10, 5, 11),
  (1, 10, 5, 12),
  (1, 10, 5, 13),
  (1, 10, 5, 14),
  (1, 10, 5, 16),
  (1, 10, 5, 20),
  (1, 10, 5, 21),
  (1, 10, 6, 7),
  (1, 10, 6, 9),
  (1, 10, 6, 11),
  (1, 10, 6, 13),
  (1, 10, 6, 15),
  (1, 10, 6, 18),
  (1, 10, 6, 19),
  (1, 10, 7, 8),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 7, 13)
]

def keysAtPart14 : Array (Key) := #[
  (1, 10, 7, 14),
  (1, 10, 7, 16),
  (1, 10, 7, 20),
  (1, 10, 7, 21),
  (1, 10, 8, 9),
  (1, 10, 8, 11),
  (1, 10, 8, 13),
  (1, 10, 8, 15),
  (1, 10, 8, 18),
  (1, 10, 8, 19),
  (1, 10, 9, 12),
  (1, 10, 9, 14),
  (1, 10, 9, 16),
  (1, 10, 9, 20),
  (1, 10, 9, 21),
  (1, 10, 11, 12),
  (1, 10, 11, 14),
  (1, 10, 11, 16),
  (1, 10, 11, 17),
  (1, 10, 11, 20)
]

def keysAtPart15 : Array (Key) := #[
  (1, 10, 11, 21),
  (1, 10, 12, 13),
  (1, 10, 12, 15),
  (1, 10, 12, 18),
  (1, 10, 12, 19),
  (1, 10, 13, 14),
  (1, 10, 13, 17),
  (1, 10, 13, 20),
  (1, 10, 14, 15),
  (1, 10, 14, 16),
  (1, 10, 14, 18),
  (1, 10, 14, 19),
  (1, 10, 14, 21),
  (1, 10, 15, 16),
  (1, 10, 15, 20),
  (1, 10, 15, 21),
  (1, 10, 16, 17),
  (1, 10, 16, 18),
  (1, 10, 16, 19),
  (1, 10, 16, 20)
]

def keysAtPart16 : Array (Key) := #[
  (1, 10, 18, 20),
  (1, 10, 18, 21),
  (1, 10, 19, 20),
  (1, 10, 19, 21),
  (1, 10, 20, 21),
  (1, 13, 0, 4),
  (1, 13, 0, 6),
  (1, 13, 0, 8),
  (1, 13, 0, 10),
  (1, 13, 0, 11),
  (1, 13, 0, 14),
  (1, 13, 0, 16),
  (1, 13, 0, 17),
  (1, 13, 0, 21),
  (1, 13, 0, 22),
  (1, 13, 4, 5),
  (1, 13, 4, 7),
  (1, 13, 4, 9),
  (1, 13, 4, 11),
  (1, 13, 4, 15)
]

def keysAtPart17 : Array (Key) := #[
  (1, 13, 4, 18),
  (1, 13, 4, 19),
  (1, 13, 5, 6),
  (1, 13, 5, 8),
  (1, 13, 5, 9),
  (1, 13, 5, 10),
  (1, 13, 5, 11),
  (1, 13, 5, 14),
  (1, 13, 5, 16),
  (1, 13, 5, 17),
  (1, 13, 5, 18),
  (1, 13, 5, 20),
  (1, 13, 5, 21),
  (1, 13, 5, 22),
  (1, 13, 6, 7),
  (1, 13, 6, 9),
  (1, 13, 6, 11),
  (1, 13, 6, 15),
  (1, 13, 6, 18),
  (1, 13, 6, 19)
]

def keysAtPart18 : Array (Key) := #[
  (1, 13, 7, 8),
  (1, 13, 7, 10),
  (1, 13, 7, 11),
  (1, 13, 7, 14),
  (1, 13, 7, 15),
  (1, 13, 7, 16),
  (1, 13, 7, 17),
  (1, 13, 7, 20),
  (1, 13, 7, 21),
  (1, 13, 7, 22),
  (1, 13, 8, 9),
  (1, 13, 8, 11),
  (1, 13, 8, 15),
  (1, 13, 8, 18),
  (1, 13, 8, 19),
  (1, 13, 9, 10),
  (1, 13, 9, 11),
  (1, 13, 9, 14),
  (1, 13, 9, 15),
  (1, 13, 9, 16)
]

def keysAtPart19 : Array (Key) := #[
  (1, 13, 9, 17),
  (1, 13, 9, 21),
  (1, 13, 9, 22),
  (1, 13, 10, 11),
  (1, 13, 10, 15),
  (1, 13, 10, 18),
  (1, 13, 10, 19),
  (1, 13, 11, 14),
  (1, 13, 11, 15),
  (1, 13, 11, 16),
  (1, 13, 11, 17),
  (1, 13, 11, 18),
  (1, 13, 11, 19),
  (1, 13, 11, 21),
  (1, 13, 11, 22),
  (1, 13, 14, 15),
  (1, 13, 14, 18),
  (1, 13, 14, 19),
  (1, 13, 15, 16),
  (1, 13, 15, 17)
]

def keysAtPart20 : Array (Key) := #[
  (1, 13, 15, 18),
  (1, 13, 15, 20),
  (1, 13, 15, 21),
  (1, 13, 15, 22),
  (1, 13, 16, 18),
  (1, 13, 16, 19),
  (1, 13, 17, 18),
  (1, 13, 17, 19),
  (1, 13, 18, 21),
  (1, 13, 18, 22),
  (1, 13, 19, 20),
  (1, 13, 19, 21),
  (1, 13, 19, 22),
  (1, 14, 0, 1),
  (1, 14, 0, 13),
  (1, 14, 1, 5),
  (1, 14, 1, 6),
  (1, 14, 1, 7),
  (1, 14, 1, 8),
  (1, 14, 1, 9)
]

def keysAtPart21 : Array (Key) := #[
  (1, 14, 1, 10),
  (1, 14, 1, 13),
  (1, 14, 1, 15),
  (1, 14, 1, 16),
  (1, 14, 1, 17),
  (1, 14, 1, 18),
  (1, 14, 1, 19),
  (1, 14, 1, 20),
  (1, 14, 1, 21),
  (1, 14, 5, 6),
  (1, 14, 5, 8),
  (1, 14, 5, 10),
  (1, 14, 5, 11),
  (1, 14, 5, 13),
  (1, 14, 5, 20),
  (1, 14, 5, 22),
  (1, 14, 6, 7),
  (1, 14, 6, 8),
  (1, 14, 6, 10),
  (1, 14, 6, 11)
]

def keysAtPart22 : Array (Key) := #[
  (1, 14, 6, 13),
  (1, 14, 6, 15),
  (1, 14, 6, 16),
  (1, 14, 6, 17),
  (1, 14, 6, 18),
  (1, 14, 6, 20),
  (1, 14, 6, 21),
  (1, 14, 6, 22),
  (1, 14, 7, 8),
  (1, 14, 7, 10),
  (1, 14, 7, 11),
  (1, 14, 7, 13),
  (1, 14, 7, 20),
  (1, 14, 7, 22),
  (1, 14, 8, 10),
  (1, 14, 8, 11),
  (1, 14, 8, 13),
  (1, 14, 8, 15),
  (1, 14, 8, 16),
  (1, 14, 8, 17)
]

def keysAtPart23 : Array (Key) := #[
  (1, 14, 8, 18),
  (1, 14, 8, 20),
  (1, 14, 8, 22),
  (1, 14, 9, 13),
  (1, 14, 10, 13),
  (1, 14, 10, 15),
  (1, 14, 10, 16),
  (1, 14, 10, 17),
  (1, 14, 10, 18),
  (1, 14, 10, 19),
  (1, 14, 10, 20),
  (1, 14, 10, 21),
  (1, 14, 11, 13),
  (1, 14, 11, 15),
  (1, 14, 11, 16),
  (1, 14, 11, 17),
  (1, 14, 11, 18),
  (1, 14, 11, 19),
  (1, 14, 11, 21),
  (1, 14, 13, 15)
]

def keysAtPart24 : Array (Key) := #[
  (1, 14, 13, 16),
  (1, 14, 13, 17),
  (1, 14, 13, 18),
  (1, 14, 13, 19),
  (1, 14, 13, 20),
  (1, 14, 13, 21),
  (1, 14, 13, 22),
  (1, 14, 15, 17),
  (1, 14, 15, 20),
  (1, 14, 15, 22),
  (1, 14, 16, 17),
  (1, 14, 16, 20),
  (1, 14, 16, 22),
  (1, 14, 17, 18),
  (1, 14, 17, 20),
  (1, 14, 17, 22),
  (1, 14, 18, 20),
  (1, 14, 18, 22),
  (1, 14, 19, 20),
  (1, 14, 19, 22)
]

def keysAtPart25 : Array (Key) := #[
  (1, 14, 20, 21),
  (1, 14, 20, 22),
  (1, 14, 21, 22),
  (1, 17, 0, 1),
  (1, 17, 0, 3),
  (1, 17, 0, 8),
  (1, 17, 0, 10),
  (1, 17, 0, 13),
  (1, 17, 0, 15),
  (1, 17, 0, 20),
  (1, 17, 0, 21),
  (1, 17, 0, 22),
  (1, 17, 1, 2),
  (1, 17, 1, 7),
  (1, 17, 1, 9),
  (1, 17, 1, 11),
  (1, 17, 1, 12),
  (1, 17, 1, 14),
  (1, 17, 1, 16),
  (1, 17, 1, 18)
]

def keysAtPart26 : Array (Key) := #[
  (1, 17, 1, 19),
  (1, 17, 1, 20),
  (1, 17, 1, 21),
  (1, 17, 2, 3),
  (1, 17, 2, 8),
  (1, 17, 2, 10),
  (1, 17, 2, 13),
  (1, 17, 2, 15),
  (1, 17, 2, 20),
  (1, 17, 2, 21),
  (1, 17, 2, 22),
  (1, 17, 3, 7),
  (1, 17, 3, 9),
  (1, 17, 3, 11),
  (1, 17, 3, 12),
  (1, 17, 3, 14),
  (1, 17, 3, 16),
  (1, 17, 3, 18),
  (1, 17, 3, 19),
  (1, 17, 3, 20)
]

def keysAtPart27 : Array (Key) := #[
  (1, 17, 3, 21),
  (1, 17, 7, 8),
  (1, 17, 7, 10),
  (1, 17, 7, 13),
  (1, 17, 7, 15),
  (1, 17, 7, 20),
  (1, 17, 7, 21),
  (1, 17, 7, 22),
  (1, 17, 8, 9),
  (1, 17, 8, 12),
  (1, 17, 8, 14),
  (1, 17, 8, 16),
  (1, 17, 8, 18),
  (1, 17, 8, 19),
  (1, 17, 9, 10),
  (1, 17, 9, 13),
  (1, 17, 9, 15),
  (1, 17, 9, 20),
  (1, 17, 9, 21),
  (1, 17, 9, 22)
]

def keysAtPart28 : Array (Key) := #[
  (1, 17, 10, 12),
  (1, 17, 10, 14),
  (1, 17, 10, 16),
  (1, 17, 10, 18),
  (1, 17, 10, 19),
  (1, 17, 11, 13),
  (1, 17, 11, 20),
  (1, 17, 11, 21),
  (1, 17, 11, 22),
  (1, 17, 12, 13),
  (1, 17, 12, 15),
  (1, 17, 12, 20),
  (1, 17, 12, 21),
  (1, 17, 12, 22),
  (1, 17, 13, 14),
  (1, 17, 13, 16),
  (1, 17, 13, 18),
  (1, 17, 13, 19),
  (1, 17, 13, 20),
  (1, 17, 13, 21)
]

def keysAtPart29 : Array (Key) := #[
  (1, 17, 14, 15),
  (1, 17, 14, 20),
  (1, 17, 14, 21),
  (1, 17, 14, 22),
  (1, 17, 15, 16),
  (1, 17, 15, 18),
  (1, 17, 15, 19),
  (1, 17, 16, 20),
  (1, 17, 16, 21),
  (1, 17, 16, 22),
  (1, 17, 18, 20),
  (1, 17, 18, 21),
  (1, 17, 18, 22),
  (1, 17, 19, 21),
  (1, 17, 19, 22),
  (1, 17, 20, 21),
  (1, 17, 20, 22),
  (1, 17, 21, 22),
  (1, 21, 0, 1),
  (1, 21, 0, 3)
]

def keysAtPart30 : Array (Key) := #[
  (1, 21, 0, 5),
  (1, 21, 0, 7),
  (1, 21, 0, 13),
  (1, 21, 0, 15),
  (1, 21, 0, 18),
  (1, 21, 0, 19),
  (1, 21, 0, 22),
  (1, 21, 1, 2),
  (1, 21, 1, 3),
  (1, 21, 1, 4),
  (1, 21, 1, 5),
  (1, 21, 1, 6),
  (1, 21, 1, 7),
  (1, 21, 1, 11),
  (1, 21, 1, 12),
  (1, 21, 1, 14),
  (1, 21, 1, 15),
  (1, 21, 1, 16),
  (1, 21, 1, 17),
  (1, 21, 1, 18)
]

def keysAtPart31 : Array (Key) := #[
  (1, 21, 1, 19),
  (1, 21, 1, 20),
  (1, 21, 2, 3),
  (1, 21, 2, 5),
  (1, 21, 2, 7),
  (1, 21, 2, 13),
  (1, 21, 2, 15),
  (1, 21, 2, 18),
  (1, 21, 2, 19),
  (1, 21, 2, 22),
  (1, 21, 3, 4),
  (1, 21, 3, 11),
  (1, 21, 3, 12),
  (1, 21, 3, 14),
  (1, 21, 3, 20),
  (1, 21, 3, 22),
  (1, 21, 4, 5),
  (1, 21, 4, 7),
  (1, 21, 4, 13),
  (1, 21, 4, 15)
]

def keysAtPart32 : Array (Key) := #[
  (1, 21, 4, 18),
  (1, 21, 4, 19),
  (1, 21, 4, 22),
  (1, 21, 5, 11),
  (1, 21, 5, 12),
  (1, 21, 5, 14),
  (1, 21, 5, 20),
  (1, 21, 5, 22),
  (1, 21, 6, 22),
  (1, 21, 7, 11),
  (1, 21, 7, 12),
  (1, 21, 7, 14),
  (1, 21, 7, 20),
  (1, 21, 7, 22),
  (1, 21, 11, 13),
  (1, 21, 11, 15),
  (1, 21, 11, 18),
  (1, 21, 11, 19),
  (1, 21, 11, 22),
  (1, 21, 12, 13)
]

def keysAtPart33 : Array (Key) := #[
  (1, 21, 12, 15),
  (1, 21, 12, 18),
  (1, 21, 12, 19),
  (1, 21, 12, 22),
  (1, 21, 13, 14),
  (1, 21, 13, 20),
  (1, 21, 13, 22),
  (1, 21, 14, 15),
  (1, 21, 14, 18),
  (1, 21, 14, 19),
  (1, 21, 14, 22),
  (1, 21, 15, 20),
  (1, 21, 15, 22),
  (1, 21, 16, 22),
  (1, 21, 17, 22),
  (1, 21, 18, 20),
  (1, 21, 18, 22),
  (1, 21, 19, 20),
  (1, 21, 19, 22),
  (1, 21, 20, 22)
]

def keysAtPart34 : Array (Key) := #[
  (1, 22, 2, 3),
  (1, 22, 2, 5),
  (1, 22, 2, 7),
  (1, 22, 2, 9),
  (1, 22, 2, 11),
  (1, 22, 2, 13),
  (1, 22, 2, 15),
  (1, 22, 2, 18),
  (1, 22, 2, 19),
  (1, 22, 2, 20),
  (1, 22, 3, 4),
  (1, 22, 3, 6),
  (1, 22, 3, 11),
  (1, 22, 3, 12),
  (1, 22, 3, 14),
  (1, 22, 3, 17),
  (1, 22, 4, 5),
  (1, 22, 4, 7),
  (1, 22, 4, 9),
  (1, 22, 4, 11)
]

def keysAtPart35 : Array (Key) := #[
  (1, 22, 4, 13),
  (1, 22, 4, 15),
  (1, 22, 4, 18),
  (1, 22, 4, 19),
  (1, 22, 4, 20),
  (1, 22, 5, 6),
  (1, 22, 5, 11),
  (1, 22, 5, 12),
  (1, 22, 5, 14),
  (1, 22, 5, 17),
  (1, 22, 6, 7),
  (1, 22, 6, 9),
  (1, 22, 6, 11),
  (1, 22, 6, 13),
  (1, 22, 6, 15),
  (1, 22, 6, 18),
  (1, 22, 6, 19),
  (1, 22, 6, 20),
  (1, 22, 7, 11),
  (1, 22, 7, 12)
]

def keysAtPart36 : Array (Key) := #[
  (1, 22, 7, 14),
  (1, 22, 7, 17),
  (1, 22, 9, 11),
  (1, 22, 9, 12),
  (1, 22, 9, 14),
  (1, 22, 9, 17),
  (1, 22, 11, 12),
  (1, 22, 11, 13),
  (1, 22, 11, 14),
  (1, 22, 11, 15),
  (1, 22, 11, 16),
  (1, 22, 11, 17),
  (1, 22, 11, 18),
  (1, 22, 11, 19),
  (1, 22, 11, 20),
  (1, 22, 11, 21),
  (1, 22, 12, 13),
  (1, 22, 12, 15),
  (1, 22, 12, 18),
  (1, 22, 12, 19)
]

def keysAtPart37 : Array (Key) := #[
  (1, 22, 12, 20),
  (1, 22, 13, 14),
  (1, 22, 13, 17),
  (1, 22, 14, 15),
  (1, 22, 14, 18),
  (1, 22, 14, 19),
  (1, 22, 14, 20),
  (1, 22, 15, 17),
  (1, 22, 17, 18),
  (1, 22, 17, 19),
  (1, 22, 17, 20),
  (2, 1878699, 0, 0),
  (2, 7316986, 0, 0),
  (2, 7185898, 0, 0),
  (2, 821933, 0, 0),
  (2, 8234920, 0, 0),
  (2, 6596010, 0, 0),
  (2, 5615018, 0, 0),
  (2, 2992813, 0, 0),
  (2, 2009773, 0, 0)
]

def keysAtPart38 : Array (Key) := #[
  (2, 3977130, 0, 0),
  (2, 7187115, 0, 0),
  (2, 7252651, 0, 0),
  (2, 5023402, 0, 0),
  (2, 4333594, 0, 0),
  (2, 5319770, 0, 0),
  (2, 3121656, 0, 0),
  (2, 5385562, 0, 0),
  (2, 951976, 0, 0),
  (2, 491640, 0, 0),
  (2, 6661610, 0, 0),
  (2, 6137322, 0, 0),
  (2, 5352794, 0, 0),
  (2, 8228778, 0, 0),
  (2, 518268, 0, 0),
  (2, 6073003, 0, 0),
  (2, 7515418, 0, 0),
  (2, 7382378, 0, 0),
  (2, 962218, 0, 0),
  (2, 6594986, 0, 0)
]

def keysAtPart39 : Array (Key) := #[
  (2, 4040616, 0, 0),
  (2, 106586, 0, 0),
  (2, 6540668, 0, 0),
  (2, 1942187, 0, 0),
  (2, 8359931, 0, 0),
  (2, 3130365, 0, 0),
  (2, 7458140, 0, 0),
  (2, 8234921, 0, 0),
  (2, 4163577, 0, 0),
  (2, 5328220, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 400 then (if i < 200 then (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 140 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0))))) else (if i < 300 then (if i < 240 then (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)))) else (if i < 340 then (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else keysAtPart16[i-320]?.getD (3,0,0,0)) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0)))))) else (if i < 600 then (if i < 500 then (if i < 440 then (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else keysAtPart21[i-420]?.getD (3,0,0,0)) else (if i < 460 then keysAtPart22[i-440]?.getD (3,0,0,0) else (if i < 480 then keysAtPart23[i-460]?.getD (3,0,0,0) else keysAtPart24[i-480]?.getD (3,0,0,0)))) else (if i < 540 then (if i < 520 then keysAtPart25[i-500]?.getD (3,0,0,0) else keysAtPart26[i-520]?.getD (3,0,0,0)) else (if i < 560 then keysAtPart27[i-540]?.getD (3,0,0,0) else (if i < 580 then keysAtPart28[i-560]?.getD (3,0,0,0) else keysAtPart29[i-580]?.getD (3,0,0,0))))) else (if i < 700 then (if i < 640 then (if i < 620 then keysAtPart30[i-600]?.getD (3,0,0,0) else keysAtPart31[i-620]?.getD (3,0,0,0)) else (if i < 660 then keysAtPart32[i-640]?.getD (3,0,0,0) else (if i < 680 then keysAtPart33[i-660]?.getD (3,0,0,0) else keysAtPart34[i-680]?.getD (3,0,0,0)))) else (if i < 740 then (if i < 720 then keysAtPart35[i-700]?.getD (3,0,0,0) else keysAtPart36[i-720]?.getD (3,0,0,0)) else (if i < 760 then keysAtPart37[i-740]?.getD (3,0,0,0) else (if i < 780 then keysAtPart38[i-760]?.getD (3,0,0,0) else keysAtPart39[i-780]?.getD (3,0,0,0)))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(425, 647), (444, 657), (460, 661), (468, 665), (476, 667), (482, 671), (493, 679), (496, 685), (497, 689), (767, 0)],
  [(764, 824), (522, 785), (540, 789), (579, 809), (597, 827), (771, 0)],
  [(791, 822), (521, 785), (539, 789), (578, 809), (595, 825), (596, 827), (753, 0)],
  [(792, 820), (520, 785), (538, 789), (577, 809), (593, 825), (594, 827), (770, 0)],
  [(519, 785), (537, 789), (552, 799), (563, 803), (576, 809), (585, 813), (590, 823), (591, 825), (592, 827), (777, 0)],
  [(794, 819), (511, 783), (530, 787), (547, 797), (559, 801), (568, 805), (573, 807), (583, 811), (589, 815), (793, 0)],
  [(518, 785), (536, 789), (551, 799), (562, 803), (575, 809), (584, 813), (587, 823), (588, 825), (589, 827), (777, 0)],
  [(794, 819), (796, 815), (504, 783), (523, 787), (531, 797), (532, 801), (533, 805), (534, 807), (535, 811), (793, 0)],
  [(516, 785), (569, 809), (777, 0)],
  [(794, 819), (796, 815), (503, 783), (512, 787), (513, 797), (514, 801), (515, 805), (517, 811), (793, 0)],
  [(794, 819), (796, 815), (797, 789), (798, 807), (799, 785), (777, 808), (507, 783), (526, 787), (543, 797), (555, 801), (565, 805), (574, 811), (793, 0)],
  [(513, 785), (531, 789), (541, 799), (542, 803), (543, 809), (544, 813), (545, 823), (546, 825), (547, 827), (777, 0)],
  [(795, 827), (800, 0)],
  [(794, 819), (796, 815), (801, 797), (509, 783), (528, 787), (557, 801), (566, 805), (571, 807), (581, 811), (793, 0)],
  [(794, 819), (796, 815), (801, 797), (803, 823), (802, 824), (510, 783), (529, 787), (558, 801), (567, 805), (572, 807), (582, 811), (793, 0)],
  [(429, 657), (430, 661), (431, 665), (432, 667), (767, 0)],
  [(436, 657), (449, 665), (450, 667), (767, 0)],
  [(794, 819), (796, 815), (801, 797), (767, 656), (776, 686), (446, 0)],
  [(790, 681), (805, 655), (806, 659), (807, 666), (439, 657), (474, 677), (477, 683), (478, 687), (752, 0)],
  [(553, 799), (564, 803), (586, 813), (804, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(423, 647), (442, 657), (458, 661), (466, 665), (474, 667), (480, 671), (490, 679), (491, 685), (492, 689), (767, 0)],
  [(548, 799), (554, 803), (556, 813), (804, 0)],
  [(506, 783), (525, 787), (554, 801), (560, 807), (561, 811), (564, 821), (808, 0)],
  [(550, 799), (561, 803), (580, 813), (804, 0)],
  [(441, 657), (465, 665), (473, 667), (767, 0)],
  [(508, 783), (527, 787), (556, 801), (570, 807), (580, 811), (586, 821), (814, 675), (808, 0)],
  [(809, 821), (811, 801), (813, 811), (814, 675), (815, 813), (804, 798), (505, 783), (524, 787), (549, 807), (808, 0)],
  [(118, 279), (141, 283), (152, 287), (162, 297), (163, 299), (164, 303), (165, 307), (166, 309), (167, 313), (168, 317), (169, 321), (757, 0)],
  [(790, 681), (810, 677), (817, 295), (769, 654), (781, 646), (415, 0)],
  [(818, 656), (416, 647), (437, 661), (438, 665), (445, 685), (447, 689), (812, 803), (816, 0)],
  [(790, 681), (810, 677), (817, 295), (756, 282), (132, 281), (143, 299), (144, 301), (146, 305), (147, 311), (148, 315), (149, 317), (819, 670), (433, 655), (440, 657), (769, 0)],
  [(695, 1019), (709, 1023), (721, 1027), (725, 1031), (731, 1035), (742, 1039), (747, 1043), (748, 1049), (749, 1051), (750, 1053), (751, 0)],
  [(690, 1019), (696, 1023), (697, 1027), (698, 1031), (699, 1035), (700, 1039), (701, 1043), (702, 1049), (703, 1051), (704, 1053), (751, 0)],
  [(680, 1019), (681, 1023), (682, 1027), (683, 1031), (684, 1035), (685, 1039), (686, 1043), (687, 1049), (688, 1051), (689, 1053), (751, 0)],
  [(817, 295), (821, 1047), (822, 1021), (823, 1017), (756, 278), (755, 308), (125, 0)],
  [(810, 677), (817, 295), (756, 282), (820, 674), (132, 281), (144, 301), (146, 305), (147, 311), (148, 315), (422, 647), (441, 657), (465, 665), (473, 667), (479, 671), (488, 685), (489, 689), (765, 0)],
  [(810, 677), (817, 295), (107, 277), (116, 279), (132, 281), (143, 299), (144, 301), (146, 305), (147, 311), (825, 678), (424, 647), (443, 657), (481, 671), (487, 675), (781, 0)],
  [(691, 1019), (705, 1023), (710, 1027), (711, 1031), (712, 1035), (713, 1039), (714, 1043), (715, 1049), (716, 1051), (717, 1053), (751, 0)],
  [(827, 1025), (737, 1037), (743, 1041), (824, 0)],
  [(694, 1019), (708, 1023), (720, 1027), (724, 1031), (728, 1035), (741, 1039), (743, 1043), (744, 1049), (745, 1051), (746, 1053), (751, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(827, 1025), (829, 1041), (826, 283), (824, 0)],
  [(790, 681), (810, 677), (817, 295), (111, 277), (124, 279), (137, 281), (182, 299), (188, 301), (201, 305), (204, 311), (819, 670), (433, 655), (440, 657), (769, 0)],
  [(422, 647), (441, 657), (457, 661), (465, 665), (473, 667), (479, 671), (487, 679), (488, 685), (489, 689), (767, 0)],
  [(826, 283), (830, 1036), (828, 1043), (693, 1019), (707, 1023), (719, 1027), (723, 1031), (736, 1039), (738, 1049), (739, 1051), (740, 1053), (751, 0)],
  [(817, 295), (826, 283), (833, 1034), (756, 278), (692, 1019), (706, 1023), (718, 1027), (722, 1031), (727, 1039), (729, 1043), (730, 1045), (732, 1049), (733, 1051), (734, 1053), (106, 277), (125, 309), (787, 2), (4, 21), (8, 45), (783, 0)],
  [(1, 9), (3, 17), (7, 43), (834, 0)],
  [(821, 1047), (361, 619), (362, 621), (367, 639), (369, 643), (786, 0)],
  [(821, 1047), (386, 619), (392, 621), (410, 639), (412, 643), (786, 0)],
  [(334, 599), (382, 617), (409, 635), (785, 0)],
  [(375, 619), (376, 621), (782, 0)],
  [(782, 618), (839, 617), (328, 599), (385, 635), (754, 0)],
  [(836, 613), (837, 637), (838, 643), (839, 617), (840, 620), (329, 599), (391, 635), (785, 0)],
  [(327, 599), (343, 609), (360, 613), (370, 617), (371, 621), (372, 629), (373, 635), (374, 637), (754, 0)],
  [(129, 279), (149, 283), (159, 287), (177, 297), (198, 303), (206, 307), (214, 313), (218, 319), (219, 321), (756, 0)],
  [(832, 675), (113, 277), (128, 279), (205, 307), (820, 0)],
  [(842, 615), (782, 630), (331, 599), (365, 613), (379, 617), (404, 635), (405, 637), (754, 0)],
  [(821, 1047), (842, 615), (845, 608), (348, 631), (351, 639), (786, 0)],
  [(328, 599), (345, 609), (361, 613), (375, 617), (383, 621), (384, 629), (385, 635), (386, 637), (754, 0)],
  [(810, 677), (832, 675), (424, 647), (443, 657), (459, 661), (467, 665), (475, 667), (481, 671), (494, 685), (495, 689), (772, 0)],
  [(790, 681), (810, 677), (817, 295), (832, 675), (843, 317), (848, 679), (769, 654), (430, 661), (431, 665), (432, 667), (435, 689), (767, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(832, 675), (848, 679), (849, 656), (437, 661), (438, 665), (447, 689), (812, 803), (816, 0)],
  [(790, 681), (810, 677), (817, 295), (832, 675), (843, 317), (848, 679), (415, 655), (416, 657), (769, 0)],
  [(790, 681), (810, 677), (817, 295), (832, 675), (843, 317), (848, 679), (851, 647), (769, 654), (433, 671), (434, 685), (849, 0)],
  [(112, 277), (127, 279), (139, 281), (175, 297), (184, 299), (190, 301), (196, 303), (202, 305), (213, 315), (215, 319), (216, 321), (851, 647), (852, 656), (440, 671), (445, 685), (850, 0)],
  [(832, 675), (848, 679), (416, 647), (437, 661), (438, 665), (440, 671), (445, 685), (447, 689), (812, 803), (816, 0)],
  [(843, 317), (853, 313), (115, 279), (132, 283), (133, 287), (134, 297), (135, 299), (136, 303), (137, 307), (138, 309), (140, 321), (757, 0)],
  [(843, 317), (853, 313), (121, 279), (144, 283), (155, 287), (170, 297), (180, 299), (187, 303), (188, 307), (189, 309), (191, 321), (757, 0)],
  [(832, 675), (843, 317), (848, 679), (853, 313), (844, 315), (831, 307), (756, 282), (826, 0)],
  [(854, 657), (855, 281), (856, 301), (857, 286), (108, 277), (154, 299), (157, 305), (158, 315), (852, 0)],
  [(333, 599), (352, 609), (368, 613), (381, 617), (393, 621), (402, 629), (408, 635), (411, 637), (754, 0)],
  [(842, 615), (847, 619), (859, 641), (340, 607), (350, 609), (358, 611), (391, 621), (396, 627), (400, 629), (404, 631), (406, 633), (409, 643), (782, 0)],
  [(332, 599), (349, 609), (366, 613), (380, 617), (390, 621), (399, 629), (406, 635), (407, 637), (754, 0)],
  [(847, 619), (859, 641), (861, 633), (337, 607), (344, 609), (355, 611), (376, 621), (377, 627), (378, 629), (382, 643), (845, 0)],
  [(334, 599), (353, 609), (369, 613), (382, 617), (394, 621), (403, 629), (409, 635), (412, 637), (754, 0)],
  [(847, 619), (859, 641), (861, 633), (863, 643), (706, 1023), (718, 1027), (722, 1031), (726, 1037), (727, 1039), (729, 1043), (732, 1049), (733, 1051), (734, 1053), (735, 1055), (846, 0)],
  [(33, 47), (42, 53), (57, 57), (68, 61), (73, 65), (78, 69), (83, 77), (84, 79), (85, 83), (86, 85), (87, 89), (758, 0)],
  [(790, 681), (810, 677), (832, 675), (848, 679), (854, 657), (865, 71), (414, 645), (421, 647), (433, 655), (451, 659), (456, 661), (463, 663), (464, 665), (472, 667), (483, 683), (484, 685), (485, 687), (486, 689), (784, 0)],
  [(832, 675), (848, 679), (812, 803), (816, 0)],
  [(854, 657), (855, 281), (856, 301), (108, 277), (117, 279), (153, 297), (154, 299), (156, 303), (157, 305), (158, 315), (160, 319), (161, 321), (852, 0)],
  [(810, 677), (817, 295), (832, 675), (843, 317), (848, 679), (853, 313), (854, 657), (855, 281), (856, 301), (868, 287), (858, 278), (844, 315), (106, 277), (120, 299), (123, 305), (126, 311), (781, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(843, 317), (853, 313), (868, 287), (126, 279), (147, 283), (174, 297), (183, 299), (195, 303), (204, 307), (209, 309), (212, 321), (757, 0)],
  [(843, 317), (853, 313), (868, 287), (858, 318), (150, 283), (185, 299), (207, 307), (210, 309), (757, 0)],
  [(790, 681), (810, 677), (832, 675), (848, 679), (854, 657), (427, 647), (434, 655), (452, 659), (461, 661), (470, 665), (484, 671), (498, 683), (500, 687), (501, 689), (752, 0)],
  [(848, 679), (854, 657), (872, 685), (417, 647), (448, 661), (449, 665), (450, 667), (451, 671), (453, 689), (767, 0)],
  [(128, 279), (176, 297), (197, 303), (217, 321), (871, 0)],
  [(810, 677), (817, 295), (853, 313), (854, 657), (855, 281), (856, 301), (868, 287), (870, 311), (872, 685), (874, 315), (867, 660), (765, 666), (455, 0)],
  [(330, 599), (347, 609), (363, 613), (377, 617), (387, 621), (395, 629), (396, 635), (397, 637), (754, 0)],
  [(848, 679), (854, 657), (872, 685), (415, 647), (430, 661), (431, 665), (432, 667), (433, 671), (435, 689), (767, 0)],
  [(810, 677), (817, 295), (832, 675), (843, 317), (853, 313), (854, 657), (855, 281), (856, 301), (868, 287), (870, 311), (874, 315), (110, 277), (171, 297), (181, 299), (192, 305), (199, 319), (200, 321), (781, 0)],
  [(34, 47), (43, 53), (58, 57), (69, 61), (74, 65), (79, 69), (88, 77), (89, 79), (90, 83), (91, 85), (92, 89), (758, 0)],
  [(607, 969), (622, 973), (623, 977), (624, 981), (625, 993), (626, 997), (627, 1003), (628, 1005), (629, 1011), (763, 0)],
  [(325, 599), (335, 609), (336, 613), (337, 617), (338, 621), (339, 629), (340, 635), (341, 637), (754, 0)],
  [(609, 969), (630, 973), (636, 977), (637, 981), (638, 993), (639, 997), (640, 1003), (641, 1005), (642, 1011), (763, 0)],
  [(124, 279), (173, 297), (193, 303), (208, 321), (871, 0)],
  [(879, 75), (883, 307), (114, 277), (203, 305), (220, 319), (866, 671), (875, 0)],
  [(810, 677), (817, 295), (853, 313), (854, 657), (855, 281), (856, 301), (868, 287), (870, 311), (872, 685), (874, 315), (879, 75), (883, 307), (884, 321), (866, 671), (867, 660), (878, 303), (455, 667), (869, 296), (109, 277), (172, 305), (765, 0)],
  [(130, 279), (178, 297), (199, 303), (220, 321), (871, 0)],
  [(790, 681), (810, 677), (832, 675), (848, 679), (854, 657), (873, 659), (877, 655), (880, 971), (418, 661), (421, 671), (426, 683), (428, 687), (766, 0)],
  [(886, 319), (426, 647), (469, 665), (499, 689), (885, 0)],
  [(790, 681), (810, 677), (832, 675), (848, 679), (854, 657), (873, 659), (877, 655), (880, 971), (888, 683), (454, 661), (464, 671), (471, 687), (766, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(790, 681), (810, 677), (832, 675), (848, 679), (854, 657), (873, 659), (877, 655), (879, 75), (880, 971), (886, 319), (888, 683), (889, 665), (866, 671), (885, 688), (462, 661), (502, 687), (766, 0)],
  [(614, 969), (632, 973), (644, 977), (650, 981), (659, 993), (660, 997), (661, 1003), (662, 1005), (663, 1011), (763, 0)],
  [(598, 969), (599, 973), (600, 977), (601, 981), (602, 993), (603, 997), (604, 1003), (605, 1005), (606, 1011), (763, 0)],
  [(891, 991), (892, 967), (887, 647), (890, 0)],
  [(634, 973), (665, 993), (675, 1003), (763, 0)],
  [(612, 969), (649, 989), (651, 995), (652, 1007), (653, 1011), (893, 0)],
  [(895, 981), (613, 969), (631, 973), (643, 977), (654, 993), (655, 997), (656, 1003), (657, 1005), (658, 1011), (763, 0)],
  [(895, 981), (615, 969), (633, 973), (645, 977), (664, 993), (667, 997), (668, 1003), (669, 1005), (670, 1011), (763, 0)],
  [(895, 981), (896, 989), (897, 995), (893, 1006), (646, 977), (671, 997), (677, 1005), (894, 0)],
  [(29, 47), (40, 53), (47, 57), (48, 61), (49, 65), (50, 69), (51, 77), (52, 79), (53, 83), (54, 85), (55, 89), (758, 0)],
  [(817, 295), (843, 317), (853, 313), (868, 287), (874, 315), (883, 307), (886, 319), (221, 465), (223, 469), (225, 473), (228, 485), (229, 489), (230, 493), (231, 495), (760, 0)],
  [(229, 463), (248, 467), (265, 471), (280, 475), (291, 479), (296, 483), (305, 487), (308, 491), (309, 493), (310, 497), (311, 499), (312, 503), (761, 0)],
  [(817, 295), (843, 317), (853, 313), (868, 287), (874, 315), (883, 307), (886, 319), (901, 489), (151, 283), (179, 297), (200, 303), (211, 309), (780, 0)],
  [(817, 295), (843, 317), (853, 313), (868, 287), (874, 315), (883, 307), (886, 319), (901, 489), (902, 321), (826, 283), (857, 278), (780, 308), (125, 0)],
  [(895, 981), (901, 489), (608, 973), (610, 977), (616, 997), (618, 1001), (619, 1003), (768, 0)],
  [(895, 981), (901, 489), (904, 969), (898, 1010), (635, 973), (647, 977), (672, 997), (674, 1001), (676, 1003), (768, 0)],
  [(620, 969), (678, 1011), (898, 0)],
  [(232, 463), (250, 467), (267, 471), (282, 475), (293, 479), (299, 483), (307, 487), (314, 491), (319, 493), (320, 497), (322, 499), (324, 503), (761, 0)],
  [(907, 501), (227, 463), (244, 467), (261, 471), (276, 475), (284, 479), (285, 483), (286, 487), (287, 491), (288, 497), (289, 499), (775, 0)],
  [(906, 1005), (907, 501), (908, 477), (222, 463), (233, 465), (242, 469), (243, 473), (245, 483), (246, 485), (247, 487), (249, 493), (251, 503), (905, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(907, 501), (909, 467), (221, 463), (234, 471), (235, 475), (236, 479), (237, 483), (238, 487), (239, 491), (240, 497), (241, 499), (775, 0)],
  [(906, 1005), (907, 501), (908, 477), (910, 465), (226, 463), (253, 469), (269, 473), (277, 483), (278, 485), (279, 487), (281, 493), (283, 503), (905, 0)],
  [(907, 501), (909, 467), (911, 475), (223, 463), (252, 471), (254, 479), (255, 483), (256, 487), (257, 491), (258, 497), (259, 499), (775, 0)],
  [(906, 1005), (907, 501), (908, 477), (910, 465), (912, 469), (224, 463), (260, 473), (262, 483), (263, 485), (264, 487), (266, 493), (268, 503), (905, 0)],
  [(907, 501), (909, 467), (911, 475), (913, 471), (225, 463), (270, 479), (271, 483), (272, 487), (273, 491), (274, 497), (275, 499), (775, 0)],
  [(907, 501), (909, 467), (911, 475), (913, 471), (228, 463), (290, 479), (295, 483), (301, 487), (302, 491), (303, 497), (304, 499), (775, 0)],
  [(906, 1005), (907, 501), (908, 477), (909, 467), (910, 465), (911, 475), (912, 469), (913, 471), (914, 473), (915, 485), (905, 492), (292, 479), (313, 491), (316, 495), (317, 497), (318, 499), (762, 0)],
  [(907, 501), (909, 467), (911, 475), (913, 471), (916, 502), (294, 479), (315, 491), (321, 497), (323, 499), (775, 0)],
  [(853, 313), (868, 287), (880, 971), (882, 975), (883, 307), (886, 319), (891, 991), (892, 967), (896, 989), (897, 995), (906, 1005), (910, 465), (912, 469), (914, 473), (915, 485), (917, 486), (306, 495), (902, 321), (903, 296), (119, 279), (142, 283), (779, 0)],
  [(817, 295), (843, 317), (853, 313), (865, 71), (868, 287), (874, 315), (879, 75), (883, 307), (886, 319), (899, 55), (38, 47), (66, 59), (100, 81), (773, 0)],
  [(37, 47), (45, 53), (60, 57), (71, 61), (76, 65), (81, 69), (94, 77), (96, 79), (100, 83), (101, 85), (102, 89), (758, 0)],
  [(920, 81), (758, 88), (759, 86), (105, 0)],
  [(920, 81), (36, 47), (44, 53), (59, 57), (70, 61), (75, 65), (80, 69), (93, 77), (97, 83), (98, 85), (99, 87), (759, 0)],
  [(611, 969), (648, 1011), (898, 0)],
  [(853, 313), (868, 287), (880, 971), (882, 975), (883, 307), (886, 319), (891, 991), (892, 967), (896, 989), (897, 995), (906, 1005), (923, 979), (119, 279), (142, 283), (171, 303), (179, 321), (779, 0)],
  [(617, 969), (673, 1011), (898, 0)],
  [(131, 279), (151, 283), (179, 297), (186, 299), (200, 303), (900, 0)],
  [(925, 999), (618, 1001), (621, 1007), (924, 0)],
  [(922, 79), (39, 47), (46, 53), (61, 57), (72, 61), (77, 65), (82, 69), (95, 77), (103, 83), (104, 85), (921, 0)],
  [(920, 81), (928, 87), (31, 47), (41, 53), (56, 57), (62, 61), (63, 65), (64, 69), (65, 77), (66, 83), (67, 85), (759, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(817, 295), (843, 317), (853, 313), (865, 71), (868, 287), (874, 315), (879, 75), (883, 307), (886, 319), (899, 55), (920, 81), (929, 59), (122, 279), (145, 283), (171, 297), (181, 299), (194, 309), (200, 321), (773, 0)],
  [(876, 627), (881, 607), (706, 1023), (718, 1027), (722, 1031), (726, 1037), (727, 1039), (729, 1043), (732, 1049), (733, 1051), (734, 1053), (735, 1055), (864, 610), (862, 617), (860, 635), (326, 599), (359, 637), (754, 0)],
  [(842, 615), (859, 641), (876, 627), (881, 607), (354, 611), (364, 629), (365, 631), (836, 0)],
  [(853, 313), (868, 287), (880, 971), (882, 975), (883, 307), (886, 319), (891, 991), (892, 967), (896, 989), (897, 995), (906, 1005), (923, 979), (925, 999), (119, 279), (142, 283), (171, 303), (179, 321), (927, 969), (898, 1010), (674, 1001), (679, 1007), (779, 0)],
  [(895, 981), (896, 989), (901, 489), (906, 1005), (907, 501), (908, 477), (910, 465), (912, 469), (914, 473), (915, 485), (923, 979), (925, 999), (898, 1010), (635, 973), (647, 977), (666, 993), (672, 997), (674, 1001), (676, 1003), (679, 1007), (918, 482), (297, 493), (300, 503), (778, 0)],
  [(842, 615), (859, 641), (861, 633), (876, 627), (881, 607), (706, 1023), (718, 1027), (722, 1031), (726, 1037), (727, 1039), (732, 1049), (733, 1051), (734, 1053), (864, 620), (346, 609), (389, 631), (841, 0)],
  [(706, 1023), (718, 1027), (722, 1031), (726, 1037), (727, 1039), (732, 1049), (733, 1051), (935, 610), (932, 613), (342, 609), (356, 621), (931, 0)],
  [(821, 1047), (842, 615), (847, 619), (863, 643), (876, 627), (881, 607), (357, 611), (388, 621), (398, 631), (401, 639), (789, 0)],
  [(790, 681), (810, 677), (832, 675), (848, 679), (854, 657), (872, 685), (873, 659), (877, 655), (888, 683), (706, 1023), (718, 1027), (722, 1031), (726, 1037), (727, 1039), (729, 1043), (732, 1049), (733, 1051), (735, 1055), (788, 4), (937, 629), (11, 41), (936, 0)],
  [(790, 681), (810, 677), (832, 675), (848, 679), (854, 657), (872, 685), (873, 659), (877, 655), (888, 683), (938, 20), (788, 4), (9, 0)],
  [(817, 295), (843, 317), (853, 313), (868, 287), (874, 315), (883, 307), (886, 319), (901, 489), (910, 465), (912, 469), (914, 473), (915, 485), (923, 979), (925, 999), (933, 297), (131, 279), (151, 283), (186, 299), (200, 303), (926, 463), (934, 968), (618, 1001), (621, 1007), (918, 482), (297, 493), (298, 495), (760, 0)],
  [(843, 317), (853, 313), (868, 287), (874, 315), (883, 307), (886, 319), (933, 297), (940, 321), (0, 5), (2, 13), (5, 29), (6, 35), (835, 0)],
  [(692, 1019), (706, 1023), (718, 1027), (722, 1031), (727, 1039), (729, 1043), (730, 1045), (732, 1049), (733, 1051), (734, 1053), (939, 26), (13, 9), (19, 17), (20, 21), (23, 35), (24, 43), (783, 0)],
  [(817, 295), (843, 317), (853, 313), (868, 287), (874, 315), (879, 75), (883, 307), (886, 319), (933, 297), (940, 321), (941, 3), (866, 671), (826, 283), (833, 1034), (857, 278), (869, 646), (106, 277), (125, 309), (413, 645), (418, 661), (419, 663), (420, 665), (428, 687), (942, 44), (14, 9), (27, 35), (787, 0)],
  [(843, 317), (853, 313), (868, 287), (874, 315), (883, 307), (886, 319), (933, 297), (940, 321), (941, 3), (943, 12), (833, 1034), (15, 21), (16, 27), (17, 41), (18, 45), (706, 1023), (718, 1027), (722, 1031), (726, 1037), (727, 1039), (729, 1043), (732, 1049), (733, 1051), (735, 1055), (936, 628), (937, 0)],
  [(5, 3), (21, 21), (22, 27), (25, 41), (26, 45), (706, 1023), (718, 1027), (722, 1031), (726, 1037), (727, 1039), (729, 1043), (732, 1049), (733, 1051), (735, 1055), (936, 628), (937, 0)],
  [(843, 317), (853, 313), (868, 287), (874, 315), (879, 75), (883, 307), (886, 319), (933, 297), (940, 321), (941, 3), (866, 671), (833, 1034), (869, 646), (945, 29), (413, 645), (418, 661), (419, 663), (420, 665), (428, 687), (944, 4), (9, 21), (10, 27), (12, 45), (938, 0)],
  [(817, 295), (843, 317), (856, 301), (874, 315), (879, 75), (886, 319), (899, 55), (920, 81), (922, 79), (929, 59), (933, 297), (940, 321), (946, 302), (110, 277), (122, 279), (145, 283), (181, 299), (194, 309), (930, 46), (919, 83), (28, 53), (30, 57), (32, 69), (35, 77), (774, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 870 then (if i < 830 then (if i < 810 then hintsAtPart0[i-790]?.getD [] else hintsAtPart1[i-810]?.getD []) else (if i < 850 then hintsAtPart2[i-830]?.getD [] else hintsAtPart3[i-850]?.getD [])) else (if i < 910 then (if i < 890 then hintsAtPart4[i-870]?.getD [] else hintsAtPart5[i-890]?.getD []) else (if i < 930 then hintsAtPart6[i-910]?.getD [] else hintsAtPart7[i-930]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (790+i)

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
theorem allSeedsChunk768 : (List.range' 768 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk784 : (List.range' 784 6).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 790) : testSeed i = true := by
  have partition : List.range 790 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 16) ++ (List.range' 576 16) ++ (List.range' 592 16) ++ (List.range' 608 16) ++ (List.range' 624 16) ++ (List.range' 640 16) ++ (List.range' 656 16) ++ (List.range' 672 16) ++ (List.range' 688 16) ++ (List.range' 704 16) ++ (List.range' 720 16) ++ (List.range' 736 16) ++ (List.range' 752 16) ++ (List.range' 768 16) ++ (List.range' 784 6) := by decide +kernel
  have all : (List.range 790).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528, allSeedsChunk544, allSeedsChunk560, allSeedsChunk576, allSeedsChunk592, allSeedsChunk608, allSeedsChunk624, allSeedsChunk640, allSeedsChunk656, allSeedsChunk672, allSeedsChunk688, allSeedsChunk704, allSeedsChunk720, allSeedsChunk736, allSeedsChunk752, allSeedsChunk768, allSeedsChunk784]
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
theorem allRupChunk156 : (List.range' 156 2).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 158) : testRup i = true := by
  have partition : List.range 158 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 12) ++ (List.range' 144 12) ++ (List.range' 156 2) := by decide +kernel
  have all : (List.range 158).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132, allRupChunk144, allRupChunk156]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 790 947 allSeeds
  · intro j lo hi
    have check := allRup (j-790) (by omega)
    have e : 790+(j-790) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29533_aux

theorem PEqualNP.Outside.L_lib_29533 :
    let N : List (List ℕ) := [[11, 12], [2, 13], [3, 14], [4, 15], [16, 17], [6, 18], [7, 8], [8, 19], [20, 21], [0, 10], [0, 22], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6, 17], [5, 6], [6, 7], [8, 9], [9, 10, 21], [9, 10], [0, 1]]
    ∀ M : List (List ℕ), M.length = 23 →
      (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 12 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29533_aux.verified M hM
