import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29700_aux
def base : List (List ℕ) := [[1, 3], [2, 8], [0, 13], [1, 4], [2, 5], [1, 6], [2, 7], [1, 2], [2, 9], [0, 10], [2, 11], [0, 12], [0, 2], [0, 14], [1, 15], [0, 1]]
def n : ℕ := 16
def s : ℕ := 2
def t : ℕ := 3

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
  [9, 15],
  [9, 17],
  [9, 19],
  [9, 21],
  [9, 23],
  [9, 25],
  [9, 27],
  [9, 29],
  [9, 31],
  [11, 15],
  [11, 17],
  [11, 19],
  [11, 21],
  [11, 23],
  [11, 25],
  [11, 27],
  [11, 29],
  [11, 31],
  [13, 17],
  [13, 19]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [13, 21],
  [13, 23],
  [13, 25],
  [13, 27],
  [13, 29],
  [13, 31],
  [15, 17],
  [15, 19],
  [15, 21],
  [15, 23],
  [15, 25],
  [15, 27],
  [15, 29],
  [15, 31],
  [17, 19],
  [17, 21],
  [17, 23],
  [17, 25],
  [17, 27],
  [17, 29]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [17, 31],
  [19, 21],
  [19, 23],
  [19, 25],
  [19, 27],
  [19, 29],
  [19, 31],
  [21, 23],
  [21, 25],
  [21, 27],
  [21, 29],
  [21, 31],
  [23, 25],
  [23, 27],
  [23, 29],
  [23, 31],
  [25, 27],
  [25, 29],
  [25, 31],
  [27, 29]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [27, 31],
  [33, 45],
  [33, 47],
  [33, 51],
  [33, 53],
  [33, 55],
  [33, 57],
  [33, 59],
  [33, 61],
  [33, 63],
  [41, 59],
  [41, 61],
  [43, 59],
  [43, 61],
  [45, 59],
  [45, 61],
  [45, 63],
  [47, 59],
  [47, 61],
  [47, 63]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [51, 59],
  [51, 61],
  [51, 63],
  [53, 59],
  [53, 61],
  [53, 63],
  [55, 59],
  [55, 61],
  [55, 63],
  [57, 59],
  [57, 61],
  [57, 63],
  [59, 63],
  [225, 249],
  [225, 251],
  [225, 253],
  [241, 251],
  [241, 253],
  [243, 251],
  [243, 253]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [245, 251],
  [245, 253],
  [247, 251],
  [247, 253],
  [249, 251],
  [249, 253],
  [257, 269],
  [257, 271],
  [257, 277],
  [257, 279],
  [257, 281],
  [257, 283],
  [257, 285],
  [257, 287],
  [269, 277],
  [271, 277],
  [277, 279],
  [277, 281],
  [277, 283],
  [277, 285]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [277, 287],
  [279, 283],
  [279, 285],
  [279, 287],
  [281, 283],
  [281, 285],
  [281, 287],
  [291, 293],
  [291, 311],
  [291, 313],
  [291, 315],
  [293, 295],
  [293, 297],
  [293, 299],
  [293, 305],
  [293, 311],
  [295, 311],
  [295, 313],
  [295, 315],
  [297, 311]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [297, 313],
  [297, 315],
  [299, 301],
  [299, 311],
  [299, 313],
  [299, 315],
  [301, 305],
  [301, 319],
  [305, 311],
  [305, 313],
  [305, 315],
  [311, 313],
  [311, 315],
  [321, 333],
  [321, 335],
  [321, 339],
  [321, 345],
  [321, 347],
  [321, 349],
  [321, 351]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [333, 345],
  [335, 345],
  [339, 345],
  [345, 347],
  [345, 349],
  [345, 351],
  [355, 357],
  [355, 383],
  [357, 359],
  [357, 361],
  [357, 363],
  [357, 369],
  [357, 373],
  [359, 383],
  [361, 383],
  [363, 383],
  [369, 383],
  [373, 383],
  [387, 393],
  [387, 395]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [387, 397],
  [387, 399],
  [387, 401],
  [387, 403],
  [387, 405],
  [387, 407],
  [387, 411],
  [387, 413],
  [387, 415],
  [485, 487],
  [485, 489],
  [485, 491],
  [485, 493],
  [485, 495],
  [485, 497],
  [485, 499],
  [487, 497],
  [487, 499],
  [487, 501],
  [487, 503]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [487, 505],
  [489, 497],
  [489, 499],
  [489, 501],
  [489, 503],
  [489, 505],
  [491, 497],
  [491, 499],
  [491, 501],
  [491, 503],
  [491, 505],
  [493, 497],
  [493, 499],
  [493, 501],
  [493, 503],
  [493, 505],
  [495, 497],
  [495, 499],
  [495, 501],
  [495, 503]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [495, 505],
  [497, 499],
  [497, 501],
  [497, 503],
  [497, 505],
  [499, 501],
  [499, 503],
  [499, 505],
  [248, 250, 252],
  [250, 252],
  [486, 488, 490, 492, 494, 496, 498, 500, 502],
  [8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 414],
  [8, 10, 12, 14, 16, 18, 26, 28, 292, 310, 312, 318],
  [8, 10, 12, 14, 16, 18, 20, 22, 26, 28, 356, 382],
  [224, 240, 242, 244, 246, 248, 484, 496, 498, 500, 502, 504],
  [58, 60, 62, 486, 488, 490, 492, 494, 498, 500, 502, 504],
  [26, 28, 32, 40, 42, 44, 46, 50, 52, 54, 56, 62],
  [8, 10, 12, 14, 16, 18, 20, 22, 24, 28, 30, 410],
  [224, 386, 484],
  [268, 270, 276, 278, 280, 282, 284, 286, 486, 488, 490, 496]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [8, 10, 12, 14, 16, 26, 28, 30, 256, 276, 278, 280],
  [486, 488, 490, 492, 494, 496, 498],
  [276, 282, 284, 286, 486, 488, 490, 492, 494, 496, 502, 504],
  [8, 10, 12, 14, 18, 20, 22, 24, 28, 30, 32, 58, 400, 410],
  [44, 46, 50, 52, 54, 56, 58, 60, 62, 486, 488, 490],
  [268, 270, 280, 282, 284, 286, 290, 294, 296, 298, 304, 310, 486, 488, 490, 496, 500, 502],
  [8, 10, 12, 14, 16, 18, 22, 24, 28, 30, 292, 314, 404, 410],
  [268, 270, 278, 280, 282, 284, 286, 290, 294, 296, 298, 304, 332, 334, 338, 344, 346, 348, 350, 486, 488, 490, 496, 500],
  [268, 270, 278, 282, 284, 286, 290, 294, 296, 298, 304, 312, 332, 334, 338, 346, 348, 350, 354, 358, 360, 362, 368, 372, 486, 488, 490, 496, 500, 504],
  [8, 10, 12, 14, 16, 18, 20, 24, 28, 30, 320, 346, 406, 410],
  [8, 10, 12, 14, 16, 20, 22, 24, 28, 30, 256, 282, 402, 410],
  [8, 10, 28, 30, 32, 44, 46, 50, 52, 54, 56, 58],
  [8, 10, 12, 14, 16, 18, 20, 26, 28, 30, 320, 344],
  [8, 10, 14, 16, 18, 28, 30, 292, 300, 310, 312, 314],
  [8, 10, 14, 16, 18, 20, 22, 24, 28, 30, 396, 410],
  [8, 10, 16, 18, 20, 22, 24, 28, 30, 396, 398, 410],
  [14, 16, 18, 20, 22, 24, 28, 30, 392, 394, 396, 410],
  [8, 10, 12, 14, 16, 18, 20, 22, 24, 410, 412, 414],
  [251, 484, 496, 498, 500, 502, 504],
  [484, 496, 498, 500, 502, 504]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [496, 498, 500, 502, 504],
  [29, 414, 410, 412],
  [51, 498, 504, 500, 502],
  [28, 44, 50, 46, 32, 52, 54, 56, 58, 62, 42, 40],
  [387, 29],
  [225],
  [485],
  [58, 62, 486, 488, 490, 492, 494, 498, 500, 502],
  [27],
  [62, 486, 488, 490, 492, 494, 498, 500, 502],
  [10, 8, 50, 44, 46, 32, 52, 54, 56, 58],
  [11],
  [16, 22, 20, 18, 14, 24],
  [503],
  [9],
  [494, 486, 498, 30, 488, 492, 490],
  [495],
  [505, 30],
  [30, 496, 498],
  [31]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [498],
  [63],
  [283, 14, 16, 12],
  [19],
  [257],
  [16, 14, 278, 276, 280],
  [58, 50, 20, 24, 22, 12, 14],
  [50, 20, 24, 22, 12, 14],
  [14, 280, 276, 278],
  [15],
  [20, 22, 24],
  [279],
  [276, 282],
  [311, 24, 22, 12, 16],
  [315, 282],
  [21],
  [347, 16, 12],
  [305, 16],
  [299, 16],
  [312, 310, 16, 292, 314, 12]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [313, 346, 282, 344, 350, 348, 338, 334, 332],
  [311, 346, 282, 344, 350, 348, 338, 334, 332],
  [24, 282],
  [291, 16, 12],
  [293, 282],
  [310, 282],
  [344, 282],
  [355, 16, 22, 12],
  [357, 282],
  [282],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD []))) else (if i < 240 then (if i < 200 then (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD []) else (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD [])) else (if i < 280 then (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD []) else (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD []))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 4, 7),
  (1, 0, 4, 8),
  (1, 0, 4, 9),
  (1, 0, 4, 10),
  (1, 0, 4, 11),
  (1, 0, 4, 12),
  (1, 0, 4, 13),
  (1, 0, 4, 14),
  (1, 0, 4, 15),
  (1, 0, 5, 7),
  (1, 0, 5, 8),
  (1, 0, 5, 9),
  (1, 0, 5, 10),
  (1, 0, 5, 11),
  (1, 0, 5, 12),
  (1, 0, 5, 13),
  (1, 0, 5, 14),
  (1, 0, 5, 15),
  (1, 0, 6, 8),
  (1, 0, 6, 9)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 6, 10),
  (1, 0, 6, 11),
  (1, 0, 6, 12),
  (1, 0, 6, 13),
  (1, 0, 6, 14),
  (1, 0, 6, 15),
  (1, 0, 7, 8),
  (1, 0, 7, 9),
  (1, 0, 7, 10),
  (1, 0, 7, 11),
  (1, 0, 7, 12),
  (1, 0, 7, 13),
  (1, 0, 7, 14),
  (1, 0, 7, 15),
  (1, 0, 8, 9),
  (1, 0, 8, 10),
  (1, 0, 8, 11),
  (1, 0, 8, 12),
  (1, 0, 8, 13),
  (1, 0, 8, 14)
]

def keysAtPart2 : Array (Key) := #[
  (1, 0, 8, 15),
  (1, 0, 9, 10),
  (1, 0, 9, 11),
  (1, 0, 9, 12),
  (1, 0, 9, 13),
  (1, 0, 9, 14),
  (1, 0, 9, 15),
  (1, 0, 10, 11),
  (1, 0, 10, 12),
  (1, 0, 10, 13),
  (1, 0, 10, 14),
  (1, 0, 10, 15),
  (1, 0, 11, 12),
  (1, 0, 11, 13),
  (1, 0, 11, 14),
  (1, 0, 11, 15),
  (1, 0, 12, 13),
  (1, 0, 12, 14),
  (1, 0, 12, 15),
  (1, 0, 13, 14)
]

def keysAtPart3 : Array (Key) := #[
  (1, 0, 13, 15),
  (1, 1, 0, 6),
  (1, 1, 0, 7),
  (1, 1, 0, 9),
  (1, 1, 0, 10),
  (1, 1, 0, 11),
  (1, 1, 0, 12),
  (1, 1, 0, 13),
  (1, 1, 0, 14),
  (1, 1, 0, 15),
  (1, 1, 4, 13),
  (1, 1, 4, 14),
  (1, 1, 5, 13),
  (1, 1, 5, 14),
  (1, 1, 6, 13),
  (1, 1, 6, 14),
  (1, 1, 6, 15),
  (1, 1, 7, 13),
  (1, 1, 7, 14),
  (1, 1, 7, 15)
]

def keysAtPart4 : Array (Key) := #[
  (1, 1, 9, 13),
  (1, 1, 9, 14),
  (1, 1, 9, 15),
  (1, 1, 10, 13),
  (1, 1, 10, 14),
  (1, 1, 10, 15),
  (1, 1, 11, 13),
  (1, 1, 11, 14),
  (1, 1, 11, 15),
  (1, 1, 12, 13),
  (1, 1, 12, 14),
  (1, 1, 12, 15),
  (1, 1, 13, 15),
  (1, 7, 0, 12),
  (1, 7, 0, 13),
  (1, 7, 0, 14),
  (1, 7, 8, 13),
  (1, 7, 8, 14),
  (1, 7, 9, 13),
  (1, 7, 9, 14)
]

def keysAtPart5 : Array (Key) := #[
  (1, 7, 10, 13),
  (1, 7, 10, 14),
  (1, 7, 11, 13),
  (1, 7, 11, 14),
  (1, 7, 12, 13),
  (1, 7, 12, 14),
  (1, 8, 0, 6),
  (1, 8, 0, 7),
  (1, 8, 0, 10),
  (1, 8, 0, 11),
  (1, 8, 0, 12),
  (1, 8, 0, 13),
  (1, 8, 0, 14),
  (1, 8, 0, 15),
  (1, 8, 6, 10),
  (1, 8, 7, 10),
  (1, 8, 10, 11),
  (1, 8, 10, 12),
  (1, 8, 10, 13),
  (1, 8, 10, 14)
]

def keysAtPart6 : Array (Key) := #[
  (1, 8, 10, 15),
  (1, 8, 11, 13),
  (1, 8, 11, 14),
  (1, 8, 11, 15),
  (1, 8, 12, 13),
  (1, 8, 12, 14),
  (1, 8, 12, 15),
  (1, 9, 1, 2),
  (1, 9, 1, 11),
  (1, 9, 1, 12),
  (1, 9, 1, 13),
  (1, 9, 2, 3),
  (1, 9, 2, 4),
  (1, 9, 2, 5),
  (1, 9, 2, 8),
  (1, 9, 2, 11),
  (1, 9, 3, 11),
  (1, 9, 3, 12),
  (1, 9, 3, 13),
  (1, 9, 4, 11)
]

def keysAtPart7 : Array (Key) := #[
  (1, 9, 4, 12),
  (1, 9, 4, 13),
  (1, 9, 5, 6),
  (1, 9, 5, 11),
  (1, 9, 5, 12),
  (1, 9, 5, 13),
  (1, 9, 6, 8),
  (1, 9, 6, 15),
  (1, 9, 8, 11),
  (1, 9, 8, 12),
  (1, 9, 8, 13),
  (1, 9, 11, 12),
  (1, 9, 11, 13),
  (1, 10, 0, 6),
  (1, 10, 0, 7),
  (1, 10, 0, 9),
  (1, 10, 0, 12),
  (1, 10, 0, 13),
  (1, 10, 0, 14),
  (1, 10, 0, 15)
]

def keysAtPart8 : Array (Key) := #[
  (1, 10, 6, 12),
  (1, 10, 7, 12),
  (1, 10, 9, 12),
  (1, 10, 12, 13),
  (1, 10, 12, 14),
  (1, 10, 12, 15),
  (1, 11, 1, 2),
  (1, 11, 1, 15),
  (1, 11, 2, 3),
  (1, 11, 2, 4),
  (1, 11, 2, 5),
  (1, 11, 2, 8),
  (1, 11, 2, 10),
  (1, 11, 3, 15),
  (1, 11, 4, 15),
  (1, 11, 5, 15),
  (1, 11, 8, 15),
  (1, 11, 10, 15),
  (1, 12, 1, 4),
  (1, 12, 1, 5)
]

def keysAtPart9 : Array (Key) := #[
  (1, 12, 1, 6),
  (1, 12, 1, 7),
  (1, 12, 1, 8),
  (1, 12, 1, 9),
  (1, 12, 1, 10),
  (1, 12, 1, 11),
  (1, 12, 1, 13),
  (1, 12, 1, 14),
  (1, 12, 1, 15),
  (1, 15, 2, 3),
  (1, 15, 2, 4),
  (1, 15, 2, 5),
  (1, 15, 2, 6),
  (1, 15, 2, 7),
  (1, 15, 2, 8),
  (1, 15, 2, 9),
  (1, 15, 3, 8),
  (1, 15, 3, 9),
  (1, 15, 3, 10),
  (1, 15, 3, 11)
]

def keysAtPart10 : Array (Key) := #[
  (1, 15, 3, 12),
  (1, 15, 4, 8),
  (1, 15, 4, 9),
  (1, 15, 4, 10),
  (1, 15, 4, 11),
  (1, 15, 4, 12),
  (1, 15, 5, 8),
  (1, 15, 5, 9),
  (1, 15, 5, 10),
  (1, 15, 5, 11),
  (1, 15, 5, 12),
  (1, 15, 6, 8),
  (1, 15, 6, 9),
  (1, 15, 6, 10),
  (1, 15, 6, 11),
  (1, 15, 6, 12),
  (1, 15, 7, 8),
  (1, 15, 7, 9),
  (1, 15, 7, 10),
  (1, 15, 7, 11)
]

def keysAtPart11 : Array (Key) := #[
  (1, 15, 7, 12),
  (1, 15, 8, 9),
  (1, 15, 8, 10),
  (1, 15, 8, 11),
  (1, 15, 8, 12),
  (1, 15, 9, 10),
  (1, 15, 9, 11),
  (1, 15, 9, 12),
  (2, 28678, 0, 0),
  (2, 24582, 0, 0),
  (2, 61444, 0, 0),
  (2, 32773, 0, 0),
  (2, 39941, 0, 0),
  (2, 36869, 0, 0),
  (2, 7943, 0, 0),
  (2, 57604, 0, 0),
  (2, 40949, 0, 0),
  (2, 8197, 0, 0),
  (2, 7, 0, 0),
  (2, 65220, 0, 0)
]

def keysAtPart12 : Array (Key) := #[
  (2, 7685, 0, 0),
  (2, 64516, 0, 0),
  (2, 58884, 0, 0),
  (2, 8453, 0, 0),
  (2, 65476, 0, 0),
  (2, 62148, 0, 0),
  (2, 9221, 0, 0),
  (2, 64196, 0, 0),
  (2, 60100, 0, 0),
  (2, 10245, 0, 0),
  (2, 8709, 0, 0),
  (2, 16325, 0, 0),
  (2, 6149, 0, 0),
  (2, 15429, 0, 0),
  (2, 8261, 0, 0),
  (2, 8389, 0, 0),
  (2, 8309, 0, 0),
  (2, 57349, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 120 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)))) else (if i < 180 then (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))) else (if i < 220 then (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0)) else (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(94, 225), (96, 241), (98, 243), (100, 245), (102, 247), (104, 249), (234, 0)],
  [(258, 251), (229, 252), (95, 225), (97, 241), (99, 243), (101, 245), (103, 247), (105, 249), (234, 0)],
  [(259, 484), (189, 487), (190, 489), (191, 491), (192, 493), (193, 495), (230, 0)],
  [(7, 9), (16, 11), (24, 13), (32, 15), (39, 17), (45, 19), (50, 21), (54, 23), (57, 25), (257, 0)],
  [(80, 59), (81, 61), (82, 63), (260, 496), (196, 487), (201, 489), (206, 491), (211, 493), (216, 495), (235, 0)],
  [(236, 26), (6, 9), (15, 11), (60, 31), (251, 0)],
  [(186, 411), (187, 413), (188, 415), (261, 0)],
  [(93, 249), (94, 251), (95, 253), (228, 0)],
  [(189, 487), (190, 489), (191, 491), (192, 493), (193, 495), (194, 497), (195, 499), (241, 0)],
  [(265, 225), (266, 485), (241, 496), (238, 386), (224, 505), (264, 29), (235, 60), (262, 51), (68, 33), (71, 41), (73, 43), (75, 45), (78, 47), (84, 53), (87, 55), (90, 57), (263, 0)],
  [(265, 225), (266, 485), (6, 9), (15, 11), (23, 13), (31, 15), (38, 17), (44, 19), (49, 21), (53, 23), (56, 25), (59, 29), (60, 31), (238, 386), (237, 410), (186, 0)],
  [(265, 225), (266, 485), (268, 27), (267, 58), (238, 386), (67, 33), (70, 41), (72, 43), (74, 45), (77, 47), (80, 51), (83, 53), (86, 55), (89, 57), (264, 29), (236, 0)],
  [(265, 225), (266, 485), (268, 27), (238, 386), (188, 415), (264, 29), (251, 30), (25, 13), (33, 15), (40, 17), (46, 19), (51, 21), (55, 23), (58, 25), (231, 0)],
  [(265, 225), (266, 485), (9, 15), (10, 17), (11, 19), (12, 21), (13, 23), (14, 25), (16, 29), (17, 31), (238, 386), (178, 393), (179, 395), (180, 397), (186, 411), (256, 0)],
  [(265, 225), (266, 485), (268, 27), (271, 11), (238, 386), (178, 393), (179, 395), (180, 397), (186, 411), (188, 415), (264, 29), (256, 30), (8, 9), (25, 13), (231, 0)],
  [(199, 487), (204, 489), (209, 491), (214, 493), (219, 495), (223, 497), (226, 499), (241, 0)],
  [(0, 15), (1, 17), (2, 19), (3, 21), (4, 23), (5, 25), (272, 0)],
  [(265, 225), (266, 485), (271, 11), (273, 503), (274, 9), (241, 496), (238, 386), (222, 501), (224, 505), (264, 29), (269, 62), (262, 51), (69, 33), (76, 45), (79, 47), (85, 53), (88, 55), (91, 57), (92, 59), (251, 0)],
  [(266, 485), (273, 503), (216, 497), (217, 499), (218, 501), (220, 505), (259, 0)],
  [(276, 495), (200, 487), (205, 489), (210, 491), (215, 493), (227, 499), (275, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(266, 485), (273, 503), (276, 495), (277, 505), (259, 500), (198, 487), (203, 489), (208, 491), (213, 493), (241, 0)],
  [(33, 15), (40, 17), (46, 19), (51, 21), (55, 23), (58, 25), (272, 0)],
  [(276, 495), (279, 31), (278, 496), (196, 487), (201, 489), (206, 491), (211, 493), (275, 0)],
  [(271, 11), (274, 9), (69, 33), (76, 45), (79, 47), (82, 51), (85, 53), (88, 55), (91, 57), (92, 59), (270, 0)],
  [(265, 225), (266, 485), (268, 27), (271, 11), (274, 9), (279, 31), (111, 257), (118, 277), (121, 279), (124, 281), (238, 386), (240, 28), (264, 0)],
  [(265, 225), (266, 485), (271, 11), (274, 9), (279, 31), (280, 498), (19, 13), (27, 15), (34, 17), (41, 21), (42, 23), (43, 25), (45, 29), (238, 386), (197, 487), (202, 489), (207, 491), (221, 497), (282, 283), (183, 403), (186, 411), (250, 256), (106, 269), (107, 271), (108, 277), (109, 279), (110, 281), (112, 285), (113, 287), (239, 0)],
  [(280, 498), (106, 269), (107, 271), (108, 277), (109, 279), (110, 281), (111, 283), (112, 285), (113, 287), (197, 487), (202, 489), (207, 491), (221, 497), (239, 0)],
  [(265, 225), (266, 485), (268, 27), (271, 11), (274, 9), (279, 31), (283, 19), (284, 257), (238, 386), (180, 397), (186, 411), (264, 29), (240, 12), (20, 21), (21, 23), (22, 25), (254, 0)],
  [(265, 225), (266, 485), (271, 11), (274, 9), (279, 31), (280, 498), (281, 63), (283, 19), (238, 386), (197, 487), (202, 489), (207, 491), (182, 401), (186, 411), (264, 29), (243, 32), (61, 45), (62, 47), (64, 53), (65, 55), (66, 57), (68, 61), (244, 0)],
  [(265, 225), (266, 485), (268, 27), (281, 63), (286, 58), (238, 386), (67, 33), (70, 41), (72, 43), (74, 45), (77, 47), (83, 53), (86, 55), (89, 57), (264, 29), (236, 0)],
  [(265, 225), (266, 485), (271, 11), (274, 9), (279, 31), (283, 19), (285, 16), (238, 386), (18, 13), (35, 21), (36, 23), (37, 25), (39, 29), (182, 401), (186, 411), (287, 50), (63, 33), (80, 59), (243, 0)],
  [(265, 225), (266, 485), (271, 11), (274, 9), (279, 31), (283, 19), (26, 17), (28, 21), (29, 23), (30, 25), (32, 29), (238, 386), (180, 397), (181, 399), (186, 411), (255, 0)],
  [(265, 225), (266, 485), (271, 11), (274, 9), (279, 31), (283, 19), (289, 15), (238, 386), (272, 16), (182, 401), (186, 411), (264, 29), (18, 13), (287, 50), (63, 33), (80, 59), (243, 0)],
  [(273, 503), (276, 495), (279, 31), (280, 498), (116, 277), (121, 283), (122, 285), (123, 287), (277, 505), (197, 487), (202, 489), (207, 491), (212, 493), (221, 497), (242, 0)],
  [(273, 503), (276, 495), (279, 31), (280, 498), (289, 15), (291, 279), (277, 505), (197, 487), (202, 489), (207, 491), (212, 493), (221, 497), (288, 280), (125, 285), (126, 287), (242, 0)],
  [(265, 225), (266, 485), (271, 11), (274, 9), (279, 31), (283, 19), (289, 15), (135, 293), (152, 315), (290, 20), (238, 386), (50, 29), (184, 405), (186, 411), (246, 0)],
  [(273, 503), (280, 498), (130, 291), (138, 295), (141, 297), (145, 299), (150, 305), (152, 311), (292, 276), (197, 487), (202, 489), (207, 491), (221, 497), (225, 501), (114, 269), (115, 271), (117, 281), (119, 285), (120, 287), (245, 0)],
  [(265, 225), (266, 485), (271, 11), (273, 503), (274, 9), (279, 31), (280, 498), (283, 19), (289, 15), (20, 13), (35, 17), (47, 23), (48, 25), (50, 29), (238, 386), (197, 487), (202, 489), (207, 491), (221, 497), (225, 501), (282, 283), (293, 311), (184, 405), (186, 411), (292, 276), (294, 315), (114, 269), (115, 271), (117, 281), (119, 285), (120, 287), (246, 292), (127, 291), (131, 295), (132, 297), (133, 299), (134, 305), (245, 0)],
  [(265, 225), (266, 485), (268, 27), (271, 11), (274, 9), (279, 31), (283, 19), (289, 15), (295, 21), (157, 321), (163, 345), (238, 386), (252, 28), (264, 0)],
  [(265, 225), (266, 485), (271, 11), (274, 9), (279, 31), (283, 19), (289, 15), (134, 293), (146, 301), (148, 311), (149, 313), (150, 315), (238, 386), (253, 28), (264, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(265, 225), (266, 485), (271, 11), (274, 9), (279, 31), (283, 19), (289, 15), (133, 293), (142, 301), (143, 311), (144, 313), (145, 315), (238, 386), (253, 28), (264, 0)],
  [(265, 225), (266, 485), (268, 27), (271, 11), (274, 9), (279, 31), (283, 19), (289, 15), (238, 386), (264, 29), (232, 318), (253, 300), (147, 0)],
  [(273, 503), (280, 498), (129, 291), (137, 295), (140, 297), (144, 299), (149, 305), (151, 311), (292, 276), (197, 487), (202, 489), (207, 491), (221, 497), (225, 501), (114, 269), (115, 271), (117, 281), (119, 285), (120, 287), (245, 0)],
  [(280, 498), (291, 279), (128, 291), (136, 295), (139, 297), (143, 299), (148, 305), (292, 276), (197, 487), (202, 489), (207, 491), (221, 497), (225, 501), (114, 269), (115, 271), (117, 281), (119, 285), (120, 287), (247, 0)],
  [(265, 225), (266, 485), (271, 11), (273, 503), (274, 9), (279, 31), (280, 498), (283, 19), (289, 15), (295, 21), (292, 276), (294, 315), (238, 386), (197, 487), (202, 489), (207, 491), (221, 497), (225, 501), (290, 22), (114, 269), (115, 271), (117, 281), (119, 285), (120, 287), (185, 407), (186, 411), (264, 29), (21, 13), (36, 17), (296, 347), (297, 305), (298, 299), (249, 320), (153, 333), (154, 335), (155, 339), (156, 345), (158, 349), (159, 351), (300, 313), (301, 311), (299, 292), (127, 291), (131, 295), (132, 297), (245, 0)],
  [(127, 293), (128, 311), (129, 313), (130, 315), (299, 0)],
  [(273, 503), (280, 498), (127, 291), (131, 295), (132, 297), (133, 299), (134, 305), (135, 311), (292, 276), (197, 487), (202, 489), (207, 491), (221, 497), (225, 501), (114, 269), (115, 271), (117, 281), (119, 285), (120, 287), (245, 0)],
  [(273, 503), (280, 498), (292, 276), (294, 315), (302, 24), (304, 293), (197, 487), (202, 489), (207, 491), (221, 497), (225, 501), (114, 269), (115, 271), (117, 281), (119, 285), (120, 287), (22, 13), (37, 17), (297, 305), (298, 299), (299, 312), (303, 291), (137, 295), (140, 297), (245, 0)],
  [(268, 27), (271, 11), (274, 9), (279, 31), (280, 498), (283, 19), (289, 15), (291, 279), (295, 21), (292, 276), (302, 24), (305, 310), (197, 487), (202, 489), (207, 491), (221, 497), (225, 501), (114, 269), (115, 271), (117, 281), (119, 285), (120, 287), (22, 13), (37, 17), (57, 29), (128, 291), (136, 295), (139, 297), (143, 299), (148, 305), (296, 347), (252, 320), (153, 333), (154, 335), (155, 339), (158, 349), (159, 351), (247, 0)],
  [(265, 225), (266, 485), (268, 27), (271, 11), (274, 9), (283, 19), (289, 15), (295, 21), (166, 357), (167, 383), (238, 386), (233, 28), (264, 0)],
  [(279, 31), (280, 498), (291, 279), (166, 355), (168, 359), (169, 361), (170, 363), (171, 369), (172, 373), (292, 276), (305, 310), (306, 344), (277, 505), (197, 487), (202, 489), (207, 491), (221, 497), (225, 501), (114, 269), (115, 271), (119, 285), (120, 287), (128, 291), (136, 295), (139, 297), (143, 299), (148, 305), (151, 313), (160, 333), (161, 335), (162, 339), (163, 347), (164, 349), (165, 351), (248, 0)],
  [(268, 27), (271, 11), (274, 9), (279, 31), (280, 498), (283, 19), (289, 15), (291, 279), (295, 21), (292, 276), (302, 24), (305, 310), (306, 344), (308, 357), (277, 505), (197, 487), (202, 489), (207, 491), (221, 497), (225, 501), (114, 269), (115, 271), (119, 285), (120, 287), (22, 13), (37, 17), (52, 23), (57, 29), (128, 291), (136, 295), (139, 297), (143, 299), (148, 305), (151, 313), (160, 333), (161, 335), (162, 339), (163, 347), (164, 349), (165, 351), (307, 355), (233, 382), (173, 359), (174, 361), (175, 363), (176, 369), (177, 373), (248, 0)],
  [(289, 15), (291, 279), (309, 282), (118, 277), (124, 281), (288, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 278 then hintsAtPart0[i-258]?.getD [] else (if i < 298 then hintsAtPart1[i-278]?.getD [] else hintsAtPart2[i-298]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (258+i)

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
theorem allSeedsChunk256 : (List.range' 256 2).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 258) : testSeed i = true := by
  have partition : List.range 258 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 2) := by decide +kernel
  have all : (List.range 258).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256]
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
theorem allRupChunk48 : (List.range' 48 5).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 53) : testRup i = true := by
  have partition : List.range 53 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 5) := by decide +kernel
  have all : (List.range 53).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 258 310 allSeeds
  · intro j lo hi
    have check := allRup (j-258) (by omega)
    have e : 258+(j-258) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29700_aux

theorem PEqualNP.Outside.L_lib_29700 :
    let N : List (List ℕ) := [[1, 3], [2, 8], [0, 13], [1, 4], [2, 5], [1, 6], [2, 7], [1, 2], [2, 9], [0, 10], [2, 11], [0, 12], [0, 2], [0, 14], [1, 15], [0, 1]]
    ∀ M : List (List ℕ), M.length = 16 →
      (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 3 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29700_aux.verified M hM
