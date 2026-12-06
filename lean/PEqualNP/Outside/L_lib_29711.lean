import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29711_aux
def base : List (List ℕ) := [[1, 3], [2, 7], [0, 11], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [2, 10], [0, 2], [0, 12], [0, 1]]
def n : ℕ := 13
def s : ℕ := 3
def t : ℕ := 7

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
  [5, 9],
  [5, 11],
  [5, 13],
  [5, 17],
  [5, 19],
  [5, 21],
  [5, 23],
  [5, 25],
  [9, 11],
  [9, 13],
  [9, 17],
  [9, 19],
  [9, 21],
  [9, 23],
  [9, 25],
  [11, 17],
  [11, 19],
  [11, 21],
  [11, 23],
  [11, 25]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [13, 17],
  [13, 19],
  [13, 21],
  [13, 23],
  [13, 25],
  [17, 21],
  [17, 23],
  [17, 25],
  [19, 23],
  [19, 25],
  [21, 23],
  [21, 25],
  [23, 25],
  [27, 35],
  [27, 37],
  [27, 39],
  [27, 43],
  [27, 45],
  [27, 49],
  [27, 51]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [35, 47],
  [37, 47],
  [39, 43],
  [39, 45],
  [39, 47],
  [39, 49],
  [39, 51],
  [43, 49],
  [43, 51],
  [45, 49],
  [45, 51],
  [47, 49],
  [47, 51],
  [49, 51],
  [55, 59],
  [55, 61],
  [55, 63],
  [55, 65],
  [55, 67],
  [55, 69]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [55, 71],
  [55, 73],
  [55, 77],
  [59, 67],
  [59, 69],
  [59, 73],
  [59, 77],
  [61, 67],
  [61, 69],
  [61, 73],
  [61, 77],
  [63, 67],
  [63, 69],
  [63, 73],
  [63, 77],
  [65, 67],
  [65, 69],
  [65, 77],
  [67, 73],
  [67, 77]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [73, 77],
  [157, 171],
  [163, 171],
  [165, 171],
  [171, 175],
  [171, 177],
  [171, 179],
  [171, 181],
  [173, 179],
  [173, 181],
  [175, 179],
  [175, 181],
  [177, 179],
  [177, 181],
  [179, 181],
  [263, 269],
  [267, 273],
  [267, 275],
  [267, 283],
  [267, 285]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [269, 283],
  [269, 285],
  [271, 283],
  [271, 285],
  [273, 283],
  [273, 285],
  [289, 293],
  [289, 295],
  [289, 297],
  [289, 299],
  [289, 301],
  [289, 303],
  [293, 301],
  [293, 303],
  [295, 301],
  [295, 303],
  [297, 301],
  [297, 303],
  [297, 305],
  [297, 307]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [299, 301],
  [299, 303],
  [299, 305],
  [299, 307],
  [301, 305],
  [301, 307],
  [303, 307],
  [319, 323],
  [319, 325],
  [319, 327],
  [319, 329],
  [321, 327],
  [321, 329],
  [323, 327],
  [323, 329],
  [323, 333],
  [325, 333],
  [327, 333],
  [327, 335],
  [329, 333]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [329, 335],
  [266, 268, 282, 284],
  [322, 324, 326, 328],
  [326, 328],
  [34, 36, 38, 42, 44, 48, 50, 318, 332],
  [8, 10, 22, 24, 26, 38, 42, 44, 46],
  [8, 10, 12, 24, 26, 42, 44, 46, 48],
  [4, 8, 18, 20, 22, 24, 162, 164, 174, 176, 178, 180],
  [170, 178, 180],
  [58, 60, 62, 64, 170, 172, 174, 176, 180],
  [54, 66, 68, 76],
  [8, 10, 26, 38, 42, 44, 46, 48, 50],
  [38, 42, 44, 46, 54, 58, 60, 62, 76],
  [4, 8, 10, 12, 66, 68, 70, 72, 76],
  [42, 44, 54, 58, 60, 62, 64, 72, 76],
  [4, 8, 10, 12, 18, 20, 22, 300, 302],
  [58, 60, 62, 64, 72, 76, 170, 172, 174],
  [38, 48, 288, 292, 294, 296, 302, 304, 306],
  [288, 296, 298, 300, 302],
  [288, 296, 300, 302, 304, 306]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [288, 300, 302, 304, 306],
  [10, 12, 22, 24, 26, 34, 42, 44, 46],
  [4, 18, 20, 22, 24, 162, 174, 176, 178, 180],
  [4, 8, 10, 12, 18, 20, 22, 24],
  [266, 268, 270, 272],
  [4, 8, 10, 12, 22, 24],
  [8, 10, 16, 18, 20, 26, 38, 48, 50, 272, 274, 282, 284],
  [170, 172, 174, 176, 178, 292, 294, 296, 298],
  [156, 162, 178, 180, 262, 266, 282, 284],
  [38, 42, 44, 48, 288, 292, 294, 296, 306],
  [38, 42, 44, 50, 54, 58, 60, 62, 72, 318, 320, 322, 332, 334],
  [8, 10, 12, 26, 42, 44, 46, 48, 50],
  [9, 178, 180],
  [19],
  [289, 178, 176, 174, 170, 172],
  [296, 292, 176, 178, 170, 172, 294, 174],
  [297],
  [300, 302, 288],
  [170, 292, 176, 178, 294, 174],
  [24, 4, 22, 178, 180, 176, 174, 162]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [66, 68, 4, 10, 12, 70, 8, 76],
  [67, 42, 44],
  [76, 72, 44, 54, 42],
  [327, 72, 44, 42, 50, 54, 38],
  [72, 54, 44, 42, 50, 38],
  [54, 38, 44, 46, 42, 50],
  [38, 4, 8, 10, 12, 288, 302],
  [4, 22, 302, 288, 178, 176, 174],
  [39, 12, 8, 10, 24],
  [22, 302, 288, 178, 176, 174],
  [302, 176, 178, 288, 174],
  [13, 180, 178, 176, 174, 162],
  [11, 180, 178, 176, 174, 162],
  [39, 8, 12, 10],
  [267, 26, 38, 10, 20, 8, 16, 48, 50],
  [282, 284, 178, 180, 156, 266, 162],
  [283],
  [268, 266],
  [180, 178, 266],
  [69, 170, 172, 174, 176, 180]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [65],
  [77, 170, 172, 174, 176, 180],
  [61],
  [67, 170, 180],
  [170, 68, 76, 180],
  [26, 44, 38, 42, 5, 8, 10, 272, 50, 274, 284],
  [319],
  [333],
  [27],
  [10, 34, 44, 42, 48, 38, 50],
  [179, 76, 68],
  [170, 62, 76, 58, 72, 178],
  [34, 48, 42, 44, 38, 50],
  [48, 50, 42, 44, 38],
  [50, 38, 44, 42],
  [303, 38, 44, 42],
  [171, 302, 46, 48, 42, 44],
  [178, 170, 302],
  [38, 44, 42],
  [179]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [170],
  [17],
  [21],
  [45],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 120 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 80 then rowsAtPart3[i-60]?.getD [] else (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []))) else (if i < 180 then (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])) else (if i < 200 then rowsAtPart9[i-180]?.getD [] else (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD []))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 4),
  (1, 0, 2, 5),
  (1, 0, 2, 6),
  (1, 0, 2, 8),
  (1, 0, 2, 9),
  (1, 0, 2, 10),
  (1, 0, 2, 11),
  (1, 0, 2, 12),
  (1, 0, 4, 5),
  (1, 0, 4, 6),
  (1, 0, 4, 8),
  (1, 0, 4, 9),
  (1, 0, 4, 10),
  (1, 0, 4, 11),
  (1, 0, 4, 12),
  (1, 0, 5, 8),
  (1, 0, 5, 9),
  (1, 0, 5, 10),
  (1, 0, 5, 11),
  (1, 0, 5, 12)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 6, 8),
  (1, 0, 6, 9),
  (1, 0, 6, 10),
  (1, 0, 6, 11),
  (1, 0, 6, 12),
  (1, 0, 8, 10),
  (1, 0, 8, 11),
  (1, 0, 8, 12),
  (1, 0, 9, 11),
  (1, 0, 9, 12),
  (1, 0, 10, 11),
  (1, 0, 10, 12),
  (1, 0, 11, 12),
  (1, 1, 0, 4),
  (1, 1, 0, 5),
  (1, 1, 0, 6),
  (1, 1, 0, 8),
  (1, 1, 0, 9),
  (1, 1, 0, 11),
  (1, 1, 0, 12)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 4, 10),
  (1, 1, 5, 10),
  (1, 1, 6, 8),
  (1, 1, 6, 9),
  (1, 1, 6, 10),
  (1, 1, 6, 11),
  (1, 1, 6, 12),
  (1, 1, 8, 11),
  (1, 1, 8, 12),
  (1, 1, 9, 11),
  (1, 1, 9, 12),
  (1, 1, 10, 11),
  (1, 1, 10, 12),
  (1, 1, 11, 12),
  (1, 2, 1, 3),
  (1, 2, 1, 4),
  (1, 2, 1, 5),
  (1, 2, 1, 6),
  (1, 2, 1, 7),
  (1, 2, 1, 8)
]

def keysAtPart3 : Array (Key) := #[
  (1, 2, 1, 9),
  (1, 2, 1, 10),
  (1, 2, 1, 12),
  (1, 2, 3, 7),
  (1, 2, 3, 8),
  (1, 2, 3, 10),
  (1, 2, 3, 12),
  (1, 2, 4, 7),
  (1, 2, 4, 8),
  (1, 2, 4, 10),
  (1, 2, 4, 12),
  (1, 2, 5, 7),
  (1, 2, 5, 8),
  (1, 2, 5, 10),
  (1, 2, 5, 12),
  (1, 2, 6, 7),
  (1, 2, 6, 8),
  (1, 2, 6, 12),
  (1, 2, 7, 10),
  (1, 2, 7, 12)
]

def keysAtPart4 : Array (Key) := #[
  (1, 2, 10, 12),
  (1, 6, 0, 7),
  (1, 6, 3, 7),
  (1, 6, 4, 7),
  (1, 6, 7, 9),
  (1, 6, 7, 10),
  (1, 6, 7, 11),
  (1, 6, 7, 12),
  (1, 6, 8, 11),
  (1, 6, 8, 12),
  (1, 6, 9, 11),
  (1, 6, 9, 12),
  (1, 6, 10, 11),
  (1, 6, 10, 12),
  (1, 6, 11, 12),
  (1, 10, 1, 4),
  (1, 10, 3, 6),
  (1, 10, 3, 7),
  (1, 10, 3, 11),
  (1, 10, 3, 12)
]

def keysAtPart5 : Array (Key) := #[
  (1, 10, 4, 11),
  (1, 10, 4, 12),
  (1, 10, 5, 11),
  (1, 10, 5, 12),
  (1, 10, 6, 11),
  (1, 10, 6, 12),
  (1, 11, 1, 3),
  (1, 11, 1, 4),
  (1, 11, 1, 5),
  (1, 11, 1, 6),
  (1, 11, 1, 7),
  (1, 11, 1, 8),
  (1, 11, 3, 7),
  (1, 11, 3, 8),
  (1, 11, 4, 7),
  (1, 11, 4, 8),
  (1, 11, 5, 7),
  (1, 11, 5, 8),
  (1, 11, 5, 9),
  (1, 11, 5, 10)
]

def keysAtPart6 : Array (Key) := #[
  (1, 11, 6, 7),
  (1, 11, 6, 8),
  (1, 11, 6, 9),
  (1, 11, 6, 10),
  (1, 11, 7, 9),
  (1, 11, 7, 10),
  (1, 11, 8, 10),
  (1, 12, 3, 5),
  (1, 12, 3, 6),
  (1, 12, 3, 7),
  (1, 12, 3, 8),
  (1, 12, 4, 7),
  (1, 12, 4, 8),
  (1, 12, 5, 7),
  (1, 12, 5, 8),
  (1, 12, 5, 10),
  (1, 12, 6, 10),
  (1, 12, 7, 10),
  (1, 12, 7, 11),
  (1, 12, 8, 10)
]

def keysAtPart7 : Array (Key) := #[
  (1, 12, 8, 11),
  (2, 6173, 0, 0),
  (2, 7708, 0, 0),
  (2, 7804, 0, 0),
  (2, 1035, 0, 0),
  (2, 6202, 0, 0),
  (2, 4218, 0, 0),
  (2, 7710, 0, 0),
  (2, 1913, 0, 0),
  (2, 2169, 0, 0),
  (2, 1660, 0, 0),
  (2, 58, 0, 0),
  (2, 6203, 0, 0),
  (2, 126, 0, 0),
  (2, 7291, 0, 0),
  (2, 3710, 0, 0),
  (2, 7289, 0, 0),
  (2, 5947, 0, 0),
  (2, 3612, 0, 0),
  (2, 2140, 0, 0)
]

def keysAtPart8 : Array (Key) := #[
  (2, 2172, 0, 0),
  (2, 6250, 0, 0),
  (2, 7694, 0, 0),
  (2, 7806, 0, 0),
  (2, 125, 0, 0),
  (2, 6270, 0, 0),
  (2, 1850, 0, 0),
  (2, 4217, 0, 0),
  (2, 6159, 0, 0),
  (2, 5179, 0, 0),
  (2, 3131, 0, 0),
  (2, 122, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(0, 5), (11, 19), (12, 21), (13, 23), (14, 25), (148, 170), (82, 163), (84, 175), (85, 177), (162, 0)],
  [(4, 5), (11, 9), (16, 11), (21, 13), (28, 23), (29, 25), (165, 0)],
  [(106, 293), (107, 295), (108, 297), (109, 299), (167, 0)],
  [(167, 298), (174, 289), (120, 301), (121, 303), (122, 305), (123, 307), (159, 0)],
  [(108, 289), (116, 301), (117, 303), (118, 305), (119, 307), (160, 0)],
  [(176, 297), (158, 298), (122, 305), (123, 307), (159, 0)],
  [(176, 297), (148, 180), (175, 172), (89, 0)],
  [(173, 19), (172, 9), (162, 20), (17, 11), (22, 13), (165, 0)],
  [(150, 54), (153, 72), (61, 0)],
  [(58, 55), (63, 59), (67, 61), (71, 63), (75, 65), (78, 73), (79, 77), (154, 0)],
  [(181, 67), (150, 68), (64, 59), (68, 61), (72, 63), (76, 65), (154, 0)],
  [(129, 319), (131, 321), (133, 323), (137, 333), (138, 335), (182, 76), (66, 59), (70, 61), (74, 63), (170, 0)],
  [(182, 76), (183, 327), (66, 59), (70, 61), (74, 63), (143, 328), (130, 319), (132, 321), (134, 323), (139, 333), (140, 335), (170, 0)],
  [(184, 72), (65, 59), (69, 61), (73, 63), (80, 77), (152, 0)],
  [(176, 297), (177, 300), (112, 293), (114, 295), (124, 305), (125, 307), (157, 48), (47, 43), (49, 45), (51, 47), (53, 51), (181, 67), (185, 54), (59, 69), (60, 71), (62, 77), (180, 0)],
  [(177, 300), (112, 293), (114, 295), (178, 170), (82, 163), (87, 181), (172, 9), (179, 24), (19, 11), (24, 13), (186, 38), (35, 27), (42, 43), (43, 45), (44, 47), (45, 49), (46, 51), (171, 0)],
  [(35, 27), (42, 43), (43, 45), (44, 47), (45, 49), (146, 0)],
  [(176, 297), (177, 300), (187, 4), (112, 293), (114, 295), (124, 305), (125, 307), (0, 9), (1, 11), (2, 13), (7, 25), (188, 39), (157, 48), (38, 27), (47, 43), (49, 45), (51, 47), (145, 0)],
  [(189, 22), (6, 5), (13, 9), (18, 11), (23, 13), (32, 25), (186, 38), (188, 0)],
  [(173, 19), (2, 5), (22, 21), (23, 23), (24, 25), (162, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(173, 19), (1, 5), (17, 21), (18, 23), (19, 25), (162, 0)],
  [(35, 27), (42, 43), (43, 45), (44, 47), (45, 49), (46, 51), (171, 0)],
  [(173, 19), (96, 273), (97, 275), (98, 283), (99, 285), (166, 0)],
  [(141, 268), (168, 262), (95, 0)],
  [(98, 267), (100, 269), (102, 271), (104, 273), (164, 0)],
  [(196, 283), (141, 284), (103, 271), (105, 273), (164, 0)],
  [(196, 283), (148, 170), (197, 268), (81, 157), (82, 163), (101, 285), (195, 0)],
  [(64, 59), (68, 61), (72, 63), (76, 65), (149, 0)],
  [(57, 55), (75, 67), (76, 69), (77, 77), (150, 0)],
  [(200, 65), (66, 59), (70, 61), (74, 63), (149, 0)],
  [(55, 55), (67, 67), (68, 69), (70, 77), (150, 0)],
  [(200, 65), (202, 61), (63, 59), (71, 63), (78, 73), (79, 77), (148, 178), (88, 173), (90, 175), (156, 0)],
  [(200, 65), (202, 61), (148, 178), (203, 67), (88, 173), (90, 175), (92, 177), (150, 54), (54, 59), (56, 63), (149, 0)],
  [(173, 19), (196, 283), (3, 17), (5, 21), (6, 23), (7, 25), (166, 48), (145, 46), (51, 0)],
  [(127, 323), (128, 325), (129, 327), (130, 329), (142, 0)],
  [(135, 323), (136, 325), (137, 327), (139, 329), (142, 0)],
  [(206, 319), (207, 333), (33, 35), (34, 37), (35, 39), (36, 43), (37, 45), (38, 49), (39, 51), (144, 0)],
  [(206, 319), (207, 333), (208, 27), (144, 36), (41, 47), (151, 8), (9, 13), (13, 23), (14, 25), (161, 0)],
  [(86, 171), (94, 181), (204, 0)],
  [(200, 65), (202, 61), (148, 180), (89, 173), (91, 175), (156, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(173, 19), (206, 319), (207, 333), (209, 10), (144, 36), (1, 5), (8, 9), (17, 21), (18, 23), (19, 25), (41, 47), (185, 54), (54, 59), (56, 63), (59, 69), (61, 73), (62, 77), (210, 179), (211, 170), (82, 163), (83, 165), (84, 175), (85, 177), (87, 181), (147, 0)],
  [(208, 27), (212, 34), (40, 47), (185, 54), (54, 59), (56, 63), (59, 69), (61, 73), (62, 77), (210, 179), (211, 170), (82, 163), (84, 175), (85, 177), (87, 181), (172, 9), (192, 11), (151, 0)],
  [(208, 27), (181, 67), (213, 48), (51, 47), (185, 54), (54, 59), (56, 63), (59, 69), (60, 71), (61, 73), (62, 77), (210, 179), (211, 170), (82, 163), (84, 175), (85, 177), (87, 181), (172, 9), (191, 13), (192, 11), (198, 266), (153, 4), (96, 273), (97, 275), (99, 285), (205, 0)],
  [(176, 297), (111, 289), (113, 293), (115, 295), (126, 307), (214, 50), (169, 48), (53, 0)],
  [(173, 19), (208, 27), (82, 163), (84, 175), (85, 177), (86, 179), (87, 181), (190, 288), (172, 9), (191, 13), (192, 11), (110, 301), (146, 24), (7, 5), (31, 21), (32, 23), (155, 0)],
  [(148, 180), (89, 173), (91, 175), (93, 177), (174, 289), (190, 0)],
  [(214, 50), (215, 303), (52, 47), (53, 49), (216, 171), (217, 178), (88, 173), (90, 175), (92, 177), (94, 181), (199, 69), (201, 77), (204, 0)],
  [(86, 171), (88, 173), (90, 175), (92, 177), (94, 181), (199, 69), (201, 77), (204, 0)],
  [(176, 297), (219, 179), (148, 180), (217, 302), (89, 173), (91, 175), (93, 177), (113, 293), (115, 295), (175, 0)],
  [(173, 19), (3, 5), (10, 9), (15, 11), (20, 13), (25, 21), (26, 23), (27, 25), (163, 0)],
  [(5, 5), (12, 9), (17, 11), (22, 13), (30, 23), (31, 25), (165, 0)],
  [(208, 27), (219, 179), (220, 170), (221, 17), (222, 21), (43, 39), (49, 49), (50, 51), (82, 163), (84, 175), (85, 177), (87, 181), (172, 9), (192, 11), (198, 266), (194, 0)],
  [(173, 19), (196, 283), (208, 27), (219, 179), (220, 170), (221, 17), (222, 21), (223, 45), (82, 163), (84, 175), (85, 177), (87, 181), (172, 9), (191, 13), (192, 11), (198, 266), (193, 39), (96, 273), (97, 275), (99, 285), (218, 42), (47, 49), (48, 51), (166, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 192 then hintsAtPart0[i-172]?.getD [] else (if i < 212 then hintsAtPart1[i-192]?.getD [] else hintsAtPart2[i-212]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (172+i)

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
theorem allSeedsChunk160 : (List.range' 160 12).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 172) : testSeed i = true := by
  have partition : List.range 172 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 12) := by decide +kernel
  have all : (List.range 172).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160]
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
  apply replayChecked M hM rowsAt keysAt hintsAt 172 224 allSeeds
  · intro j lo hi
    have check := allRup (j-172) (by omega)
    have e : 172+(j-172) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29711_aux

theorem PEqualNP.Outside.L_lib_29711 :
    let N : List (List ℕ) := [[1, 3], [2, 7], [0, 11], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [2, 10], [0, 2], [0, 12], [0, 1]]
    ∀ M : List (List ℕ), M.length = 13 →
      (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 7 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29711_aux.verified M hM
