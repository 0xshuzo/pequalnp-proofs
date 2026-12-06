import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_31174_aux
def base : List (List ℕ) := [[3, 4], [5, 6], [7, 8], [1, 2, 4], [1, 2], [0, 2, 6], [0, 2], [0, 1, 8, 9], [0, 1, 9, 10], [0, 1, 10, 11], [0, 1, 11, 12], [0, 1, 12, 13], [0, 1, 13, 14], [0, 1, 14, 15], [0, 1, 15, 16], [0, 1, 16, 17], [0, 1, 17, 18], [0, 1, 18, 19], [0, 1, 19, 20], [0, 1, 20, 21], [0, 1, 21, 22], [0, 1, 22, 23], [0, 1, 23, 24], [0, 1, 24, 25], [0, 1, 25, 26], [0, 1, 26, 27], [0, 1, 27, 28], [0, 1, 28, 29], [0, 1, 29, 30], [0, 1, 30], [0, 1]]
def n : ℕ := 31
def s : ℕ := 25
def t : ℕ := 27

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
  [255, 259],
  [255, 265],
  [255, 299],
  [255, 301],
  [255, 305],
  [255, 307],
  [255, 309],
  [259, 261],
  [259, 263],
  [259, 265],
  [259, 267],
  [259, 269],
  [259, 271],
  [259, 273],
  [259, 275],
  [259, 277],
  [259, 279],
  [259, 281],
  [259, 283],
  [259, 285]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [259, 287],
  [259, 289],
  [259, 291],
  [259, 293],
  [259, 295],
  [259, 297],
  [259, 303],
  [259, 307],
  [261, 265],
  [261, 299],
  [261, 301],
  [261, 305],
  [261, 307],
  [261, 309],
  [263, 265],
  [263, 299],
  [263, 301],
  [263, 305],
  [263, 307],
  [263, 309]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [265, 299],
  [265, 301],
  [265, 305],
  [267, 299],
  [267, 301],
  [267, 305],
  [267, 309],
  [269, 299],
  [269, 301],
  [269, 305],
  [269, 309],
  [271, 299],
  [271, 301],
  [271, 305],
  [271, 309],
  [273, 299],
  [273, 301],
  [273, 305],
  [273, 309],
  [275, 299]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [275, 301],
  [275, 305],
  [275, 309],
  [277, 299],
  [277, 301],
  [277, 305],
  [277, 309],
  [279, 299],
  [279, 301],
  [279, 305],
  [279, 309],
  [281, 299],
  [281, 301],
  [281, 305],
  [281, 309],
  [283, 299],
  [283, 301],
  [283, 305],
  [283, 309],
  [285, 299]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [285, 301],
  [285, 305],
  [285, 309],
  [287, 299],
  [287, 301],
  [287, 305],
  [287, 309],
  [289, 299],
  [289, 301],
  [289, 305],
  [289, 309],
  [291, 299],
  [291, 301],
  [291, 305],
  [291, 309],
  [293, 299],
  [293, 301],
  [293, 305],
  [293, 309],
  [295, 299]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [295, 301],
  [295, 305],
  [295, 309],
  [297, 299],
  [297, 301],
  [297, 305],
  [297, 309],
  [299, 303],
  [299, 307],
  [301, 303],
  [301, 307],
  [303, 305],
  [303, 309],
  [305, 307],
  [258, 264, 298, 300, 304, 308],
  [254, 260, 262, 264, 266, 268, 270, 272, 274, 276, 278, 280, 282, 284, 286, 288, 290, 292, 294, 296, 302, 306],
  [254, 258, 260, 262, 298, 300, 304],
  [265],
  [305],
  [307]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [309],
  [291],
  [299],
  [289],
  [259],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 100 then (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []) else (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD [])))

def keysAtPart0 : Array (Key) := #[
  (1, 4, 3, 5),
  (1, 4, 3, 8),
  (1, 4, 3, 25),
  (1, 4, 3, 26),
  (1, 4, 3, 28),
  (1, 4, 3, 29),
  (1, 4, 3, 30),
  (1, 4, 5, 6),
  (1, 4, 5, 7),
  (1, 4, 5, 8),
  (1, 4, 5, 9),
  (1, 4, 5, 10),
  (1, 4, 5, 11),
  (1, 4, 5, 12),
  (1, 4, 5, 13),
  (1, 4, 5, 14),
  (1, 4, 5, 15),
  (1, 4, 5, 16),
  (1, 4, 5, 17),
  (1, 4, 5, 18)
]

def keysAtPart1 : Array (Key) := #[
  (1, 4, 5, 19),
  (1, 4, 5, 20),
  (1, 4, 5, 21),
  (1, 4, 5, 22),
  (1, 4, 5, 23),
  (1, 4, 5, 24),
  (1, 4, 5, 27),
  (1, 4, 5, 29),
  (1, 4, 6, 8),
  (1, 4, 6, 25),
  (1, 4, 6, 26),
  (1, 4, 6, 28),
  (1, 4, 6, 29),
  (1, 4, 6, 30),
  (1, 4, 7, 8),
  (1, 4, 7, 25),
  (1, 4, 7, 26),
  (1, 4, 7, 28),
  (1, 4, 7, 29),
  (1, 4, 7, 30)
]

def keysAtPart2 : Array (Key) := #[
  (1, 4, 8, 25),
  (1, 4, 8, 26),
  (1, 4, 8, 28),
  (1, 4, 9, 25),
  (1, 4, 9, 26),
  (1, 4, 9, 28),
  (1, 4, 9, 30),
  (1, 4, 10, 25),
  (1, 4, 10, 26),
  (1, 4, 10, 28),
  (1, 4, 10, 30),
  (1, 4, 11, 25),
  (1, 4, 11, 26),
  (1, 4, 11, 28),
  (1, 4, 11, 30),
  (1, 4, 12, 25),
  (1, 4, 12, 26),
  (1, 4, 12, 28),
  (1, 4, 12, 30),
  (1, 4, 13, 25)
]

def keysAtPart3 : Array (Key) := #[
  (1, 4, 13, 26),
  (1, 4, 13, 28),
  (1, 4, 13, 30),
  (1, 4, 14, 25),
  (1, 4, 14, 26),
  (1, 4, 14, 28),
  (1, 4, 14, 30),
  (1, 4, 15, 25),
  (1, 4, 15, 26),
  (1, 4, 15, 28),
  (1, 4, 15, 30),
  (1, 4, 16, 25),
  (1, 4, 16, 26),
  (1, 4, 16, 28),
  (1, 4, 16, 30),
  (1, 4, 17, 25),
  (1, 4, 17, 26),
  (1, 4, 17, 28),
  (1, 4, 17, 30),
  (1, 4, 18, 25)
]

def keysAtPart4 : Array (Key) := #[
  (1, 4, 18, 26),
  (1, 4, 18, 28),
  (1, 4, 18, 30),
  (1, 4, 19, 25),
  (1, 4, 19, 26),
  (1, 4, 19, 28),
  (1, 4, 19, 30),
  (1, 4, 20, 25),
  (1, 4, 20, 26),
  (1, 4, 20, 28),
  (1, 4, 20, 30),
  (1, 4, 21, 25),
  (1, 4, 21, 26),
  (1, 4, 21, 28),
  (1, 4, 21, 30),
  (1, 4, 22, 25),
  (1, 4, 22, 26),
  (1, 4, 22, 28),
  (1, 4, 22, 30),
  (1, 4, 23, 25)
]

def keysAtPart5 : Array (Key) := #[
  (1, 4, 23, 26),
  (1, 4, 23, 28),
  (1, 4, 23, 30),
  (1, 4, 24, 25),
  (1, 4, 24, 26),
  (1, 4, 24, 28),
  (1, 4, 24, 30),
  (1, 4, 25, 27),
  (1, 4, 25, 29),
  (1, 4, 26, 27),
  (1, 4, 26, 29),
  (1, 4, 27, 28),
  (1, 4, 27, 30),
  (1, 4, 28, 29),
  (2, 1442840870, 0, 0),
  (2, 1442840625, 0, 0),
  (2, 369098990, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(1, 255), (9, 259), (28, 261), (34, 263), (40, 299), (41, 301), (42, 305), (116, 0)],
  [(117, 265), (4, 255), (31, 261), (37, 263), (45, 267), (49, 269), (53, 271), (57, 273), (61, 275), (65, 277), (69, 279), (73, 281), (77, 283), (81, 285), (85, 287), (89, 289), (93, 291), (97, 293), (101, 295), (105, 297), (111, 303), (113, 307), (115, 0)],
  [(118, 305), (5, 255), (27, 259), (32, 261), (38, 263), (108, 299), (110, 301), (116, 0)],
  [(117, 265), (119, 307), (6, 255), (33, 261), (39, 263), (46, 267), (50, 269), (54, 271), (58, 273), (62, 275), (66, 277), (70, 279), (74, 281), (78, 283), (82, 285), (86, 287), (90, 289), (94, 291), (98, 293), (102, 295), (106, 297), (112, 303), (115, 0)],
  [(117, 265), (118, 305), (120, 309), (22, 259), (91, 299), (92, 301), (114, 0)],
  [(117, 265), (119, 307), (121, 291), (2, 255), (29, 261), (35, 263), (43, 267), (47, 269), (51, 271), (55, 273), (59, 275), (63, 277), (67, 279), (71, 281), (75, 283), (79, 285), (83, 287), (87, 289), (95, 293), (99, 295), (103, 297), (107, 303), (115, 0)],
  [(117, 265), (118, 305), (120, 309), (122, 299), (21, 259), (88, 301), (114, 0)],
  [(117, 265), (119, 307), (121, 291), (123, 289), (0, 255), (7, 261), (8, 263), (10, 267), (11, 269), (12, 271), (13, 273), (14, 275), (15, 277), (16, 279), (17, 281), (18, 283), (19, 285), (20, 287), (23, 293), (24, 295), (25, 297), (26, 303), (115, 0)],
  [(117, 265), (118, 305), (119, 307), (120, 309), (121, 291), (122, 299), (123, 289), (124, 259), (114, 300), (3, 255), (30, 261), (36, 263), (44, 267), (48, 269), (52, 271), (56, 273), (60, 275), (64, 277), (68, 279), (72, 281), (76, 283), (80, 285), (84, 287), (96, 293), (100, 295), (104, 297), (109, 303), (115, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  hintsAtPart0[i-117]?.getD []

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (117+i)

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
theorem allSeedsChunk112 : (List.range' 112 5).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 117) : testSeed i = true := by
  have partition : List.range 117 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 5) := by decide +kernel
  have all : (List.range 117).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk0 : (List.range' 0 9).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 9) : testRup i = true := by
  have partition : List.range 9 = (List.range' 0 9) := by decide +kernel
  have all : (List.range 9).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 117 125 allSeeds
  · intro j lo hi
    have check := allRup (j-117) (by omega)
    have e : 117+(j-117) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_31174_aux

theorem PEqualNP.Outside.L_lib_31174 :
    let N : List (List ℕ) := [[3, 4], [5, 6], [7, 8], [1, 2, 4], [1, 2], [0, 2, 6], [0, 2], [0, 1, 8, 9], [0, 1, 9, 10], [0, 1, 10, 11], [0, 1, 11, 12], [0, 1, 12, 13], [0, 1, 13, 14], [0, 1, 14, 15], [0, 1, 15, 16], [0, 1, 16, 17], [0, 1, 17, 18], [0, 1, 18, 19], [0, 1, 19, 20], [0, 1, 20, 21], [0, 1, 21, 22], [0, 1, 22, 23], [0, 1, 23, 24], [0, 1, 24, 25], [0, 1, 25, 26], [0, 1, 26, 27], [0, 1, 27, 28], [0, 1, 28, 29], [0, 1, 29, 30], [0, 1, 30], [0, 1]]
    ∀ M : List (List ℕ), M.length = 31 →
      (∀ v : ℕ, v < 31 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 31 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 25 ∧ q 0 = 27 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_31174_aux.verified M hM
