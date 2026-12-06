import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29971_aux
def base : List (List ℕ) := [[7, 8], [2, 10], [3, 4], [4, 11], [5, 12], [6, 13], [0, 1], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [4, 5], [5, 6], [0, 6]]
def n : ℕ := 14
def s : ℕ := 12
def t : ℕ := 13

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
  [29, 37],
  [29, 41],
  [29, 45],
  [29, 47],
  [29, 53],
  [35, 37],
  [35, 41],
  [35, 45],
  [35, 47],
  [35, 53],
  [37, 39],
  [37, 43],
  [37, 51],
  [37, 55],
  [39, 41],
  [39, 45],
  [39, 47],
  [39, 53],
  [41, 43],
  [41, 51]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [41, 55],
  [43, 45],
  [43, 47],
  [45, 51],
  [45, 55],
  [47, 51],
  [47, 55],
  [51, 53],
  [53, 55],
  [85, 97],
  [85, 99],
  [85, 109],
  [87, 89],
  [89, 95],
  [89, 97],
  [89, 99],
  [89, 101],
  [89, 103],
  [89, 105],
  [89, 109]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [89, 111],
  [95, 97],
  [95, 101],
  [95, 103],
  [95, 109],
  [97, 101],
  [97, 111],
  [99, 101],
  [101, 109],
  [101, 111],
  [103, 111],
  [109, 111],
  [173, 179],
  [173, 195],
  [175, 179],
  [175, 185],
  [175, 187],
  [175, 189],
  [175, 191],
  [175, 195]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [177, 195],
  [179, 183],
  [179, 185],
  [179, 187],
  [179, 189],
  [179, 191],
  [179, 195],
  [183, 185],
  [183, 187],
  [183, 189],
  [183, 191],
  [183, 195],
  [185, 191],
  [185, 195],
  [187, 191],
  [187, 195],
  [189, 191],
  [189, 195],
  [191, 195],
  [193, 195]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [281, 289],
  [281, 293],
  [281, 295],
  [281, 299],
  [281, 303],
  [281, 305],
  [289, 291],
  [289, 297],
  [289, 303],
  [289, 307],
  [291, 293],
  [291, 295],
  [291, 299],
  [291, 303],
  [291, 305],
  [293, 297],
  [293, 303],
  [293, 307],
  [295, 297],
  [295, 303]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [295, 307],
  [297, 303],
  [297, 305],
  [299, 307],
  [303, 305],
  [303, 307],
  [305, 307],
  [309, 321],
  [309, 333],
  [313, 321],
  [313, 333],
  [321, 325],
  [321, 335],
  [325, 333],
  [333, 335],
  [172, 174, 176, 178, 182, 184, 186, 188, 190, 192],
  [28, 34, 38, 42, 50, 54],
  [28, 34, 36, 38, 44, 50, 54],
  [174, 178, 184, 186, 188, 190, 194],
  [280, 290, 296, 302, 306]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [178, 184, 186, 188, 190, 194, 288, 292, 294, 304],
  [88, 94, 96, 98, 108, 174, 184, 186, 188, 194],
  [84, 88, 94, 100, 110],
  [308, 312, 324, 334],
  [172, 174, 182, 184, 186, 188, 190, 194, 320, 332],
  [88, 96, 100, 102, 108, 174, 178, 182, 188, 194],
  [178, 184, 188, 194, 288, 292, 294, 298, 302, 304],
  [86, 94, 96, 98, 102, 104, 108, 280, 296, 306],
  [280, 290, 294, 302, 306],
  [36, 40, 44, 46, 52, 174, 178, 182, 190, 194],
  [45],
  [55, 182, 178, 174, 190, 194],
  [36, 46, 40, 174, 178, 182, 190, 194],
  [37],
  [178, 174, 190, 194, 40, 46],
  [321],
  [333],
  [179],
  [41],
  [47]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [295],
  [293],
  [175, 298, 304, 288, 302],
  [194, 298, 288, 302, 304],
  [291],
  [195],
  [305],
  [289],
  [302],
  [109],
  [111, 174, 184, 188],
  [88, 174, 188, 184, 94, 100],
  [174, 184, 100, 188, 94],
  [185],
  [94, 174],
  [174],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD [])))

def keysAtPart0 : Array (Key) := #[
  (1, 1, 0, 4),
  (1, 1, 0, 6),
  (1, 1, 0, 8),
  (1, 1, 0, 9),
  (1, 1, 0, 12),
  (1, 1, 3, 4),
  (1, 1, 3, 6),
  (1, 1, 3, 8),
  (1, 1, 3, 9),
  (1, 1, 3, 12),
  (1, 1, 4, 5),
  (1, 1, 4, 7),
  (1, 1, 4, 11),
  (1, 1, 4, 13),
  (1, 1, 5, 6),
  (1, 1, 5, 8),
  (1, 1, 5, 9),
  (1, 1, 5, 12),
  (1, 1, 6, 7),
  (1, 1, 6, 11)
]

def keysAtPart1 : Array (Key) := #[
  (1, 1, 6, 13),
  (1, 1, 7, 8),
  (1, 1, 7, 9),
  (1, 1, 8, 11),
  (1, 1, 8, 13),
  (1, 1, 9, 11),
  (1, 1, 9, 13),
  (1, 1, 11, 12),
  (1, 1, 12, 13),
  (1, 3, 0, 6),
  (1, 3, 0, 7),
  (1, 3, 0, 12),
  (1, 3, 1, 2),
  (1, 3, 2, 5),
  (1, 3, 2, 6),
  (1, 3, 2, 7),
  (1, 3, 2, 8),
  (1, 3, 2, 9),
  (1, 3, 2, 10),
  (1, 3, 2, 12)
]

def keysAtPart2 : Array (Key) := #[
  (1, 3, 2, 13),
  (1, 3, 5, 6),
  (1, 3, 5, 8),
  (1, 3, 5, 9),
  (1, 3, 5, 12),
  (1, 3, 6, 8),
  (1, 3, 6, 13),
  (1, 3, 7, 8),
  (1, 3, 8, 12),
  (1, 3, 8, 13),
  (1, 3, 9, 13),
  (1, 3, 12, 13),
  (1, 6, 2, 5),
  (1, 6, 2, 13),
  (1, 6, 3, 5),
  (1, 6, 3, 8),
  (1, 6, 3, 9),
  (1, 6, 3, 10),
  (1, 6, 3, 11),
  (1, 6, 3, 13)
]

def keysAtPart3 : Array (Key) := #[
  (1, 6, 4, 13),
  (1, 6, 5, 7),
  (1, 6, 5, 8),
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 11),
  (1, 6, 5, 13),
  (1, 6, 7, 8),
  (1, 6, 7, 9),
  (1, 6, 7, 10),
  (1, 6, 7, 11),
  (1, 6, 7, 13),
  (1, 6, 8, 11),
  (1, 6, 8, 13),
  (1, 6, 9, 11),
  (1, 6, 9, 13),
  (1, 6, 10, 11),
  (1, 6, 10, 13),
  (1, 6, 11, 13),
  (1, 6, 12, 13)
]

def keysAtPart4 : Array (Key) := #[
  (1, 10, 0, 4),
  (1, 10, 0, 6),
  (1, 10, 0, 7),
  (1, 10, 0, 9),
  (1, 10, 0, 11),
  (1, 10, 0, 12),
  (1, 10, 4, 5),
  (1, 10, 4, 8),
  (1, 10, 4, 11),
  (1, 10, 4, 13),
  (1, 10, 5, 6),
  (1, 10, 5, 7),
  (1, 10, 5, 9),
  (1, 10, 5, 11),
  (1, 10, 5, 12),
  (1, 10, 6, 8),
  (1, 10, 6, 11),
  (1, 10, 6, 13),
  (1, 10, 7, 8),
  (1, 10, 7, 11)
]

def keysAtPart5 : Array (Key) := #[
  (1, 10, 7, 13),
  (1, 10, 8, 11),
  (1, 10, 8, 12),
  (1, 10, 9, 13),
  (1, 10, 11, 12),
  (1, 10, 11, 13),
  (1, 10, 12, 13),
  (1, 11, 0, 6),
  (1, 11, 0, 12),
  (1, 11, 2, 6),
  (1, 11, 2, 12),
  (1, 11, 6, 8),
  (1, 11, 6, 13),
  (1, 11, 8, 12),
  (1, 11, 12, 13),
  (2, 8127, 0, 0),
  (2, 4946, 0, 0),
  (2, 4802, 0, 0),
  (2, 4308, 0, 0),
  (2, 5842, 0, 0)
]

def keysAtPart6 : Array (Key) := #[
  (2, 4316, 0, 0),
  (2, 6388, 0, 0),
  (2, 5834, 0, 0),
  (2, 7882, 0, 0),
  (2, 4208, 0, 0),
  (2, 6996, 0, 0),
  (2, 6876, 0, 0),
  (2, 7922, 0, 0),
  (2, 5970, 0, 0),
  (2, 5972, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 100 then (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)) else (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(2, 29), (7, 35), (15, 39), (21, 43), (23, 51), (24, 55), (116, 0)],
  [(130, 45), (13, 37), (20, 41), (26, 47), (28, 53), (129, 0)],
  [(130, 45), (131, 55), (129, 52), (4, 29), (9, 35), (17, 39), (27, 51), (117, 0)],
  [(0, 29), (5, 35), (10, 39), (11, 43), (12, 51), (13, 55), (116, 0)],
  [(133, 37), (132, 182), (67, 185), (68, 187), (69, 189), (118, 0)],
  [(107, 309), (109, 313), (111, 325), (112, 335), (123, 0)],
  [(108, 309), (110, 313), (113, 325), (114, 335), (123, 0)],
  [(135, 321), (136, 333), (52, 173), (54, 175), (61, 183), (62, 185), (63, 187), (64, 189), (65, 191), (66, 195), (124, 0)],
  [(1, 29), (6, 35), (14, 39), (18, 43), (19, 51), (20, 55), (116, 0)],
  [(3, 29), (8, 35), (16, 39), (22, 43), (25, 51), (26, 55), (116, 0)],
  [(82, 281), (91, 291), (98, 297), (99, 303), (100, 307), (119, 0)],
  [(81, 281), (90, 291), (95, 297), (96, 303), (97, 307), (119, 0)],
  [(137, 179), (140, 295), (141, 293), (55, 185), (57, 189), (59, 195), (126, 0)],
  [(137, 179), (138, 41), (139, 47), (140, 295), (141, 293), (142, 175), (134, 190), (72, 185), (76, 189), (126, 0)],
  [(137, 179), (86, 289), (92, 299), (93, 303), (94, 305), (142, 175), (143, 194), (53, 173), (60, 177), (71, 183), (73, 185), (75, 187), (77, 189), (78, 191), (79, 193), (115, 0)],
  [(137, 179), (53, 173), (59, 175), (60, 177), (71, 183), (73, 185), (75, 187), (77, 189), (78, 191), (79, 193), (115, 0)],
  [(144, 291), (85, 281), (102, 297), (104, 303), (106, 307), (119, 0)],
  [(144, 291), (80, 281), (87, 297), (88, 303), (89, 307), (119, 0)],
  [(140, 295), (144, 291), (145, 195), (146, 305), (147, 289), (143, 298), (83, 281), (103, 307), (128, 0)],
  [(31, 85), (39, 89), (44, 95), (48, 101), (51, 111), (122, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(137, 179), (138, 41), (139, 47), (145, 195), (149, 109), (40, 89), (46, 97), (49, 101), (50, 103), (134, 190), (125, 182), (70, 0)],
  [(137, 179), (138, 41), (139, 47), (145, 195), (149, 109), (150, 111), (134, 190), (122, 84), (74, 187), (29, 97), (30, 99), (121, 0)],
  [(148, 302), (149, 109), (151, 88), (84, 281), (101, 297), (105, 307), (32, 87), (34, 97), (35, 99), (37, 103), (38, 105), (127, 0)],
  [(137, 179), (138, 41), (139, 47), (145, 195), (55, 175), (72, 191), (134, 0)],
  [(137, 179), (138, 41), (139, 47), (145, 195), (149, 109), (153, 185), (134, 190), (74, 187), (76, 189), (152, 100), (36, 89), (45, 97), (47, 99), (121, 0)],
  [(137, 179), (138, 41), (139, 47), (145, 195), (149, 109), (154, 94), (134, 190), (33, 89), (41, 97), (42, 101), (43, 103), (70, 183), (76, 189), (125, 0)],
  [(137, 179), (140, 295), (141, 293), (145, 195), (146, 305), (147, 289), (153, 185), (155, 174), (56, 187), (57, 189), (58, 191), (120, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 150 then hintsAtPart0[i-130]?.getD [] else hintsAtPart1[i-150]?.getD [])

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (130+i)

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
theorem allSeedsChunk128 : (List.range' 128 2).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 130) : testSeed i = true := by
  have partition : List.range 130 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 2) := by decide +kernel
  have all : (List.range 130).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk0 : (List.range' 0 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk12 : (List.range' 12 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk24 : (List.range' 24 3).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 27) : testRup i = true := by
  have partition : List.range 27 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 3) := by decide +kernel
  have all : (List.range 27).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 130 156 allSeeds
  · intro j lo hi
    have check := allRup (j-130) (by omega)
    have e : 130+(j-130) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29971_aux

theorem PEqualNP.Outside.L_lib_29971 :
    let N : List (List ℕ) := [[7, 8], [2, 10], [3, 4], [4, 11], [5, 12], [6, 13], [0, 1], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [4, 5], [5, 6], [0, 6]]
    ∀ M : List (List ℕ), M.length = 14 →
      (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 12 ∧ q 0 = 13 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29971_aux.verified M hM
