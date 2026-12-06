import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29709_aux
def base : List (List ℕ) := [[2, 8], [0, 3], [0, 1], [0, 5], [0, 6], [2, 4], [2, 7], [0, 2], [2, 9], [1, 10], [2, 11], [1, 12], [1, 2]]
def n : ℕ := 13
def s : ℕ := 1
def t : ℕ := 5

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
  [3, 9],
  [3, 11],
  [7, 9],
  [7, 11],
  [7, 13],
  [9, 19],
  [9, 21],
  [9, 23],
  [9, 25],
  [11, 19],
  [11, 21],
  [11, 23],
  [11, 25],
  [13, 19],
  [13, 21],
  [59, 67],
  [59, 69],
  [59, 71],
  [59, 73],
  [59, 75]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [59, 77],
  [61, 69],
  [65, 69],
  [67, 69],
  [67, 71],
  [67, 73],
  [67, 75],
  [67, 77],
  [69, 71],
  [69, 73],
  [69, 75],
  [69, 77],
  [71, 73],
  [71, 75],
  [71, 77],
  [83, 87],
  [83, 91],
  [83, 93],
  [83, 95],
  [83, 97]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [83, 99],
  [83, 101],
  [185, 193],
  [189, 193],
  [193, 199],
  [193, 201],
  [193, 203],
  [193, 205],
  [193, 207],
  [211, 217],
  [211, 219],
  [211, 221],
  [215, 217],
  [215, 219],
  [215, 221],
  [215, 229],
  [217, 221],
  [217, 223],
  [217, 229],
  [217, 231]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [217, 233],
  [219, 221],
  [219, 223],
  [219, 229],
  [219, 231],
  [219, 233],
  [221, 229],
  [221, 231],
  [221, 233],
  [229, 231],
  [229, 233],
  [235, 239],
  [235, 241],
  [235, 257],
  [235, 259],
  [239, 249],
  [239, 251],
  [241, 249],
  [241, 251],
  [241, 257]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [241, 259],
  [249, 257],
  [249, 259],
  [251, 257],
  [251, 259],
  [257, 259],
  [263, 269],
  [263, 271],
  [263, 273],
  [263, 279],
  [267, 269],
  [267, 271],
  [267, 273],
  [267, 279],
  [267, 285],
  [269, 273],
  [269, 275],
  [269, 285],
  [271, 285],
  [273, 285]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [279, 285],
  [287, 291],
  [287, 293],
  [291, 301],
  [291, 303],
  [291, 307],
  [293, 301],
  [293, 303],
  [293, 307],
  [66, 68, 70, 72, 74, 76],
  [58, 68, 70, 72, 74, 76],
  [8, 10, 12, 58, 66, 70, 72, 74, 76],
  [6, 10, 18, 20, 60, 64, 66, 74, 76],
  [2, 6, 18, 20, 22, 24, 86, 90, 92],
  [184, 188, 198, 200, 202, 204, 206],
  [82, 192],
  [58, 66, 68, 70],
  [86, 94, 210, 214, 220, 222, 228, 230, 232],
  [58, 66, 68, 74, 76, 216, 218, 220, 228],
  [86, 90, 92, 94, 96, 238, 240, 256, 258]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [86, 94, 96, 98, 262, 266, 272, 274, 284],
  [86, 90, 92, 94, 96, 98, 262, 266, 284],
  [86, 90, 92, 94, 96, 98, 100, 290, 292],
  [66, 68, 72, 74, 76, 214, 216, 218, 220, 234, 248, 250, 256, 258],
  [58, 66, 68, 72, 74, 216, 218, 220, 232, 234, 240, 248, 250, 256],
  [66, 68, 72, 76, 214, 216, 218, 220, 230, 234, 248, 250, 258, 266, 268, 270, 272, 278, 286, 300, 302, 306],
  [58, 66, 68, 72, 216, 218, 220, 230, 232, 234, 240, 248, 250, 268, 270, 272, 278, 284],
  [86, 90, 92, 94, 210, 214, 228, 230, 232],
  [83, 210, 214, 220, 222, 228, 230, 232],
  [193],
  [68, 70, 72, 74, 76],
  [10, 70, 74, 76, 8, 20, 72],
  [11],
  [9],
  [75],
  [70, 76, 66, 68],
  [67],
  [68, 70],
  [70],
  [233]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [217],
  [215],
  [219],
  [228],
  [235],
  [256, 238, 240],
  [268, 270, 250, 258, 248, 272, 278, 286, 300, 302, 306, 240],
  [269],
  [249],
  [256, 240],
  [284, 266, 272, 240],
  [301],
  [293, 270, 272, 278, 240],
  [285, 240],
  [272, 240],
  [240],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD [])))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 1, 4),
  (1, 0, 1, 5),
  (1, 0, 3, 4),
  (1, 0, 3, 5),
  (1, 0, 3, 6),
  (1, 0, 4, 9),
  (1, 0, 4, 10),
  (1, 0, 4, 11),
  (1, 0, 4, 12),
  (1, 0, 5, 9),
  (1, 0, 5, 10),
  (1, 0, 5, 11),
  (1, 0, 5, 12),
  (1, 0, 6, 9),
  (1, 0, 6, 10),
  (1, 2, 3, 7),
  (1, 2, 3, 8),
  (1, 2, 3, 9),
  (1, 2, 3, 10),
  (1, 2, 3, 11)
]

def keysAtPart1 : Array (Key) := #[
  (1, 2, 3, 12),
  (1, 2, 4, 8),
  (1, 2, 6, 8),
  (1, 2, 7, 8),
  (1, 2, 7, 9),
  (1, 2, 7, 10),
  (1, 2, 7, 11),
  (1, 2, 7, 12),
  (1, 2, 8, 9),
  (1, 2, 8, 10),
  (1, 2, 8, 11),
  (1, 2, 8, 12),
  (1, 2, 9, 10),
  (1, 2, 9, 11),
  (1, 2, 9, 12),
  (1, 3, 2, 4),
  (1, 3, 2, 6),
  (1, 3, 2, 7),
  (1, 3, 2, 8),
  (1, 3, 2, 9)
]

def keysAtPart2 : Array (Key) := #[
  (1, 3, 2, 10),
  (1, 3, 2, 11),
  (1, 7, 1, 5),
  (1, 7, 3, 5),
  (1, 7, 5, 8),
  (1, 7, 5, 9),
  (1, 7, 5, 10),
  (1, 7, 5, 11),
  (1, 7, 5, 12),
  (1, 8, 1, 4),
  (1, 8, 1, 5),
  (1, 8, 1, 6),
  (1, 8, 3, 4),
  (1, 8, 3, 5),
  (1, 8, 3, 6),
  (1, 8, 3, 10),
  (1, 8, 4, 6),
  (1, 8, 4, 7),
  (1, 8, 4, 10),
  (1, 8, 4, 11)
]

def keysAtPart3 : Array (Key) := #[
  (1, 8, 4, 12),
  (1, 8, 5, 6),
  (1, 8, 5, 7),
  (1, 8, 5, 10),
  (1, 8, 5, 11),
  (1, 8, 5, 12),
  (1, 8, 6, 10),
  (1, 8, 6, 11),
  (1, 8, 6, 12),
  (1, 8, 10, 11),
  (1, 8, 10, 12),
  (1, 9, 0, 2),
  (1, 9, 0, 3),
  (1, 9, 0, 11),
  (1, 9, 0, 12),
  (1, 9, 2, 7),
  (1, 9, 2, 8),
  (1, 9, 3, 7),
  (1, 9, 3, 8),
  (1, 9, 3, 11)
]

def keysAtPart4 : Array (Key) := #[
  (1, 9, 3, 12),
  (1, 9, 7, 11),
  (1, 9, 7, 12),
  (1, 9, 8, 11),
  (1, 9, 8, 12),
  (1, 9, 11, 12),
  (1, 10, 1, 4),
  (1, 10, 1, 5),
  (1, 10, 1, 6),
  (1, 10, 1, 9),
  (1, 10, 3, 4),
  (1, 10, 3, 5),
  (1, 10, 3, 6),
  (1, 10, 3, 9),
  (1, 10, 3, 12),
  (1, 10, 4, 6),
  (1, 10, 4, 7),
  (1, 10, 4, 12),
  (1, 10, 5, 12),
  (1, 10, 6, 12)
]

def keysAtPart5 : Array (Key) := #[
  (1, 10, 9, 12),
  (1, 11, 0, 2),
  (1, 11, 0, 3),
  (1, 11, 2, 7),
  (1, 11, 2, 8),
  (1, 11, 2, 10),
  (1, 11, 3, 7),
  (1, 11, 3, 8),
  (1, 11, 3, 10),
  (2, 8067, 0, 0),
  (2, 7947, 0, 0),
  (2, 7819, 0, 0),
  (2, 6355, 0, 0),
  (2, 7950, 0, 0),
  (2, 7951, 0, 0),
  (2, 8154, 0, 0),
  (2, 907, 0, 0),
  (2, 7886, 0, 0),
  (2, 6539, 0, 0),
  (2, 7182, 0, 0)
]

def keysAtPart6 : Array (Key) := #[
  (2, 6350, 0, 0),
  (2, 6158, 0, 0),
  (2, 4110, 0, 0),
  (2, 7555, 0, 0),
  (2, 3467, 0, 0),
  (2, 5507, 0, 0),
  (2, 1419, 0, 0),
  (2, 7694, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 100 then (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)) else (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(35, 87), (38, 95), (117, 0)],
  [(42, 185), (43, 189), (44, 199), (45, 201), (46, 203), (47, 205), (48, 207), (114, 0)],
  [(109, 66), (110, 58), (15, 0)],
  [(130, 68), (16, 59), (21, 61), (22, 65), (23, 67), (111, 12), (4, 7), (13, 19), (112, 0)],
  [(129, 193), (1, 3), (3, 7), (9, 19), (10, 21), (11, 23), (12, 25), (115, 82), (35, 87), (36, 91), (37, 93), (113, 0)],
  [(129, 193), (0, 3), (2, 7), (5, 19), (6, 21), (7, 23), (8, 25), (115, 82), (35, 87), (36, 91), (37, 93), (113, 0)],
  [(19, 59), (26, 67), (30, 69), (33, 71), (116, 0)],
  [(134, 75), (116, 58), (109, 72), (18, 0)],
  [(134, 75), (15, 59), (23, 69), (24, 71), (25, 73), (27, 77), (110, 0)],
  [(136, 67), (116, 58), (135, 76), (20, 0)],
  [(132, 11), (133, 9), (134, 75), (136, 67), (137, 68), (16, 59), (29, 73), (31, 77), (111, 12), (131, 20), (14, 0)],
  [(134, 75), (136, 67), (138, 70), (60, 217), (65, 219), (68, 221), (70, 229), (17, 59), (28, 69), (34, 77), (118, 0)],
  [(129, 193), (139, 233), (49, 211), (52, 215), (56, 221), (57, 223), (58, 229), (59, 231), (115, 82), (128, 0)],
  [(134, 75), (136, 67), (138, 70), (140, 217), (53, 219), (54, 221), (55, 229), (17, 59), (28, 69), (34, 77), (118, 0)],
  [(129, 193), (139, 233), (141, 215), (50, 211), (61, 221), (62, 223), (63, 229), (64, 231), (115, 82), (128, 0)],
  [(129, 193), (134, 75), (136, 67), (138, 70), (139, 233), (140, 217), (141, 215), (142, 219), (115, 82), (17, 59), (28, 69), (34, 77), (35, 87), (36, 91), (37, 93), (38, 95), (118, 220), (51, 211), (67, 231), (127, 0)],
  [(129, 193), (71, 239), (72, 241), (73, 257), (74, 259), (115, 82), (35, 87), (36, 91), (37, 93), (38, 95), (39, 97), (119, 0)],
  [(129, 193), (134, 75), (136, 67), (138, 70), (139, 233), (140, 217), (142, 219), (143, 228), (144, 235), (115, 82), (17, 59), (28, 69), (32, 73), (66, 221), (35, 87), (36, 91), (37, 93), (38, 95), (39, 97), (119, 258), (82, 249), (84, 251), (124, 0)],
  [(136, 67), (138, 70), (139, 233), (140, 217), (141, 215), (142, 219), (143, 228), (144, 235), (17, 59), (28, 69), (32, 73), (34, 77), (66, 221), (69, 231), (125, 266), (126, 284), (94, 0)],
  [(129, 193), (86, 263), (90, 267), (95, 273), (96, 275), (97, 285), (115, 82), (35, 87), (38, 95), (39, 97), (40, 99), (120, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(75, 239), (77, 241), (81, 257), (145, 0)],
  [(134, 75), (136, 67), (138, 70), (139, 233), (140, 217), (142, 219), (143, 228), (144, 235), (148, 249), (145, 238), (17, 59), (28, 69), (32, 73), (66, 221), (76, 251), (124, 0)],
  [(129, 193), (136, 67), (138, 70), (139, 233), (140, 217), (142, 219), (143, 228), (144, 235), (147, 269), (148, 249), (149, 256), (115, 82), (17, 59), (28, 69), (32, 73), (66, 221), (69, 231), (83, 251), (35, 87), (36, 91), (37, 93), (38, 95), (39, 97), (40, 99), (121, 262), (87, 271), (89, 279), (126, 0)],
  [(129, 193), (103, 291), (106, 293), (115, 82), (35, 87), (36, 91), (37, 93), (38, 95), (39, 97), (40, 99), (41, 101), (122, 0)],
  [(147, 269), (148, 249), (151, 301), (102, 287), (107, 303), (108, 307), (149, 256), (83, 251), (85, 259), (146, 0)],
  [(129, 193), (136, 67), (138, 70), (140, 217), (141, 215), (142, 219), (143, 228), (144, 235), (147, 269), (148, 249), (151, 301), (94, 267), (98, 271), (99, 273), (100, 279), (149, 256), (115, 82), (28, 69), (32, 73), (34, 77), (66, 221), (69, 231), (152, 293), (83, 251), (85, 259), (35, 87), (36, 91), (37, 93), (38, 95), (39, 97), (40, 99), (41, 101), (122, 290), (101, 287), (104, 303), (105, 307), (125, 0)],
  [(136, 67), (138, 70), (139, 233), (140, 217), (142, 219), (143, 228), (144, 235), (147, 269), (148, 249), (149, 256), (153, 285), (17, 59), (28, 69), (32, 73), (66, 221), (69, 231), (83, 251), (150, 266), (91, 271), (93, 279), (126, 0)],
  [(129, 193), (153, 285), (154, 272), (115, 82), (88, 263), (92, 267), (35, 87), (36, 91), (37, 93), (38, 95), (39, 97), (40, 99), (121, 0)],
  [(134, 75), (136, 67), (138, 70), (140, 217), (141, 215), (142, 219), (143, 228), (144, 235), (148, 249), (155, 240), (28, 69), (32, 73), (34, 77), (66, 221), (78, 251), (79, 257), (80, 259), (123, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 148 then hintsAtPart0[i-128]?.getD [] else hintsAtPart1[i-148]?.getD [])

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (128+i)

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
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 128) : testSeed i = true := by
  have partition : List.range 128 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) := by decide +kernel
  have all : (List.range 128).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk0 : (List.range' 0 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk12 : (List.range' 12 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk24 : (List.range' 24 5).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 29) : testRup i = true := by
  have partition : List.range 29 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 5) := by decide +kernel
  have all : (List.range 29).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 128 156 allSeeds
  · intro j lo hi
    have check := allRup (j-128) (by omega)
    have e : 128+(j-128) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29709_aux

theorem PEqualNP.Outside.L_lib_29709 :
    let N : List (List ℕ) := [[2, 8], [0, 3], [0, 1], [0, 5], [0, 6], [2, 4], [2, 7], [0, 2], [2, 9], [1, 10], [2, 11], [1, 12], [1, 2]]
    ∀ M : List (List ℕ), M.length = 13 →
      (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 5 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29709_aux.verified M hM
