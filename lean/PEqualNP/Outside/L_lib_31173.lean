import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_31173_aux
def base : List (List ℕ) := [[3, 4], [18, 19], [27, 28], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 8, 9], [2, 9, 10], [1, 10, 11], [2, 11, 12], [1, 12, 13], [2, 13, 14], [1, 14, 15], [2, 15, 16], [1, 16, 17], [1, 2, 17], [1, 2], [2, 19, 20], [0, 20, 21], [2, 21, 22], [0, 22, 23], [2, 23, 24], [0, 24, 25], [2, 25, 26], [0, 2, 26], [0, 2], [0, 28, 29], [1, 29, 30], [0, 30, 31], [0, 1, 31], [0, 1]]
def n : ℕ := 32
def s : ℕ := 18
def t : ℕ := 28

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
  [1097, 1101],
  [1097, 1105],
  [1097, 1107],
  [1097, 1111],
  [1097, 1117],
  [1097, 1119],
  [1097, 1127],
  [1097, 1131],
  [1097, 1133],
  [1097, 1135],
  [1097, 1137],
  [1097, 1139],
  [1097, 1141],
  [1097, 1143],
  [1097, 1145],
  [1097, 1147],
  [1097, 1149],
  [1097, 1151],
  [1101, 1103],
  [1101, 1107]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [1101, 1111],
  [1101, 1115],
  [1101, 1117],
  [1101, 1119],
  [1101, 1121],
  [1101, 1127],
  [1101, 1131],
  [1101, 1133],
  [1101, 1135],
  [1101, 1137],
  [1101, 1139],
  [1101, 1141],
  [1101, 1143],
  [1101, 1145],
  [1101, 1147],
  [1101, 1149],
  [1101, 1151],
  [1103, 1105],
  [1105, 1107],
  [1105, 1111]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [1105, 1115],
  [1105, 1117],
  [1105, 1119],
  [1105, 1121],
  [1105, 1127],
  [1105, 1131],
  [1105, 1133],
  [1105, 1135],
  [1105, 1137],
  [1105, 1139],
  [1105, 1141],
  [1105, 1143],
  [1105, 1145],
  [1105, 1147],
  [1105, 1149],
  [1105, 1151],
  [1109, 1111],
  [1109, 1127],
  [1109, 1131],
  [1109, 1135]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [1109, 1139],
  [1109, 1145],
  [1109, 1149],
  [1111, 1113],
  [1111, 1117],
  [1111, 1121],
  [1111, 1133],
  [1111, 1137],
  [1111, 1141],
  [1111, 1143],
  [1111, 1147],
  [1111, 1151],
  [1113, 1127],
  [1113, 1131],
  [1113, 1135],
  [1113, 1139],
  [1113, 1145],
  [1113, 1149],
  [1115, 1117],
  [1115, 1119]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [1115, 1133],
  [1115, 1137],
  [1115, 1141],
  [1115, 1143],
  [1115, 1147],
  [1115, 1151],
  [1117, 1127],
  [1117, 1131],
  [1117, 1135],
  [1117, 1139],
  [1117, 1145],
  [1117, 1149],
  [1119, 1121],
  [1121, 1127],
  [1121, 1131],
  [1121, 1133],
  [1121, 1135],
  [1121, 1137],
  [1121, 1139],
  [1121, 1141]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [1121, 1143],
  [1121, 1145],
  [1121, 1147],
  [1121, 1149],
  [1121, 1151],
  [1125, 1127],
  [1125, 1131],
  [1125, 1135],
  [1125, 1139],
  [1125, 1145],
  [1125, 1149],
  [1127, 1129],
  [1127, 1133],
  [1127, 1137],
  [1127, 1141],
  [1127, 1143],
  [1127, 1147],
  [1127, 1151],
  [1129, 1131],
  [1129, 1135]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [1129, 1139],
  [1129, 1145],
  [1129, 1149],
  [1131, 1133],
  [1131, 1137],
  [1131, 1141],
  [1131, 1143],
  [1131, 1147],
  [1131, 1151],
  [1133, 1135],
  [1133, 1139],
  [1133, 1145],
  [1133, 1149],
  [1135, 1137],
  [1135, 1141],
  [1135, 1143],
  [1135, 1147],
  [1135, 1151],
  [1137, 1139],
  [1137, 1145]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [1137, 1149],
  [1139, 1141],
  [1139, 1143],
  [1139, 1147],
  [1139, 1151],
  [1141, 1145],
  [1141, 1149],
  [1143, 1145],
  [1143, 1149],
  [1145, 1147],
  [1145, 1151],
  [1147, 1149],
  [1149, 1151],
  [1096, 1100, 1104, 1110, 1114, 1120, 1126, 1130, 1134, 1138, 1144, 1146, 1148, 1150],
  [1100, 1104, 1110, 1118, 1126, 1130, 1134, 1138, 1144, 1146, 1148, 1150],
  [1096, 1102, 1106, 1110, 1114, 1118, 1126, 1130, 1134, 1138, 1144, 1146, 1148, 1150],
  [1096, 1100, 1104, 1108, 1112, 1116, 1120, 1126, 1130, 1134, 1138, 1144, 1146, 1148, 1150],
  [1096, 1100, 1104, 1110, 1114, 1120, 1126, 1130, 1134, 1138, 1144, 1148],
  [1096, 1100, 1104, 1108, 1112, 1116, 1120, 1124, 1128, 1132, 1136, 1140, 1142, 1146, 1150],
  [1101, 1106, 1110, 1114, 1118, 1126, 1130, 1134, 1138, 1144, 1146, 1148, 1150]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [1106, 1110, 1114, 1118, 1126, 1130, 1134, 1138, 1144, 1146, 1148, 1150],
  [1110, 1114, 1120, 1126, 1130, 1134, 1138, 1144, 1146, 1148, 1150, 1118],
  [1111, 1116, 1120, 1126, 1130, 1134, 1138, 1144, 1146, 1148, 1150],
  [1116, 1118, 1126, 1130, 1134, 1138, 1144, 1146, 1148, 1150, 1120],
  [1117, 1120, 1126, 1130, 1134, 1138, 1144, 1148],
  [1120, 1126, 1130, 1134, 1138, 1144, 1148, 1146, 1150],
  [1126, 1130, 1134, 1138, 1144, 1146, 1148, 1150],
  [1127, 1132, 1136, 1140, 1142, 1146, 1150],
  [1132, 1134, 1140, 1142, 1146, 1150, 1136, 1138, 1144, 1148],
  [1134, 1136, 1144, 1146, 1148, 1150, 1140, 1142, 1138],
  [1136, 1138, 1142, 1146, 1150, 1144, 1148, 1140],
  [1138, 1140, 1146, 1148, 1150, 1142, 1144],
  [1140, 1142, 1146, 1150, 1148, 1144],
  [1141],
  [1144, 1148, 1146, 1138, 1150],
  [1145],
  [1148, 1146, 1150],
  [1146, 1150],
  [1147],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD []))))

def keysAtPart0 : Array (Key) := #[
  (1, 17, 4, 6),
  (1, 17, 4, 8),
  (1, 17, 4, 9),
  (1, 17, 4, 11),
  (1, 17, 4, 14),
  (1, 17, 4, 15),
  (1, 17, 4, 19),
  (1, 17, 4, 21),
  (1, 17, 4, 22),
  (1, 17, 4, 23),
  (1, 17, 4, 24),
  (1, 17, 4, 25),
  (1, 17, 4, 26),
  (1, 17, 4, 27),
  (1, 17, 4, 28),
  (1, 17, 4, 29),
  (1, 17, 4, 30),
  (1, 17, 4, 31),
  (1, 17, 6, 7),
  (1, 17, 6, 9)
]

def keysAtPart1 : Array (Key) := #[
  (1, 17, 6, 11),
  (1, 17, 6, 13),
  (1, 17, 6, 14),
  (1, 17, 6, 15),
  (1, 17, 6, 16),
  (1, 17, 6, 19),
  (1, 17, 6, 21),
  (1, 17, 6, 22),
  (1, 17, 6, 23),
  (1, 17, 6, 24),
  (1, 17, 6, 25),
  (1, 17, 6, 26),
  (1, 17, 6, 27),
  (1, 17, 6, 28),
  (1, 17, 6, 29),
  (1, 17, 6, 30),
  (1, 17, 6, 31),
  (1, 17, 7, 8),
  (1, 17, 8, 9),
  (1, 17, 8, 11)
]

def keysAtPart2 : Array (Key) := #[
  (1, 17, 8, 13),
  (1, 17, 8, 14),
  (1, 17, 8, 15),
  (1, 17, 8, 16),
  (1, 17, 8, 19),
  (1, 17, 8, 21),
  (1, 17, 8, 22),
  (1, 17, 8, 23),
  (1, 17, 8, 24),
  (1, 17, 8, 25),
  (1, 17, 8, 26),
  (1, 17, 8, 27),
  (1, 17, 8, 28),
  (1, 17, 8, 29),
  (1, 17, 8, 30),
  (1, 17, 8, 31),
  (1, 17, 10, 11),
  (1, 17, 10, 19),
  (1, 17, 10, 21),
  (1, 17, 10, 23)
]

def keysAtPart3 : Array (Key) := #[
  (1, 17, 10, 25),
  (1, 17, 10, 28),
  (1, 17, 10, 30),
  (1, 17, 11, 12),
  (1, 17, 11, 14),
  (1, 17, 11, 16),
  (1, 17, 11, 22),
  (1, 17, 11, 24),
  (1, 17, 11, 26),
  (1, 17, 11, 27),
  (1, 17, 11, 29),
  (1, 17, 11, 31),
  (1, 17, 12, 19),
  (1, 17, 12, 21),
  (1, 17, 12, 23),
  (1, 17, 12, 25),
  (1, 17, 12, 28),
  (1, 17, 12, 30),
  (1, 17, 13, 14),
  (1, 17, 13, 15)
]

def keysAtPart4 : Array (Key) := #[
  (1, 17, 13, 22),
  (1, 17, 13, 24),
  (1, 17, 13, 26),
  (1, 17, 13, 27),
  (1, 17, 13, 29),
  (1, 17, 13, 31),
  (1, 17, 14, 19),
  (1, 17, 14, 21),
  (1, 17, 14, 23),
  (1, 17, 14, 25),
  (1, 17, 14, 28),
  (1, 17, 14, 30),
  (1, 17, 15, 16),
  (1, 17, 16, 19),
  (1, 17, 16, 21),
  (1, 17, 16, 22),
  (1, 17, 16, 23),
  (1, 17, 16, 24),
  (1, 17, 16, 25),
  (1, 17, 16, 26)
]

def keysAtPart5 : Array (Key) := #[
  (1, 17, 16, 27),
  (1, 17, 16, 28),
  (1, 17, 16, 29),
  (1, 17, 16, 30),
  (1, 17, 16, 31),
  (1, 17, 18, 19),
  (1, 17, 18, 21),
  (1, 17, 18, 23),
  (1, 17, 18, 25),
  (1, 17, 18, 28),
  (1, 17, 18, 30),
  (1, 17, 19, 20),
  (1, 17, 19, 22),
  (1, 17, 19, 24),
  (1, 17, 19, 26),
  (1, 17, 19, 27),
  (1, 17, 19, 29),
  (1, 17, 19, 31),
  (1, 17, 20, 21),
  (1, 17, 20, 23)
]

def keysAtPart6 : Array (Key) := #[
  (1, 17, 20, 25),
  (1, 17, 20, 28),
  (1, 17, 20, 30),
  (1, 17, 21, 22),
  (1, 17, 21, 24),
  (1, 17, 21, 26),
  (1, 17, 21, 27),
  (1, 17, 21, 29),
  (1, 17, 21, 31),
  (1, 17, 22, 23),
  (1, 17, 22, 25),
  (1, 17, 22, 28),
  (1, 17, 22, 30),
  (1, 17, 23, 24),
  (1, 17, 23, 26),
  (1, 17, 23, 27),
  (1, 17, 23, 29),
  (1, 17, 23, 31),
  (1, 17, 24, 25),
  (1, 17, 24, 28)
]

def keysAtPart7 : Array (Key) := #[
  (1, 17, 24, 30),
  (1, 17, 25, 26),
  (1, 17, 25, 27),
  (1, 17, 25, 29),
  (1, 17, 25, 31),
  (1, 17, 26, 28),
  (1, 17, 26, 30),
  (1, 17, 27, 28),
  (1, 17, 27, 30),
  (1, 17, 28, 29),
  (1, 17, 28, 31),
  (1, 17, 29, 30),
  (1, 17, 30, 31),
  (2, 223794857, 0, 0),
  (2, 223835833, 0, 0),
  (2, 223827305, 0, 0),
  (2, 223783593, 0, 0),
  (2, 2908149417, 0, 0),
  (2, 2908050774, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else keysAtPart7[i-140]?.getD (3,0,0,0))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(0, 1097), (18, 1103), (155, 0)],
  [(159, 1101), (154, 1104), (1, 1097), (37, 1103), (155, 0)],
  [(160, 1106), (2, 1097), (19, 1101), (38, 1105), (153, 0)],
  [(3, 1097), (20, 1101), (39, 1105), (56, 1109), (63, 1113), (156, 0)],
  [(162, 1111), (161, 1114), (21, 1101), (40, 1105), (154, 0)],
  [(4, 1097), (22, 1101), (41, 1105), (64, 1111), (78, 1115), (157, 0)],
  [(164, 1117), (162, 1111), (163, 1118), (5, 1097), (23, 1101), (42, 1105), (79, 1115), (153, 0)],
  [(165, 1120), (24, 1101), (43, 1105), (65, 1111), (92, 1119), (154, 0)],
  [(6, 1097), (25, 1101), (44, 1105), (57, 1109), (72, 1113), (86, 1117), (93, 1121), (105, 1125), (111, 1129), (158, 0)],
  [(167, 1127), (166, 1130), (7, 1097), (26, 1101), (45, 1105), (58, 1109), (73, 1113), (87, 1117), (94, 1121), (106, 1125), (118, 1129), (158, 0)],
  [(168, 1132), (8, 1097), (27, 1101), (46, 1105), (66, 1111), (80, 1115), (95, 1121), (112, 1127), (123, 1131), (153, 0)],
  [(169, 1134), (9, 1097), (28, 1101), (47, 1105), (59, 1109), (74, 1113), (88, 1117), (96, 1121), (107, 1125), (119, 1129), (129, 1133), (158, 0)],
  [(170, 1136), (10, 1097), (29, 1101), (48, 1105), (67, 1111), (81, 1115), (97, 1121), (113, 1127), (124, 1131), (133, 1135), (153, 0)],
  [(171, 1138), (11, 1097), (30, 1101), (49, 1105), (60, 1109), (75, 1113), (89, 1117), (98, 1121), (108, 1125), (120, 1129), (130, 1133), (138, 1137), (158, 0)],
  [(12, 1097), (31, 1101), (50, 1105), (68, 1111), (82, 1115), (99, 1121), (114, 1127), (125, 1131), (134, 1135), (141, 1139), (145, 1145), (146, 1149), (157, 0)],
  [(173, 1141), (171, 1142), (13, 1097), (32, 1101), (51, 1105), (69, 1111), (83, 1115), (100, 1121), (115, 1127), (126, 1131), (135, 1135), (153, 0)],
  [(173, 1141), (14, 1097), (33, 1101), (52, 1105), (61, 1109), (76, 1113), (90, 1117), (101, 1121), (109, 1125), (121, 1129), (131, 1133), (139, 1137), (147, 1143), (149, 1147), (150, 1151), (158, 0)],
  [(173, 1141), (175, 1145), (172, 1142), (174, 1138), (142, 0)],
  [(173, 1141), (176, 1148), (16, 1097), (35, 1101), (54, 1105), (62, 1109), (77, 1113), (91, 1117), (103, 1121), (110, 1125), (122, 1129), (132, 1133), (140, 1137), (148, 1143), (158, 0)],
  [(175, 1145), (15, 1097), (34, 1101), (53, 1105), (70, 1111), (84, 1115), (102, 1121), (116, 1127), (127, 1131), (136, 1135), (143, 1139), (151, 1149), (157, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(175, 1145), (178, 1147), (177, 1150), (17, 1097), (36, 1101), (55, 1105), (71, 1111), (85, 1115), (104, 1121), (117, 1127), (128, 1131), (137, 1135), (144, 1139), (152, 1149), (157, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 179 then hintsAtPart0[i-159]?.getD [] else hintsAtPart1[i-179]?.getD [])

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (159+i)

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
theorem allSeedsChunk144 : (List.range' 144 15).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 159) : testSeed i = true := by
  have partition : List.range 159 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 15) := by decide +kernel
  have all : (List.range 159).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk0 : (List.range' 0 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk12 : (List.range' 12 9).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 21) : testRup i = true := by
  have partition : List.range 21 = (List.range' 0 12) ++ (List.range' 12 9) := by decide +kernel
  have all : (List.range 21).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 159 179 allSeeds
  · intro j lo hi
    have check := allRup (j-159) (by omega)
    have e : 159+(j-159) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_31173_aux

theorem PEqualNP.Outside.L_lib_31173 :
    let N : List (List ℕ) := [[3, 4], [18, 19], [27, 28], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 8, 9], [2, 9, 10], [1, 10, 11], [2, 11, 12], [1, 12, 13], [2, 13, 14], [1, 14, 15], [2, 15, 16], [1, 16, 17], [1, 2, 17], [1, 2], [2, 19, 20], [0, 20, 21], [2, 21, 22], [0, 22, 23], [2, 23, 24], [0, 24, 25], [2, 25, 26], [0, 2, 26], [0, 2], [0, 28, 29], [1, 29, 30], [0, 30, 31], [0, 1, 31], [0, 1]]
    ∀ M : List (List ℕ), M.length = 32 →
      (∀ v : ℕ, v < 32 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 32 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 18 ∧ q 0 = 28 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_31173_aux.verified M hM
