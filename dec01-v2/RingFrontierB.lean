import Mathlib

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace RingFrontier

abbrev Clause := Finset (ℕ × Bool)

def Der : List (Finset (ℕ × Bool)) → ℕ → Finset (ℕ × Bool) → Prop := fun F w C =>
  ∀ R : Finset (ℕ × Bool) → Prop, (∀ D ∈ F, R D) →
    (∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
      R (C1.erase (x, true) ∪ C2.erase (x, false))) →
    R C

def Cls : List (List ℕ) → ℕ → ℕ → List (Finset (ℕ × Bool)) := fun N s t =>
  ([{(s, true)}, {(t, false)}] : List (Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, false) ((N.getD w []).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, true) ((N.getD w []).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool)))

def Ring : ℕ → ℕ → List (List ℕ) := fun k m =>
  (List.range (k * m)).map (fun v =>
    ((v / m) * m + (v % m + 1) % m) ::
      ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List ℕ)) ++
       (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List ℕ))))

abbrev Bank := Array Clause

def resolv (P N : Clause) (x : ℕ) := P.erase (x,true) ∪ N.erase (x,false)

def clean (z : Clause) : Prop := ∀ p ∈ z, (p.1,!p.2) ∉ z

instance (z : Clause) : Decidable (clean z) := inferInstanceAs (Decidable (∀ p ∈ z, (p.1,!p.2) ∉ z))

def exec (w : ℕ) (P N : Clause) (x : ℕ) : Option Clause :=
  let c := resolv P N x
  if (x,true)∈P ∧ (x,false)∈N ∧ clean c ∧ c.card ≤ w then some c else none

def cmd (w : ℕ) (bank : Bank) (p n x : ℕ) : Option Bank := do
  let a ← bank[p]?
  let b ← bank[n]?
  let c ← exec w a b x
  return bank.push c

theorem exec_sound (w : ℕ) (P N c : Clause) (x : ℕ) (out : exec w P N x = some c)
    (R : Clause → Prop)
    (rule : ∀ P N x, R P → R N → (x,true)∈P → (x,false)∈N →
      (¬ ∃ y : ℕ, (y,true)∈resolv P N x ∧ (y,false)∈resolv P N x) →
      (resolv P N x).card ≤ w → R (resolv P N x)) (hp : R P) (hn : R N) : R c := by
  by_cases h : (x,true) ∈ P ∧ (x,false) ∈ N ∧ clean (resolv P N x) ∧ (resolv P N x).card ≤ w
  · have eq : resolv P N x = c := by simpa [exec,h] using out
    subst c
    rcases h with ⟨a,b,f,g⟩
    apply rule P N x hp hn a b _ g
    rintro ⟨v,h₁,h₂⟩
    exact f (v,true) h₁ h₂
  · simp [exec,h] at out

theorem cmd_sound (w i j x : ℕ) (a b : Bank) (out : cmd w a i j x = some b)
    (R : Clause → Prop) (old : ∀ c ∈ a, R c)
    (rule : ∀ P N x, R P → R N → (x,true)∈P → (x,false)∈N →
      (¬ ∃ y : ℕ, (y,true)∈resolv P N x ∧ (y,false)∈resolv P N x) →
      (resolv P N x).card ≤ w → R (resolv P N x)) : ∀ c ∈ b, R c := by
  cases ei : a[i]? with
  | none => simp [cmd,ei] at out
  | some P =>
    cases ej : a[j]? with
    | none => simp [cmd,ei,ej] at out
    | some N =>
      cases ec : exec w P N x with
      | none => simp [cmd,ei,ej,ec] at out
      | some z =>
        have eq : a.push z=b := by simpa [cmd,ei,ej,ec] using out
        subst b
        intro c hc
        rcases Array.mem_push.mp hc with h|h
        · exact old _ h
        · subst c
          exact exec_sound w P N z x ec R rule (old _ (Array.mem_of_getElem? ei)) (old _ (Array.mem_of_getElem? ej))

def decode (x : ℕ) := (x%65536,x/65536%65536,x/4294967296)

def applyOps (w : ℕ) : List ℕ → Bank → Option Bank
  | [],a => some a
  | t::ts,a => do
    let e:=decode t
    let b ← cmd w a e.1 e.2.1 e.2.2
    applyOps w ts b

def ended (w : ℕ) (F : List Clause) (ops : List ℕ) : Bool :=
  match applyOps w ops F.toArray with
  | some b => decide ((∅ : Clause) ∈ b)
  | none => false

theorem apply_sound (w : ℕ) (ts : List ℕ) (R : Clause → Prop)
    (rule : ∀ P N x, R P → R N → (x,true)∈P → (x,false)∈N →
      (¬ ∃ y : ℕ, (y,true)∈resolv P N x ∧ (y,false)∈resolv P N x) →
      (resolv P N x).card ≤ w → R (resolv P N x)) (a b : Bank)
    (out : applyOps w ts a=some b) (old : ∀c∈a,R c) : ∀c∈b,R c := by
  induction ts generalizing a with
  | nil =>
    have eq : a=b := by simpa [applyOps] using out
    subst b;exact old
  | cons t ts ih =>
    let e:=decode t
    cases h : cmd w a e.1 e.2.1 e.2.2 with
    | none =>
      change (cmd w a e.1 e.2.1 e.2.2 >>= applyOps w ts) = some b at out
      simp [h] at out
    | some a' =>
      have next : applyOps w ts a'=some b := by
        change (cmd w a e.1 e.2.1 e.2.2 >>= applyOps w ts) = some b at out
        simpa [h] using out
      exact ih a' next (cmd_sound w _ _ _ a a' h R old rule)


def goalsAccepted (w : ℕ) (F : List Clause) (ops : List ℕ) (goals : List (ℕ × Clause)) : Bool :=
  match applyOps w ops F.toArray with
  | none => false
  | some bank => goals.all fun g => decide (bank[g.1]? = some g.2)

theorem goals_sound (w : ℕ) (F : List Clause) (ops : List ℕ) (goals : List (ℕ × Clause))
    (ok : goalsAccepted w F ops goals = true) (g : ℕ × Clause) (hg : g ∈ goals) : Der F w g.2 := by
  intro R ax rule
  cases h : applyOps w ops F.toArray with
  | none => simp [goalsAccepted, h] at ok
  | some b =>
    have all := apply_sound w ops R rule F.toArray b h (fun c hc => ax c (by simpa using hc))
    have members : goals.all (fun e => decide (b[e.1]? = some e.2)) = true := by
      simpa [goalsAccepted, h] using ok
    have read : b[g.1]? = some g.2 := of_decide_eq_true (List.all_eq_true.mp members g hg)
    exact all g.2 (Array.mem_of_getElem? read)

def certificate : List ℕ := [
  131072, 8590196739, 17180262405, 34360393737, 42949738507, 21475295259, 30065360925, 128851116063, 141736214562, 154621313061,
  176096477226, 193276608558, 240521969702, 158916345915, 249112035387, 292062363717, 313537527882, 347897790546, 468158709870, 588419629194,
  42949738688, 51552256194, 60142321860, 154631798821, 68732387526, 163221864487, 77322453192, 13172736, 94502584524, 103092650190,
  21488402619, 115977748689, 73028796615, 249122521147, 85913829578, 197582127332, 115979124945, 292072849477, 219058536521, 219058536681,
  141749321762, 236238668013, 176109584426, 270598930677, 339319455845, 339319456005, 390859850001, 511120769325, 545481031989, 85913829738,
  94502584683, 21475295596, 38678691850, 38678691871, 38678692205, 38678692209, 249112035703, 249122521463, 68732387713, 64438731138,
  81617486213, 81629741445, 81629806981, 81630331269, 81631314309, 103092650397, 34386870640, 128874054047, 120261050784, 120272781728,
  120284840352, 120285168032, 77335232934, 77322453415, 163236544930, 163236544931, 120261050796, 115990135215, 30093082632, 163237200267,
  158942298483, 158942298486, 111694840248, 73041969594, 197597593973, 240544580029, 25799033259, 150353149988, 107399807424, 64449675713,
  189008052269, 146058445170, 274904449476, 231954579909, 184713347116, 317857399162, 98809807304, 227648602569, 12914917788, 55859675595,
  180418773364, 137469165601, 266314449358, 223364579791, 352217727355, 309268119952, 262008865234, 395163730387, 90222166484, 304973414472,
  4325769642, 133174854049, 171829624893, 47272755673, 257724711386, 300678840391, 343628579222, 214763504093, 429523534302, 386564817375,
  425233219684, 472477925756, 253434659192, 253434659252, 382269784547, 167532626404, 167532364261, 296384594297, 420938711139, 420938776675,
  210479546857, 335024423402, 335024423403, 124586295726, 124586295734, 506825736685, 506825736686, 206186807791, 206173438448, 592738058621,
  592738124157, 463889170541, 463889236077, 502530703861, 502530703862, 377974751735, 377974751736, 416644923490, 416644989026, 549782684155,
  549782684156, 330729390589, 330729390590, 459594989676, 459595055212, 244846755898, 244846821819, 373679718915, 373679718916, 158928077317,
  73042035206, 287796822084, 287796887620, 154653032969, 201892233739, 201878405644, 240552575033, 30099243016, 115998654492, 326434357776,
  25804472687, 412351660129, 111703884308, 498235671061, 197583372822, 584150614153, 283502968899, 670036984345, 369384686106, 455301922923,
  541185999389, 627100745875]

def targets : List (ℕ × Clause) := [
  (543, {(25, false), (45, true), (65, false), (85, true), (105, false), (125, true), (145, false)}),
  (542, {(25, false), (45, true), (65, false), (85, true), (105, false), (125, true), (146, false)}),
  (541, {(25, false), (45, true), (65, false), (85, true), (105, false), (126, true), (146, false)}),
  (540, {(25, false), (45, true), (65, false), (85, true), (106, false), (126, true), (146, false)}),
  (538, {(25, false), (45, true), (65, false), (86, true), (106, false), (126, true), (146, false)}),
  (536, {(25, false), (45, true), (66, false), (86, true), (106, false), (126, true), (146, false)}),
  (534, {(25, false), (46, true), (66, false), (86, true), (106, false), (126, true), (146, false)}),
  (539, {(35, true), (55, false), (75, true), (95, false), (115, true), (135, false), (155, true)}),
  (537, {(35, true), (55, false), (75, true), (95, false), (115, true), (135, false), (156, true)}),
  (535, {(35, true), (55, false), (75, true), (95, false), (115, true), (136, false), (156, true)}),
  (533, {(35, true), (55, false), (75, true), (95, false), (116, true), (136, false), (156, true)}),
  (531, {(35, true), (55, false), (75, true), (96, false), (116, true), (136, false), (156, true)}),
  (528, {(35, true), (55, false), (76, true), (96, false), (116, true), (136, false), (156, true)}),
  (525, {(35, true), (56, false), (76, true), (96, false), (116, true), (136, false), (156, true)})]

private theorem certificate_valid : goalsAccepted 7 (Cls (Ring 9 20) 0 10) certificate targets = true := by
  decide +kernel

theorem fourteen_width_seven (g : ℕ × Clause) (h : g ∈ targets) :
    Der (Cls (Ring 9 20) 0 10) 7 g.2 :=
  goals_sound 7 _ certificate targets certificate_valid g h

end RingFrontier
