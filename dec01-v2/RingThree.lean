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
  412323283041, 420913348707, 584124596361, 68732387526, 81617486025, 240533700646, 326434357506, 498235670826, 592725147787, 665741951313,
  665743327569, 73038364711, 73038364871, 23986176, 77333922167, 163233399157, 158938497391, 154643595301, 416631423338, 498235670890,
  412340977761, 584139735177, 588434768236, 498235670908, 416635617661, 502536274305, 330737516930, 506831503748, 502536274304, 506831503750,
  236248695163, 670039212423, 670039277959]

def targets : List (ℕ × Clause) := [
  (392, {(15, true), (75, true), (99, true), (115, true), (35, false), (95, false), (135, false)}),
  (393, {(75, true), (115, true), (154, true), (95, false), (119, false), (135, false), (174, false)}),
  (394, {(75, true), (115, true), (175, true), (95, false), (119, false), (135, false), (176, false)})]

private theorem certificate_valid : goalsAccepted 7 (Cls (Ring 9 20) 0 10) certificate targets = true := by
  decide +kernel

theorem three_physical_intermediates (g : ℕ × Clause) (h : g ∈ targets) :
    Der (Cls (Ring 9 20) 0 10) 7 g.2 :=
  goals_sound 7 _ certificate targets certificate_valid g h

end RingFrontier
