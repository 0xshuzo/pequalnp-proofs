import PEqualNP.Defs
open PEqualNP.ProofComplexity PEqualNP.Search

namespace PEqualNP.Outside.L_meta_9471.ClosedBanks
variable {V : Type} [DecidableEq V]
abbrev C := Clause V
def db (F : Set (C (V:=V))) (s : Set (C (V:=V))) := F ∪ s
theorem forcesMono {F G : Set (C (V:=V))} (sub : F ⊆ G) {A u}
    (p : UPForces F A u) : UPForces G A u := by
  induction p with
  | hyp h => exact .hyp h
  | unit yes mem _ ih => exact .unit (sub yes) mem ih

theorem rupMono {F G : Set (C (V:=V))} (sub : F ⊆ G) {c} (p : IsRUP F c) : IsRUP G c := by
  obtain ⟨d,h,others⟩ := p
  exact ⟨d,sub h,fun l hl => forcesMono sub (others l hl)⟩

theorem stays {F S T : Set (C (V:=V))}
    (closed : ∀ c ∈ S, IsRUP (db F T) c → c ∈ T)
    {xs : List (C (V:=V))} (p : IsRUPRun F xs) (inside : ∀ c ∈ xs, c ∈ S) :
    ∀ c ∈ xs, c ∈ T := by
  induction p with
  | nil => simp
  | @learn xs c prev step ih =>
    have old := ih (fun d hd => inside d (List.mem_cons_of_mem _ hd))
    have sub : F ∪ {q | q∈xs} ⊆ db F T :=
      fun _ h => h.elim Or.inl (fun t => Or.inr (old _ t))
    intro d hd
    rcases List.mem_cons.mp hd with rfl|earlier
    · exact closed _ (inside _ List.mem_cons_self) (rupMono sub step)
    · exact old _ earlier

theorem mustLeave {F T : Set (C (V:=V))} {xs : List (C (V:=V))}
    (p : IsRUPRun F xs) {goal : C (V:=V)} (hit : goal ∈ xs) (no : goal ∉ T) :
    ∃ c ∈ xs, IsRUP (db F T) c ∧ c ∉ T := by
  classical
  by_contra absent
  apply no
  apply stays (S:={q | q∈xs}) (F:=F) ?_ p (fun _ h => h) goal hit
  intro c hc rup
  by_contra outside
  exact absent ⟨c,hc,rup,outside⟩

end PEqualNP.Outside.L_meta_9471.ClosedBanks

open PEqualNP.ProofComplexity PEqualNP.Search
namespace PEqualNP.Outside.L_meta_9471.OneTerminal
variable {V : Type} [DecidableEq V]

abbrev BoardClause (V : Type) := Clause V
def conflict (G : Set (Clause V)) (A : Set (Literal V)) : Prop :=
  ∃ d ∈ G, ∀ l ∈ d, UPForces G A (negLit l)
def db (F : Set (Clause V)) (cs : List (Clause V)) := F ∪ {d | d ∈ cs}

@[simp] theorem inv (l : Literal V) : negLit (negLit l) = l := by
  rcases l with ⟨x,b⟩
  cases b <;> rfl

theorem not_inv (l : Literal V) : negLit l ≠ l := by
  rcases l with ⟨x,b⟩
  cases b <;> simp [negLit]

theorem carry {G H : Set (Clause V)} {A B : Set (Literal V)}
    (sub : G ⊆ H) (initial : ∀ l ∈ A, UPForces H B l)
    {l} (force : UPForces G A l) : UPForces H B l := by
  induction force with
  | hyp h => exact initial _ h
  | unit hd hl _ ih => exact .unit (sub hd) hl ih

theorem substitute {G : Set (Clause V)} {c : Clause V} {B : Set (Literal V)}
    (learn : IsRUP G c) (assumeC : ∀ l ∈ c, UPForces G B (negLit l)) : conflict G B := by
  obtain ⟨d,hd,h⟩ := learn
  refine ⟨d, hd, fun l hl => carry (fun _ hs => hs) ?_ (h l hl)⟩
  rintro _ ⟨m,hm,rfl⟩
  exact assumeC _ hm

theorem splitClause {G : Set (Clause V)} {c : Clause V} {B : Set (Literal V)}
    (extra : ∀ k ∈ c, (∀ m ∈ c, m ≠ k → UPForces G B (negLit m)) → UPForces G B k)
    {l} (force : UPForces (G ∪ {c}) ∅ l) : UPForces G B l := by
  induction force with
  | hyp h => simp at h
  | @unit d k hd hk _ ih =>
    rcases hd with hd | hd
    · exact .unit hd hk ih
    · have e : d = c := hd
      subst d
      exact extra k hk ih

theorem terminalPair {G : Set (Clause V)} {c : Clause V}
    (base : ¬ conflict G ∅) (learn : IsRUP G c) (finish : conflict (G ∪ {c}) ∅) :
    ∃ l ∈ c, IsRUP G {l} ∧ IsRUP G {negLit l} := by
  classical
  have unitExists : ∃ l ∈ c, ∀ m ∈ c, m ≠ l → UPForces G ∅ (negLit m) := by
    by_contra missing
    have pass {z} (h : UPForces (G ∪ {c}) ∅ z) : UPForces G ∅ z :=
      splitClause (fun k hk other => False.elim (missing ⟨k,hk,other⟩)) h
    obtain ⟨d,hd,dead⟩ := finish
    rcases hd with hd | hd
    · exact base ⟨d,hd,fun k hk => pass (dead k hk)⟩
    · have e : d = c := hd
      subst d
      exact base (substitute learn (fun k hk => pass (dead k hk)))
  obtain ⟨l,ml,other⟩ := unitExists
  refine ⟨l,ml,?_,?_⟩
  · have bad : conflict G {negLit l} := by
      apply substitute learn
      intro m hm
      by_cases eq : m = l
      · subst m
        exact .hyp (by simp)
      · exact carry (fun _ h => h) (by simp) (other m hm eq)
    simpa [IsRUP,conflict] using bad
  · suffices bad : conflict G {l} by simpa [IsRUP,conflict] using bad
    by_contra clean
    have notOpp (h : UPForces G {l} (negLit l)) : False := by
      generalize e : negLit l = z at h
      cases h with
      | hyp hz =>
        have eq : _ = l := hz
        exact not_inv l (e.trans eq)
      | @unit d k hd hk rest =>
        apply clean
        refine ⟨d,hd,?_⟩
        intro m hm
        by_cases eq : m = negLit l
        · subst m
          rw [inv]
          exact .hyp (by simp)
        · exact rest m hm (fun hk => eq (hk.trans e.symm))
    have pass {z} (h : UPForces (G ∪ {c}) ∅ z) : UPForces G {l} z := by
      apply splitClause (c:=c) (B:={l}) _ h
      intro k hk other'
      by_cases eq : k = l
      · subst k
        exact .hyp (by simp)
      · exact False.elim (notOpp (other' l ml (Ne.symm eq)))
    obtain ⟨d,hd,dead⟩ := finish
    rcases hd with hd | hd
    · exact clean ⟨d,hd,fun k hk => pass (dead k hk)⟩
    · have e : d = c := hd
      subst d
      exact notOpp (pass (dead l ml))


theorem asConflict (D : Set (Clause V)) : IsRUP D (∅ : Clause V) ↔ conflict D ∅ := by
  simp [IsRUP, conflict]

theorem arbitraryMiddle {F S : Set (Clause V)} {xs : List (Clause V)} {q : Clause V}
    (valid : IsRUPRun F xs) (done : (∅ : Clause V)∈xs)
    (pool : ∀ c ∈ xs, c∈S ∨ c=q ∨ c=∅) (no : (∅ : Clause V)∉S)
    (clear : ¬conflict (F∪S) ∅) :
    ∃ l ∈ q, IsRUP (F∪S) {l} ∧ IsRUP (F∪S) {negLit l} := by
  classical
  obtain ⟨t,ht,step,out⟩ := ClosedBanks.mustLeave (T:=S) valid done no
  change IsRUP (F∪S) t at step
  have qt : t=q := by
    rcases pool t ht with hs|hq|he
    · exact (out hs).elim
    · exact hq
    · exact (clear ((asConflict _).mp (he ▸ step))).elim
  subst t
  have nonempty : q ≠ ∅ := fun he => clear ((asConflict _).mp (he ▸ step))
  have outside : (∅ : Clause V) ∉ S ∪ {q} := by
    rintro (hs|hq)
    · exact no hs
    · exact nonempty (show (∅ : Clause V) = q from hq).symm
  obtain ⟨d,hd,last,away⟩ := ClosedBanks.mustLeave (T:=S∪{q}) valid done outside
  have de : d=∅ := by
    rcases pool d hd with hs|hq|he
    · exact (away (Or.inl hs)).elim
    · exact (away (Or.inr hq)).elim
    · exact he
  subst d
  apply terminalPair clear step
  apply (asConflict _).mp
  change IsRUP (F ∪ (S ∪ {q})) (∅ : Clause V) at last
  simpa only [Set.union_assoc] using last

end PEqualNP.Outside.L_meta_9471.OneTerminal
namespace PEqualNP.Outside.L_meta_9471.NineTerminal


abbrev V := Fin 6 × Fin 5
abbrev L := Literal V
abbrev C := Clause V
abbrev Val := V → Option Bool
def Holds (s : Val) (l : L) := s l.1 = some l.2
def Safe (s : Val) (c : C) : Prop :=
  (∃ l ∈ c, Holds s l) ∨
  ∃ a ∈ c, ∃ b ∈ c, a ≠ b ∧ s a.1 = none ∧ s b.1 = none
def Single (s : Val) (c : C) : Prop :=
  ∃ a ∈ c, s a.1 = none ∧ ∀ b ∈ c, b ≠ a → Holds s (negLit b)
def Ext (s t : Val) := ∀ v b, s v = some b → t v = some b
def BaseSafe (s : Val) := ∀ c ∈ PHP 6 5, Safe s c

theorem clash_holds {s : Val} {l : L} (a : Holds s l) (b : Holds s (negLit l)) : False := by
  simp only [Holds,negLit] at a b
  cases l.2 <;> simp_all

theorem unknown_of_neither {s : Val} {l : L} (a : ¬ Holds s l) (b : ¬ Holds s (negLit l)) :
    s l.1 = none := by
  simp only [Holds,negLit] at a b
  cases e : s l.1 with
  | none => rfl
  | some v => cases v <;> cases l.2 <;> simp_all

theorem safe_forces {s : Val} {G : Set C} {A : Set L}
    (gs : ∀ c ∈ G, Safe s c) (hs : ∀ l ∈ A, Holds s l) {l : L} (h : UPForces G A l) : Holds s l := by
  induction h with
  | hyp a => exact hs _ a
  | @unit d l hd hl others ih =>
    rcases gs d hd with ⟨v,hv,yes⟩ | ⟨a,ha,b,hb,ne,ua,ub⟩
    · by_cases eq : v = l
      · exact eq ▸ yes
      · exact (clash_holds yes (ih v hv eq)).elim
    · by_cases eq : a = l
      · have hit := ih b hb (by simpa [← eq] using Ne.symm ne)
        simp [Holds,negLit,ub] at hit
      · have hit := ih a ha eq
        simp [Holds,negLit,ua] at hit

theorem rup_not_dead {s : Val} {G : Set C} (gs : ∀ c ∈ G, Safe s c) {c : C} (r : IsRUP G c) :
    ¬ (∀ l ∈ c, Holds s (negLit l)) := by
  intro dead
  obtain ⟨d,hd,forces⟩ := r
  have prem : ∀ l ∈ negLit '' (↑c : Set L), Holds s l := by
    rintro l ⟨v,hv,rfl⟩
    exact dead v hv
  rcases gs d hd with ⟨v,hv,yes⟩ | ⟨v,hv,_,_,_,uv,_⟩
  · exact clash_holds yes (safe_forces gs prem (forces v hv))
  · have hit := safe_forces gs prem (forces v hv)
    simp [Holds,negLit,uv] at hit

def masks : Array (Nat × Nat) := #[(0,15125),(8,277101335),(0,15157),(0,15189),(0,15253),(16384,554188565),(49152,588791605),(65544,346471255),(4194304,134364053)]
def dict : Array (List Nat) := #[[1],[9],[17],[19],[23],[27],[0, 17],[0, 8, 23],[0, 8, 25],[9, 10],[12, 27],[2, 4, 6, 12, 14, 16, 29],[0, 8, 10, 18, 23],[0, 8, 10, 18, 25],[0, 2, 8, 10, 18, 25],[19, 22],[1, 22, 26],[5, 22, 26],[2, 6, 22, 26],[1, 12, 16, 22, 26],[5, 12, 16, 22, 26],[2, 6, 11, 12, 16, 22, 26],[5, 12, 16, 20, 22, 26],[0, 8, 20, 28],[0, 8, 10, 13, 18, 20, 28],[7, 10, 14, 18, 20, 24, 28],[32, 34, 36, 41],[32, 34, 36, 42, 44, 46],[32, 34, 36, 42, 44, 46, 51],[30, 36, 38, 40, 48, 53],[33, 40, 44, 48],[30, 34, 38, 40, 44, 48],[30, 34, 38, 40, 44, 48, 53],[32, 36, 42, 46, 48, 51],[15, 30, 40, 50],[25, 30, 40, 50],[29, 30, 40, 50],[15, 20, 22, 26, 30, 40, 50],[5, 32, 42, 52],[7, 32, 42, 52],[15, 32, 42, 52],[0, 2, 8, 15, 32, 42, 52],[7, 34, 44, 54],[17, 34, 44, 54],[19, 34, 44, 54],[29, 34, 44, 54],[30, 34, 49, 50, 54],[37, 42, 44, 52, 54],[3, 36, 46, 56],[31, 42, 46, 52, 56],[35, 42, 46, 52, 56],[0, 10, 20, 45, 50, 52, 56],[34, 36, 43, 54, 56],[41, 52, 54, 56],[4, 14, 24, 41, 52, 54, 56],[30, 32, 34, 36, 52, 54, 56],[21, 38, 48, 58],[30, 38, 43, 50, 58],[30, 38, 45, 50, 58],[2, 12, 22, 35, 50, 52, 58],[31, 44, 48, 54, 58],[33, 50, 54, 58],[4, 14, 24, 33, 50, 54, 58],[40, 42, 44, 48, 50, 54, 58]]

def lit (k : Nat) : L := ((Fin.ofNat 6 (k/2/5), Fin.ofNat 5 (k/2)), decide (k%2=0))
def member (j : Fin 64) : C := (dict[j.val]!.map lit).toFinset
def S : Set C := Set.range member
def state (i : Fin 9) : Val := fun v =>
  let b := 5*v.1.val + v.2.val
  if masks[i.val]!.1.testBit b then some true else if masks[i.val]!.2.testBit b then some false else none
local instance (s : Val) (l : L) : Decidable (Holds s l) := by unfold Holds; infer_instance
local instance (s : Val) (c : C) : Decidable (Safe s c) := by unfold Safe; infer_instance
def Check (i : Fin 9) : Prop :=
  (∀ p : Fin 6, Safe (state i) (Finset.univ.image (fun h : Fin 5 => ((p,h),true)))) ∧
  (∀ (p q : Fin 6) (h : Fin 5), p ≠ q → Safe (state i) {((p,h),false),((q,h),false)}) ∧
  (∀ j, Safe (state i) (member j))
local instance (i : Fin 9) : Decidable (Check i) := by unfold Check; infer_instance
set_option maxRecDepth 12000
set_option maxHeartbeats 3200000
theorem c0 : Check 0 := by decide +kernel
theorem c1 : Check 1 := by decide +kernel
theorem c2 : Check 2 := by decide +kernel
theorem c3 : Check 3 := by decide +kernel
theorem c4 : Check 4 := by decide +kernel
theorem c5 : Check 5 := by decide +kernel
theorem c6 : Check 6 := by decide +kernel
theorem c7 : Check 7 := by decide +kernel
theorem c8 : Check 8 := by decide +kernel
theorem audit (i : Fin 9) : Check i := by
  fin_cases i
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8

theorem assigned : ∀ v : V, ∃ i : Fin 9, state i v ≠ none := by decide +kernel
theorem stable (i : Fin 9) : ∀ d∈PHP 6 5 ∪ S, Safe (state i) d := by
  rintro d ((⟨p,rfl⟩|⟨p,q,h,ne,rfl⟩)|⟨j,rfl⟩)
  · exact (audit i).1 p
  · exact (audit i).2.1 p q h ne
  · exact (audit i).2.2 j

theorem obstruction {xs : List C} {q : C} (run : IsRUPRun (PHP 6 5) xs) (endHit : (∅ : C)∈xs)
    (pool : ∀ c ∈ xs, c∈S ∨ c=q ∨ c=∅) : False := by
  have no : (∅ : C) ∉ S := by
    intro h
    have bad := stable 0 ∅ (Or.inr h)
    simpa [Safe] using bad
  have clear : ¬ OneTerminal.conflict (PHP 6 5 ∪ S) ∅ := by
    intro cf
    exact rup_not_dead (stable 0) ((OneTerminal.asConflict _).mpr cf) (by simp)
  obtain ⟨l,_,pos,neg⟩ := OneTerminal.arbitraryMiddle run endHit pool no clear
  obtain ⟨i,fixed⟩ := assigned l.1
  obtain ⟨b,eq⟩ := Option.ne_none_iff_exists'.mp fixed
  by_cases e : b=l.2
  · apply rup_not_dead (stable i) neg
    intro z hz
    have ez := Finset.mem_singleton.mp hz
    subst z
    simpa [OneTerminal.inv,Holds,e] using eq
  · apply rup_not_dead (stable i) pos
    intro z hz
    have ez := Finset.mem_singleton.mp hz
    subst z
    have be : b = !l.2 := by cases b <;> cases v' : l.2 <;> simp_all
    simpa [Holds,negLit,be] using eq
end PEqualNP.Outside.L_meta_9471.NineTerminal
