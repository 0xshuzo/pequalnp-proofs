import PEqualNP.Defs

open PEqualNP.ProofComplexity PEqualNP.Search
namespace PEqualNP.Outside.L_meta_9248.First

abbrev V := Fin 5 × Fin 4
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
def BaseSafe (s : Val) := ∀ c ∈ PHP 5 4, Safe s c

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

theorem single_of_not_safe {s : Val} {c : C} (ns : ¬ Safe s c) (nd : ¬ ∀ l ∈ c, Holds s (negLit l)) :
    Single s c := by
  classical
  push Not at nd
  obtain ⟨a,ha,hna⟩ := nd
  have noyes : ∀ l ∈ c, ¬ Holds s l := fun l hl yes => ns (Or.inl ⟨l,hl,yes⟩)
  have ua := unknown_of_neither (noyes a ha) hna
  refine ⟨a,ha,ua,?_⟩
  intro b hb ne
  by_contra nb
  exact ns (Or.inr ⟨a,ha,b,hb,Ne.symm ne,ua,unknown_of_neither (noyes b hb) nb⟩)

def Proper (c : C) : Prop := ∀ l∈c, negLit l∉c
def Dead (s : Val) (c : C) : Prop := ∀ l∈c, Holds s (negLit l)

theorem negneg (l : L) : negLit (negLit l)=l := by
  obtain ⟨v,b⟩ := l
  cases b <;> rfl

theorem capture {G : Set C} {c : C} (ok : Proper c) (bad : ¬ IsRUP G c) :
    ∃ s : Val, (∀ d∈G, Safe s d) ∧ Dead s c := by
  classical
  let A := negLit '' (↑c : Set L)
  let F := UPForces G A
  have fromAssum {l : L} (hl : F l) (hn : F (negLit l)) : l∈A := by
    cases hl with
    | hyp a => exact a
    | @unit d p hd hp other =>
      exfalso
      apply bad
      refine ⟨d,hd,?_⟩
      intro u hu
      by_cases e : u=l
      · subst u
        exact hn
      · exact other u hu e
  have noPair {l : L} (hl : F l) (hn : F (negLit l)) : False := by
    obtain ⟨a,ha,ra⟩ := fromAssum hl hn
    obtain ⟨b,hb,rb⟩ := fromAssum hn (by simpa only [negneg] using hl)
    have eq : b=l := by simpa only [negneg] using congrArg negLit rb
    exact ok a ha ((ra.trans eq.symm).symm ▸ hb)
  let s : Val := fun i => if F (i,true) then some true else if F (i,false) then some false else none
  have same (l : L) : Holds s l ↔ F l := by
    rcases l with ⟨v,b⟩
    have imp : F (v,true) → ¬ F (v,false) := fun x y => noPair x y
    cases b <;> by_cases ht : F (v,true) <;> by_cases hf : F (v,false) <;>
      simp_all [Holds,s]
  refine ⟨s,?_,?_⟩
  · intro d hd
    have live : ¬Dead s d := fun dead => bad ⟨d,hd,fun l hl => (same _).1 (dead l hl)⟩
    by_contra ns
    obtain ⟨l,hl,unknown,rest⟩ := single_of_not_safe ns live
    have h : Holds s l := (same l).2 (.unit hd hl (fun k hk ne => (same _).1 (rest k hk ne)))
    simp [Holds,unknown] at h
  · intro l hl
    exact (same _).2 (.hyp ⟨l,hl,rfl⟩)

abbrev P := Fin 5
abbrev H := Fin 4
def threeNeg : Set C := {c | ∃ (p : P) (a b d : H), a≠b ∧ a≠d ∧ b≠d ∧
  c={((p,a),false),((p,b),false),((p,d),false)}}
end PEqualNP.Outside.L_meta_9248.First

open PEqualNP.ProofComplexity PEqualNP.Search
namespace PEqualNP.Outside.L_meta_9248.Pivot
abbrev P := Fin 5
abbrev H := Fin 4
abbrev V := P × H
abbrev L := Literal V
abbrev C := Clause V
def idV (v : V) := 4*v.1.val + v.2.val

def needStep (s : List V) (b : Bool) (x : V) (l : L) : Bool :=
  if b then decide (l=(x,false)) else
    l.2 && decide (l.1.1=x.1) && !(s.map Prod.snd).contains l.1.2 && decide (l.1.2≠x.2)
def needEnd (s : List V) (p : P) (l : L) : Bool :=
  l.2 && decide (l.1.1=p) && !(s.map Prod.snd).contains l.1.2
def need (k : Nat) (x y z : V) (l : L) : Bool :=
  if k<2 then needStep [] (decide (k=1)) x l || needEnd [x] y.1 l else
    needStep [] (decide (3≤k)) x l || needStep [x] (decide (4≤k)) y l ||
    needStep [y,x] (decide (5≤k)) z l
def valid (k : Nat) (x y z : V) : Bool :=
  if k<2 then decide (x.1≠y.1 ∧ z=((0,0):V)) else
   decide (x.2≠y.2 ∧ x.2≠z.2 ∧ y.2≠z.2 ∧ (4≤k ∨ x.1≠y.1) ∧ (5≤k ∨ (x.1≠z.1 ∧ y.1≠z.1)))

def rep : Nat → List L
  | 0 => [((0,0),true),((0,1),true),((0,2),true),((1,0),true),((1,1),true),((1,2),true)]
  | 1 => [((0,1),true),((0,2),true),((0,3),true),((1,1),true),((1,2),true),((1,3),true)]
  | 2 => [((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true)]
  | 3 => [((1,1),true),((1,2),true),((1,3),true),((2,1),true),((2,2),true),((2,3),true)]
  | 4 => [((0,0),true),((0,1),true),((0,2),true),((1,0),true),((1,1),true),((2,0),true)]
  | 5 => [((0,0),true),((0,1),true),((1,0),true),((1,1),true),((1,2),true),((2,0),true)]
  | 6 => [((0,0),true),((0,1),true),((0,2),true),((1,0),true),((1,1),true),((2,1),true)]
  | 7 => [((0,0),true),((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true)]
  | 8 => [((0,1),true),((0,2),true),((0,3),true),((1,1),true),((1,2),true),((2,1),true)]
  | 9 => [((0,0),true),((0,1),true),((1,0),true),((1,1),true),((1,2),true),((2,1),true)]
  | 10 => [((0,1),true),((0,2),true),((1,0),true),((1,1),true),((1,2),true),((2,1),true)]
  | 11 => [((0,1),true),((0,2),true),((1,1),true),((1,2),true),((1,3),true),((2,1),true)]
  | 12 => [((0,0),true),((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,1),true)]
  | 13 => [((0,1),true),((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,1),true)]
  | 14 => [((0,1),true),((1,0),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true)]
  | 15 => [((0,1),true),((1,1),true),((1,2),true),((1,3),true),((2,1),true),((2,2),true)]
  | 16 => [((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,1),true),((3,0),true)]
  | 17 => [((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,1),true),((3,1),true)]
  | 18 => [((1,0),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true)]
  | 19 => [((1,1),true),((1,2),true),((1,3),true),((2,1),true),((2,2),true),((3,1),true)]
  | 20 => [((0,0),true),((0,1),true),((0,2),true),((1,3),false)]
  | 21 => [((0,1),true),((0,2),true),((0,3),true),((1,0),false)]
  | 22 => [((0,3),false),((1,0),true),((1,1),true),((1,2),true)]
  | 23 => [((1,0),true),((1,1),true),((1,2),true),((2,3),false)]
  | 24 => [((0,0),false),((1,1),true),((1,2),true),((1,3),true)]
  | 25 => [((1,1),true),((1,2),true),((1,3),true),((2,0),false)]
  | 26 => [((0,0),true),((0,1),true),((1,0),true),((2,2),false)]
  | 27 => [((0,0),true),((0,1),true),((1,1),true),((2,2),false)]
  | 28 => [((0,1),true),((0,2),true),((1,1),true),((2,0),false)]
  | 29 => [((0,1),true),((0,2),true),((1,1),true),((2,3),false)]
  | 30 => [((0,0),true),((1,0),true),((1,1),true),((2,2),false)]
  | 31 => [((0,1),true),((1,0),true),((1,1),true),((2,2),false)]
  | 32 => [((0,1),true),((1,1),true),((1,2),true),((2,0),false)]
  | 33 => [((0,1),true),((1,1),true),((1,2),true),((2,3),false)]
  | 34 => [((0,2),false),((1,0),true),((1,1),true),((2,0),true)]
  | 35 => [((1,0),true),((1,1),true),((2,0),true),((3,2),false)]
  | 36 => [((0,2),false),((1,0),true),((1,1),true),((2,1),true)]
  | 37 => [((1,0),true),((1,1),true),((2,1),true),((3,2),false)]
  | 38 => [((0,0),false),((1,1),true),((1,2),true),((2,1),true)]
  | 39 => [((0,3),false),((1,1),true),((1,2),true),((2,1),true)]
  | 40 => [((1,1),true),((1,2),true),((2,1),true),((3,0),false)]
  | 41 => [((1,1),true),((1,2),true),((2,1),true),((3,3),false)]
  | 42 => [((0,0),true),((1,1),false),((1,2),false)]
  | 43 => [((0,1),true),((1,0),false),((1,2),false)]
  | 44 => [((0,1),true),((1,2),false),((1,3),false)]
  | 45 => [((0,1),false),((0,2),false),((1,0),true)]
  | 46 => [((1,0),true),((2,1),false),((2,2),false)]
  | 47 => [((0,0),false),((0,2),false),((1,1),true)]
  | 48 => [((0,2),false),((0,3),false),((1,1),true)]
  | 49 => [((1,1),true),((2,0),false),((2,2),false)]
  | 50 => [((1,1),true),((2,2),false),((2,3),false)]
  | 51 => [((0,0),false),((0,1),false),((0,2),false)]
  | 52 => [((0,1),false),((0,2),false),((0,3),false)]
  | 53 => [((1,0),false),((1,1),false),((1,2),false)]
  | 54 => [((1,1),false),((1,2),false),((1,3),false)]
  | 55 => [((0,0),true),((1,2),false),((2,1),false)]
  | 56 => [((0,1),true),((1,2),false),((2,0),false)]
  | 57 => [((0,1),true),((1,3),false),((2,2),false)]
  | 58 => [((0,2),false),((1,0),true),((2,1),false)]
  | 59 => [((1,0),true),((2,2),false),((3,1),false)]
  | 60 => [((0,2),false),((1,1),true),((2,0),false)]
  | 61 => [((0,0),false),((1,1),true),((2,2),false)]
  | 62 => [((0,3),false),((1,1),true),((2,2),false)]
  | 63 => [((1,1),true),((2,2),false),((3,0),false)]
  | 64 => [((1,1),true),((2,3),false),((3,2),false)]
  | 65 => [((0,1),false),((0,2),false),((1,0),false)]
  | 66 => [((0,0),false),((0,2),false),((1,1),false)]
  | 67 => [((0,2),false),((0,3),false),((1,1),false)]
  | 68 => [((0,2),false),((1,0),false),((1,1),false)]
  | 69 => [((0,0),false),((1,1),false),((1,2),false)]
  | 70 => [((0,3),false),((1,1),false),((1,2),false)]
  | 71 => [((1,1),false),((1,2),false),((2,0),false)]
  | 72 => [((1,0),false),((1,2),false),((2,1),false)]
  | 73 => [((1,2),false),((1,3),false),((2,1),false)]
  | 74 => [((0,2),false),((1,1),false),((2,0),false)]
  | 75 => [((0,0),false),((1,2),false),((2,1),false)]
  | 76 => [((0,3),false),((1,2),false),((2,1),false)]
  | 77 => [((1,2),false),((2,1),false),((3,0),false)]
  | 78 => [((1,3),false),((2,2),false),((3,1),false)]
  | _ => []

def InCatalog (c : C) : Prop := ∃ i : Fin 79, ∃ r : P ≃ P,∃ h : H ≃ H, r 0=0 ∧ h 0=0 ∧
  ∀ l∈rep i.val, ((r l.1.1,h l.1.2),l.2)∈c
variable {Var : Type} [DecidableEq Var]

def replay (db : List (List (Literal Var))) (fs : List (Literal Var)) : List Nat → Bool
  | [] => false
  | i :: trail =>
    match db[i]? with
    | none => false
    | some d =>
      match d.filter (fun l => !fs.contains l) with
      | [] => true
      | [l] => replay db (negLit l :: fs) trail
      | _ => false

theorem replay_sound (db : List (List (Literal Var))) (Γ : Set (Clause Var))
    (A : Set (Literal Var)) (hd : ∀ d ∈ db, d.toFinset ∈ Γ)
    (trail : List Nat) (fs : List (Literal Var))
    (hf : ∀ l ∈ fs, UPForces Γ A (negLit l)) (h : replay db fs trail = true) :
    ∃ D ∈ Γ, ∀ l ∈ D, UPForces Γ A (negLit l) := by
  induction trail generalizing fs with
  | nil => simp [replay] at h
  | cons i trail ih =>
    simp only [replay] at h
    split at h
    · contradiction
    next d he =>
      have hm := hd d (List.mem_of_getElem? he)
      split at h
      next hnil =>
        refine ⟨d.toFinset, hm, ?_⟩
        intro l hl
        have hld : l ∈ d := List.mem_toFinset.mp hl
        apply hf
        by_contra hn
        have : l ∈ d.filter (fun l => !fs.contains l) := by simp [hld, hn]
        rw [hnil] at this
        exact List.not_mem_nil this
      next l hsingle =>
        have hld : l ∈ d.filter (fun v => !fs.contains v) := by
          rw [hsingle]
          exact List.mem_cons_self
        have hu : UPForces Γ A l := by
          apply UPForces.unit hm (List.mem_toFinset.mpr (List.mem_filter.mp hld).1)
          intro v hv hne
          apply hf
          by_contra hn
          have hvd : v ∈ d := List.mem_toFinset.mp hv
          have : v ∈ d.filter (fun x => !fs.contains x) := by simp [hvd, hn]
          rw [hsingle] at this
          exact hne (List.mem_singleton.mp this)
        apply ih (negLit l :: fs) _ h
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · simpa [negLit] using hu
        · exact hf v hv
      next => contradiction

abbrev Board := Fin 5 × Fin 4

def row (p : Fin 5) : List (Literal Board) :=
  (List.finRange 4).map (fun h => ((p, h), true))

def block (p q : Fin 5) (h : Fin 4) : List (Literal Board) :=
  [((p, h), false), ((q, h), false)]

def input : List (List (Literal Board)) :=
  (List.finRange 5).map row ++ (List.finRange 4).flatMap (fun h =>
    (List.finRange 5).flatMap (fun p =>
      ((List.finRange 5).filter (fun q => p < q)).map (fun q => block p q h)))

theorem input_sound (d : List (Literal Board)) (hd : d ∈ input) :
    d.toFinset ∈ PHP 5 4 := by
  rcases List.mem_append.mp hd with hr | hb
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
    left
    refine ⟨p, ?_⟩
    ext l
    simp [row]
  · obtain ⟨h, _, hh⟩ := List.mem_flatMap.mp hb
    obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hh
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    right
    exact ⟨p, q, h, ne_of_lt (of_decide_eq_true (List.mem_filter.mp hq).2), by simp [block]⟩


def trail : Nat → List Nat
  | 0 => [0,1,35]
  | 1 => [0,1,5]
  | 2 => [1,2,35,39]
  | 3 => [1,2,5,9]
  | 4 => [0,35,1,29,30,31,36,2,22,23,37,3,14,4,38]
  | 5 => [1,35,0,26,27,28,39,2,22,23,40,3,14,4,41]
  | 6 => [0,35,1,29,30,31,36,2,12,13,37,3,24,4,38]
  | 7 => [0,35,1,9,10,11,36,2,32,33,37,3,24,4,38]
  | 8 => [0,5,1,6,7,8,39,2,32,33,40,3,24,4,41]
  | 9 => [1,35,0,26,27,28,39,2,12,13,40,3,24,4,41]
  | 10 => [1,35,0,6,7,8,39,2,32,33,40,3,24,4,41]
  | 11 => [1,5,0,9,10,11,36,2,32,33,37,3,24,4,38]
  | 12 => [1,35,39,2,26,0,17,18,32,33,40,3,14,4,41]
  | 13 => [1,35,39,2,26,0,7,8,32,33,40,3,24,4,41]
  | 14 => [1,35,39,2,6,0,12,13,27,28,40,3,24,4,41]
  | 15 => [1,5,9,2,10,11,36,0,27,28,42,3,24,4,43]
  | 16 => [1,35,39,2,26,32,33,40,3,17,0,8,24,4,41]
  | 17 => [1,35,39,2,26,32,33,40,3,7,0,14,18,4,41]
  | 18 => [1,35,39,2,6,12,13,40,3,27,0,18,34,4,41]
  | 19 => [1,5,9,2,10,11,36,42,3,27,0,18,34,4,43]
  | 20 => [0,35]
  | 21 => [0,5]
  | 22 => [1,35]
  | 23 => [1,35,39]
  | 24 => [1,5]
  | 25 => [1,5,9]
  | 26 => [26,0,29,32,33,35,1,19,20,21,36,37,3,12,14,4,38]
  | 27 => [26,0,29,32,33,35,1,9,10,11,36,37,3,22,24,4,38]
  | 28 => [6,0,9,12,13,35,1,29,30,31,36,37,3,22,24,4,38]
  | 29 => [36,0,5,6,7,8,39,1,29,30,31,42,3,22,24,4,43]
  | 30 => [26,29,1,32,33,35,0,16,17,18,39,40,3,12,14,4,41]
  | 31 => [26,29,1,32,33,35,0,6,7,8,39,40,3,22,24,4,41]
  | 32 => [6,9,1,12,13,35,0,26,27,28,39,40,3,22,24,4,41]
  | 33 => [36,39,1,5,0,9,10,11,26,27,28,42,3,22,24,4,43]
  | 34 => [25,1,26,27,28,35,39,2,16,22,23,40,3,7,14,4,41]
  | 35 => [27,30,1,32,34,35,39,2,16,0,7,8,22,23,4,40,41]
  | 36 => [25,1,26,27,28,35,39,2,6,12,13,40,3,17,24,4,41]
  | 37 => [27,30,1,32,34,35,39,2,6,0,12,13,17,18,4,40,41]
  | 38 => [5,1,6,7,8,35,39,2,26,32,33,40,3,17,24,4,41]
  | 39 => [35,1,5,9,10,11,36,2,26,32,33,37,3,17,24,4,38]
  | 40 => [7,10,1,12,14,35,39,2,26,0,17,18,32,33,4,40,41]
  | 41 => [37,40,1,5,9,10,11,42,2,26,0,17,18,32,33,4,44]
  | 42 => [15,19,20,21,25,0,29,30,31,35,36,2,9,12,3,13,4,37]
  | 43 => [5,9,10,11,25,0,29,30,31,35,36,2,19,22,3,23,4,37]
  | 44 => [25,29,30,31,35,0,5,6,7,8,39,2,19,22,3,23,4,40]
  | 45 => [15,16,17,18,25,1,26,27,28,35,39,2,6,12,3,13,4,40]
  | 46 => [16,19,22,23,26,29,1,32,33,35,0,6,7,3,8,4,39,40]
  | 47 => [5,6,7,8,25,1,26,27,28,35,39,2,16,22,3,23,4,40]
  | 48 => [25,26,27,28,35,1,5,9,10,11,36,2,16,22,3,23,4,37]
  | 49 => [6,9,12,13,26,29,1,32,33,35,0,16,17,3,18,4,39,40]
  | 50 => [26,29,32,33,36,39,1,5,0,9,10,11,16,17,3,18,4,42]
  | 51 => [5,6,7,8,15,16,17,18,25,1,26,2,27,3,28,4,35,39]
  | 52 => [15,16,17,18,25,26,27,28,35,1,5,9,2,10,3,11,4,36]
  | 53 => [5,9,10,11,15,19,20,21,25,0,29,2,30,3,31,4,35,36]
  | 54 => [15,19,20,21,25,29,30,31,35,0,5,6,2,7,3,8,4,39]
  | 55 => [16,19,22,23,25,0,29,30,31,35,36,37,3,10,12,14,4,38]
  | 56 => [6,9,12,13,25,0,29,30,31,35,36,37,3,20,22,24,4,38]
  | 57 => [26,29,32,33,35,0,5,6,7,8,39,40,3,20,22,24,4,41]
  | 58 => [16,19,22,23,25,1,26,27,28,35,39,40,3,7,12,14,4,41]
  | 59 => [17,20,22,24,26,29,1,32,33,35,0,6,7,8,4,39,40,41]
  | 60 => [6,9,12,13,25,1,26,27,28,35,39,40,3,17,22,24,4,41]
  | 61 => [5,6,7,8,26,29,1,32,33,35,39,40,3,17,22,24,4,41]
  | 62 => [26,29,32,33,35,1,5,9,10,11,36,37,3,17,22,24,4,38]
  | 63 => [7,10,12,14,26,29,1,32,33,35,0,16,17,18,4,39,40,41]
  | 64 => [27,30,32,34,36,39,1,5,0,9,10,11,16,17,18,4,42,43]
  | 65 => [5,9,10,11,15,16,17,18,25,26,2,27,3,28,4,36,39,42]
  | 66 => [5,6,7,8,15,19,20,21,25,26,2,27,3,28,4,36,39,42]
  | 67 => [15,19,20,21,25,26,27,28,35,36,2,6,9,12,3,13,4,37]
  | 68 => [5,9,10,11,15,19,20,21,25,26,2,27,3,28,4,36,39,42]
  | 69 => [5,6,7,8,15,19,20,21,25,29,2,30,3,31,4,36,39,42]
  | 70 => [15,19,20,21,25,29,30,31,35,36,2,6,9,12,3,13,4,37]
  | 71 => [6,9,12,13,15,19,20,21,25,0,29,30,3,31,4,35,36,37]
  | 72 => [5,9,10,11,16,19,22,23,25,0,29,30,3,31,4,35,36,37]
  | 73 => [16,19,22,23,25,29,30,31,35,0,5,6,7,3,8,4,39,40]
  | 74 => [6,9,12,13,15,19,20,21,25,26,27,3,28,4,37,40,42,44]
  | 75 => [5,6,7,8,16,19,22,23,25,29,30,3,31,4,37,40,42,44]
  | 76 => [16,19,22,23,25,29,30,31,35,36,37,3,7,10,12,14,4,38]
  | 77 => [7,10,12,14,16,19,22,23,25,0,29,30,31,4,35,36,37,38]
  | 78 => [17,20,22,24,26,29,32,33,35,0,5,6,7,8,4,39,40,41]
  | _ => []
theorem allReplays : ∀ i : Fin 79,replay input (rep i.val) (trail i.val)=true := by decide +kernel
theorem bought (i : Fin 79) : IsRUP (PHP 5 4) (rep i.val).toFinset := by
  apply replay_sound input (PHP 5 4) _ input_sound (trail i.val) (rep i.val)
  · intro l hl
    exact .hyp ⟨l,List.mem_toFinset.mpr hl,rfl⟩
  · exact allReplays i

def ren (r : P ≃ P) (h : H ≃ H) (l : L) : L := ((r l.1.1,h l.1.2),l.2)
def renC (r : P ≃ P) (h : H ≃ H) (c : C) := c.image (ren r h)
theorem renNeg (r : P ≃ P) (h : H ≃ H) (l : L) : ren r h (negLit l)=negLit (ren r h l) := rfl
theorem rawRen (r : P ≃ P) (h : H ≃ H) {d : C} (m : d ∈ PHP 5 4) : renC r h d ∈ PHP 5 4 := by
  rcases m with ⟨p,rfl⟩|⟨p,q,j,ne,rfl⟩
  · left
    refine ⟨r p,?_⟩
    ext l
    constructor
    · intro v
      obtain ⟨a,ma,rfl⟩ := Finset.mem_image.mp v
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ma
      exact Finset.mem_image.mpr ⟨h j,by simp,rfl⟩
    · intro v
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp v
      refine Finset.mem_image.mpr ⟨((p,h.symm j),true),Finset.mem_image.mpr ⟨_,by simp,rfl⟩,?_⟩
      simp [ren]
  · right
    exact ⟨r p,r q,h j,fun eq => ne (r.injective eq),by simp [renC,ren]⟩

theorem renForce (r : P ≃ P) (h : H ≃ H) {c : C} {l : L}
    (old : UPForces (PHP 5 4) (negLit '' (↑c : Set L)) l) :
    UPForces (PHP 5 4) (negLit '' (↑(renC r h c) : Set L)) (ren r h l) := by
  induction old with
  | hyp mem =>
    obtain ⟨a,ha,rfl⟩ := mem
    exact .hyp ⟨ren r h a,Finset.mem_image.mpr ⟨a,ha,rfl⟩,rfl⟩
  | @unit d j hd hj others ih =>
    apply UPForces.unit (rawRen r h hd) (Finset.mem_image.mpr ⟨j,hj,rfl⟩)
    intro w mw ne
    obtain ⟨a,ma,rfl⟩ := Finset.mem_image.mp mw
    exact ih a ma (fun eq => ne (eq ▸ rfl))

theorem renRup (r : P ≃ P) (h : H ≃ H) {c : C} (ok : IsRUP (PHP 5 4) c) :
    IsRUP (PHP 5 4) (renC r h c) := by
  obtain ⟨d,hd,dead⟩ := ok
  refine ⟨renC r h d,rawRen r h hd,?_⟩
  intro l ml
  obtain ⟨a,ma,rfl⟩ := Finset.mem_image.mp ml
  exact renForce r h (dead a ma)

def Exactly (c : C) : Prop := ∃ i : Fin 79,∃ r : P ≃ P,∃ h : H ≃ H,
  r 0=0 ∧ h 0=0 ∧ c=renC r h (rep i.val).toFinset

theorem exact_of_prime {c : C} (hc : InCatalog c)
    (prime : ∀ b : C,b⊂c → ¬ IsRUP (PHP 5 4) b) : Exactly c := by
  obtain ⟨i,r,h,r0,h0,all⟩ := hc
  refine ⟨i,r,h,r0,h0,?_⟩
  have sub : renC r h (rep i.val).toFinset ⊆ c := by
    intro w hw
    obtain ⟨l,ml,rfl⟩ := Finset.mem_image.mp hw
    exact all l (List.mem_toFinset.mp ml)
  by_contra diff
  exact prime _ (Finset.ssubset_iff_subset_ne.mpr ⟨sub,Ne.symm diff⟩) (renRup r h (bought i))
theorem negTwice (k : Literal Var) : negLit (negLit k)=k := by
  rcases k with ⟨v,b⟩
  cases b <;> rfl
def derive (db : List (List (Literal Var))) (fs : List (Literal Var)) (k : Literal Var) : List Nat → Bool
  | [] => fs.contains (negLit k)
  | i::is => match db[i]? with
    | none => false
    | some d => match d.filter (fun l => !fs.contains l) with
      | [l] => derive db (negLit l ::fs) k is
      | _ => false

theorem derive_sound (db : List (List (Literal Var))) (G : Set (Clause Var)) (A : Set (Literal Var))
    (raw : ∀d∈db,d.toFinset∈G) (trail : List Nat) (fs : List (Literal Var)) (k : Literal Var)
    (init : ∀l∈fs, UPForces G A (negLit l)) (test : derive db fs k trail=true) : UPForces G A k := by
  induction trail generalizing fs with
  | nil =>
    have h : negLit k∈fs := by simpa [derive] using test
    simpa only [negTwice] using init _ h
  | cons i is ih =>
    simp only [derive] at test
    split at test
    · contradiction
    next d get =>
      have hm := raw d (List.mem_of_getElem? get)
      split at test
      next l single =>
        have mem : l∈d.filter (fun v=> !fs.contains v) := by rw [single]; exact List.mem_cons_self
        have force : UPForces G A l := by
          apply UPForces.unit hm (List.mem_toFinset.mpr (List.mem_filter.mp mem).1) 
          intro v hv ne
          apply init
          by_contra hn
          have live : v∈d.filter (fun z => !fs.contains z) := by simp [List.mem_toFinset.mp hv,hn]
          rw [single] at live
          exact ne (List.mem_singleton.mp live)
        apply ih (negLit l::fs) _ test
        intro v hv
        rcases List.mem_cons.mp hv with rfl|old
        · simpa only [negTwice] using force
        · exact init v old
      next => contradiction


def tickets : Nat → Nat → List Nat
  | 0,0 => [1, 35, 0]
  | 0,2 => [1, 35, 0]
  | 0,4 => [1, 35, 0]
  | 0,8 => [0, 35, 1]
  | 0,10 => [0, 35, 1]
  | 0,12 => [0, 35, 1]
  | 1,2 => [1, 5, 0]
  | 1,4 => [1, 5, 0]
  | 1,6 => [1, 5, 0]
  | 1,10 => [0, 5, 1]
  | 1,12 => [0, 5, 1]
  | 1,14 => [0, 5, 1]
  | 2,8 => [2, 36, 39, 1]
  | 2,10 => [2, 36, 39, 1]
  | 2,12 => [2, 36, 39, 1]
  | 2,16 => [1, 35, 39, 2]
  | 2,18 => [1, 35, 39, 2]
  | 2,20 => [1, 35, 39, 2]
  | 3,10 => [2, 6, 9, 1]
  | 3,12 => [2, 6, 9, 1]
  | 3,14 => [2, 6, 9, 1]
  | 3,18 => [1, 5, 9, 2]
  | 3,20 => [1, 5, 9, 2]
  | 3,22 => [1, 5, 9, 2]
  | 20,0 => [35, 0]
  | 20,2 => [35, 0]
  | 20,4 => [35, 0]
  | 20,15 => [0, 35]
  | 21,2 => [5, 0]
  | 21,4 => [5, 0]
  | 21,6 => [5, 0]
  | 21,9 => [0, 5]
  | 22,7 => [1, 35]
  | 22,8 => [35, 1]
  | 22,10 => [35, 1]
  | 22,12 => [35, 1]
  | 23,8 => [36, 39, 1]
  | 23,10 => [36, 39, 1]
  | 23,12 => [36, 39, 1]
  | 23,23 => [1, 35, 39]
  | 24,1 => [1, 5]
  | 24,10 => [5, 1]
  | 24,12 => [5, 1]
  | 24,14 => [5, 1]
  | 25,10 => [6, 9, 1]
  | 25,12 => [6, 9, 1]
  | 25,14 => [6, 9, 1]
  | 25,17 => [1, 5, 9]
  | _,_ => []
def static (i : Nat) : Bool := decide (i < 4 ∨ (20 ≤ i ∧ i < 26))
def pure3 (i : Nat) : Bool := decide (51 ≤ i ∧ i < 55)
def tracesValid (i : Nat) := (rep i).all fun l =>
  derive input ((rep i).filter (fun z => z != l)) l (tickets i (2*idV l.1+(if l.2 then 0 else 1)))
theorem checkedTickets : ∀ i : Fin 79, static i.val=true → tracesValid i.val=true := by decide +kernel

theorem feeForces {i : Fin 79} (key : static i.val=true) {k : L} (m : k∈rep i.val) :
    UPForces (PHP 5 4) (negLit '' (↑((rep i.val).toFinset.erase k) : Set L)) k := by
  apply derive_sound input _ _ input_sound (tickets _ _) ((rep i.val).filter (fun z => z != k)) k
  · intro l hl
    have mem := List.mem_filter.mp hl
    exact .hyp ⟨l,Finset.mem_erase.mpr ⟨by simpa using mem.2,List.mem_toFinset.mpr mem.1⟩,rfl⟩
  · exact List.all_eq_true.mp (checkedTickets i key) k m

theorem ren_inj (r : P ≃ P) (h : H ≃ H) : Function.Injective (ren r h) := by
  rintro ⟨⟨a,b⟩,s⟩ ⟨⟨u,v⟩,t⟩ eq
  have ra : a = u := r.injective (congrArg (fun l : L => l.1.1) eq)
  have hb : b = v := h.injective (congrArg (fun l : L => l.1.2) eq)
  have sb := congrArg (fun l : L => l.2) eq
  simp only [ren] at sb
  subst u; subst v; subst t
  rfl

theorem stableFee {i : Fin 79} (key : static i.val=true) (r : P ≃ P) (h : H ≃ H)
    (v : First.Val) (raw : First.BaseSafe v) : First.Safe v (renC r h (rep i.val).toFinset) := by
  by_contra ng
  have nd := First.rup_not_dead raw (renRup r h (bought i))
  obtain ⟨l,ml,uk,others⟩ := First.single_of_not_safe ng nd
  obtain ⟨k,mk,rfl⟩ := Finset.mem_image.mp ml
  have force := renForce r h (feeForces key (List.mem_toFinset.mp mk))
  have ok := First.safe_forces raw (A:=negLit '' (↑(renC r h ((rep i.val).toFinset.erase k)) : Set L)) (by
    rintro z ⟨a,ma,rfl⟩
    obtain ⟨b,mb,rfl⟩ := Finset.mem_image.mp ma
    have t := Finset.mem_erase.mp mb
    exact others (ren r h b) (Finset.mem_image.mpr ⟨b,t.2,rfl⟩) (fun eq => t.1 (ren_inj r h eq))) force
  simp [First.Holds,uk] at ok

theorem tripleIds : ∀ i : Fin 79, pure3 i.val=true → ∃ p : P, ∃ a b d : H,
   a≠b ∧ a≠d ∧ b≠d ∧ (rep i.val).toFinset={((p,a),false),((p,b),false),((p,d),false)} := by decide +kernel

theorem tripleRen {i : Fin 79} (small : pure3 i.val=true) (r : P ≃ P) (h : H ≃ H) :
    renC r h (rep i.val).toFinset ∈ First.threeNeg := by
  obtain ⟨p,a,b,d,ab,ad,bd,e⟩ := tripleIds i small
  refine ⟨r p,h a,h b,h d,fun t => ab (h.injective t),fun t => ad (h.injective t),fun t => bd (h.injective t),?_⟩
  simp [e,renC,ren]

end PEqualNP.Outside.L_meta_9248.Pivot
namespace PEqualNP.Outside.L_meta_9248.First
open PEqualNP.ProofComplexity PEqualNP.Search
open PEqualNP.Outside.L_meta_9246

def solo (x : V) (s : Bool) (y : V) : Option Bool :=
  if y=x then some s else if s=true ∧ y.2=x.2 then some false else none

def little (v : Val) (ls : List L) :=
  ls.any (fun l => v l.1 == some l.2) ||
  ls.any (fun a => ls.any (fun b => a!=b && (v a.1).isNone && (v b.1).isNone))

theorem littleSound {v : Val} {ls : List L} (ok : little v ls=true) : Safe v ls.toFinset := by
  rcases Bool.or_eq_true_iff.mp ok with yes|wide
  · obtain ⟨l,m,t⟩ := List.any_eq_true.mp yes
    exact Or.inl ⟨l,List.mem_toFinset.mpr m,beq_iff_eq.mp t⟩
  · obtain ⟨a,ma,rest⟩ := List.any_eq_true.mp wide
    obtain ⟨b,mb,info⟩ := List.any_eq_true.mp rest
    have facts : a≠b ∧ v a.1=none ∧ v b.1=none := by
      simpa [Bool.and_eq_true,and_assoc] using info
    exact Or.inr ⟨a,List.mem_toFinset.mpr ma,b,List.mem_toFinset.mpr mb,facts⟩

theorem rawRows : ∀ (x : V) (s : Bool) (p : P),little (solo x s) (Pivot.row p)=true := by decide +kernel
theorem rawPairs : ∀ (x : V) (s : Bool) (p q : P) (h : H),p≠q →
    little (solo x s) (Pivot.block p q h)=true := by decide +kernel
theorem rawSolo (x : V) (s : Bool) : BaseSafe (solo x s) := by
  rintro d (⟨p,rfl⟩|⟨p,q,h,ne,rfl⟩)
  · simpa [Pivot.row] using littleSound (rawRows x s p)
  · simpa [Pivot.block] using littleSound (rawPairs x s p q h ne)

theorem repSolo : ∀ (x : V) (s : Bool) (i : Fin 79),little (solo x s) (Pivot.rep i.val)=true := by decide +kernel

theorem renamedSolo (r : P ≃ P) (h : H ≃ H) (x y : V) (s : Bool) :
    solo x s (r y.1,h y.2)=solo (r.symm x.1,h.symm x.2) s y := by
  simp [solo,Prod.ext_iff,Equiv.apply_eq_iff_eq_symm_apply]

theorem widening {v : Val} {a b : C} (sub : a⊆b) (ok : Safe v a) : Safe v b := by
  rcases ok with ⟨k,m,hit⟩|⟨k,m,j,t,wide⟩
  · exact Or.inl ⟨k,sub m,hit⟩
  · exact Or.inr ⟨k,sub m,j,sub t,wide⟩

def Independent (c : C) := c∈PHP 5 4 ∨ IsRUP (PHP 5 4) c
theorem independentSolo {c : C} (ind : Independent c) (x : V) (s : Bool) : Safe (solo x s) c := by
  classical
  rcases ind with raw|paid
  · exact rawSolo x s c raw
  by_cases pr : Proper c
  · by_cases included : ∃ q∈PHP 5 4,q⊆c
    · obtain ⟨q,hq,sub⟩ := included
      exact widening sub (rawSolo x s q hq)
    · obtain ⟨k,u,v,w,ok,has⟩ := Link.data (nonrawStart paid pr (fun q h m => included ⟨q,h,m⟩))
      obtain ⟨i,r,h,_,_,inv⟩ := Pivot.belongs k u v w ok has
      have cert := littleSound (repSolo (r.symm x.1,h.symm x.2) s i)
      rcases cert with ⟨l,ml,t⟩|⟨a,ma,b,mb,ne,ua,ub⟩
      · exact Or.inl ⟨Pivot.ren r h l,inv l (List.mem_toFinset.mp ml), (renamedSolo r h x l.1 s).trans t⟩
      · refine Or.inr ⟨Pivot.ren r h a,inv a (List.mem_toFinset.mp ma),Pivot.ren r h b,inv b (List.mem_toFinset.mp mb),fun eq => ne (Pivot.ren_inj r h eq),?_,?_⟩
        · exact (renamedSolo r h x a.1 s).trans ua
        · exact (renamedSolo r h x b.1 s).trans ub
  · exact Stable.taut_safe _ _ pr

theorem atLeastTwoDependent {G : Set C} (bank : ∀ q∈G,Independent q)
    {d : C} (paid : IsRUP G d) (x : V) :
    ¬ (∀ s : Bool,IsRUP (G∪{d}) {(x,s)}) := by
  intro both
  have gs (x : V) (s : Bool) : ∀ q∈G,Safe (solo x s) q := fun q h => independentSolo (bank q h) x s
  have dead (s : Bool) : ∀ l∈({(x,!s)} : C),Holds (solo x s) (negLit l) := by
    intro l mem
    obtain rfl := Finset.mem_singleton.mp mem
    simp [solo,Holds,negLit]
  have expose (s : Bool) : ¬Safe (solo x s) d := by
    intro ok
    apply rup_not_dead (s:=solo x s) _ (both (!s)) (dead s)
    rintro q (given|single)
    · exact gs x s q given
    · obtain rfl : q=d := single
      exact ok
  have missing : (x,true)∉d := fun present => expose true (Or.inl ⟨(x,true),present,by simp [solo,Holds]⟩)
  obtain ⟨l,ml,_,others⟩ := single_of_not_safe (expose false) (rup_not_dead (gs x false) paid)
  apply rup_not_dead (s:=solo l.1 (!l.2)) (gs _ _) paid
  intro m mm
  by_cases eq : m=l
  · subst m
    simp [Holds,solo,negLit]
  · have forced := others m mm eq
    have val : solo x false m.1=some (!m.2) := forced
    by_cases atRoot : m.1=x
    · have p : m.2=true := by cases b : m.2 <;> simp_all [solo]
      exact False.elim (missing ((Prod.ext atRoot p) ▸ mm))
    · simp [solo,atRoot] at val
end PEqualNP.Outside.L_meta_9248.First
