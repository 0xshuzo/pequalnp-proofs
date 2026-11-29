import PEqualNP.Outside.L_meta_971
namespace PEqualNP.Outside.L_meta_9792.Rebate
abbrev Atom (n : Nat) := Bool ⊕ Fin n
abbrev Term (n : Nat) := Atom n × Atom n
def evalAtom (x : Fin n→Bool) : Atom n → Bool
  | .inl b => b
  | .inr i => x i
def holds (x : Fin n→Bool) (t : Term n) := evalAtom x t.1=true ∧ evalAtom x t.2=true
def active (K : List (Term n)) (x : Fin n→Bool) : Prop := ∃ t∈K,holds x t
def ev (K : List (Term n)) (x : Fin n→Bool) :=
  K.any fun t=>evalAtom x t.1 && evalAtom x t.2
theorem ev_true (K : List (Term n)) (x : Fin n→Bool) : ev K x=true ↔ active K x := by
  simp only [ev,List.any_eq_true,Bool.and_eq_true_iff,active,holds]
def subsTerm (p q : Term n) : Bool :=
  (p.1 == Sum.inl false) || (p.2 == Sum.inl false) ||
    [q.1,q.2].all (fun a=> (a == Sum.inl true) || (a == p.1) || (a == p.2))
theorem subHolds {p q : Term n} (h : subsTerm p q=true) {x : Fin n→Bool} (on : holds x p) :
    holds x q := by
  unfold subsTerm at h
  simp only [Bool.or_eq_true,beq_iff_eq,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true_iff] at h
  rcases h with ((e|e)|⟨a,b⟩)
  · have z := on.1; rw [e] at z; contradiction
  · have z := on.2; rw [e] at z; contradiction
  · have f (i : Atom n) (hi : (i=Sum.inl true ∨ i=p.1) ∨ i=p.2) : evalAtom x i=true := by
      rcases hi with ((a|b)|c)
      · subst i; rfl
      · rw [b]; exact on.1
      · rw [c]; exact on.2
    exact ⟨f _ a,f _ b⟩

def contains (K J : List (Term n)) := K.all (fun t=> J.any (fun q=>subsTerm t q))
theorem implies {K J : List (Term n)} (c : contains K J=true) (x : Fin n→Bool)
    (h : active K x) : active J x := by
  obtain ⟨t,mem,on⟩ := h
  obtain ⟨q,inq,sub⟩ := List.any_eq_true.mp (List.all_eq_true.mp c _ mem)
  exact ⟨q,inq,subHolds sub on⟩
def onChart (P : Fin m → Atom n) : Atom m → Atom n
  | .inl b => .inl b
  | .inr i => P i
def chartList (K : List (Term m)) (P : Fin m → Atom n) :=
  K.map fun t=>(onChart P t.1,onChart P t.2)
def plug (P : Fin m → Atom n) (x : Fin n→Bool) (i : Fin m) := evalAtom x (P i)
theorem evalPlug (P : Fin m → Atom n) (x : Fin n→Bool) (a : Atom m) :
    evalAtom (plug P x) a=evalAtom x (onChart P a) := by cases a <;> rfl
theorem plugList (K : List (Term m)) (P : Fin m → Atom n) (x : Fin n→Bool) :
    ev K (plug P x)=ev (chartList K P) x := by
  induction K with
  | nil => rfl
  | cons a tail ih =>
    change (evalAtom (plug P x) a.1 && evalAtom (plug P x) a.2 || ev tail (plug P x)) = _
    rw [evalPlug,evalPlug,ih]
    rfl
theorem semanticChart {K : List (Term m)} {J : List (Term n)} (P : Fin m → Atom n)
    (a : contains (chartList K P) J=true) (b : contains J (chartList K P)=true) (x) :
    ev K (plug P x)=ev J x := by
  rw [plugList,Bool.eq_iff_iff]
  exact (ev_true _ _).trans (Iff.trans ⟨implies a x,implies b x⟩ (ev_true _ _).symm)
namespace ActualCharts
def mainList : List (Term 24) := [((.inr 0),(.inr 15)),((.inr 0),(.inr 21)),((.inr 0),(.inr 23)),((.inr 1),(.inr 16)),((.inr 1),(.inr 22)),((.inr 2),(.inr 13)),((.inr 2),(.inr 17)),((.inr 2),(.inr 23)),((.inr 3),(.inr 13)),((.inr 3),(.inr 14)),((.inr 3),(.inr 18)),((.inr 4),(.inr 14)),((.inr 4),(.inr 15)),((.inr 4),(.inr 19)),((.inr 5),(.inr 13)),((.inr 5),(.inr 15)),((.inr 5),(.inr 16)),((.inr 5),(.inr 20)),((.inr 6),(.inr 14)),((.inr 6),(.inr 16)),((.inr 6),(.inr 17)),((.inr 6),(.inr 21)),((.inr 7),(.inr 15)),((.inr 7),(.inr 17)),((.inr 7),(.inr 18)),((.inr 7),(.inr 22)),((.inr 8),(.inr 16)),((.inr 8),(.inr 18)),((.inr 8),(.inr 19)),((.inr 8),(.inr 23)),((.inr 9),(.inr 17)),((.inr 9),(.inr 19)),((.inr 9),(.inr 20)),((.inr 10),(.inr 18)),((.inr 10),(.inr 20)),((.inr 10),(.inr 21)),((.inr 11),(.inr 13)),((.inr 11),(.inr 19)),((.inr 11),(.inr 21)),((.inr 11),(.inr 22)),((.inr 12),(.inr 14)),((.inr 12),(.inr 20)),((.inr 12),(.inr 22)),((.inr 12),(.inr 23))]

end ActualCharts
end PEqualNP.Outside.L_meta_9792.Rebate
namespace PEqualNP.Outside.L_meta_9737_aux.Charts45
open PEqualNP.Outside.L_meta_9792.Rebate PEqualNP.Outside.L_meta_9792.Rebate.ActualCharts
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
def K : List (Term 25) := [(.inr 0,.inr 16),(.inr 0,.inr 22),(.inr 0,.inr 24),(.inr 1,.inr 13),(.inr 1,.inr 17),(.inr 1,.inr 23),(.inr 2,.inr 13),(.inr 2,.inr 14),(.inr 2,.inr 18),(.inr 2,.inr 24),(.inr 3,.inr 14),(.inr 3,.inr 15),(.inr 3,.inr 19),(.inr 4,.inr 13),(.inr 4,.inr 15),(.inr 4,.inr 16),(.inr 4,.inr 20),(.inr 5,.inr 14),(.inr 5,.inr 16),(.inr 5,.inr 17),(.inr 5,.inr 21),(.inr 6,.inr 15),(.inr 6,.inr 17),(.inr 6,.inr 18),(.inr 6,.inr 22),(.inr 7,.inr 16),(.inr 7,.inr 18),(.inr 7,.inr 19),(.inr 7,.inr 23),(.inr 8,.inr 17),(.inr 8,.inr 19),(.inr 8,.inr 20),(.inr 8,.inr 24),(.inr 9,.inr 18),(.inr 9,.inr 20),(.inr 9,.inr 21),(.inr 10,.inr 13),(.inr 10,.inr 19),(.inr 10,.inr 21),(.inr 10,.inr 22),(.inr 11,.inr 14),(.inr 11,.inr 20),(.inr 11,.inr 22),(.inr 11,.inr 23),(.inr 12,.inr 15),(.inr 12,.inr 21),(.inr 12,.inr 23),(.inr 12,.inr 24)]
def maps : Array (Array Nat) := #[#[0,1,2,3,4,5,6,7,8,9,10,11,12,25,13,14,15,16,17,18,19,20,21,22,23],#[9,0,4,1,5,10,6,12,11,3,7,2,8,15,25,16,20,21,14,22,13,18,17,23,19],#[9,0,7,1,4,11,10,8,6,3,5,12,2,15,22,25,19,21,18,16,14,13,20,23,17],#[1,0,7,3,4,10,6,2,11,9,5,8,12,15,18,14,25,21,17,13,19,20,16,23,22],#[0,1,12,3,7,4,10,5,2,9,11,6,8,22,14,18,15,25,20,13,17,19,21,16,23],#[3,0,4,9,5,11,10,2,6,1,7,8,12,15,19,20,13,21,25,17,16,22,18,23,14],#[9,0,5,1,7,6,11,2,10,3,4,8,12,15,16,22,17,21,13,25,18,14,19,23,20],#[3,0,7,9,4,6,11,12,10,1,5,2,8,15,17,19,14,21,22,20,25,16,13,23,18],#[3,0,5,9,7,10,6,8,11,1,4,12,2,15,20,17,18,21,16,19,22,25,14,23,13],#[1,0,5,3,7,11,10,12,6,9,4,2,8,15,13,18,22,21,20,14,17,19,25,23,16],#[0,1,8,3,5,7,11,4,12,9,6,10,2,16,18,13,15,22,19,14,20,17,21,25,23],#[1,0,4,3,5,6,11,8,10,9,7,12,2,15,14,13,16,21,19,18,20,17,22,23,25]]
def deck (r : Fin 12) (v : Fin 25) : Atom 24 :=
  let a := (maps[r.val]!)[v.val]!
  if h : a<24 then .inr ⟨a,h⟩ else .inl false
def idLine (r : Fin 12) : Fin 25 := ⟨13+r.val,by have := r.isLt;omega⟩
theorem pin : ∀ r : Fin 12, deck r (idLine r) = .inl false := by decide +kernel
theorem forward0 : contains (chartList K (deck 0)) mainList = true := by decide +kernel
theorem backward0 : contains mainList (chartList K (deck 0)) = true := by decide +kernel
theorem forward1 : contains (chartList K (deck 1)) mainList = true := by decide +kernel
theorem backward1 : contains mainList (chartList K (deck 1)) = true := by decide +kernel
theorem forward2 : contains (chartList K (deck 2)) mainList = true := by decide +kernel
theorem backward2 : contains mainList (chartList K (deck 2)) = true := by decide +kernel
theorem forward3 : contains (chartList K (deck 3)) mainList = true := by decide +kernel
theorem backward3 : contains mainList (chartList K (deck 3)) = true := by decide +kernel
theorem forward4 : contains (chartList K (deck 4)) mainList = true := by decide +kernel
theorem backward4 : contains mainList (chartList K (deck 4)) = true := by decide +kernel
theorem forward5 : contains (chartList K (deck 5)) mainList = true := by decide +kernel
theorem backward5 : contains mainList (chartList K (deck 5)) = true := by decide +kernel
theorem forward6 : contains (chartList K (deck 6)) mainList = true := by decide +kernel
theorem backward6 : contains mainList (chartList K (deck 6)) = true := by decide +kernel
theorem forward7 : contains (chartList K (deck 7)) mainList = true := by decide +kernel
theorem backward7 : contains mainList (chartList K (deck 7)) = true := by decide +kernel
theorem forward8 : contains (chartList K (deck 8)) mainList = true := by decide +kernel
theorem backward8 : contains mainList (chartList K (deck 8)) = true := by decide +kernel
theorem forward9 : contains (chartList K (deck 9)) mainList = true := by decide +kernel
theorem backward9 : contains mainList (chartList K (deck 9)) = true := by decide +kernel
theorem forward10 : contains (chartList K (deck 10)) mainList = true := by decide +kernel
theorem backward10 : contains mainList (chartList K (deck 10)) = true := by decide +kernel
theorem forward11 : contains (chartList K (deck 11)) mainList = true := by decide +kernel
theorem backward11 : contains mainList (chartList K (deck 11)) = true := by decide +kernel
theorem forward (i : Fin 12) : contains (chartList K (deck i)) mainList = true := by
  fin_cases i <;> first
    | exact forward0
    | exact forward1
    | exact forward2
    | exact forward3
    | exact forward4
    | exact forward5
    | exact forward6
    | exact forward7
    | exact forward8
    | exact forward9
    | exact forward10
    | exact forward11
theorem backward (i : Fin 12) : contains mainList (chartList K (deck i)) = true := by
  fin_cases i <;> first
    | exact backward0
    | exact backward1
    | exact backward2
    | exact backward3
    | exact backward4
    | exact backward5
    | exact backward6
    | exact backward7
    | exact backward8
    | exact backward9
    | exact backward10
    | exact backward11
theorem equalOn (r : Fin 12) (x : Fin 24→Bool) : ev K (plug (deck r) x)=ev mainList x :=
  semanticChart (deck r) (forward r) (backward r) x
def points (i : Fin 25) := decide (i.val<13)
def added (v : Nat) (i : Fin 25) := points i || decide (i.val=v)
theorem flip : ∀ r : Fin 12, ev K points ≠ ev K (added (idLine r).val) := by decide +kernel
def dyad (v p : Nat) (i : Fin 25) := decide (i.val=v ∨ i.val=p)
def witness : Array (Array Nat) := #[#[0,1,1,1,2,1,1,1,1,1,2,1],#[3,0,2,2,2,3,2,2,2,2,2,3],#[3,4,0,3,3,3,4,3,3,3,3,3],#[0,0,0,0,0,0,0,0,0,4,0,4],#[5,1,1,1,0,1,1,1,1,1,5,1],#[6,6,2,2,2,0,2,2,2,2,2,6],#[3,7,7,3,3,3,0,3,3,3,3,3],#[8,4,8,8,4,4,4,0,4,4,4,4],#[5,9,5,9,9,5,5,5,0,5,5,5],#[0,0,0,6,0,0,0,0,0,0,0,6],#[7,1,1,1,7,1,1,1,1,1,0,1],#[0,0,0,2,0,0,0,0,0,2,0,0]]
def pick (u v : Fin 12) := (witness[u.val]!)[v.val]!
theorem swap : ∀ u v : Fin 12,u≠v → ev K (dyad (idLine u).val (pick u v)) ≠
    ev K (dyad (idLine v).val (pick u v)) := by decide +kernel
theorem minorOn : ev mainList (fun _=>true)=true := by decide +kernel
def minorMate (i : Fin 24) : Fin 24 := (#[15,16,13,13,14,13,14,15,16,17,18,13,14,2,3,0,1,2,3,4,5,0,1,0] : Array (Fin 24))[i.val]!
theorem minorSensitive : ∀ i : Fin 24, ev mainList (fun j=>decide (j=i ∨ j=minorMate i)) ≠ ev mainList (fun j=>decide (j=minorMate i ∧ j≠i)) := by decide +kernel
def mainMate (i : Fin 25) : Fin 25 := (#[16,13,13,14,13,14,15,16,17,18,13,14,15,1,2,3,0,1,2,3,4,5,0,1,0] : Array (Fin 25))[i.val]!
theorem mainSensitive : ∀ i : Fin 25, ev K (fun j=>decide (j=i ∨ j=mainMate i)) ≠ ev K (fun j=>decide (j=mainMate i ∧ j≠i)) := by decide +kernel
end PEqualNP.Outside.L_meta_9737_aux.Charts45
