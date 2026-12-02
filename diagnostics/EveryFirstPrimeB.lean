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

abbrev P := Fin 5
abbrev H := Fin 4
def UsedR (s : List V) (p : P) := ∃ h,(p,h)∈s
def UsedH (s : List V) (h : H) := ∃ p,(p,h)∈s
def Free (c : C) (s : List V) (p : P) (h : H) := ¬UsedH s h ∧ ((p,h),true)∉c
def Separate (s : List V) := ∀ p q h, (p,h)∈s → (q,h)∈s → p=q
def Clean (c : C) (s : List V) := ∀ v∈s,(v,true)∉c
def Paid (c : C) (s : List V) := ∀ p h,((p,h),false)∈c → (p,h)∈s

noncomputable def value (c : C) (s : List V) (v : V) : Option Bool := by
  classical
  exact if v∈s then some true else if UsedR s v.1 ∨ UsedH s v.2 ∨ (v,true)∈c then some false else none

theorem on {c s v} (h : v∈s) : value c s v=some true := by simp [value,h]
theorem off {c s v} (h : v∉s) (why : UsedR s v.1 ∨ UsedH s v.2 ∨ (v,true)∈c) :
    value c s v=some false := by simp [value,h,why]
theorem unassigned {c s p h} (r : ¬ UsedR s p) (o : Free c s p h) :
    value c s (p,h)=none := by
  have n : (p,h)∉s := fun m => r ⟨h,m⟩
  rcases o with ⟨u,b⟩
  simp [value,n,r,u,b]
theorem unassigned_of_not_false {c s v} (ns : v∉s) (nf : value c s v ≠ some false) :
    value c s v=none := by
  unfold value at *
  split_ifs at * <;> simp_all

theorem rawSafe {c s} (unique : Separate s)
    (room : ∀ p, ¬ UsedR s p → ∃ h j, h≠j ∧ Free c s p h ∧ Free c s p j) : BaseSafe (value c s) := by
  rintro d (⟨p,rfl⟩|⟨p,q,h,ne,rfl⟩)
  · by_cases used : UsedR s p
    · obtain ⟨h,hh⟩ := used
      exact Or.inl ⟨((p,h),true),Finset.mem_image.mpr ⟨h,by simp,rfl⟩,on hh⟩
    · obtain ⟨h,j,ne,a,b⟩ := room p used
      exact Or.inr ⟨((p,h),true),Finset.mem_image.mpr ⟨h,by simp,rfl⟩,
        ((p,j),true),Finset.mem_image.mpr ⟨j,by simp,rfl⟩,
        fun e => ne (congrArg (fun z : L => z.1.2) e),unassigned used a,unassigned used b⟩
  · by_cases a : (p,h)∈s
    · have b : (q,h)∉s := fun x => ne (unique _ _ _ a x)
      exact Or.inl ⟨((q,h),false),by simp,off b (Or.inr (Or.inl ⟨p,a⟩))⟩
    · by_cases b : (q,h)∈s
      · exact Or.inl ⟨((p,h),false),by simp,off a (Or.inr (Or.inl ⟨q,b⟩))⟩
      · by_cases x : value c s (p,h)=some false
        · exact Or.inl ⟨((p,h),false),by simp,x⟩
        · by_cases y : value c s (q,h)=some false
          · exact Or.inl ⟨((q,h),false),by simp,y⟩
          · exact Or.inr ⟨((p,h),false),by simp,((q,h),false),by simp,
              fun e => ne (congrArg (fun z : L => z.1.1) e),
              unassigned_of_not_false a x,unassigned_of_not_false b y⟩

theorem tightRow {c s} (rup : IsRUP (PHP 5 4) c)
    (unique : Separate s) (clean : Clean c s) (paid : Paid c s) :
    ∃ p, ¬UsedR s p ∧ ¬∃ h j, h≠j ∧ Free c s p h ∧ Free c s p j := by
  classical
  by_contra! no
  apply rup_not_dead (rawSafe unique no) rup
  rintro ⟨⟨p,h⟩,b⟩ m
  cases b with
  | false => exact on (paid p h m)
  | true => exact off (fun ins => clean _ ins m) (Or.inr (Or.inr m))

inductive Peel (c : C) : List V → Prop
  | three {s} : 3≤s.length → Peel c s
  | blocked {s} (p) : ¬UsedR s p → (∀ h, ¬UsedH s h → ((p,h),true)∈c) → Peel c s
  | next {s} (p h) : ¬UsedR s p → ¬UsedH s h →
      (∀ j, ¬UsedH s j → j≠h → ((p,j),true)∈c) → Peel c ((p,h)::s) → Peel c s
inductive Start (c : C) : List V → Prop
  | finish {s} : Peel c s → Start c s
  | reserve {s} (p h) : ¬UsedH s h → ((p,h),false)∈c → Start c ((p,h)::s) → Start c s

theorem separate_cons {s p h} (old : Separate s) (fresh : ¬UsedH s h) : Separate ((p,h)::s) := by
  intro a b j ha hb
  rcases List.mem_cons.mp ha with e|ha <;> rcases List.mem_cons.mp hb with f|hb
  · exact congrArg Prod.fst (e.trans f.symm)
  · cases e
    exact (fresh ⟨b,hb⟩).elim
  · cases f
    exact (fresh ⟨a,ha⟩).elim
  · exact old a b j ha hb

theorem peel_of_rup {c} (rup : IsRUP (PHP 5 4) c) (fuel : Nat) (s : List V)
    (size : s.length+fuel=3) (unique : Separate s) (clean : Clean c s) (paid : Paid c s) : Peel c s := by
  classical
  induction fuel generalizing s with
  | zero => exact .three (by omega)
  | succ k ih =>
    obtain ⟨p,r,small⟩ := tightRow rup unique clean paid
    by_cases opens : ∃ h,Free c s p h
    · obtain ⟨h,fh⟩ := opens
      apply Peel.next p h r fh.1
      · intro j u ne
        by_contra blocked
        exact small ⟨j,h,ne,⟨u,blocked⟩,fh⟩
      · apply ih ((p,h)::s) (by simp; omega) (separate_cons unique fh.1)
        · intro v hv
          rcases List.mem_cons.mp hv with rfl|a
          · exact fh.2
          · exact clean _ a
        · exact fun a b m => List.mem_cons_of_mem _ (paid a b m)
    · apply Peel.blocked p r
      intro h free
      by_contra n
      exact opens ⟨h,free,n⟩

def Proper (c : C) := ∀ l∈c,negLit l∉c
def Collision (c : C) := ∃ p q h, p≠q ∧ ((p,h),false)∈c ∧ ((q,h),false)∈c

theorem start_of_rup {c} (rup : IsRUP (PHP 5 4) c) (proper : Proper c) (nc : ¬Collision c)
    (fuel : Nat) (s : List V) (size : s.length+fuel=3) (unique : Separate s)
    (neg : ∀ v∈s,(v,false)∈c) : Start c s := by
  classical
  induction fuel generalizing s with
  | zero => exact .finish (.three (by omega))
  | succ k ih =>
    by_cases paid : Paid c s
    · apply Start.finish (peel_of_rup rup (k+1) s size unique _ paid)
      intro v mem
      exact proper (v,false) (neg _ mem)
    · have off : ∃ p h,((p,h),false)∈c ∧ (p,h)∉s := by
        simpa [Paid] using paid
      obtain ⟨p,h,lit,old⟩ := off
      have fresh : ¬UsedH s h := by
        rintro ⟨q,m⟩
        by_cases e : p=q
        · exact old (e ▸ m)
        · exact nc ⟨p,q,h,e,lit,neg _ m⟩
      apply Start.reserve p h fresh lit
      apply ih ((p,h)::s) (by simp; omega) (separate_cons unique fresh)
      intro v hv
      rcases List.mem_cons.mp hv with rfl|hb
      · exact lit
      · exact neg _ hb

theorem first_trace {c} (rup : IsRUP (PHP 5 4) c) (proper : Proper c) :
    Collision c ∨ Start c [] := by
  by_cases coll : Collision c
  · exact Or.inl coll
  · exact Or.inr (start_of_rup rup proper coll 3 [] rfl (by simp [Separate]) (by simp))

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
end PEqualNP.Outside.L_meta_9248.Pivot

namespace PEqualNP.Outside.L_meta_9248.Pivot
open PEqualNP.ProofComplexity PEqualNP.Search
def certificateSeed : Nat → Nat → List V
  | 0,0 => [(0,0),(1,3)]
  | 0,2 => [(0,1),(1,3)]
  | 0,4 => [(0,2),(1,3)]
  | 0,8 => [(0,3),(1,0)]
  | 0,10 => [(0,3),(1,1)]
  | 0,12 => [(0,3),(1,2)]
  | 1,2 => [(0,1),(1,0)]
  | 1,4 => [(0,2),(1,0)]
  | 1,6 => [(0,3),(1,0)]
  | 1,10 => [(0,0),(1,1)]
  | 1,12 => [(0,0),(1,2)]
  | 1,14 => [(0,0),(1,3)]
  | 2,8 => [(1,0),(2,3)]
  | 2,10 => [(1,1),(2,3)]
  | 2,12 => [(1,2),(2,3)]
  | 2,16 => [(1,3),(2,0)]
  | 2,18 => [(1,3),(2,1)]
  | 2,20 => [(1,3),(2,2)]
  | 3,10 => [(1,1),(2,0)]
  | 3,12 => [(1,2),(2,0)]
  | 3,14 => [(1,3),(2,0)]
  | 3,18 => [(1,0),(2,1)]
  | 3,20 => [(1,0),(2,2)]
  | 3,22 => [(1,0),(2,3)]
  | 4,8 => [(0,3)]
  | 4,10 => [(0,3)]
  | 4,16 => [(0,3),(1,2)]
  | 5,0 => [(1,3)]
  | 5,2 => [(1,3)]
  | 5,16 => [(0,2),(1,3)]
  | 6,8 => [(0,3)]
  | 6,10 => [(0,3)]
  | 6,18 => [(0,3),(1,2)]
  | 7,10 => [(0,3)]
  | 7,12 => [(0,3)]
  | 7,18 => [(0,3),(1,0)]
  | 8,10 => [(0,0)]
  | 8,12 => [(0,0)]
  | 8,18 => [(0,0),(1,3)]
  | 9,0 => [(1,3)]
  | 9,2 => [(1,3)]
  | 9,18 => [(0,2),(1,3)]
  | 10,2 => [(1,3)]
  | 10,4 => [(1,3)]
  | 10,18 => [(0,0),(1,3)]
  | 11,2 => [(1,0)]
  | 11,4 => [(1,0)]
  | 11,18 => [(0,3),(1,0)]
  | 12,0 => [(1,3),(2,2)]
  | 12,16 => [(1,3)]
  | 12,18 => [(1,3)]
  | 13,2 => [(1,3),(2,2)]
  | 13,16 => [(1,3)]
  | 13,18 => [(1,3)]
  | 14,2 => [(1,3),(2,0)]
  | 14,18 => [(1,3)]
  | 14,20 => [(1,3)]
  | 15,2 => [(1,0),(2,3)]
  | 15,18 => [(1,0)]
  | 15,20 => [(1,0)]
  | 16,16 => [(1,3)]
  | 16,18 => [(1,3)]
  | 16,24 => [(1,3),(2,2)]
  | 17,16 => [(1,3)]
  | 17,18 => [(1,3)]
  | 17,26 => [(1,3),(2,2)]
  | 18,18 => [(1,3)]
  | 18,20 => [(1,3)]
  | 18,26 => [(1,3),(2,0)]
  | 19,18 => [(1,0)]
  | 19,20 => [(1,0)]
  | 19,26 => [(1,0),(2,3)]
  | 20,0 => [(0,0),(1,3)]
  | 20,2 => [(0,1),(1,3)]
  | 20,4 => [(0,2),(1,3)]
  | 20,15 => [(0,3)]
  | 21,2 => [(0,1),(1,0)]
  | 21,4 => [(0,2),(1,0)]
  | 21,6 => [(0,3),(1,0)]
  | 21,9 => [(0,0)]
  | 22,7 => [(1,3)]
  | 22,8 => [(0,3),(1,0)]
  | 22,10 => [(0,3),(1,1)]
  | 22,12 => [(0,3),(1,2)]
  | 23,8 => [(1,0),(2,3)]
  | 23,10 => [(1,1),(2,3)]
  | 23,12 => [(1,2),(2,3)]
  | 23,23 => [(1,3)]
  | 24,1 => [(1,0)]
  | 24,10 => [(0,0),(1,1)]
  | 24,12 => [(0,0),(1,2)]
  | 24,14 => [(0,0),(1,3)]
  | 25,10 => [(1,1),(2,0)]
  | 25,12 => [(1,2),(2,0)]
  | 25,14 => [(1,3),(2,0)]
  | 25,17 => [(1,0)]
  | 26,0 => [(2,2)]
  | 26,2 => [(2,2)]
  | 26,8 => [(0,3),(2,2)]
  | 27,0 => [(2,2)]
  | 27,2 => [(2,2)]
  | 27,10 => [(0,3),(2,2)]
  | 28,2 => [(2,0)]
  | 28,4 => [(2,0)]
  | 28,10 => [(0,3),(2,0)]
  | 29,2 => [(2,3)]
  | 29,4 => [(2,3)]
  | 29,10 => [(0,0),(2,3)]
  | 30,0 => [(1,3),(2,2)]
  | 30,8 => [(2,2)]
  | 30,10 => [(2,2)]
  | 31,2 => [(1,3),(2,2)]
  | 31,8 => [(2,2)]
  | 31,10 => [(2,2)]
  | 32,2 => [(1,3),(2,0)]
  | 32,10 => [(2,0)]
  | 32,12 => [(2,0)]
  | 33,2 => [(1,0),(2,3)]
  | 33,10 => [(2,3)]
  | 33,12 => [(2,3)]
  | 34,8 => [(0,2)]
  | 34,10 => [(0,2)]
  | 34,16 => [(0,2),(1,3)]
  | 35,8 => [(3,2)]
  | 35,10 => [(3,2)]
  | 35,16 => [(1,3),(3,2)]
  | 36,8 => [(0,2)]
  | 36,10 => [(0,2)]
  | 36,18 => [(0,2),(1,3)]
  | 37,8 => [(3,2)]
  | 37,10 => [(3,2)]
  | 37,18 => [(1,3),(3,2)]
  | 38,10 => [(0,0)]
  | 38,12 => [(0,0)]
  | 38,18 => [(0,0),(1,3)]
  | 39,10 => [(0,3)]
  | 39,12 => [(0,3)]
  | 39,18 => [(0,3),(1,0)]
  | 40,10 => [(3,0)]
  | 40,12 => [(3,0)]
  | 40,18 => [(1,3),(3,0)]
  | 41,10 => [(3,3)]
  | 41,12 => [(3,3)]
  | 41,18 => [(1,0),(3,3)]
  | 42,0 => [(1,1),(1,2)]
  | 42,11 => [(1,2)]
  | 42,13 => [(1,1)]
  | 43,2 => [(1,0),(1,2)]
  | 43,9 => [(1,2)]
  | 43,13 => [(1,0)]
  | 44,2 => [(1,2),(1,3)]
  | 44,13 => [(1,3)]
  | 44,15 => [(1,2)]
  | 45,3 => [(0,2)]
  | 45,5 => [(0,1)]
  | 45,8 => [(0,1),(0,2)]
  | 46,8 => [(2,1),(2,2)]
  | 46,19 => [(2,2)]
  | 46,21 => [(2,1)]
  | 47,1 => [(0,2)]
  | 47,5 => [(0,0)]
  | 47,10 => [(0,0),(0,2)]
  | 48,5 => [(0,3)]
  | 48,7 => [(0,2)]
  | 48,10 => [(0,2),(0,3)]
  | 49,10 => [(2,0),(2,2)]
  | 49,17 => [(2,2)]
  | 49,21 => [(2,0)]
  | 50,10 => [(2,2),(2,3)]
  | 50,21 => [(2,3)]
  | 50,23 => [(2,2)]
  | 51,1 => [(0,1),(0,2)]
  | 51,3 => [(0,0),(0,2)]
  | 51,5 => [(0,0),(0,1)]
  | 52,3 => [(0,2),(0,3)]
  | 52,5 => [(0,1),(0,3)]
  | 52,7 => [(0,1),(0,2)]
  | 53,9 => [(1,1),(1,2)]
  | 53,11 => [(1,0),(1,2)]
  | 53,13 => [(1,0),(1,1)]
  | 54,11 => [(1,2),(1,3)]
  | 54,13 => [(1,1),(1,3)]
  | 54,15 => [(1,1),(1,2)]
  | 55,0 => [(1,2),(2,1)]
  | 55,13 => [(2,1)]
  | 55,19 => [(1,2)]
  | 56,2 => [(1,2),(2,0)]
  | 56,13 => [(2,0)]
  | 56,17 => [(1,2)]
  | 57,2 => [(1,3),(2,2)]
  | 57,15 => [(2,2)]
  | 57,21 => [(1,3)]
  | 58,5 => [(2,1)]
  | 58,8 => [(0,2),(2,1)]
  | 58,19 => [(0,2)]
  | 59,8 => [(2,2),(3,1)]
  | 59,21 => [(3,1)]
  | 59,27 => [(2,2)]
  | 60,5 => [(2,0)]
  | 60,10 => [(0,2),(2,0)]
  | 60,17 => [(0,2)]
  | 61,1 => [(2,2)]
  | 61,10 => [(0,0),(2,2)]
  | 61,21 => [(0,0)]
  | 62,7 => [(2,2)]
  | 62,10 => [(0,3),(2,2)]
  | 62,21 => [(0,3)]
  | 63,10 => [(2,2),(3,0)]
  | 63,21 => [(3,0)]
  | 63,25 => [(2,2)]
  | 64,10 => [(2,3),(3,2)]
  | 64,23 => [(3,2)]
  | 64,29 => [(2,3)]
  | 65,3 => [(0,2),(1,0)]
  | 65,5 => [(0,1),(1,0)]
  | 65,9 => [(0,1),(0,2)]
  | 66,1 => [(0,2),(1,1)]
  | 66,5 => [(0,0),(1,1)]
  | 66,11 => [(0,0),(0,2)]
  | 67,5 => [(0,3),(1,1)]
  | 67,7 => [(0,2),(1,1)]
  | 67,11 => [(0,2),(0,3)]
  | 68,5 => [(1,0),(1,1)]
  | 68,9 => [(0,2),(1,1)]
  | 68,11 => [(0,2),(1,0)]
  | 69,1 => [(1,1),(1,2)]
  | 69,11 => [(0,0),(1,2)]
  | 69,13 => [(0,0),(1,1)]
  | 70,7 => [(1,1),(1,2)]
  | 70,11 => [(0,3),(1,2)]
  | 70,13 => [(0,3),(1,1)]
  | 71,11 => [(1,2),(2,0)]
  | 71,13 => [(1,1),(2,0)]
  | 71,17 => [(1,1),(1,2)]
  | 72,9 => [(1,2),(2,1)]
  | 72,13 => [(1,0),(2,1)]
  | 72,19 => [(1,0),(1,2)]
  | 73,13 => [(1,3),(2,1)]
  | 73,15 => [(1,2),(2,1)]
  | 73,19 => [(1,2),(1,3)]
  | 74,5 => [(1,1),(2,0)]
  | 74,11 => [(0,2),(2,0)]
  | 74,17 => [(0,2),(1,1)]
  | 75,1 => [(1,2),(2,1)]
  | 75,13 => [(0,0),(2,1)]
  | 75,19 => [(0,0),(1,2)]
  | 76,7 => [(1,2),(2,1)]
  | 76,13 => [(0,3),(2,1)]
  | 76,19 => [(0,3),(1,2)]
  | 77,13 => [(2,1),(3,0)]
  | 77,19 => [(1,2),(3,0)]
  | 77,25 => [(1,2),(2,1)]
  | 78,15 => [(2,2),(3,1)]
  | 78,21 => [(1,3),(3,1)]
  | 78,27 => [(1,3),(2,2)]
  | _,_ => []
def erased (i : Fin 79) (l : L) : C := (rep i.val).toFinset.erase l
def evidence (i : Fin 79) (l : L) := certificateSeed i.val (2*idV l.1+(if l.2 then 0 else 1))
def intact (d : C) (s : List V) : Prop := First.Separate s ∧ First.Clean d s ∧ First.Paid d s ∧
  ∀ p : P,¬ First.UsedR s p → ∃ j k : H,j≠k ∧ First.Free d s p j ∧ First.Free d s p k
set_option maxSynthPendingDepth 100
instance (d : C) (s : List V) : Decidable (intact d s) := by
  letI (p : P) : Decidable (First.UsedR s p) := by unfold First.UsedR; infer_instance
  letI (j : H) : Decidable (First.UsedH s j) := by unfold First.UsedH; infer_instance
  letI (p : P) (j : H) : Decidable (First.Free d s p j) := by unfold First.Free; infer_instance
  letI : Decidable (First.Separate s) := by unfold First.Separate; infer_instance
  letI : Decidable (First.Clean d s) := by unfold First.Clean; infer_instance
  letI : Decidable (First.Paid d s) := by unfold First.Paid; infer_instance
  unfold intact
  infer_instance
theorem allProperSubtraces : ∀ i : Fin 79,∀ l : L,l∈rep i.val → intact (erased i l) (evidence i l) := by decide +kernel

theorem noErase {i : Fin 79} {l : L} (ml : l∈rep i.val) : ¬ IsRUP (PHP 5 4) (erased i l) := by
  intro yes
  obtain ⟨sep,cl,paid,free⟩ := allProperSubtraces i l ml
  apply First.rup_not_dead (First.rawSafe sep free) yes
  rintro ⟨⟨p,h⟩,b⟩ m
  cases b with
  | false => exact First.on (paid p h m)
  | true => exact First.off (fun hit => cl _ hit m) (Or.inr (Or.inr m))

theorem allMinimal (i : Fin 79) {q : C} (less : q⊂(rep i.val).toFinset) : ¬IsRUP (PHP 5 4) q := by
  intro paid
  have missing : ∃ l∈(rep i.val).toFinset,l∉q := by
    by_contra! h
    exact less.ne (Finset.Subset.antisymm less.le h)
  obtain ⟨l,ml,no⟩ := missing
  apply noErase (List.mem_toFinset.mp ml)
  obtain ⟨d,hd,fail⟩ := paid
  refine ⟨d,hd,?_⟩
  have lift {k : L} (old : UPForces (PHP 5 4) (negLit '' (↑q : Set L)) k) :
      UPForces (PHP 5 4) (negLit '' (↑(erased i l) : Set L)) k := by
    induction old with
    | hyp hh =>
      obtain ⟨m,hm,rfl⟩ := hh
      exact .hyp ⟨m,Finset.mem_erase.mpr ⟨fun e => no (e ▸ hm),less.le hm⟩,rfl⟩
    | unit hd hm others ih => exact .unit hd hm ih
  exact fun k hk => lift (fail k hk)

theorem avoidsInput : ∀ i : Fin 79,
    (∀ p : P,¬ (Finset.univ.image (fun h : H => (((p,h),true) : L)))⊆(rep i.val).toFinset) ∧
    (∀ p q : P,∀ h : H,p≠q → ¬ ({((p,h),false),((q,h),false)} : C)⊆(rep i.val).toFinset) := by decide +kernel

theorem rawFresh (i : Fin 79) {q : C} (given : q∈PHP 5 4) : ¬q⊆(rep i.val).toFinset := by
  rcases given with ⟨p,rfl⟩|⟨p,q,h,ne,rfl⟩
  · exact (avoidsInput i).1 p
  · exact (avoidsInput i).2 p q h ne
end PEqualNP.Outside.L_meta_9248.Pivot
