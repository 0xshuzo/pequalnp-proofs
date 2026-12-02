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
