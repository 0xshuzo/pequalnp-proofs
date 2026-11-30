import PEqualNP.Defs
namespace Grant1796044508.PhysicalChoice
abbrev Gate := Bool × Nat × Nat
def original (g : Gate) (a b : Bool) : Bool := if g.1 then a && b else a || b
def chosen (g : Gate) (s a b : Bool) : Bool :=
 if g.1 then (if s then a else b) else a || b
theorem agrees (g : Gate) (a b : Bool) : chosen g (!a) a b = original g a b := by
  rcases g with ⟨op,i,j⟩; cases op <;> cases a <;> cases b <;> rfl
theorem upper (g : Gate) (s a b a' b' : Bool) (x : a=true → a'=true) (y : b=true → b'=true) :
 original g a b=true → chosen g s a' b'=true := by
  rcases g with ⟨op,i,j⟩
  cases op <;> cases s <;> cases a <;> cases b <;> simp_all [chosen,original]

/-- Register functions make default-false and forward addresses total. -/
def set (w : Nat → Bool) (j : Nat) (v : Bool) := fun i => if i=j then v else w i
def run (j : Nat) (w : Nat → Bool) : List Gate → (Nat → Bool)
 | [] => w
 | g::gs => run (j+1) (set w j (original g (w g.2.1) (w g.2.2))) gs
def orient (j : Nat) (w : Nat → Bool) (s : List Bool) : List Gate → (Nat → Bool)
 | [] => w
 | g::gs => orient (j+1) (set w j (chosen g (s.headD false) (w g.2.1) (w g.2.2)))
                    (if g.1 then s.tail else s) gs
def fee : List Gate → Nat
 | [] => 0
 | g::gs => (if g.1 then 1 else 0)+fee gs

theorem chooseOK (gs : List Gate) (j : Nat) (w : Nat → Bool) :
 ∃ s, s.length = fee gs ∧ orient j w s gs = run j w gs := by
 induction gs generalizing j w with
 | nil => exact ⟨[],rfl,rfl⟩
 | cons g gs ih =>
   have h := ih (j+1) (set w j (original g (w g.2.1) (w g.2.2)))
   obtain ⟨s,hs,he⟩ := h
   cases op : g.1
   · exact ⟨s,by simp [fee,op,hs],by simpa [orient,run,op,chosen,original] using he⟩
   · refine ⟨(!(w g.2.1))::s,by simp [fee,op,hs,Nat.add_comm],?_⟩
     simp only [orient,run,op,if_true,List.headD_cons,List.tail_cons,agrees]
     exact he

theorem orientUpper (gs : List Gate) (j : Nat) (w v : Nat → Bool) (s : List Bool)
    (dom : ∀ i, w i=true → v i=true) :
 ∀ i, run j w gs i=true → orient j v s gs i=true := by
 induction gs generalizing j w v s with
 | nil => exact dom
 | cons g gs ih =>
   apply ih
   intro i
   by_cases hi : i=j
   · simpa [set,hi] using upper g (s.headD false) (w g.2.1) (w g.2.2) (v g.2.1) (v g.2.2)
        (dom _) (dom _)
   · simpa [set,hi] using dom i

variable {V : Type*} [DecidableEq V]
def unionGate (g : Gate) (b : Bool) (l r : Finset V) :=
 if g.1 then (if b then l else r) else l ∪ r
def mask (j : Nat) (w : Nat → Finset V) (s : List Bool) : List Gate → Nat → Finset V
 | [] => w
 | g::gs => mask (j+1) (fun i => if i=j then unionGate g (s.headD false) (w g.2.1) (w g.2.2) else w i)
              (if g.1 then s.tail else s) gs
def hits (X U : Finset V) : Bool := !decide (Disjoint U X)
theorem unionCorrect (X : Finset V) (g : Gate) (b : Bool) (l r : Finset V) :
 hits X (unionGate g b l r) = chosen g b (hits X l) (hits X r) := by
 cases op : g.1 <;> cases b <;> by_cases hl : Disjoint l X <;> by_cases hr : Disjoint r X <;> simp [unionGate,chosen,hits,op,hl,hr,Finset.disjoint_union_left]

theorem maskCorrect (gs : List Gate) (j : Nat) (w : Nat → Finset V) (s : List Bool) (X : Finset V) :
 ∀ i, hits X (mask j w s gs i)=orient j (fun i => hits X (w i)) s gs i := by
 induction gs generalizing j w s with
 | nil => intro i; rfl
 | cons g gs ih =>
   intro i
   rw [mask,orient,ih]
   congr 2
   funext k
   by_cases h : k=j <;> simp [set,h,unionCorrect]
end Grant1796044508.PhysicalChoice
