import PEqualNP.Defs
namespace PlaneOrdered
open PEqualNP.CircuitLowerBounds

def wf (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem eval_eq (gs : List Gate) (o : ℕ) (x : List Bool) :
    Circuit.eval ⟨gs, o⟩ x = (wf gs x).getD o false := rfl

theorem wf_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    wf (gs ++ [g]) w = wf gs w ++ [g.op.eval (g.inputs.map fun i => (wf gs w).getD i false)] := by
  simp [wf, List.foldl_append]

theorem wf_len (gs : List Gate) : ∀ w : List Bool, (wf gs w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp [wf]
  | cons g gs ih =>
    intro w
    have := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    simp only [wf, List.foldl_cons] at this ⊢
    rw [this]; simp; omega

theorem wf_keep (gs : List Gate) : ∀ (w : List Bool) (i : ℕ), i < w.length →
    (wf gs w).getD i false = w.getD i false := by
  induction gs with
  | nil => intro w i _; rfl
  | cons g gs ih =>
    intro w i hi
    have := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) i (by simp; omega)
    simp only [wf, List.foldl_cons] at this ⊢
    rw [this]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem wf_prefix (pre post : List Gate) (w : List Bool) (i : ℕ)
    (hi : i < w.length + pre.length) :
    (wf (pre ++ post) w).getD i false = (wf pre w).getD i false := by
  have : wf (pre ++ post) w = wf post (wf pre w) := by simp [wf, List.foldl_append]
  rw [this]
  exact wf_keep post _ i (by rw [wf_len]; exact hi)

theorem getD_snoc_lt (L : List Bool) (a : Bool) (w : ℕ) (h : w < L.length) :
    (L ++ [a]).getD w false = L.getD w false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc_eq (L : List Bool) (a : Bool) : (L ++ [a]).getD L.length false = a := by
  simp [List.getD_eq_getElem?_getD]

end PlaneOrdered
namespace Plane
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev V := Fin 13
abbrev Board := Finset V × Finset V
def Inc (p l : V) := (p.val+l.val)%13 ∈ ([0,1,3,9] : List Nat)
def independent (z : Board) := ∀ p ∈ z.1, ∀ l ∈ z.2, ¬Inc p l
def hit (z : Board) := ∃ p ∈ z.1, ∃ l ∈ z.2, Inc p l
def vec (z : Board) (i : Fin 26) : Bool :=
  if i.val<13 then decide (Fin.ofNat 13 i.val ∈ z.1) else decide (Fin.ofNat 13 i.val ∈ z.2)
def tap (C : Circuit) (i : Nat) (z : Board) := (C.wires (List.ofFn (vec z))).getD i false
def positives (C : Circuit) (i j : Nat) := ∀ p l : V, Inc p l →
  tap C i ({p},{l})=true ∧ tap C j ({p},{l})=true
def negatives (C : Circuit) (i j : Nat) := ∀ z, Maximal independent z →
  tap C i z=false ∨ tap C j z=false
end Plane
namespace Plane.Terminal
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev Lower (s : Nat) := ∀ {C : Circuit} {i j : Nat}, Monotone2 C →
  positives C i j → negatives C i j → s≤C.size
def Host (pre : List Gate) (g : Gate) (post : List Gate) (o : Nat) : Circuit := ⟨pre++g::post,o⟩
def Prep (pre : List Gate) : Circuit := ⟨pre,0⟩
def stamp (pre : List Gate) := 26+pre.length
lemma earlier {pre g post o i} (hi : i<stamp pre) (z : Board) :
    tap (Host pre g post o) i z=tap (Prep pre) i z := by
  apply PlaneOrdered.wf_prefix
  simpa only [List.length_ofFn] using hi
lemma terminal {pre g post o} (z : Board) :
    tap (Host pre g post o) (stamp pre) z=g.op.eval (g.inputs.map fun i => tap (Prep pre) i z) := by
  change (PlaneOrdered.wf (pre++g::post) (List.ofFn (vec z))).getD (stamp pre) false=_
  have eq : pre++g::post=(pre++[g])++post := by simp
  rw [eq,PlaneOrdered.wf_prefix,PlaneOrdered.wf_snoc]
  · have len : (PlaneOrdered.wf pre (List.ofFn (vec z))).length=stamp pre := by simp [PlaneOrdered.wf_len,stamp]
    rw [←len,PlaneOrdered.getD_snoc_eq];rfl
  · simp [stamp]
lemma prepMono {pre g post o} (hm : Monotone2 (Host pre g post o)) : Monotone2 (Prep pre) := by
  intro v hv
  exact hm v (List.mem_append_left _ hv)

theorem surplus {s pre g post o b p}
    (low : Lower s) (hm : Monotone2 (Host pre g post o))
    (pos : positives (Prep pre) b p) (neg : negatives (Prep pre) b p) :
    s+1≤(Host pre g post o).size := by
  have count:=low (prepMono hm) pos neg
  change s≤pre.length at count
  simp [Host,Circuit.size];omega

/-- A binary AND ending the later tap requires two distinct earlier-tap errors
unless the full scalar charge has already been paid. -/
theorem andAlternative {s pre post o b p q} (low : Lower s)
    (hm : Monotone2 (Host pre ⟨.and,[p,q]⟩ post o)) (hb : b<stamp pre)
    (hp : positives (Host pre ⟨.and,[p,q]⟩ post o) b (stamp pre))
    (hn : negatives (Host pre ⟨.and,[p,q]⟩ post o) b (stamp pre)) :
    s+1 ≤ (Host pre ⟨.and,[p,q]⟩ post o).size ∨
    ∃ x y : Board,x≠y ∧ Maximal independent x ∧ Maximal independent y ∧
      tap (Prep pre) b x=true ∧ tap (Prep pre) b y=true ∧
      tap (Prep pre) p x=true ∧ tap (Prep pre) q x=false ∧
      tap (Prep pre) p y=false ∧ tap (Prep pre) q y=true := by
  classical
  have flags (a l : V) (ed : Inc a l) := hp a l ed
  simp only [earlier hb,terminal, List.map_cons,List.map_nil,GateOp.eval,List.all_cons,List.all_nil,
    id_eq,Bool.and_true,Bool.and_eq_true] at flags
  have pp : positives (Prep pre) b p := fun a l ed => ⟨(flags a l ed).1,(flags a l ed).2.1⟩
  have pq : positives (Prep pre) b q := fun a l ed => ⟨(flags a l ed).1,(flags a l ed).2.2⟩
  by_cases np : negatives (Prep pre) b p
  · exact Or.inl (surplus low hm pp np)
  by_cases nq : negatives (Prep pre) b q
  · exact Or.inl (surplus low hm pq nq)
  unfold negatives at np nq
  push_neg at np nq
  obtain ⟨x,hx,bx,px⟩:=np
  obtain ⟨y,hy,byy,qy⟩:=nq
  have xx:=hn x hx
  have yy:=hn y hy
  simp only [earlier hb,terminal,List.map_cons,List.map_nil,GateOp.eval,List.all_cons,List.all_nil,
    id_eq,Bool.and_true] at xx yy
  have bx' : tap (Prep pre) b x=true := by cases h : tap (Prep pre) b x <;> simp_all
  have px' : tap (Prep pre) p x=true := by cases h : tap (Prep pre) p x <;> simp_all
  have by' : tap (Prep pre) b y=true := by cases h : tap (Prep pre) b y <;> simp_all
  have qy' : tap (Prep pre) q y=true := by cases h : tap (Prep pre) q y <;> simp_all
  have qx : tap (Prep pre) q x=false := by simpa [bx',px'] using xx
  have py : tap (Prep pre) p y=false := by simpa [by',qy'] using yy
  exact Or.inr ⟨x,y,(fun eq => by subst y; simp_all),hx,hy,bx',by',px',qx,py,qy'⟩

theorem andUnique {s pre post o b p q} (low : Lower s)
    (hm : Monotone2 (Host pre ⟨.and,[p,q]⟩ post o)) (hb : b<stamp pre)
    (hp : positives (Host pre ⟨.and,[p,q]⟩ post o) b (stamp pre))
    (hn : negatives (Host pre ⟨.and,[p,q]⟩ post o) b (stamp pre))
    (unique : ∀ x y, Maximal independent x → Maximal independent y →
      tap (Host pre ⟨.and,[p,q]⟩ post o) b x=true →
      tap (Host pre ⟨.and,[p,q]⟩ post o) b y=true → x=y) :
    s+1≤(Host pre ⟨.and,[p,q]⟩ post o).size := by
  rcases andAlternative low hm hb hp hn with done|⟨x,y,ne,hx,hy,bx,byy,_⟩
  · exact done
  · exact (ne (unique x y hx hy ((earlier hb x).trans bx) ((earlier hb y).trans byy))).elim
end Plane.Terminal
