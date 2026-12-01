import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_42696.MarkedPinning
abbrev Wire (R : Type) := R → Bool

def inv {R} (a : Wire R) : Wire R := fun r => !(a r)

def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b

def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b

noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0

noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum

def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)

def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a

def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)

theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩

theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩

theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)

theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def readW {R : Type} (w : List (Wire R)) (i : Nat) : Wire R := w.getD i (fun _ => false)
private def ew {R : Type} (w : List (Wire R)) (g : Gate) : Wire R :=
  fun r => g.op.eval (g.inputs.map (fun i => readW w i r))
private def runW {R : Type} (gs : List Gate) (w : List (Wire R)) :=
  gs.foldl (fun pool g => pool ++ [ew pool g]) w
private def binary (g : Gate) : Bool := match g.op with | .not => false | _ => true

private theorem read_ok {R : Type} {bank w : List (Wire R)} (h : supply true bank w) (i : Nat) :
    Available true bank (readW w i) := by
  simp only [readW,List.getD_eq_getElem?_getD]
  cases hi : w[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rfl⟩)
  | some a => exact h _ (List.mem_of_getElem? hi)

private theorem step_words {R : Type} {roots bank w : List (Wire R)} {k}
    (hr : Reach true roots k bank) (hw : supply true bank w) (g : Gate)
    (fan : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∃ l next, Reach true roots l next ∧ l ≤ k + (binary g).toNat ∧
      supply true next (w ++ [ew w g]) := by
  have extend {v : Wire R} {next : List (Wire R)} (hold : supply true next w)
      (hv : Available true next v) : supply true next (w ++ [v]) := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hold a ha
    · have e : a = v := by simpa using ha
      exact e.symm ▸ hv
  have low (v : Wire R) (hv : Available true bank v) (t : Nat) :
      ∃ l next, Reach true roots l next ∧ l ≤ k+t ∧ supply true next (w++[v]) :=
    ⟨k,bank,hr,by omega,extend hw hv⟩
  have high (op : Bool) (i j : Nat) :
      ∃ l next, Reach true roots l next ∧ l ≤ k+1 ∧ supply true next (w++[combine op (readW w i) (readW w j)]) := by
    exact ⟨k+1,_,Reach.two op hr (read_ok hw i) (read_ok hw j),le_rfl,
      extend (fun a ha => available_cons _ (hw a ha)) (Or.inl (List.mem_cons_self))⟩
  obtain ⟨op,L⟩ := g
  rcases fan with ⟨ops,len⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ops
  rcases ops with rfl | rfl | rfl
  · cases L with
    | nil => exact low _ (Or.inr (Or.inl ⟨true,rfl⟩)) _
    | cons i is =>
      cases is with
      | nil =>
        have e : ew w ⟨.and,[i]⟩ = readW w i := by funext r; simp [ew,GateOp.eval]
        rw [e]; exact low _ (read_ok hw i) _
      | cons j js =>
        cases js with
        | nil =>
          have e : ew w ⟨.and,[i,j]⟩ = combine false (readW w i) (readW w j) := by funext r; simp [ew,GateOp.eval,combine]
          rw [e]; exact high false i j
        | cons _ _ => simp at len
  · cases L with
    | nil => exact low _ (Or.inr (Or.inl ⟨false,rfl⟩)) _
    | cons i is =>
      cases is with
      | nil =>
        have e : ew w ⟨.or,[i]⟩ = readW w i := by funext r; simp [ew,GateOp.eval]
        rw [e]; exact low _ (read_ok hw i) _
      | cons j js =>
        cases js with
        | nil =>
          have e : ew w ⟨.or,[i,j]⟩ = combine true (readW w i) (readW w j) := by funext r; simp [ew,GateOp.eval,combine]
          rw [e]; exact high true i j
        | cons _ _ => simp at len
  · cases L with
    | nil => exact low _ (Or.inr (Or.inl ⟨true,rfl⟩)) _
    | cons i is => exact low _ (avail_inv rfl (read_ok hw i)) _

theorem physical_program {R : Type} {roots bank w : List (Wire R)} {k}
    (hr : Reach true roots k bank) (hw : supply true bank w) (gs : List Gate)
    (fan : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∃ l next, Reach true roots l next ∧ l ≤ k + gs.countP binary ∧ supply true next (runW gs w) := by
  induction gs generalizing k bank w with
  | nil => exact ⟨k,bank,hr,by simp,hw⟩
  | cons g gs ih =>
    obtain ⟨m,mid,hm,bound,sup⟩ := step_words hr hw g (fan g (by simp))
    obtain ⟨l,final,hf,bl,sf⟩ := ih hm sup (fun g hg => fan g (by simp [hg]))
    refine ⟨l,final,hf,?_,sf⟩
    cases e : binary g <;> simp [List.countP_cons,e] at bound ⊢ <;> omega

private theorem read_value {R : Type} (w : List (Wire R)) (i : Nat) (r : R) :
    readW w i r = (w.map (fun v => v r)).getD i false := by
  simp only [readW,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[i]? <;> rfl

private theorem run_value {R : Type} (gs : List Gate) (w : List (Wire R)) (r : R) :
    (runW gs w).map (fun v => v r) =
    gs.foldl (fun pool g => pool++[g.op.eval (g.inputs.map (fun i=> pool.getD i false))]) (w.map (fun v=>v r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (runW gs (w++[ew w g])).map _ = _
    rw [ih]
    simp [List.map_append,ew,read_value]

end PEqualNP.Outside.L_meta_42696.MarkedPinning
