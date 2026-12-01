import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_42696.Rank
open PEqualNP.CircuitLowerBounds

private def run (gs : List Gate) (w : List Bool) := gs.foldl
  (fun a g => a ++ [g.op.eval (g.inputs.map fun i => a.getD i false)]) w

private def tick (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def code : List Gate → List Bool → List Bool
  | [], _ => []
  | g::gs, w =>
    let a := tick w g
    match g.op with
    | .not => (g.op.eval (g.inputs.map fun i => w.getD i false)) :: code gs a
    | _ => code gs a

private def mark (g : Gate) : Bool := match g.op with | .not => true | _ => false

private theorem code_len (gs : List Gate) (w : List Bool) :
    (code gs w).length = (gs.filter mark).length := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    cases h : g.op <;> simp [code,h,mark,List.filter_cons,ih]

private def ordered (x y : List Bool) :=
  x.length=y.length ∧ ∀ i, x.getD i false=true → y.getD i false=true

private theorem extend_order {x y : List Bool} (w : ordered x y) {a b : Bool}
    (ab : a=true → b=true) : ordered (x++[a]) (y++[b]) := by
  refine ⟨by simp [w.1],?_⟩
  intro i
  by_cases before : i < x.length
  · rw [List.getD_append _ _ _ _ before,List.getD_append _ _ _ _ (w.1 ▸ before)]
    exact w.2 i
  · rw [List.getD_append_right _ _ _ _ (by omega),List.getD_append_right _ _ _ _ (by rw [←w.1]; omega),←w.1]
    cases i-x.length <;> simpa using ab <;> simp

private theorem output_order {gs : List Gate}
    (ops : ∀ g∈gs, g.op = .and ∨ g.op = .or ∨ g.op = .not)
    {x y : List Bool} (w : ordered x y) (same : code gs x=code gs y) :
    ordered (run gs x) (run gs y) := by
  induction gs generalizing x y with
  | nil => exact w
  | cons g gs ih =>
    have rest (a) (ha : a∈gs) := ops a (List.mem_cons_of_mem _ ha)
    change ordered (run gs (tick x g)) (run gs (tick y g))
    have casesG := ops g (List.mem_cons_self ..)
    rcases casesG with h|h|h
    · apply ih rest (extend_order w ?_) (by simpa only [code,tick,h] using same)
      simp only [h,GateOp.eval,List.all_eq_true,List.mem_map,forall_exists_index,and_imp]
      intro all z i hi ei
      subst z
      exact w.2 i (all _ _ hi rfl)
    · apply ih rest (extend_order w ?_) (by simpa only [code,tick,h] using same)
      simp only [h,GateOp.eval,List.any_eq_true,List.mem_map]
      rintro ⟨z,⟨i,hi,rfl⟩,yes⟩
      exact ⟨_,⟨i,hi,rfl⟩,w.2 i yes⟩
    · simp only [code,h,List.cons.injEq] at same
      apply ih rest (extend_order w ?_) same.2
      rw [h]
      exact fun e => same.1.symm.trans e

private theorem input_order {n : Nat} {x y : Fin n → Bool} (xy : ∀ i, x i=true → y i=true) :
    ordered (List.ofFn x ++ [false,true]) (List.ofFn y ++ [false,true]) := by
  refine ⟨by simp,?_⟩
  intro i
  by_cases h : i<n
  · rw [List.getD_append _ _ _ _ (by simpa),List.getD_append _ _ _ _ (by simpa)]
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,h] using xy ⟨i,h⟩
  · rw [List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt h),
        List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt h)]
    simp
private def driverNumber : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 0 else 2^bs.length) + driverNumber bs

private theorem driver_bound (l : List Bool) : driverNumber l < 2^l.length := by
  induction l with
  | nil => decide
  | cons b bs ih => cases b <;> simp [driverNumber,pow_succ] <;> omega

private theorem driver_injective {a b : List Bool} (len : a.length=b.length)
    (num : driverNumber a=driverNumber b) : a=b := by
  induction a generalizing b with
  | nil => simpa using len.symm
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      have sz : xs.length=ys.length := by simpa using len
      have h₁ := driver_bound xs
      have h₂ := driver_bound ys
      rw [sz] at h₁
      cases x <;> cases y <;> simp [driverNumber,sz] at num ⊢ <;> first | exact ih sz num | omega

private theorem driver_mono (gs : List Gate) (ops : ∀ g∈gs, g.op=.and ∨ g.op=.or ∨ g.op=.not)
    {a b : List Bool} (ab : ordered a b) :
    driverNumber (code gs a) ≤ driverNumber (code gs b) := by
  induction gs generalizing a b with
  | nil => rfl
  | cons g gs ih =>
    have tailops := fun h (hh : h∈gs) => ops h (by simp [hh])
    have oneops : ∀ u ∈ [g], u.op=.and ∨ u.op=.or ∨ u.op=.not := by
      simpa using ops g (by simp)
    have growth (same : code [g] a=code [g] b) : ordered (tick a g) (tick b g) :=
      output_order oneops ab same
    rcases ops g (by simp) with eq|eq|eq
    · simp only [code,eq]
      exact ih tailops (growth (by simp [code,eq]))
    · simp only [code,eq]
      exact ih tailops (growth (by simp [code,eq]))
    · let out (w : List Bool) := g.op.eval (g.inputs.map fun i => w.getD i false)
      have anti : out b=true → out a=true := by
        cases inp : g.inputs with
        | nil => simp [out,eq,inp,GateOp.eval]
        | cons i more =>
          simp only [out,eq,inp,GateOp.eval,List.map_cons,List.headD_cons,Bool.not_eq_true']
          intro bz
          cases az : a.getD i false
          · rfl
          · have := ab.2 i az
            simp_all
      have len : (code gs (tick a g)).length=(code gs (tick b g)).length := by simp [code_len]
      change driverNumber (code (g::gs) a) ≤ driverNumber (code (g::gs) b)
      simp only [code,eq]
      rw [←eq]
      change driverNumber (out a :: code gs (tick a g)) ≤ driverNumber (out b :: code gs (tick b g))
      by_cases same : out a=out b
      · have next : ordered (tick a g) (tick b g) := extend_order ab (by change out a=true → out b=true; rw [same]; exact id)
        simpa only [driverNumber,same,len,Nat.add_le_add_iff_left] using
          Nat.add_le_add_left (ih tailops next) (if out b then 0 else 2^(code gs (tick b g)).length)
      · have zero : out b=false := by cases hb : out b <;> simp_all
        have one : out a=true := by cases ha : out a <;> simp_all
        have bound := driver_bound (code gs (tick a g))
        rw [len] at bound
        simp only [driverNumber,one,zero,Bool.false_eq_true,if_false,if_true,Nat.zero_add]
        omega

/-- The lexicographic number of NOT-driver bits is monotone and strictly rises whenever a wire falls. -/
theorem circuit_rank {n : Nat} (C : Circuit) (fan : PEqualNP.MetaComplexity.FanInTwo C) :
    ∃ h : (Fin n → Bool) → Nat, Monotone h ∧ (∀ x, h x < 2^PEqualNP.NotBracket.notCount C) ∧
      ∀ x y, x ≤ y → h x = h y → ∀ w,
        (C.wires (List.ofFn x ++ [false,true])).getD w false=true →
        (C.wires (List.ofFn y ++ [false,true])).getD w false=true := by
  let raw (x : Fin n → Bool) := List.ofFn x ++ [false,true]
  let h (x : Fin n → Bool) := driverNumber (code C.gates (raw x))
  have ops (g : Gate) (mem : g ∈ C.gates) := (fan g mem).1
  have order {x y : Fin n → Bool} (xy : x ≤ y) : ordered (raw x) (raw y) := by
    apply input_order
    intro i hi
    have v := xy i
    rw [hi] at v
    exact le_antisymm (by cases y i <;> decide) v
  have size : (C.gates.filter mark).length = PEqualNP.NotBracket.notCount C := by
    unfold PEqualNP.NotBracket.notCount
    congr 1
    apply List.filter_congr
    intro g _
    cases eq : g.op <;> simp [mark,eq]
  refine ⟨h,fun x y xy => driver_mono _ ops (order xy),?_,?_⟩
  · intro x
    simpa only [h,code_len,size] using driver_bound (code C.gates (raw x))
  · intro x y xy eq w
    have same : code C.gates (raw x)=code C.gates (raw y) := driver_injective (by simp [code_len]) eq
    exact (output_order ops (order xy) same).2 w

end PEqualNP.Outside.L_meta_42696.Rank

namespace PEqualNP.Outside.L_meta_42696
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev row (x : Fin 256) (i : Fin 8) := x.val.testBit i.val
abbrev ins (x : Fin 256) := List.ofFn (row x) ++ [false,true]
abbrev cov (x : Fin 256) := ∀ i j : Fin 8, i < j →
  (258987200 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true →
  row x i = true ∨ row x j = true
theorem twoInverters (C : Circuit) (fan : FanInTwo C) (p q : ℕ)
    (h : ∀ x : Fin 256, cov x →
      (C.wires (ins x)).getD p false = xor (row x 0) (row x 4) ∧
      (C.wires (ins x)).getD q false = xor (row x 4) (row x 1)) :
    2 ≤ PEqualNP.NotBracket.notCount C := by
  obtain ⟨rank,mono,bound,stable⟩ := Rank.circuit_rank (n:=8) C fan
  have h1 : row 252 ≤ row 253 := by decide
  have h2 : row 253 ≤ row 255 := by decide
  have p1 : (C.wires (ins 252)).getD p false = true := (h 252 (by decide)).1
  have p2 : (C.wires (ins 253)).getD p false = false := (h 253 (by decide)).1
  have q2 : (C.wires (ins 253)).getD q false = true := (h 253 (by decide)).2
  have q3 : (C.wires (ins 255)).getD q false = false := (h 255 (by decide)).2
  have first : rank (row 252) < rank (row 253) := by
    apply lt_of_le_of_ne (mono h1)
    intro eq
    exact Bool.noConfusion ((stable _ _ h1 eq p p1).symm.trans p2)
  have second : rank (row 253) < rank (row 255) := by
    apply lt_of_le_of_ne (mono h2)
    intro eq
    exact Bool.noConfusion ((stable _ _ h2 eq q q2).symm.trans q3)
  have cap := bound (row 255)
  by_contra! low
  have cases0 : PEqualNP.NotBracket.notCount C = 0 ∨ PEqualNP.NotBracket.notCount C = 1 := by omega
  rcases cases0 with hh | hh <;> rw [hh] at cap <;> norm_num at cap <;> omega
end PEqualNP.Outside.L_meta_42696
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

def project {R : Type} (p : R → R) (w : Wire R) : Wire R := w ∘ p
def Simple {R : Type} (p : R → R) (x w : Wire R) : Prop :=
  project p w = w ∨ w = x ∨ w = inv x

private theorem project_inv {R : Type} (p : R → R) (a : Wire R) :
    project p (inv a) = inv (project p a) := rfl

private theorem project_combine {R : Type} (p : R → R) (op : Bool) (a b : Wire R) :
    project p (combine op a b) = combine op (project p a) (project p b) := by
  cases op <;> rfl

private theorem simple_inv {R : Type} {p : R → R} {x w : Wire R} (h : Simple p x w) :
    Simple p x (inv w) := by
  rcases h with h | rfl | rfl
  · exact Or.inl ((project_inv p w).trans (congrArg inv h))
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl (inv_inv' x))

private theorem available_simple {R : Type} {p : R → R} {x w : Wire R} {bank : List (Wire R)}
    (hh : ∀ a ∈ bank, Simple p x a) (hw : Available true bank w) : Simple p x w := by
  rcases hw with hw | ⟨b,rfl⟩ | ⟨_,hw⟩
  · exact hh w hw
  · exact Or.inl rfl
  · simpa only [inv_inv'] using simple_inv (hh _ hw)

private theorem lift_available {R : Type} {p : R → R} {bank next : List (Wire R)}
    (sub : ∀ w ∈ bank, Available true next (project p w)) :
    ∀ w, Available true bank w → Available true next (project p w) := by
  intro w hh
  rcases hh with hh | ⟨b,rfl⟩ | ⟨_,hh⟩
  · exact sub w hh
  · exact Or.inr (Or.inl ⟨b,rfl⟩)
  · have h := avail_inv rfl (sub _ hh)
    simpa only [project_inv,inv_inv'] using h

theorem pin_bookkeeping {R : Type} (p : R → R) (x : Wire R) (hx : Constant (project p x))
    (roots : List (Wire R)) (init : ∀ w ∈ roots, Simple p x w) {k bank}
    (h : Reach true roots k bank) :
    ∃ q next, Reach true (roots.map (project p)) q next ∧ q ≤ k ∧
      (∀ w, Available true bank w → Available true next (project p w)) ∧
      (q < k ∨ ∀ w ∈ bank, Simple p x w) := by
  classical
  induction h using Reach.ind with
  | start =>
    refine ⟨0,_,Reach.start,le_rfl,lift_available ?_,Or.inr init⟩
    exact fun w hw => Or.inl (List.mem_map_of_mem hw)
  | @two k bank a b op old ha hb ih =>
    obtain ⟨q,next,hq,le,sub,pay⟩ := ih
    let c := combine op a b
    let c' := combine op (project p a) (project p b)
    have ec : project p c = c' := project_combine p op a b
    have stay (hc : Available true next c') :
        ∀ w, Available true (c :: bank) w → Available true next (project p w) := by
      apply lift_available
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hh
      · exact ec.symm ▸ hc
      · exact sub w (Or.inl hh)
    by_cases prior : q < k
    · refine ⟨q+1,c'::next, Reach.two op hq (sub a ha) (sub b hb),by omega,?_,Or.inl (by omega)⟩
      apply lift_available
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hh
      · exact ec.symm ▸ Or.inl (List.mem_cons_self)
      · exact available_cons _ (sub _ (Or.inl hh))
    have cheap := pay.resolve_left prior
    have sa := available_simple cheap ha
    have sb := available_simple cheap hb
    by_cases fixed : project p a = a ∧ project p b = b
    · refine ⟨q+1,c'::next,Reach.two op hq (sub a ha) (sub b hb),by omega,?_,Or.inr ?_⟩
      · apply lift_available
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hh
        · exact ec.symm ▸ Or.inl (List.mem_cons_self)
        · exact available_cons _ (sub _ (Or.inl hh))
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hh
        · exact Or.inl (ec.trans (congrArg₂ (combine op) fixed.1 fixed.2))
        · exact cheap _ hh
    have constantOf {w : Wire R} (sw : Simple p x w) (nw : project p w ≠ w) : Constant (project p w) := by
      rcases sw.resolve_left nw with rfl | rfl
      · exact hx
      · exact inv_constant hx
    have ca : Constant (project p a) ∨ Constant (project p b) := by
      by_cases e : project p a = a
      · exact Or.inr (constantOf sb (fun f => fixed ⟨e,f⟩))
      · exact Or.inl (constantOf sa e)
    exact ⟨q,next,hq,by omega,stay (from_constant op ca (sub a ha) (sub b hb)),Or.inl (by omega)⟩

theorem eliminate_pin {R : Type} (p : R → R) (x : Wire R) (hx : Constant (project p x))
    (roots : List (Wire R)) (init : ∀ w ∈ roots, Simple p x w) {k bank}
    (h : Reach true roots k bank) (f : Wire R) (hf : Available true bank f)
    (essential : ¬ Simple p x f) :
    ∃ q next, Reach true (roots.map (project p)) q next ∧ q < k ∧
      ∀ w, Available true bank w → Available true next (project p w) := by
  obtain ⟨q,next,hq,_,sub,cases⟩ := pin_bookkeeping p x hx roots init h
  exact ⟨q,next,hq,cases.resolve_right (fun hs => essential (available_simple hs hf)),sub⟩

set_option maxRecDepth 32768
set_option maxHeartbeats 0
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

abbrev R8 := Fin 256
def raw8 (i : Fin 8) : Wire R8 := fun r => r.val.testBit i.val
def rawList : List (Wire R8) := List.ofFn raw8
def pin2 (r : R8) : R8 := Fin.ofNat 256 (r.val &&& 251)
def pin3 (r : R8) : R8 := Fin.ofNat 256 (r.val &&& 247)
def e8 (r : R8) : Bool := decide (∃ i j : Fin 8, i<j ∧
  (258987200 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true ∧ raw8 i r = true ∧ raw8 j r = true)

private theorem pinTables : ∀ (i : Fin 8) (r : R8),
    raw8 i (pin2 r) = (if i = 2 then false else raw8 i r) ∧
    raw8 i (pin3 r) = (if i = 3 then false else raw8 i r) ∧
    raw8 i (pin2 (pin3 r)) = (if i = 2 ∨ i = 3 then false else raw8 i r) := by decide +kernel

private theorem firstRoots : ∀ w ∈ rawList, Simple pin2 (raw8 2) w := by
  intro w hw
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
  by_cases e : i = 2
  · subst i; exact Or.inr (Or.inl rfl)
  · exact Or.inl (funext (fun r => by simpa [project,e] using (pinTables i r).1))

private theorem nextRoots : ∀ w ∈ rawList.map (project pin2), Simple pin3 (raw8 3) w := by
  intro w hw
  obtain ⟨source,hsource,hmap⟩ := List.mem_map.mp hw
  rw [← hmap]
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hsource
  by_cases e : i = 3
  · subst i
    exact Or.inr (Or.inl (funext (fun r => by simpa [project] using (pinTables 3 r).1)))
  · left
    funext r
    change raw8 i (pin2 (pin3 r)) = raw8 i (pin2 r)
    simp only [(pinTables i r).2.2,(pinTables i r).1,e,or_false]

private theorem pressure2 : ¬ Simple pin2 (raw8 2) e8 := by
  rintro (h | h | h)
  · exact (by decide +kernel : project pin2 e8 36 ≠ e8 36) (congrFun h 36)
  · exact (by decide +kernel : e8 4 ≠ raw8 2 4) (congrFun h 4)
  · exact (by decide +kernel : e8 0 ≠ inv (raw8 2) 0) (congrFun h 0)

private theorem pressure3 : ¬ Simple pin3 (raw8 3) (project pin2 e8) := by
  rintro (h | h | h)
  · exact (by decide +kernel : project pin3 (project pin2 e8) 72 ≠ project pin2 e8 72) (congrFun h 72)
  · exact (by decide +kernel : project pin2 e8 8 ≠ raw8 3 8) (congrFun h 8)
  · exact (by decide +kernel : project pin2 e8 0 ≠ inv (raw8 3) 0) (congrFun h 0)

theorem reduceToSix {k bank} (gen : Reach true rawList k bank) (budget : k ≤ 13) (a b : Wire R8)
    (sc : Available true bank e8) (aa : Available true bank a) (ab : Available true bank b)
    (marks : ∀ r, e8 r = false → a r = xor (raw8 0 r) (raw8 4 r) ∧ b r = xor (raw8 4 r) (raw8 1 r)) :
    ∃ l next u v, l ≤ 11 ∧ Reach true ((rawList.map (project pin2)).map (project pin3)) l next ∧
      Available true next (project pin3 (project pin2 e8)) ∧ Available true next u ∧ Available true next v ∧
      ∀ r, e8 (pin2 (pin3 r)) = false →
        u r = xor (raw8 0 r) (raw8 4 r) ∧ v r = xor (raw8 4 r) (raw8 1 r) := by
  have c2 : Constant (project pin2 (raw8 2)) :=
    ⟨false,funext (fun r => by simpa [project] using (pinTables 2 r).1)⟩
  have c3 : Constant (project pin3 (raw8 3)) :=
    ⟨false,funext (fun r => by simpa [project] using (pinTables 3 r).2.1)⟩
  obtain ⟨n,s,hs,hsmall,all⟩ := eliminate_pin pin2 (raw8 2) c2 rawList firstRoots gen e8 sc pressure2
  obtain ⟨l,t,ht,hsmaller,all'⟩ := eliminate_pin pin3 (raw8 3) c3 _ nextRoots hs (project pin2 e8) (all _ sc) pressure3
  refine ⟨l,t,project pin3 (project pin2 a),project pin3 (project pin2 b),by omega,ht,all' _ (all _ sc),
    all' _ (all _ aa),all' _ (all _ ab),?_⟩
  intro r hr
  have h := marks (pin2 (pin3 r)) hr
  change a (pin2 (pin3 r)) = _ ∧ b (pin2 (pin3 r)) = _
  have keep (i : Fin 8) (h2 : i ≠ 2) (h3 : i ≠ 3) :
      raw8 i (pin2 (pin3 r)) = raw8 i r := by simpa [h2,h3] using (pinTables i r).2.2
  simpa only [keep 0 (by decide) (by decide),keep 4 (by decide) (by decide),keep 1 (by decide) (by decide)] using h

def CanSix : Prop :=
  ∃ (l : Nat) (next : List (Wire R8)) (u v : Wire R8),
    l ≤ 11 ∧ Reach true ((rawList.map (project pin2)).map (project pin3)) l next ∧
    Available true next (project pin3 (project pin2 e8)) ∧ Available true next u ∧ Available true next v ∧
    ∀ r, e8 (pin2 (pin3 r)) = false →
      u r = xor (raw8 0 r) (raw8 4 r) ∧ v r = xor (raw8 4 r) (raw8 1 r)

private def s0 : List (Wire R8) := rawList.map inv ++ [fun _ => false, fun _ => true]
private def xc (r : R8) : R8 := Fin.ofNat 256 (255 - r.val)
private theorem dualRows : ∀ r : R8,
    s0.map (fun a => a r) = ins (xc r) ∧ (cov (xc r) ↔ e8 r = false) ∧
    xor (row (xc r) 0) (row (xc r) 4) = xor (raw8 0 r) (raw8 4 r) ∧
    xor (row (xc r) 4) (row (xc r) 1) = xor (raw8 4 r) (raw8 1 r) := by decide +kernel

private theorem binaryPartition (gs : List Gate) :
    gs.countP binary + (gs.filter (fun g => !binary g)).length = gs.length := by
  induction gs with
  | nil => decide
  | cons g gs ih =>
    cases e : g.op <;> simp [binary,e,List.filter_cons] at * <;> omega

private theorem toCanSix (C : Circuit) (fan : FanInTwo C) (p q : Nat) (sz : C.size ≤ 15)
    (scalar : ∀ x : Fin 256, C.eval (ins x)=true ↔ cov x)
    (taps : ∀ x : Fin 256, cov x → (C.wires (ins x)).getD p false = xor (row x 0) (row x 4) ∧
      (C.wires (ins x)).getD q false = xor (row x 4) (row x 1)) : CanSix := by
  have hin : supply true rawList s0 := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact avail_inv rfl (Or.inl hx)
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (Or.inl ⟨false,rfl⟩)
      · have e : a = fun _ => true := by simpa using h
        exact Or.inr (Or.inl ⟨true,e⟩)
  obtain ⟨k,bank,hr,budget,hw⟩ := physical_program Reach.start hin C.gates fan
  have hn := twoInverters C fan p q taps
  have countEq : (C.gates.filter (fun g => !binary g)).length = PEqualNP.NotBracket.notCount C := by
    unfold PEqualNP.NotBracket.notCount
    congr 1
    apply List.filter_congr
    intro g _
    cases e : g.op <;> simp [binary,e]
  rw [← countEq] at hn
  have hp := binaryPartition C.gates
  change C.gates.length ≤ 15 at sz
  have limited : k ≤ 13 := by omega
  let v (i : Nat) := readW (runW C.gates s0) i
  have val (i : Nat) (r : R8) : v i r = (C.wires (ins (xc r))).getD i false := by
    rw [show v i r = ((runW C.gates s0).map (fun a => a r)).getD i false from read_value _ i r,
      run_value,(dualRows r).1]
    rfl
  have out : v C.output = inv e8 := by
    funext r
    rw [val]
    change C.eval (ins (xc r)) = !(e8 r)
    have iff := (scalar (xc r)).trans (dualRows r).2.1
    cases h : C.eval (ins (xc r)) <;> cases e : e8 r <;> simp_all
  have he := avail_inv rfl (read_ok hw C.output)
  change Available true bank (inv (v C.output)) at he
  rw [out,inv_inv'] at he
  apply reduceToSix hr limited (v p) (v q) he (read_ok hw p) (read_ok hw q)
  intro r hh
  obtain ⟨a,b⟩ := taps (xc r) ((dualRows r).2.1.mpr hh)
  exact ⟨(val p r).trans (a.trans (dualRows r).2.2.1),(val q r).trans (b.trans (dualRows r).2.2.2)⟩

theorem negative_of_six_exclusion (excluded : ¬ CanSix) : ¬ (let graph : Nat := 258987200
let a : Nat := 0
let b : Nat := 4
let c : Nat := 1
∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (p q : Fin (10+C.size)),
  PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.output < 10+C.size ∧ C.size ≤ 15 ∧
  ∀ x : Fin 256,
    let bit := fun i : Nat => x.val.testBit i
    let inputs := (List.ofFn (fun i : Fin 8 => bit i.val)) ++ [false,true]
    let cover := ∀ i j : Fin 8, i < j → graph.testBit (j.val*(j.val-1)/2+i.val) = true →
      bit i.val = true ∨ bit j.val = true
    (C.eval inputs = true ↔ cover) ∧
      (cover → (C.wires inputs).getD p.val false = xor (bit a) (bit b) ∧
        (C.wires inputs).getD q.val false = xor (bit b) (bit c))) := by
  rintro ⟨C,p,q,fan,_,_,sz,h⟩
  exact excluded (toCanSix C fan p.val q.val sz (fun x => (h x).1) (fun x => (h x).2))

end PEqualNP.Outside.L_meta_42696.MarkedPinning
