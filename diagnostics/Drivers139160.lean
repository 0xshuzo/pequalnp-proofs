import PEqualNP.Defs
namespace PEqualNP.MarkedInversionRank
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

end PEqualNP.MarkedInversionRank

namespace PEqualNP.MetaComplexity.Helpers.PermInputs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-- The renaming of wires: input wire `w < n` goes to `π w`, gate wire `w ≥ n` to
`w - n + m`. -/
def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

/-- A gate with its wires renamed. -/
def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

/-- A circuit with its wires renamed. -/
def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

/-- One gate evaluated on a wire list. -/
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

/-- The invariant: the wire lists match along the renaming. -/
def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw]
    simp
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

end PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.L_meta_139160Aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers.PermInputs

def embed (i : Fin 6) : Fin 8 := ⟨i.val, by omega⟩

theorem initPad (x : Fin 6 → Bool) :
    Rel 6 8 embed (List.ofFn x) (List.ofFn x ++ [false, true]) := by
  refine ⟨by simp, by simp, ?_⟩
  intro w
  by_cases hw : w < 6
  · simp only [wmap, dif_pos hw, embed]
    exact List.getD_append _ _ _ _ (by simpa using hw)
  · have he : 8 ≤ w - 6 + 8 := by omega
    simp only [wmap, dif_neg hw]
    rw [List.getD_eq_default _ _ (by simpa using he),
        List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt hw)]

theorem padCount (C : Circuit) :
    PEqualNP.NotBracket.notCount (relabel 6 8 embed C) = PEqualNP.NotBracket.notCount C := by
  letI : DecidableEq GateOp := PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq
  have aux (gs : List Gate) :
      (((gs.map (relGate 6 8 embed)).filter (fun (g : Gate) => decide (g.op = GateOp.not))).length) =
      (gs.filter (fun (g : Gate) => decide (g.op = GateOp.not))).length := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      by_cases h : g.op = GateOp.not <;> simp [List.filter_cons, relGate, h] at ih ⊢ <;> exact ih
  exact aux C.gates

def board (m : Nat) (i : Fin 6) : Bool := m.testBit i.val

end PEqualNP.Outside.L_meta_139160Aux

open PEqualNP.Outside.L_meta_139160Aux

theorem PEqualNP.Outside.L_meta_139160Aux : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (17872602316788479253 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C) := by
  intro C fan computes
  let D := PEqualNP.MetaComplexity.Helpers.PermInputs.relabel 6 8 embed C
  have fD : PEqualNP.MetaComplexity.FanInTwo D := by
    intro g hg
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hg
    exact ⟨(fan u hu).1, by simpa [PEqualNP.MetaComplexity.Helpers.PermInputs.relGate] using (fan u hu).2⟩
  have sim (x : Fin 6 → Bool) :
      (D.wires (List.ofFn x ++ [false,true])).getD D.output false = C.eval (List.ofFn x) :=
    (PEqualNP.MetaComplexity.Helpers.PermInputs.rel_fold 6 8 embed C.gates _ _ (initPad x)).2.2 C.output
  obtain ⟨rank, mono, bound, stable⟩ := PEqualNP.MarkedInversionRank.circuit_rank (n := 6) D fD
  have drop (a b : Fin 6 → Bool) (ab : a ≤ b)
      (yes : C.eval (List.ofFn a) = true) (no : C.eval (List.ofFn b) = false) :
      rank a < rank b := by
    apply lt_of_le_of_ne (mono ab)
    intro eq
    have hy := stable a b ab eq D.output ((sim a).trans yes)
    exact Bool.noConfusion (no.symm.trans ((sim b).symm.trans hy))
  have e11 : C.eval (List.ofFn (board 0)) = true := (computes _).trans (by decide +kernel)
  have e27 : C.eval (List.ofFn (board 1)) = false := (computes _).trans (by decide +kernel)
  have e59 : C.eval (List.ofFn (board 43)) = true := (computes _).trans (by decide +kernel)
  have e63 : C.eval (List.ofFn (board 47)) = false := (computes _).trans (by decide +kernel)
  have ab := drop (board 0) (board 1) (by intro i; fin_cases i <;> decide) e11 e27
  have bc : rank (board 1) ≤ rank (board 43) := mono (by intro i; fin_cases i <;> decide)
  have cd := drop (board 43) (board 47) (by intro i; fin_cases i <;> decide) e59 e63
  have upper := bound (board 47)
  have cnt : PEqualNP.NotBracket.notCount D = PEqualNP.NotBracket.notCount C := padCount C
  rw [cnt] at upper
  by_contra! small
  have casesN : PEqualNP.NotBracket.notCount C = 0 ∨ PEqualNP.NotBracket.notCount C = 1 := by omega
  rcases casesN with eq | eq <;> rw [eq] at upper <;> norm_num at upper <;> omega

namespace PEqualNP.Outside.Budget139160
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def control : Circuit := ⟨[⟨.and,[1,2]⟩,⟨.not,[6]⟩,⟨.and,[2,3]⟩,⟨.and,[4,5]⟩,⟨.and,[8,9]⟩,⟨.and,[0,1]⟩,⟨.and,[11,5]⟩,⟨.or,[0,4]⟩,⟨.not,[13]⟩,⟨.or,[8,12]⟩,⟨.or,[15,14]⟩,⟨.and,[7,16]⟩,⟨.or,[17,10]⟩],18⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem upper : HasCircuitSize 6 (fun x : Fin 6 → Bool => (17872602316788479253 : ℕ).testBit (tableIndex x)) 13 := by
 refine ⟨control,?_,by decide,?_⟩
 · intro g hg
   simp only [control,List.mem_cons,List.not_mem_nil,or_false] at hg
   rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals first | exact ⟨Or.inl rfl,by decide⟩ | exact ⟨Or.inr (Or.inl rfl),by decide⟩ | exact ⟨Or.inr (Or.inr rfl),by decide⟩
 · exact (by decide +kernel : ∀ x : Fin 6 → Bool,control.eval (List.ofFn x) = (17872602316788479253 : ℕ).testBit (tableIndex x))
end PEqualNP.Outside.Budget139160
namespace PEqualNP.MarkedInversionRank
open PEqualNP.CircuitLowerBounds
def driverBits (C : Circuit) (x : Fin 6 → Bool) : List Bool := code C.gates (List.ofFn x)

private theorem rawOrdered {x y : Fin 6 → Bool} (h : x ≤ y) : ordered (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp,?_⟩
  intro i hi
  by_cases v : i < 6
  · have e : x ⟨i,v⟩ = true := by simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,v] using hi
    have hxy := h ⟨i,v⟩
    rw [e] at hxy
    have ey : y ⟨i,v⟩ = true := le_antisymm (by cases y ⟨i,v⟩ <;> decide) hxy
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,v] using ey
  · have gg : (List.ofFn x).length ≤ i := by simpa using Nat.le_of_not_gt v
    rw [List.getD_eq_default _ _ gg] at hi
    contradiction

private theorem twoBit (b : List Bool) (len : b.length=2) (j : Fin 2) :
   b.getD j.val false = !(driverNumber b).testBit (1-j.val) := by
  obtain ⟨a,c,rfl⟩ : ∃ a c : Bool, b=[a,c] := by
    cases b with
    | nil => simp at len
    | cons a t =>
      cases t with
      | nil => simp at len
      | cons c rest =>
        have hr : rest=[] := by simpa using len
        exact ⟨a,c,by rw [hr]⟩
  fin_cases j <;> cases a <;> cases c <;> decide

theorem twoDriverChanges (C : Circuit) (fan : PEqualNP.MetaComplexity.FanInTwo C)
    (cnt : PEqualNP.NotBracket.notCount C=2) {a b c d : Fin 6 → Bool}
    (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (ha : C.eval (List.ofFn a)=true) (hb : C.eval (List.ofFn b)=false)
    (hc : C.eval (List.ofFn c)=true) (hd : C.eval (List.ofFn d)=false)
    (j : Fin 2) : ¬ ((driverBits C a).getD j false = (driverBits C b).getD j false ∧
      (driverBits C b).getD j false = (driverBits C d).getD j false) := by
  have ops (g : Gate) (mem : g∈C.gates) := (fan g mem).1
  have sz : (C.gates.filter mark).length = PEqualNP.NotBracket.notCount C := by
    unfold PEqualNP.NotBracket.notCount
    congr 1
    apply List.filter_congr
    intro g _
    cases eq : g.op <;> simp [mark,eq]
  have len (x) : (driverBits C x).length=2 := (code_len _ _).trans (sz.trans cnt)
  let rank (x) := driverNumber (driverBits C x)
  have bound (x) : rank x < 4 := by
    have hh := driver_bound (driverBits C x)
    simpa only [len] using hh
  have mono {x y : Fin 6 → Bool} (xy : x≤y) : rank x ≤ rank y := driver_mono _ ops (rawOrdered xy)
  have drops {x y : Fin 6 → Bool} (xy : x≤y) (hx : C.eval (List.ofFn x)=true)
      (hy : C.eval (List.ofFn y)=false) : rank x < rank y := by
    apply lt_of_le_of_ne (mono xy)
    intro eq
    have g := driver_injective (a:=driverBits C x) (b:=driverBits C y) ((len x).trans (len y).symm) eq
    have h := (output_order ops (rawOrdered xy) g).2 C.output hx
    change C.eval (List.ofFn y) = true at h
    exact Bool.noConfusion (hy.symm.trans h)
  have decide3 : ∀ x y z : Fin 4, x < y → y < z → ∀ q : Fin 2,
    ¬ (x.val.testBit (1-q.val) = y.val.testBit (1-q.val) ∧ y.val.testBit (1-q.val) = z.val.testBit (1-q.val)) := by decide +kernel
  intro h
  rw [twoBit _ (len a), twoBit _ (len b), twoBit _ (len d)] at h
  apply decide3 ⟨rank a,bound a⟩ ⟨rank b,bound b⟩ ⟨rank d,bound d⟩ (drops ab ha hb)
      (lt_of_le_of_lt (mono bc) (drops cd hc hd)) j
  simpa only [Bool.not_inj] using h
end PEqualNP.MarkedInversionRank
