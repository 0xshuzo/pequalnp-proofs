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

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by simp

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
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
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

namespace PEqualNP.Outside.L_lib_17251Aux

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

end PEqualNP.Outside.L_lib_17251Aux

open PEqualNP.Outside.L_lib_17251Aux

theorem PEqualNP.Outside.L_lib_17251Aux : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (18071532204307050591 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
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
  have e27 : C.eval (List.ofFn (board 48)) = false := (computes _).trans (by decide +kernel)
  have e59 : C.eval (List.ofFn (board 49)) = true := (computes _).trans (by decide +kernel)
  have e63 : C.eval (List.ofFn (board 53)) = false := (computes _).trans (by decide +kernel)
  have ab := drop (board 0) (board 48) (by intro i; fin_cases i <;> decide) e11 e27
  have bc : rank (board 48) ≤ rank (board 49) := mono (by intro i; fin_cases i <;> decide)
  have cd := drop (board 49) (board 53) (by intro i; fin_cases i <;> decide) e59 e63
  have upper := bound (board 53)
  have cnt : PEqualNP.NotBracket.notCount D = PEqualNP.NotBracket.notCount C := padCount C
  rw [cnt] at upper
  by_contra! small
  have casesN : PEqualNP.NotBracket.notCount C = 0 ∨ PEqualNP.NotBracket.notCount C = 1 := by omega
  rcases casesN with eq | eq <;> rw [eq] at upper <;> norm_num at upper <;> omega

namespace PEqualNP.Outside.Budget17251
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def control : Circuit := ⟨[⟨.and,[0,2]⟩,⟨.not,[6]⟩,⟨.and,[0,5]⟩,⟨.or,[4,3]⟩,⟨.or,[5,9]⟩,⟨.not,[10]⟩,⟨.or,[8,11]⟩,⟨.and,[7,12]⟩,⟨.or,[3,1]⟩,⟨.and,[10,14]⟩,⟨.and,[2,15]⟩,⟨.or,[13,16]⟩],17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 250000 in
theorem upper : HasCircuitSize 6 (fun x : Fin 6 → Bool => (18071532204307050591 : ℕ).testBit (tableIndex x)) 12 := by
 refine ⟨control,?_,by decide,?_⟩
 · intro g hg
   simp only [control,List.mem_cons,List.not_mem_nil,or_false] at hg
   rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals first | exact ⟨Or.inl rfl,by decide⟩ | exact ⟨Or.inr (Or.inl rfl),by decide⟩ | exact ⟨Or.inr (Or.inr rfl),by decide⟩
 · exact (by decide +kernel : ∀ x : Fin 6 → Bool,control.eval (List.ofFn x) = (18071532204307050591 : ℕ).testBit (tableIndex x))
end PEqualNP.Outside.Budget17251

namespace PEqualNP.Outside.Signed17251
open PEqualNP.CircuitLowerBounds
def natLimbs (xs : List Nat) : Nat := xs.foldl (fun a n => (a <<< 80) + n) 0
def bitLimbs {n : Nat} (xs : List Nat) : BitVec n := BitVec.ofNat n (natLimbs xs)
abbrev Sig := BitVec 512
def zero : Sig := 0
def one : Sig := BitVec.allOnes 512
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩ 
  all_goals simp_all [flipOp,allowed]

def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)

private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega

def bit (i : Fin 512) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩

def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]

def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero

def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w

def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)

private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]

private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]

private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)

def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b

private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩

theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]

def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)

-- Remove a last computed signal from a backward derivation. A gate whose value
-- is already available, or is unused by the suffix, needs no entry in the plan.
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega

private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl

private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _

private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]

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

def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs

def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))

theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]

theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]

theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩

theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,if_pos h,if_pos (this.mpr h)]
  · simp only [cost,if_neg h,if_neg (fun x => h (this.mp x))]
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

theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy

theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]

theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega

def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)

theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]

theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih

theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega


abbrev Row := Fin 512
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)

theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]

theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩

theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r

theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _

theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl

theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl

theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]

theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]

theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simpa [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all [er]
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)


theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]

theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl

theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)

theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩

def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs

theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩

theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))

def inputs : List Sig := [bitLimbs [0xaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa],bitLimbs [0xcccccccc,0xcccccccccccccccccccc,0xcccccccccccccccccccc,0xcccccccccccccccccccc,0xcccccccccccccccccccc,0xcccccccccccccccccccc,0xcccccccccccccccccccc],bitLimbs [0xf0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0],bitLimbs [0xff00ff00,0xff00ff00ff00ff00ff00,0xff00ff00ff00ff00ff00,0xff00ff00ff00ff00ff00,0xff00ff00ff00ff00ff00,0xff00ff00ff00ff00ff00,0xff00ff00ff00ff00ff00],bitLimbs [0xffff0000,0xffff0000ffff0000ffff,0xffff0000ffff0000,0xffff0000ffff0000ffff,0xffff0000ffff0000,0xffff0000ffff0000ffff,0xffff0000ffff0000],bitLimbs [0xffffffff,0xffffffff0000,0xffffffff00000000,0xffffffff00000000ffff,0xffff00000000ffffffff,0xffffffff0000,0xffffffff00000000]]
def physGraph : Sig := bitLimbs [0xfacafaca,0xf0c0f05ffacafacaf0c0,0xf05ffacafacaf0c0f05f,0xfacafacaf0c0f05ffaca,0xfacaf0c0f05ffacafaca,0xf0c0f05ffacafacaf0c0,0xf05ffacafacaf0c0f05f]
def graph : Sig := bitLimbs [0x5350535,0xf3f0fa0053505350f3f,0xfa0053505350f3f0fa0,0x53505350f3f0fa00535,0x5350f3f0fa005350535,0xf3f0fa0053505350f3f,0xfa0053505350f3f0fa0]
theorem normRaw : nrm true physGraph = graph := by decide +kernel
theorem graph_proper : proper graph := by unfold proper; decide +kernel
def target (x : Fin 6 → Bool) : Bool := (18071532204307050591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def instanceInputs : List Sig := inputs
def sampleInstance (r : Row) (i : Fin 6) : Bool := bit r (instanceInputs.getD i.val zero)
theorem instanceList : List.ofFn (fun i : Fin 6 => instanceInputs.getD i.val zero) = instanceInputs := rfl
theorem instanceSampled (r : Row) : List.ofFn (sampleInstance r) = instanceInputs.map (bit r) := by
  rw [←instanceList,List.map_ofFn]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem instanceTable : ∀ r : Row, bit r physGraph = target (sampleInstance r) := by decide +kernel

theorem instanceEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates instanceInputs).getD i zero) =
      (C.wires (List.ofFn (sampleInstance r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),instanceSampled]
  rfl

def lowRow (i : Fin 6) : Row := Fin.ofNat 512 (([4, 20, 1, 0, 0, 0] : List Nat).getD i.val 0)
def highRow (i : Fin 6) : Row := Fin.ofNat 512 ((1 <<< i.val) ||| (([4, 20, 1, 0, 0, 0] : List Nat).getD i.val 0))

set_option maxHeartbeats 1000000 in
theorem allInstanceRequired :
    (∀ i : Fin 6, bit (lowRow i) graph ≠ bit (highRow i) graph) ∧
    (∀ i j : Fin 6, i ≠ j →
      bit (lowRow i) (instanceInputs.getD j.val zero) =
      bit (highRow i) (instanceInputs.getD j.val zero)) := by decide +kernel


theorem physicalPrice (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x)=target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k instanceInputs.toFinset := by
  have goalEq : (execute C.gates instanceInputs).getD C.output zero = physGraph := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    exact (instanceEval C legal C.output r).trans ((computes (sampleInstance r)).trans (instanceTable r).symm)
  have out := get_rep (u:=true) (execute C.gates instanceInputs) C.output
  rw [goalEq] at out
  unfold Repr at out
  rw [normRaw] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u:=true) C.gates instanceInputs legal (by simp) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : instanceInputs.all plainWord = true := by decide +kernel
  rw [nrm_map ns] at sub
  have idx (a : Sig) (ha : a ∈ instanceInputs) : ∃ i : Fin 6, instanceInputs.getD i.val zero = a := by
    rw [←instanceList] at ha
    exact List.mem_ofFn.mp ha
  have eq : S = instanceInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨i,rfl⟩ := idx a (List.mem_toFinset.mp ha)
      apply raw_required run instanceInputs (instanceInputs.getD i.val zero) sub (lowRow i) (highRow i)
        (allInstanceRequired.1 i)
      intro v hv hn
      obtain ⟨j,rfl⟩ := idx v hv
      apply allInstanceRequired.2 i j
      rintro rfl
      exact hn rfl
  exact ⟨k,hk,eq ▸ run⟩


theorem nonNot_total (C : Circuit) :
    C.gates.countP (fun g => !isNot g) + PEqualNP.NotBracket.notCount C = C.size := by
  letI : DecidableEq GateOp := PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq
  change C.gates.countP (fun g => !isNot g) + (C.gates.filter (fun g : Gate => decide (g.op=GateOp.not))).length = C.gates.length
  induction C.gates with
  | nil => rfl
  | cons g gs ih => cases eq : g.op <;> simp [List.countP_cons,List.filter_cons,isNot,eq] at ih ⊢ <;> omega
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S

theorem noEleven (lower : Impossible true graph 9 instanceInputs.toFinset) :
    ¬ PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 := by
  rintro ⟨C,fan,h,ok⟩
  have inv := PEqualNP.Outside.L_lib_17251Aux C fan ok
  have total := nonNot_total C
  obtain ⟨k,le,live⟩ := physicalPrice C fan ok
  exact lower k (by omega) live
def packedRow (r : Row) : Row :=
  let q := r.val / 2 % 240
  let k := if r.val % 2 = 0 then ([0, 1, 2, 3, 4, 6, 12, 13, 14, 15, 33, 35, 38, 39, 41, 43, 44, 45, 46, 47] : List Nat).getD (q / 12) 0 else ([5, 7, 8, 9, 10, 11, 32, 34, 36, 37, 40, 42] : List Nat).getD (q % 12) 0
  Fin.ofNat 512 k
def axis0 : Sig := bitLimbs [0xdf08088a,0x5d5ddf08088a5d5ddf08,0x88a5d5ddf5d5ddf5d5d,0xdf08088a5d5ddf5d5ddf,0x5d5ddf08088a5d5ddf08,0x88a08088a08088a5d5d,0xdf08088a5d5ddf08088a]
def axis1 : Sig := bitLimbs [0x8808a08,0xd5df5dd5df5d808a0880,0x8a08d5df5d808a08d5df,0x5dd5df5dd5df5d808a08,0xd5df5dd5df5d808a0880,0x8a08d5df5d808a08d5df,0x5dd5df5d808a08808a08]
def axis2 : Sig := bitLimbs [0xa0a000a,0x5f555f5f555f5f555f5f,0x555f0a000a0a000a5f55,0x5f5f555f0a000a0a000a,0x5f555f5f555f5f555f5f,0x555f5f555f5f555f0a00,0xa0a000a0a000a0a000a]
def axis3 : Sig := bitLimbs [0xa0a00aa0,0xf55ff5f55ff5f55ff5f5,0x5ff5f55ff5f55ff5a00a,0xa0a00aa0a00aa0a00aa0,0xf55ff5f55ff5f55ff5f5,0x5ff5a00aa0a00aa0a00a,0xa0a00aa0a00aa0a00aa0]
def axis4 : Sig := bitLimbs [0xaaa000,0xfff555fff555fff555ff,0xf555fff555fff555fff5,0x55fff555fff555fff555,0xaaa000aaa000aaa000aa,0xa000aaa000aaa000aaa0,0xaaa000aaa000aaa000]
def packedTarget : Sig := bitLimbs [0xaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa]
def axes : List Sig := [axis0,axis1,axis2,axis3,axis4]
def packedRoots := (axes.map observe)
def priceFive : Prop := ∀ n pool, Reach true packedRoots n pool → Available true pool (observe packedTarget) → 9 ≤ n
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem subAt (i : Fin 6) (r : Row) :
   bit (packedRow r) (instanceInputs.getD i.val zero) =
     bit r (([axis0,axis1,axis2,axis3,zero,axis4] : List Sig).getD i.val zero) := by
   revert i r; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem subGoal (r : Row) : bit (packedRow r) graph = bit r packedTarget := by revert r; decide +kernel
theorem restrictGoal : restrictRows packedRow (observe graph) = observe packedTarget := funext subGoal
theorem restrictedRaw (i : Fin 6) :
  restrictRows packedRow (observe (instanceInputs.getD i.val zero)) =
    observe (([axis0,axis1,axis2,axis3,zero,axis4] : List Sig).getD i.val zero) := funext (subAt i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem noElevenFromFive (h : priceFive) : ¬ PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 := by
  apply noEleven
  intro k hk live
  have nodup : instanceInputs.Nodup := by decide +kernel
  have run := list_run live instanceInputs nodup rfl
  have nc : ¬Constant (observe packedTarget) := by
    rintro ⟨b,hb⟩
    have e : bit (0 : Row) packedTarget ≠ bit (1 : Row) packedTarget := by decide +kernel
    exact e ((congrFun hb 0).trans (congrFun hb 1).symm)
  let restricted := (instanceInputs.map observe).map (restrictRows packedRow)
  have form : restricted = [observe axis0, observe axis1, observe axis2, observe axis3, observe zero, observe axis4] := by
    change List.map (restrictRows packedRow) (instanceInputs.map observe) = _
    rw [←instanceList,List.map_ofFn,List.map_ofFn]
    exact congrArg List.ofFn (funext restrictedRaw)
  have cz : Constant (observe zero) := ⟨false,funext bit_zero⟩
  have supplyAxes (v : Sig) (hv : v∈axes) : Available true packedRoots (observe v) :=
    Or.inl (List.mem_map_of_mem hv)
  have supply' : supply true packedRoots restricted := by
    rw [form]
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    · exact supplyAxes axis0 (List.mem_cons.mpr (Or.inl rfl))
    · exact supplyAxes axis1 (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))
    · exact supplyAxes axis2 (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))
    · exact supplyAxes axis3 (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))))
    · exact Or.inr (Or.inl cz)
    · exact supplyAxes axis4 (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))))))
  have pg : ¬Constant (restrictRows packedRow (observe graph)) := by rw [restrictGoal]; exact nc
  have lower : ∀ q bs, Reach true packedRoots q bs → Available true bs (restrictRows packedRow (observe graph)) → 9 ≤ q := by
    rw [restrictGoal]; exact h
  have paid := projected_bound (u:=true) (p:=0) (roots:=packedRoots) (bank:=packedRoots) packedRow run pg Reach.start supply' (L:=9) lower
  have money : 1 ≤ mass restricted := by
    rw [form]; simp only [mass_cons]; have hh : cost (observe zero)=1 := by simp [cost,cz]
    omega
  change 9 + mass restricted ≤ 0 + k at paid
  omega

def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))

theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]

theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)

theorem keep_mem {v : List Sig} {w : Sig} (a : Sig) (k : Bool) :
    w ∈ kept k a v ↔ (w=a ∧ k=true) ∨ w∈v := by cases k <;> simp [kept]
theorem childTwo_swap {u} (v : List Sig) (nd : v.Nodup) (a b : Sig) (d : Nat) (hd : allowed u d) (ka kb : Bool) :
    (childTwo v a b d ka kb).toFinset = (childTwo v b a (flipOp d) kb ka).toFinset := by
  ext x
  simp only [childTwo,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,
    keep_mem,(nd.erase _).mem_erase_iff,nd.mem_erase_iff,bin_flip hd a b]
  tauto


def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p

def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v

theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)



def needed : Sig := neg packedTarget
def pairCol (w : Sig) := w ^^^ (w >>> 1)
def pairCover : List Sig → Sig
  | [] => 0
  | a::l => pairCol a ||| pairCover l

theorem pairCover_mem {w : Sig} {ws : List Sig} {i : Nat} (hw : w∈ws)
    (h : (pairCol w).getLsbD i=true) : (pairCover ws).getLsbD i=true := by
  induction ws with
  | nil => simp at hw
  | cons a l ih =>
    rcases List.mem_cons.mp hw with rfl | hm
    · simp [pairCover,h]
    · simp [pairCover,ih hm]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem pairNecessary {k ws} (run : Live true packedTarget k (List.toFinset ws)) :
    pairCover ws &&& needed = needed := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and]
  by_cases p : needed.getLsbD i = true
  · have geom : ∀ r : Row, bit r needed = true → r.val+1<512 ∧
        bit r packedTarget ≠ bit (Fin.ofNat 512 (r.val+1)) packedTarget := by decide +kernel
    obtain ⟨len,ne⟩ := geom ⟨i,hi⟩ p
    obtain ⟨w,hm,hw⟩ := live_row_difference run ne
    change w.getLsbD i ≠ w.getLsbD ((i+1)%512) at hw
    rw [Nat.mod_eq_of_lt len] at hw
    have hc : (pairCol w).getLsbD i = true := by
      cases h1 : w.getLsbD i <;> cases h2 : w.getLsbD (i+1) <;>
        simp_all [pairCol,BitVec.getLsbD_ushiftRight,Nat.add_comm 1 i]
    simp [p,pairCover_mem (List.mem_toFinset.mp hm) hc]
  · simp [Bool.eq_false_iff.mpr p]


def Bank (ok flat : Sig → Prop) (S : Finset Sig) := (∀ w∈S,ok w) ∧
  ∀ a∈S,∀ b∈S,¬flat a → ¬flat b → a=b
lemma push {ok flat : Sig → Prop} {S U : Finset Sig} {v : Sig}
    (init : Bank ok flat S) (sub : U⊆S) (good : ok v)
    (pay : ¬flat v → ∃ z∈S,z∉U ∧ ¬flat z) : Bank ok flat (insert v U) := by
  constructor
  · intro w hw
    rcases Finset.mem_insert.mp hw with rfl|h
    · exact good
    · exact init.1 _ (sub h)
  · intro a ha b hb na nb
    have no (x : Sig) (hx : x∈U) (nx : ¬flat x) (nv : ¬flat v) : False := by
      obtain ⟨z,hz,nzu,nfz⟩:=pay nv
      exact nzu ((init.2 _ (sub hx) _ hz nx nfz) ▸ hx)
    rcases Finset.mem_insert.mp ha with rfl|a' <;> rcases Finset.mem_insert.mp hb with rfl|b'
    · rfl
    · exact (no b b' nb na).elim
    · exact (no a a' na nb).elim
    · exact init.2 _ (sub a') _ (sub b') na nb


theorem carrier {T : Sig} (ok flat : Sig → Prop)
    (binOK : ∀ d a b,allowed true d → ok a → ok b → (flat a ∨ flat b) → ok (bin d a b))
    (binFlat : ∀ d a b,allowed true d → flat a → flat b → flat (bin d a b))
    {k S} (hl : Live true T k S) (tight : k+1 ≤ S.card) (h : Bank ok flat S) : ok T := by
  classical
  induction hl using Live.ind with
  | stop hp => exact h.1 _ (by simp)
  | @binary k U a b d hd ha hb hab fresh tail ih =>
    have hfr : bin d a b ∉ U := fun hz => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz))
    have sz := live_size tail
    rw [Finset.card_insert_of_notMem hfr] at sz
    have ca := Finset.card_insert_le a (insert b U)
    have cb := Finset.card_insert_le b U
    have na : a∉U := by
      intro hu
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hu)] at tight
      omega
    have nb : b∉U := by
      intro hu
      rw [Finset.insert_eq_of_mem hu] at tight ca
      omega
    have am : a∈insert a (insert b U) := by simp
    have bm : b∈insert a (insert b U) := by simp
    have one : flat a ∨ flat b := by
      by_contra! no
      exact hab (h.2 a am b bm no.1 no.2)
    apply ih (by rw [Finset.card_insert_of_notMem hfr]; omega)
    apply push h (fun _ x => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem x))
      (binOK _ _ _ hd (h.1 _ am) (h.1 _ bm) one)
    intro nf
    by_cases fa : flat a
    · exact ⟨b,bm,nb,fun fb => nf (binFlat _ _ _ hd fa fb)⟩
    · exact ⟨a,am,na,fa⟩


structure Four where
  p : Bool
  n : Bool
  r : Bool
  s : Bool
deriving DecidableEq,Fintype
def Flat (v : Four) : Prop := v.p=v.n ∧ v.r=v.s
def Good (v : Four) : Prop := (v.p≤v.n ∧ v.r≤v.s) ∨ (v.n≤v.p ∧ v.s≤v.r)

def bfun (d : Nat) (x y : Bool) : Bool :=
  if d=0 then x && y else if d=1 then x || y else if d=2 then x && !y else !x && y
def joined (d : Nat) (v w : Four) : Four := ⟨bfun d v.p w.p,bfun d v.n w.n,bfun d v.r w.r,bfun d v.s w.s⟩
def view (p n r s : Nat) (w : Sig) : Four := ⟨w.getLsbD p,w.getLsbD n,w.getLsbD r,w.getLsbD s⟩
set_option maxHeartbeats 0 in
private theorem choices : ∀ d : Fin 4, ∀ v w : Four,
    (Good v → Good w → (Flat v ∨ Flat w) → Good (joined d.val v w)) ∧
    (Flat v → Flat w → Flat (joined d.val v w)) := by
  intro d v w
  rcases v with ⟨a,b,c,e⟩
  rcases w with ⟨p,q,r,s⟩
  revert d a b c e p q r s
  unfold Good Flat
  decide +kernel
private theorem viewBin (p n r s : Row) (d : Nat) (a b : Sig) :
    view p n r s (bin d a b) = joined d (view p n r s a) (view p n r s b) := by
  change Four.mk (bit p (bin d a b)) (bit n (bin d a b)) (bit r (bin d a b)) (bit s (bin d a b)) = _
  simp only [bit_bin] <;> rfl

def mixed (ws : List Sig) (a : Sig) : Bool :=
  let v := needed &&& ~~~(pairCover (ws.erase a))
  ((v &&& a) != zero) && ((v &&& (a >>> 1)) != zero)
theorem hasBit {w : Sig} (ne : w ≠ zero) : ∃ i : Row,bit i w = true := by
  by_contra! hn
  apply ne
  apply bit_ext
  intro i
  have eq : bit i w=false := by simpa using hn i
  exact eq.trans (bit_zero i).symm

set_option maxHeartbeats 250000 in
set_option maxRecDepth 8192 in
theorem notMixed {k ws} (run : Live true packedTarget k (List.toFinset ws))
    (nd : ws.Nodup) (tight : k+1 ≤ ws.length) {a : Sig} (am : a∈ws) : mixed ws a = false := by
  apply Bool.eq_false_iff.mpr
  intro hm
  let v := needed &&& ~~~(pairCover (ws.erase a))
  change ((v &&& a != zero) && (v &&& (a >>> 1) != zero)) = true at hm
  obtain ⟨i,hi⟩ := hasBit (bne_iff_ne.mp (Bool.and_eq_true_iff.mp hm).1)
  obtain ⟨j,hj⟩ := hasBit (bne_iff_ne.mp (Bool.and_eq_true_iff.mp hm).2)
  have cut {q : Row} (hq : bit q v=true) :
      q.val+1<512 ∧ bit q packedTarget=false ∧ bit (Fin.ofNat 512 (q.val+1)) packedTarget=true ∧
      ∀ w∈ws.erase a, bit q w=bit (Fin.ofNat 512 (q.val+1)) w := by
    have hx : bit q needed=true ∧ (pairCover (ws.erase a)).getLsbD q.val=false := by
      simpa [bit,v,BitVec.getLsbD_not,q.isLt] using hq
    have geom : ∀ r : Row, bit r needed=true → r.val+1<512 ∧ bit r packedTarget=false ∧ bit (Fin.ofNat 512 (r.val+1)) packedTarget=true := by decide +kernel
    obtain ⟨len,lo,up⟩ := geom q hx.1
    refine ⟨len,lo,up,?_⟩
    intro w hw
    by_contra dif
    change w.getLsbD q.val ≠ w.getLsbD ((q.val+1)%512) at dif
    rw [Nat.mod_eq_of_lt len] at dif
    have col : (pairCol w).getLsbD q.val=true := by
      cases h1 : w.getLsbD q.val <;> cases h2 : w.getLsbD (q.val+1) <;>
        simp [pairCol,BitVec.getLsbD_ushiftRight,Nat.add_comm 1 q.val,h1,h2] at dif ⊢ <;> exact dif
    exact Bool.noConfusion (hx.2.symm.trans (pairCover_mem hw col))
  have splitI : bit i v=true ∧ bit i a=true := by simpa [bit] using hi
  have splitJ : bit j v=true ∧ a.getLsbD (j.val+1)=true := by
    simpa [bit,BitVec.getLsbD_ushiftRight,Nat.add_comm 1 j.val] using hj
  obtain ⟨li,ni,pi,ci⟩ := cut splitI.1
  obtain ⟨lj,nj,pj,cj⟩ := cut splitJ.1
  let u : Row := Fin.ofNat 512 (i.val+1)
  let t : Row := Fin.ofNat 512 (j.val+1)
  change bit u packedTarget=true at pi
  change bit t packedTarget=true at pj
  have ca (q z : Row) (negrow : bit q packedTarget=false) (posrow : bit z packedTarget=true)
      (fixed : ∀ w∈ws.erase a,bit q w=bit z w) : bit q a≠bit z a := by
    obtain ⟨w,hw,hd⟩ := live_row_difference run (show bit q packedTarget≠bit z packedTarget by simp [negrow,posrow])
    by_cases he : w=a
    · exact he ▸ hd
    · exact False.elim (hd (fixed _ ((List.mem_erase_of_ne he).mpr (List.mem_toFinset.mp hw))))
  have ai : bit i a = true := splitI.2
  have at' : bit t a = true := by simpa [bit,t,Fin.ofNat,Nat.mod_eq_of_lt lj] using splitJ.2
  have au : bit u a = false := by
    have ne := ca i u ni pi ci
    rw [ai] at ne
    exact Bool.eq_false_iff.mpr (fun eq => ne eq.symm)
  have aj : bit j a = false := by
    have ne := ca j t nj pj cj
    rw [at'] at ne
    exact Bool.eq_false_iff.mpr ne
  let f := view i u t j
  have flat (w : Sig) (hw : w∈ws) (ne : w≠a) : Flat (f w) := by
    have mem := (List.mem_erase_of_ne ne).mpr hw
    exact ⟨ci w mem,(cj w mem).symm⟩
  have bank : Bank (fun w => Good (f w)) (fun w => Flat (f w)) ws.toFinset := by
    refine ⟨?_,?_⟩
    · intro w hw
      by_cases eq : w=a
      · subst w
        change Good ⟨bit i a,bit u a,bit t a,bit j a⟩
        rw [ai,au,at',aj]; unfold Good; decide
      · obtain ⟨l,r⟩ := flat _ (List.mem_toFinset.mp hw) eq
        exact Or.inl ⟨le_of_eq l,le_of_eq r⟩
    · intro w hw z hz nw nz
      by_contra ne
      by_cases wa : w=a
      · exact nz (flat z (List.mem_toFinset.mp hz) (fun za => ne (wa.trans za.symm)))
      · exact nw (flat w (List.mem_toFinset.mp hw) wa)
  have sc : k+1≤ws.toFinset.card := by rwa [List.toFinset_card_of_nodup nd]
  have out := carrier (fun w => Good (f w)) (fun w => Flat (f w))
    (fun d x y hd => by
      have bound : d<4 := by rcases hd with h|⟨_,h⟩ <;> omega
      change Good (f x) → Good (f y) → _ → Good (view i u t j (bin d x y))
      rw [viewBin]; exact (choices ⟨d,bound⟩ _ _).1)
    (fun d x y hd => by
      have bound : d<4 := by rcases hd with h|⟨_,h⟩ <;> omega
      change Flat (f x) → Flat (f y) → Flat (view i u t j (bin d x y))
      rw [viewBin]; exact (choices ⟨d,bound⟩ _ _).2) run sc bank
  change Good ⟨bit i packedTarget,bit u packedTarget,bit t packedTarget,bit j packedTarget⟩ at out
  rw [ni,pi,pj,nj] at out
  exact (by unfold Good; decide : ¬Good ⟨false,true,true,false⟩) out


def stepOK (next : List Sig → Bool) (cap : Nat) (ws : List Sig) : Bool :=
  decide (packedTarget ∉ ws) && ws.all fun a => ws.all fun b =>
      if a < b then [0,1,2,3].all fun d =>
        let z := bin d a b
        if z=zero ∨ z=one ∨ z ∈ ws then true else
          [false,true].all fun ka => [false,true].all fun kb =>
            let c := childTwo ws a b d ka kb
            if c.length>cap+1 || pairCover c &&& needed != needed || (c.length==cap+1 && c.any (mixed c)) then true else next c
      else true

set_option maxHeartbeats 250000 in
set_option maxRecDepth 8192 in
theorem stepOK_sound (cap) (ws : List Sig) (nd : ws.Nodup) (next : List Sig → Bool)
    (ih : ∀ c : List Sig,c.Nodup → next c=true → Impossible true packedTarget cap c.toFinset)
    (ok : stepOK next cap ws=true) : Impossible true packedTarget (cap+1) ws.toFinset := by
  simp only [stepOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  apply enum_step nd ok.1
  intro a ha b hb d hd ka kb ne fresh pro small
  have forward (a b : Sig) (ha : a∈ws) (hb : b∈ws) (ab : a<b)
     (d : Nat) (hd : allowed true d) (ka kb : Bool) (fr : bin d a b∉ws)
     (pr : proper (bin d a b)) (sm : (childTwo ws a b d ka kb).length ≤ cap+1) :
     Impossible true packedTarget cap (childTwo ws a b d ka kb).toFinset := by
    have hh := ok.2 a ha b hb
    rw [if_pos ab] at hh
    have mem : d ∈ [0,1,2,3] := by
      have := allowed_four hd
      rcases this with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp
    have dc := List.all_eq_true.mp hh d mem
    have elim : ¬ (bin d a b = zero ∨ bin d a b = one ∨ bin d a b ∈ ws) := by
      rcases pr with ⟨p,q⟩; tauto
    simp only [if_neg elim,List.all_eq_true] at dc
    have ko (b : Bool) : b∈[false,true] := by cases b <;> simp
    have done := dc ka (ko ka) kb (ko kb)
    let c := childTwo ws a b d ka kb
    have ndc : c.Nodup := by
      have ne : a≠b := by
        rintro rfl
        exact (Nat.lt_irrefl a.toNat) ab
      have ar : a ∉ (ws.erase a).erase b := fun h => nd.not_mem_erase (List.mem_of_mem_erase h)
      have br : b ∉ (ws.erase a).erase b := (nd.erase a).not_mem_erase
      have ax : a ∉ kept kb b ((ws.erase a).erase b) := by cases kb <;> simp [kept,ne,ar]
      apply List.nodup_cons.mpr
      refine ⟨?_,kept_nd ka a _ (kept_nd kb b _ ((nd.erase a).erase b) br) ax⟩
      intro hz
      rw [keep_mem,keep_mem] at hz
      rcases hz with ⟨eq,_⟩ | ⟨eq,_⟩ | hm
      · exact fr ((congrArg (fun w : Sig => w ∈ ws) eq).mpr ha)
      · exact fr ((congrArg (fun w : Sig => w ∈ ws) eq).mpr hb)
      · exact fr (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
    intro k hk live
    have cov := pairNecessary live
    have clean : (c.length==cap+1 && c.any (mixed c))=false := by
      by_cases eq : c.length=cap+1
      · have anyNo : c.any (mixed c)=false := by
          apply Bool.eq_false_iff.mpr
          intro any
          obtain ⟨v,hv,mix⟩ := List.any_eq_true.mp any
          have count : k+1 ≤ c.length := by rw [eq]; exact Nat.succ_le_succ hk
          have complete : Live true packedTarget k c.toFinset := live
          exact Bool.noConfusion ((notMixed (ws:=c) complete ndc count hv).symm.trans mix)
        simp [anyNo]
      · simp [eq]
    change (if decide (c.length > cap+1) || (pairCover c &&& needed != needed) || (c.length==cap+1 && c.any (mixed c)) then true else next c) = true at done
    have work : next c=true := by
      have len : ¬c.length>cap+1 := Nat.not_lt.mpr sm
      have sep : pairCover c &&& needed=needed := cov
      simpa [len,sep,clean] using done
    exact ih c ndc work k hk live
  by_cases ab : a<b
  · simpa using forward a b ha hb ab d hd ka kb fresh pro small
  · have ba : b<a := by
      change b.toNat < a.toNat
      change ¬a.toNat < b.toNat at ab
      have diff : a.toNat ≠ b.toNat := fun e => ne (BitVec.eq_of_toNat_eq e)
      omega
    have eq := childTwo_swap ws nd a b d hd ka kb
    have bb := bin_flip hd a b
    have eqLen : (childTwo ws b a (flipOp d) kb ka).length = (childTwo ws a b d ka kb).length := by
      have em : ((ws.erase a).erase b).length = ((ws.erase b).erase a).length := by
        simp [List.length_erase_of_mem ha,List.length_erase_of_mem hb,
          List.length_erase_of_mem ((List.mem_erase_of_ne ne.symm).mpr hb),
          List.length_erase_of_mem ((List.mem_erase_of_ne ne).mpr ha)]
      cases ka <;> cases kb <;> simp [childTwo,kept,em]
    rw [eq]
    simpa using forward b a hb ha ba (flipOp d) (flip_flip hd).1 kb ka (bb ▸ fresh) (bb ▸ pro) (eqLen ▸ small)



set_option maxHeartbeats 250000 in
set_option maxRecDepth 8192 in
theorem fiveEssential : ∀ a ∈ axes, Essential packedTarget axes a := by
  intro a ha
  change a∈[axis0,axis1,axis2,axis3,axis4] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · refine ⟨1,96,by decide +kernel,?_⟩
    intro w hw ne
    change w∈[axis0,axis1,axis2,axis3,axis4] at hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact False.elim (ne rfl)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · refine ⟨17,288,by decide +kernel,?_⟩
    intro w hw ne
    change w∈[axis0,axis1,axis2,axis3,axis4] at hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · exact False.elim (ne rfl)
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · refine ⟨1,24,by decide +kernel,?_⟩
    intro w hw ne
    change w∈[axis0,axis1,axis2,axis3,axis4] at hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact False.elim (ne rfl)
    · decide +kernel
    · decide +kernel
  · refine ⟨0,5,by decide +kernel,?_⟩
    intro w hw ne
    change w∈[axis0,axis1,axis2,axis3,axis4] at hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact False.elim (ne rfl)
    · decide +kernel
  · refine ⟨0,13,by decide +kernel,?_⟩
    intro w hw ne
    change w∈[axis0,axis1,axis2,axis3,axis4] at hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact False.elim (ne rfl)


abbrev Node := Nat × List Nat
def unpack : Nat → Nat → List Sig
  | 0,_ => axes
  | n+1,p =>
    let ws := unpack n (p/1024)
    let w := p%1024
    childTwo ws (ws.getD (w%8) zero) (ws.getD (w/8%8) zero) (w/64%4) (w.testBit 8) (w.testBit 9)
def same (v w : List Sig) : Bool := (v.all fun x => decide (x∈w)) && (w.all fun x => decide (x∈v))
theorem same_eq {v w : List Sig} (yes : same v w=true) : v.toFinset=w.toFinset := by
  simp only [same,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at yes
  ext a
  simpa only [List.mem_toFinset] using (Iff.intro (yes.1 a) (yes.2 a))

def block4x0 : List Node := [(894700634208,[]),(963926574176,[]),(568756408416,[]),(568638843096,[]),(568638842976,[]),(568638836816,[]),(568639041760,[]),(568282521817,[]),(568282521697,[]),(568282529881,[]),(568282407009,[]),(568282538081,[]),(568416814296,[]),(569037163616,[]),(843295245408,[]),(774440951897,[]),(774575244376,[]),(645590814809,[]),(645591811266,[]),(645667685592,[]),(645667587104,[]),(645667652824,[]),(827122025568,[]),(827189134432,[]),(895504093280,[]),(895705550944,[]),(964866113632,[]),(1033010155616,[]),(1033077264480,[]),(852643573856,[]),(852777791584,[]),(852660355160,[])]
def block4x1 : List Node := [(852794572888,[]),(852794703960,[]),(965366778960,[]),(965433647184,[]),(1034354197584,[]),(288584990817,[]),(288585121889,[]),(288593379425,[]),(288593510497,[]),(288593519681,[]),(288526444632,[]),(287864340484,[]),(287864340676,[]),(287864406147,[]),(287864471683,[]),(287864456280,[]),(287864456408,[]),(287864284256,[]),(287864284384,[]),(287864349728,[]),(287864349856,[]),(287864415448,[]),(287864261848,[]),(287864261728,[]),(287864261856,[]),(288728784963,[]),(846469301448,[]),(846469301344,[]),(846469432520,[]),(846603519072,[])]
def block5x0 : List Node := [(806821960,[]),(806969346,[]),(806969538,[]),(807035088,[]),(807100426,[]),(806912208,[]),(806977602,[]),(806977674,[]),(807108738,[]),(806962370,[]),(806700226,[]),(806622304,[]),(806622432,[]),(806622312,[]),(806622440,[]),(806687746,[]),(806687938,[]),(806753297,[]),(806819024,[]),(806630504,[]),(874210512,[]),(874210321,[]),(874087440,[]),(874087633,[]),(873729026,[]),(873794754,[]),(873730178,[]),(873795588,[]),(873795780,[]),(873861186,[]),(873861189,[]),(873861253,[])]
def block5x1 : List Node := [(873731088,[0]),(873731217,[]),(873796802,[]),(873927746,[]),(873739368,[]),(941121632,[]),(941121760,[]),(941121640,[]),(941121768,[]),(941318154,[]),(941129832,[]),(941129960,[]),(941195402,[]),(941138024,[]),(941138152,[]),(941334545,[1]),(940848232,[1]),(1008428177,[]),(1008305233,[]),(1007946821,[]),(1007946885,[]),(1008144453,[]),(1008144517,[]),(1008080017,[]),(1007957096,[]),(555426248,[]),(555426392,[]),(555426456,[]),(555426052,[]),(555426180,[2]),(555630688,[]),(555630816,[])]
def block5x2 : List Node := [(555630696,[]),(555630824,[]),(555507912,[]),(555507928,[]),(555507808,[]),(555507936,[]),(555507816,[]),(555507944,[]),(555311809,[]),(555311641,[]),(555311833,[]),(555311362,[]),(555311370,[3,4]),(555311498,[]),(555311364,[5]),(555311492,[]),(555311436,[5]),(555311564,[6]),(555377224,[]),(555377360,[]),(555377104,[]),(555376900,[5]),(555377028,[]),(555639000,[]),(555566275,[]),(555697219,[]),(555508832,[]),(555508960,[3]),(555508840,[4]),(555508968,[]),(555574467,[]),(555705411,[])]
def block5x3 : List Node := [(555502659,[]),(555502723,[]),(555568132,[]),(555568324,[]),(555633731,[]),(555633795,[]),(555633733,[]),(555633797,[]),(554963656,[]),(554963400,[7,8]),(554963664,[]),(554963408,[9]),(554963288,[9,10]),(554963416,[7,11]),(554963040,[]),(554963552,[]),(554963296,[8,10,11]),(554963424,[5]),(555487448,[]),(555487328,[]),(555487456,[7]),(555487336,[8]),(555487464,[]),(555094728,[5]),(555094736,[]),(555094624,[]),(555094545,[12]),(555094737,[]),(555094553,[]),(555094745,[]),(555094625,[]),(555094689,[])]
def block5x4 : List Node := [(555684056,[]),(555495520,[]),(555495648,[12]),(555560992,[]),(555561120,[]),(555561155,[]),(555626584,[]),(555626600,[]),(555626728,[]),(555569155,[]),(555569347,[]),(555700291,[]),(555700355,[13]),(555511896,[]),(555512024,[]),(555577347,[5]),(555577539,[]),(555708520,[]),(555708648,[6]),(555708483,[]),(555708547,[]),(823689424,[]),(823689312,[]),(823689440,[]),(823689320,[]),(823689448,[]),(823754754,[]),(823754890,[]),(823885954,[]),(823739586,[]),(823477442,[]),(823886914,[])]
def block5x5 : List Node := [(823399520,[]),(823399648,[]),(823399528,[]),(823399656,[]),(823464962,[]),(823530704,[]),(823530513,[14]),(823596240,[]),(823407720,[14]),(823407848,[]),(823473346,[]),(890798160,[]),(890863810,[]),(890929226,[]),(890994754,[]),(890930384,[]),(890508433,[]),(890573856,[]),(890573984,[]),(890574018,[]),(890639440,[]),(890639464,[]),(890639592,[]),(890704962,[]),(890516688,[]),(890516584,[]),(957972618,[]),(957915240,[]),(957915368,[]),(958046304,[]),(958046432,[]),(958111761,[])]
def block5x6 : List Node := [(957625448,[]),(756826181,[]),(756826245,[]),(756834520,[]),(756834400,[]),(756834528,[]),(756834408,[]),(756834536,[]),(756638401,[]),(756637962,[]),(756638090,[]),(756637956,[]),(756638084,[2]),(756703696,[]),(756703492,[]),(756703620,[2]),(756703564,[2]),(756703692,[]),(756965592,[]),(756835424,[]),(756835552,[]),(756835432,[]),(756835560,[]),(756829251,[]),(756829315,[]),(756960323,[]),(756960387,[]),(756960325,[]),(756960389,[]),(756289992,[15]),(756290000,[]),(756289880,[15])]
def block5x7 : List Node := [(756290008,[]),(756290144,[]),(756814040,[]),(756813920,[15]),(756814048,[]),(756420704,[]),(756421216,[]),(756420960,[]),(756421088,[2]),(756421137,[16]),(756421329,[]),(756421209,[]),(756421273,[]),(756421217,[]),(756421281,[]),(756945000,[]),(756945128,[]),(757010648,[]),(756822112,[16]),(756822240,[]),(756887584,[]),(756887712,[]),(756953192,[]),(756953320,[]),(756830304,[]),(756830432,[]),(756895747,[]),(756895939,[]),(757026883,[]),(757026947,[]),(756838488,[]),(756838616,[])]
def block5x8 : List Node := [(756903939,[]),(756904131,[2]),(757035112,[]),(757035240,[]),(757035075,[]),(757035139,[]),(1025015904,[]),(1025016032,[]),(1025015912,[]),(1025016040,[]),(1025081418,[]),(1024726112,[]),(1024726240,[]),(1024857192,[]),(1024857320,[]),(1024857233,[]),(1024734312,[]),(1024734440,[]),(831725896,[]),(831725828,[0]),(831725956,[]),(832086224,[]),(832086232,[]),(832151568,[0]),(832217296,[]),(832217184,[]),(832217312,[]),(832282641,[]),(832128194,[]),(831866050,[]),(831796312,[]),(831927376,[])]
def block5x9 : List Node := [(631062532,[]),(631062724,[]),(631193669,[]),(631193733,[]),(630916420,[]),(630916548,[0]),(630998232,[]),(631129304,[]),(631129157,[]),(631129221,[]),(630459985,[]),(630460049,[]),(630459929,[]),(630460121,[]),(630459652,[5]),(630459780,[17]),(630459732,[17]),(630459860,[]),(630992088,[]),(630991968,[]),(630992096,[]),(630991976,[]),(630992104,[]),(631188696,[]),(631065603,[]),(631065795,[]),(631131232,[]),(631131360,[]),(631196739,[]),(631196803,[]),(630461128,[]),(630460872,[])]
def block5x10 : List Node := [(630460496,[]),(630461008,[]),(630460752,[]),(630460880,[0]),(630461152,[]),(630461009,[]),(630460753,[18]),(630461073,[]),(630461017,[]),(630461081,[]),(630984792,[]),(630984920,[]),(630984793,[]),(631050435,[]),(630592200,[0]),(630592080,[]),(630591824,[]),(630592224,[]),(630591825,[0]),(630591953,[18]),(631115864,[]),(631181401,[]),(630993112,[]),(630534416,[]),(630534849,[19]),(630534681,[]),(630534873,[]),(630534753,[20]),(630534817,[21]),(631124048,[0]),(630665936,[]),(630665680,[])]
def block5x11 : List Node := [(630665560,[]),(630665688,[19]),(631189720,[]),(631189600,[]),(631189728,[19]),(631001184,[]),(631001312,[]),(631066627,[]),(631066819,[]),(631132256,[]),(631132384,[]),(631197763,[]),(631197827,[]),(631009376,[5]),(631009504,[]),(631009384,[]),(631009512,[]),(631074840,[]),(631074968,[]),(631074856,[20]),(631074984,[]),(631140440,[]),(631140568,[21]),(631140448,[]),(631140576,[]),(631205976,[]),(631206104,[]),(898896976,[]),(898896984,[]),(898897041,[]),(898962626,[]),(899093570,[])]
def block5x12 : List Node := [(898905304,[]),(899036376,[]),(899101904,[0]),(899110019,[]),(698049105,[]),(698049169,[]),(698048772,[]),(698048900,[2]),(698238021,[]),(698238085,[]),(698100832,[]),(698100960,[]),(698100840,[]),(698100968,[]),(698174467,[]),(698174659,[]),(698305603,[]),(698305667,[]),(697569736,[]),(697569616,[]),(697570016,[]),(698093656,[]),(697701088,[]),(697700945,[]),(697701009,[]),(698290264,[]),(698298464,[]),(698298592,[]),(698175491,[]),(698175683,[]),(698306627,[]),(698306691,[])]
def block5x13 : List Node := [(698118248,[]),(698118376,[]),(698183720,[]),(698183848,[]),(698183683,[]),(698183875,[]),(698249304,[]),(698249432,[]),(698249312,[]),(698249440,[]),(698314819,[]),(698314883,[]),(966136849,[]),(1033245841,[]),(1033311328,[]),(1033311456,[]),(1033122904,[]),(1033196547,[0]),(807960792,[]),(807960672,[]),(807960800,[]),(807960680,[]),(807960808,[]),(808026397,[]),(808026525,[]),(808157252,[]),(808157316,[]),(808010946,[]),(807748802,[]),(807671000,[]),(807736344,[]),(807736353,[22])]
def block5x14 : List Node := [(807736324,[]),(807736516,[]),(807801889,[23]),(807867460,[]),(807867524,[]),(807687785,[]),(807818320,[]),(807695464,[22,23]),(874516056,[]),(874515716,[24]),(874515844,[]),(874712387,[]),(874712324,[]),(874712452,[25]),(874778712,[]),(874778692,[]),(874778756,[]),(874844164,[]),(874844356,[]),(874909764,[]),(874909828,[]),(874909765,[]),(874909829,[]),(874779736,[]),(874845379,[]),(874845188,[]),(874845380,[]),(874910816,[]),(874910944,[]),(874910824,[]),(874910952,[]),(874976324,[])]
def block5x15 : List Node := [(874976388,[]),(874992848,[]),(874804432,[]),(874804440,[]),(874804328,[]),(874935504,[]),(942178400,[]),(942178528,[]),(942178408,[]),(942178536,[]),(942374980,[]),(942375044,[]),(942252064,[26]),(942252192,[]),(942252193,[]),(942317664,[]),(942317792,[]),(942317672,[]),(942317800,[]),(942383265,[]),(941913304,[]),(941913192,[]),(1008799171,[]),(1008798980,[27]),(1008799108,[]),(1008864856,[]),(1008864516,[28]),(1008864644,[]),(1008996420,[]),(1008996484,[]),(1009127492,[]),(1009127556,[])]
def block5x16 : List Node := [(1009127493,[]),(1009127557,[]),(1009193028,[]),(1009193092,[]),(1009193029,[]),(1009193093,[]),(1008997472,[]),(1008997600,[]),(1008997480,[]),(1008997608,[]),(1009062916,[]),(1009063108,[]),(1009194052,[]),(1009194116,[]),(1009079749,[]),(1009210985,[]),(1009022032,[]),(1009022056,[]),(1009153104,[]),(832659740,[29]),(832659868,[]),(832921697,[]),(832921825,[]),(832921705,[]),(832921833,[]),(832790812,[30]),(832790940,[]),(833052769,[]),(833052897,[]),(833052777,[]),(833052905,[]),(832667908,[0])]
def block5x17 : List Node := [(832668036,[]),(832667988,[]),(832668116,[]),(832929897,[]),(832930025,[]),(832798980,[0]),(832799108,[]),(833060969,[]),(833061097,[]),(833134792,[]),(833134688,[]),(833134816,[]),(833134696,[]),(833134824,[]),(832676128,[31]),(832676256,[]),(833200168,[0]),(833200296,[]),(833200169,[31]),(833200297,[]),(833265736,[]),(833265760,[]),(833265888,[]),(833265768,[]),(833265896,[]),(832807248,[]),(832807376,[]),(832807200,[32]),(832807328,[33]),(833331416,[]),(833331241,[32]),(833331369,[33])]
def block5x18 : List Node := [(833176770,[]),(832914626,[]),(832869472,[29,30,31,32]),(832869442,[0]),(833000544,[33]),(833000514,[]),(899682564,[5]),(899682692,[]),(899879172,[]),(899879300,[2]),(900011040,[]),(900011168,[]),(900011013,[]),(900011205,[]),(900076632,[]),(900076648,[]),(900076776,[]),(900142149,[]),(900142213,[]),(900560069,[]),(899978448,[]),(899978336,[5]),(900109520,[]),(967401476,[]),(967401668,[]),(967532612,[]),(967532676,[]),(967054432,[]),(967054560,[]),(967119904,[]),(967120032,[]),(967119877,[])]
def block5x19 : List Node := [(967120069,[]),(967185512,[]),(967185640,[]),(967251013,[]),(967251077,[]),(967136801,[]),(967136993,[]),(967136451,[]),(967087312,[]),(967087200,[]),(967218384,[]),(967218272,[]),(1033965828,[0]),(1033965956,[]),(1034031364,[0]),(1034031492,[]),(1034163304,[]),(1034163432,[]),(1034228741,[0]),(1034228933,[]),(1034359904,[]),(1034360032,[]),(1034359877,[]),(1034359941,[]),(1034196048,[0]),(1034196064,[]),(1034327120,[]),(809181253,[]),(809181317,[]),(809059522,[]),(808797378,[]),(808520963,[])]
def block5x20 : List Node := [(808520964,[0]),(808521092,[]),(808586968,[]),(808586500,[0]),(808586628,[]),(808783876,[]),(808784068,[]),(808719456,[]),(808719584,[]),(808719464,[]),(808719592,[]),(808784900,[0]),(808785092,[]),(808916184,[]),(808916036,[]),(808916100,[]),(808744016,[0]),(808744024,[]),(808875088,[]),(875971717,[]),(876023876,[]),(876023940,[]),(875893764,[]),(875893956,[]),(875893765,[]),(875893957,[]),(876024899,[]),(876024900,[]),(876024964,[]),(875852888,[]),(943146133,[]),(942738691,[])]
def block5x21 : List Node := [(942738692,[0]),(942738820,[]),(943262797,[]),(943262861,[]),(942804696,[]),(942804228,[0]),(942804356,[]),(943328333,[]),(943328397,[]),(943001604,[]),(943001796,[]),(942937184,[]),(942937312,[]),(942740995,[34]),(942741187,[]),(943002657,[34]),(943002785,[]),(943002628,[0]),(943002820,[]),(942806296,[35]),(942806424,[]),(943068193,[35]),(943068321,[]),(943133764,[]),(943133828,[]),(942961744,[0]),(942961752,[34,35]),(943092816,[]),(1010110468,[]),(1010110660,[]),(1010111521,[36]),(1010111492,[])]
def block5x22 : List Node := [(1010111684,[]),(1010177057,[]),(1010242628,[]),(1010242692,[]),(1010070616,[36]),(810123268,[]),(810123460,[]),(810262596,[]),(810262660,[]),(810108098,[]),(809845954,[]),(809788520,[]),(876897488,[]),(876897384,[]),(877028560,[]),(876613336,[]),(876613216,[]),(876809603,[]),(876809540,[]),(877072452,[]),(877072516,[]),(876876868,[]),(876876932,[]),(944340996,[]),(944341188,[]),(944480324,[]),(944480388,[]),(944006248,[]),(1011115112,[]),(1010896131,[]),(1010896324,[]),(1010962136,[])]
def block5x23 : List Node := [(1010962016,[]),(1011159044,[]),(1011159236,[]),(1011225668,[]),(1011225732,[]),(281747912,[]),(281485665,[0]),(281485793,[]),(282009705,[]),(282009833,[]),(281821280,[37]),(281821408,[38]),(281821288,[0]),(281821416,[0]),(281821289,[37,38]),(281886825,[]),(281952360,[0]),(281952488,[0]),(281952361,[1]),(282017897,[]),(281829472,[9,39]),(281829600,[40]),(281829480,[0]),(281829608,[0]),(281829481,[14,39,40]),(281829609,[41]),(281895017,[]),(281960552,[0]),(281960680,[0]),(281960553,[41]),(281764448,[]),(281764106,[42])]
def block5x24 : List Node := [(281764234,[]),(282026089,[]),(282026217,[]),(281837776,[0]),(281837649,[]),(281117456,[]),(281117520,[43,44]),(281117584,[34,45]),(281117648,[36,46]),(281117569,[]),(281117633,[47,48]),(281117465,[49,50]),(281117529,[51,52]),(281117593,[2,53]),(281117657,[]),(281117443,[31,54,55,56]),(281117507,[]),(281117571,[]),(281117635,[]),(281641226,[]),(281641354,[]),(281641220,[5]),(281379521,[]),(281968720,[]),(281830496,[42,49]),(281830624,[50]),(281895968,[51]),(281896096,[52]),(281896131,[]),(281961576,[2]),(281961704,[57]),(282027075,[])]
def block5x25 : List Node := [(281904323,[]),(282035296,[47]),(282035424,[48]),(282035267,[0]),(818364521,[]),(817996113,[]),(817996290,[]),(817996418,[]),(818127490,[]),(818496706,[]),(818234562,[]),(416047200,[]),(416047328,[]),(416178280,[]),(416178408,[]),(415982176,[]),(415981834,[]),(415981962,[]),(415858954,[18]),(415859082,[]),(415858948,[]),(416186577,[]),(416048224,[]),(416048352,[]),(416113696,[]),(416113824,[]),(416179304,[]),(416179432,[]),(416253024,[]),(416253152,[]),(826368515,[]),(826368707,[])]
def block5x26 : List Node := [(826892292,[]),(826892484,[]),(826630177,[42,58,59]),(826630305,[16,60]),(826499651,[]),(826499715,[]),(827023428,[]),(827023492,[]),(826761249,[12,60,61]),(826761377,[58]),(826572904,[59,61]),(826908677,[5]),(826908869,[]),(827039813,[]),(827039877,[]),(826885314,[]),(826623170,[]),(893411937,[20]),(893412001,[]),(893673484,[]),(893673676,[]),(893804556,[]),(893804748,[]),(893952104,[]),(893952232,[]),(893391456,[]),(893588064,[]),(960594592,[]),(960856169,[]),(960856297,[]),(960725600,[]),(960987241,[])]
def block5x27 : List Node := [(960987369,[]),(960602692,[]),(960602756,[]),(960733528,[]),(960733656,[]),(960733761,[]),(960733764,[]),(960733828,[]),(961257568,[]),(961257696,[]),(961257541,[]),(961257605,[]),(1028366405,[]),(1028366469,[]),(1027674784,[]),(1027740256,[]),(835141729,[]),(834765344,[]),(834765137,[]),(834896608,[]),(835297285,[]),(835297477,[]),(835273922,[]),(835011778,[]),(902497496,[19]),(901780192,[]),(901976452,[]),(902042720,[]),(902042848,[]),(902239301,[]),(902239365,[]),(969498628,[])]
def block5x28 : List Node := [(969498820,[]),(969629764,[]),(969629828,[]),(969515013,[]),(969515205,[]),(969646149,[]),(969646213,[]),(969622744,[]),(1036345420,[]),(1036345484,[]),(1036476492,[]),(1036476556,[]),(1036062980,[]),(1036128992,[]),(1036325893,[]),(1036326085,[])]
def block6x0 : List Node := [(788168,[]),(787912,[0]),(788176,[]),(787920,[0]),(787992,[]),(788056,[1,2]),(788120,[3]),(788184,[2,4]),(788000,[5]),(788064,[6,7]),(788128,[]),(788192,[6,8]),(788049,[9]),(787793,[10]),(787993,[1,4]),(788185,[]),(788065,[]),(788129,[7,8]),(787717,[11,12,13,14]),(787781,[15,16]),(787845,[16,17]),(787909,[18]),(787725,[15,17,19]),(787853,[]),(853697,[0]),(853393,[0]),(853529,[]),(853721,[20,21]),(853601,[22,23]),(853665,[]),(853251,[21,24]),(853315,[25])]
def block6x1 : List Node := [(853379,[]),(853443,[20,24]),(853252,[22,26]),(853316,[27,28]),(853380,[29,30,31]),(853444,[23,26]),(853253,[32,33]),(853317,[34]),(853381,[]),(853445,[32,35]),(853261,[36]),(853389,[33,35]),(919240,[]),(919120,[]),(919064,[37,38,39,40]),(919128,[2,3]),(919192,[1]),(919256,[2,41]),(919072,[8,42,43]),(919136,[6,44]),(919200,[]),(919264,[5,6]),(919080,[45,46]),(919144,[16,18]),(919208,[15]),(919272,[16,47]),(919249,[9]),(918993,[10]),(919065,[3,41]),(919257,[]),(919137,[]),(919201,[5,44])]
def block6x2 : List Node := [(918797,[18,47,48]),(918925,[]),(984601,[]),(984793,[25,49]),(984673,[29,50]),(984737,[]),(984323,[51,52]),(984387,[24,25]),(984451,[24,49]),(984515,[20]),(984324,[22]),(984388,[26,50]),(984452,[26,29]),(984516,[53,54]),(984325,[]),(984389,[32,34]),(984453,[32,55]),(984517,[35]),(984333,[56]),(984461,[34,55]),(542408,[24,57,58,59,60,61]),(542152,[2,24]),(542664,[]),(542480,[4]),(542544,[]),(542608,[41,62,63,64,65]),(542672,[]),(542488,[66,67,68,69,70,71]),(542296,[59,66,72,73,74,75,76,77,78,79,80,81]),(542552,[72]),(542360,[72,82,83,84,85,86]),(542616,[72,87])]
def block6x3 : List Node := [(542680,[82]),(542481,[]),(542545,[88]),(542609,[]),(542673,[89]),(542489,[66,75,76,90,91,92,93]),(542553,[94]),(542617,[59,66,77]),(542681,[95]),(542483,[73,96,97]),(542547,[98,99]),(542611,[100,101,102,103]),(542675,[74]),(541956,[85,104,105,106,107,108,109,110,111,112,113]),(542468,[105,114,115,116,117,118]),(542532,[104]),(542084,[60,79,105,119,120,121,122,123,124,125,126,127]),(542596,[105]),(542660,[119,128]),(542476,[60,119,122,129,130]),(542540,[131,132,133]),(542604,[134,135,136]),(542668,[119,120,123]),(542484,[124]),(542548,[137,138]),(542612,[]),(542676,[125,139,140]),(542492,[141,142]),(542556,[80,126,143,144]),(542620,[79,85,127]),(542684,[81,145,146,147,148]),(804552,[24])]
def block6x4 : List Node := [(804296,[0]),(804560,[57]),(804304,[0]),(804440,[1]),(804568,[3]),(804384,[149,150,151,152,153]),(804448,[6,154,155]),(804512,[]),(804576,[6,156]),(804433,[157]),(804177,[57,158]),(804385,[66,67,154]),(804449,[]),(804513,[66,87,155,156]),(804577,[159]),(804101,[160,161,162,163]),(804165,[16,164]),(804229,[16,165,166]),(804293,[167]),(804109,[114,119,164,166,168,169]),(804173,[170]),(804237,[]),(804301,[119,128,165]),(869912,[]),(870040,[]),(869920,[26,171]),(869984,[172]),(870048,[26,59,173]),(870112,[174]),(870081,[0]),(869777,[0]),(869985,[59,171,173])]
def block6x5 : List Node := [(870049,[175]),(869637,[32,60,176]),(869701,[177,178,179]),(869765,[180,181,182]),(869829,[32,183]),(869645,[184,185]),(869773,[60,176,183]),(935112,[2,57,66,82,104,119]),(935624,[57]),(935504,[2]),(935512,[]),(935640,[]),(935456,[156]),(935520,[6,66,186]),(935584,[154]),(935648,[6,149]),(935464,[165,187,188]),(935528,[16,167]),(935592,[164,189,190]),(935656,[16,119,191]),(935633,[157]),(935377,[57,158]),(935521,[159]),(935585,[66,149,186]),(935181,[119,167,191,192]),(935309,[170]),(739088,[49,193,194]),(739152,[]),(739216,[21]),(739280,[]),(739096,[59,195,196,197,198,199]),(738904,[59,66,83,200,201,202,203,204])]
def block6x6 : List Node := [(739160,[200]),(738968,[58,75,200,205,206,207,208,209]),(739224,[200,210]),(739288,[58]),(739089,[]),(739153,[89]),(739217,[]),(739281,[88]),(739097,[59,83,201,211,212,213,214]),(739161,[95]),(739225,[59,66,202]),(739289,[94]),(739091,[215,216]),(739155,[]),(739219,[217,218,219,220]),(739283,[]),(738564,[61,120,206,221,222,223,224,225]),(739076,[221,226,227,228]),(739140,[61]),(738692,[60,106,119,204,221,229,230,231,232,233,234,235,236,237,238]),(739204,[221,239,240]),(739268,[60,241]),(739084,[60,119,233,242,243]),(739148,[134,244,245]),(739212,[133,246,247]),(739276,[60,106,234]),(739092,[248,249]),(739156,[235,250,251]),(739220,[236]),(739284,[252,253]),(739100,[254,255]),(739164,[208,237,256,257])]
def block6x7 : List Node := [(739228,[204,206,238]),(739292,[209,258,259,260,261]),(1001048,[25]),(1001176,[20]),(1000992,[171,262,263,264,265]),(1001056,[26,172,266]),(1001120,[]),(1001184,[26,174]),(1000993,[175]),(1001057,[59,174,210,266]),(1001121,[]),(1001185,[59,172,195]),(1000709,[267,268]),(1000773,[32,179]),(1000837,[32,180,269,270,271]),(1000901,[183]),(1000717,[272,273]),(1000781,[60,180,241]),(1000845,[60,179,226,271]),(1000909,[184]),(812232,[6,66,83,274,275,276]),(812744,[274]),(812488,[0]),(812752,[6]),(812496,[0]),(812632,[]),(812760,[]),(812640,[2,154]),(812768,[2,66,67]),(812584,[277,278]),(812648,[16,279]),(812712,[280,281,282])]
def block6x8 : List Node := [(812776,[16,275,283]),(812625,[284]),(812369,[274,285]),(812301,[275,279,283,286]),(812429,[287]),(616208,[]),(616272,[23,288,289]),(616336,[]),(616400,[50,290,291]),(616129,[6,26,292,293]),(616385,[]),(616209,[294]),(616273,[]),(616337,[295,296,297]),(616401,[]),(615683,[59,66,82,205,298,299,300,301,302,303,304,305]),(616195,[205]),(616259,[59,173]),(616323,[205,266]),(616387,[75]),(616203,[306,307,308,309,310]),(616267,[59,82,298]),(616331,[59,66,299]),(616395,[311]),(616211,[300]),(616275,[312,313]),(616339,[314,315]),(616403,[301,316,317]),(615684,[275,302,318,319,320,321,322,323,324,325,326,327,328,329]),(616196,[319,330,331,332]),(616260,[318,333]),(615812,[206,319,334,335,336,337,338,339])]
def block6x9 : List Node := [(616324,[319,340]),(616388,[293,331,334,341]),(616204,[331,342]),(615756,[208,293,304,320,326,330,331,332,338,341,343,344,345,346,347,348]),(616268,[318,321,325,344]),(616332,[275,318,327,349]),(615884,[209,305,323,339,344,349,350,351,352,353]),(616396,[344,354,355,356]),(616212,[345,357,358]),(616276,[328,359,360]),(616340,[329,361,362]),(616404,[346,363,364]),(616220,[206,302,365,366,367,368]),(616284,[347,369,370,371,372]),(616348,[348,373,374,375,376]),(616412,[377,378]),(878104,[22]),(878232,[29]),(878273,[0]),(877969,[0]),(877828,[24,171,210]),(878020,[24,174]),(877829,[32,379,380,381]),(877893,[382]),(877957,[]),(878021,[32,383]),(877837,[330,384]),(877901,[318,333,379]),(877965,[318,340,381,383,385]),(878029,[293,386]),(877909,[293,380]),(878037,[387])]
def block6x10 : List Node := [(681544,[26,59,75,274,318,331,334,349]),(681744,[7]),(681808,[]),(681872,[44]),(681936,[]),(681752,[84,155]),(681816,[83]),(681880,[66,186]),(681688,[58,59,66,84,388,389,390,391]),(681944,[84]),(681745,[295]),(681809,[]),(681873,[294,392,393]),(681937,[]),(681739,[311,394,395,396,397]),(681803,[58,66,388]),(681867,[59,66,389]),(681931,[306]),(681747,[]),(681811,[398,399]),(681875,[]),(681939,[400,401]),(681220,[85,276,320,321,402,403,404]),(681732,[402,405]),(681796,[276,292]),(681348,[275,318,335,390,402,406,407,408]),(681860,[402]),(681924,[275,293,409]),(681740,[354]),(681804,[275,335,349,407]),(681868,[275,318,408]),(681932,[331,342,410,411])]
def block6x11 : List Node := [(681748,[]),(681812,[412,413]),(681876,[]),(681940,[414,415]),(681756,[85,390,416,417]),(681820,[418,419,420,421]),(681884,[422,423,424,425]),(681948,[426,427]),(943816,[26]),(943696,[274]),(943704,[8]),(943832,[5]),(943712,[2,156]),(943840,[2,87,149]),(943825,[284]),(943569,[274,285]),(943365,[380]),(943429,[16,280,292]),(943493,[16,277,428]),(943557,[279,293]),(943373,[275,280,405,428]),(943437,[287]),(943501,[]),(943565,[275,277,409]),(1009240,[]),(1009368,[]),(1008964,[24,172]),(1009028,[24,59,195]),(1008901,[379]),(1008965,[32,382]),(1009029,[32,278,318,429]),(1009093,[383,430,431])]
def block6x12 : List Node := [(1008909,[386,432]),(1009037,[318,382,429]),(1008981,[349,433]),(1009109,[278,331]),(789192,[]),(788936,[0]),(789200,[3,20]),(788944,[0]),(789024,[434,435,436,437,438]),(789088,[439,440]),(789152,[]),(789216,[441,442]),(789073,[443]),(788817,[444]),(788803,[]),(788867,[]),(788741,[445]),(788805,[446,447,448,449]),(788869,[450]),(788933,[451,452]),(788757,[439,446,453]),(788885,[440,454]),(788765,[447,450,455]),(788893,[]),(789349,[453]),(854721,[0]),(854417,[0]),(854019,[2,24,398,456,457,458]),(854531,[25]),(854275,[]),(854211,[2,24,313,459,460,461]),(854723,[1])]
def block6x13 : List Node := [(854467,[]),(854276,[462,463,464]),(854340,[465,466]),(854404,[467,468,469,470]),(854468,[313,398]),(854356,[462]),(854484,[]),(854277,[457,460,471]),(854341,[472,473,474]),(854405,[475,476,477,478]),(854469,[479,480]),(854357,[471]),(854485,[481]),(854301,[457,482,483,484]),(854429,[460,485]),(920264,[]),(920144,[1,25]),(920152,[]),(920280,[]),(920096,[462,486,487,488,489]),(920160,[314]),(920224,[]),(920288,[315,490,491]),(920104,[471]),(920168,[472,492,493,494]),(920232,[495,496,497,498]),(920296,[499]),(920273,[443]),(920017,[444]),(919829,[481]),(919957,[472]),(919837,[500,501])]
def block6x14 : List Node := [(919965,[494,499]),(985155,[2,24,316,502,503,504]),(985667,[3]),(985411,[]),(985219,[2,24,401,505,506,507]),(985731,[20]),(985475,[]),(985348,[508,509]),(985412,[316,401]),(985476,[434,510,511,512,513]),(985540,[514,515,516,517]),(985428,[]),(985556,[434]),(985349,[518,519,520,521]),(985413,[522,523]),(985477,[445,504,506]),(985541,[446,524,525]),(985429,[454,526]),(985557,[445,527]),(985373,[506,528,529]),(985501,[504,530]),(985957,[527]),(813768,[59,66]),(813512,[0]),(813776,[156,174]),(813520,[0]),(813144,[90,211,307,394,531,532]),(813656,[]),(813400,[434,533,534,535,536]),(813272,[91,212,308,395,537,538]),(813784,[]),(813528,[462,539,540,541,542])]
def block6x15 : List Node := [(813152,[6,26,59,75,543,544,545,546]),(813664,[]),(813408,[149,533,539,547,548]),(813280,[6,26,66,83,549,550]),(813792,[]),(813536,[171,534,540,551,552]),(813608,[553,554,555,556,557]),(813160,[92,213,309,396,558,559]),(813672,[560,561,562,563]),(813416,[535,541,547,551,553]),(813736,[564,565,566,567,568]),(813288,[93,214,310,397,569,570,571,572]),(813800,[544,549,569,573,574,575]),(813544,[536,542,548,552,564]),(813649,[576]),(813393,[577]),(813397,[545,569]),(813525,[546,573]),(813349,[531,537,549,562,574,578,579]),(813477,[532,538,544,563,575,580,581]),(879128,[]),(879256,[]),(879297,[0]),(878993,[0]),(878596,[2,24,66,82,582,583]),(879108,[172]),(878852,[]),(878788,[2,24,58,59,584,585]),(879300,[154]),(879044,[]),(878853,[582,584]),(878917,[586,587,588,589])]
def block6x16 : List Node := [(878981,[590,591,592]),(879045,[593,594]),(879389,[]),(879453,[595]),(879517,[]),(879581,[]),(878885,[582,596,597]),(879013,[584,598]),(944840,[149,171,434,462,553,564]),(944720,[154,172]),(944728,[599,600]),(944856,[601,602]),(944849,[576]),(944593,[577]),(944644,[59,77,389]),(944452,[59]),(944516,[66]),(944836,[66,202,299]),(944389,[85,206,603,604]),(944453,[605,606,607,608]),(944517,[590,609,610]),(944581,[611,612]),(944469,[208,590,613,614,615]),(944597,[209]),(944925,[613]),(944989,[]),(945053,[]),(945117,[614]),(944421,[85,616,617]),(944549,[206,618,619]),(1010264,[]),(1010392,[])]
def block6x17 : List Node := [(1009732,[2,6,24,26,620,621]),(1010244,[156]),(1009988,[]),(1009796,[2,6,24,26,622,623]),(1010308,[174]),(1010052,[]),(1009925,[573,624,625]),(1009989,[626,627]),(1010053,[621,622]),(1010117,[628,629,630,631]),(1009957,[622,632,633]),(1010085,[621,634]),(790216,[8,29,635,636]),(789960,[0]),(790224,[]),(789968,[0]),(790097,[637]),(789841,[638]),(789571,[6,26,216,639,640,641]),(790083,[5]),(789827,[]),(789635,[6,26,97,642,643,644]),(790147,[22]),(789891,[]),(789828,[645,646]),(789892,[97,216]),(789765,[647,648,649,650]),(789829,[651,652]),(789893,[641,643]),(789957,[653,654,655]),(789789,[643,656,657]),(789917,[641,658])]
def block6x18 : List Node := [(855745,[0]),(855441,[0,659]),(855299,[]),(855491,[]),(855300,[98,462]),(855492,[99,660,661]),(855301,[]),(855365,[662,663,664,665]),(855429,[]),(855493,[666,667,668]),(855317,[]),(855445,[666]),(855325,[669]),(855453,[]),(921288,[5,22]),(921168,[]),(921297,[637]),(921041,[638,670]),(920643,[6,26,218,671,672,673]),(921155,[8,674,675]),(920899,[]),(920707,[6,26,101,676,677,678]),(921219,[29,679,680]),(920963,[]),(920900,[681,682]),(920964,[101,218]),(920837,[636,683,684]),(920645,[102,219,296,392,685,686]),(921157,[636,674,679]),(920901,[687,688,689,690]),(920709,[103,220,297,393,659,670,691,692]),(921221,[635,659,675,680])]
def block6x19 : List Node := [(920965,[673,677,693,694]),(921029,[635,666,695,696]),(920861,[677,687,693,697,698]),(920989,[673,688,694,699]),(986435,[]),(986499,[]),(986436,[700,701]),(986500,[434]),(986373,[]),(986437,[653,702,703,704]),(986501,[705]),(986565,[706,707]),(986389,[653]),(986517,[]),(986397,[702,705,708]),(986525,[]),(791240,[]),(790984,[0]),(791248,[18,35]),(790992,[0]),(791128,[]),(791256,[]),(791136,[248,446,709,710]),(791264,[249]),(791144,[357]),(791272,[358,636,653,711,712]),(791121,[713]),(790865,[714]),(790809,[715]),(790937,[]),(791145,[345,453,613]),(791209,[636])]
def block6x20 : List Node := [(856769,[0]),(856465,[0]),(856345,[716,717]),(856473,[718]),(856067,[16,32,137,412,719,720]),(856579,[34]),(856323,[]),(856259,[16,32,250,360,721,722]),(856771,[15]),(856515,[]),(856324,[137,250,471]),(856516,[723,724]),(856325,[725,726]),(856517,[360,412,526,595]),(922312,[]),(922192,[15,34]),(922200,[]),(922328,[]),(922208,[472,727,728]),(922336,[]),(922216,[361]),(922344,[362,666,729,730]),(922321,[713]),(922065,[714]),(921881,[731]),(922009,[]),(987417,[718,732]),(987545,[716]),(987753,[346,527,614,635]),(987817,[]),(987203,[16,32,253,363,733,734]),(987715,[18])]
def block6x21 : List Node := [(987459,[]),(987267,[16,32,140,415,735,736]),(987779,[35]),(987523,[]),(987460,[737,738]),(987524,[140,253,445]),(987461,[363,415]),(987525,[635,739,740]),(275144,[32,60,120,318,335,741]),(274888,[16,32,742,743]),(275400,[744,745]),(275216,[17,746,747,748,749,750]),(275280,[751]),(275344,[47,752,753,754]),(275408,[755]),(275224,[107,166,756,757,758,759,760,761]),(275288,[106,762]),(275352,[119,191,763,764,765]),(275160,[60,61,107,119,483,500,616,766,767,768]),(275416,[107,769,770]),(275232,[275,283,771,772]),(274528,[322,343,455,484,501,529,715,717,731,732,773,774,775,776,777,778,779,780,781,782,783,784,785,786]),(275040,[275,318,334,343,403,578,597,616,617,633,657,669,698,708,778,787,788,789]),(274784,[742,744,750,751,754,755,760,762,765,769,771,790]),(275296,[403,772,790]),(275360,[403,428,791]),(274912,[320,743,745,761,770,790,791]),(275424,[321,790]),(275225,[60,119,767,779,792,793]),(275289,[780,794,795,796]),(275353,[61,119,768,781,797,798]),(275417,[782,799])]
def block6x22 : List Node := [(275233,[275,334,787]),(275297,[343,800]),(275361,[275,318,788]),(275425,[778,801,802,803]),(799432,[741]),(799176,[0]),(799440,[32]),(799184,[0,804]),(799320,[15]),(799448,[18]),(799328,[2,164]),(799456,[2,114,167]),(798824,[19,36,48,56,168,185,192,272,330,432,744,791,804,805,806,807]),(799336,[6,279,286,330,405,432]),(799080,[278,742,804]),(798952,[169,273,384,745,771,808]),(799464,[6,280,384]),(799208,[380,743]),(799313,[741,809]),(799057,[805,810]),(864792,[]),(864920,[]),(864800,[24,60,241]),(864928,[24,180]),(864808,[26,379]),(864936,[26,318,333]),(864961,[0]),(864657,[0]),(406216,[16,106,119,275,320,321,741,771,791]),(406288,[55]),(406352,[]),(406416,[33])]
def block6x23 : List Node := [(406480,[]),(406296,[222,271,811,812]),(406360,[120]),(406424,[60,176,813,814]),(406232,[60,104,119,222,618,815,816,817]),(406488,[222]),(406304,[318,429]),(406112,[275,276,318,336,580,618,619,818,819,820]),(406368,[336]),(406432,[336,381,821]),(406496,[335,821]),(406297,[60,119,816,822,823]),(406361,[799,824,825]),(406425,[60,104,817,826,827]),(406489,[796]),(406305,[276,318,818]),(406369,[338,803]),(406433,[275,318,819]),(406497,[339,800,828,829]),(930504,[278,380,741]),(930384,[16]),(930392,[34]),(930520,[35]),(930400,[24,179]),(930528,[24,183,226]),(930408,[26,340,382]),(930536,[26,383,385]),(930513,[741,809]),(930257,[810]),(995928,[]),(996056,[]),(995936,[2,165])]
def block6x24 : List Node := [(996064,[2,119,128]),(995944,[6,275,409]),(996072,[6,277]),(807624,[165,180,573,590]),(807368,[0]),(807632,[167,183]),(807376,[0]),(807000,[129,242,367,416,792,822,830,831]),(807512,[832,833]),(807256,[445,834,835]),(807128,[130,243,368,417,793,823,836,837]),(807640,[838,839]),(807384,[471,840,841]),(807200,[60,122,767,834,840,842]),(807520,[60]),(807328,[119,233,816,835,841]),(807648,[119]),(807528,[365,843,844]),(807656,[366,845,846]),(807505,[847]),(807249,[848]),(872472,[131,244,371,418,794,824,849,850]),(872984,[]),(872728,[472,851,852]),(872600,[132,245,372,419,795,825]),(873112,[]),(872856,[446,853,854]),(873000,[564,855,856]),(873128,[370,420]),(873153,[0]),(872849,[0]),(873065,[347,564,849])]
def block6x25 : List Node := [(873129,[850]),(872452,[2,16,24,32,420,857]),(872964,[179,851,853]),(872708,[]),(872644,[2,16,24,32,370,858]),(873156,[164,852,854]),(872900,[]),(938696,[60,119,445,471]),(938576,[164,179,446,472]),(938584,[]),(938712,[]),(938080,[2,24,60,61,373,859]),(938592,[]),(938336,[165,860,861]),(938208,[2,24,104,119,423,862]),(938720,[]),(938464,[180,863,864]),(938088,[135,246,797,826,865,866]),(938600,[373,375,423,424]),(938344,[573,860,863]),(938216,[136,247,570,798,827,867,868,869,870,871]),(938728,[376,425,553,869,872,873,874,875]),(938472,[590,861,864]),(938705,[847]),(938449,[848]),(938601,[348,869]),(938665,[553]),(1004120,[]),(1004248,[]),(1004136,[377,427]),(1004264,[876,877]),(1003588,[16,32,60,120,377,878])]
def block6x26 : List Node := [(1004100,[167]),(1003844,[]),(1003652,[16,32,106,119,427,879]),(1004164,[183]),(1003908,[]),(815816,[275,318]),(815560,[0]),(815824,[280,331,383,653,666]),(815568,[0,880]),(815704,[]),(815832,[]),(815200,[6,26,255,318,334,880,881,882]),(815712,[]),(815456,[277,880]),(815328,[6,26,142,275,276,883]),(815840,[]),(815584,[379]),(815720,[884,885]),(815848,[142,255]),(815697,[886]),(815441,[882,887]),(881176,[]),(881304,[635]),(881345,[0,344,888]),(881041,[0,338]),(880644,[16,32,143,275,320,321,433,806,889]),(881156,[343,382]),(880900,[380,433]),(880836,[16,32,256,318,335,890]),(881348,[279,338]),(881092,[]),(880901,[143,256,564,891,892])]
def block6x27 : List Node := [(881093,[590,615,893,894]),(946888,[277,379]),(946768,[279,349,382]),(946776,[636,895,896]),(946904,[897,898]),(946464,[318,408,788]),(946784,[318]),(946592,[275,327,338,819]),(946912,[275]),(946792,[899,900]),(946920,[553,901,902]),(946897,[886,903]),(946641,[339,887]),(1011800,[145,258,355,410,801,828]),(1012312,[]),(1012056,[352,653,904,905]),(1011928,[146,259,356,411,802,829,888,903]),(1012440,[]),(1012184,[353,666,888,906,907]),(1011780,[6,16,26,32,261,908]),(1012292,[280,331,904,906]),(1012036,[]),(1011844,[6,16,26,32,148,387,808,909]),(1012356,[331,383,905,907]),(1012100,[278,387]),(1012037,[573,910,911]),(1012101,[148,261])]
def block7x0 : List Node := [(769,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]),(833,[0,2,12,13,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43]),(897,[1,25,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65]),(961,[3,24,44,45,58,59,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83]),(529,[84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126]),(785,[4,14,26,46,60,66,85,86,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150]),(849,[31,73,84,127,129,137,138,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166]),(913,[6,48,128,158,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185]),(721,[85,86,167,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225]),(977,[15,27,32,61,67,70,85,86,130,157,168,169,180,181,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243]),(793,[8,50,133,139,172,232,244,245,246,247,248,249,250,251,252,253,254,255,256,257,258,259,260]),(601,[193,244,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303]),(857,[16,28,35,62,68,77,140,154,159,182,230,233,245,247,257,258,265,266,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319]),(665,[94,265,266,320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,359]),(921,[10,17,29,52,63,69,135,141,160,174,183,234,246,265,266,307,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375]),(985,[36,74,142,156,228,235,248,306,320,360,361,366,367,376,377,378,379,380,381,382,383,384,385,386,387]),(770,[4,70,97,196,280,338,388,389,390,391,392,393,394,395,396,397,398,399,400,401,402,403,404,405,406,407,408]),(834,[31,48,98,197,281,339,388,390,396,397,409,410,411,412,413,414,415,416,417,418,419,420,421,422,423,424,425,426,427,428,429,430]),(898,[32,46,99,198,282,340,389,410,431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,447,448]),(962,[6,73,100,199,283,341,391,409,431,432,443,444,449,450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,467,468,469]),(794,[101,133,200,228,276,334,392,435,470,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,498,499]),(858,[102,154,174,201,277,335,418,458,470,472,494,495,500,501,502,503,504,505,506,507,508,509,510,511,512,513,514,515,516,517,518,519]),(922,[94,103,135,193,202,230,278,336,394,437,471,503,520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,535,536,537,538,539,540,541]),(986,[104,156,172,203,279,337,419,455,473,502,520,521,524,525,542,543,544,545,546,547,548,549,550,551,552,553,554,555]),(771,[8,74,105,204,267,330,392,455,556,557,558,559,560,561,562,563,564,565,566,567,568,569,570,571,572,573,574,575]),(835,[35,52,106,205,268,331,418,421,437,459,556,558,560,561,576,577,578,579,580,581,582,583,584,585,586,587,588,589]),(899,[36,50,107,206,269,332,419,435,557,577,590,591,592,593,594,595,596,597,598,599,600,601,602,603,604,605,606,607,608,609,610,611]),(963,[10,77,108,207,270,333,394,422,458,460,559,576,590,591,592,593,612,613,614,615,616,617,618,619,620,621,622,623]),(772,[18,78,119,218,296,352,400,404,445,461,514,536,570,586,616,620,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,639]),(836,[39,56,120,219,297,353,424,427,441,465,515,537,583,609,624,626,634,635,640,641,642,643,644,645,646,647,648,649,650,651,652,653]),(900,[40,54,121,220,298,354,405,425,439,446,516,538,584,587,602,621,625,641,654,655,656,657,658,659,660,661,662,663,664,665]),(964,[21,81,122,221,299,355,403,428,464,466,517,539,573,619,627,640,654,655,662,663,666,667,668,669,670,671,672,673,674,675,676,677,678,679])]
def block7x1 : List Node := [(268,[109,342,406,429,447,467,498,518,540,554,574,588,610,622,636,642,664,666,680,681,682,683,684,685,686,687,688,689,690,691,692,693,694,695,696,697,698,699,700,701,702,703,704,705,706,707]),(780,[18,22,42,54,64,82,143,147,165,176,184,240,253,259,314,368,372,384,681,682,708,709,710,711,712,713,714,715,716,717,718,719,720,721,722,723]),(844,[39,81,148,162,239,241,311,315,373,383,680,708,710,722,723,724,725,726,727,728,729,730,731]),(396,[208,287,407,430,448,468,499,519,541,555,575,589,611,623,637,643,665,667,681,682,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749,750,751,752,753,754]),(908,[23,40,43,65,78,83,149,163,166,185,236,242,260,312,316,374,380,385,681,682,709,731,755,756,757,758,759,760,761,762,763,764]),(972,[21,56,146,150,178,243,255,317,371,375,711,730,732,755,756,763,764,765,766,767,768,769,770]),(788,[109,115,143,208,214,236,300,356,400,439,486,530,700,747,771,772,773,774,775,776,777,778,779,780,781,782,783,784,785,786,787,788]),(852,[116,162,178,215,301,357,424,464,511,553,701,748,771,773,787,788,789,790,791,792,793,794,795,796,797,798,799,800,801,802,803,804,805,806]),(916,[117,163,176,216,302,358,425,461,512,550,702,749,772,798,807,808,809,810,811,812,813,814,815,816,817,818,819,820,821,822,823,824,825,826]),(980,[118,146,217,239,303,359,403,441,490,533,703,750,774,797,807,808,823,824,827,828,829,830,831,832,833,834,835,836]),(796,[123,222,253,290,348,380,486,550,570,602,704,751,837,838,839,840,841,842,843,844,845,846,847,848,849,850,851,852]),(860,[124,223,291,292,311,318,349,371,386,408,469,496,511,533,534,583,619,638,668,705,752,799,825,837,839,851,852,853,854,855,856,857,858,859,860,861,862,863,864]),(924,[125,224,287,293,312,342,350,368,512,530,584,616,639,669,706,753,800,826,838,856,865,866,867,868,869,870,871,872,873,874,875,876]),(988,[126,225,255,294,295,319,351,383,387,490,497,535,553,573,609,707,754,840,855,865,866,875,876,877,878,879,880,881,882,883,884,885,886,887,888,889,890])]
def block8x0 : List Node := [(0,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45])]
def blocks : Nat → List (List Node)
  | 4 => [block4x0,block4x1]
  | 5 => [block5x0,block5x1,block5x2,block5x3,block5x4,block5x5,block5x6,block5x7,block5x8,block5x9,block5x10,block5x11,block5x12,block5x13,block5x14,block5x15,block5x16,block5x17,block5x18,block5x19,block5x20,block5x21,block5x22,block5x23,block5x24,block5x25,block5x26,block5x27,block5x28]
  | 6 => [block6x0,block6x1,block6x2,block6x3,block6x4,block6x5,block6x6,block6x7,block6x8,block6x9,block6x10,block6x11,block6x12,block6x13,block6x14,block6x15,block6x16,block6x17,block6x18,block6x19,block6x20,block6x21,block6x22,block6x23,block6x24,block6x25,block6x26,block6x27]
  | 7 => [block7x0,block7x1]
  | 8 => [block8x0]
  | _ => []


def levelArray (k : Nat) : Array Node := (blocks k).flatten.toArray
def links (k : Nat) (refs : List Nat) (c : List Sig) :=
  refs.any fun i => if h : i<(levelArray k).size then same c (unpack (8-k) (levelArray k)[i].1) else false
def nodeTest (k : Nat) (node : Node) : Bool :=
  let ws := unpack (8-(k+1)) node.1
  decide ws.Nodup && stepOK (links k node.2) k ws

def ValidLevel (k : Nat) : Prop := ∀ n∈(blocks k).flatten, Impossible true packedTarget k (unpack (8-k) n.1).toFinset
theorem links_sound {k refs c} (prev : ValidLevel k) (pass : links k refs c=true) :
    Impossible true packedTarget k c.toFinset := by
  obtain ⟨i,_,ok⟩ := List.any_eq_true.mp pass
  by_cases hi : i<(levelArray k).size
  · rw [dif_pos hi] at ok
    rw [same_eq ok]
    apply prev
    have mem : (levelArray k)[i] ∈ (levelArray k).toList := by
      simpa using (Array.getElem_mem (xs:=levelArray k) hi)
    simpa [levelArray] using mem
  · simp [hi] at ok

theorem liftLevel {k} (prev : ValidLevel k)
    (rows : ((blocks (k+1)).all fun block => block.all (nodeTest k)) = true) : ValidLevel (k+1) := by
  intro n hn
  obtain ⟨block,hb,hm⟩ := List.mem_flatten.mp hn
  have one := List.all_eq_true.mp (List.all_eq_true.mp rows block hb) n hm
  obtain ⟨nd,step⟩ := Bool.and_eq_true_iff.mp one
  exact stepOK_sound k _ (of_decide_eq_true nd) _ (fun c _ yes => links_sound prev yes) step

theorem valid3 : ValidLevel 3 := by simp [ValidLevel,blocks]

theorem conditionalMinimum
   (hs : ∀ l, 3 ≤ l → l ≤ 7 → ((blocks (l+1)).all fun b => b.all (nodeTest l)) = true) :
   PEqualNP.MetaComplexity.HasCircuitSize 6 target 12 ∧ ¬ PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 := by
   have h4 := liftLevel valid3 (hs 3 (by decide) (by decide))
   have h5 := liftLevel h4 (hs 4 (by decide) (by decide))
   have h6 := liftLevel h5 (hs 5 (by decide) (by decide))
   have h7 := liftLevel h6 (hs 6 (by decide) (by decide))
   have h8 := liftLevel h7 (hs 7 (by decide) (by decide))
   refine ⟨PEqualNP.Outside.Budget17251.upper,noElevenFromFive ?_⟩
   apply lower_impossible (by unfold proper; decide +kernel) (by decide +kernel) (by decide +kernel) fiveEssential
   exact h8 (0, (block8x0.head! : Node).2) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock4x0 : block4x0.all (nodeTest 3)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock4x1 : block4x1.all (nodeTest 3)=true := by decide +kernel
theorem value4 : ((blocks 4).all fun b => b.all (nodeTest 3))=true := by
  simp only [blocks,List.all_cons,List.all_nil,checkedblock4x0,checkedblock4x1, Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock5x0 : block5x0.all (nodeTest 4)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock5x1 : block5x1.all (nodeTest 4)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock5x2 : block5x2.all (nodeTest 4)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock5x3 : block5x3.all (nodeTest 4)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock5x4 : block5x4.all (nodeTest 4)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock5x5 : block5x5.all (nodeTest 4)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock5x6 : block5x6.all (nodeTest 4)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock5x7 : block5x7.all (nodeTest 4)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock5x8 : block5x8.all (nodeTest 4)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock5x9 : block5x9.all (nodeTest 4)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock5x10 : block5x10.all (nodeTest 4)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock5x11 : block5x11.all (nodeTest 4)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock5x12 : block5x12.all (nodeTest 4)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock5x13 : block5x13.all (nodeTest 4)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock5x14 : block5x14.all (nodeTest 4)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock5x15 : block5x15.all (nodeTest 4)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock5x16 : block5x16.all (nodeTest 4)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock5x17 : block5x17.all (nodeTest 4)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock5x18 : block5x18.all (nodeTest 4)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock5x19 : block5x19.all (nodeTest 4)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock5x20 : block5x20.all (nodeTest 4)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock5x21 : block5x21.all (nodeTest 4)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock5x22 : block5x22.all (nodeTest 4)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock5x23 : block5x23.all (nodeTest 4)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock5x24 : block5x24.all (nodeTest 4)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock5x25 : block5x25.all (nodeTest 4)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock5x26 : block5x26.all (nodeTest 4)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock5x27 : block5x27.all (nodeTest 4)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock5x28 : block5x28.all (nodeTest 4)=true := by decide +kernel
theorem value5 : ((blocks 5).all fun b => b.all (nodeTest 4))=true := by
  simp only [blocks,List.all_cons,List.all_nil,checkedblock5x0,checkedblock5x1,checkedblock5x2,checkedblock5x3,checkedblock5x4,checkedblock5x5,checkedblock5x6,checkedblock5x7,checkedblock5x8,checkedblock5x9,checkedblock5x10,checkedblock5x11,checkedblock5x12,checkedblock5x13,checkedblock5x14,checkedblock5x15,checkedblock5x16,checkedblock5x17,checkedblock5x18,checkedblock5x19,checkedblock5x20,checkedblock5x21,checkedblock5x22,checkedblock5x23,checkedblock5x24,checkedblock5x25,checkedblock5x26,checkedblock5x27,checkedblock5x28, Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock6x0 : block6x0.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock6x1 : block6x1.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock6x2 : block6x2.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock6x3 : block6x3.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock6x4 : block6x4.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock6x5 : block6x5.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock6x6 : block6x6.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock6x7 : block6x7.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock6x8 : block6x8.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock6x9 : block6x9.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock6x10 : block6x10.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock6x11 : block6x11.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock6x12 : block6x12.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock6x13 : block6x13.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock6x14 : block6x14.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock6x15 : block6x15.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock6x16 : block6x16.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock6x17 : block6x17.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock6x18 : block6x18.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock6x19 : block6x19.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock6x20 : block6x20.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock6x21 : block6x21.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock6x22 : block6x22.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock6x23 : block6x23.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock6x24 : block6x24.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock6x25 : block6x25.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock6x26 : block6x26.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock6x27 : block6x27.all (nodeTest 5)=true := by decide +kernel
theorem value6 : ((blocks 6).all fun b => b.all (nodeTest 5))=true := by
  simp only [blocks,List.all_cons,List.all_nil,checkedblock6x0,checkedblock6x1,checkedblock6x2,checkedblock6x3,checkedblock6x4,checkedblock6x5,checkedblock6x6,checkedblock6x7,checkedblock6x8,checkedblock6x9,checkedblock6x10,checkedblock6x11,checkedblock6x12,checkedblock6x13,checkedblock6x14,checkedblock6x15,checkedblock6x16,checkedblock6x17,checkedblock6x18,checkedblock6x19,checkedblock6x20,checkedblock6x21,checkedblock6x22,checkedblock6x23,checkedblock6x24,checkedblock6x25,checkedblock6x26,checkedblock6x27, Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock7x0 : block7x0.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock7x1 : block7x1.all (nodeTest 6)=true := by decide +kernel
theorem value7 : ((blocks 7).all fun b => b.all (nodeTest 6))=true := by
  simp only [blocks,List.all_cons,List.all_nil,checkedblock7x0,checkedblock7x1, Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checkedblock8x0 : block8x0.all (nodeTest 7)=true := by decide +kernel
theorem value8 : ((blocks 8).all fun b => b.all (nodeTest 7))=true := by
  simp only [blocks,List.all_cons,List.all_nil,checkedblock8x0, Bool.true_and]

theorem exactMinimum : PEqualNP.MetaComplexity.HasCircuitSize 6 target 12 ∧
    ¬ PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 := by
  apply conditionalMinimum
  intro l lo hi
  have cases' : l=3 ∨ l=4 ∨ l=5 ∨ l=6 ∨ l=7 := by omega
  rcases cases' with rfl | rfl | rfl | rfl | rfl
  · exact value4
  · exact value5
  · exact value6
  · exact value7
  · exact value8

theorem postedNegation : ¬ PEqualNP.MetaComplexity.HasCircuitSize 6
    (fun x : Fin 6 → Bool => (18071532204307050591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  exactMinimum.2
end PEqualNP.Outside.Signed17251
