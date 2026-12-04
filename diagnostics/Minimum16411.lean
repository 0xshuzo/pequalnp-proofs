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

namespace PEqualNP.Outside.L_lib_16411Aux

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

end PEqualNP.Outside.L_lib_16411Aux

open PEqualNP.Outside.L_lib_16411Aux

theorem PEqualNP.Outside.L_lib_16411Aux : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (18442521941899480846 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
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
  have e11 : C.eval (List.ofFn (board 8)) = true := (computes _).trans (by decide +kernel)
  have e27 : C.eval (List.ofFn (board 12)) = false := (computes _).trans (by decide +kernel)
  have e59 : C.eval (List.ofFn (board 28)) = true := (computes _).trans (by decide +kernel)
  have e63 : C.eval (List.ofFn (board 31)) = false := (computes _).trans (by decide +kernel)
  have ab := drop (board 8) (board 12) (by intro i; fin_cases i <;> decide) e11 e27
  have bc : rank (board 12) ≤ rank (board 28) := mono (by intro i; fin_cases i <;> decide)
  have cd := drop (board 28) (board 31) (by intro i; fin_cases i <;> decide) e59 e63
  have upper := bound (board 31)
  have cnt : PEqualNP.NotBracket.notCount D = PEqualNP.NotBracket.notCount C := padCount C
  rw [cnt] at upper
  by_contra! small
  have casesN : PEqualNP.NotBracket.notCount C = 0 ∨ PEqualNP.NotBracket.notCount C = 1 := by omega
  rcases casesN with eq | eq <;> rw [eq] at upper <;> norm_num at upper <;> omega

namespace PEqualNP.Outside.Budget16411
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def control : Circuit := ⟨[⟨.not,[4]⟩,⟨.or,[4,2]⟩,⟨.or,[6,0]⟩,⟨.or,[2,3]⟩,⟨.or,[0,1]⟩,⟨.or,[5,8]⟩,⟨.and,[5,9]⟩,⟨.or,[3,10]⟩,⟨.and,[7,11]⟩,⟨.not,[14]⟩,⟨.and,[13,15]⟩,⟨.or,[12,16]⟩],17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 250000 in
theorem upper : HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521941899480846 : ℕ).testBit (tableIndex x)) 12 := by
 refine ⟨control,?_,by decide,?_⟩
 · intro g hg
   simp only [control,List.mem_cons,List.not_mem_nil,or_false] at hg
   rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals first | exact ⟨Or.inl rfl,by decide⟩ | exact ⟨Or.inr (Or.inl rfl),by decide⟩ | exact ⟨Or.inr (Or.inr rfl),by decide⟩
 · exact (by decide +kernel : ∀ x : Fin 6 → Bool,control.eval (List.ofFn x) = (18442521941899480846 : ℕ).testBit (tableIndex x))
end PEqualNP.Outside.Budget16411

namespace PEqualNP.Outside.Signed16411
open PEqualNP.CircuitLowerBounds
def natLimbs (xs : List Nat) : Nat := xs.foldl (fun a n => (a <<< 80) + n) 0
def bitLimbs {n : Nat} (xs : List Nat) : BitVec n := BitVec.ofNat n (natLimbs xs)
abbrev Sig := BitVec 256
def zero : Sig := 0
def one : Sig := BitVec.allOnes 256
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

def bit (i : Fin 256) (a : Sig) : Bool := a.getLsbD i.val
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


abbrev Row := Fin 256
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

def inputs : List Sig := [bitLimbs [0xf7fc,0xffc8002020f57fdfd,0x5ff75f5ff00d7f7c0ffe,0x3fff008ff200ff0002],bitLimbs [0xfdf7,0xfff0020088082ddf80df,0xfdc003f0082ff0022ddf,0xffc020800fdfff200008],bitLimbs [0x2a80,0x8808800800200ff5ff02,0x83dfdff200000f57,0xf57dd5fd5f5ff5fdfe00],bitLimbs [0x8002,0x200a02a22a808ffff7ff,0xdf7ffc08008808a28ff7,0xff7f7dfff808000008a0],bitLimbs [0xff57,0xd5dfd7ffe0000ffdfff7,0xf57df7ff5fffddd7f000,0x2820000a000028808880],bitLimbs [0xffff,0xff5ff7fd7fff5a00a8a8,0x2a020a8a080a000a02,0x802a80a00a0a80a8a200]]
def physGraph : Sig := bitLimbs [0xaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa]
def graph : Sig := bitLimbs [0xaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa]
theorem normRaw : nrm true physGraph = graph := by decide +kernel
theorem graph_proper : proper graph := by unfold proper; decide +kernel
def target (x : Fin 6 → Bool) : Bool := (18442521941899480846 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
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

def lowRow (i : Fin 6) : Row := Fin.ofNat 256 (([0, 0, 1, 0, 1, 9] : List Nat).getD i.val 0)
def highRow (i : Fin 6) : Row := Fin.ofNat 256 (([1, 3, 16, 5, 98, 10] : List Nat).getD i.val 0)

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
  have inv := PEqualNP.Outside.L_lib_16411Aux C fan ok
  have total := nonNot_total C
  obtain ⟨k,le,live⟩ := physicalPrice C fan ok
  exact lower k (by omega) live
abbrev packedTarget := graph
abbrev axes := instanceInputs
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
  · have geom : ∀ r : Row, bit r needed = true → r.val+1<256 ∧
        bit r packedTarget ≠ bit (Fin.ofNat 256 (r.val+1)) packedTarget := by decide +kernel
    obtain ⟨len,ne⟩ := geom ⟨i,hi⟩ p
    obtain ⟨w,hm,hw⟩ := live_row_difference run ne
    change w.getLsbD i ≠ w.getLsbD ((i+1)%256) at hw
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
      q.val+1<256 ∧ bit q packedTarget=false ∧ bit (Fin.ofNat 256 (q.val+1)) packedTarget=true ∧
      ∀ w∈ws.erase a, bit q w=bit (Fin.ofNat 256 (q.val+1)) w := by
    have hx : bit q needed=true ∧ (pairCover (ws.erase a)).getLsbD q.val=false := by
      simpa [bit,v,BitVec.getLsbD_not,q.isLt] using hq
    have geom : ∀ r : Row, bit r needed=true → r.val+1<256 ∧ bit r packedTarget=false ∧ bit (Fin.ofNat 256 (r.val+1)) packedTarget=true := by decide +kernel
    obtain ⟨len,lo,up⟩ := geom q hx.1
    refine ⟨len,lo,up,?_⟩
    intro w hw
    by_contra dif
    change w.getLsbD q.val ≠ w.getLsbD ((q.val+1)%256) at dif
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
  let u : Row := Fin.ofNat 256 (i.val+1)
  let t : Row := Fin.ofNat 256 (j.val+1)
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

def block4x0 : List Node := [(361431875014850,[])]
def block5x0 : List Node := [(352759259345,[]),(352759140546,[]),(353027310785,[]),(352960815444,[0]),(352960458473,[]),(352835251226,[0]),(352994804929,[]),(352526566468,[]),(352526574824,[]),(352526574660,[]),(352526731468,[]),(352996902081,[]),(353038983272,[]),(490448438465,[]),(490255975492,[]),(490255983704,[]),(490255983848,[]),(490255983684,[]),(490465215681,[]),(490599440593,[]),(490466264257,[]),(490477849704,[]),(859740259393,[]),(859354261698,[])]
def block5x1 : List Node := [(859488479426,[]),(859078591819,[]),(859078591947,[]),(859475894466,[]),(928300273768,[]),(996793346114,[]),(996927563842,[]),(996541817026,[]),(996810123330,[]),(996944341058,[]),(1065873667266,[0]),(936577732712,[]),(1005131882576,[]),(860654616680,[]),(860340962380,[]),(997599126632,[]),(869135392843,[]),(868728046688,[]),(868931059793,[]),(868930896972,[]),(1006205608024,[]),(853173044290,[]),(921849366626,[]),(921857933419,[])]
def block5x2 : List Node := [(921857755234,[]),(921857763426,[]),(921917636715,[]),(921984675009,[]),(1059296886891,[]),(929911410792,[]),(930447758440,[]),(930045436008,[]),(1067886813288,[]),(965386732612,[]),(965386740968,[]),(965386740804,[]),(356255796456,[]),(355980582981,[]),(355980495956,[]),(355988881484,[]),(355988758761,[]),(355988758604,[]),(355988889833,[]),(355988889676,[]),(355988774989,[]),(355988644307,[]),(355988906061,[]),(355988906125,[])]
def block5x3 : List Node := [(355988884564,[]),(356190494789,[]),(356216030401,[]),(356327100485,[]),(493669663937,[]),(871282868300,[]),(871949274216,[]),(872485630056,[]),(872552738920,[])]
def block6x0 : List Node := [(814424144,[]),(814161992,[]),(814162000,[]),(813908296,[]),(813908568,[]),(813908632,[]),(814260440,[]),(814260314,[]),(814391504,[]),(814391512,[]),(814391400,[]),(814391528,[]),(814456922,[]),(814268624,[]),(814268632,[]),(814334042,[]),(814399704,[]),(814399592,[]),(814399720,[]),(814399578,[]),(813778625,[]),(813778369,[]),(814302402,[]),(814040258,[])]
def block6x1 : List Node := [(813960408,[]),(813960288,[]),(813960416,[]),(813960296,[]),(813960424,[]),(814157016,[]),(813961432,[]),(814026840,[]),(814026969,[]),(814092504,[]),(814092505,[]),(814158040,[]),(814043330,[]),(814174296,[]),(344655304,[]),(344655392,[]),(344655584,[]),(344655464,[]),(344655528,[]),(344491720,[]),(344491464,[0]),(344491728,[]),(344491472,[0]),(344491624,[])]
def block6x2 : List Node := [(344491688,[]),(344491348,[1]),(344491476,[]),(344753368,[0]),(344753233,[2]),(344884424,[]),(344884440,[]),(344884328,[]),(344884456,[]),(344884433,[2]),(344688336,[]),(344688232,[]),(344688296,[3]),(344688145,[]),(344688337,[]),(344687947,[3,4]),(344688075,[]),(344688491,[]),(344688619,[4]),(344687956,[]),(344688084,[]),(344761544,[]),(344761560,[]),(344761425,[])]
def block6x3 : List Node := [(344565264,[]),(344565441,[]),(344565265,[]),(344565457,[]),(344565611,[3]),(344565675,[5]),(344565076,[]),(344565204,[]),(344564997,[5]),(344630856,[]),(344630992,[]),(344630736,[]),(344630624,[]),(344630752,[]),(344631016,[]),(344630612,[]),(344630740,[]),(344892632,[]),(344892520,[]),(344892648,[]),(344721504,[]),(344721632,[]),(344721489,[6]),(344787139,[])]
def block6x4 : List Node := [(344786949,[]),(344787141,[]),(344786950,[]),(344787142,[]),(344852568,[]),(344852689,[6]),(344729816,[]),(344729696,[]),(344729824,[]),(344729704,[]),(344729832,[]),(344926424,[]),(344746072,[]),(344746200,[]),(344746065,[]),(344811610,[]),(344942680,[]),(344942808,[]),(344942682,[]),(344819760,[]),(344819888,[]),(344820465,[4]),(344820402,[3]),(344819716,[])]
def block6x5 : List Node := [(344819908,[]),(344885336,[]),(344885464,[]),(344885344,[]),(344885472,[]),(344885352,[]),(344885480,[]),(344885872,[]),(344886001,[]),(344762456,[]),(344762584,[]),(344762464,[]),(344762592,[]),(344762472,[]),(344762600,[]),(344762480,[]),(344762608,[]),(344959072,[]),(344959200,[]),(344722640,[]),(344722513,[]),(344264385,[]),(344264225,[7]),(344264417,[])]
def block6x6 : List Node := [(344264233,[8,9]),(344264425,[]),(344264386,[10]),(344264130,[]),(344264196,[]),(344264388,[10]),(344788163,[]),(344787973,[]),(344788165,[]),(344853584,[]),(344853592,[]),(344395344,[]),(344395345,[]),(344395409,[]),(344730840,[]),(344730705,[]),(344927448,[]),(344755288,[]),(344755416,[]),(344755269,[7]),(344755333,[]),(344820740,[]),(344820932,[]),(344886360,[])]
def block6x7 : List Node := [(344886488,[]),(344886368,[]),(344886496,[]),(344763480,[]),(344763608,[]),(344763488,[]),(344763616,[]),(344763504,[]),(344763632,[8]),(344763461,[9]),(344763525,[]),(344894552,[]),(344894680,[]),(344960096,[]),(344960224,[]),(344723537,[11]),(344789187,[]),(344854616,[]),(344854737,[11]),(344920168,[]),(344920296,[]),(344764504,[]),(344764632,[12]),(344764484,[])]
def block6x8 : List Node := [(344764548,[]),(344829956,[]),(344830148,[]),(344895592,[]),(344895720,[]),(344961120,[]),(344961248,[]),(344790211,[]),(344855640,[]),(344855664,[]),(344855792,[]),(344921192,[]),(344921320,[]),(881370328,[]),(881566928,[]),(881566936,[]),(881566929,[]),(881443856,[]),(881443843,[]),(881509592,[]),(881436688,[]),(881436689,[]),(881436675,[]),(881502424,[])]
def block6x9 : List Node := [(881502312,[]),(881502440,[]),(881567952,[]),(881567960,[]),(881567953,[]),(881379459,[]),(881444880,[]),(881444867,[]),(881510504,[]),(881510632,[]),(881576144,[]),(881576152,[]),(881069144,[]),(881069152,[]),(881069280,[]),(881069145,[]),(881134597,[]),(881134789,[]),(881134598,[]),(881134790,[]),(881265752,[]),(881265817,[]),(881085536,[]),(881085664,[])]
def block6x10 : List Node := [(881150979,[]),(881216728,[]),(881070168,[]),(881070296,[]),(881070169,[]),(881135621,[]),(881135813,[]),(881201240,[]),(881266776,[]),(881266777,[]),(881086672,[]),(881152003,[]),(881217752,[]),(881267816,[]),(881267944,[]),(881203312,[]),(881203440,[]),(881268840,[]),(881268968,[]),(948461664,[]),(948461792,[]),(948461672,[]),(948461800,[]),(948535385,[])]
def block6x11 : List Node := [(948666457,[]),(948543498,[]),(948609128,[]),(948609256,[]),(948617320,[]),(948617448,[]),(948682890,[]),(948261059,[]),(478953560,[]),(478953568,[]),(478953696,[]),(478953553,[13]),(479084632,[]),(479084753,[13]),(478961752,[]),(478961745,[]),(478765761,[]),(478765649,[]),(478765713,[]),(478765601,[14]),(478765793,[]),(478765609,[15,16,17]),(478765801,[]),(478765387,[])]
def block6x12 : List Node := [(478765515,[]),(478830928,[]),(479092824,[]),(478969944,[]),(478969937,[18]),(479101016,[19]),(479101032,[]),(479101160,[]),(479101137,[18,19]),(478978136,[]),(479109208,[]),(479109224,[]),(479109352,[]),(478970961,[20]),(479102056,[]),(479102184,[]),(479102161,[0,20]),(479110248,[]),(479110376,[]),(479110353,[]),(478947424,[]),(478947552,[]),(478947432,[]),(478947560,[])]
def block6x13 : List Node := [(479078609,[]),(478963800,[]),(478963928,[]),(478963793,[]),(479094880,[]),(479095008,[]),(479160387,[]),(479160451,[]),(479037488,[]),(479037616,[]),(479103064,[]),(479103192,[]),(479103072,[]),(479103200,[]),(479103080,[]),(479103208,[]),(478980192,[]),(478980320,[]),(478980200,[]),(478980328,[]),(478980208,[]),(478980336,[]),(478980163,[]),(478980227,[])]
def block6x14 : List Node := [(478972995,[]),(478973059,[]),(478972997,[14]),(478973061,[]),(479104088,[]),(479104216,[]),(479104096,[]),(479104224,[]),(479169632,[]),(479169760,[]),(478981216,[15]),(478981344,[]),(478981232,[]),(478981360,[16]),(478981187,[]),(478981251,[]),(478981189,[17]),(478981253,[]),(479112280,[]),(479112408,[]),(478982211,[]),(478982275,[21]),(478982212,[]),(478982276,[])]
def block6x15 : List Node := [(479113320,[]),(479113448,[]),(1015570528,[]),(1015570656,[]),(1015635993,[]),(1015767257,[]),(1015644185,[]),(1015644377,[]),(1015652363,[]),(1015717992,[]),(1015718120,[]),(1015783563,[19]),(1015726184,[]),(1015726312,[]),(1015720152,[]),(1015720040,[]),(1015720168,[]),(1015597187,[]),(1015728232,[]),(1015728360,[]),(1015303264,[]),(1015303392,[]),(1015499992,[]),(1015501016,[])]
def block6x16 : List Node := [(839589992,[]),(839590120,[]),(839590097,[22]),(839327824,[22]),(839327832,[]),(839327848,[]),(838951236,[]),(838951364,[]),(839213146,[23]),(839082440,[]),(839082592,[]),(839082656,[]),(839344218,[24]),(839434448,[]),(839434336,[]),(839434464,[]),(839565408,[]),(839565536,[]),(839565416,[]),(839565544,[]),(839565424,[]),(839565552,[]),(838943937,[25,26]),(838944449,[])]
def block6x17 : List Node := [(838944193,[23,24]),(838944084,[25]),(838944212,[26]),(839468226,[]),(839206082,[2,20]),(839127256,[]),(839127136,[]),(839127264,[]),(839127144,[]),(839127272,[]),(839258320,[]),(839323744,[]),(839323872,[]),(839331928,[27]),(839331936,[]),(839128160,[]),(839128288,[]),(839128133,[]),(839128197,[]),(839259344,[]),(839259232,[]),(839259360,[]),(839324768,[]),(839324896,[])]
def block6x18 : List Node := [(839332952,[]),(839332960,[]),(839218370,[]),(839349328,[]),(839349336,[]),(906543170,[]),(906543178,[]),(906543172,[]),(906543236,[28]),(906609667,[]),(906610013,[]),(906235992,[]),(906301488,[]),(906301616,[]),(906367056,[]),(906367072,[]),(906367200,[]),(906367080,[]),(906367208,[]),(906318577,[]),(906317827,[27]),(906237024,[]),(906237152,[]),(906237025,[])]
def block6x19 : List Node := [(906368080,[]),(906368096,[]),(906368224,[]),(906433633,[]),(906327235,[]),(973169361,[]),(973169257,[]),(973169321,[]),(973168964,[]),(973169092,[]),(973430889,[]),(973431017,[]),(973431002,[29]),(973300036,[]),(973300164,[]),(973561961,[]),(973562089,[]),(973562074,[30]),(973635680,[]),(973635808,[]),(973635688,[]),(973635816,[]),(973701338,[]),(973766752,[])]
def block6x20 : List Node := [(973766880,[]),(973766760,[]),(973766888,[]),(973766768,[]),(973766896,[]),(973766874,[27]),(973643872,[]),(973644000,[]),(973185368,[31]),(973185496,[]),(973185745,[]),(973185641,[]),(973185705,[]),(973709409,[31]),(973709537,[]),(973447386,[32]),(973774944,[]),(973775072,[]),(973316440,[]),(973316568,[]),(973840480,[]),(973840608,[]),(973840481,[]),(973840609,[])]
def block6x21 : List Node := [(973578458,[33]),(973652064,[]),(973652192,[]),(973652072,[]),(973652200,[]),(973652080,[]),(973652208,[]),(973783136,[]),(973783264,[]),(973783152,[]),(973783280,[]),(973293121,[]),(973292865,[29,30,32,33]),(973292884,[25]),(973293012,[26]),(973784280,[]),(973436098,[]),(973436099,[1,31]),(973567042,[]),(1040941152,[]),(1040941280,[]),(1040941160,[]),(1040941288,[]),(1040941273,[])]
def block6x22 : List Node := [(1040752736,[]),(1040752864,[]),(1040752744,[]),(1040752872,[]),(1040752752,[]),(1040752880,[]),(1040949344,[]),(1040949472,[]),(1040760928,[]),(1040761056,[]),(1040892008,[]),(1040892136,[]),(1040892253,[3,34]),(1040527555,[]),(1040658528,[]),(1040536305,[4]),(1040666840,[]),(1040528536,[]),(1040659552,[]),(1040675928,[]),(847978600,[]),(847978728,[]),(847716441,[]),(847340113,[])]
def block6x23 : List Node := [(847339844,[]),(847339972,[]),(847471200,[]),(847471264,[]),(847856834,[]),(847594690,[]),(847515856,[]),(847515744,[]),(847515872,[]),(847515752,[]),(847515880,[]),(847515760,[]),(847515888,[]),(847712352,[]),(847712480,[]),(847516880,[]),(847516768,[]),(847516896,[]),(847516784,[]),(847516912,[]),(847516741,[]),(847516805,[]),(847647840,[]),(847647968,[])]
def block6x24 : List Node := [(847713376,[]),(847713504,[]),(847606978,[]),(847737936,[]),(914624592,[]),(914624608,[]),(914624736,[]),(914624616,[]),(914624744,[]),(914624624,[]),(914624752,[]),(914690054,[]),(914690246,[]),(914829408,[]),(915329050,[5,34]),(914625616,[]),(914625632,[]),(914625760,[]),(914625633,[]),(914756704,[]),(914756832,[]),(914822241,[]),(914699288,[]),(914830432,[])]
def block6x25 : List Node := [(914846808,[]),(914626628,[]),(914626692,[35]),(981557572,[]),(981557700,[]),(981819497,[]),(981819625,[]),(981688961,[]),(981688644,[]),(981688772,[]),(981950569,[]),(981950697,[]),(982024288,[]),(982024416,[]),(982024296,[]),(982024424,[]),(982024304,[]),(982024432,[]),(982155360,[]),(982155488,[]),(982155368,[]),(982155496,[]),(982032480,[]),(982032608,[])]
def block6x26 : List Node := [(981573976,[]),(981574104,[36]),(982098017,[]),(982098145,[36]),(982163552,[]),(982163680,[]),(981705032,[]),(981705160,[]),(981705048,[]),(981705176,[]),(982229088,[]),(982229216,[]),(982229089,[]),(982229217,[]),(981938392,[]),(981938272,[]),(981939296,[]),(981824706,[]),(981955672,[36]),(981955650,[]),(1049133152,[]),(1049133280,[]),(1049133160,[]),(1049133288,[])]
def block6x27 : List Node := [(1049133168,[]),(1049133296,[]),(1049141344,[]),(1049141472,[]),(1049141352,[]),(1049141480,[]),(1049141360,[]),(1049141488,[]),(1049337952,[]),(1049338080,[]),(840638568,[]),(840638696,[]),(840376400,[]),(840376408,[]),(840376424,[]),(840483024,[37]),(840482884,[]),(840482948,[]),(840613992,[]),(840614120,[]),(840614000,[]),(840614128,[]),(839993025,[]),(839992769,[])]
def block6x28 : List Node := [(840516802,[]),(840254658,[]),(840175720,[]),(840175848,[]),(840306896,[]),(840306897,[]),(840380504,[]),(840176848,[]),(840176721,[38]),(840176709,[38]),(840176773,[]),(840242385,[]),(840307920,[]),(840373329,[]),(840381528,[]),(907591746,[]),(907591748,[]),(907591812,[]),(907658243,[]),(907723888,[]),(907350064,[]),(907350192,[]),(907415632,[]),(907415648,[])]
def block6x29 : List Node := [(907415776,[]),(907415656,[]),(907415784,[]),(907285584,[]),(907285585,[]),(907416656,[]),(907416672,[]),(907416800,[]),(907482193,[]),(907359256,[]),(974217672,[19]),(974217937,[]),(974217833,[]),(974217897,[39]),(974217548,[]),(974217676,[]),(974479465,[]),(974479593,[]),(974348620,[]),(974348748,[]),(974610537,[]),(974610665,[]),(974684256,[]),(974684384,[])]
def block6x30 : List Node := [(974684264,[]),(974684392,[]),(974815328,[]),(974815456,[]),(974815336,[]),(974815464,[]),(974815344,[]),(974815472,[]),(974692448,[]),(974692576,[]),(974233928,[]),(974234056,[]),(974234321,[]),(974234217,[]),(974234281,[37]),(974758097,[]),(974823520,[]),(974823648,[]),(974365000,[]),(974365128,[]),(974700640,[]),(974700768,[]),(974700648,[]),(974700776,[])]
def block6x31 : List Node := [(974700656,[]),(974700784,[]),(974831712,[]),(974831840,[]),(974831728,[]),(974831856,[]),(974832752,[37,39]),(1041989736,[]),(1041989864,[]),(1041801320,[]),(1041801448,[]),(1041866833,[]),(1041932384,[]),(1041932512,[]),(1041997905,[]),(1041809504,[]),(1041809632,[]),(1041940584,[]),(1041940712,[]),(849027176,[]),(849027304,[]),(848765032,[40]),(848765003,[40]),(848905410,[])]
def block6x32 : List Node := [(848905299,[]),(848643266,[]),(848367233,[41]),(848366924,[]),(848367052,[]),(848432460,[]),(848432588,[]),(848564432,[]),(848564320,[]),(848564448,[]),(848564328,[]),(848564456,[]),(848564336,[]),(848564464,[]),(848760928,[]),(848761056,[]),(848565456,[]),(848565344,[]),(848565472,[]),(848565360,[]),(848565488,[42]),(848565329,[42,43]),(848565317,[43]),(848565381,[])]
def block6x33 : List Node := [(848630993,[]),(848696528,[]),(848761952,[]),(848762080,[]),(848761937,[]),(915673168,[]),(915673192,[]),(915673320,[]),(915674192,[]),(915674193,[]),(915805264,[]),(915870801,[]),(983072872,[]),(983073000,[]),(983203944,[]),(983204072,[]),(982622536,[]),(982622664,[44]),(982622929,[]),(982622540,[]),(982622668,[]),(983146705,[]),(982753608,[]),(982753736,[])]
def block6x34 : List Node := [(982986968,[]),(1050181728,[]),(1050181856,[]),(1050181736,[]),(1050181864,[]),(1050181744,[]),(1050181872,[]),(1050189920,[]),(1050190048,[]),(1050189928,[]),(1050190056,[]),(1050189936,[]),(1050190064,[]),(1050255441,[]),(1050386513,[]),(807878889,[]),(807493955,[]),(807494083,[]),(807755873,[]),(807756001,[]),(807755881,[]),(807756009,[]),(807625027,[]),(807625155,[])]
def block6x35 : List Node := [(807886945,[]),(807887073,[]),(807886953,[]),(807887081,[]),(807960776,[]),(807960672,[]),(807960800,[]),(807960680,[]),(807960808,[]),(807502168,[]),(807502296,[]),(808026209,[]),(808026337,[]),(807764073,[]),(807764201,[]),(808091720,[]),(808091744,[]),(808091872,[]),(808091752,[]),(808091880,[]),(807633240,[]),(807633368,[]),(808157280,[]),(808157408,[])]
def block6x36 : List Node := [(808157281,[]),(808157409,[]),(807895145,[]),(807895273,[]),(807510364,[]),(807510492,[]),(807641425,[]),(807641436,[]),(807641564,[]),(808010946,[]),(807748802,[]),(807760066,[]),(807891010,[]),(875085892,[]),(875085956,[]),(874778720,[]),(874778848,[]),(874909792,[]),(874909920,[]),(874909800,[]),(874909928,[]),(874909808,[]),(874909936,[]),(874868932,[])]
def block6x37 : List Node := [(874976352,[]),(874976480,[]),(874976360,[]),(874976488,[]),(942178400,[]),(942178528,[]),(942243937,[]),(942375008,[]),(942375136,[]),(942375009,[]),(1008820547,[]),(1008820675,[]),(1008951896,[]),(1008951960,[]),(1008996448,[]),(1008996576,[]),(1009127520,[]),(1009127648,[]),(1009193056,[]),(1009193184,[]),(1009193072,[]),(1009193200,[]),(1009086658,[]),(1009086660,[])]
def block6x38 : List Node := [(1009217616,[]),(816267361,[]),(816349384,[]),(816349400,[]),(815890768,[]),(815890896,[]),(815890769,[]),(816414937,[]),(816480328,[]),(816021840,[]),(816021968,[]),(816546008,[]),(816546009,[]),(816399554,[]),(816137410,[]),(883474500,[]),(883474564,[]),(883167320,[]),(883167321,[]),(883232816,[]),(883232944,[]),(883298392,[]),(883363929,[]),(883364960,[])]
def block6x39 : List Node := [(883365088,[]),(883364968,[]),(883365096,[]),(950632537,[]),(950698080,[]),(950698208,[]),(950698088,[]),(950698216,[]),(950763609,[]),(1017385049,[]),(1017450713,[]),(1017581657,[]),(833036368,[]),(833306721,[]),(833044577,[]),(833314912,[]),(833315040,[]),(832667985,[]),(832668099,[]),(832929882,[]),(832799043,[]),(833060954,[]),(833134800,[]),(833134696,[])]
def block6x40 : List Node := [(833134824,[]),(833265880,[]),(833265760,[]),(833265888,[]),(833265768,[]),(833265896,[]),(833142992,[]),(833143000,[]),(833142880,[]),(833143008,[]),(833142888,[]),(833143016,[]),(833142896,[]),(833143024,[]),(833208410,[]),(833273960,[]),(833274088,[]),(833273946,[]),(832652993,[]),(832652737,[]),(833176673,[]),(833176801,[45]),(833176770,[]),(832914626,[])]
def block6x41 : List Node := [(832932034,[]),(833062978,[45]),(900227168,[]),(900227296,[]),(900235339,[]),(900243522,[46]),(900243563,[46]),(900309040,[]),(900309168,[]),(900374616,[]),(900374624,[]),(900374752,[]),(900374632,[]),(900374760,[]),(900440171,[]),(900251744,[]),(900251872,[]),(900251752,[]),(900251880,[]),(900251760,[]),(900251888,[47]),(900251714,[48]),(900251722,[49]),(900251715,[])]
def block6x42 : List Node := [(900251755,[47,48,49]),(900448363,[]),(900400226,[45]),(900310192,[50]),(900310019,[]),(900310123,[46,50]),(900375768,[]),(900375659,[51]),(900318211,[]),(900318315,[48,49]),(900383851,[]),(900294659,[]),(900360288,[]),(899779074,[]),(899779266,[]),(899779011,[]),(900302851,[]),(900368456,[]),(900245608,[]),(900245635,[]),(900442243,[]),(900319235,[]),(900384872,[]),(967532640,[])]
def block6x43 : List Node := [(967532768,[]),(967483488,[]),(967483616,[]),(967483496,[]),(967483624,[]),(967360608,[]),(967360736,[]),(967360616,[]),(967360744,[]),(967360624,[]),(967360752,[]),(967419056,[]),(1034641504,[]),(1034641632,[]),(1033994786,[]),(1033994978,[]),(1033994691,[]),(1034125648,[]),(1034125912,[]),(1034461288,[]),(1034461416,[]),(1034461291,[46]),(1034592352,[]),(1034592480,[])]
def block6x44 : List Node := [(1034592360,[]),(1034592488,[]),(1034592368,[]),(1034592496,[]),(1034657899,[]),(1034469472,[]),(1034469600,[]),(1034469480,[]),(1034469608,[]),(1034469488,[]),(1034469616,[52]),(1034469483,[48,52]),(1034600552,[]),(1034600680,[]),(1034666091,[]),(1034578016,[]),(1033996993,[]),(1033996737,[45]),(1033996739,[]),(1034463336,[]),(1034602600,[]),(841703520,[]),(841703648,[]),(841588841,[])]
def block6x45 : List Node := [(841719912,[]),(841720040,[]),(841719913,[]),(841531608,[]),(841531488,[]),(841531616,[]),(841531496,[]),(841531624,[]),(841531504,[]),(841531632,[]),(841662672,[]),(841565378,[]),(841303234,[]),(908116546,[]),(908116610,[]),(908116547,[]),(908116611,[]),(908116548,[]),(908116612,[53]),(908116325,[]),(908116453,[]),(908640323,[]),(908640324,[]),(908640388,[])]
def block6x46 : List Node := [(908640325,[]),(908640389,[54]),(908378312,[]),(908247368,[]),(908247496,[55]),(908247397,[50]),(908247525,[]),(908771408,[]),(908509384,[]),(908477528,[]),(908641496,[]),(908641392,[55]),(908641419,[]),(908773592,[]),(908773984,[]),(908332128,[]),(908332256,[]),(908334184,[]),(908334312,[]),(908334185,[46]),(908530793,[]),(975266136,[]),(975266264,[]),(975266257,[])]
def block6x47 : List Node := [(975266140,[]),(975266268,[]),(975528033,[]),(975528161,[]),(975528041,[]),(975528169,[]),(975397208,[]),(975397336,[]),(975397212,[]),(975397340,[]),(975921248,[]),(975921376,[]),(975659105,[]),(975659233,[]),(975659113,[]),(975659241,[]),(975274435,[]),(975274308,[]),(975274436,[]),(975536233,[]),(975536361,[]),(975405379,[]),(975405380,[]),(975405508,[])]
def block6x48 : List Node := [(975667305,[]),(975667433,[]),(975282528,[]),(975282656,[]),(975806569,[]),(975806697,[]),(975413600,[]),(975413728,[]),(975413889,[]),(975937640,[]),(975937768,[]),(975937641,[]),(975937769,[]),(975749216,[]),(975749344,[]),(975749224,[]),(975749352,[]),(975749232,[]),(975749360,[]),(975880288,[]),(975880416,[]),(975880296,[]),(975880424,[]),(975880304,[])]
def block6x49 : List Node := [(975880432,[]),(975750360,[]),(975750256,[]),(975541442,[51]),(975672386,[]),(1043030112,[]),(1043030240,[]),(1043030120,[]),(1043030248,[]),(1043038312,[]),(1043038440,[]),(1042858080,[]),(1042858208,[]),(1042858088,[]),(1042858216,[56]),(1042682984,[]),(1042683112,[]),(849813609,[]),(849437251,[]),(849437315,[]),(849437020,[]),(849437148,[]),(849698913,[]),(849699041,[])]
def block6x50 : List Node := [(849698921,[]),(849699049,[]),(849698929,[]),(849699057,[]),(849568088,[]),(849568216,[]),(849568092,[]),(849568220,[]),(850092128,[]),(850092256,[]),(849829985,[]),(849830113,[]),(849829993,[]),(849830121,[]),(849830001,[]),(849830129,[]),(849445315,[]),(849445188,[]),(849445316,[]),(849707113,[]),(849707241,[]),(849707121,[]),(849707249,[]),(849576536,[])]
def block6x51 : List Node := [(849576260,[]),(849576388,[]),(849838185,[]),(849838313,[]),(849838193,[]),(849838321,[]),(849453408,[]),(849453536,[]),(849453649,[]),(849977449,[]),(849977577,[]),(849715313,[]),(849715441,[]),(849584480,[]),(849584608,[]),(850108520,[]),(850108648,[]),(850108521,[]),(850108649,[]),(849846385,[]),(849846513,[]),(849461648,[]),(849461605,[]),(849461733,[])]
def block6x52 : List Node := [(849592961,[]),(849592677,[]),(849592805,[]),(849953986,[]),(849691842,[]),(849712322,[]),(849843266,[]),(849631299,[]),(849762392,[]),(916720736,[]),(916720864,[]),(916722792,[]),(916722920,[]),(916722793,[48]),(916919401,[]),(984309856,[]),(984309984,[]),(984195177,[]),(984326248,[]),(984326376,[]),(984326249,[]),(983980120,[]),(1051418720,[]),(1051418848,[])]
def block6x53 : List Node := [(1051418728,[]),(1051418856,[]),(1051426920,[]),(1051427048,[]),(1051071592,[]),(1051071720,[]),(809059522,[]),(808797273,[]),(808797378,[]),(808805570,[]),(808936528,[]),(875913411,[]),(876044376,[]),(876126304,[]),(876126432,[]),(876257376,[]),(876257504,[]),(876134496,[]),(876134624,[]),(876265568,[]),(876265696,[]),(876127301,[7]),(876135640,[]),(876135664,[8])]
def block6x54 : List Node := [(876135493,[9]),(876332248,[]),(875827296,[]),(875827424,[]),(876023904,[]),(876024032,[]),(942760481,[57]),(942760673,[]),(942760489,[58,59]),(942760681,[]),(943236165,[57]),(943244528,[58]),(943244357,[59]),(1010132163,[]),(1010263128,[]),(817307728,[]),(817054024,[]),(817602650,[]),(817610842,[]),(816924353,[]),(816924097,[]),(816923979,[]),(817448130,[]),(817185986,[])]
def block6x55 : List Node := [(347897937,[]),(347897859,[46]),(347898067,[]),(348029024,[]),(348029152,[]),(348029139,[]),(348094560,[]),(348094688,[]),(347906051,[48,60]),(347906259,[]),(347906116,[]),(347906180,[]),(348037331,[]),(347801312,[]),(347801320,[]),(347800899,[]),(347637448,[]),(347637192,[]),(347637456,[]),(347637200,[]),(347637288,[60,61]),(347637480,[]),(347637203,[62]),(347636804,[7,62])]
def block6x56 : List Node := [(347637316,[]),(347637060,[]),(347637380,[46]),(347899096,[]),(347898949,[]),(347899013,[]),(348030168,[]),(348030048,[]),(348030176,[]),(347833896,[37]),(347834088,[60]),(347833961,[]),(347834025,[60]),(347833811,[]),(347833668,[]),(347645640,[]),(347645384,[]),(347645648,[]),(347645392,[63]),(347645272,[64,65]),(347645400,[66,67]),(347645288,[60,68]),(347645160,[8,69]),(347645672,[])]
def block6x57 : List Node := [(347645416,[64,66,70,71]),(347645395,[69,72]),(347644996,[9,72]),(347645508,[63,65,67,68,70]),(347645252,[]),(347645572,[48,71]),(347907288,[]),(347907168,[]),(347907296,[]),(347907184,[]),(347907312,[]),(347907153,[]),(347907141,[]),(347907205,[]),(348038360,[]),(347842280,[73]),(347842003,[]),(347841860,[]),(347867217,[74]),(347932677,[]),(347932869,[10]),(347998417,[74]),(347933744,[]),(347933872,[])]
def block6x58 : List Node := [(347999328,[]),(347999456,[]),(347999336,[]),(347999464,[]),(347910211,[]),(347910275,[37]),(347910213,[]),(347910277,[]),(347975684,[75]),(347975876,[]),(348041312,[]),(348041440,[60]),(348041328,[]),(348041456,[]),(348106848,[]),(348106976,[]),(884645984,[]),(884646112,[]),(884523076,[]),(884523140,[]),(884516056,[]),(884515909,[]),(884712664,[]),(884524248,[])]
def block6x59 : List Node := [(884524272,[]),(884524101,[]),(884720856,[]),(951624773,[46]),(951633136,[60]),(951632965,[48]),(482099281,[76]),(482230481,[76]),(482115665,[]),(482246752,[]),(482246880,[]),(482123872,[]),(482124000,[]),(482116677,[46]),(482116741,[]),(482247776,[]),(482247904,[]),(482124896,[]),(482125024,[]),(482124912,[]),(482125040,[60]),(482124869,[48]),(482124933,[]),(482127939,[])]
def block6x60 : List Node := [(482128003,[37]),(482127941,[]),(482128005,[]),(482259056,[]),(482259184,[]),(842473560,[]),(842473568,[]),(842752096,[]),(842752224,[]),(842105283,[]),(842367053,[46]),(842367117,[]),(842236504,[]),(842498125,[46]),(842498189,[]),(842580184,[60]),(842580064,[]),(842580192,[]),(842580072,[]),(842580200,[]),(842580038,[61]),(842580102,[]),(842711144,[]),(842711272,[])]
def block6x61 : List Node := [(842711152,[]),(842711280,[]),(842613954,[]),(842351810,[]),(909688899,[]),(909688900,[]),(909688964,[]),(909688901,[]),(909688965,[37]),(909380704,[]),(909380832,[]),(976314712,[]),(976314840,[]),(976315089,[]),(976576609,[]),(976576737,[]),(976445784,[]),(976445912,[]),(976969824,[]),(976969952,[]),(976707681,[]),(976707809,[]),(976323281,[]),(976323011,[])]
def block6x62 : List Node := [(976453955,[]),(976797792,[]),(976797920,[]),(976797800,[]),(976797928,[]),(976797808,[]),(976797936,[]),(976928864,[]),(976928992,[]),(976928872,[]),(976929000,[]),(1044078688,[]),(1044078816,[]),(1043906656,[]),(1043906784,[]),(1043906664,[]),(1043906792,[37]),(1044037744,[]),(1044037872,[]),(1043731560,[]),(1043731688,[]),(850862176,[77]),(850862157,[77]),(850485592,[])]
def block6x63 : List Node := [(850485720,[15]),(850747489,[]),(850747617,[]),(850747505,[]),(850747633,[64]),(850747469,[65]),(850747533,[]),(850616664,[]),(850616792,[]),(851140704,[]),(851140832,[]),(850878561,[]),(850878689,[]),(850878577,[]),(850878705,[66]),(850878541,[67]),(850878605,[]),(850493891,[]),(850755697,[]),(850755825,[60]),(850755661,[48]),(850755725,[]),(850625112,[]),(850886769,[])]
def block6x64 : List Node := [(850886897,[60]),(850886733,[48]),(850886797,[]),(850772046,[68]),(850772110,[]),(850903118,[70]),(850903182,[71]),(851002562,[]),(851002453,[]),(850740418,[]),(917769312,[]),(917769440,[]),(917771368,[]),(917771496,[]),(917772357,[]),(917772421,[37]),(985358432,[]),(985358560,[]),(984711889,[]),(984711619,[]),(984842563,[]),(1052467296,[]),(1052467424,[]),(1052491846,[73])]
def block6x65 : List Node := [(1052491910,[]),(852051138,[]),(851788994,[]),(851512899,[]),(851512963,[78]),(852036684,[]),(852036748,[79]),(851578200,[]),(851578328,[]),(851578216,[]),(851578344,[]),(852102220,[]),(852102284,[80]),(851840096,[]),(851840224,[]),(851840112,[]),(851840240,[]),(851513795,[]),(851513797,[]),(851579480,[]),(851578984,[]),(851579496,[]),(851579240,[]),(851579368,[37])]
def block6x66 : List Node := [(852103280,[79,80]),(851841136,[]),(851841264,[]),(851843176,[]),(851843304,[]),(918817888,[]),(918818016,[]),(918820968,[]),(918821096,[]),(918820934,[75]),(918820998,[]),(986407008,[]),(986407136,[]),(986415172,[]),(986415236,[]),(985899352,[]),(985899480,[]),(985899360,[]),(985899488,[]),(985899368,[]),(985899496,[]),(986423392,[]),(986423520,[]),(986423400,[])]
def block6x67 : List Node := [(986423528,[]),(986423408,[]),(986423536,[]),(986431584,[]),(986431712,[]),(986431592,[]),(986431720,[]),(1053515872,[]),(1053516000,[]),(1053540456,[]),(1053540584,[])]
def block7x0 : List Node := [(795336,[0]),(795080,[1,2]),(794832,[0,3,4,5]),(795344,[3]),(795088,[1,2]),(795176,[6,7]),(795240,[]),(795304,[8,9,10,11]),(795368,[12]),(795184,[13,14]),(795248,[15]),(795312,[16,17,18,19]),(795376,[]),(794705,[7,12,15,19,20,21]),(795217,[3,22]),(794961,[23]),(794883,[24,25,26,27,28]),(794947,[]),(795011,[]),(795075,[29]),(794884,[30]),(794948,[5,31,32]),(795012,[31,33,34]),(795076,[35])]
def block7x1 : List Node := [(794964,[36]),(795092,[5,32,33,34,37]),(336577,[0,38,39,40,41,42]),(336833,[]),(336417,[43,44,45,46,47,48,49,50]),(336673,[44,51,52]),(336737,[43,52]),(336801,[53,54,55,56,57]),(336609,[39,44,53,58,59,60,61,62,63,64,65,66,67,68]),(336865,[44,57]),(336681,[69,70,71]),(336489,[42,60,69,72,73,74,75,76,77,78,79,80]),(336745,[71,73]),(336553,[48,73,81,82,83,84,85,86,87,88]),(336809,[73,89,90,91]),(336873,[81]),(336642,[92,93,94]),(336706,[94,95,96,97,98,99]),(336770,[100,101]),(336834,[101]),(336650,[102,103,104,105,106]),(336714,[]),(336778,[]),(336842,[107])]
def block7x2 : List Node := [(336666,[108,109,110]),(336730,[110,111]),(336794,[]),(336858,[112,113,114]),(336674,[]),(336738,[63,76,115,116,117,118,119,120]),(336802,[77,121,122,123,124,125,126,127,128]),(336866,[64]),(336682,[129,130,131,132,133,134,135,136]),(336746,[65]),(336810,[]),(336874,[66,117,128,137,138]),(336643,[139,140]),(336195,[49,67,78,87,111,114,139,141,142,143,144,145,146,147,148,149]),(336707,[140,141,150,151,152]),(336771,[153,154]),(336323,[5,50,68,79,88,141,153,155,156,157]),(336835,[141]),(336651,[158,159]),(336715,[5,153,156,159]),(336779,[153,155,157]),(336843,[160]),(336675,[142,161,162,163,164]),(336739,[165,166])]
def block7x3 : List Node := [(336803,[167,168,169,170]),(336867,[143]),(336683,[144,171,172,173,174,175,176,177,178]),(336747,[]),(336811,[179,180]),(336875,[145,181,182]),(336644,[39,53,61,183]),(336708,[183,184]),(336772,[185,186]),(336836,[53,58,62,186,187,188]),(336684,[189,190,191,192]),(336748,[193,194]),(336812,[48,60,118,195,196]),(336876,[197,198]),(336645,[69,72,74]),(336709,[199]),(336773,[200,201,202]),(336837,[42,69,75,203,204]),(860865,[1,2]),(860561,[1,2]),(860713,[7,205]),(860905,[39,206,207,208]),(860785,[42,209,210]),(860849,[19,211])]
def block7x4 : List Node := [(860714,[7,39]),(860778,[184,212,213,214]),(860842,[58,215,216,217]),(860906,[185,218,219,220]),(860722,[72,221]),(860786,[199,222,223]),(860850,[19,42,224,225]),(860914,[200,226,227]),(860419,[228,229,230,231]),(860483,[232,233,234,235]),(860547,[]),(860611,[236,237]),(860435,[238,239]),(860499,[95,228,231,240]),(860563,[100,236,237,241]),(860627,[]),(860420,[242,243,244]),(860484,[245,246]),(860548,[247]),(860612,[243,248,249]),(860436,[250]),(860500,[150,153,242,244,249,251]),(860564,[153,154,248,252]),(860628,[])]
def block7x5 : List Node := [(860421,[212,213]),(860485,[]),(860549,[]),(860613,[206,208,218,220,253,254]),(860422,[209,222]),(860486,[]),(860550,[255,256]),(860614,[226,257,258]),(926408,[2,38]),(925776,[3,38,43,53,69,81,139,153]),(926288,[2,3]),(926232,[228,259,260,261,262]),(926296,[]),(926360,[236]),(926424,[]),(926240,[242]),(926304,[153,243,263]),(926368,[248]),(926432,[243,247,264]),(926248,[212]),(926312,[8,265]),(926376,[218,266,267]),(926440,[]),(926256,[222])]
def block7x6 : List Node := [(926320,[]),(926384,[226,268,269]),(926448,[13,270]),(926417,[3,22]),(926161,[23]),(926249,[8,53,265]),(926441,[43]),(926321,[81]),(926385,[13,69,270]),(926036,[153,247,263,264,271]),(926164,[250]),(467728,[272,273,274,275]),(467792,[275]),(467856,[276,277]),(467920,[277]),(467736,[5,278,279]),(467544,[5,147,153,280,281,282,283,284,285,286,287,288]),(467800,[279,280]),(467608,[4,155,280,289]),(467864,[280,290]),(467928,[4]),(467744,[39,291,292]),(467808,[292]),(467872,[293,294,295,296])]
def block7x7 : List Node := [(467936,[40,296]),(467752,[297]),(467816,[41]),(467880,[42,298,299,300]),(467944,[]),(467745,[53,54,301]),(467809,[301]),(467873,[51,302,303,304]),(467937,[43,304]),(467753,[89]),(467817,[81]),(467881,[69,70,305,306,307]),(467945,[307]),(467722,[107,308,309,310,311]),(467786,[]),(467850,[312]),(467914,[102,312]),(467738,[313,314,315]),(467802,[287,315]),(467866,[316,317]),(467930,[288,318,319]),(467746,[]),(467810,[320,321]),(467874,[322,323,324,325,326,327])]
def block7x8 : List Node := [(467938,[]),(467754,[328,329,330,331,332,333,334,335]),(467818,[]),(467882,[]),(467946,[]),(467723,[160]),(467787,[5,153,281]),(467851,[5,147,282]),(467915,[158]),(467747,[283,336,337,338,339]),(467811,[]),(467875,[340,341,342,343]),(467939,[284,344,345]),(467755,[285,346,347,348,349,350,351,352,353]),(467819,[]),(467883,[354,355]),(467947,[286]),(467756,[356,357,358,359]),(467820,[]),(467884,[360,361]),(467948,[]),(991768,[362,363]),(991832,[29,364]),(991896,[])]
def block7x9 : List Node := [(991960,[24,365]),(991776,[33]),(991840,[31,35,366,367]),(991904,[]),(991968,[30,31]),(991784,[39]),(991848,[9,368]),(991912,[206,369,370]),(991976,[6,40,371]),(991792,[209]),(991856,[16,41]),(991920,[42,372,373]),(991984,[14]),(991786,[9,291,368]),(991850,[]),(991914,[6,293,371,374,375,376]),(991978,[]),(991794,[16,297,377]),(991858,[]),(991922,[14,298,378,379]),(991986,[]),(991507,[29,272,364,380,381]),(991571,[]),(991635,[])]
def block7x10 : List Node := [(991699,[24,276,365,382]),(991508,[5,35,278,366]),(991572,[]),(991636,[36]),(991700,[5,30,290,367,383]),(819912,[9,218,384,385,386]),(819656,[1,386,387,388,389]),(819920,[43,386]),(819664,[1,44,386,387]),(819288,[0,38,390,391]),(819800,[]),(819544,[6,53,392]),(819416,[0,38,205,393,394,395]),(819928,[8,205]),(819672,[53,212,396]),(819760,[397,398,399]),(819824,[47]),(819888,[48,400,401,402,403,404,405]),(819952,[]),(819281,[392,396,406,407,408,409,410]),(819793,[411]),(819537,[52,301,412]),(819460,[413,414,415,416,417]),(819524,[])]
def block7x11 : List Node := [(819588,[418]),(819652,[419,420]),(819532,[]),(819660,[418,421,422]),(819461,[423,424,425,426]),(819525,[390,395]),(819589,[427,428,429]),(819653,[430,431]),(819533,[49]),(819661,[427,432,433]),(819549,[49,390,409,434]),(819677,[395,410,435,436]),(885296,[437,438,439,440]),(885360,[]),(885424,[]),(885488,[]),(885441,[1,386,387]),(885137,[1,386,387]),(885361,[437,438,441,442]),(885425,[]),(884995,[]),(885187,[]),(884996,[443]),(885060,[444,445])]
def block7x12 : List Node := [(885124,[446,447,448,449,450]),(885188,[]),(885076,[442,443,451,452]),(885204,[]),(885620,[]),(885748,[451]),(884997,[453,454,455]),(885061,[]),(885125,[456,457,458]),(885189,[459]),(885085,[409,455,459,460]),(885213,[410]),(950984,[6,53,212,387]),(950864,[387]),(950360,[0,38,388,461,462,463,464,465]),(950872,[]),(950616,[9,388,466,467,468]),(950488,[0,38,469,470]),(951000,[]),(950744,[218,471,472,473]),(950816,[418,443,474,475,476,477]),(950880,[478]),(950944,[479,480,481,482,483,484,485]),(951008,[])]
def block7x13 : List Node := [(950824,[385,427,486,487]),(950376,[55,302,389,488,489,490,491,492]),(950888,[464,470,493,494]),(950632,[385,389,466,471,495]),(950952,[384,496,497]),(950504,[56,303,498,499]),(951016,[500,501,502,503]),(950760,[384,467,472,504]),(950832,[505,506,507,508,509,510]),(950896,[]),(950960,[511,512,513,514]),(951024,[397]),(950481,[406,468,473,478,485,495,504,515,516,517,518]),(950993,[411,461,490]),(950737,[57,304,412]),(950897,[462,491]),(950961,[397,463,492,519]),(950621,[464,493,502,517,520,521]),(950749,[470,494,503,518,522]),(1016408,[]),(1016536,[206,207]),(1016352,[]),(1016416,[]),(1016480,[])]
def block7x14 : List Node := [(1016544,[413,446,523,524,525,526,527]),(1016360,[528,529,530,531,532,533]),(1016424,[]),(1016488,[]),(1016552,[456,534,535]),(1016368,[437,536,537]),(1016432,[59]),(1016496,[60,538,539,540]),(1016560,[]),(1016140,[446,541]),(1016268,[485,542]),(1016148,[63,485,540,543]),(1016276,[64,413,527,544]),(1016692,[65]),(1016820,[66,543]),(1016141,[67,456,545]),(1016269,[546]),(1016157,[67,517]),(1016285,[518,547]),(828104,[16,69,226,548,549]),(827848,[1,550]),(828112,[]),(827856,[1]),(827480,[0,38,550,551,552,553])]
def block7x15 : List Node := [(827992,[]),(827736,[14,550]),(827608,[0,38,554,555]),(828120,[]),(827864,[222]),(828016,[]),(828144,[]),(827985,[551,556]),(827729,[71,557]),(827652,[558,559,560,561,562,563,564]),(827716,[]),(827780,[]),(827844,[565,566]),(827653,[567,568,569,570,571,572,573]),(827717,[552,555]),(827781,[574,575]),(827845,[576,577]),(827741,[552,578]),(827869,[555,579]),(893633,[1]),(893329,[1,73]),(893187,[209,210]),(893379,[]),(893188,[580,581,582,583,584,585,586])]
def block7x16 : List Node := [(893252,[587,588]),(893316,[]),(893380,[]),(893260,[580]),(893388,[589]),(893812,[76,442,540]),(893876,[77,590]),(893189,[591,592,593,594]),(893253,[]),(893317,[595,596]),(893381,[597]),(893261,[78,591,598]),(893389,[599]),(893277,[78,594,597]),(893405,[600]),(893190,[80,437,441,590,601,602]),(893382,[]),(959176,[14,222]),(959056,[81]),(958552,[0,38,603,604]),(959064,[]),(958808,[16,69,605,606]),(958680,[0,38,211,607,608,609]),(959192,[13,211])]
def block7x17 : List Node := [(958936,[69,226,610,611]),(959008,[612,613,614,615,616,617]),(959072,[]),(959136,[618,619,620,621]),(959200,[558]),(959016,[549,622,623]),(958568,[90,305,624,625]),(959080,[603,609,626,627]),(958824,[84,549,605,610]),(959144,[548,628,629]),(958696,[91,306,630,631,632,633]),(959208,[567,630,634,635,636,637]),(958952,[85,548,606,611]),(959088,[]),(959216,[86,397,519]),(959185,[556]),(958929,[307,557]),(958796,[]),(958924,[558,638,639]),(958797,[87,630]),(958925,[567,640]),(958813,[87,603,626,636,641]),(958941,[609,627,637,642,643]),(1024600,[])]
def block7x18 : List Node := [(1024728,[]),(1024544,[580,644,645,646,647,648,649]),(1024608,[]),(1024672,[]),(1024736,[]),(1024552,[591,650,651,652,653,654,655]),(1024616,[]),(1024680,[]),(1024744,[656,657]),(1024624,[]),(1024752,[]),(1024349,[]),(1024477,[]),(820936,[8,206,658,659]),(820680,[1,660,661,662]),(820944,[]),(820688,[1,660]),(820784,[663,664,665]),(820848,[]),(820912,[666,667,668,669]),(820976,[]),(820305,[670,671]),(820817,[672]),(820561,[673])]
def block7x19 : List Node := [(820547,[0,291]),(820611,[0,9]),(820484,[674,675]),(820548,[]),(820612,[676,677]),(820676,[]),(820556,[]),(820684,[676,677,678]),(820485,[679,680,681,682]),(820549,[31,683]),(820613,[31,684]),(820677,[685]),(820557,[680,685]),(820685,[683,684,686]),(886320,[687,688,689]),(886384,[]),(886448,[]),(886512,[]),(886465,[1,660]),(886161,[1,660]),(886385,[687,690]),(886449,[691]),(886019,[38,212,214]),(886211,[38,184])]
def block7x20 : List Node := [(886020,[]),(886084,[692,693]),(886148,[694,695,696,697,698]),(886212,[]),(886021,[243,699,700]),(886085,[]),(886149,[701,702,703]),(886213,[243,704]),(886093,[699,700,704,705]),(886221,[]),(952008,[660]),(951888,[660]),(951384,[58,661,706,707,708,709,710,711]),(951896,[0,58,293]),(951640,[8,661,712,713]),(951512,[215,393,714,715]),(952024,[0,6,215,374]),(951768,[206,716,717]),(951840,[676,718,719,720,721]),(951904,[]),(951968,[722,723,724,725,726,727]),(952032,[]),(951848,[659,684,728,729]),(951400,[216,375,662,730,731,732,733,734])]
def block7x21 : List Node := [(951912,[31,730,735]),(951656,[659,662,712,716]),(951976,[658,736,737]),(951528,[217,376,738,739]),(952040,[31,679,738]),(951784,[658,713,717]),(951856,[740,741,742,743,744,745]),(951920,[]),(951984,[746,747,748,749]),(952048,[663]),(952017,[672,707,732]),(951761,[673]),(951921,[708,733]),(951985,[663,709,734,750]),(951629,[710,714,730,738]),(951757,[679,711,715,735]),(1017432,[38,185]),(1017560,[38,218,219]),(1017376,[]),(1017440,[]),(1017504,[]),(1017568,[694,751,752]),(1017384,[699,753,754]),(1017448,[243,755])]
def block7x22 : List Node := [(1017512,[756,757]),(1017576,[243,701,758]),(1017392,[687,759,760]),(1017456,[]),(1017520,[761,762]),(1017584,[]),(1017164,[694]),(1017292,[]),(1017165,[701,755,758]),(1017293,[]),(829128,[763,764]),(828872,[1,765,766]),(829136,[]),(828880,[1]),(829040,[]),(829168,[]),(829009,[767,768]),(828753,[769]),(828483,[72,766,768,770,771,772]),(828995,[13,766]),(828739,[0,72,297]),(828547,[221,607,773,774]),(829059,[209]),(828803,[0,16,221,377])]
def block7x23 : List Node := [(828676,[775,776,777,778,779,780,781]),(828740,[]),(828804,[]),(828868,[782,783]),(828677,[784,785,786,787,788,789,790,791]),(828741,[31,792]),(828805,[31,793]),(828869,[794,795,796]),(828749,[771,773,789,796]),(828877,[772,774,792,793]),(894657,[1]),(894353,[1]),(894211,[38,222,223]),(894403,[38,199]),(894212,[797,798,799]),(894276,[]),(894340,[]),(894404,[]),(894284,[797]),(894412,[]),(894213,[243,800,801]),(894277,[]),(894341,[802]),(894405,[243,803])]
def block7x24 : List Node := [(894285,[800,801,803]),(894413,[]),(894214,[687,690]),(894406,[]),(960200,[13,209]),(960080,[]),(960088,[0,298]),(960216,[0,14]),(960032,[804,805]),(960096,[]),(960160,[806,807]),(960224,[775]),(960040,[764,793]),(959592,[224,378,691,750,765,808,809,810,811,812]),(960104,[31,808,813]),(959848,[764,765]),(960168,[763]),(959720,[225,379,814,815]),(960232,[31,784,814]),(959976,[763]),(960112,[]),(960240,[663]),(960209,[767,810]),(959953,[769])]
def block7x25 : List Node := [(959820,[811]),(959948,[775,812,816]),(959821,[808,814]),(959949,[784,813]),(1025624,[38,200]),(1025752,[38,226,227]),(1025568,[797,817,818,819,820,821,822]),(1025632,[]),(1025696,[]),(1025760,[]),(1025576,[800,823,824,825,826,827,828]),(1025640,[243,829]),(1025704,[]),(1025768,[243,802,830]),(1025648,[]),(1025776,[]),(1025357,[802,829,830]),(1025485,[]),(789192,[]),(788936,[1]),(789200,[29,236]),(788944,[1,831]),(788568,[0,38,832,833]),(789080,[])]
def block7x26 : List Node := [(788824,[24,834,835,836,837]),(788696,[0,38,838,839]),(789208,[]),(788952,[228,840,841,842,843]),(789024,[844,845,846,847,848]),(788576,[103,308,849,850]),(789088,[832,839,851,852]),(788832,[834,840,844,853,854]),(789152,[855,856,857,858,859]),(788704,[104,309,860,861]),(789216,[862,863,864,865]),(788960,[835,841,855,866,867]),(788584,[105,310,868,869]),(789096,[]),(788840,[413,836,842,853,866]),(788712,[106,311,831,870,871,872]),(789224,[]),(788968,[443,831,837,843,854,867]),(789104,[]),(789232,[]),(789073,[873]),(788817,[870,874]),(788828,[832,851,864,868,871,875]),(788956,[839,852,865,869,872,876])]
def block7x27 : List Node := [(854576,[580,877,878]),(854704,[]),(854721,[1]),(854417,[1]),(854275,[]),(854467,[]),(854276,[879,880]),(854340,[]),(854404,[881,882,883,884,885,886]),(854468,[]),(854364,[887]),(854492,[]),(854277,[]),(854469,[446,541,888,889,890,891]),(920264,[24,228,413,443,844,855]),(920144,[]),(920152,[]),(920280,[]),(920096,[892,893]),(920160,[894]),(920224,[]),(920288,[895,896,897]),(920168,[]),(920296,[])]
def block7x28 : List Node := [(920176,[]),(920304,[]),(920273,[312,873]),(920017,[874]),(919900,[894,897]),(920028,[]),(985176,[0,38,422,542,589,639,898,899]),(985688,[]),(985432,[29]),(985304,[0,38,900,901]),(985816,[]),(985560,[236]),(985704,[418,421]),(985832,[]),(985712,[]),(985840,[558,638]),(985348,[902,903]),(985412,[898,901]),(985476,[904,905]),(985540,[906,907,908,909]),(985436,[898,910,911]),(985564,[901,912]),(797384,[]),(797128,[1])]
def block7x29 : List Node := [(797392,[]),(797136,[1,913]),(797272,[0,272]),(797400,[0,29]),(797216,[914,915]),(796768,[238,380,913,916,917,918]),(797280,[31,916,919]),(797024,[913,914]),(797344,[920]),(796896,[239,381,921,922]),(797408,[31,921,923,924]),(797152,[920]),(797288,[]),(797416,[]),(797296,[]),(797424,[]),(797265,[925]),(797009,[918,926]),(797012,[916,921]),(797140,[919,923,924]),(862768,[797,927,928]),(862896,[]),(862913,[1]),(862609,[1])]
def block7x30 : List Node := [(862467,[38,228,240]),(862659,[38,95]),(862468,[243,929,930]),(862532,[931,932]),(862596,[933]),(862660,[243,934]),(862548,[929,930,934]),(862676,[]),(862469,[]),(862661,[694,935,936,937,938]),(928456,[914,920]),(928336,[]),(928344,[38,100]),(928472,[38,236,241]),(928288,[929]),(928352,[243,939]),(928416,[940,941,942,943]),(928480,[243,933,944]),(928360,[]),(928488,[]),(928368,[]),(928496,[]),(928465,[925]),(928209,[926])]
def block7x31 : List Node := [(928084,[933,939,944]),(928212,[]),(993880,[0,276]),(994008,[0,24,382]),(993896,[676,678]),(994024,[]),(993904,[]),(994032,[775,816]),(993540,[923,945]),(993604,[31,946]),(993668,[31,915]),(993732,[947]),(993620,[945,947]),(993748,[915,946]),(813768,[]),(813512,[1,948]),(813776,[923,933,949]),(813520,[1,948,950]),(813656,[108,314]),(813784,[951,952]),(813152,[31,108,243,950,953,954]),(813664,[]),(813408,[915,950,955]),(813280,[31,243,314,956])]
def block7x32 : List Node := [(813792,[]),(813536,[929,957]),(813608,[958,959,960]),(813672,[]),(813736,[961,962,963,964,965]),(813800,[]),(813616,[966,967,968,969,970,971,972,973]),(813680,[974]),(813744,[975,976,977]),(813808,[]),(813137,[110,315,955,957,974,977,978,979]),(813649,[980,981,982]),(813393,[953,983]),(813410,[949,980,984]),(813538,[981,985]),(879128,[855,986,987]),(879256,[]),(879136,[920,988]),(879264,[]),(879144,[989,990]),(879208,[991,992]),(879272,[993,994,995,996,997]),(879336,[998]),(879152,[999,1000,1001,1002,1003,1004,1005,1006,1007,1008])]
def block7x33 : List Node := [(879216,[]),(879280,[]),(879344,[1009]),(879297,[1,948,1010]),(878993,[1,948]),(879209,[989,1011,1012,1013]),(879273,[1014,1015]),(879217,[1005,1006,1016,1017]),(879281,[977,1018]),(879194,[111,855,1019]),(879258,[1020]),(878690,[111,916,947,949,990,998,1008,1009,1010,1013,1015,1017,1018,1021,1022,1023]),(879202,[920,947,988,1024]),(878946,[980,1010]),(879266,[1025]),(879074,[981,1025]),(879146,[1026,1027]),(879338,[993,1028]),(879218,[1007,1029]),(879282,[977,1030]),(944840,[915,929,948]),(944720,[948,1025]),(944728,[316]),(944856,[317,1031,1032])]
def block7x34 : List Node := [(944736,[]),(944864,[]),(944680,[]),(944744,[]),(944808,[993,1033,1034,1035,1036]),(944872,[958]),(944688,[1007,1037,1038,1039,1040,1041,1042]),(944752,[]),(944816,[]),(944880,[966]),(944849,[982]),(944593,[983]),(944745,[1043]),(944809,[958]),(944753,[]),(944817,[966]),(944482,[1025]),(944610,[]),(1010264,[112,319]),(1010392,[844,1044,1045]),(1009760,[31,112,243,1046,1047,1048]),(1010272,[]),(1010016,[923,949]),(1009888,[31,243,319,922,1049,1050])]
def block7x35 : List Node := [(1010400,[914,1049]),(1010144,[933,949]),(1010216,[989,1051,1052,1053]),(1010280,[961]),(1010344,[1054,1055,1056,1057,1058,1059]),(1010408,[1060]),(1010224,[1005,1061,1062,1063,1064,1065,1066,1067]),(1010288,[]),(1010352,[1068,1069]),(1010416,[967,1070]),(1010266,[114]),(1010330,[844,1071]),(1009762,[114,1010,1025,1053,1060,1067,1070,1072,1073,1074]),(1010274,[945,1049]),(1010018,[985,1010]),(1010338,[914,949]),(1010146,[949,984]),(1010218,[961,1046,1075]),(1010410,[1047]),(1010290,[]),(1010354,[967,1076]),(821960,[418,446,676,694,961,993]),(821704,[1]),(821968,[])]
def block7x36 : List Node := [(821712,[1]),(821848,[]),(821976,[1077,1078]),(821856,[]),(821984,[]),(821864,[1079]),(821992,[1080,1081,1082]),(821808,[1083,1084,1085,1086,1087,1088,1089]),(821872,[]),(821936,[1090]),(822000,[]),(821841,[1091]),(821585,[1092]),(821605,[1079,1082]),(821733,[]),(886832,[115,320,1093,1094,1095,1096,1097,1098,1099,1100]),(887344,[1094,1101,1102,1103,1104,1105]),(887088,[1106]),(887408,[1106]),(886960,[116,321,1011,1043,1107,1108,1109,1110]),(887472,[1108,1111]),(887216,[1112]),(887536,[1112]),(887489,[1])]
def block7x37 : List Node := [(887185,[1,1113]),(887345,[1108,1114,1115,1116]),(887537,[117,451,543,1111]),(887410,[1101]),(887474,[118,540,1094,1116,1117,1118]),(887043,[119,443,452,1119,1120]),(887235,[120]),(887044,[]),(887236,[]),(887045,[989,1012,1121,1122,1123]),(887237,[1124]),(887141,[1013,1099,1109,1123,1124]),(887269,[1100,1110]),(953032,[]),(952912,[1106,1112]),(952408,[1113,1125,1126,1127,1128,1129]),(952920,[121,123,323,324]),(952664,[418,1113,1130,1131,1132,1133]),(952536,[1134,1135,1136,1137]),(953048,[124,325,1138,1139]),(952792,[446,1140,1141,1142,1143]),(952416,[121,1144,1145,1146]),(952928,[]),(952672,[676,1130,1140,1147,1148])]
def block7x38 : List Node := [(952544,[323,1149,1150,1151]),(953056,[]),(952800,[694,1131,1141,1152,1153]),(952424,[125,326,1154,1155]),(952936,[1145,1151,1156,1157]),(952680,[961,1132,1142,1147,1152]),(952552,[126,327,1014,1158,1159,1160]),(953064,[958,1014,1161,1162,1163,1164]),(952808,[993,1133,1143,1148,1153]),(952880,[1101,1165,1166,1167,1168,1169,1170]),(952944,[127,1090]),(953008,[1171,1172,1173,1174,1175,1176]),(953072,[]),(953041,[1091]),(952785,[1092,1127]),(952881,[1090,1177,1178]),(953073,[128]),(952677,[1015,1128,1136,1145,1156,1163,1179]),(952805,[1129,1137,1151,1157,1164,1180]),(1018456,[]),(1018584,[413,544,1181,1182,1183,1184]),(1018464,[]),(1018592,[1185,1186]),(1018416,[1187,1188,1189,1190])]
def block7x39 : List Node := [(1018480,[]),(1018544,[1111]),(1018608,[1083]),(1018482,[]),(1018546,[1083]),(1018181,[]),(1018245,[1191,1192]),(1018213,[998,1053]),(1018341,[]),(830152,[]),(829896,[1,1193]),(830160,[]),(829904,[1]),(829528,[1194,1195,1196,1197]),(830040,[129,131,328,335]),(829784,[558,1198,1199,1200,1201,1202,1203]),(829656,[1204,1205,1206,1207]),(830168,[132,329,1208,1209]),(829912,[580,1210,1211,1212,1213,1214,1215]),(829536,[129,1216,1217,1218]),(830048,[]),(829792,[775,1198,1210,1219,1220,1221,1222]),(829664,[335,1223,1224,1225]),(830176,[])]
def block7x40 : List Node := [(829920,[797,1199,1211,1226,1227,1228,1229]),(829544,[133,330,1115,1178,1193,1230,1231,1232]),(830056,[1217,1225,1233,1234]),(829800,[967,1193,1200,1212,1219,1226,1235,1236]),(829672,[134,331,1237,1238]),(830184,[1239,1240,1241,1242]),(829928,[1007,1201,1213,1220,1227,1243,1244]),(829552,[135,332,1093,1245,1246,1247]),(830064,[1112,1245]),(829808,[1083,1202,1214,1221,1228,1235,1243]),(829680,[136,333,1114,1248,1249,1250]),(830192,[1090,1114,1177]),(829936,[1101,1203,1215,1222,1229,1236,1244]),(830033,[1232,1251]),(829777,[1252]),(829797,[1196,1206,1217,1233,1241,1246,1249,1253]),(829925,[1197,1207,1225,1234,1242,1247,1250,1254]),(829718,[1112,1255]),(829846,[1116,1245,1256]),(895681,[1]),(895377,[1]),(895235,[1257,1258]),(895427,[]),(895236,[])]
def block7x41 : List Node := [(895428,[]),(895237,[1005,1016,1259,1260,1261]),(895429,[1262]),(895333,[1017,1261,1262]),(895461,[]),(895238,[]),(895430,[]),(961224,[558,580,775,797,967,1007,1083,1101]),(961104,[]),(961112,[]),(961240,[1263,1264]),(961120,[]),(961248,[]),(961128,[1265]),(961256,[966,1266,1267,1268]),(961136,[1106]),(961264,[]),(961233,[1251]),(960977,[1252]),(960869,[1018,1265,1268]),(960997,[]),(960790,[]),(960918,[1106,1269]),(1026648,[137])]
def block7x42 : List Node := [(1026776,[138,1270,1271,1272,1273]),(1026656,[]),(1026784,[1274,1275]),(1026672,[]),(1026800,[1111]),(1026373,[]),(1026437,[1276,1277]),(1026405,[1009,1067]),(1026533,[]),(790216,[33,247]),(789960,[1]),(790224,[35,248]),(789968,[1]),(789592,[0,31,38,243]),(790104,[]),(789848,[30]),(789720,[0,31,38,243]),(790232,[]),(789976,[242]),(790120,[]),(790248,[]),(790128,[]),(790256,[]),(790097,[159,1278])]
def block7x43 : List Node := [(789841,[1279,1280]),(789849,[1279,1281]),(789977,[1282]),(789828,[]),(789892,[]),(855576,[5]),(855384,[5,156,1283]),(855704,[153]),(855512,[153,281,1284]),(855592,[1285,1286]),(855720,[384,456,545,1287,1288]),(855600,[591,598,1289,1290]),(855728,[548,1291,1292]),(855745,[1]),(855441,[1]),(855385,[5,153,1279,1283]),(855513,[5,153,1284]),(855593,[142,1293]),(855785,[143,384]),(855601,[144,1294,1295,1296]),(855793,[145,548,1297]),(855300,[855,1019,1298,1299]),(855492,[1300,1301]),(921288,[30,242])]
def block7x44 : List Node := [(921168,[5,153]),(920664,[31,147,153,243,1020,1071,1302,1303,1304,1305]),(921176,[]),(920920,[33]),(920792,[5,31,155,243]),(921304,[]),(921048,[247]),(921184,[]),(921312,[844]),(921192,[385]),(921320,[]),(921200,[549]),(921328,[]),(921297,[1278]),(921041,[1280]),(920921,[1282]),(921049,[1281]),(921129,[385,1302,1306]),(921321,[1303]),(921137,[549,1304,1307,1308]),(921329,[1305]),(986200,[0,38,139,153,433,546,599,640]),(986712,[]),(986456,[35])]
def block7x45 : List Node := [(986328,[0,4,5,38]),(986840,[]),(986584,[248]),(986728,[427,432]),(986856,[]),(986736,[]),(986864,[567]),(986457,[4,153,1309]),(986585,[5,139,1310]),(986436,[]),(986500,[]),(798408,[31]),(798152,[1,1311]),(797904,[5,31,155,1312]),(798416,[1312]),(798160,[1,1311]),(798296,[0,5,278]),(798424,[0,35]),(798312,[]),(798440,[1313]),(798320,[]),(798448,[1314]),(797777,[680,789,945,1313,1314,1315,1316,1317]),(798289,[1312,1318])]
def block7x46 : List Node := [(798033,[1319]),(798020,[1317]),(798084,[]),(339744,[685,1320,1321,1322]),(339808,[704,1320]),(339872,[730,1321,1323,1324,1325]),(339936,[755,1326,1327]),(339752,[796,1328,1329,1330,1331]),(339816,[803]),(339880,[808,1328,1332]),(339944,[829]),(339649,[31,243,685,796,947,1333,1334,1335]),(339905,[]),(339489,[142,1053,1336,1337,1338,1339,1340,1341,1342,1343,1344,1345,1346]),(339745,[1337,1347,1348,1349]),(339809,[1336]),(339873,[1321,1350,1351,1352]),(339681,[143,685,730,998,1321,1322,1325,1337,1353,1354,1355,1356,1357,1358]),(339937,[1337]),(339497,[144,1067,1340,1359,1360,1361,1362,1363,1364,1365,1366,1367,1368,1369,1370,1371,1372,1373]),(339753,[1360,1374,1375,1376,1377,1378,1379,1380,1381]),(339817,[1359,1379]),(339881,[1328,1382]),(339689,[145,796,808,1009,1328,1329,1332,1353,1360,1383,1384,1385])]
def block7x47 : List Node := [(339945,[1360]),(339714,[147,1386]),(339778,[146,249,1386,1387,1388]),(339842,[153,263,1389]),(339394,[4,5,146,153,460,521,887,911,1023,1074,1283,1309,1342,1357,1369,1384]),(339906,[146,1389]),(339715,[916,949,1021]),(339779,[934,1390,1391]),(339843,[939,1392,1393,1394,1395]),(339907,[947,949,1022]),(339756,[1340,1353,1396,1397,1398,1399]),(339820,[1355,1400,1401]),(339884,[1356,1402,1403,1404,1405]),(339948,[1406,1407]),(863784,[699,705]),(863912,[658,701,1408,1409]),(863792,[800,1410,1411]),(863920,[763,802]),(863937,[1,1311]),(863633,[1,1311]),(863785,[680,1412,1413]),(863977,[658,685,1414]),(863793,[789,1415,1416,1417]),(863985,[763,796,1418])]
def block7x48 : List Node := [(863491,[38,242,251]),(863683,[38,150,247,271]),(863492,[920,929,1024]),(863684,[933]),(929480,[243,1311]),(928848,[147,153,243,949,1025,1312,1321,1328,1336,1359]),(929360,[1311,1312]),(929368,[38,153,154]),(929496,[38,248,252]),(929376,[]),(929504,[914]),(929384,[659]),(929512,[]),(929392,[764]),(929520,[]),(929489,[1312,1318]),(929233,[1319]),(929321,[659,1321,1419]),(929513,[1336]),(929329,[764,1328,1420,1421]),(929521,[1359]),(470800,[5,32,1422]),(470608,[5,139,153,289,436,547,600,642,1284,1310]),(470864,[289,1422])]
def block7x49 : List Node := [(470928,[289,367,1423]),(470992,[155,1423]),(470816,[683,685,1424]),(470880,[1424]),(470944,[735,1425,1426]),(471008,[1333]),(470824,[792,796,1427,1428]),(470888,[]),(470952,[813]),(471016,[1334]),(470817,[1321,1350,1429,1430]),(470881,[]),(470945,[1347,1431,1432]),(471009,[1336]),(470825,[1328,1382,1433,1434,1435,1436,1437,1438]),(470889,[]),(470953,[1374]),(471017,[1359]),(470787,[919]),(470851,[1335]),(470915,[]),(470979,[946,947]),(470828,[1439,1440,1441,1442]),(470892,[])]
def block7x50 : List Node := [(470956,[1443,1444]),(471020,[]),(994904,[0,33,37,290]),(995032,[0,30,383]),(994920,[684,686]),(995048,[679,1333]),(994928,[793]),(995056,[784,1334]),(994628,[923,1335]),(994692,[915]),(822984,[427,456,684,701]),(822728,[1,1445,1446]),(822992,[1336]),(822736,[1,1337]),(822872,[161,337]),(823000,[385,1447,1448]),(822368,[31,161,243,1026,1075,1449]),(822880,[]),(822624,[679,1321,1450,1451]),(822496,[31,243,337,739,1412,1452]),(823008,[659,1412]),(822752,[699,1321,1453,1454]),(822832,[1340,1455,1456,1457,1458,1459,1460,1461]),(822896,[])]
def block7x51 : List Node := [(822960,[1462,1463,1464,1465]),(823024,[1341]),(822865,[1466]),(822609,[1467]),(822341,[163,338,1293,1306,1343,1348,1413,1419,1429]),(822853,[958,1344,1450,1453]),(822597,[1345]),(822405,[164,339,1027,1160,1349,1430]),(822917,[989,1346,1451,1454]),(822661,[961,1027]),(888368,[1468,1469,1470,1471,1472]),(888432,[]),(888496,[]),(888560,[]),(888513,[1]),(888209,[1]),(888434,[1468]),(888498,[]),(888067,[165,1473,1474]),(888259,[166]),(888068,[]),(888260,[]),(888069,[]),(888261,[])]
def block7x52 : List Node := [(954056,[679,699,958,989,1321]),(953936,[]),(953432,[1351,1431,1445,1475,1476,1477]),(953944,[167,169,341,342]),(953688,[427,1445,1478,1479]),(953560,[1352,1432,1480,1481]),(954072,[170,343,1482,1483]),(953816,[456,1484,1485]),(953440,[31,167,243,1446,1486,1487]),(953952,[]),(953696,[684,1446,1478,1484]),(953568,[31,243,341,1488]),(954080,[]),(953824,[701,1479,1485]),(953960,[]),(954088,[]),(953904,[1468,1489,1490,1491,1492,1493,1494]),(953968,[]),(954032,[1495,1496,1497,1498]),(954096,[]),(954065,[1466,1477,1486]),(953809,[1467]),(1019480,[344]),(1019608,[345,384,1499,1500])]
def block7x53 : List Node := [(1019488,[]),(1019616,[658,1414]),(1019440,[1353,1501,1502,1503,1504]),(1019504,[]),(1019568,[1505,1506]),(1019632,[1354,1455]),(1019506,[1355]),(1019570,[1356,1455]),(1019205,[1358]),(1019269,[993,1028,1507,1508]),(831176,[793,802]),(830920,[1,1509,1510]),(831184,[1359]),(830928,[1,1360]),(830552,[1375,1433,1511,1512]),(831064,[171,173,346,351]),(830808,[567,1363,1513,1514,1515,1516,1517,1518]),(830680,[631,1294,1376,1434,1519,1520]),(831192,[174,347,549,1294,1521,1522]),(830936,[591,1364,1523,1524,1525,1526,1527,1528]),(830560,[31,171,243,1529]),(831072,[]),(830816,[784,1328,1513,1523,1530,1531,1532,1533]),(830688,[31,243,351,815,1415,1534])]
def block7x54 : List Node := [(831200,[764,1415]),(830944,[800,1328,1514,1524,1535,1536,1537,1538]),(830576,[175,348,1377,1435]),(831088,[]),(830832,[1365,1455,1515,1525,1530,1535,1539,1540]),(830704,[176,349,1295,1307,1366,1378,1416,1420,1436]),(831216,[1367]),(830960,[1368,1468,1516,1526,1531,1536,1541,1542]),(831057,[1543,1544]),(830801,[1379,1545]),(830533,[177,352,1296,1308,1370,1380,1417,1421,1437,1510,1544]),(831045,[966,1371,1510,1517,1527,1532,1537,1539,1541]),(830789,[1372]),(830597,[178,353,1381,1438]),(831109,[1005,1373,1518,1528,1533,1538,1540,1542]),(830853,[]),(896705,[1]),(896401,[1]),(896259,[1546,1547]),(896451,[]),(896260,[]),(896452,[]),(896261,[1007,1029,1548,1549]),(896453,[])]
def block7x55 : List Node := [(896262,[1550,1551]),(896454,[]),(962248,[567,591,784,800,966,1005,1328,1455,1468]),(962128,[]),(962136,[179,355]),(962264,[1552,1553]),(961632,[31,179,243,1030,1076,1509,1554,1555]),(962144,[]),(961888,[793,1509]),(961760,[31,243,355,1556]),(962272,[]),(962016,[802]),(962152,[]),(962280,[967]),(962160,[]),(962288,[]),(962257,[1543,1554]),(962001,[1545]),(1027672,[181]),(1027800,[182,548,1297,1557,1558]),(1027680,[]),(1027808,[763,1418]),(1027696,[]),(1027824,[1383,1559,1560])]
def block7x56 : List Node := [(1027397,[1385]),(1027461,[]),(832200,[1090,1111]),(831944,[1]),(832208,[]),(831952,[1]),(832081,[1561]),(831825,[1562]),(831555,[1398,1441,1563,1564]),(832067,[397,1565,1566]),(831811,[189,191,357,358]),(831619,[1399,1442,1567,1568,1569,1570]),(832131,[437,1571,1572]),(831875,[192,359,1573,1574,1575,1576]),(831556,[189,1396,1577,1578]),(832068,[663,1565,1571]),(831812,[]),(831620,[357,1440,1579,1580,1581,1582,1583]),(832132,[687,1566,1572,1584]),(831876,[1585,1586]),(831813,[1112,1255]),(831877,[]),(831814,[1396,1440]),(831878,[1587,1588])]
def block7x57 : List Node := [(897729,[1]),(897425,[1]),(897283,[193,1589,1590]),(897475,[194]),(897284,[]),(897476,[]),(897285,[1101]),(897477,[]),(897286,[1400,1468,1591,1592,1593,1594]),(897478,[1401]),(963272,[397,437,663,687]),(963152,[]),(963160,[1118]),(963288,[1595,1596]),(963168,[]),(963296,[1597,1598]),(962664,[195,360,1107,1256,1404,1443]),(963176,[1106,1256,1269]),(962920,[1090]),(962792,[196,361,1117,1248,1405,1444,1599,1600,1601,1602,1603,1604]),(963304,[1083,1117,1605,1606,1607,1608,1609,1610]),(963048,[1111]),(963184,[1402]),(963312,[1403,1455,1611,1612,1613,1614])]
def block7x58 : List Node := [(963281,[1561]),(963025,[1562]),(1028696,[197]),(1028824,[198,1615,1616]),(1028704,[]),(1028832,[]),(1028712,[]),(1028840,[]),(1028720,[1406]),(1028848,[1407,1617,1618])]
def block8x0 : List Node := [(776,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25]),(328,[2,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89]),(840,[0,3,13,14,15,26,27,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127]),(904,[1,91,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154]),(456,[26,27,129,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212]),(968,[4,26,27,90,128,130,147,148,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244]),(800,[5,28,29,92,139,149,173,245,246,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275]),(864,[30,121,174,223,245,247,259,260,261,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299]),(928,[7,31,141,175,246,281,300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,330]),(992,[32,33,93,122,150,176,221,248,280,300,301,324,325,326,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,347,348,349,350,351,352,353,354]),(808,[9,34,143,177,255,320,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376,377,378]),(872,[35,36,94,125,151,178,227,277,282,327,343,355,357,367,368,379,380,381,382,383,384,385,386,387,388,389,390,391,392,393,394,395,396,397,398,399,400]),(936,[11,37,38,95,145,152,179,257,283,322,328,356,380,401,402,403,404,405,406,407,408,409,410,411,412,413,414,415,416,417,418,419,420,421,422,423,424,425,426,427,428,429,430]),(1000,[39,126,180,225,279,341,358,379,401,402,423,424,431,432,433,434,435,436,437,438,439,440,441,442,443,444]),(801,[5,96,221,229,445,446,447,448,449,450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,467,468,469]),(865,[97,121,141,230,445,447,453,454,455,470,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,488,489]),(929,[7,98,223,231,446,475,490,491,492,493,494,495,496,497,498,499,500,501,502,503,504,505,506,507,508,509,510,511,512,513,514,515,516,517,518,519]),(993,[99,122,139,232,448,474,490,491,514,515,520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,535,536,537]),(809,[9,100,225,233,449,510,538,539,540,541,542,543,544,545,546,547,548,549,550,551,552,553,554,555,556,557,558,559,560,561]),(873,[101,125,145,234,471,476,516,532,538,540,544,545,562,563,564,565,566,567,568,569,570,571,572,573,574,575,576,577,578,579]),(937,[11,102,227,235,451,477,512,517,539,563,580,581,582,583,584,585,586,587,588,589,590,591,592,593,594,595,596,597,598,599,600,601,602,603]),(1001,[103,126,143,236,473,530,541,562,580,581,598,599,604,605,606,607,608,609,610,611,612,613,614,615,616,617]),(770,[16,44,131,181,262,308,369,409,618,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,639,640,641,642,643,644,645,646,647]),(834,[45,105,182,215,266,287,335,345,384,387,425,435,618,620,644,645,648,649,650,651,652,653,654,655,656,657,658,659,660,661])]
def block8x1 : List Node := [(898,[46,106,183,213,288,333,385,433,619,651,662,663,664,665,666,667,668,669,670,671,672,673,674,675,676,677]),(962,[19,47,133,184,265,267,310,346,372,388,411,426,621,650,662,663,674,675,678,679,680,681,682,683,684,685,686,687,688,689,690,691,692,693]),(778,[16,108,213,237,458,498,552,584,694,695,696,697,698,699,700,701,702,703,704,705,706,707,708,709,710,711,712,713,714,715]),(842,[105,109,133,238,462,481,524,534,567,570,600,608,694,696,712,713,716,717,718,719,720,721,722,723,724,725,726,727,728,729]),(906,[106,110,131,239,482,522,568,606,695,719,730,731,732,733,734,735,736,737,738,739,740,741,742,743,744,745]),(970,[19,111,215,240,461,463,500,535,555,571,586,601,697,718,730,731,742,743,746,747,748,749,750,751,752,753,754,755,756,757]),(794,[48,185,628,666,700,734,758,759,760,761,762,763,764,765,766,767,768,769,770,771,772,773,774,775,776,777,778,779,780,781,782]),(858,[49,186,655,691,723,755,758,760,778,779,780,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797,798,799,800,801,802,803,804,805,806,807,808,809,810,811]),(922,[50,187,632,668,704,736,759,796,812,813,814,815,816,817,818,819,820,821,822,823,824,825,826,827,828,829,830,831,832,833]),(986,[51,188,656,688,724,752,761,795,812,813,826,827,834,835,836,837,838,839,840,841,842,843,844,845,846,847,848,849,850,851,852,853,854,855,856,857,858,859,860]),(802,[52,189,262,333,458,522,770,818,861,862,863,864,865,866,867,868,869,870,871,872,873,874,875,876,877,878]),(866,[53,190,287,290,310,347,389,481,500,788,797,828,844,861,863,875,876,879,880,881,882,883,884,885,886,887,888,889,890,891,892,893,894,895,896,897,898,899,900]),(930,[54,191,288,308,390,482,498,772,798,820,829,862,888,901,902,903,904,905,906,907,908,909,910,911,912,913,914,915,916,917,918,919,920,921,922,923,924,925,926,927,928,929,930]),(994,[55,192,265,291,335,348,461,524,790,842,864,887,901,902,925,926,931,932,933,934,935,936,937,938,939,940,941,942,943,944]),(810,[56,193,369,433,552,606,774,822,871,889,921,927,945,946,947,948,949,950,951,952,953,954,955,956,957,958,959,960,961,962,963,964,965,966,967,968,969,970,971,972,973,974,975,976,977,978]),(874,[57,194,292,349,384,411,567,586,792,799,830,848,882,937,945,947,973,974,979,980,981,982,983,984,985,986,987,988,989,990]),(938,[58,195,385,409,568,584,776,800,824,831,873,923,946,980,991,992,993,994,995,996,997,998,999,1000,1001,1002,1003,1004,1005,1006]),(1002,[59,196,293,350,372,435,555,608,794,846,886,890,928,935,948,979,991,992,1001,1002,1007,1008,1009,1010,1011,1012,1013,1014,1015,1016]),(771,[20,66,135,197,268,312,373,413,628,688,1017,1018,1019,1020,1021,1022,1023,1024,1025,1026,1027,1028,1029,1030,1031,1032,1033,1034,1035,1036]),(835,[61,67,113,162,198,219,272,295,339,351,392,395,427,439,655,668,801,850,1017,1019,1031,1032,1037,1038,1039,1040,1041,1042,1043,1044,1045,1046,1047,1048,1049,1050,1051,1052,1053,1054]),(899,[68,114,199,217,296,337,393,437,656,666,802,851,1018,1046,1055,1056,1057,1058,1059,1060,1061,1062,1063,1064,1065,1066,1067,1068,1069,1070,1071,1072,1073,1074,1075,1076]),(963,[23,69,137,200,271,273,316,352,376,396,417,428,632,691,1020,1045,1055,1056,1069,1070,1077,1078,1079,1080,1081,1082,1083,1084,1085,1086,1087,1088,1089,1090]),(779,[20,116,217,241,464,502,556,588,700,752,1091,1092,1093,1094,1095,1096,1097,1098,1099,1100,1101,1102,1103,1104,1105,1106]),(331,[61,274,298,329,353,377,397,429,443,646,658,676,692,781,803,805,832,852,854,877,899,929,943,975,987,1003,1015,1033,1047,1071,1087,1093,1107,1108,1109,1110,1111,1112,1113,1114,1115,1116,1117,1118,1119,1120,1121,1122,1123,1124,1125,1126,1127,1128,1129,1130,1131,1132,1133,1134,1135,1136,1137,1138,1139,1140,1141])]
def block8x2 : List Node := [(843,[24,113,117,137,153,242,468,485,488,518,528,536,560,573,576,602,612,616,714,723,726,736,744,756,804,853,1091,1094,1102,1103,1104,1115,1116,1142,1143,1144,1145,1146,1147,1148,1149,1150,1151,1152,1153,1154,1155]),(907,[114,118,135,243,486,526,574,610,724,734,806,855,1092,1147,1156,1157,1158,1159,1160,1161,1162,1163,1164,1165,1166,1167,1168,1169,1170,1171,1172]),(459,[162,275,299,330,354,378,398,430,444,647,659,677,693,782,807,833,856,878,900,930,944,976,988,1004,1016,1034,1048,1072,1088,1115,1116,1157,1173,1174,1175,1176,1177,1178,1179,1180,1181,1182,1183,1184,1185,1186,1187,1188,1189,1190,1191,1192,1193,1194,1195,1196,1197,1198,1199,1200,1201]),(971,[23,25,119,154,219,244,467,469,489,506,519,537,559,561,577,592,603,617,704,715,727,745,755,757,1095,1115,1116,1146,1156,1158,1167,1168,1202,1203,1204,1205,1206,1207,1208,1209]),(803,[70,201,268,337,464,526,770,808,842,857,1049,1073,1117,1118,1148,1169,1186,1210,1211,1212,1213,1214,1215,1216,1217,1218,1219,1220,1221,1222,1223,1224,1225,1226,1227,1228,1229,1230,1231,1232,1233]),(867,[71,202,295,316,485,506,788,820,1119,1187,1210,1212,1226,1227,1234,1235,1236,1237,1238,1239,1240,1241,1242,1243,1244,1245,1246,1247]),(931,[72,203,296,312,486,502,772,844,1120,1188,1211,1239,1248,1249,1250,1251,1252,1253,1254,1255,1256,1257,1258,1259,1260,1261,1262,1263,1264,1265,1266,1267,1268,1269]),(995,[73,204,271,339,467,528,790,809,818,858,1050,1074,1121,1122,1149,1170,1189,1213,1238,1248,1249,1268,1269,1270,1271,1272,1273,1274,1275,1276,1277,1278,1279,1280,1281]),(811,[74,205,373,437,556,610,774,846,1051,1075,1123,1124,1150,1171,1190,1222,1264,1282,1283,1284,1285,1286,1287,1288,1289,1290,1291,1292,1293,1294,1295,1296,1297,1298,1299,1300,1301,1302,1303,1304,1305,1306,1307,1308,1309,1310,1311]),(875,[75,206,392,417,573,592,792,810,824,859,1125,1191,1235,1276,1282,1284,1304,1305,1312,1313,1314,1315,1316,1317,1318,1319,1320,1321]),(939,[76,207,393,413,574,588,776,811,848,860,1126,1192,1224,1266,1283,1313,1322,1323,1324,1325,1326,1327,1328,1329,1330,1331,1332,1333,1334,1335,1336,1337]),(1003,[77,208,376,439,559,612,794,822,1052,1076,1127,1128,1151,1172,1193,1237,1274,1285,1312,1322,1323,1336,1337,1338,1339,1340,1341,1342,1343,1344,1345]),(812,[82,209,255,341,449,530,871,935,977,1005,1138,1198,1222,1274,1346,1347,1348,1349,1350,1351,1352,1353,1354,1355,1356,1357,1358,1359,1360,1361,1362,1363,1364,1365,1366,1367]),(876,[83,210,277,322,471,512,882,891,923,939,1139,1199,1235,1240,1266,1278,1346,1348,1350,1351,1368,1369,1370,1371,1372,1373,1374,1375,1376,1377]),(940,[84,211,257,343,451,532,873,892,937,940,978,1006,1140,1200,1224,1241,1276,1279,1347,1369,1378,1379,1380,1381,1382,1383,1384,1385,1386,1387,1388,1389,1390,1391,1392,1393]),(1004,[85,212,279,320,473,510,886,921,1141,1201,1237,1264,1349,1368,1378,1379,1392,1393,1394,1395,1396,1397,1398,1399,1400,1401])]
def block9x0 : List Node := [(0,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63])]
def blocks : Nat → List (List Node)
  | 4 => [block4x0]
  | 5 => [block5x0,block5x1,block5x2,block5x3]
  | 6 => [block6x0,block6x1,block6x2,block6x3,block6x4,block6x5,block6x6,block6x7,block6x8,block6x9,block6x10,block6x11,block6x12,block6x13,block6x14,block6x15,block6x16,block6x17,block6x18,block6x19,block6x20,block6x21,block6x22,block6x23,block6x24,block6x25,block6x26,block6x27,block6x28,block6x29,block6x30,block6x31,block6x32,block6x33,block6x34,block6x35,block6x36,block6x37,block6x38,block6x39,block6x40,block6x41,block6x42,block6x43,block6x44,block6x45,block6x46,block6x47,block6x48,block6x49,block6x50,block6x51,block6x52,block6x53,block6x54,block6x55,block6x56,block6x57,block6x58,block6x59,block6x60,block6x61,block6x62,block6x63,block6x64,block6x65,block6x66,block6x67]
  | 7 => [block7x0,block7x1,block7x2,block7x3,block7x4,block7x5,block7x6,block7x7,block7x8,block7x9,block7x10,block7x11,block7x12,block7x13,block7x14,block7x15,block7x16,block7x17,block7x18,block7x19,block7x20,block7x21,block7x22,block7x23,block7x24,block7x25,block7x26,block7x27,block7x28,block7x29,block7x30,block7x31,block7x32,block7x33,block7x34,block7x35,block7x36,block7x37,block7x38,block7x39,block7x40,block7x41,block7x42,block7x43,block7x44,block7x45,block7x46,block7x47,block7x48,block7x49,block7x50,block7x51,block7x52,block7x53,block7x54,block7x55,block7x56,block7x57,block7x58]
  | 8 => [block8x0,block8x1,block8x2]
  | 9 => [block9x0]
  | _ => []
def levelArray (k : Nat) : Array Node := (blocks k).flatten.toArray
def links (k : Nat) (refs : List Nat) (c : List Sig) :=
  refs.any fun i => if h : i<(levelArray k).size then same c (unpack (9-k) (levelArray k)[i].1) else false
def nodeTest (k : Nat) (node : Node) : Bool :=
  let ws := unpack (9-(k+1)) node.1
  decide ws.Nodup && stepOK (links k node.2) k ws

def ValidLevel (k : Nat) : Prop := ∀ n∈(blocks k).flatten, Impossible true packedTarget k (unpack (9-k) n.1).toFinset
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
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock4x0 : block4x0.all (nodeTest 3)=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem valid4 : ValidLevel 4 := by
  apply liftLevel valid3
  simp only [blocks,List.all_cons,List.all_nil,vblock4x0,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock5x0 : block5x0.all (nodeTest 4)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock5x1 : block5x1.all (nodeTest 4)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock5x2 : block5x2.all (nodeTest 4)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock5x3 : block5x3.all (nodeTest 4)=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem valid5 : ValidLevel 5 := by
  apply liftLevel valid4
  simp only [blocks,List.all_cons,List.all_nil,vblock5x0,vblock5x1,vblock5x2,vblock5x3,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x0 : block6x0.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x1 : block6x1.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x2 : block6x2.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x3 : block6x3.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x4 : block6x4.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x5 : block6x5.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x6 : block6x6.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x7 : block6x7.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x8 : block6x8.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x9 : block6x9.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x10 : block6x10.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x11 : block6x11.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x12 : block6x12.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x13 : block6x13.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x14 : block6x14.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x15 : block6x15.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x16 : block6x16.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x17 : block6x17.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x18 : block6x18.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x19 : block6x19.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x20 : block6x20.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x21 : block6x21.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x22 : block6x22.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x23 : block6x23.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x24 : block6x24.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x25 : block6x25.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x26 : block6x26.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x27 : block6x27.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x28 : block6x28.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x29 : block6x29.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x30 : block6x30.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x31 : block6x31.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x32 : block6x32.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x33 : block6x33.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x34 : block6x34.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x35 : block6x35.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x36 : block6x36.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x37 : block6x37.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x38 : block6x38.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x39 : block6x39.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x40 : block6x40.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x41 : block6x41.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x42 : block6x42.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x43 : block6x43.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x44 : block6x44.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x45 : block6x45.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x46 : block6x46.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x47 : block6x47.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x48 : block6x48.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x49 : block6x49.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x50 : block6x50.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x51 : block6x51.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x52 : block6x52.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x53 : block6x53.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x54 : block6x54.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x55 : block6x55.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x56 : block6x56.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x57 : block6x57.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x58 : block6x58.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x59 : block6x59.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x60 : block6x60.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x61 : block6x61.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x62 : block6x62.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x63 : block6x63.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x64 : block6x64.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x65 : block6x65.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x66 : block6x66.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x67 : block6x67.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem valid6 : ValidLevel 6 := by
  apply liftLevel valid5
  simp only [blocks,List.all_cons,List.all_nil,vblock6x0,vblock6x1,vblock6x2,vblock6x3,vblock6x4,vblock6x5,vblock6x6,vblock6x7,vblock6x8,vblock6x9,vblock6x10,vblock6x11,vblock6x12,vblock6x13,vblock6x14,vblock6x15,vblock6x16,vblock6x17,vblock6x18,vblock6x19,vblock6x20,vblock6x21,vblock6x22,vblock6x23,vblock6x24,vblock6x25,vblock6x26,vblock6x27,vblock6x28,vblock6x29,vblock6x30,vblock6x31,vblock6x32,vblock6x33,vblock6x34,vblock6x35,vblock6x36,vblock6x37,vblock6x38,vblock6x39,vblock6x40,vblock6x41,vblock6x42,vblock6x43,vblock6x44,vblock6x45,vblock6x46,vblock6x47,vblock6x48,vblock6x49,vblock6x50,vblock6x51,vblock6x52,vblock6x53,vblock6x54,vblock6x55,vblock6x56,vblock6x57,vblock6x58,vblock6x59,vblock6x60,vblock6x61,vblock6x62,vblock6x63,vblock6x64,vblock6x65,vblock6x66,vblock6x67,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x0 : block7x0.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x1 : block7x1.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x2 : block7x2.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x3 : block7x3.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x4 : block7x4.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x5 : block7x5.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x6 : block7x6.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x7 : block7x7.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x8 : block7x8.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x9 : block7x9.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x10 : block7x10.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x11 : block7x11.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x12 : block7x12.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x13 : block7x13.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x14 : block7x14.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x15 : block7x15.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x16 : block7x16.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x17 : block7x17.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x18 : block7x18.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x19 : block7x19.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x20 : block7x20.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x21 : block7x21.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x22 : block7x22.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x23 : block7x23.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x24 : block7x24.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x25 : block7x25.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x26 : block7x26.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x27 : block7x27.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x28 : block7x28.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x29 : block7x29.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x30 : block7x30.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x31 : block7x31.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x32 : block7x32.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x33 : block7x33.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x34 : block7x34.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x35 : block7x35.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x36 : block7x36.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x37 : block7x37.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x38 : block7x38.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x39 : block7x39.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x40 : block7x40.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x41 : block7x41.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x42 : block7x42.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x43 : block7x43.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x44 : block7x44.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x45 : block7x45.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x46 : block7x46.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x47 : block7x47.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x48 : block7x48.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x49 : block7x49.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x50 : block7x50.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x51 : block7x51.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x52 : block7x52.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x53 : block7x53.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x54 : block7x54.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x55 : block7x55.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x56 : block7x56.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x57 : block7x57.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x58 : block7x58.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem valid7 : ValidLevel 7 := by
  apply liftLevel valid6
  simp only [blocks,List.all_cons,List.all_nil,vblock7x0,vblock7x1,vblock7x2,vblock7x3,vblock7x4,vblock7x5,vblock7x6,vblock7x7,vblock7x8,vblock7x9,vblock7x10,vblock7x11,vblock7x12,vblock7x13,vblock7x14,vblock7x15,vblock7x16,vblock7x17,vblock7x18,vblock7x19,vblock7x20,vblock7x21,vblock7x22,vblock7x23,vblock7x24,vblock7x25,vblock7x26,vblock7x27,vblock7x28,vblock7x29,vblock7x30,vblock7x31,vblock7x32,vblock7x33,vblock7x34,vblock7x35,vblock7x36,vblock7x37,vblock7x38,vblock7x39,vblock7x40,vblock7x41,vblock7x42,vblock7x43,vblock7x44,vblock7x45,vblock7x46,vblock7x47,vblock7x48,vblock7x49,vblock7x50,vblock7x51,vblock7x52,vblock7x53,vblock7x54,vblock7x55,vblock7x56,vblock7x57,vblock7x58,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock8x0 : block8x0.all (nodeTest 7)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock8x1 : block8x1.all (nodeTest 7)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock8x2 : block8x2.all (nodeTest 7)=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem valid8 : ValidLevel 8 := by
  apply liftLevel valid7
  simp only [blocks,List.all_cons,List.all_nil,vblock8x0,vblock8x1,vblock8x2,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock9x0 : block9x0.all (nodeTest 8)=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem valid9 : ValidLevel 9 := by
  apply liftLevel valid8
  simp only [blocks,List.all_cons,List.all_nil,vblock9x0,Bool.true_and]
theorem exactMinimum : PEqualNP.MetaComplexity.HasCircuitSize 6 target 12 ∧ ¬ PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 := by
  refine ⟨PEqualNP.Outside.Budget16411.upper,noEleven ?_⟩
  exact valid9 (0,(block9x0.head! : Node).2) (by decide +kernel)
theorem postedNegation : ¬ PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521941899480846 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := exactMinimum.2
end PEqualNP.Outside.Signed16411
