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

namespace PEqualNP.Outside.L_lib_16350Aux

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

end PEqualNP.Outside.L_lib_16350Aux

open PEqualNP.Outside.L_lib_16350Aux

theorem PEqualNP.Outside.L_lib_16350Aux : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (12250259386703872000 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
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
  have e11 : C.eval (List.ofFn (board 16)) = true := (computes _).trans (by decide +kernel)
  have e27 : C.eval (List.ofFn (board 28)) = false := (computes _).trans (by decide +kernel)
  have e59 : C.eval (List.ofFn (board 30)) = true := (computes _).trans (by decide +kernel)
  have e63 : C.eval (List.ofFn (board 62)) = false := (computes _).trans (by decide +kernel)
  have ab := drop (board 16) (board 28) (by intro i; fin_cases i <;> decide) e11 e27
  have bc : rank (board 28) ≤ rank (board 30) := mono (by intro i; fin_cases i <;> decide)
  have cd := drop (board 30) (board 62) (by intro i; fin_cases i <;> decide) e59 e63
  have upper := bound (board 62)
  have cnt : PEqualNP.NotBracket.notCount D = PEqualNP.NotBracket.notCount C := padCount C
  rw [cnt] at upper
  by_contra! small
  have casesN : PEqualNP.NotBracket.notCount C = 0 ∨ PEqualNP.NotBracket.notCount C = 1 := by omega
  rcases casesN with eq | eq <;> rw [eq] at upper <;> norm_num at upper <;> omega

namespace PEqualNP.Outside.Budget16350
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def control : Circuit := ⟨[⟨.not,[5]⟩,⟨.or,[0,1]⟩,⟨.and,[0,3]⟩,⟨.or,[5,4]⟩,⟨.and,[6,7]⟩,⟨.or,[2,3]⟩,⟨.or,[7,11]⟩,⟨.not,[12]⟩,⟨.or,[8,10]⟩,⟨.and,[11,14]⟩,⟨.or,[13,15]⟩,⟨.and,[9,16]⟩],17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 250000 in
theorem upper : HasCircuitSize 6 (fun x : Fin 6 → Bool => (12250259386703872000 : ℕ).testBit (tableIndex x)) 12 := by
 refine ⟨control,?_,by decide,?_⟩
 · intro g hg
   simp only [control,List.mem_cons,List.not_mem_nil,or_false] at hg
   rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals first | exact ⟨Or.inl rfl,by decide⟩ | exact ⟨Or.inr (Or.inl rfl),by decide⟩ | exact ⟨Or.inr (Or.inr rfl),by decide⟩
 · exact (by decide +kernel : ∀ x : Fin 6 → Bool,control.eval (List.ofFn x) = (12250259386703872000 : ℕ).testBit (tableIndex x))
end PEqualNP.Outside.Budget16350

namespace PEqualNP.Outside.Signed16350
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

def inputs : List Sig := [bitLimbs [0x88a2,0xa28fe3f08fc0f7daaa8,0xa3f4c74a208223f700fd,0xfdcfffe0ff08ff3c2370],bitLimbs [0xf037,0xf800dfe000fd5000f03f,0x83c0d020020283ff7d00,0xdf708fff2020fde08c00],bitLimbs [0xfdc0,0x8000ffff5d800808ff60,0x3f5003f4007f4820808,0xfffdf2080000fffdf820],bitLimbs [0xfdf7,0xff7da02800a80a20ffff,0xf6a0823d77d002a820a0,0xffffffffff7da0000200],bitLimbs [0xfffd,0xffdfffffdff77fff8802,0x200083fffffffffffff,0xaa0a28a822a2aa8a822],bitLimbs [0xdf7f,0x5ff5f57df5ffdfd5fffd,0xffffffc0280802008080,0xa00a0820a88080020288]]
def physGraph : Sig := bitLimbs [0xaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa]
def graph : Sig := bitLimbs [0xaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa]
theorem normRaw : nrm true physGraph = graph := by decide +kernel
theorem graph_proper : proper graph := by unfold proper; decide +kernel
def target (x : Fin 6 → Bool) : Bool := (12250259386703872000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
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

def lowRow (i : Fin 6) : Row := Fin.ofNat 256 (([1, 1, 1, 1, 0, 0] : List Nat).getD i.val 0)
def highRow (i : Fin 6) : Row := Fin.ofNat 256 (([80, 88, 106, 116, 1, 3] : List Nat).getD i.val 0)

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
  have inv := PEqualNP.Outside.L_lib_16350Aux C fan ok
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

def block4x0 : List Node := [(361216899894466,[]),(361217193518164,[])]
def block5x0 : List Node := [(353009484993,[]),(353017793619,[]),(352927309899,[]),(352927129824,[]),(352927326441,[]),(352750870616,[]),(352750870737,[]),(352751140947,[]),(352750878803,[0]),(352750968916,[]),(352751165545,[1]),(352751165524,[1]),(352750481089,[]),(352750480833,[0]),(352750480732,[1]),(352750480860,[]),(352751004866,[]),(352751070288,[]),(353019060307,[]),(353153278035,[]),(352952295640,[]),(352952492265,[]),(352767664224,[]),(352767550658,[])]
def block5x1 : List Node := [(352767681616,[]),(352767806658,[]),(352767872080,[]),(353035845728,[]),(352969261132,[]),(352819283160,[]),(352818836696,[]),(352818967776,[]),(352998096992,[]),(352562186443,[]),(352562186444,[]),(352562186445,[]),(902218088544,[]),(490448438465,[]),(490474799200,[]),(490257790019,[]),(490001335498,[]),(490001336523,[]),(842401013856,[]),(850881765459,[]),(850881761474,[]),(851192169565,[1]),(988631254109,[]),(867944334432,[])]
def block5x2 : List Node := [(868078552160,[]),(867818373474,[]),(867818373602,[]),(868086816873,[]),(868086817001,[]),(843634132033,[]),(843466238145,[]),(842972464476,[]),(842972464604,[]),(842972738768,[]),(647132389592,[]),(647132586217,[]),(647201113281,[]),(647203364960,[]),(646675136608,[]),(646675014850,[]),(646675145808,[]),(647211753568,[]),(646767446219,[]),(646767446220,[]),(646767446221,[]),(921545449568,[]),(715942610113,[]),(715931230304,[])]
def block5x3 : List Node := [(715487118538,[]),(715487119563,[]),(839078994009,[]),(1044843544664,[]),(1044843544672,[]),(847668944993,[]),(1053450438744,[]),(1053450438752,[]),(856007205217,[]),(856007205345,[]),(856275648609,[]),(856275648737,[]),(856275648617,[]),(856275648745,[]),(384065611979,[]),(384065611980,[]),(384065611981,[]),(384065808397,[]),(384065809421,[]),(384065810445,[]),(383865334988,[]),(383865334989,[]),(384066662413,[]),(384067710989,[])]
def block5x4 : List Node := [(521788432488,[]),(521813598304,[]),(1071284199528,[]),(1071309365344,[])]
def block6x0 : List Node := [(814424144,[]),(814161992,[]),(814162000,[]),(813908296,[]),(813908570,[]),(813908634,[]),(813908325,[]),(813908453,[]),(814244056,[]),(814375128,[]),(814252248,[]),(814252128,[]),(814252256,[]),(814252122,[]),(814383312,[]),(814383320,[]),(814448736,[]),(814448864,[]),(814448730,[]),(814260440,[]),(814391512,[]),(814391392,[]),(814391520,[]),(814268632,[])]
def block6x1 : List Node := [(814268512,[]),(814268640,[]),(814268528,[]),(814268656,[]),(814268506,[]),(814399696,[]),(814399704,[]),(814465136,[]),(814465264,[]),(814465114,[]),(813778625,[]),(813778369,[]),(813778522,[]),(813778586,[]),(813778277,[]),(813778405,[]),(814302402,[]),(814040258,[]),(344735825,[0]),(344801475,[]),(344867025,[0]),(344932440,[]),(344932448,[]),(344932576,[])]
def block6x2 : List Node := [(344932456,[]),(344932584,[]),(344932464,[]),(344932592,[]),(344744032,[]),(344744160,[]),(344744017,[]),(344743939,[1]),(344744131,[]),(344744147,[]),(344744020,[1]),(344809667,[]),(344875096,[]),(344875219,[]),(344875092,[1]),(344940632,[]),(344940640,[]),(344940768,[]),(344940648,[]),(344940776,[]),(344940656,[]),(344940784,[]),(344752209,[]),(344817859,[])]
def block6x3 : List Node := [(344883296,[]),(344883424,[]),(344948824,[]),(344948848,[]),(344948976,[]),(344655304,[]),(344655576,[2]),(344655400,[3]),(344655592,[4]),(344655450,[2]),(344655514,[]),(344655205,[]),(344655333,[4]),(344736984,[]),(344736849,[]),(344868056,[]),(344933472,[]),(344933600,[]),(344483528,[]),(344483272,[5,6]),(344483536,[7]),(344483280,[6,8]),(344483160,[1]),(344483288,[1])]
def block6x4 : List Node := [(344483368,[9]),(344483560,[10,11]),(344482891,[7,8,9,11,12,13,14,15]),(344483403,[16]),(344483147,[]),(344483467,[1,17]),(344483275,[1]),(344483173,[10,14]),(344483301,[15]),(344745176,[6,18]),(344745056,[]),(344745184,[]),(344745044,[18]),(344876248,[19]),(344876241,[]),(344876116,[1,19]),(344679768,[5]),(344679896,[]),(344679976,[20]),(344680168,[21]),(344680011,[1,17]),(344680075,[16]),(344679781,[]),(344679909,[21])]
def block6x5 : List Node := [(344941664,[5]),(344941792,[]),(344753368,[]),(344884440,[]),(344884320,[]),(344884448,[]),(344499912,[]),(344499656,[]),(344499920,[]),(344499664,[]),(344499544,[]),(344499672,[22]),(344499936,[]),(344499560,[]),(344499688,[]),(344499561,[23]),(344499689,[24]),(344499811,[9,25]),(344499875,[26]),(344761560,[]),(344761440,[]),(344761568,[27]),(344761456,[]),(344761584,[])]
def block6x6 : List Node := [(344892616,[]),(344892632,[]),(344696528,[]),(344696544,[28]),(344696168,[]),(344696296,[]),(344696337,[]),(344696529,[]),(344696169,[24]),(344696297,[23]),(344696419,[28]),(344696483,[]),(344958064,[]),(344958192,[]),(344746184,[]),(344746065,[]),(344550081,[29]),(344549891,[1]),(344550083,[1]),(344549645,[9,30]),(344549773,[31]),(344549733,[14]),(344549861,[15]),(344811524,[])]
def block6x7 : List Node := [(344811716,[]),(344615496,[1]),(344615256,[]),(344615384,[29]),(344615269,[]),(344615397,[]),(344877152,[]),(344877280,[29]),(344754257,[]),(344885336,[]),(344885464,[]),(344755269,[]),(344755333,[]),(344820740,[]),(344820932,[]),(344886360,[]),(344886488,[]),(344886376,[]),(344886504,[]),(344951904,[]),(344952032,[]),(344724576,[]),(344724704,[32]),(344724592,[])]
def block6x8 : List Node := [(344724720,[]),(344724593,[]),(344790211,[]),(344855640,[]),(344855664,[]),(344855792,[]),(344921201,[]),(344740952,[]),(344741080,[]),(344740976,[]),(344741104,[]),(344806404,[]),(344806596,[]),(344872048,[]),(344872176,[]),(344937568,[]),(344937696,[]),(344937576,[]),(344937704,[]),(344749144,[]),(344749272,[20,30]),(344749160,[]),(344749288,[]),(344749168,[])]
def block6x9 : List Node := [(344749296,[]),(344814596,[]),(344814788,[]),(344880224,[]),(344880352,[31]),(344880240,[]),(344880368,[]),(344945760,[]),(344945888,[]),(344945768,[]),(344945896,[]),(344757456,[]),(344299201,[]),(344299010,[33,34,35]),(344299202,[]),(344299011,[]),(344299203,[33]),(344299012,[]),(344299204,[34]),(344299013,[]),(344299205,[35]),(344822787,[]),(344822979,[]),(344822788,[])]
def block6x10 : List Node := [(344822980,[]),(344822789,[]),(344822981,[]),(344822790,[]),(344822982,[]),(344888400,[]),(344429912,[]),(344430040,[]),(344953952,[]),(344954080,[]),(881352771,[]),(881352779,[]),(881483864,[]),(881483979,[]),(881549408,[]),(881549536,[]),(881549416,[]),(881549544,[]),(881549424,[]),(881549552,[]),(881360992,[]),(881361120,[]),(881360963,[]),(881360971,[])]
def block6x11 : List Node := [(881360972,[]),(881492048,[]),(881492056,[]),(881492170,[]),(881492044,[]),(881557600,[]),(881557728,[]),(881557608,[]),(881557736,[]),(881557616,[]),(881557744,[]),(881369155,[]),(881369163,[]),(881500248,[]),(881500256,[]),(881500384,[]),(881565808,[]),(881565936,[]),(881362136,[]),(881361996,[]),(881558744,[]),(881378520,[]),(881575120,[]),(881575128,[])]
def block6x12 : List Node := [(881420291,[]),(881551576,[]),(881363040,[]),(881363168,[]),(881428483,[]),(881494232,[]),(881559768,[]),(881559648,[]),(881559776,[]),(881436675,[]),(881502304,[]),(881502432,[]),(881567960,[]),(881072216,[]),(881072224,[]),(881072352,[36]),(881072240,[]),(881072368,[]),(881072241,[]),(881203312,[]),(881203440,[]),(881268824,[]),(881268849,[]),(881088608,[])]
def block6x13 : List Node := [(881088736,[]),(881088624,[]),(881088752,[]),(881154051,[]),(881219800,[]),(881219696,[]),(881219824,[]),(881285336,[]),(948469856,[]),(948469984,[]),(948666464,[]),(948666592,[]),(948609120,[]),(948609248,[]),(948486240,[]),(948486368,[]),(948486256,[]),(948486384,[]),(948682864,[]),(948682992,[]),(948470860,[1]),(478953560,[]),(478953568,[]),(478953696,[])]
def block6x14 : List Node := [(478953553,[37]),(479084632,[]),(479084753,[37]),(478961752,[]),(478961760,[]),(478961888,[]),(478961745,[]),(479027284,[]),(479092824,[]),(479158368,[]),(479158496,[]),(479158356,[2]),(478969944,[]),(478969937,[]),(479101016,[]),(479101024,[]),(479101152,[]),(479101032,[]),(479101160,[]),(479101040,[]),(479101168,[]),(478978136,[]),(478978144,[]),(478978272,[])]
def block6x15 : List Node := [(478978152,[]),(478978280,[3]),(478978160,[]),(478978288,[]),(479043826,[]),(479109208,[]),(479174768,[]),(479174896,[]),(479174898,[4]),(479151200,[]),(479151328,[]),(478962784,[]),(478962912,[]),(478962772,[1,19]),(479093969,[6]),(479093844,[18]),(479159392,[]),(479159520,[]),(479102048,[]),(479102176,[]),(478979168,[]),(478979296,[38]),(478979184,[]),(478979312,[])]
def block6x16 : List Node := [(479175792,[]),(479175920,[]),(478963793,[]),(478767809,[]),(478767373,[39]),(478767501,[]),(478767461,[]),(478767589,[]),(478832997,[]),(478833125,[]),(478971985,[]),(479103064,[]),(479103192,[]),(478972997,[]),(478973061,[]),(479104088,[]),(479104216,[]),(479104104,[]),(479104232,[]),(478958704,[]),(478958832,[]),(478958659,[]),(478958723,[]),(479089776,[])]
def block6x17 : List Node := [(479089904,[]),(479155304,[]),(479155432,[]),(478966888,[]),(478967016,[]),(478966896,[]),(478967024,[]),(478966851,[39]),(478966915,[20]),(479097968,[]),(479098096,[]),(479163496,[]),(479163624,[]),(478516929,[40]),(478516738,[]),(478516930,[40,41]),(478516739,[]),(478516931,[41]),(478516740,[]),(478516932,[]),(478516741,[]),(478516933,[]),(479040515,[]),(479040707,[40])]
def block6x18 : List Node := [(479040516,[]),(479040708,[]),(479040517,[]),(479040709,[]),(479040518,[]),(479040710,[]),(1015570528,[]),(1015570656,[]),(1015635979,[]),(1015767179,[]),(1015578720,[]),(1015578848,[]),(1015644171,[]),(1015644236,[]),(1015775328,[]),(1015775456,[]),(1015775308,[2]),(1015652363,[]),(1015717984,[]),(1015718112,[]),(1015717992,[]),(1015718120,[]),(1015718000,[]),(1015718128,[])]
def block6x19 : List Node := [(1015595104,[]),(1015595232,[]),(1015595112,[]),(1015595240,[3]),(1015595120,[]),(1015595248,[]),(1015660785,[]),(1015791728,[]),(1015791856,[]),(1015791857,[4]),(1015580768,[]),(1015580896,[]),(1015777376,[]),(1015777504,[]),(1015720032,[]),(1015720160,[]),(1015306336,[]),(1015306464,[]),(1015306352,[]),(1015306480,[]),(1015437424,[]),(1015437552,[]),(822820960,[]),(822821088,[])]
def block6x20 : List Node := [(822558816,[]),(822174298,[]),(822174362,[]),(822174053,[]),(822174181,[]),(822305370,[]),(822305434,[]),(822305125,[]),(822305253,[]),(822640856,[]),(822640736,[]),(822640864,[]),(822640715,[]),(822706243,[]),(822706315,[]),(822771808,[]),(822771936,[]),(822771787,[]),(822837464,[]),(822648928,[]),(822649056,[]),(822780120,[]),(822780000,[]),(822780128,[])]
def block6x21 : List Node := [(822657240,[42]),(822657120,[]),(822657248,[]),(822657136,[]),(822657264,[]),(822788192,[]),(822788320,[]),(822788200,[]),(822788328,[]),(822853744,[]),(822853872,[]),(822691010,[]),(822428866,[]),(822773848,[]),(889749571,[]),(889749635,[]),(889749579,[]),(889880651,[]),(889946200,[]),(889888856,[]),(889888864,[]),(889888992,[]),(889817091,[]),(889956568,[])]
def block6x22 : List Node := [(889460824,[]),(889460832,[]),(889460960,[]),(889460848,[]),(889460976,[]),(889591920,[]),(889592048,[]),(889542659,[]),(889673832,[]),(956392026,[]),(956392090,[]),(956391781,[]),(956391909,[]),(956523098,[]),(956523162,[]),(956522853,[]),(956522981,[]),(956858464,[]),(956858592,[]),(956923979,[]),(956989536,[]),(956989664,[]),(956989544,[]),(956989672,[])]
def block6x23 : List Node := [(956989552,[]),(956989680,[]),(957055051,[]),(956866656,[]),(956866784,[]),(956866672,[]),(956866800,[]),(956997728,[]),(956997856,[]),(956874848,[]),(956874976,[]),(956874864,[]),(956874992,[]),(956940401,[]),(957005920,[]),(957006048,[]),(957071472,[]),(957071600,[]),(957071473,[]),(956777568,[]),(1023509058,[]),(1023509122,[]),(1023509026,[]),(1023509218,[])]
def block6x24 : List Node := [(1023508821,[]),(1023508949,[42]),(1023508837,[]),(1023508965,[]),(1024032907,[]),(1023639888,[]),(1023640016,[]),(1023639909,[]),(1023640037,[]),(1023975528,[]),(1023975656,[]),(1024040971,[]),(1024106592,[]),(1024106720,[]),(1024106600,[]),(1024106728,[]),(1024106608,[]),(1024106736,[]),(1023983712,[]),(1023983840,[]),(1023983720,[]),(1023983848,[]),(1023983728,[]),(1023983856,[])]
def block6x25 : List Node := [(1024049393,[]),(1024114792,[]),(1024114920,[]),(1024180336,[]),(1024180464,[]),(1024180465,[]),(1023977603,[]),(1023891672,[]),(1023891560,[42]),(831201489,[]),(831201364,[]),(830939224,[43]),(830939220,[43,44]),(830947424,[5]),(830562899,[]),(830562963,[]),(830562661,[]),(830562789,[]),(830824545,[]),(830824673,[]),(830824540,[1]),(830693832,[]),(830693971,[]),(830694035,[])]
def block6x26 : List Node := [(830693733,[]),(830693861,[]),(830955617,[]),(830955745,[]),(830955612,[1]),(830570853,[]),(830570981,[]),(830832728,[1]),(830701904,[]),(830701925,[]),(830702053,[]),(831037536,[]),(831037664,[]),(831037544,[]),(831037672,[]),(831037552,[]),(831037680,[]),(831168608,[]),(831168736,[]),(831168616,[]),(831168744,[]),(831045728,[]),(831045856,[]),(831045736,[])]
def block6x27 : List Node := [(831045864,[]),(831045744,[]),(831045872,[]),(831045725,[9]),(831111281,[]),(831176800,[]),(831176928,[]),(831176808,[]),(831176936,[]),(831242352,[]),(831242480,[]),(831242353,[10,45]),(831242333,[11,45]),(831079618,[]),(830817474,[]),(830558913,[12]),(830558657,[13,44]),(830558565,[14,45]),(830558693,[15]),(831082690,[16,44]),(831148112,[17]),(898277472,[]),(898277600,[]),(898277480,[])]
def block6x28 : List Node := [(898277608,[]),(897849440,[]),(897849568,[20]),(897849448,[]),(897849576,[42]),(897849456,[]),(897849584,[]),(897980528,[]),(897980656,[]),(964780753,[]),(964780627,[43]),(964780691,[]),(964780389,[]),(964780517,[]),(965042394,[]),(965042268,[43]),(964911699,[]),(964911763,[]),(964911461,[]),(964911589,[]),(965173466,[]),(965173340,[]),(965443673,[]),(965255264,[])]
def block6x29 : List Node := [(965255392,[]),(965386336,[]),(965386464,[]),(965386344,[]),(965386472,[]),(965386352,[]),(965386480,[]),(965263456,[]),(965263584,[]),(965263464,[]),(965263592,[42]),(965263472,[]),(965263600,[]),(965263453,[42]),(965329137,[]),(965394528,[]),(965394656,[]),(965460080,[]),(965460208,[]),(965460209,[46]),(965460061,[46]),(964904280,[]),(964904408,[]),(964904513,[])]
def block6x30 : List Node := [(964904257,[]),(964904293,[]),(964904421,[]),(965428300,[]),(965428364,[44]),(965166176,[]),(964776450,[]),(964776642,[]),(964776293,[]),(964776421,[46]),(965038275,[]),(1031897445,[]),(1031897573,[]),(1032028517,[]),(1032028645,[]),(1032364136,[]),(1032364264,[]),(1032495200,[]),(1032495328,[]),(1032495208,[]),(1032495336,[]),(1032495216,[]),(1032495344,[]),(1032372320,[])]
def block6x31 : List Node := [(1032372448,[20]),(1032372328,[]),(1032372456,[]),(1032372336,[]),(1032372464,[]),(1032438001,[]),(1032503400,[]),(1032503528,[]),(1032568944,[]),(1032569072,[]),(1032569073,[21]),(838951465,[]),(838951657,[]),(838951523,[]),(838951587,[]),(838951253,[]),(838951381,[]),(839082595,[]),(839082659,[]),(839082325,[]),(839082453,[]),(839622760,[]),(839622888,[]),(839434456,[])]
def block6x32 : List Node := [(839434336,[]),(839434464,[]),(839434344,[]),(839434472,[]),(839499864,[]),(839499993,[]),(839499778,[]),(839565408,[]),(839565536,[]),(839631064,[]),(839468226,[]),(839206082,[]),(839631960,[]),(839211203,[]),(906604561,[]),(906604753,[]),(906236997,[]),(906237061,[]),(906238040,[]),(906238168,[]),(906303682,[]),(906303492,[]),(906303684,[]),(906303493,[])]
def block6x33 : List Node := [(906303685,[]),(906303494,[]),(906303686,[]),(906369112,[]),(906434649,[]),(973169251,[]),(973169315,[]),(973168981,[]),(973169109,[]),(973430881,[]),(973431009,[]),(973300323,[]),(973300387,[]),(973300053,[]),(973300181,[]),(973561953,[]),(973562081,[]),(973177440,[]),(973177504,[]),(973177173,[]),(973177301,[]),(973308512,[]),(973308576,[]),(973308245,[])]
def block6x34 : List Node := [(973308373,[]),(973840453,[]),(973840517,[]),(973652064,[]),(973652192,[]),(973652072,[]),(973652200,[]),(973717593,[]),(973783136,[]),(973783264,[]),(973783144,[]),(973783272,[]),(973783152,[]),(973783280,[]),(973848665,[]),(973713602,[]),(973779024,[]),(1040941152,[]),(1040941280,[]),(1040818253,[]),(1040949344,[]),(1040949472,[]),(1040949352,[]),(1040949480,[])]
def block6x35 : List Node := [(1040949325,[]),(1040826585,[]),(1040826372,[]),(1040826564,[]),(1040957657,[]),(1040761944,[]),(1040537603,[]),(847716440,[]),(847339882,[]),(847340010,[]),(847340131,[]),(847340195,[]),(847601761,[]),(847601889,[47]),(847601777,[]),(847601905,[]),(847471048,[]),(847470954,[]),(847471082,[]),(847471203,[]),(847471267,[]),(847732833,[]),(847732961,[48]),(847732849,[])]
def block6x36 : List Node := [(847732977,[]),(847348320,[]),(847348384,[]),(847348074,[]),(847348202,[]),(847609969,[]),(847610097,[]),(847478880,[27,38,49,50]),(847479392,[]),(847479136,[]),(847479456,[42]),(847479264,[42]),(847479146,[49]),(847479274,[50]),(848003176,[]),(848003304,[]),(847741032,[22,47,48,51,52]),(847741041,[51]),(847741169,[52]),(848011368,[]),(848011496,[]),(847364609,[]),(847364716,[]),(847364780,[])]
def block6x37 : List Node := [(847495788,[]),(847495852,[]),(847856834,[]),(847594690,[]),(847628482,[23]),(847759440,[24]),(847884482,[25,42]),(847949904,[26]),(914915424,[]),(914915552,[]),(914923616,[]),(914923744,[20]),(914923624,[]),(914923752,[]),(914923597,[]),(915054669,[]),(981557969,[]),(981557610,[]),(981557738,[]),(981557859,[]),(981557923,[]),(981688682,[]),(981688810,[]),(981688931,[])]
def block6x38 : List Node := [(981688995,[]),(982097997,[]),(982229096,[]),(982229224,[]),(982229069,[]),(1049206861,[]),(1049337960,[]),(1049338088,[]),(1049337933,[28]),(1048691393,[]),(1048691203,[]),(1048691395,[]),(1048691204,[]),(1048691396,[]),(1048691308,[]),(1048691372,[]),(1049214980,[]),(1049215172,[]),(1049214981,[]),(1049215173,[]),(1048822380,[]),(1048822444,[]),(823861457,[53]),(823599184,[53])]
def block6x39 : List Node := [(823689432,[]),(823754891,[]),(823820384,[]),(823820512,[]),(823886040,[]),(823697498,[54]),(823828688,[]),(823828696,[]),(823894106,[]),(823215297,[55,56]),(823215809,[]),(823215553,[]),(823215437,[]),(823215565,[57]),(823215461,[55]),(823215589,[56]),(823739586,[]),(823477442,[]),(823822424,[]),(823400656,[]),(823400664,[]),(823400560,[]),(823400688,[]),(823531632,[])]
def block6x40 : List Node := [(823531760,[]),(823597152,[]),(823597280,[]),(823597160,[]),(823597288,[]),(890798147,[]),(890798155,[]),(890929227,[]),(890994776,[]),(890937424,[]),(890937432,[]),(891002992,[]),(891003120,[]),(891004120,[]),(890865667,[]),(891005144,[]),(890509392,[]),(890509400,[]),(890509424,[]),(890509552,[]),(890509425,[]),(890640496,[]),(890640624,[]),(890706033,[])]
def block6x41 : List Node := [(890583043,[]),(890714208,[]),(890591235,[]),(890722408,[]),(957972555,[]),(958038112,[]),(958038240,[]),(958038120,[]),(958038248,[]),(958038128,[]),(958038256,[]),(958103627,[]),(957980682,[]),(957923440,[]),(957923568,[]),(958054496,[]),(958054624,[]),(958120048,[]),(958120176,[]),(957564481,[]),(957564225,[]),(957564261,[55]),(957564389,[56]),(957916376,[54])]
def block6x42 : List Node := [(957974723,[]),(957823192,[57]),(957823072,[]),(1025081483,[]),(1025089547,[]),(1025032304,[]),(1025032432,[]),(1025163368,[]),(1025163496,[]),(1025228912,[]),(1025229040,[]),(1025149144,[]),(1025026179,[54]),(1024940248,[57]),(1024940136,[]),(831987800,[]),(831619429,[]),(831619557,[]),(831750501,[]),(831750629,[]),(832086120,[]),(832086248,[]),(832217296,[]),(832217192,[])]
def block6x43 : List Node := [(832217320,[]),(832128194,[]),(832128140,[]),(831866050,[]),(832131266,[]),(832196688,[]),(831789264,[20]),(831789160,[]),(831789288,[]),(831789168,[]),(831789296,[]),(831920240,[]),(831920368,[]),(831985760,[]),(831985888,[]),(831985768,[]),(831985896,[]),(899326032,[]),(899326056,[]),(899326184,[]),(898898000,[]),(898898024,[]),(898898152,[]),(898898032,[])]
def block6x44 : List Node := [(898898160,[]),(899029104,[]),(899029232,[]),(898971651,[]),(899102816,[]),(965829064,[]),(965829329,[]),(965829153,[]),(965829345,[]),(965829203,[]),(965829267,[]),(965828941,[]),(965829069,[20]),(965828965,[]),(965829093,[]),(965960275,[]),(965960339,[]),(965960037,[]),(965960165,[]),(966303840,[]),(966303968,[]),(966434912,[]),(966435040,[]),(966434920,[])]
def block6x45 : List Node := [(966435048,[]),(966434928,[]),(966435056,[]),(966312032,[]),(966312160,[]),(966312040,[]),(966312168,[]),(966312048,[]),(966312176,[]),(966377713,[]),(966443104,[]),(966443232,[]),(966508656,[]),(966508784,[]),(966508785,[]),(966211800,[]),(966211680,[20]),(1032946021,[]),(1032946149,[]),(1033077093,[]),(1033077221,[]),(1033412712,[]),(1033412840,[]),(1033412720,[])]
def block6x46 : List Node := [(1033412848,[]),(1033543784,[]),(1033543912,[]),(1033420904,[]),(1033421032,[]),(1033420912,[]),(1033421040,[]),(1033486449,[]),(1033551976,[]),(1033552104,[]),(1033617520,[]),(1033617648,[]),(1033617521,[]),(840376416,[]),(840671336,[]),(840671464,[]),(840516802,[]),(840254658,[]),(840177880,[]),(840177768,[]),(840177896,[]),(840243417,[]),(840243202,[]),(840308952,[])]
def block6x47 : List Node := [(840308953,[]),(840374368,[]),(840374496,[]),(840185944,[]),(840185960,[]),(840317016,[]),(840259779,[]),(907285573,[]),(907285637,[]),(907286616,[]),(907286617,[]),(907352258,[]),(907352068,[]),(907352260,[]),(907352069,[]),(907352261,[]),(907352070,[]),(907352262,[]),(907417688,[]),(907483225,[]),(974226016,[]),(974226080,[]),(974226129,[]),(974225749,[])]
def block6x48 : List Node := [(974225877,[]),(974357088,[]),(974357152,[]),(974356821,[]),(974356949,[]),(974889029,[]),(974889093,[]),(974700648,[]),(974700776,[]),(974766169,[]),(974831712,[]),(974831840,[]),(974831720,[]),(974831848,[]),(974831728,[]),(974831856,[]),(974762178,[]),(974827600,[]),(1041997928,[]),(1041998056,[]),(1041875161,[]),(1041874948,[]),(1041875140,[]),(1041512536,[])]
def block6x49 : List Node := [(1041512552,[]),(1041586179,[]),(832774472,[]),(832774501,[]),(832774629,[]),(833036368,[]),(833134800,[]),(833265872,[]),(833265768,[]),(833265896,[]),(832652993,[]),(832652737,[]),(832652682,[]),(832652557,[]),(832652685,[]),(832652645,[]),(832652773,[]),(833176770,[]),(832914626,[]),(832965728,[]),(832965856,[]),(832837840,[]),(832837736,[]),(832837864,[])]
def block6x50 : List Node := [(832837744,[]),(832837872,[]),(832968816,[]),(832968944,[]),(833034448,[]),(833034456,[]),(632062033,[]),(632127683,[]),(632193128,[]),(632193256,[]),(632258648,[]),(632258672,[]),(632258800,[]),(631965392,[29]),(631965224,[58]),(631965416,[59]),(631965029,[]),(631965157,[59]),(632063192,[]),(632063057,[]),(632194264,[]),(632194152,[]),(632194280,[]),(632031328,[])]
def block6x51 : List Node := [(632031456,[]),(632031313,[]),(632162400,[]),(632162528,[]),(632162408,[]),(632162536,[]),(632162416,[]),(632162544,[]),(632032337,[60]),(632163424,[]),(632163552,[]),(632163432,[]),(632163560,[]),(632163440,[]),(632163568,[]),(632163537,[60]),(632034328,[]),(632034408,[]),(632034536,[61]),(632034416,[]),(632034544,[]),(632034457,[]),(632034417,[]),(632100035,[])]
def block6x52 : List Node := [(632165464,[]),(632165488,[]),(632165616,[]),(632231000,[]),(632231065,[]),(632231025,[]),(631518920,[]),(631518664,[]),(631518928,[]),(631518672,[]),(631518560,[]),(631518688,[62]),(631518568,[]),(631518696,[]),(631518569,[63]),(631518697,[64]),(631518595,[]),(632042712,[]),(632042600,[]),(632042728,[65]),(632042608,[]),(632042736,[]),(632042577,[]),(631650008,[31])]
def block6x53 : List Node := [(631649640,[]),(631649768,[]),(631649641,[64]),(631649769,[63]),(632173680,[]),(632173808,[]),(632239320,[]),(632058968,[]),(632059096,[]),(632058992,[]),(632059120,[]),(632124420,[]),(632124612,[]),(632190064,[]),(632190192,[]),(632255584,[]),(632255712,[]),(632255592,[]),(632255720,[]),(632067280,[]),(631609025,[]),(631608834,[66,67,68]),(631609026,[]),(631608835,[])]
def block6x54 : List Node := [(631609027,[66]),(631608836,[]),(631609028,[67]),(631608837,[]),(631609029,[68]),(632132611,[]),(632132803,[]),(632132612,[]),(632132804,[]),(632132613,[]),(632132805,[]),(632132614,[]),(632132806,[]),(632198224,[]),(631739736,[]),(631739864,[]),(632263776,[]),(632263904,[]),(900243522,[]),(900243530,[]),(900374608,[]),(900374632,[]),(900374760,[]),(900440176,[])]
def block6x55 : List Node := [(900440304,[]),(900310019,[]),(900375656,[]),(900375784,[]),(900441304,[]),(899943520,[]),(899943648,[]),(899946576,[]),(899946600,[]),(899946728,[69]),(899946608,[]),(899946736,[]),(899946609,[]),(900077680,[]),(900077808,[]),(900143184,[]),(900143192,[]),(900143217,[]),(899954792,[]),(899954920,[]),(899954800,[]),(899954928,[]),(900020227,[]),(900085976,[])]
def block6x56 : List Node := [(900085872,[]),(900086000,[]),(900151512,[]),(899963096,[]),(900094168,[]),(699154528,[]),(699154656,[]),(699154513,[]),(699351136,[]),(699351264,[]),(699162720,[]),(699162848,[]),(699162705,[70]),(699293905,[70]),(699170904,[]),(699170897,[]),(699301976,[]),(699301984,[]),(699302112,[]),(699301992,[]),(699302120,[]),(699302000,[]),(699302128,[]),(699179096,[])]
def block6x57 : List Node := [(699179104,[]),(699179232,[58]),(699179112,[]),(699179240,[]),(699179120,[]),(699179248,[]),(699244786,[]),(699310168,[]),(699375728,[]),(699375856,[]),(699375858,[59]),(699303016,[]),(699303144,[]),(699303121,[]),(699151464,[]),(699151592,[71]),(699151472,[]),(699151600,[]),(699282544,[]),(699282672,[]),(699167856,[]),(699167984,[]),(699167811,[]),(699167875,[])]
def block6x58 : List Node := [(699298928,[]),(699299056,[]),(699364456,[]),(699364584,[]),(698717889,[72]),(698717698,[]),(698717890,[72,73]),(698717699,[]),(698717891,[73]),(698717700,[]),(698717892,[]),(698717701,[]),(698717893,[]),(699241475,[]),(699241667,[72]),(699241476,[]),(699241668,[]),(699241477,[]),(699241669,[]),(699241478,[]),(699241670,[]),(967532640,[]),(967532768,[]),(967417866,[])]
def block6x59 : List Node := [(967483488,[]),(967483616,[]),(967483496,[]),(967483624,[]),(967483504,[]),(967483632,[]),(967360608,[]),(967360736,[58]),(967360616,[]),(967360744,[]),(967360624,[]),(967360752,[]),(967426289,[]),(967557232,[]),(967557360,[]),(967557361,[59]),(967484632,[]),(967484520,[]),(967484648,[]),(967063656,[]),(967063784,[]),(967063664,[]),(967063792,[]),(967194736,[])]
def block6x60 : List Node := [(967194864,[]),(1034641504,[]),(1034641632,[]),(1034592360,[]),(1034592488,[]),(1034469480,[]),(1034469608,[]),(1034469488,[]),(1034469616,[]),(1034666096,[]),(1034666224,[]),(841424976,[]),(841424992,[]),(841041601,[]),(841041345,[]),(841565378,[]),(841303234,[]),(841354336,[]),(841354464,[]),(841226456,[]),(841226344,[]),(841226472,[]),(841291993,[]),(841291778,[])]
def block6x61 : List Node := [(841357528,[]),(841357529,[]),(841422960,[]),(841423088,[]),(841234520,[]),(841234536,[]),(841365592,[]),(841308355,[]),(841439320,[]),(908332128,[]),(908332256,[]),(908335192,[]),(908400834,[]),(908400644,[]),(908400836,[]),(908400645,[]),(908400837,[]),(908400646,[]),(908400838,[]),(908466264,[]),(908531801,[]),(908417027,[]),(975921248,[]),(975921376,[])]
def block6x62 : List Node := [(975274705,[]),(975274435,[]),(975274325,[]),(975274453,[]),(975405379,[]),(975405397,[]),(975405525,[]),(975749224,[]),(975749352,[]),(975814745,[]),(975880288,[]),(975880416,[]),(975880296,[]),(975880424,[]),(975880304,[]),(975880432,[]),(975945817,[]),(1043030112,[]),(1043030240,[]),(1042923568,[]),(1042923696,[]),(1042923737,[]),(1042561112,[]),(1042561128,[])]
def block6x63 : List Node := [(1042634755,[]),(842613954,[]),(842351810,[]),(842402912,[]),(842403040,[]),(842077453,[]),(842077581,[]),(842077525,[]),(842077653,[]),(842143061,[]),(842143189,[]),(842275032,[]),(842274920,[]),(842275048,[]),(842274928,[]),(842275056,[]),(842340569,[]),(842340354,[]),(842406104,[]),(842471536,[]),(842471664,[]),(842414168,[]),(842356931,[]),(909380704,[])]
def block6x64 : List Node := [(909380832,[]),(909383768,[]),(909383769,[]),(909449410,[]),(909449220,[]),(909449412,[]),(909449221,[]),(909449413,[]),(909449222,[]),(909449414,[]),(909514840,[]),(909580377,[]),(976969824,[]),(976969952,[]),(976323011,[]),(976322901,[]),(976323029,[]),(976584809,[]),(976584937,[]),(976453955,[]),(976453973,[]),(976454101,[]),(976715881,[]),(976716009,[])]
def block6x65 : List Node := [(976331093,[]),(976331221,[]),(976462165,[]),(976462293,[]),(976797800,[]),(976797928,[]),(976797808,[]),(976797936,[]),(976863321,[]),(976928864,[]),(976928992,[]),(976928872,[]),(976929000,[]),(976928880,[]),(976929008,[]),(1044078688,[]),(1044078816,[]),(1044078696,[]),(1044078824,[]),(1044086888,[]),(1044087016,[]),(1043972144,[]),(1043972272,[]),(1043972313,[])]
def block6x66 : List Node := [(1044103385,[]),(1043609688,[]),(1043683331,[]),(819413080,[74]),(819413089,[74]),(819036832,[]),(819036497,[]),(819036521,[]),(819036649,[]),(819298417,[]),(819298545,[]),(819167840,[]),(819167593,[]),(819167721,[]),(819429489,[]),(819429617,[]),(819699816,[]),(819699944,[]),(819053058,[]),(819545282,[]),(819283138,[]),(819315906,[]),(819446864,[]),(886314088,[])]
def block6x67 : List Node := [(886314216,[]),(953917544,[]),(953917672,[]),(953270978,[]),(953270788,[]),(953270980,[]),(953794565,[]),(953794757,[]),(953631832,[]),(1020355024,[75,76]),(1020354921,[]),(1020355049,[]),(1020485993,[]),(1020486121,[]),(1021026408,[]),(1021026536,[]),(827801704,[77]),(827801697,[77]),(827425105,[]),(827425129,[]),(827425257,[]),(827425219,[]),(827687025,[]),(827687153,[])]
def block6x68 : List Node := [(827556440,[]),(827556201,[]),(827556329,[]),(827818097,[]),(827818225,[]),(827441666,[]),(827933890,[]),(827671746,[]),(827704514,[]),(827835472,[]),(827722848,[]),(827722976,[]),(894700640,[]),(894700768,[]),(962289760,[]),(962289888,[]),(961659586,[]),(961659396,[]),(961659588,[]),(962183173,[]),(962183365,[]),(962020456,[]),(962020593,[]),(1029398624,[])]
def block6x69 : List Node := [(1029398752,[]),(1028759913,[]),(1028760041,[]),(1028760194,[78,79]),(1028891088,[]),(1028890985,[]),(1028891113,[]),(836190312,[]),(835813737,[]),(835813865,[]),(835813827,[]),(836075625,[]),(836075753,[]),(836075633,[]),(836075761,[]),(835944536,[65,71,80,81]),(835945048,[]),(835944792,[]),(835944920,[20]),(835944809,[80]),(835944937,[81]),(836468832,[]),(836468960,[]),(836206688,[62,82,83,84,85])]
def block6x70 : List Node := [(836206697,[82]),(836206825,[83]),(836206705,[84]),(836206833,[85]),(835821929,[]),(835822057,[]),(836083825,[]),(836083953,[]),(835953001,[]),(835953129,[]),(836214897,[]),(836215025,[]),(835830274,[]),(836322498,[]),(836060354,[]),(836093122,[63]),(836224080,[64]),(836111456,[]),(836111584,[]),(903089248,[]),(903089376,[]),(903089256,[]),(903089384,[42]),(903090280,[])]
def block6x71 : List Node := [(903090408,[]),(970678368,[]),(970678496,[]),(970048194,[]),(970048004,[]),(970048196,[]),(970048005,[]),(970048197,[]),(970571781,[]),(970571973,[]),(970571782,[]),(970571974,[]),(970409064,[]),(1037787232,[]),(1037787360,[]),(1037148521,[]),(1037148649,[]),(1037279593,[]),(1037279721,[]),(844317000,[]),(844873840,[]),(844873968,[]),(844711106,[]),(844448962,[])]
def block6x72 : List Node := [(844500064,[]),(844500192,[]),(375064074,[86,87,88]),(375064266,[89]),(375064075,[]),(375064267,[86,90]),(375064076,[]),(375064268,[87,91]),(375064077,[89,90,91]),(375064269,[88]),(375325715,[]),(375325907,[]),(375325716,[]),(375325908,[]),(375325717,[]),(375325909,[]),(375325718,[]),(375325910,[]),(374868680,[]),(374868424,[]),(374868312,[]),(374868440,[]),(374868491,[92,93]),(374868683,[86])]
def block6x73 : List Node := [(374868492,[]),(374868684,[87,92]),(374868493,[]),(374868685,[88,93]),(375130208,[]),(375130336,[]),(375195652,[]),(375195844,[]),(375195653,[]),(375195845,[]),(375195654,[]),(375195846,[]),(375261384,[]),(375261280,[]),(375261408,[]),(375261288,[]),(375261416,[]),(375261296,[]),(375261424,[]),(375064856,[41]),(375064984,[33]),(375065099,[]),(375065291,[]),(375065100,[94])]
def block6x74 : List Node := [(375065292,[]),(375065101,[89,94]),(375065293,[]),(374869704,[]),(374869448,[]),(374869315,[]),(374869516,[]),(374869708,[92]),(374869517,[]),(374869709,[93]),(375196676,[]),(375196868,[]),(375196677,[]),(375196869,[]),(375196678,[]),(375196870,[]),(375262408,[]),(375262304,[]),(375262432,[]),(375262312,[]),(375262440,[]),(375262320,[]),(375262448,[]),(375066200,[])]
def block6x75 : List Node := [(375066124,[95]),(375066316,[]),(375066125,[90,95]),(375066317,[]),(374870728,[]),(374870472,[]),(374870632,[]),(374870541,[94,95]),(374870733,[]),(375132241,[]),(375197700,[]),(375197892,[]),(375197701,[]),(375197893,[]),(375197702,[]),(375197894,[]),(375263432,[]),(375263328,[]),(375263456,[]),(375263336,[]),(375263464,[]),(375263344,[]),(375263472,[]),(375067240,[])]
def block6x76 : List Node := [(375067149,[91]),(375067341,[]),(374871752,[]),(374871496,[]),(374871621,[]),(374871685,[]),(375133254,[]),(375133318,[]),(375198724,[]),(375198916,[]),(375198725,[]),(375198917,[]),(375198726,[]),(375198918,[]),(375264456,[]),(375264352,[]),(375264480,[]),(375264360,[]),(375264488,[]),(375264368,[]),(375264496,[]),(375067944,[73]),(375068072,[66]),(911215960,[])]
def block6x77 : List Node := [(911216088,[]),(911739916,[]),(911740108,[86]),(911739917,[]),(911740109,[87]),(911739918,[]),(911740110,[88]),(911477856,[]),(911477984,[]),(911412504,[]),(911412632,[]),(911936524,[]),(911936716,[]),(911936525,[]),(911936717,[]),(911936526,[89]),(911936718,[]),(911216963,[]),(911740941,[]),(911741133,[]),(911740942,[]),(911741134,[]),(911413848,[]),(911937549,[])]
def block6x78 : List Node := [(911937741,[]),(911937550,[90]),(911937742,[]),(911218280,[]),(911741966,[]),(911742158,[]),(911414888,[]),(911938574,[91]),(911938766,[]),(911219269,[]),(911219333,[]),(911480902,[]),(911480966,[]),(911415592,[]),(911415720,[]),(979066976,[]),(979067104,[]),(979091526,[]),(979091590,[]),(509362272,[]),(509362400,[]),(509558880,[]),(509559008,[]),(509558888,[])]
def block6x79 : List Node := [(509559016,[96]),(509370464,[]),(509370592,[]),(509567080,[]),(509567208,[]),(509378672,[]),(509378800,[]),(509378641,[]),(509575272,[]),(509575400,[]),(509386864,[]),(509386992,[]),(509583464,[]),(509583592,[97]),(509583472,[]),(509583600,[]),(1046175840,[]),(1046175968,[]),(1046175848,[]),(1046175976,[98]),(1046184040,[]),(1046184168,[]),(1046192232,[]),(1046192360,[])]
def block6x80 : List Node := [(1046200424,[]),(1046200552,[99]),(1046200432,[]),(1046200560,[])]
def block7x0 : List Node := [(795336,[0]),(795080,[1,2]),(794832,[0,3,4,5,6,7]),(795344,[3]),(795088,[1,2]),(795160,[8]),(795224,[]),(795288,[9]),(795352,[]),(795168,[10,11,12,13]),(795232,[]),(795296,[14,15]),(795360,[16,17,18]),(795176,[19]),(795240,[]),(795304,[20,21,22]),(795368,[]),(795184,[23,24,25,26,27,28]),(795248,[]),(795312,[29,30]),(795376,[31,32,33]),(794705,[13,18,28,33,34,35,36,37,38,39]),(795217,[3,40]),(794961,[41])]
def block7x1 : List Node := [(795235,[4,36]),(795299,[5,37]),(794990,[6,38]),(795118,[7,39]),(336656,[42]),(336720,[42,43]),(336784,[44]),(336848,[44,45,46,47,48,49,50,51]),(336664,[52,53,54,55,56,57,58]),(336728,[54,59]),(336792,[55,60,61,62]),(336856,[63,64,65,66,67,68,69]),(336672,[70]),(336736,[70,71]),(336800,[72,73]),(336864,[74,75,76]),(336577,[0,56,77,78,79,80,81,82,83,84]),(336833,[]),(336657,[85,86]),(336721,[86]),(336785,[87]),(336849,[88,89]),(336409,[90,91,92,93,94,95,96,97,98,99,100,101,102,103,104]),(336665,[91,105,106,107,108])]
def block7x2 : List Node := [(336729,[90]),(336793,[55,109,110,111]),(336601,[55,56,57,60,61,91,112,113,114,115,116,117,118,119]),(336857,[91,110,120,121]),(336673,[122]),(336737,[]),(336801,[123,124,125]),(336865,[]),(336425,[96,126,127,128,129,130,131,132,133,134,135,136,137,138]),(336681,[127,139,140,141,142,143]),(336745,[126]),(336809,[144,145]),(336617,[79,114,127,144,146,147,148,149,150,151,152,153,154,155]),(336873,[127,156,157]),(336666,[158,159]),(336474,[4,58,62,81,98,99,108,111,116,137,154,158,160,161,162,163,164,165,166]),(336730,[100,159,160,167,168]),(336538,[5,82,101,117,138,155,160,169,170,171,172,173]),(336794,[160,174,175]),(336858,[102,169]),(336674,[176]),(336738,[176]),(336802,[177,178]),(336866,[])]
def block7x3 : List Node := [(336675,[179,180]),(336739,[181,182]),(336803,[183,184,185,186]),(336867,[187,188]),(336645,[79,144,150,189,190,191,192,193]),(336709,[194]),(336773,[195,196,197]),(336837,[144,146,151,198]),(336661,[199,200,201,202]),(336725,[203,204]),(336789,[205,206]),(336853,[207,208,209,210]),(336669,[96,114,163,211,212,213,214,215,216]),(336733,[217,218]),(336797,[164,219,220,221,222]),(336861,[223,224,225,226]),(336677,[227]),(336229,[6,83,103,118,135,152,165,172,193,198,227,228,229,230,231,232,233,234,235,236]),(336741,[228,237,238,239,240,241,242,243,244]),(336805,[245]),(336357,[7,84,104,119,136,153,166,173,228,245,246,247]),(336869,[228,248,249]),(860696,[250,251]),(860760,[])]
def block7x4 : List Node := [(860824,[252,253]),(860888,[254,255,256,257,258,259]),(860704,[260,261,262,263,264]),(860768,[]),(860832,[265,266,267,268]),(860896,[269,270,271,272,273,274]),(860712,[275,276]),(860776,[]),(860840,[277,278,279]),(860904,[280,281]),(860865,[1,2]),(860561,[1,2]),(860705,[13,282,283]),(860897,[56,265,267,284]),(860721,[28,285]),(860913,[79,286,287]),(860698,[]),(860762,[43,250,251,288]),(860826,[]),(860890,[45,252,253,289]),(860706,[13,56,290,291]),(860770,[59,262,263,292]),(860834,[60,293]),(860898,[63,266,294,295,296])]
def block7x5 : List Node := [(860714,[]),(860778,[71,275,276,297]),(860842,[298,299]),(860906,[74,277,300]),(860771,[36,81,264,268,283]),(860835,[37,82]),(860422,[301,302,303,304,305,306]),(860486,[]),(860550,[307,308]),(860614,[286,309,310]),(860438,[28,79,311,312,313,314]),(860502,[194,301,315]),(860566,[195,309,316,317,318]),(860630,[146,319]),(860526,[38,83,306,310]),(860654,[39,84]),(926408,[2,77]),(925776,[3,55,77,90,126,144,158,169,227,245]),(926288,[2,3]),(926232,[250]),(926296,[]),(926360,[252]),(926424,[]),(926240,[262,320,321])]
def block7x6 : List Node := [(926304,[14]),(926368,[266]),(926432,[322,323]),(926248,[275]),(926312,[]),(926376,[277,324,325]),(926440,[]),(926256,[301,326,327,328,329]),(926320,[29]),(926384,[309]),(926448,[330,331]),(926417,[3,40]),(926161,[41]),(926241,[14,55,332]),(926433,[90]),(926257,[29,144]),(926449,[126]),(926307,[169,332]),(926371,[158]),(926062,[245]),(926190,[227]),(467728,[333,334,335,336]),(467792,[336]),(467856,[337,338])]
def block7x7 : List Node := [(467920,[338]),(467736,[56,339,340,341,342]),(467800,[342,343]),(467864,[344]),(467928,[78,345,346,347]),(467744,[348,349]),(467808,[349]),(467872,[350,351,352,353,354,355,356]),(467936,[]),(467752,[79,357,358,359,360,361,362,363]),(467816,[364]),(467880,[365]),(467944,[80,366,367,368]),(467729,[87]),(467793,[]),(467857,[85]),(467921,[369,370]),(467737,[55,109,371,372,373]),(467801,[]),(467865,[105,374,375]),(467929,[90,374,376,377]),(467745,[123]),(467809,[]),(467873,[122,378,379])]
def block7x8 : List Node := [(467937,[]),(467753,[144,145,380,381,382,383]),(467817,[]),(467881,[139]),(467945,[126,384,385]),(467738,[5,386]),(467546,[5,81,169,343,347,373,375,387,388,389,390,391]),(467802,[386,387]),(467610,[4,82,158,387,392,393]),(467866,[387]),(467930,[4]),(467746,[394]),(467810,[394]),(467874,[395,396]),(467938,[]),(467747,[397,398]),(467811,[]),(467875,[399,400,401,402]),(467939,[]),(467733,[403,404,405,406]),(467797,[]),(467861,[407,408]),(467925,[409,410]),(467741,[388,411,412,413,414,415,416])]
def block7x9 : List Node := [(467805,[]),(467869,[389,417,418]),(467933,[419,420]),(467749,[7]),(467301,[7,83,245,390,392,421,422,423,424,425,426,427,428,429]),(467813,[421,430,431,432,433,434,435,436,437]),(467877,[6]),(467429,[6,84,227,364,368,391,393,421]),(467941,[421]),(991768,[438,439]),(991832,[9,440]),(991896,[]),(991960,[8,441]),(991776,[56,442,443]),(991840,[15,444,445]),(991904,[265]),(991968,[10,78,446,447,448]),(991784,[]),(991848,[20,449]),(991912,[450,451,452,453,454,455]),(991976,[19]),(991792,[79,456,457,458,459,460,461]),(991856,[30,462]),(991920,[286])]
def block7x10 : List Node := [(991984,[23,80,463,464,465]),(991770,[9,333,440]),(991834,[]),(991898,[8,337,441]),(991962,[]),(991778,[15,339,444,466,467]),(991842,[]),(991906,[10,344]),(991970,[468,469]),(991786,[20,348,449]),(991850,[]),(991914,[19,350,470,471]),(991978,[]),(991843,[81,445,448]),(991907,[82]),(991510,[30,357,472,473,474,475]),(991574,[]),(991638,[476,477]),(991702,[23,365]),(991598,[83]),(991726,[84,462,465]),(803528,[9,252]),(803272,[1]),(803536,[478,479])]
def block7x11 : List Node := [(803280,[1,480]),(802904,[0,77,481,482,483,484]),(803416,[]),(803160,[8]),(803032,[0,77,485,486,487,488]),(803544,[]),(803288,[250]),(803360,[489,490,491,492]),(803424,[493,494]),(803488,[495,496,497]),(803552,[493,498]),(803368,[499,500]),(803432,[]),(803496,[501,502,503]),(803560,[]),(803376,[504,505,506,507,508]),(803440,[]),(803504,[509,510,511,512]),(803568,[513,514]),(803409,[515]),(803153,[86,516]),(803426,[481,485,492,497]),(803490,[482,486,494,498,517]),(803182,[483,487])]
def block7x12 : List Node := [(803310,[484,488]),(868896,[518,519,520]),(868960,[]),(869024,[519,521]),(869088,[522]),(868904,[]),(868968,[]),(869032,[523,524,525]),(869096,[]),(869057,[1]),(868753,[1]),(868962,[518,520,521,526]),(869026,[]),(868906,[]),(869098,[523,527]),(868611,[]),(868803,[]),(868614,[528,529,530,531,532]),(868678,[]),(868742,[533,534]),(868806,[]),(868694,[528,535]),(868822,[536]),(868718,[])]
def block7x13 : List Node := [(868846,[]),(934600,[8,250]),(934480,[]),(933976,[0,77,537,538,539,540]),(934488,[]),(934232,[9]),(934104,[0,77,541,542,543,544]),(934616,[]),(934360,[252]),(934432,[518,545,546]),(934496,[519,547]),(934560,[548,549,550,551,552,553]),(934624,[519,522,554]),(934440,[555,556,557,558]),(934504,[]),(934568,[523,559,560]),(934632,[]),(934448,[528,561,562,563,564]),(934512,[565]),(934576,[566,567]),(934640,[568,569,570]),(934609,[515]),(934353,[516,571]),(934498,[522,537,541,547,554])]
def block7x14 : List Node := [(934562,[538,542]),(934254,[539,543,565,570]),(934382,[540,544]),(1000024,[]),(1000152,[]),(999968,[479,498]),(999520,[88,369,480,571,572,573,574,575,576,577,578,579]),(1000032,[493,572,580]),(999776,[479,480]),(1000096,[478]),(999648,[89,370,581,582,583,584]),(1000160,[489,493,581]),(999904,[478]),(999976,[585,586]),(1000040,[501,587]),(1000104,[588,589,590,591,592,593]),(1000168,[]),(999984,[594,595,596,597,598,599]),(1000048,[600]),(1000112,[601,602]),(1000176,[504,603,604,605]),(1000034,[572,581]),(1000098,[489,580]),(999978,[501,574,587,606])]
def block7x15 : List Node := [(1000170,[575]),(999766,[576]),(999894,[504,577,607,608]),(999790,[578,583]),(999918,[579,584,600,605]),(811720,[15,266,609,610]),(811464,[1,609,611,612]),(811728,[90,498,522,609]),(811472,[1,91,609,613]),(811096,[0,77,614,615,616,617]),(811608,[]),(811352,[10,55,618,619,620]),(811224,[0,77,282,621,622,623,624,625]),(811736,[14,282]),(811480,[55,262,626,627,628]),(811104,[106,371,493,519,629,630]),(811616,[]),(811360,[94,489,618,626,631]),(811232,[107,372,493,519,582,632,633,634]),(811744,[479,632]),(811488,[95,518,619,627,631]),(811560,[635,636,637,638,639,640]),(811624,[]),(811688,[641,642,643,644])]
def block7x16 : List Node := [(811752,[]),(811568,[96,645,646,647,648,649,650,651]),(811632,[652]),(811696,[653,654,655,656]),(811760,[97,657,658,659,660]),(811601,[661]),(811345,[662]),(811092,[98,108,283,332,373,610,612,620,628,651,660,663,664,665,666]),(811604,[99,612,614,622,667]),(811348,[100,492,632]),(811668,[101,615,623,631,668]),(811476,[102,479,631]),(811374,[103,616,624,629,633,652,659,665]),(811502,[104,617,625,630,634,666]),(877096,[]),(877160,[]),(877224,[669,670,671,672]),(877288,[]),(877249,[1,609]),(876945,[1,609]),(876803,[]),(876995,[]),(876804,[]),(876996,[])]
def block7x17 : List Node := [(877140,[610]),(877204,[]),(876806,[673,674,675,676,677,678]),(876870,[]),(876934,[679,680]),(876998,[]),(876910,[]),(877038,[]),(942792,[10,55,262,489,518,631]),(942672,[]),(942168,[0,77,611,681,682,683,684,685]),(942680,[]),(942424,[15,611,686,687]),(942296,[0,77,688,689,690,691]),(942808,[]),(942552,[266,692,693]),(942688,[]),(942816,[478,694]),(942632,[695,696]),(942696,[]),(942760,[697,698,699,700,701,702]),(942824,[]),(942640,[703,704,705,706,707,708,709]),(942704,[710])]
def block7x18 : List Node := [(942768,[711,712]),(942832,[713,714,715,716]),(942289,[686,692,717,718,719,720,721,722]),(942801,[661,681,723,724]),(942545,[110,374,662,725]),(942164,[111,375,497,572,612,631,687,693,709,716,726,727,728,729]),(942676,[612,682,688,723]),(942420,[478,497,694,730]),(942740,[610,683,689,724]),(942548,[610]),(942446,[684,690,721,728]),(942574,[685,691,710,715,722,729]),(1008216,[]),(1008344,[265,284]),(1007712,[120,376,493,519,613,725,731,732]),(1008224,[]),(1007968,[112,498,613,717]),(1007840,[121,377,493,519,733,734]),(1008352,[]),(1008096,[113,522,718]),(1008168,[735,736]),(1008232,[]),(1008296,[737,738,739,740,741,742]),(1008360,[])]
def block7x19 : List Node := [(1008176,[114,743,744,745,746,747,748]),(1008240,[749]),(1008304,[750,751]),(1008368,[115,752,753,754]),(1008212,[116,631,668,723]),(1008276,[117,667,724]),(1007982,[118,721,731,733]),(1008110,[119,722,732,734,749,754]),(819912,[20,277,501,523]),(819656,[1]),(819920,[]),(819664,[1]),(819288,[0,77,755,756,757,758,759,760]),(819800,[]),(819544,[19]),(819416,[0,77,761,762,763,764]),(819928,[]),(819672,[275]),(819808,[]),(819936,[]),(819816,[]),(819944,[765,766]),(819760,[767,768,769,770,771]),(819824,[772,773,774])]
def block7x20 : List Node := [(819888,[775,776]),(819952,[772,777]),(819793,[778]),(819537,[779]),(819761,[755,774]),(819953,[756,780]),(819820,[757,761]),(819884,[758,762]),(819542,[759,763,781]),(819670,[760,764,773,777]),(885441,[1]),(885137,[1]),(884995,[]),(885187,[]),(884996,[]),(885188,[]),(885356,[782,783]),(885420,[]),(884997,[782,784,785]),(885189,[783]),(884998,[786,787]),(885062,[788,789,790,791,792,793,794]),(885126,[795]),(885190,[787,796])]
def block7x21 : List Node := [(885078,[786,796]),(885206,[]),(950984,[19,275]),(950864,[]),(950360,[0,77,797,798,799,800]),(950872,[]),(950616,[20,801,802]),(950488,[0,77,803,804,805,806]),(951000,[]),(950744,[277,807,808]),(950368,[124,378,809,810,811,812]),(950880,[]),(950624,[501,801,807]),(950496,[125,379,813,814,815,816]),(951008,[]),(950752,[523,802,808]),(950888,[809,814]),(951016,[817,818]),(950832,[786,819,820,821,822]),(950896,[787,823]),(950960,[774,824,825,826,827,828,829]),(951024,[787,795,830]),(950993,[778]),(950737,[779])]
def block7x22 : List Node := [(950892,[797,803,809,831]),(950956,[798,804,814,832]),(950614,[795,799,805,811,815,823,830]),(950742,[800,806,812,816]),(1016408,[]),(1016536,[]),(1016416,[]),(1016544,[833,834]),(1016424,[835]),(1016552,[836,837,838,839,840]),(1016368,[777]),(1016432,[772,788,841,842,843]),(1016496,[]),(1016560,[767,772,844]),(1016369,[845]),(1016561,[788]),(1016428,[835,840]),(1016492,[]),(1016150,[846]),(1016278,[767,841,844]),(828104,[30,309]),(827848,[1,847]),(828112,[126,777,795]),(827856,[1,127])]
def block7x23 : List Node := [(827480,[0,77,848,849,850,851]),(827992,[]),(827736,[23,144,852,853,854,855]),(827608,[0,77,285,856,857,858,859,860]),(828120,[29,285]),(827864,[144,301,861,862,863,864]),(827488,[140,380,865,866,867,868]),(828000,[]),(827744,[130,504,852,861,869,870]),(827616,[141,381,871,872,873,874,875,876,877]),(828128,[878,879]),(827872,[131,528,853,862,880,881,882]),(828008,[865,874]),(828136,[132,883,884]),(827504,[142,382,772,787,845,885,886,887]),(828016,[774,845]),(827760,[133,767,854,863,869,881]),(827632,[143,383,772,787,888,889]),(828144,[]),(827888,[134,786,855,864,870,882]),(827985,[890]),(827729,[891]),(827762,[135,848,857,867,876,892]),(827890,[136,849,858,868,877,893])]
def block7x24 : List Node := [(828012,[137,651,709,850,859,865,886,888,894]),(828076,[138,851,860,874,887,889,895]),(893464,[]),(893592,[]),(893472,[896,897]),(893600,[]),(893480,[898,899,900,901,902]),(893608,[903]),(893488,[]),(893616,[]),(893633,[1]),(893329,[1]),(893298,[]),(893426,[]),(893548,[902,903]),(893612,[]),(959176,[23,144,301,504,528,767,786]),(959056,[]),(958552,[0,77,847,904,905,906,907,908]),(959064,[]),(958808,[30,847]),(958680,[0,77,909,910,911,912]),(959192,[]),(958936,[309])]
def block7x25 : List Node := [(959072,[]),(959200,[]),(959080,[913]),(959208,[914,915,916]),(959088,[]),(959216,[]),(959185,[890,904]),(958929,[891]),(958834,[905,909]),(958962,[906,910]),(959084,[907,911,913,916]),(959148,[908,912]),(1024600,[]),(1024728,[286,287]),(1024608,[]),(1024736,[]),(1024616,[917]),(1024744,[147,918,919,920]),(1024112,[156,384,772,780,787,921,922,923,924,925,926,927]),(1024624,[780,788,928,929,930,931]),(1024368,[148,777]),(1024240,[157,385,772,787,932,933]),(1024752,[]),(1024496,[149,795])]
def block7x26 : List Node := [(1024370,[152,893]),(1024498,[153,892]),(1024620,[154,917,920,926,932]),(1024684,[155,927,933]),(804552,[934]),(804296,[1,934,935]),(804560,[934]),(804304,[1,934,935]),(804384,[936]),(804448,[493,937]),(804512,[938,939]),(804576,[493,940]),(804392,[941]),(804456,[]),(804520,[942,943]),(804584,[944]),(803921,[941,944,945,946,947,948,949,950,951]),(804433,[952]),(804177,[953]),(804450,[]),(804514,[937,940,954]),(804163,[0,333]),(804227,[0,9]),(804102,[955,956,957,958])]
def block7x27 : List Node := [(804166,[948]),(804230,[959,960]),(804294,[949,961,962,963,964]),(804206,[950]),(804334,[951]),(869920,[519,965,966]),(869984,[]),(870048,[519,967]),(870112,[968]),(869928,[]),(869992,[]),(870056,[969,970]),(870120,[971,972]),(870081,[1,934,935]),(869777,[1,934,935]),(869929,[941]),(870121,[969,973]),(869986,[965,966,967,974]),(870050,[]),(869930,[941]),(870122,[970,975]),(869635,[77,250,288]),(869827,[43,77]),(869638,[976,977,978,979,980])]
def block7x28 : List Node := [(869702,[]),(869766,[981,982]),(869830,[983]),(869710,[976,984]),(869838,[949,985]),(869718,[977,986]),(869846,[949,987]),(869742,[950,980,983]),(869870,[951]),(935624,[935]),(935504,[935]),(935512,[0,337]),(935640,[0,8]),(935456,[965]),(935520,[519,988]),(935584,[989,990,991,992,993,994]),(935648,[519,968,995]),(935464,[]),(935528,[942,996]),(935592,[970]),(935656,[]),(935472,[977,997,998]),(935536,[]),(935600,[999,1000])]
def block7x29 : List Node := [(935664,[955,1001,1002]),(935121,[945,1003,1004,1005,1006]),(935633,[952]),(935377,[953]),(935465,[942,996,1007]),(935657,[]),(935522,[968,988,995,1008]),(935586,[]),(935246,[]),(935374,[955,1009,1010]),(935278,[1005]),(935406,[1006]),(1001048,[45,77]),(1001176,[77,252,289]),(1000992,[940]),(1001056,[493,1011]),(1001120,[]),(1001184,[493,936]),(1001000,[]),(1001064,[943,1012]),(1001128,[969]),(1001192,[]),(1001008,[976,1013,1014]),(1001072,[])]
def block7x30 : List Node := [(1001136,[1015,1016]),(1001200,[956,1017,1018]),(1001058,[]),(1001122,[936,1011,1019]),(1001002,[943,1012,1020]),(1001194,[]),(1000790,[]),(1000918,[956,1021,1022]),(1000814,[1005]),(1000942,[1006]),(812744,[14,265]),(812488,[1,1023]),(812752,[940,968]),(812496,[1]),(812128,[290,466,493,519,1024,1025]),(812640,[]),(812384,[936]),(812256,[291,467,493,519,1026,1027]),(812768,[]),(812512,[965]),(812584,[1028,1029]),(812648,[]),(812712,[1030,1031,1032]),(812776,[])]
def block7x31 : List Node := [(812625,[1033,1034]),(812369,[1035]),(812355,[0,339]),(812419,[0,15]),(812628,[1036]),(812692,[1034,1037]),(812294,[1038,1039,1040,1041,1042]),(812358,[]),(812422,[1043,1044]),(812486,[1045,1046,1047,1048]),(812398,[1024,1026]),(812526,[1025,1027]),(878120,[]),(878184,[]),(878248,[1049,1050,1051]),(878312,[]),(878273,[1]),(877969,[1]),(878121,[]),(878313,[1049]),(877827,[77,262,292]),(878019,[59,77]),(877828,[]),(878020,[])]
def block7x32 : List Node := [(878164,[]),(878228,[1034]),(877830,[1052,1053,1054,1055,1056]),(877894,[]),(877958,[1057,1058]),(878022,[]),(877902,[1052,1059]),(878030,[1060]),(877934,[]),(878062,[]),(943816,[936,965]),(943696,[]),(943192,[60,1023,1061,1062,1063,1064,1065,1066,1067,1068,1069,1070]),(943704,[0,60,344]),(943448,[14,1023]),(943320,[293,621,1071,1072,1073,1074]),(943832,[0,10,293]),(943576,[265]),(943712,[]),(943840,[]),(943656,[1075,1076]),(943720,[1030]),(943784,[1077,1078,1079,1080,1081,1082]),(943848,[])]
def block7x33 : List Node := [(943664,[1083,1084,1085,1086,1087,1088]),(943728,[1089]),(943792,[1090,1091]),(943856,[1038,1092,1093,1094]),(943825,[1033,1062]),(943569,[1035]),(943657,[1030,1063]),(943849,[1064]),(943700,[1065,1071]),(943764,[1066,1072]),(943438,[1067]),(943566,[1038,1068,1095,1096]),(943470,[1069,1073]),(943598,[1070,1074,1089,1094]),(1009240,[63,77]),(1009368,[77,266,294]),(1008736,[295,468,493,519,1097,1098]),(1009248,[]),(1008992,[940]),(1008864,[296,469,493,519,1099,1100]),(1009376,[]),(1009120,[968]),(1009192,[1101,1102,1103,1104]),(1009256,[])]
def block7x34 : List Node := [(1009320,[1049,1105,1106]),(1009384,[]),(1009200,[1052,1107,1108,1109,1110]),(1009264,[1111]),(1009328,[1112,1113]),(1009392,[1114,1115,1116]),(1009236,[1037]),(1009300,[1036]),(1009006,[1097,1099,1111,1116]),(1009134,[1098,1100]),(820936,[943,970]),(820680,[1,1117]),(820944,[]),(820688,[1]),(820832,[]),(820960,[942,1007]),(820840,[]),(820968,[1030,1118,1119]),(820817,[1120]),(820561,[1121]),(820547,[0,348]),(820611,[0,20]),(820844,[]),(820908,[])]
def block7x35 : List Node := [(820486,[1122,1123,1124]),(820550,[772,1125,1126]),(820614,[772,1127,1128]),(820678,[1129,1130]),(820494,[1126,1131,1132]),(820622,[1133]),(820566,[1134]),(820694,[1125,1127,1128]),(886465,[1]),(886161,[1]),(886019,[77,275,297]),(886211,[71,77]),(886020,[]),(886212,[]),(886380,[]),(886444,[]),(886021,[1135,1136]),(886213,[]),(886022,[787,1137,1138]),(886086,[1139,1140,1141,1142,1143,1144,1145]),(886150,[1146]),(886214,[787,1147]),(886102,[1137,1138,1147]),(886230,[])]
def block7x36 : List Node := [(952008,[]),(951888,[]),(951896,[0,350]),(952024,[0,19]),(951392,[298,470,1117,1148,1149,1150,1151,1152]),(951904,[]),(951648,[943,1117]),(951520,[299,471,1153,1154,1155,1156]),(952032,[]),(951776,[970]),(951912,[1148,1154]),(952040,[1157,1158]),(951856,[1137,1159,1160]),(951920,[787,1161]),(951984,[1126,1162,1163,1164,1165,1166,1167]),(952048,[787,1146]),(952017,[1120,1150]),(951761,[1121]),(951916,[1148,1168]),(951980,[1154,1169]),(951638,[1146,1151,1155,1161]),(951766,[1152,1156]),(1017432,[74,77]),(1017560,[77,277,300])]
def block7x37 : List Node := [(1017440,[]),(1017568,[969,973]),(1017448,[]),(1017576,[1049,1170,1171]),(1017392,[1127]),(1017456,[772,1139,1172,1173,1174]),(1017520,[]),(1017584,[772,1122]),(1017452,[]),(1017516,[]),(1017102,[1175,1176]),(1017230,[1139]),(1017174,[1177]),(1017302,[1122,1172]),(813256,[5,158,493,1178,1179,1180]),(813768,[1178]),(813512,[1,1181]),(813776,[493]),(813520,[1,1181]),(813608,[1182]),(813672,[]),(813736,[1183,1184,1185]),(813800,[]),(813137,[159,386,492,1186,1187,1188,1189,1190,1191,1192])]
def block7x38 : List Node := [(813649,[1193]),(813393,[1178,1194]),(813379,[]),(813443,[1188,1195,1196]),(813380,[]),(813444,[]),(813318,[1189,1197,1198,1199,1200,1201]),(813382,[]),(813446,[1190,1202,1203]),(813510,[1204,1205]),(813422,[1179,1191]),(813550,[1180,1192]),(617248,[1206]),(617312,[1206,1207]),(617376,[1208,1209]),(617440,[1210,1211,1212]),(617153,[160,387,493,497,519,1213,1214,1215,1216,1217]),(617409,[]),(617249,[1218,1219]),(617313,[1219]),(617377,[1220,1221,1222]),(617441,[]),(617218,[161,497,631,726,1223,1224,1225]),(617282,[521,1225])]
def block7x39 : List Node := [(617346,[547,1226,1227,1228,1229,1230,1231]),(617410,[162,572,631,727]),(617219,[1232]),(617283,[967,1232]),(617347,[988,1233,1234,1235,1236,1237,1238,1239]),(617411,[1239]),(617221,[1214,1240,1241,1242,1243,1244,1245,1246]),(617285,[1247]),(617349,[1248,1249,1250]),(617413,[1240,1251,1252,1253]),(616717,[163,388,651,1254,1255,1256,1257,1258,1259,1260,1261,1262,1263,1264]),(617229,[1255,1265,1266,1267,1268,1269,1270]),(617293,[1254,1270]),(616845,[164,389,709,1214,1240,1245,1251,1252,1255,1271,1272,1273,1274,1275]),(617357,[1255,1276,1277]),(617421,[1240,1278]),(617245,[1279,1280,1281,1282]),(617309,[1283,1284]),(617373,[1285,1286]),(617437,[1287,1288,1289,1290]),(617253,[1291]),(616805,[165,390,665,728,1179,1216,1246,1253,1262,1274,1291,1292,1293,1294,1295,1296,1297,1298,1299,1300]),(617317,[1292,1301,1302,1303,1304,1305,1306,1307,1308]),(617381,[1309])]
def block7x40 : List Node := [(616933,[166,391,666,729,1180,1217,1263,1275,1292,1309,1310,1311]),(617445,[1292,1312,1313]),(879144,[1314,1315]),(879208,[]),(879272,[1316,1317,1318]),(879336,[1319,1320]),(879297,[1,1181]),(878993,[1,1181]),(879145,[]),(879209,[1207,1314,1315,1321]),(879273,[1322,1323]),(879337,[1210,1316,1324]),(878851,[167,518,526,1325,1326]),(879043,[168,478,522,730]),(878852,[965,974]),(879044,[968,1008]),(878854,[1327,1328,1329,1330,1331,1332]),(878918,[]),(878982,[1333,1334]),(879046,[1335,1336,1337]),(878862,[1189,1214,1338,1339,1340,1341]),(878926,[1247,1327,1342]),(878990,[1248,1335,1343,1344,1345]),(879054,[1251,1346])]
def block7x41 : List Node := [(878870,[1189,1347]),(878998,[1214,1336,1348]),(878958,[1191,1216,1332,1337]),(879086,[1192,1217]),(682568,[4,169,519,610,631,1178,1240,1254,1291,1309]),(682768,[494,497,1349,1350,1351]),(682832,[170,1351]),(682896,[580]),(682960,[171,1213,1352,1353]),(682776,[937,1354,1355,1356]),(682840,[1356]),(682904,[1011,1357]),(682968,[1357]),(682784,[1358,1359]),(682848,[1359]),(682912,[1360,1361,1362,1363,1364,1365,1366]),(682976,[]),(682792,[1214,1367,1368,1369,1370,1371,1372,1373]),(682856,[1374]),(682920,[1375]),(682984,[1215,1376,1377,1378]),(682785,[1220]),(682849,[]),(682913,[1218,1379,1380,1381])]
def block7x42 : List Node := [(682977,[1381]),(682765,[1240,1278,1382,1383,1384,1385]),(682829,[]),(682893,[1254,1386,1387]),(682957,[1265]),(682781,[1388,1389,1390,1391]),(682845,[]),(682909,[1392,1393]),(682973,[1394,1395]),(682789,[1180]),(682341,[172,392,1180,1216,1309,1396,1397,1398,1399,1400,1401,1402,1403,1404]),(682853,[1396,1405,1406,1407,1408,1409,1410,1411,1412]),(682917,[1179]),(682469,[173,393,1179,1217,1291,1374,1378,1396]),(682981,[1396]),(944840,[519,1181]),(944720,[1178,1181]),(944728,[174,498,517]),(944856,[175,489,1213,1413,1414]),(944736,[940,954]),(944864,[936,1019]),(944680,[]),(944744,[1183,1415]),(944808,[1416,1417,1418,1419,1420,1421])]
def block7x43 : List Node := [(944872,[1182]),(944688,[1214,1422,1423,1424,1425,1426,1427]),(944752,[1204,1428]),(944816,[1336]),(944880,[1197,1215,1429,1430,1431]),(944849,[1193]),(944593,[1178,1194]),(944681,[1183,1358,1415]),(944745,[]),(944809,[1182,1360,1432,1433,1434]),(944873,[]),(944398,[1204,1367,1435,1436,1437,1438]),(944462,[]),(944526,[1439,1440]),(944590,[1197,1375]),(944494,[1216]),(944622,[1217,1428,1431]),(1010264,[479]),(1010392,[1441,1442]),(1010272,[]),(1010400,[]),(1010216,[1314]),(1010280,[]),(1010344,[1316,1443,1444])]
def block7x44 : List Node := [(1010408,[]),(1010224,[1327,1445,1446,1447,1448]),(1010288,[1205]),(1010352,[1335]),(1010416,[1449,1450]),(1009942,[1205,1240]),(1010070,[1254]),(1010030,[1309]),(1010158,[1291]),(821960,[942,969]),(821704,[1,1451,1452]),(821968,[]),(821712,[1,1451]),(821864,[493,1358]),(821992,[493,1183]),(821329,[176,394,1453,1454]),(821841,[1455]),(821585,[1456]),(821571,[]),(821635,[501,606,1457,1458]),(821572,[]),(821636,[943,1020]),(821510,[1459,1460,1461]),(821574,[772,1462,1463])]
def block7x45 : List Node := [(821638,[772,1464,1465]),(821702,[1466,1467]),(821518,[1463,1468,1469]),(821646,[1470]),(821590,[1471]),(821718,[1462,1464,1465,1472]),(887489,[1,1451]),(887185,[1,1451]),(887043,[1473,1474]),(887235,[]),(887044,[]),(887236,[]),(887045,[519,1314,1321]),(887237,[519,1207]),(887046,[787,1475]),(887110,[1476,1477,1478,1479,1480,1481,1482]),(887174,[1483]),(887238,[787,1484]),(887126,[1475,1484,1485]),(887254,[]),(953032,[1451]),(952912,[1451]),(952920,[177,396]),(953048,[1486,1487])]
def block7x46 : List Node := [(952416,[177,1322,1433,1452,1488,1489,1490,1491]),(952928,[]),(952672,[942,1452]),(952544,[396,1323,1434,1492,1493,1494]),(953056,[]),(952800,[969]),(952936,[493,1360]),(953064,[493,1182,1432]),(952880,[1475,1495,1496]),(952944,[787,1497]),(953008,[1463,1498,1499,1500,1501,1502,1503]),(953072,[787,1483,1504]),(953041,[1455,1488]),(952785,[1456]),(952662,[1483,1490,1493,1497,1504]),(952790,[1491,1494]),(1018456,[]),(1018584,[523,527,1505,1506]),(1018464,[]),(1018592,[970,975]),(1018472,[519,1210]),(1018600,[519,1316,1324]),(1018416,[1464]),(1018480,[772,1476,1507,1508,1509])]
def block7x47 : List Node := [(1018544,[]),(1018608,[772,1459]),(1018126,[1510,1511]),(1018254,[1476]),(1018198,[1512]),(1018326,[1459,1509]),(822984,[1030,1049,1183,1316]),(822728,[1]),(822992,[]),(822736,[1]),(822865,[1513]),(822609,[1219,1514]),(822595,[]),(822659,[1515,1516]),(822596,[]),(822660,[]),(822341,[179,397,493,519,1517,1518,1519,1520]),(822853,[1182]),(822597,[]),(822405,[180,398,493,519,1521,1522]),(822917,[1314]),(822661,[]),(822534,[1523,1524,1525,1526,1527]),(822598,[772,1528,1529])]
def block7x48 : List Node := [(822662,[772,1530]),(822726,[1531,1532]),(822542,[1517,1529]),(822670,[1518,1533]),(822614,[1519,1521,1534]),(822742,[1520,1522,1528,1530]),(888513,[1]),(888209,[1]),(888067,[181,1535,1536]),(888259,[182]),(888068,[]),(888260,[]),(888069,[]),(888261,[]),(888070,[787,1537,1538]),(888134,[1539,1540,1541,1542,1543,1544,1545]),(888198,[1546]),(888262,[787,1547]),(888150,[1537,1538,1547]),(888278,[]),(954056,[1182,1314]),(953936,[]),(953944,[183,400]),(954072,[1548,1549])]
def block7x49 : List Node := [(953440,[183,1221,1379,1550,1551,1552]),(953952,[]),(953696,[1030,1553,1554]),(953568,[400,1222,1380,1555,1556,1557]),(954080,[]),(953824,[1049,1558,1559]),(953448,[185,401,493,519,1560,1561]),(953960,[]),(953704,[1183,1553,1558]),(953576,[186,402,493,519,1562,1563]),(954088,[]),(953832,[1316,1554,1559]),(953904,[1537,1564,1565,1566,1567]),(953968,[787,1568]),(954032,[1529,1569,1570,1571,1572,1573,1574]),(954096,[787,1546]),(954065,[1513]),(953809,[1381,1514]),(953686,[1546,1551,1556,1560,1562,1568]),(953814,[1552,1557,1561,1563]),(1019480,[187]),(1019608,[188,1575,1576,1577,1578]),(1019488,[]),(1019616,[1579,1580])]
def block7x50 : List Node := [(1019496,[]),(1019624,[]),(1019440,[1530]),(1019504,[772,1539,1581,1582,1583]),(1019568,[]),(1019632,[772,1523,1584]),(1019150,[1585]),(1019278,[1539]),(1019222,[1586]),(1019350,[1523,1583,1584]),(800456,[1127,1146]),(800200,[1]),(800464,[29,286]),(800208,[1,1587,1588]),(799840,[311,472,1132,1176,1279,1588,1589,1590,1591,1592]),(800352,[]),(800096,[956,1588,1593,1594]),(799968,[312,473,1391,1595,1596,1597]),(800480,[]),(800224,[977,1598,1599]),(800360,[1279,1391]),(800488,[1600,1601]),(799856,[313,474,772,787,1175,1281,1388,1602]),(800368,[1126,1131,1175])]
def block7x51 : List Node := [(800112,[1122,1593,1598]),(799984,[314,475,772,787,1282,1389]),(800496,[]),(800240,[1137,1594,1599]),(800337,[1603]),(800081,[1590,1604]),(800113,[1591,1596,1605]),(800241,[1592,1597,1606]),(800067,[0,357]),(800131,[0,30]),(865840,[]),(865968,[]),(865985,[1]),(865681,[1]),(865649,[]),(865777,[]),(865539,[77,301,315]),(865731,[77,194]),(865540,[976,984]),(865732,[]),(865541,[1052,1059,1283,1607,1608]),(865733,[1284]),(931528,[956,977,1122,1137]),(931408,[])]
def block7x52 : List Node := [(931416,[77,195]),(931544,[77,309,316]),(931424,[]),(931552,[]),(931432,[]),(931560,[1609,1610]),(930928,[317,476,772,787,1133,1285,1392,1611,1612,1613]),(931440,[1133,1139,1614,1615]),(931184,[1127]),(931056,[318,477,772,787,1286,1393]),(931568,[]),(931312,[1146]),(931537,[1603]),(931281,[1604,1616]),(931185,[1606]),(931313,[1605]),(996440,[146,985,1010,1060,1096,1289,1394,1587,1616,1617,1618,1619]),(996952,[0,146,365]),(996696,[29,1587]),(996568,[319,856,1290,1395,1620,1621]),(997080,[0,23,319]),(996824,[286]),(996960,[]),(997088,[955,1009])]
def block7x53 : List Node := [(996968,[1287]),(997096,[1038,1095,1288,1622,1623]),(996976,[]),(997104,[]),(996721,[1618,1620]),(996849,[1619,1621]),(808648,[1464,1483]),(808392,[1]),(808656,[1205,1336]),(808400,[1,1624,1625]),(808032,[199,1338,1435,1469,1511,1625,1626,1627,1628,1629]),(808544,[]),(808288,[955,1625,1630,1631]),(808160,[406,1339,1436,1632,1633,1634]),(808672,[]),(808416,[976,1635,1636]),(808552,[493,1367]),(808680,[493,1204]),(808048,[201,403,772,787,1340,1437,1510,1637]),(808560,[1463,1468,1510]),(808304,[1459,1630,1635]),(808176,[202,404,772,787,1341,1438]),(808688,[]),(808432,[1475,1631,1636])]
def block7x54 : List Node := [(808529,[1638]),(808273,[1626,1639]),(808305,[1627,1633,1640]),(808433,[1628,1634,1641]),(808259,[199,406]),(808323,[1642,1643]),(874177,[1]),(873873,[1]),(873841,[]),(873969,[]),(873731,[203,528,535,1644,1645]),(873923,[204]),(873732,[977,986]),(873924,[]),(873733,[519,1327,1342]),(873925,[519,1247]),(873734,[]),(873926,[]),(939720,[955,976,1459,1475]),(939600,[]),(939608,[]),(939736,[1646,1647]),(939616,[]),(939744,[])]
def block7x55 : List Node := [(939624,[519,1248]),(939752,[519,1335,1343]),(939120,[205,407,772,787,1344,1439,1470,1648,1649,1650]),(939632,[1470,1476,1651,1652]),(939376,[1464]),(939248,[206,408,772,787,1345,1440]),(939760,[]),(939504,[1483]),(939729,[1638]),(939473,[1639,1653,1654]),(939377,[1641]),(939505,[1640,1654]),(1005144,[207]),(1005272,[208,504,607,1655,1656]),(1005152,[]),(1005280,[956,1021]),(1004648,[209,409,536,608,987,1022,1251,1624,1653,1657,1658,1659]),(1005160,[493,1251,1375]),(1004904,[1205,1624]),(1004776,[210,410,1346,1660,1661,1662]),(1005288,[493,1197,1346]),(1005032,[1336]),(1005168,[]),(1005296,[])]
def block7x56 : List Node := [(1004913,[1657,1661]),(1005041,[1654,1658,1662]),(816840,[1254,1530,1546]),(816584,[1,1255]),(816848,[1204,1335]),(816592,[1,1663]),(816224,[211,1266,1382,1664,1665,1666]),(816736,[]),(816480,[1038,1258,1667,1668,1669,1670]),(816352,[416,1267,1383,1671,1672,1673,1674,1675,1676]),(816864,[1677,1678]),(816608,[1052,1259,1679,1680,1681,1682,1683]),(816232,[213,411,493,519,1684,1685]),(816744,[]),(816488,[1197,1240,1667,1680,1686,1687]),(816360,[214,412,493,519,1347,1660,1688,1689]),(816872,[1205,1347]),(816616,[1240,1327,1668,1681,1690,1691]),(816240,[215,413,772,787,1268,1384,1585,1692]),(816752,[1529,1585]),(816496,[1260,1523,1669,1682,1686,1690]),(816368,[216,414,772,787,1269,1385]),(816880,[]),(816624,[1261,1537,1670,1683,1687,1691])]
def block7x57 : List Node := [(816721,[1270,1693]),(816465,[1694]),(816497,[1262,1664,1675,1684,1688,1695]),(816625,[1263,1665,1676,1685,1689,1696]),(816451,[211,416]),(816515,[1264,1697,1698]),(882369,[1]),(882065,[1]),(882033,[]),(882161,[]),(881923,[217,1699,1700,1701,1702]),(882115,[218]),(881924,[1703,1704]),(882116,[]),(881925,[]),(882117,[]),(881926,[]),(882118,[]),(947912,[1038,1052,1197,1240,1327,1523,1537]),(947792,[]),(947800,[219]),(947928,[220,1271,1705,1706]),(947808,[]),(947936,[])]
def block7x58 : List Node := [(947816,[]),(947944,[1336,1348]),(947312,[221,417,772,787,1276,1386,1533,1707,1708,1709,1710,1711]),(947824,[1533,1539,1712,1713,1714,1715]),(947568,[1272,1530]),(947440,[222,418,772,787,1277,1387]),(947952,[]),(947696,[1273,1546]),(947921,[1693]),(947665,[1694,1716]),(947569,[1274,1696]),(947697,[1275,1695]),(1013336,[223]),(1013464,[224,1717,1718]),(1013344,[]),(1013472,[]),(1012840,[225,419,493,519,1663,1716,1719,1720]),(1013352,[]),(1013096,[1204,1663]),(1012968,[226,420,493,519,1721,1722]),(1013480,[]),(1013224,[1335]),(1013360,[]),(1013488,[])]
def block7x59 : List Node := [(1013105,[1719,1721]),(1013233,[1720,1722]),(825032,[772]),(824776,[1]),(824528,[7,227,772,1180,1291,1723]),(825040,[1723]),(824784,[1]),(824928,[]),(825056,[]),(824936,[]),(825064,[]),(824944,[]),(825072,[1724,1725]),(824913,[1723,1726]),(824657,[1727]),(824643,[]),(824707,[1728,1729]),(366273,[228,421,772,787,1292,1396,1730,1731,1732,1733,1734,1735,1736,1737]),(366529,[1738,1739,1740,1741,1742,1743,1744,1745]),(366082,[1297,1401,1730,1738,1746,1747,1748,1749,1750,1751,1752,1753,1754,1755]),(366338,[231,424,1747,1756,1757]),(366402,[796,1746,1758,1759,1760,1761,1762,1763]),(366466,[823,1764,1765,1766,1767,1768,1769,1770]),(366274,[1298,1402,1731,1739,1747,1764,1771,1772,1773,1774,1775,1776,1777,1778])]
def block7x60 : List Node := [(366530,[230,232,422,425,1747]),(366083,[422,1299,1403,1732,1740,1750,1773,1779,1780,1781,1782,1783,1784,1785]),(366339,[1780]),(366403,[1147,1779,1786,1787,1788,1789,1790,1791]),(366467,[1161,1792,1793,1794,1795,1796,1797,1798]),(366275,[230,1300,1404,1733,1741,1751,1774,1780,1792,1799,1800,1801,1802,1803]),(366531,[1780]),(366084,[233,426,1397,1734,1742,1752,1775,1782,1800,1804,1805,1806,1807,1808]),(366340,[1805,1809]),(366404,[1484,1804,1809,1810,1811,1812,1813,1814,1815]),(366468,[1497,1816,1817,1818,1819,1820,1821,1822]),(366276,[234,427,1294,1735,1743,1753,1776,1783,1801,1805,1816,1823,1824,1825]),(366532,[1805]),(366085,[235,428,1736,1744,1754,1777,1784,1802,1807,1824,1826,1827,1828,1829]),(366341,[1295,1399,1827,1830,1831]),(366405,[1547,1826,1832,1833,1834,1835,1836,1837]),(366469,[1568,1838,1839,1840,1841,1842,1843,1844]),(366277,[236,429,1737,1745,1755,1778,1785,1803,1808,1825,1827,1838,1845,1846]),(366533,[1294,1296,1397,1400,1827]),(890561,[1]),(890257,[1]),(889859,[846,885,1305,1409,1738,1764,1847,1848]),(890371,[788,1730,1849,1850,1851,1852,1853,1854]),(890115,[239,432,786,846,1855,1856])]
def block7x61 : List Node := [(890051,[781,921,1306,1410,1739,1746,1857,1858]),(890563,[774,1731,1859,1860,1861,1862,1863,1864]),(890307,[238,240,430,433,781,795]),(889860,[430,1177,1307,1411,1602,1740,1792,1865]),(890372,[1139,1732,1849,1859,1866,1867,1868,1869]),(890116,[1137,1177]),(890052,[238,1134,1308,1412,1611,1741,1779,1870]),(890564,[1126,1733,1850,1860,1871,1872,1873,1874]),(890308,[1134,1146]),(889861,[241,434,1405,1512,1637,1742,1816,1875]),(890373,[1476,1734,1851,1861,1866,1871,1876,1877]),(890117,[1475,1485,1512]),(890053,[242,435,1302,1471,1648,1743,1804,1878]),(890565,[1463,1735,1852,1862,1867,1872,1879,1880]),(890309,[1471,1483]),(889862,[243,436,1586,1692,1744,1838,1881,1882]),(890374,[1539,1736,1853,1863,1868,1873,1876,1879]),(890118,[1303,1407,1537,1586,1883,1884]),(890054,[244,437,1534,1707,1745,1826,1885,1886]),(890566,[1529,1737,1854,1864,1869,1874,1877,1880]),(890310,[1302,1304,1405,1408,1534,1546]),(956104,[787]),(955472,[6,245,787,1179,1309,1723,1746,1764,1779,1792,1804,1816,1826,1838]),(955984,[774,788,1126,1139,1463,1476,1529,1539,1723])]
def block7x62 : List Node := [(955992,[]),(956120,[1887,1888]),(956000,[]),(956128,[]),(956008,[]),(956136,[]),(956016,[]),(956144,[1889,1890]),(956113,[1723,1726]),(955857,[1727]),(497424,[773,1891,1892]),(497488,[246]),(497552,[841]),(497616,[247,1893,1894,1895,1896]),(497432,[1125,1897,1898]),(497496,[]),(497560,[1172]),(497624,[1899,1900]),(497440,[1462,1901,1902,1903]),(497504,[1903]),(497568,[1509]),(497632,[1904,1905]),(497448,[1528,1906,1907]),(497512,[1310])]
def block7x63 : List Node := [(497576,[1583]),(497640,[1311,1908,1909,1910,1911]),(1021528,[248,777]),(1021656,[249,767,1912,1913,1914,1915]),(1021536,[1127]),(1021664,[1122,1916,1917]),(1021544,[1464,1472]),(1021672,[1459,1918,1919]),(1021552,[1312,1530]),(1021680,[1313,1523,1920,1921,1922,1923])]
def block8x0 : List Node := [(776,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27]),(328,[2,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93]),(840,[0,3,21,22,23,40,41,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135]),(904,[1,107,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164]),(456,[40,41,137,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224]),(968,[4,40,41,106,136,138,155,156,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,256,257,258,259,260]),(784,[5,42,139,181,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288]),(848,[43,95,182,227,261,263,283,284,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312]),(912,[7,44,141,183,262,298,313,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337,338]),(976,[45,97,184,225,264,297,313,314,333,334,339,340,341,342,343,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,359,360,361,362,363,364]),(792,[9,46,47,108,143,157,185,271,321,365,366,367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391,392,393,394,395,396,397]),(856,[48,99,186,231,290,345,365,367,389,390,398,399,400,401,402,403,404,405,406,407,408,409,410,411,412,413,414,415]),(920,[11,49,145,187,273,323,366,403,416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439,440,441,442,443]),(984,[50,51,101,109,158,188,229,292,341,368,402,416,417,434,435,436,444,445,446,447,448,449,450,451,452,453,454,455,456,457,458,459,460,461,462,463]),(800,[13,52,147,189,275,325,381,426,464,465,466,467,468,469,470,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,488,489]),(864,[53,103,190,235,294,351,399,454,464,466,482,483,490,491,492,493,494,495,496,497,498,499,500,501,502,503,504,505]),(928,[15,54,149,191,277,327,383,428,465,491,506,507,508,509,510,511,512,513,514,515,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,531]),(992,[55,105,192,233,296,349,401,452,467,490,506,507,526,527,532,533,534,535,536,537,538,539,540,541,542,543,544,545,546,547]),(808,[17,56,57,110,151,159,193,279,329,385,430,478,484,522,542,548,549,550,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565,566,567,568,569,570,571,572,573,574,575,576,577]),(872,[58,127,194,239,306,355,411,458,501,540,548,550,572,573,578,579,580,581,582,583,584,585,586,587,588,589,590,591]),(936,[19,59,153,195,281,331,387,432,480,524,549,587,592,593,594,595,596,597,598,599,600,601,602,603,604,605,606,607,608,609,610,611]),(1000,[60,61,111,128,160,196,237,307,353,412,456,485,502,538,543,551,586,592,593,606,607,612,613,614,615,616,617,618,619,620,621,622,623,624,625,626,627]),(785,[5,112,225,241,628,629,630,631,632,633,634,635,636,637,638,639,640,641,642,643,644,645,646,647,648,649,650,651,652]),(849,[95,113,141,242,628,630,640,641,642,653,654,655,656,657,658,659,660,661,662,663,664,665,666,667,668,669,670,671,672,673,674,675,676,677,678,679,680])]
def block8x1 : List Node := [(913,[7,114,227,243,629,662,681,682,683,684,685,686,687,688,689,690,691,692,693,694,695,696,697,698,699,700,701,702,703,704,705,706,707]),(977,[97,115,139,244,631,661,681,682,697,698,699,708,709,710,711,712,713,714,715,716,717,718,719,720,721,722,723,724,725,726,727,728,729]),(793,[9,116,229,245,632,685,730,731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749,750,751,752,753,754,755]),(857,[99,117,145,246,654,712,730,732,744,745,756,757,758,759,760,761,762,763,764,765,766,767,768,769,770,771,772,773,774,775,776,777]),(921,[11,118,231,247,634,687,731,761,778,779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797,798,799,800,801,802,803,804,805]),(985,[101,119,143,248,656,710,733,760,778,779,796,797,806,807,808,809,810,811,812,813,814,815,816,817,818,819,820,821,822,823,824,825]),(801,[13,120,233,249,636,663,689,700,740,762,788,798,826,827,828,829,830,831,832,833,834,835,836,837,838,839,840,841,842,843,844,845,846,847]),(865,[103,121,149,250,658,716,757,816,826,828,834,835,848,849,850,851,852,853,854,855,856,857,858,859,860,861,862,863]),(929,[15,122,235,251,638,691,742,790,827,849,864,865,866,867,868,869,870,871,872,873,874,875,876,877,878,879,880,881,882,883,884,885]),(993,[105,123,147,252,660,664,701,714,759,763,799,814,829,848,864,865,880,881,886,887,888,889,890,891,892,893,894,895,896,897,898,899,900,901]),(794,[62,197,271,341,632,710,902,903,904,905,906,907,908,909,910,911,912,913,914,915,916,917,918,919,920,921,922,923]),(602,[24,63,124,161,198,253,391,392,408,437,438,460,486,496,528,544,576,590,610,626,748,768,800,822,838,854,882,896,902,924,925,926,927,928,929,930,931,932,933,934,935,936,937,938,939,940,941,942,943,944,945,946,947,948,949,950,951,952,953,954,955,956,957,958,959,960,961]),(858,[64,199,285,290,299,323,335,357,393,439,643,654,665,687,702,722,903,905,911,912,913,928,929,962,963,964,965,966,967,968,969,970,971,972,973,974,975,976,977,978,979,980,981,982,983,984,985,986,987]),(666,[25,65,125,162,200,254,394,409,440,461,487,497,529,545,577,591,611,627,749,769,801,823,839,855,883,897,928,929,988,989,990,991,992,993,994,995,996,997,998,999,1000,1001,1002,1003,1004,1005,1006,1007,1008,1009,1010,1011,1012,1013,1014,1015,1016,1017,1018,1019,1020,1021,1022]),(922,[66,201,273,286,300,336,345,358,634,644,666,703,712,723,904,928,929,967,1023,1024,1025,1026,1027,1028,1029,1030,1031,1032,1033,1034,1035,1036,1037,1038,1039,1040,1041,1042,1043,1044,1045,1046,1047,1048]),(986,[67,202,292,321,395,441,656,685,906,966,988,1023,1024,1037,1038,1049,1050,1051,1052,1053,1054,1055,1056,1057,1058,1059,1060,1061,1062,1063,1064]),(802,[68,203,275,301,349,359,636,667,714,724,907,968,1029,1039,1065,1066,1067,1068,1069,1070,1071,1072,1073,1074,1075,1076,1077,1078,1079,1080,1081,1082,1083,1084,1085]),(866,[69,204,294,327,658,691,963,969,1040,1055,1065,1067,1071,1072,1073,1086,1087,1088,1089,1090,1091,1092,1093,1094,1095,1096,1097,1098,1099]),(930,[70,205,277,351,638,716,909,970,1031,1041,1066,1087,1100,1101,1102,1103,1104,1105,1106,1107,1108,1109,1110,1111,1112,1113,1114,1115,1116,1117,1118,1119]),(994,[71,206,296,302,325,360,660,668,689,725,965,971,1042,1053,1068,1086,1100,1101,1116,1117,1120,1121,1122,1123,1124,1125,1126,1127,1128,1129,1130,1131,1132,1133]),(803,[72,207,381,452,740,814,907,930,1005,1053,1134,1135,1136,1137,1138,1139,1140,1141,1142,1143,1144,1145,1146,1147,1148,1149,1150,1151,1152,1153,1154,1155,1156,1157]),(867,[73,208,399,428,757,790,931,963,1006,1031,1134,1136,1138,1139,1158,1159,1160,1161,1162,1163,1164,1165,1166,1167,1168,1169,1170,1171]),(931,[74,209,383,454,742,816,909,932,1007,1055,1135,1159,1172,1173,1174,1175,1176,1177,1178,1179,1180,1181,1182,1183,1184,1185,1186,1187,1188,1189,1190,1191,1192,1193,1194,1195]),(995,[75,210,401,426,759,788,933,965,1008,1029,1137,1158,1172,1173,1192,1193,1196,1197,1198,1199,1200,1201,1202,1203,1204,1205,1206,1207,1208,1209])]
def block8x2 : List Node := [(781,[17,130,237,255,647,693,750,792,840,844,876,898,952,1013,1210,1211,1212,1213,1214,1215,1216,1217,1218,1219,1220,1221,1222,1223,1224,1225,1226,1227,1228,1229,1230,1231,1232,1233]),(845,[127,131,153,256,672,675,704,720,771,774,802,820,859,894,953,1014,1210,1212,1228,1229,1234,1235,1236,1237,1238,1239,1240,1241,1242,1243,1244,1245]),(909,[128,132,151,257,673,718,772,818,845,860,892,899,954,1015,1211,1237,1246,1247,1248,1249,1250,1251,1252,1253,1254,1255,1256,1257,1258,1259,1260,1261,1262,1263]),(973,[19,133,239,258,650,676,695,705,753,775,794,803,843,878,955,1016,1213,1236,1246,1247,1260,1261,1264,1265,1266,1267,1268,1269,1270,1271,1272,1273,1274,1275,1276,1277]),(789,[80,211,279,353,647,718,918,980,1033,1043,1078,1082,1112,1130,1278,1279,1280,1281,1282,1283,1284,1285,1286,1287,1288,1289,1290,1291,1292,1293,1294,1295,1296,1297,1298,1299,1300,1301]),(853,[81,212,306,309,331,361,672,677,695,726,977,981,1044,1059,1095,1128,1278,1280,1296,1297,1302,1303,1304,1305,1306,1307,1308,1309,1310,1311,1312,1313]),(917,[82,213,307,329,673,693,978,982,1045,1057,1083,1096,1126,1131,1279,1303,1314,1315,1316,1317,1318,1319,1320,1321,1322,1323,1324,1325,1326,1327,1328,1329,1330,1331]),(981,[83,214,281,310,355,362,650,678,720,727,921,983,1035,1046,1081,1114,1281,1302,1314,1315,1328,1329,1332,1333,1334,1335,1336,1337,1338,1339,1340,1341,1342,1343,1344,1345]),(797,[84,215,385,456,750,818,918,946,947,984,1009,1057,1061,1150,1154,1188,1206,1346,1347,1348,1349,1350,1351,1352,1353,1354,1355,1356,1357,1358,1359,1360,1361,1362,1363,1364,1365,1366,1367,1368,1369,1370,1371,1372,1373]),(861,[85,216,411,432,771,794,948,977,1010,1035,1167,1204,1346,1348,1368,1369,1374,1375,1376,1377,1378,1379,1380,1381,1382,1383,1384,1385]),(925,[86,217,412,430,772,792,949,950,978,985,1011,1033,1062,1155,1168,1202,1207,1347,1375,1386,1387,1388,1389,1390,1391,1392,1393,1394,1395,1396,1397,1398,1399,1400,1401,1402,1403]),(989,[87,218,387,458,753,820,921,951,1012,1059,1153,1190,1349,1374,1386,1387,1400,1401,1404,1405,1406,1407,1408,1409,1410,1411,1412,1413,1414,1415,1416,1417]),(805,[88,219,478,538,840,892,956,1017,1078,1126,1150,1202,1418,1419,1420,1421,1422,1423,1424,1425,1426,1427,1428,1429,1430,1431,1432]),(357,[26,89,134,163,220,259,287,311,337,363,396,414,442,462,574,588,608,624,651,679,706,728,754,776,804,824,922,957,986,1018,1047,1063,1230,1238,1262,1276,1298,1304,1330,1344,1370,1376,1402,1416,1420,1433,1434,1435,1436,1437,1438,1439,1440,1441,1442,1443,1444,1445,1446,1447,1448,1449,1450,1451,1452,1453,1454,1455,1456,1457,1458]),(869,[90,221,488,501,504,524,530,546,846,859,862,878,884,900,958,1019,1084,1095,1098,1114,1118,1132,1156,1167,1170,1190,1194,1208,1418,1421,1429,1430,1433,1434,1459,1460,1461,1462,1463,1464,1465,1466,1467,1468,1469,1470,1471,1472,1473,1474,1475,1476,1477,1478,1479,1480,1481,1482,1483,1484]),(933,[91,222,502,522,860,876,959,1020,1096,1112,1168,1188,1419,1460,1485,1486,1487,1488,1489,1490,1491,1492,1493,1494,1495,1496,1497]),(485,[27,92,135,164,223,260,288,312,338,364,397,415,443,463,575,589,609,625,652,680,707,729,755,777,805,825,923,960,987,1021,1048,1064,1231,1239,1263,1277,1299,1305,1331,1345,1371,1377,1403,1417,1433,1434,1486,1498,1499,1500,1501,1502,1503,1504,1505,1506,1507,1508,1509,1510,1511,1512,1513]),(997,[93,224,480,489,505,531,540,547,843,847,863,885,894,901,961,1022,1081,1085,1099,1119,1128,1133,1153,1157,1171,1195,1204,1209,1422,1433,1434,1459,1485,1487,1496,1497,1514,1515,1516,1517,1518,1519,1520,1521])]
def block9x0 : List Node := [(0,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65])]
def blocks : Nat → List (List Node)
  | 4 => [block4x0]
  | 5 => [block5x0,block5x1,block5x2,block5x3,block5x4]
  | 6 => [block6x0,block6x1,block6x2,block6x3,block6x4,block6x5,block6x6,block6x7,block6x8,block6x9,block6x10,block6x11,block6x12,block6x13,block6x14,block6x15,block6x16,block6x17,block6x18,block6x19,block6x20,block6x21,block6x22,block6x23,block6x24,block6x25,block6x26,block6x27,block6x28,block6x29,block6x30,block6x31,block6x32,block6x33,block6x34,block6x35,block6x36,block6x37,block6x38,block6x39,block6x40,block6x41,block6x42,block6x43,block6x44,block6x45,block6x46,block6x47,block6x48,block6x49,block6x50,block6x51,block6x52,block6x53,block6x54,block6x55,block6x56,block6x57,block6x58,block6x59,block6x60,block6x61,block6x62,block6x63,block6x64,block6x65,block6x66,block6x67,block6x68,block6x69,block6x70,block6x71,block6x72,block6x73,block6x74,block6x75,block6x76,block6x77,block6x78,block6x79,block6x80]
  | 7 => [block7x0,block7x1,block7x2,block7x3,block7x4,block7x5,block7x6,block7x7,block7x8,block7x9,block7x10,block7x11,block7x12,block7x13,block7x14,block7x15,block7x16,block7x17,block7x18,block7x19,block7x20,block7x21,block7x22,block7x23,block7x24,block7x25,block7x26,block7x27,block7x28,block7x29,block7x30,block7x31,block7x32,block7x33,block7x34,block7x35,block7x36,block7x37,block7x38,block7x39,block7x40,block7x41,block7x42,block7x43,block7x44,block7x45,block7x46,block7x47,block7x48,block7x49,block7x50,block7x51,block7x52,block7x53,block7x54,block7x55,block7x56,block7x57,block7x58,block7x59,block7x60,block7x61,block7x62,block7x63]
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
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock5x4 : block5x4.all (nodeTest 4)=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem valid5 : ValidLevel 5 := by
  apply liftLevel valid4
  simp only [blocks,List.all_cons,List.all_nil,vblock5x0,vblock5x1,vblock5x2,vblock5x3,vblock5x4,Bool.true_and]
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
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x68 : block6x68.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x69 : block6x69.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x70 : block6x70.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x71 : block6x71.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x72 : block6x72.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x73 : block6x73.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x74 : block6x74.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x75 : block6x75.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x76 : block6x76.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x77 : block6x77.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x78 : block6x78.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x79 : block6x79.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock6x80 : block6x80.all (nodeTest 5)=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem valid6 : ValidLevel 6 := by
  apply liftLevel valid5
  simp only [blocks,List.all_cons,List.all_nil,vblock6x0,vblock6x1,vblock6x2,vblock6x3,vblock6x4,vblock6x5,vblock6x6,vblock6x7,vblock6x8,vblock6x9,vblock6x10,vblock6x11,vblock6x12,vblock6x13,vblock6x14,vblock6x15,vblock6x16,vblock6x17,vblock6x18,vblock6x19,vblock6x20,vblock6x21,vblock6x22,vblock6x23,vblock6x24,vblock6x25,vblock6x26,vblock6x27,vblock6x28,vblock6x29,vblock6x30,vblock6x31,vblock6x32,vblock6x33,vblock6x34,vblock6x35,vblock6x36,vblock6x37,vblock6x38,vblock6x39,vblock6x40,vblock6x41,vblock6x42,vblock6x43,vblock6x44,vblock6x45,vblock6x46,vblock6x47,vblock6x48,vblock6x49,vblock6x50,vblock6x51,vblock6x52,vblock6x53,vblock6x54,vblock6x55,vblock6x56,vblock6x57,vblock6x58,vblock6x59,vblock6x60,vblock6x61,vblock6x62,vblock6x63,vblock6x64,vblock6x65,vblock6x66,vblock6x67,vblock6x68,vblock6x69,vblock6x70,vblock6x71,vblock6x72,vblock6x73,vblock6x74,vblock6x75,vblock6x76,vblock6x77,vblock6x78,vblock6x79,vblock6x80,Bool.true_and]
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
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x59 : block7x59.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x60 : block7x60.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x61 : block7x61.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x62 : block7x62.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vblock7x63 : block7x63.all (nodeTest 6)=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem valid7 : ValidLevel 7 := by
  apply liftLevel valid6
  simp only [blocks,List.all_cons,List.all_nil,vblock7x0,vblock7x1,vblock7x2,vblock7x3,vblock7x4,vblock7x5,vblock7x6,vblock7x7,vblock7x8,vblock7x9,vblock7x10,vblock7x11,vblock7x12,vblock7x13,vblock7x14,vblock7x15,vblock7x16,vblock7x17,vblock7x18,vblock7x19,vblock7x20,vblock7x21,vblock7x22,vblock7x23,vblock7x24,vblock7x25,vblock7x26,vblock7x27,vblock7x28,vblock7x29,vblock7x30,vblock7x31,vblock7x32,vblock7x33,vblock7x34,vblock7x35,vblock7x36,vblock7x37,vblock7x38,vblock7x39,vblock7x40,vblock7x41,vblock7x42,vblock7x43,vblock7x44,vblock7x45,vblock7x46,vblock7x47,vblock7x48,vblock7x49,vblock7x50,vblock7x51,vblock7x52,vblock7x53,vblock7x54,vblock7x55,vblock7x56,vblock7x57,vblock7x58,vblock7x59,vblock7x60,vblock7x61,vblock7x62,vblock7x63,Bool.true_and]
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
  refine ⟨PEqualNP.Outside.Budget16350.upper,noEleven ?_⟩
  exact valid9 (0,(block9x0.head! : Node).2) (by decide +kernel)
theorem postedNegation : ¬ PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12250259386703872000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := exactMinimum.2
end PEqualNP.Outside.Signed16350
