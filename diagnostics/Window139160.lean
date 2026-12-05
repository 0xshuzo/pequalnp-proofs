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

namespace PEqualNP.Outside.Signed139160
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

def inputs : List Sig := [bitLimbs [0xfff2,0x83dff801d7ff7dff3ff,0x2808ffc0008afdf000,0xf7f200a0a22022808882],bitLimbs [0xffff,0xdfc02000b5df7dfe0b7d,0xff0020d777c0200a0202,0x2808dff28080a83ffc20],bitLimbs [0xfdf7,0xffdff75dc00820037e00,0x280f7fa00288287f7777,0x7ddd02020ffdff602000],bitLimbs [0x7f7d,0x5ff57df5ff7fc003dfff,0xf7f00000002080dfdfd7,0xff5ff7dff00080088000],bitLimbs [0xdfdf,0xf5ff7fffffdffff40020,0x828a8200282a00fffffd,0x8000a80808aa000a0228],bitLimbs [0xf55f,0xff7fd5ff7ff57f57ffd5,0xfdfffdfd7f7fffa00800,0xa0000200280]]
def physGraph : Sig := bitLimbs [0x5555,0x55555555555555555555,0x55555555555555555555,0x55555555555555555555]
def graph : Sig := bitLimbs [0xaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa]
theorem normRaw : nrm true physGraph = graph := by decide +kernel
theorem graph_proper : proper graph := by unfold proper; decide +kernel
def target (x : Fin 6 → Bool) : Bool := (17872602316788479253 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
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

def lowRow (i : Fin 6) : Row := Fin.ofNat 256 (([0, 7, 10, 25, 0, 11] : List Nat).getD i.val 0)
def highRow (i : Fin 6) : Row := Fin.ofNat 256 (([1, 126, 13, 68, 3, 126] : List Nat).getD i.val 0)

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
  have inv := PEqualNP.Outside.L_meta_139160Aux C fan ok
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

def block4x0 : List Node := [(853516315095234,[]),(855433833286693,[])]
def block5x0 : List Node := [(833512026460,[0]),(833790244034,[0]),(970771999768,[]),(970914548748,[]),(1033041048784,[]),(835857698881,[]),(835731869725,[]),(835866087453,[]),(835992948749,[]),(835384066053,[]),(835384074269,[]),(835384205341,[]),(835384602819,[0,1]),(835384602670,[1]),(835384668206,[]),(835384136904,[]),(835394551812,[]),(972928266448,[]),(1041630975184,[]),(1041543033027,[]),(836530537483,[]),(836530342925,[]),(837066690573,[]),(905937379345,[])]
def block5x1 : List Node := [(905937403921,[]),(905169274080,[]),(905169274088,[]),(974002029776,[]),(570904245328,[]),(570974896323,[]),(571050495525,[1]),(1036924430560,[]),(770695069921,[]),(770837799137,[]),(915936052448,[]),(915936052456,[])]
def block6x0 : List Node := [(814424168,[]),(814424296,[]),(814424176,[]),(814424304,[]),(814161992,[]),(814162024,[]),(814302402,[]),(814302414,[]),(814040258,[]),(813960400,[]),(814025752,[]),(814025732,[]),(814025924,[]),(814026069,[]),(814025734,[]),(814025926,[]),(814156896,[]),(814157024,[]),(814156904,[]),(814157032,[]),(813976588,[0]),(813976925,[0]),(814026758,[]),(814026950,[])]
def block6x1 : List Node := [(814157928,[]),(814158056,[]),(814248285,[0,1]),(814027782,[]),(814027974,[]),(814093520,[]),(814093521,[]),(814158952,[]),(814159080,[]),(814159968,[]),(814160096,[]),(814159976,[]),(814160104,[]),(814159984,[]),(814160112,[]),(881069136,[]),(881069068,[]),(881134787,[]),(881134596,[]),(881134788,[]),(881134598,[]),(881134790,[]),(881200240,[]),(881200368,[])]
def block6x2 : List Node := [(881265760,[]),(881265888,[]),(881265676,[]),(881142808,[]),(881135620,[]),(881135812,[]),(881135622,[]),(881135814,[]),(881201264,[]),(881201392,[]),(881356822,[]),(881357014,[]),(881553430,[]),(881553622,[]),(881136644,[]),(881136836,[]),(881136645,[]),(881136837,[]),(881136646,[]),(881136838,[]),(881202256,[]),(881202288,[]),(881202416,[]),(880810512,[])]
def block6x3 : List Node := [(880810704,[]),(881334472,[]),(881203400,[]),(881350864,[]),(881547472,[]),(948461672,[]),(948461800,[]),(948461680,[]),(948461808,[]),(948527257,[]),(948527108,[]),(948527300,[]),(948527116,[]),(948592736,[]),(948592864,[]),(948592744,[]),(948592872,[]),(948592752,[]),(948592880,[]),(948658188,[]),(948469864,[]),(948469992,[]),(948469872,[]),(948470000,[])]
def block6x4 : List Node := [(948600928,[]),(948601056,[]),(948600936,[]),(948601064,[]),(948600944,[]),(948601072,[]),(948478064,[]),(948478192,[]),(948019921,[]),(948019531,[2]),(948019659,[]),(948019716,[]),(948019908,[]),(948019740,[]),(948019932,[]),(948019733,[]),(948019925,[]),(948543493,[]),(948543685,[]),(948281457,[]),(948281585,[]),(948609136,[]),(948609264,[]),(948150812,[])]
def block6x5 : List Node := [(948151004,[]),(948150805,[]),(948150997,[]),(948412529,[]),(948412657,[]),(948486256,[]),(948486384,[]),(948027932,[]),(948028124,[]),(948617328,[]),(948617456,[]),(948158739,[3]),(948158867,[]),(948159004,[3]),(948159196,[]),(948251672,[2]),(948194392,[]),(948194316,[3]),(1015635972,[]),(1015636164,[]),(1015701600,[]),(1015701728,[]),(1015701616,[]),(1015701744,[])]
def block6x6 : List Node := [(1015709808,[]),(1015709936,[]),(1015717992,[]),(1015718120,[]),(1015718000,[]),(1015718128,[]),(1015726184,[]),(1015726312,[]),(808140896,[]),(808141024,[]),(808140904,[]),(808141032,[]),(808017926,[]),(808018118,[]),(808010946,[]),(807748802,[]),(807669976,[]),(807866464,[]),(807866592,[]),(807866472,[]),(807866600,[]),(807866480,[]),(807866608,[]),(807671000,[])]
def block6x7 : List Node := [(807736325,[]),(807736517,[]),(807867504,[]),(807867632,[]),(807868528,[]),(807868656,[]),(874537538,[]),(874537483,[]),(874537675,[]),(874537300,[]),(874537428,[]),(874537477,[]),(874537669,[]),(875061254,[]),(875061446,[]),(875061262,[]),(875061454,[]),(874799116,[]),(874799308,[]),(874799118,[]),(874799310,[]),(874668392,[]),(874668520,[]),(874668555,[])]
def block6x8 : List Node := [(874668747,[]),(875192432,[]),(875192560,[]),(875192334,[]),(875192526,[]),(874930188,[]),(874930380,[]),(874930190,[]),(874930382,[]),(874517000,[]),(874517192,[]),(874516816,[]),(874516944,[]),(874517021,[]),(874517213,[]),(875040968,[]),(875040782,[]),(875040974,[]),(874778712,[]),(874844164,[]),(874844356,[]),(874844166,[]),(874844358,[]),(874909896,[])]
def block6x9 : List Node := [(874909792,[]),(874909920,[]),(874909808,[]),(874909936,[]),(874713629,[]),(874713821,[]),(875237390,[]),(875237582,[]),(875049168,[]),(875048982,[]),(875049174,[]),(875245776,[]),(875245590,[]),(875245782,[]),(874991720,[]),(874779736,[]),(874779737,[]),(874845188,[]),(874845380,[]),(874845189,[]),(874845381,[]),(874845190,[]),(874845382,[]),(874910816,[])]
def block6x10 : List Node := [(874910944,[]),(874910824,[]),(874910952,[]),(874910832,[]),(874910960,[]),(874861765,[]),(874861590,[]),(874992662,[]),(874519256,[]),(875043016,[]),(874846212,[]),(874846404,[]),(874846213,[]),(874846405,[]),(874911944,[]),(874911840,[]),(874911968,[]),(874911848,[]),(874911976,[]),(874715864,[]),(875067600,[]),(875264208,[]),(942235654,[]),(942235846,[])]
def block6x11 : List Node := [(942309488,[]),(942309616,[]),(942317672,[]),(942317800,[]),(942317680,[]),(942317808,[]),(942097612,[]),(1009344518,[]),(1009344710,[]),(1009344526,[]),(1009475598,[]),(1009287272,[]),(1009287400,[]),(1008828712,[]),(1008828840,[]),(1008828957,[]),(1008829149,[4]),(1009352752,[]),(1009352880,[]),(1009090665,[]),(1009090793,[]),(1009418344,[]),(1009418472,[]),(1008959824,[])]
def block6x12 : List Node := [(1008959952,[]),(1008960029,[]),(1008960221,[]),(1009221737,[]),(1009221865,[]),(1009295464,[]),(1009295592,[]),(1008836904,[]),(1008837032,[]),(1008837132,[]),(1008837324,[]),(1008837149,[]),(1008837341,[]),(1009360944,[]),(1009361072,[]),(1009426536,[]),(1009426664,[]),(1008968016,[]),(1008968144,[]),(1008968204,[]),(1008968396,[]),(1008968221,[]),(1008968413,[]),(1009492185,[])]
def block6x13 : List Node := [(1009303656,[]),(1009303784,[]),(1009303664,[]),(1009303792,[]),(1009434720,[]),(1009434848,[]),(1009434728,[]),(1009434856,[]),(1009434736,[]),(1009434864,[]),(1009209448,[]),(1009079493,[]),(816521328,[]),(816521456,[]),(816521238,[]),(816259094,[]),(816529504,[]),(816529632,[]),(816529428,[]),(816267284,[5]),(815882763,[]),(815882955,[]),(815882757,[]),(815882949,[])]
def block6x14 : List Node := [(815882773,[]),(815882965,[]),(816406534,[]),(816406726,[]),(816144404,[6]),(816144414,[6]),(816013664,[]),(816013792,[]),(816013835,[]),(816014027,[]),(816013845,[]),(816014037,[]),(816537704,[]),(816537832,[]),(816275476,[7]),(816275486,[7]),(816399554,[]),(816399364,[8]),(816399374,[8]),(816137410,[]),(816137420,[5]),(816137222,[]),(816058464,[]),(816058592,[])]
def block6x15 : List Node := [(816123906,[]),(816255072,[]),(816255200,[]),(816255080,[]),(816255208,[]),(816255088,[]),(816255216,[]),(816254993,[]),(815804744,[]),(815804752,[9]),(815804880,[]),(815804760,[10]),(815804888,[11]),(815805276,[0,12,13]),(815805340,[14]),(815804437,[6,7,10,11,13,14]),(815804949,[]),(815804693,[]),(815804821,[15]),(815805141,[15]),(816328734,[]),(816066648,[]),(816066590,[]),(816197832,[15])]
def block6x16 : List Node := [(816197662,[15]),(816525342,[15]),(816059488,[]),(816059616,[]),(816256096,[]),(816256224,[]),(816256104,[]),(816256232,[]),(816256112,[]),(816256240,[]),(816673839,[13]),(816739375,[14]),(816060512,[]),(816060640,[]),(816125976,[]),(816257120,[]),(816257248,[]),(816257128,[]),(816257256,[]),(816257136,[]),(816257264,[]),(816257049,[]),(815814984,[]),(815814992,[16])]
def block6x17 : List Node := [(815815120,[]),(816208072,[15]),(883622924,[]),(883311638,[]),(882905621,[8]),(882905813,[]),(883429576,[]),(883429390,[]),(883429582,[]),(883232962,[]),(883232774,[]),(883232966,[]),(883298504,[]),(883298416,[]),(883298544,[]),(883102229,[]),(883102421,[]),(883625998,[]),(883626190,[]),(883437776,[]),(883437590,[]),(883437782,[]),(883634384,[5]),(883634198,[])]
def block6x18 : List Node := [(883634390,[]),(883233797,[]),(883233989,[]),(883233798,[]),(883233990,[]),(883299424,[]),(883299552,[]),(883299432,[]),(883299560,[]),(883299440,[]),(883299568,[]),(883431624,[]),(883235011,[]),(883234821,[]),(883235013,[]),(883300552,[]),(883300456,[]),(883300584,[]),(883448016,[]),(883644624,[]),(950567008,[]),(950567136,[]),(950567016,[]),(950567144,[])]
def block6x19 : List Node := [(950567024,[]),(950567152,[]),(950698096,[]),(950698224,[]),(950575200,[]),(950575328,[]),(950575216,[]),(950575344,[]),(950640645,[]),(950640837,[]),(950706288,[]),(950706416,[]),(950124816,[]),(950124944,[]),(950125060,[]),(950125252,[]),(950125068,[]),(950125260,[17]),(950648985,[]),(950648837,[]),(950649029,[]),(950256140,[]),(950256332,[]),(950546462,[15])]
def block6x20 : List Node := [(950743070,[]),(950032961,[]),(950032705,[]),(1017217288,[]),(1017217416,[]),(1017217320,[]),(1017217448,[]),(1017217557,[]),(1017217749,[18]),(1017741360,[]),(1017741488,[]),(1017741457,[]),(1017348629,[]),(1017348821,[]),(1017684072,[]),(1017684200,[]),(1017749552,[]),(1017749680,[]),(1017815144,[]),(1017815272,[]),(1017880672,[]),(1017880800,[]),(1017692264,[]),(1017692392,[])]
def block6x21 : List Node := [(1017823336,[]),(1017823464,[]),(1017131352,[]),(1017131480,[]),(1017131585,[]),(1017131329,[5]),(1017131868,[19]),(1017131932,[]),(1017131541,[15]),(1017131733,[]),(809189480,[]),(809189608,[]),(809066502,[]),(809066694,[]),(809074698,[]),(809205770,[]),(809082882,[]),(809082890,[]),(809156720,[]),(809156848,[]),(809059522,[]),(808797378,[]),(876109830,[]),(876110022,[])]
def block6x22 : List Node := [(876241008,[]),(876241136,[]),(876119256,[]),(876119062,[]),(876119254,[]),(876315665,[]),(876315670,[]),(876315862,[]),(875893954,[]),(875893766,[]),(875893958,[]),(875959392,[]),(875959520,[]),(875959400,[]),(875959528,[]),(875959408,[]),(875959536,[]),(875567832,[]),(876091592,[]),(875960520,[]),(875764440,[]),(876116176,[]),(876312784,[]),(943284230,[])]
def block6x23 : List Node := [(943284422,[]),(943423498,[]),(943366256,[]),(943366384,[]),(1010393094,[]),(1010393286,[]),(1010393102,[]),(1010524174,[]),(1010532554,[]),(1009885697,[]),(1009885889,[]),(1009885729,[]),(1009885921,[]),(1009885725,[]),(1009885917,[]),(1010016801,[]),(1010016993,[]),(1010016797,[]),(1010016989,[]),(1010352240,[]),(1010352368,[]),(1010483296,[]),(1010483424,[]),(1010483304,[])]
def block6x24 : List Node := [(1010483432,[]),(1010483312,[]),(1010483440,[]),(1010336856,[]),(817569904,[]),(817570032,[]),(817307728,[]),(817455110,[]),(817455302,[]),(817586280,[]),(817586408,[]),(817594480,[]),(817594608,[]),(817594378,[]),(817537232,[]),(817545424,[]),(816924353,[20]),(816924097,[]),(816924163,[20,21]),(816924355,[]),(816924165,[21]),(816924357,[]),(817448130,[]),(817447940,[22])]
def block6x25 : List Node := [(817447950,[22]),(817448142,[]),(817185986,[]),(817398872,[]),(884671500,[]),(884507857,[]),(884507670,[]),(884507862,[]),(884704472,[23]),(884704496,[24]),(884704273,[23,24]),(884704278,[]),(884704470,[]),(884515861,[]),(884712656,[]),(884712664,[]),(884712469,[]),(884524241,[]),(884524053,[]),(884720848,[]),(884720856,[]),(884720661,[]),(883954008,[]),(883954136,[])]
def block6x26 : List Node := [(883954369,[23,25,26]),(883954197,[22]),(883954389,[]),(884477966,[21]),(884478158,[]),(884215904,[]),(884216032,[]),(884150805,[]),(884150997,[]),(884674574,[]),(884674766,[]),(884282373,[]),(884282565,[]),(884282374,[]),(884282566,[]),(884348000,[]),(884348128,[]),(884348008,[]),(884348136,[]),(884348016,[]),(884348144,[]),(884480200,[]),(884283397,[]),(884283589,[])]
def block6x27 : List Node := [(884349128,[]),(884349032,[]),(884349160,[]),(884152648,[]),(884496592,[]),(884693200,[]),(951681034,[]),(951812106,[]),(951623776,[]),(951623904,[]),(951623792,[]),(951623920,[]),(951689226,[]),(951754864,[]),(951754992,[]),(951173633,[]),(951173825,[]),(951173665,[]),(951173857,[27]),(951304737,[]),(951304929,[]),(951813360,[27]),(1018790090,[]),(1018921162,[])]
def block6x28 : List Node := [(557523400,[]),(557523304,[]),(557523432,[]),(557523485,[]),(557523677,[28]),(557261528,[]),(557261160,[]),(557261288,[]),(557261137,[]),(557261265,[]),(557261341,[]),(557261533,[]),(557785200,[]),(557785328,[]),(557785177,[]),(557785305,[]),(557596880,[]),(557138625,[]),(557138437,[]),(557138629,[]),(557138461,[10]),(557138653,[]),(557662214,[]),(557662406,[])]
def block6x29 : List Node := [(557727824,[]),(557269344,[]),(557269472,[]),(557269537,[]),(557269729,[]),(557269533,[11]),(557269725,[]),(557793384,[]),(557793512,[]),(557604960,[]),(557605088,[]),(557604945,[]),(557670406,[9]),(557670598,[]),(557736032,[]),(557736160,[]),(557736040,[]),(557736168,[]),(557736048,[]),(557736176,[]),(557613272,[]),(557613152,[]),(557613280,[]),(557613137,[])]
def block6x30 : List Node := [(557744344,[]),(557744224,[]),(557744352,[]),(557744240,[]),(557744368,[]),(557621464,[]),(557621344,[]),(557621472,[]),(557752536,[]),(557752416,[]),(557752544,[]),(557752432,[]),(557752560,[]),(557592672,[29]),(557592800,[]),(557658307,[]),(557723736,[]),(557789296,[]),(557789424,[]),(557666307,[]),(557666499,[1,12,19,30]),(557666310,[]),(557666502,[]),(557666862,[13,30])]
def block6x31 : List Node := [(557731936,[]),(557732064,[]),(557732398,[14]),(557674500,[]),(557674692,[]),(557674502,[]),(557674694,[]),(557740128,[]),(557740256,[]),(557740136,[]),(557740264,[]),(557740144,[]),(557740272,[]),(557805656,[]),(557805784,[]),(557756512,[]),(557756640,[]),(557756520,[]),(557756648,[]),(557659176,[]),(557659304,[]),(557659331,[]),(557724760,[]),(557601873,[])]
def block6x32 : List Node := [(557798496,[]),(557798624,[]),(557798512,[]),(557798640,[]),(557348552,[]),(557348296,[]),(557675524,[]),(557675716,[]),(557741256,[15]),(557741152,[]),(557741280,[]),(557544784,[]),(557544912,[]),(557806680,[]),(557806808,[]),(825966704,[]),(825966832,[]),(825319941,[]),(825320133,[]),(825319965,[]),(825320157,[]),(825843718,[]),(825843910,[]),(825450848,[])]
def block6x33 : List Node := [(825450976,[]),(825451041,[]),(825451233,[]),(825451037,[]),(825451229,[]),(825974888,[]),(825975016,[]),(825851910,[]),(825852102,[]),(825794656,[]),(825794784,[]),(825860098,[]),(825860106,[]),(825925728,[]),(825925856,[]),(825925744,[]),(825925872,[]),(825991298,[]),(825802848,[]),(825802976,[]),(825868290,[]),(825933920,[]),(825934048,[]),(825933936,[])]
def block6x34 : List Node := [(825934064,[]),(825999490,[]),(825836738,[]),(825574594,[]),(825795672,[]),(825934936,[]),(892604430,[]),(892801136,[]),(892801264,[]),(892801038,[]),(892671170,[]),(892736592,[]),(892672194,[]),(892672005,[]),(892672197,[]),(892737616,[]),(960069638,[]),(960069830,[]),(960069646,[]),(960200718,[]),(960151656,[]),(960151784,[]),(758923360,[]),(758923488,[])]
def block6x35 : List Node := [(758923368,[]),(758923496,[]),(758923376,[]),(758923504,[]),(759054448,[]),(759054576,[]),(758931552,[]),(758931680,[]),(758931560,[]),(758931688,[]),(758931568,[]),(758931696,[]),(758997233,[28]),(758996998,[]),(758997190,[28]),(759062640,[]),(759062768,[]),(759062737,[23]),(759062769,[24]),(759128112,[]),(759128240,[28]),(758939864,[]),(758939744,[]),(758939872,[])]
def block6x36 : List Node := [(758939752,[]),(758939880,[]),(758939760,[]),(758939888,[]),(759070936,[]),(759070832,[]),(759070960,[]),(759070929,[]),(758948056,[]),(758489632,[]),(758489793,[]),(759079128,[]),(758620896,[28]),(758919264,[]),(758919392,[]),(759050449,[]),(759115888,[]),(759116016,[]),(758992899,[]),(758993091,[]),(758992902,[]),(758993094,[]),(759001094,[]),(759001286,[])]
def block6x37 : List Node := [(759066728,[]),(759066856,[]),(759066736,[]),(759066864,[]),(759132248,[]),(759132376,[]),(759083112,[]),(759083240,[]),(758985768,[]),(758985896,[]),(758928465,[]),(759125104,[]),(759125232,[]),(758674888,[]),(758674754,[]),(758871120,[]),(758871632,[]),(758871376,[]),(758871504,[28]),(759133272,[]),(759133400,[]),(1027178502,[]),(1027178694,[]),(1027309616,[])]
def block6x38 : List Node := [(1027309744,[]),(1027121248,[]),(1027121376,[]),(1027121256,[]),(1027121384,[]),(1027121264,[]),(1027121392,[]),(1027252336,[]),(1027252464,[]),(1027317834,[]),(1026671136,[]),(1026671105,[]),(1026671297,[]),(1026801992,[]),(1026802120,[]),(1026802400,[]),(1027119170,[]),(1027315792,[]),(842620934,[]),(842621126,[]),(842752139,[]),(842629126,[]),(842629318,[]),(842768496,[])]
def block6x39 : List Node := [(842768624,[]),(842711136,[]),(842711264,[]),(842613954,[]),(842351810,[]),(842623171,[]),(909578352,[]),(909578480,[]),(909382752,[]),(909382880,[]),(976846854,[]),(976847046,[]),(1043955718,[]),(1043955910,[]),(1043955726,[]),(1044086798,[]),(1044037728,[]),(1044037856,[]),(1044037736,[]),(1044037864,[]),(1044037744,[]),(1044037872,[]),(851009547,[]),(851140720,[])]
def block6x40 : List Node := [(851140848,[]),(851148811,[]),(851002562,[]),(850740418,[]),(850954307,[]),(851150936,[]),(851028008,[]),(851028163,[]),(851093592,[]),(918061259,[]),(918259928,[]),(985227467,[]),(985366731,[]),(985245736,[]),(985245891,[]),(985311320,[]),(1052344331,[]),(1052475403,[]),(1052477656,[]),(810115078,[]),(810115270,[]),(810123269,[]),(810123461,[]),(810205392,[])]
def block6x41 : List Node := [(810205400,[]),(810108098,[]),(809845954,[]),(877356264,[]),(877167832,[]),(877364464,[]),(877184209,[]),(877184025,[]),(877380816,[]),(876874758,[]),(876874950,[]),(877071472,[]),(877071600,[]),(877072488,[]),(877072616,[]),(876615392,[]),(876615197,[]),(876615389,[]),(877138958,[]),(877139150,[]),(876812000,[]),(876811805,[]),(876811997,[]),(877335566,[])]
def block6x42 : List Node := [(877335758,[]),(876616408,[]),(877140168,[]),(876943366,[]),(876943558,[]),(877009096,[]),(877009008,[]),(877009136,[]),(876812616,[]),(876812624,[]),(876812752,[]),(876813016,[]),(877074520,[]),(877164752,[]),(877361360,[]),(944332806,[]),(944332998,[]),(944333006,[]),(944464078,[]),(944340997,[]),(944341189,[]),(944291936,[]),(944292064,[]),(944268504,[])]
def block6x43 : List Node := [(944465128,[]),(944473328,[]),(1011441670,[]),(1011441862,[]),(1011449861,[]),(1011450053,[]),(1011466265,[]),(818618480,[]),(818618608,[]),(818356312,[]),(818503686,[]),(818503878,[]),(818511877,[]),(818512069,[]),(818643056,[]),(818643184,[]),(818593888,[]),(818594016,[]),(818593896,[]),(818594024,[]),(818593904,[]),(818594032,[]),(818496706,[]),(818234562,[])]
def block6x44 : List Node := [(885264480,[]),(885264608,[]),(885461096,[]),(885461224,[]),(885528776,[]),(885397704,[]),(885545168,[]),(885741776,[]),(952197841,[]),(952197653,[]),(952197845,[]),(952459377,[]),(952459505,[]),(952328725,[]),(952328917,[]),(952590449,[]),(952590577,[]),(952729605,[]),(952729797,[]),(952680544,[]),(952680672,[]),(952811616,[]),(952811744,[]),(1019838469,[])]
def block6x45 : List Node := [(1019838661,[]),(1019322912,[]),(1019322901,[]),(1019323093,[]),(1019454176,[]),(1019453973,[]),(1019454165,[]),(1019789408,[]),(1019789536,[]),(1019789424,[]),(1019789552,[]),(1019920496,[]),(1019920624,[]),(827015280,[]),(827015408,[]),(826368516,[]),(826368708,[]),(826368517,[]),(826368709,[]),(826368541,[]),(826368733,[]),(826892293,[]),(826892485,[]),(826892294,[])]
def block6x46 : List Node := [(826892486,[]),(826499613,[]),(826499805,[]),(826900486,[]),(826900678,[]),(826900686,[]),(827031656,[]),(827031784,[]),(827031758,[]),(826851424,[]),(826851552,[]),(826851432,[]),(826851560,[]),(826982496,[]),(826982624,[]),(826885314,[]),(826623170,[]),(893653006,[]),(893849712,[]),(893849840,[]),(893849614,[]),(893392421,[]),(893392613,[]),(893589029,[])]
def block6x47 : List Node := [(893589221,[]),(893720581,[]),(893720773,[]),(893720582,[]),(893720774,[]),(893786224,[]),(893786352,[]),(961118214,[]),(961118406,[]),(961118222,[]),(961249294,[]),(960602661,[]),(960602853,[]),(960733733,[]),(960733925,[]),(961069168,[]),(961069296,[]),(961200224,[]),(961200352,[]),(961200232,[]),(961200360,[]),(961200240,[]),(961200368,[]),(1028227078,[])]
def block6x48 : List Node := [(1028227270,[]),(1028358192,[]),(1028358320,[]),(1027719712,[]),(1027850976,[]),(1028167746,[]),(1028364368,[]),(851910744,[]),(852058123,[]),(852197488,[]),(852197616,[]),(852197387,[]),(852074502,[]),(852074694,[]),(852051138,[]),(851788994,[]),(852191320,[]),(852076584,[]),(919109835,[]),(919016560,[]),(919016688,[]),(985752273,[]),(985752066,[]),(985752090,[])]
def block6x49 : List Node := [(985752282,[]),(985883162,[]),(985883354,[]),(986415307,[]),(986292230,[]),(986292422,[]),(986294312,[]),(1053392907,[]),(1053523979,[]),(1053401094,[]),(1053401286,[]),(811016272,[]),(811024496,[]),(811294730,[]),(811171872,[]),(811172000,[]),(811171845,[]),(811172037,[]),(810632897,[]),(810632641,[]),(811156674,[]),(810894530,[]),(811099224,[]),(811295976,[])]
def block6x50 : List Node := [(811107416,[]),(878404824,[]),(878404625,[]),(878404817,[]),(878121064,[]),(878121192,[]),(945512458,[]),(945389573,[]),(945389765,[]),(945243248,[]),(1012621514,[31]),(1012498437,[]),(1012498629,[]),(1011991065,[]),(1011991257,[]),(1012122137,[]),(1012122329,[]),(1012622568,[31]),(551231944,[]),(551231840,[]),(551231968,[]),(550970072,[]),(550969696,[]),(550969824,[])]
def block6x51 : List Node := [(551493736,[]),(551493864,[]),(551305297,[]),(551501936,[]),(551502064,[]),(551313624,[]),(551313504,[]),(551313632,[]),(551378949,[16]),(551379141,[]),(551444696,[]),(551444584,[]),(551444712,[]),(551293009,[]),(551425120,[]),(551425248,[]),(551490656,[]),(551490784,[]),(551490672,[]),(551490800,[]),(819683440,[]),(819683568,[]),(819560453,[]),(819560645,[])]
def block6x52 : List Node := [(819545282,[]),(819283138,[]),(819561624,[]),(819561477,[]),(819561669,[]),(819627096,[]),(819627112,[]),(819627240,[]),(819337312,[]),(819337440,[]),(886509672,[]),(886509800,[]),(953778181,[]),(953778373,[]),(752631904,[32]),(752632032,[]),(752631912,[]),(752632040,[]),(752631920,[]),(752632048,[]),(752632041,[31,32]),(752762984,[]),(752763112,[]),(752763089,[])]
def block6x53 : List Node := [(752828649,[]),(752640216,[]),(752640096,[]),(752640224,[]),(752640104,[]),(752640232,[]),(752640112,[]),(752640240,[]),(752705769,[28]),(752705541,[]),(752705733,[28]),(752771288,[33]),(752771176,[]),(752771304,[]),(752771305,[33]),(752189984,[]),(752190145,[]),(752779473,[]),(752321248,[28]),(752656480,[]),(752656608,[]),(752656488,[]),(752656616,[]),(752656496,[])]
def block6x54 : List Node := [(752656624,[]),(752787568,[]),(752787696,[]),(1020887045,[]),(1020887237,[]),(1020371488,[]),(1020502752,[]),(1020502625,[33]),(1020502689,[27]),(1020888069,[]),(1020888261,[]),(1020953704,[27]),(1020953832,[]),(1021019224,[]),(828072048,[]),(828072176,[]),(828080232,[]),(828080360,[]),(827933728,[]),(827933890,[]),(827671746,[]),(894468801,[34,35]),(894468817,[]),(894730253,[])]
def block6x55 : List Node := [(894730445,[]),(894861325,[]),(894861517,[]),(962314336,[]),(962314464,[])]
def block7x0 : List Node := [(795336,[0,1,2,3]),(795080,[4,5]),(795344,[]),(795088,[4]),(795217,[6,7]),(794961,[8]),(794883,[9]),(794947,[10,11,12,13,14,15]),(795011,[]),(795075,[16,17,18,19]),(794899,[10,20,21]),(795027,[]),(794884,[]),(794948,[22,23]),(795012,[]),(795076,[24,25]),(795164,[20,26]),(795356,[]),(794885,[]),(794949,[27,28]),(795013,[29,30]),(795077,[31,32]),(794957,[13,21,26]),(795085,[29,30])]
def block7x1 : List Node := [(794886,[]),(794950,[]),(795014,[]),(795078,[33,34,35,36,37,38]),(795158,[]),(795350,[7]),(860865,[4]),(860561,[4]),(860419,[39,40]),(860483,[41,42,43,44,45]),(860547,[46,47]),(860611,[48,49,50]),(860491,[39,51]),(860619,[]),(860420,[]),(860484,[52,53,54,55]),(860548,[56,57]),(860612,[]),(860700,[40,50,58,59]),(860892,[60,61]),(860421,[]),(860485,[62,63,64,65,66,67]),(860549,[68,69,70]),(860613,[])]
def block7x2 : List Node := [(860166,[58,60,71,72]),(860678,[73]),(860422,[]),(860486,[73]),(860550,[74]),(860358,[59,61,71,72]),(860870,[74]),(860614,[]),(860694,[75]),(860886,[7,76]),(926408,[]),(926288,[73,74]),(926232,[77,78,79,80]),(926296,[41,81,82,83,84]),(926360,[85,86,87,88,89,90]),(926424,[9,91]),(926240,[92,93,94,95]),(926304,[]),(926368,[96,97,98,99,100,101]),(926432,[]),(926248,[1,29,102,103]),(925800,[5,104,105,106,107,108,109,110,111,112]),(926312,[113,114]),(926056,[1,5,115,116])]
def block7x3 : List Node := [(926376,[0,117,118]),(925928,[119,120,121,122]),(926440,[]),(926184,[0,123,124]),(926256,[3,125,126]),(925808,[71,72,127,128]),(926320,[]),(926064,[3,115,123]),(926384,[2,129,130]),(925936,[71,72,131,132,133,134]),(926448,[]),(926192,[2,116,124]),(926417,[6,104]),(926161,[8]),(926027,[105,135]),(926155,[9,106]),(925971,[131,136,137]),(926099,[41,81,132]),(926236,[84,91,109,119,127,133,137]),(926428,[110,120,128,134]),(926230,[76,111,121]),(926422,[75,112,122]),(991768,[39]),(991832,[138,139])]
def block7x4 : List Node := [(991896,[10,140,141,142,143]),(991960,[]),(991776,[]),(991840,[]),(991904,[144,145]),(991968,[]),(991784,[]),(991848,[]),(991912,[146,147,148,149]),(991976,[68]),(991792,[]),(991856,[]),(991920,[150,151]),(991984,[]),(991772,[]),(991964,[]),(991565,[68]),(991693,[]),(991766,[]),(991958,[]),(789192,[]),(788936,[4]),(789200,[152,153,154,155]),(788944,[4])]
def block7x5 : List Node := [(789080,[156,157]),(789208,[]),(789073,[158]),(788817,[159]),(788740,[160]),(788804,[]),(788868,[]),(788932,[161,162,163,164,165,166]),(789004,[]),(789196,[]),(788741,[167]),(788805,[168,169]),(788869,[]),(788933,[170,171]),(788742,[]),(788806,[]),(788870,[]),(788934,[172,173]),(789022,[]),(789214,[]),(854040,[135,174,175,176,177,178,179,180]),(854552,[39,51,135,181,182,183,184]),(854296,[41,185,186,187,188]),(854168,[189,190,191,192])]
def block7x6 : List Node := [(854680,[193,194,195,196]),(854424,[10,197,198,199,200]),(854721,[4]),(854417,[4]),(854020,[201,202,203,204,205,206]),(854532,[185,197,207,208,209]),(854276,[204,210]),(854340,[207,211,212,213,214]),(854404,[215,216,217,218,219]),(854212,[201,202,220,221]),(854724,[186,198,215,222,223]),(854468,[]),(854540,[175,191,224,225,226]),(854732,[176,192,227,228,229]),(854356,[210]),(854484,[204,230]),(854277,[231,232]),(854341,[233,234,235,236,237,238]),(854405,[239,240,241,242,243,244]),(854469,[]),(854357,[177,231,232,245,246]),(854485,[178,247]),(854022,[181,225,228,246,247,248]),(854534,[187,199,208,222,249])]
def block7x7 : List Node := [(854278,[]),(854342,[249,250,251,252,253]),(854406,[254,255,256,257,258]),(854214,[182,226,229,259]),(854726,[188,200,209,223,254]),(854470,[]),(854558,[181,183,195,205,220,260]),(854750,[182,184,196,206,221,261]),(920264,[]),(920144,[10,41,207,215,249,254]),(920152,[262,263]),(920280,[]),(920096,[210]),(920160,[]),(920224,[264,265]),(920288,[]),(920104,[231]),(920168,[]),(920232,[266,267,268,269]),(920296,[]),(920112,[]),(920176,[]),(920240,[]),(920304,[])]
def block7x8 : List Node := [(920273,[158]),(920017,[159,270]),(920076,[]),(920268,[270]),(920094,[]),(920286,[]),(985688,[271,272,273]),(985816,[9,274]),(985632,[153,275,276]),(985184,[201,202,277,278,279,280]),(985696,[281,282]),(985440,[153,283,284]),(985760,[152,285,286]),(985312,[201,202,287,288,289,290]),(985824,[160,287]),(985568,[152,291,292]),(985640,[155,293,294]),(985192,[295,296,297,298,299,300]),(985704,[301,302]),(985448,[155,283,291]),(985768,[154,303,304]),(985320,[305,306,307,308,309,310]),(985832,[167,305,311]),(985576,[154,284,292])]
def block7x9 : List Node := [(985648,[312,313,314,315]),(985712,[]),(985776,[316,317,318,319,320,321]),(985840,[]),(985612,[227,297,307]),(985804,[224,270,298,308]),(985428,[287]),(985556,[160,322]),(985429,[305,323]),(985557,[167,311]),(985630,[273,274,279,289,299,309]),(985822,[280,290,300,310]),(797384,[324,325,326]),(797128,[4,327]),(797392,[328,329,330]),(797136,[4,331]),(796760,[136,174,332,333,334,335,336,337]),(797272,[10,136,338,339]),(797016,[9,340,341]),(796888,[342,343,344,345,346,347]),(797400,[348,349]),(797144,[39,350,351]),(797265,[352,353,354]),(797009,[355,356,357])]
def block7x10 : List Node := [(796932,[358,359]),(796996,[360]),(797060,[]),(797124,[361,362,363,364,365,366,367]),(796684,[20,137,330,331,340,350,367,368,369,370,371,372,373,374,375,376,377,378,379]),(797196,[331,332,344,380]),(796940,[360,367,381,382]),(797068,[383,384]),(797388,[333,345,356,383,385]),(796933,[386,387]),(796997,[]),(797061,[]),(797125,[388,389,390,391,392,393]),(797533,[21,373,394]),(797597,[374,395]),(796934,[396,397]),(796998,[398]),(797062,[]),(797126,[399,400,401,402,403,404,405]),(796694,[326,327,341,351,375,380,382,384,385,394,395,405,406,407,408]),(797206,[327,336,346,354,376]),(796950,[377,398,405]),(797078,[378,409]),(797398,[337,347,379,409])]
def block7x11 : List Node := [(862913,[4,410]),(862609,[4,411]),(862467,[]),(862659,[]),(862212,[201,202,353,410,412,413]),(862724,[410,414,415,416]),(862468,[]),(862532,[414,417,418,419]),(862596,[420,421,422]),(862404,[201,202,423,424]),(862916,[420,425,426]),(862660,[]),(862732,[330,427,428,429]),(862924,[356,430,431,432]),(862469,[]),(862533,[433,434,435,436]),(862597,[437,438,439,440,441,442]),(862661,[]),(862214,[71,72,357,411,428,431]),(862726,[411,415,425,443]),(862470,[]),(862534,[443,444,445,446]),(862598,[447,448,449]),(862406,[71,72,429,432])]
def block7x12 : List Node := [(862918,[416,426,447]),(862662,[]),(862742,[326,354,412,423,450]),(862934,[413,424,451]),(928456,[9,39,383,409]),(928336,[414,420,443,447]),(928344,[41]),(928472,[]),(928288,[452,453,454,455,456,457]),(928352,[]),(928416,[360,458,459]),(928480,[]),(928296,[460,461,462,463]),(928360,[464,465]),(928424,[466,467]),(928488,[]),(928304,[325]),(927856,[71,72,468,469,470,471,472,473]),(928368,[444,468,474,475,476]),(928112,[325,326]),(928432,[324]),(927984,[71,72,477,478]),(928496,[]),(928240,[324,326])]
def block7x13 : List Node := [(928465,[352]),(928209,[355]),(928268,[383,472,477,479]),(928460,[473,478,480]),(927766,[327,409,479,480,481,482]),(928278,[327,451]),(928022,[468]),(928150,[326,444,474]),(928470,[326,450]),(993880,[]),(994008,[]),(993824,[329]),(993376,[201,202,483,484,485,486,487,488]),(993888,[417,483,489,490,491]),(993632,[329,330]),(993952,[328]),(993504,[201,202,492,493]),(994016,[]),(993760,[328,330]),(993832,[494,495]),(993896,[496,497]),(993960,[498,499]),(994024,[500,501]),(993840,[502,503])]
def block7x14 : List Node := [(993904,[]),(993968,[398,504,505]),(994032,[]),(993292,[331,383,506,507,508,509,510,511,512,513]),(993804,[331,430]),(993548,[483]),(993676,[330,417,491]),(993996,[330,427]),(994141,[510]),(994205,[511]),(993814,[409,487,492,512]),(994006,[488,493,513]),(790216,[]),(789960,[4]),(790224,[514,515]),(789968,[4]),(790104,[516,517]),(790232,[]),(790112,[202,215,518]),(790240,[202,519]),(790056,[]),(790120,[520,521]),(790184,[]),(790248,[])]
def block7x15 : List Node := [(790064,[]),(790128,[]),(790192,[522,523]),(790256,[]),(790097,[524]),(789841,[525]),(790049,[215,518,519]),(790241,[]),(790057,[520,521]),(790249,[]),(790046,[]),(790238,[]),(855576,[526,527]),(855704,[528,529]),(855745,[4]),(855441,[4]),(855585,[530,531,532]),(855777,[152,533,534,535]),(855300,[201,210,533]),(855492,[152,201]),(855301,[]),(855365,[536,537,538]),(855429,[539,540,541,542,543,544]),(855493,[])]
def block7x16 : List Node := [(855046,[526,531,534,545]),(855558,[546]),(855302,[]),(855366,[546]),(855430,[547]),(855238,[527,532,535,548]),(855750,[547]),(855494,[]),(855582,[526,549]),(855774,[527,550]),(921288,[]),(921168,[546,547]),(921176,[551,552]),(921304,[]),(921184,[153,202]),(921312,[202,553]),(921128,[]),(921192,[]),(921256,[520,554,555]),(921320,[]),(921136,[]),(921200,[]),(921264,[]),(921328,[])]
def block7x17 : List Node := [(921297,[524]),(921041,[525]),(921121,[153,553]),(921313,[]),(921118,[]),(921310,[]),(986712,[556,557,558]),(986840,[559]),(986720,[201,207]),(986848,[160,201,560]),(986664,[515]),(986216,[230,322,561,562,563,564,565,566]),(986728,[536,561]),(986472,[515]),(986792,[514]),(986344,[567,568,569,570]),(986856,[]),(986600,[514]),(986672,[571,572]),(986736,[]),(986800,[573,574,575,576,577,578]),(986864,[]),(986657,[563,567,579]),(986849,[207,560,564,568])]
def block7x18 : List Node := [(986665,[561]),(986857,[536]),(986654,[558,559,565,569]),(986846,[566,570]),(798408,[580,581]),(798152,[4,582]),(798416,[]),(798160,[4,582]),(798296,[583,584]),(798424,[585,586]),(798304,[202,420]),(798432,[202,587,588,589]),(798248,[]),(798312,[]),(798376,[590]),(798440,[]),(798256,[]),(798320,[]),(798384,[591]),(798448,[]),(797777,[592,593,594,595,596,597]),(798289,[598,599,600,601]),(798033,[602]),(798241,[420,589,603])]
def block7x19 : List Node := [(798433,[]),(798230,[600]),(798422,[601]),(863937,[4,582,604]),(863633,[4,582]),(863777,[368,605,606,607]),(863969,[328,608,609,610,611,612]),(863785,[613]),(863977,[614,615,616]),(863793,[617,618]),(863985,[619,620,621]),(863491,[]),(863683,[]),(863236,[368,599,604,613,616,618,621,622,623,624,625,626]),(863748,[417,594,604,627,628]),(863492,[201,368,610,629,630]),(863428,[484,605,631,632]),(863940,[360,595,633,634]),(863684,[201,328,605]),(863493,[]),(863557,[635,636,637,638]),(863621,[639,640,641,642,643,644]),(863685,[614]),(863238,[71,72,606,611])]
def block7x20 : List Node := [(863750,[596,627,633,645]),(863494,[]),(863558,[645,646,647]),(863622,[648,649,650]),(863430,[71,72,607,612,617,651]),(863942,[597,628,634,648]),(863686,[617,619]),(863766,[600,625,631,652]),(863958,[601,626,632,653]),(929480,[582]),(929360,[360,417,582,645,648]),(929368,[]),(929496,[]),(929376,[202,329,654]),(929504,[202,655]),(929320,[656,657,658,659]),(929384,[590,660]),(929448,[661,662]),(929512,[]),(929328,[581]),(928880,[71,72,663,664,665,666]),(929392,[591,664]),(929136,[581]),(929456,[580])]
def block7x21 : List Node := [(929008,[71,72,667,668]),(929520,[]),(929264,[580]),(929489,[598]),(929233,[602]),(929313,[329,654,655,665,667]),(929505,[666,668,669]),(929321,[590,660]),(929513,[]),(929329,[591]),(929521,[664]),(929302,[653]),(929494,[652]),(994904,[]),(995032,[]),(994912,[201,414,670]),(995040,[201,671]),(994856,[]),(994920,[]),(994984,[614]),(995048,[]),(994864,[]),(994928,[]),(994992,[619])]
def block7x22 : List Node := [(995056,[]),(994849,[367]),(995041,[414,670,671]),(994838,[]),(995030,[]),(544456,[201,672,673,674,675,676]),(544200,[201,202,367,677,678,679,680,681,682,683]),(544712,[684,685,686,687]),(544528,[519,688]),(544080,[371,506,680,686,688,689,690,691,692,693]),(544592,[689,694,695]),(544656,[553,696]),(544208,[372,507,681,687,689,696,697,698,699,700,701,702]),(544720,[689,703,704]),(544536,[589,705,706,707]),(544600,[330,368,369,707,708,709]),(544664,[655,710,711,712,713,714,715]),(544728,[330,367,370]),(544544,[699,716,717,718,719]),(544608,[719]),(544672,[720,721,722,723,724]),(544736,[700]),(544552,[725,726,727]),(544616,[])]
def block7x23 : List Node := [(544680,[728,729,730,731,732]),(544744,[]),(544524,[733,734]),(544588,[735]),(544652,[736]),(544716,[737,738]),(544532,[]),(544596,[26,373,510,739,740,741,742,743]),(544660,[374,511,744,745,746]),(544724,[]),(544540,[]),(544604,[747,748,749,750]),(544668,[751,752,753,754,755,756]),(544732,[757,758]),(544556,[]),(544620,[]),(544684,[759,760,761,762]),(544748,[]),(544525,[]),(544589,[763,764,765]),(544653,[766]),(544717,[]),(544533,[767]),(544597,[767])]
def block7x24 : List Node := [(544661,[]),(544725,[768,769,770,771]),(544285,[375,376,380,479,512,675,682,692,701,743,746,772,773]),(544541,[377,773]),(544605,[772,774,775]),(544669,[378,776,777,778]),(544477,[379,513,676,683,693,702,773,776,779,780]),(544733,[773,781,782]),(806600,[201]),(806344,[4]),(806608,[672,783,784]),(806352,[4]),(805976,[203,579,686,696,785,786,787,788]),(806488,[215,579,789,790]),(806232,[160,680]),(806104,[288,530,687,688,791,792,793,794,795,796]),(806616,[153,530,797,798]),(806360,[210,681]),(806496,[360,381,420,603,799,800]),(806624,[329]),(806440,[801,802]),(806504,[803,804]),(806568,[805,806,807,808]),(806632,[809])]
def block7x25 : List Node := [(806448,[810,811]),(806512,[812]),(806576,[813,814,815,816]),(806640,[817]),(806481,[818]),(806225,[672,819]),(806441,[716,793,803,804,820]),(806505,[]),(806569,[720,809]),(806633,[794]),(806449,[725,812]),(806513,[]),(806577,[728,817,821]),(806641,[]),(806438,[382,682,787,795]),(806630,[683,788,796]),(872129,[4]),(871825,[4]),(871683,[]),(871875,[]),(871684,[822]),(871876,[823,824,825]),(871685,[]),(871749,[826])]
def block7x26 : List Node := [(871813,[827]),(871877,[]),(871686,[]),(871750,[828,829,830]),(871814,[831]),(871878,[]),(871974,[675,822,825]),(872166,[676]),(937160,[202,330,383,672,688,696,772,776]),(937672,[160,210,672]),(937552,[202]),(937560,[]),(937688,[]),(937568,[417,832,833,834]),(937696,[835]),(937512,[809]),(937576,[]),(937640,[803]),(937704,[]),(937520,[817]),(937584,[]),(937648,[812,836,837]),(937712,[]),(937681,[818])]
def block7x27 : List Node := [(937425,[672,819]),(937510,[384,776,834,835]),(937702,[772]),(741136,[560,838,839,840,841,842,843]),(741200,[]),(741264,[533,844,845]),(741328,[]),(741144,[367,671,846,847,848,849,850,851]),(741208,[852,853,854]),(741272,[610,855,856,857,858]),(741336,[677,857,859,860]),(741152,[861,862,863,864,865,866,867]),(741216,[]),(741280,[868,869,870,871]),(741344,[871]),(741160,[674,872]),(740712,[674,678,684,860,873,874]),(741224,[874]),(741288,[673,875]),(740840,[673,679,685,852,858,859,874,876]),(741352,[874]),(741132,[877,878]),(741196,[736]),(741260,[735,879])]
def block7x28 : List Node := [(741324,[879,880,881]),(741140,[]),(741204,[882,883,884,885]),(741268,[]),(741332,[]),(741148,[]),(741212,[886,887]),(741276,[888,889,890,891]),(741340,[892,893]),(741164,[]),(741228,[]),(741292,[894,895]),(741356,[]),(741133,[]),(741197,[766,896,897]),(741261,[765]),(741325,[]),(741141,[898]),(741205,[898]),(741269,[]),(741333,[899,900]),(740893,[385,480,676,682,776,859,901,902]),(741149,[901]),(741213,[676])]
def block7x29 : List Node := [(741277,[675]),(741085,[675,683,772,860,901,903,904,905,906]),(741341,[901,907,908]),(1003096,[207]),(1003224,[152]),(1003104,[414,909,910]),(1003232,[328,608,677,911,912]),(1003048,[913,914,915,916,917,918]),(1003112,[826]),(1003176,[919,920]),(1003240,[827,921]),(1003056,[784]),(1002608,[673,684,912,922,923,924]),(1003120,[828,923]),(1002864,[678,784]),(1003184,[783]),(1002736,[609,669,674,685,911,925,926,927]),(1003248,[831,926]),(1002992,[679,783]),(1003049,[]),(1003113,[827,868,921]),(1003177,[]),(1003241,[826,861]),(1003057,[923])]
def block7x30 : List Node := [(1003121,[831,875]),(1003185,[926]),(1003249,[828,872]),(1003046,[682,911,928]),(1003238,[683,912,929]),(822984,[]),(822728,[4]),(822992,[]),(822736,[4]),(822872,[520,930,931]),(823000,[515,932]),(822880,[933,934]),(823008,[590]),(822888,[202,803,820]),(823016,[202,716,935,936]),(822832,[]),(822896,[]),(822960,[937,938]),(823024,[]),(822865,[939]),(822609,[940]),(822874,[941]),(822938,[515,932]),(822822,[])]
def block7x31 : List Node := [(823014,[]),(888513,[4]),(888209,[4]),(888067,[]),(888259,[]),(888068,[]),(888260,[942,943]),(888069,[201,868,944,945]),(888261,[201,827]),(888070,[]),(888134,[]),(888198,[]),(888262,[]),(888358,[]),(888550,[]),(954056,[]),(953936,[]),(953944,[]),(954072,[514]),(953952,[946,947]),(954080,[]),(953960,[202,809]),(954088,[202,720]),(953904,[])]
def block7x32 : List Node := [(953968,[]),(954032,[]),(954096,[]),(954065,[939]),(953809,[940]),(953946,[514]),(954010,[]),(953894,[]),(954086,[]),(1019480,[536]),(1019608,[]),(1019488,[948,949,950]),(1019616,[614,615,951]),(1019496,[201,826]),(1019624,[201,861]),(1019440,[]),(1019504,[]),(1019568,[952,953,954,955,956,957]),(1019632,[]),(1019430,[950,951]),(1019622,[]),(831176,[]),(830920,[4]),(831184,[])]
def block7x33 : List Node := [(830928,[4]),(831064,[547,958]),(831192,[959,960]),(831072,[72,648]),(831200,[72,591,961]),(831080,[202,812]),(831208,[202,725,784]),(831088,[]),(831216,[]),(831057,[962]),(830801,[963]),(831002,[547,958]),(831194,[]),(831010,[648,961,964]),(831202,[965]),(831082,[966,967]),(831146,[784,968]),(896536,[]),(896664,[]),(896544,[71,969]),(896672,[71,580]),(896705,[4]),(896401,[4]),(896546,[])]
def block7x34 : List Node := [(896738,[580,969,970]),(896261,[201,875]),(896453,[201,831]),(896262,[]),(896454,[]),(962248,[]),(962128,[]),(962136,[546,971]),(962264,[]),(962144,[71,645]),(962272,[71,972]),(962152,[202,817,821]),(962280,[202,728,783]),(962160,[]),(962288,[]),(962257,[962]),(962001,[963]),(962074,[]),(962266,[546,971]),(962082,[]),(962274,[645,972]),(962154,[783,973,974]),(962218,[975]),(1027672,[])]
def block7x35 : List Node := [(1027800,[]),(1027680,[72,581,976]),(1027808,[72,619,620,977]),(1027688,[201,828]),(1027816,[201,872]),(1027696,[]),(1027824,[]),(1027618,[581,976,977]),(1027810,[978]),(791240,[]),(790984,[4]),(791248,[]),(790992,[4]),(791128,[979,980]),(791256,[]),(791136,[981,982]),(791264,[]),(791088,[]),(791152,[]),(791216,[983,984]),(791280,[]),(791121,[985]),(790865,[986]),(790853,[])]
def block7x36 : List Node := [(790917,[]),(791070,[]),(791262,[]),(856769,[4]),(856465,[4]),(856601,[]),(856793,[0,987]),(856609,[988]),(856801,[154,989]),(856625,[990,991]),(856817,[992]),(856323,[993,994]),(856515,[0,68,995,996]),(856324,[231,739,882]),(856516,[154,997,998]),(856069,[739,999,1000,1001]),(856581,[536,1002,1003]),(856325,[]),(856261,[245,323,562,882,941,1004,1005,1006]),(856773,[520,1007,1008]),(856517,[514,941]),(856070,[741,884,993,1009]),(856582,[1002,1007,1010]),(856326,[])]
def block7x37 : List Node := [(856390,[1010,1011,1012]),(856454,[1013,1014,1015]),(856262,[742,885,990,994,1016,1017,1018,1019]),(856774,[1003,1008,1013]),(856518,[990,992,1018,1020]),(856342,[991,1018]),(856470,[1020]),(856606,[394,743,993,1000,1005,1021]),(856798,[994,1001,1006,1022]),(922312,[]),(922192,[520,536,1010,1013]),(922200,[1,1023,1024,1025]),(922328,[1026]),(922208,[155,744,1027,1028]),(922336,[745]),(922216,[515]),(922344,[]),(922160,[1029,1030]),(922224,[983]),(922288,[1020]),(922352,[]),(922321,[985]),(922065,[986]),(922137,[1,1031])]
def block7x38 : List Node := [(922329,[1032]),(922145,[155]),(922337,[1033]),(922161,[983]),(922353,[]),(922142,[395,746]),(922334,[1025,1026]),(987736,[29,1034,1035]),(987864,[]),(987744,[1036,1037]),(987872,[167]),(987752,[]),(987880,[]),(987696,[]),(987760,[984,1038]),(987824,[992]),(987888,[]),(987414,[984,1038]),(987542,[]),(987678,[]),(987870,[]),(799432,[29,68,1039,1040]),(799176,[4,1041]),(799440,[590,614])]
def block7x39 : List Node := [(799184,[4]),(799320,[1042,1043]),(799448,[1,1031]),(799328,[1044,1045]),(799456,[1046,1047]),(799280,[]),(799344,[]),(799408,[1048,1049,1050,1051,1052,1053]),(799472,[]),(799313,[1054]),(799057,[1055]),(799045,[]),(799109,[]),(799254,[]),(799446,[]),(864961,[4]),(864657,[4]),(864515,[]),(864707,[]),(864516,[747,1056,1057]),(864708,[748,1058,1059]),(864517,[]),(864709,[]),(864262,[71,72,749,886])]
def block7x40 : List Node := [(864774,[1060]),(864518,[]),(864582,[1060]),(864646,[1061]),(864454,[71,72,750,887]),(864966,[1061]),(864710,[]),(864790,[1062]),(864982,[1063]),(930504,[]),(930384,[1060,1061]),(929880,[753,888,1041,1064,1065,1066]),(930392,[]),(930136,[29,1041,1067,1068]),(930008,[754,889,1069,1070]),(930520,[]),(930264,[68,1071,1072]),(930400,[751,1073,1074]),(930528,[752]),(930408,[]),(930536,[]),(930352,[1040,1075,1076]),(929904,[71,72,755,890]),(930416,[])]
def block7x41 : List Node := [(930160,[1040,1067,1071]),(930480,[1039,1077,1078]),(930032,[71,72,756,891]),(930544,[]),(930288,[1039,1068,1072]),(930513,[1054,1064]),(930257,[1055]),(930326,[1063,1065,1069]),(930518,[1062,1066,1070]),(995928,[]),(996056,[0]),(995936,[1079,1080]),(996064,[758,893]),(995432,[893,1081,1082,1083]),(995944,[]),(995688,[590]),(995560,[758,987,1032,1084,1085,1086]),(996072,[]),(995816,[614]),(995888,[1087,1088,1089,1090]),(995952,[]),(996016,[1091,1092]),(996080,[]),(995862,[1082,1085])]
def block7x42 : List Node := [(996054,[1083,1086]),(807624,[809,827]),(807368,[4]),(807632,[1093,1094]),(807376,[4]),(807000,[733,877,1095,1096,1097,1098,1099,1100]),(807512,[1101,1102,1103,1104]),(807256,[167]),(807128,[306,734,878,988,1105,1106]),(807640,[155,988]),(807384,[231]),(807520,[1107,1108,1109]),(807648,[1110,1111,1112]),(807472,[1113,1114,1115,1116]),(807536,[]),(807600,[1117,1118]),(807664,[]),(807505,[1119]),(807249,[1120]),(807237,[]),(807301,[]),(807462,[1099,1105]),(807654,[1100,1106,1109,1112]),(873153,[4])]
def block7x43 : List Node := [(872849,[4]),(872707,[]),(872899,[]),(872708,[1121]),(872900,[1122,1123,1124]),(872453,[201,202,1125,1126]),(872965,[826]),(872709,[]),(872645,[201,202,1127,1128]),(873157,[803]),(872901,[]),(872710,[]),(872774,[1129,1130,1131,1132]),(872838,[1133,1134]),(872902,[]),(872998,[1121,1124,1125,1127]),(873190,[1126,1128]),(938696,[167,231]),(938576,[803,826]),(938584,[]),(938712,[]),(938592,[1135,1136,1137]),(938720,[1138]),(938088,[201,202,1139,1140])]
def block7x44 : List Node := [(938600,[]),(938344,[809]),(938216,[201,202,1141,1142]),(938728,[]),(938472,[827]),(938544,[1143,1144]),(938608,[]),(938672,[1145,1146,1147,1148,1149,1150]),(938736,[]),(938705,[879,1119]),(938449,[1120]),(938534,[1137,1138,1139,1141]),(938726,[1140,1142]),(1004120,[]),(1004248,[154]),(1004128,[1151,1152]),(1004256,[1153,1154]),(1004136,[]),(1004264,[]),(1004080,[1094]),(1003632,[737,880,1154,1155]),(1004144,[]),(1003888,[1094]),(1004208,[1093])]
def block7x45 : List Node := [(1003760,[738,881,989,1033,1153,1156]),(1004272,[]),(1004016,[1093]),(1004070,[1153,1157]),(1004262,[1154,1158]),(832200,[984,1020]),(831944,[4,1159]),(832208,[]),(831952,[4]),(832088,[1013,1160]),(832216,[983]),(832096,[72,1061]),(832224,[72,1161,1162,1163]),(832104,[1164,1165]),(832232,[1094]),(832081,[1166]),(831825,[1167]),(832026,[991,1013,1160]),(832218,[1168]),(832034,[1061,1163]),(832226,[]),(832106,[1169]),(832170,[1094]),(831814,[])]
def block7x46 : List Node := [(831878,[]),(897560,[]),(897688,[]),(897568,[71,1170]),(897696,[71,1039]),(897729,[4]),(897425,[4]),(897570,[]),(897762,[1039,1170]),(897285,[]),(897477,[1171,1172]),(897286,[]),(897478,[]),(963272,[]),(963152,[]),(962648,[761,894,1017,1159,1173,1174,1175,1176]),(963160,[1010,1174]),(962904,[984,1159]),(962776,[762,895,1177,1178]),(963288,[]),(963032,[1020]),(963168,[71,1060]),(963296,[71,1179]),(963176,[759,1180,1181])]
def block7x47 : List Node := [(963304,[760,1093]),(963184,[]),(963312,[]),(963281,[1166,1173]),(963025,[1167]),(963098,[1174]),(963290,[1010]),(963106,[1175,1177]),(963298,[1060,1176,1178,1179]),(963178,[1093,1182]),(963242,[]),(1028696,[]),(1028824,[992]),(1028704,[72,1040,1183]),(1028832,[72,1184]),(1028712,[1185,1186]),(1028840,[]),(1028720,[]),(1028848,[]),(1028642,[1040,1183,1184]),(1028834,[]),(792264,[]),(792008,[4,1187]),(792272,[983,992])]
def block7x48 : List Node := [(792016,[4,1187,1188]),(792152,[72,74]),(792280,[72,1189]),(792160,[254,1190,1191,1192,1193]),(792288,[]),(791633,[767,898,1194,1195]),(792145,[1196]),(791889,[1197]),(792089,[74,1189,1198]),(792281,[1199]),(792097,[254,1200]),(792289,[]),(791877,[547]),(791941,[]),(791878,[1013]),(791942,[984]),(857793,[4,1187]),(857489,[4,1187]),(857625,[]),(857817,[2,1201,1202,1203]),(857347,[71,1202]),(857539,[2,71,1203]),(857348,[]),(857540,[1204,1205])]
def block7x49 : List Node := [(857349,[]),(857541,[]),(857350,[]),(857542,[]),(923336,[1187]),(923216,[1187]),(923224,[3,72]),(923352,[72,1206]),(923232,[1207,1208]),(923360,[]),(923240,[]),(923368,[]),(923248,[]),(923376,[1020]),(923345,[1196]),(923089,[1197,1209]),(923161,[3,1206]),(923353,[]),(988760,[71,73]),(988888,[71,1210]),(988768,[249,768,1211,1212]),(988896,[769]),(988776,[546]),(988904,[])]
def block7x50 : List Node := [(988272,[770,899,1016,1168,1188,1209,1213,1214]),(988784,[1010,1168]),(988528,[983,1188]),(988400,[771,900,1215,1216]),(988912,[]),(988656,[992]),(988697,[1213,1215]),(988889,[73,1210,1214,1216,1217]),(988705,[]),(988897,[249]),(538312,[71,676,772,1218,1219,1220]),(538056,[71,72,405,773,901,1221,1222,1223]),(538568,[1224,1225]),(538384,[1189,1226]),(538448,[1226]),(538512,[1206]),(538576,[1227,1228]),(538392,[1229,1230,1231]),(538456,[326,406,407,1232,1233]),(538520,[1234,1235,1236]),(538584,[326,405,408]),(538372,[961,1237]),(538436,[1237]),(538500,[])]
def block7x51 : List Node := [(538564,[977]),(538373,[1163]),(538437,[]),(538501,[1238,1239]),(538565,[1184,1240,1241,1242,1243]),(800456,[71]),(800200,[4]),(800464,[591,619,1218]),(800208,[4]),(800344,[74,1198]),(800472,[3,1244,1245]),(800352,[398,447,1246,1247]),(800480,[325]),(800337,[1248]),(800081,[1218,1249]),(800289,[447,1229]),(800353,[406,1250,1251,1252]),(800417,[325,1234,1253,1254,1255]),(800481,[405]),(800069,[648,964]),(800133,[581]),(800070,[1061]),(800134,[1040,1256,1257]),(865985,[4])]
def block7x52 : List Node := [(865681,[4]),(865539,[]),(865731,[]),(865540,[774]),(865732,[775,1258,1259]),(865541,[]),(865733,[]),(865542,[]),(865734,[]),(931016,[72,326,409,675,776,1218]),(931528,[1218]),(931408,[72]),(931416,[]),(931544,[]),(931424,[444,777,1260,1261]),(931552,[778]),(931432,[]),(931560,[]),(931440,[]),(931568,[]),(931537,[1248]),(931281,[1218,1249]),(734992,[1210,1262,1263,1264,1265,1266,1267,1268]),(735056,[])]
def block7x53 : List Node := [(735120,[1202,1269,1270,1271]),(735184,[1271,1272]),(735000,[405,1273,1274,1275,1276,1277,1278,1279]),(735064,[1280,1281,1282]),(735128,[1283,1284,1285,1286]),(735192,[780,906,1221]),(735008,[972,1220]),(734560,[906,1220,1222,1224,1287,1288]),(735072,[1288]),(735136,[969,1219,1289]),(734688,[780,1219,1223,1225,1268,1272,1280,1286,1288,1290]),(735200,[1288,1289]),(735016,[1179,1291,1292,1293,1294,1295,1296]),(735080,[]),(735144,[1170,1297,1298]),(735208,[]),(996952,[73]),(997080,[2,1201]),(996960,[443,1299,1300]),(997088,[324,782,908,1221]),(996456,[651,908,965,1219,1224,1301]),(996968,[645,965]),(996712,[591,1222]),(996584,[663,782,978,1199,1217,1220,1225,1302,1303,1304])]
def block7x54 : List Node := [(997096,[580,970,978]),(996840,[619,1223]),(996976,[1060]),(997104,[1039]),(996897,[]),(996961,[324,1283,1303,1305,1306]),(997025,[1304,1307,1308]),(997089,[443,1273,1309]),(808648,[817,831]),(808392,[4]),(808656,[]),(808400,[4]),(808536,[254,1200]),(808664,[1310,1311]),(808544,[72,447]),(808672,[72,1229,1312,1313]),(808529,[1314,1315]),(808273,[1316]),(808261,[]),(808325,[]),(808262,[]),(808326,[]),(874008,[]),(874136,[])]
def block7x55 : List Node := [(873504,[406,763,896,966,973,1169,1182,1314,1317,1318]),(874016,[71,406,1283]),(873760,[444,1318,1319,1320]),(873632,[469,764,897,1250]),(874144,[71,324,1250]),(873888,[398,1321,1322]),(874177,[4,1318]),(873873,[4]),(873477,[201,202,1251,1305]),(873989,[828,1319,1321]),(873733,[]),(873669,[201,202,924,967,1252,1306]),(874181,[812,1320,1322]),(873925,[783,967,974]),(873734,[]),(873926,[1093]),(939720,[]),(939600,[398,444,812,828]),(939608,[]),(939736,[]),(939616,[72,325,1253]),(939744,[72,1234]),(939112,[201,202,925,975,1254,1307]),(939624,[784,968,975])]
def block7x56 : List Node := [(939368,[817]),(939240,[201,202,1255,1308]),(939752,[]),(939496,[831]),(939632,[1094]),(939760,[1323,1324]),(939729,[1315]),(939473,[1316]),(1005144,[249]),(1005272,[]),(1005152,[71,443,1309]),(1005280,[71,1273]),(1005160,[]),(1005288,[]),(1005168,[]),(1005296,[])]
def block8x0 : List Node := [(776,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29]),(840,[0,2,4,5,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57]),(904,[1,31,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93]),(968,[3,30,58,59,84,85,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115]),(770,[6,60,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139]),(834,[33,36,86,96,116,118,122,123,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175]),(898,[34,94,117,147,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197]),(962,[9,37,62,87,119,146,176,177,192,193,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227]),(778,[6,10,88,94,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263]),(842,[33,62,228,230,238,239,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291]),(906,[11,34,60,89,229,265,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320]),(970,[9,96,231,264,292,293,312,313,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,347]),(771,[12,64,124,200,348,349,350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371]),(835,[39,100,151,158,182,222,348,350,364,365,372,373,374,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391,392,393]),(899,[40,98,152,180,349,375,394,395,396,397,398,399,400,401,402,403,404,405,406,407,408,409,410,411,412,413]),(963,[15,66,127,159,204,223,351,374,394,395,408,409,414,415,416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,435]),(779,[12,98,240,323,436,437,438,439,440,441,442,443,444,445,446,447,448,449,450,451,452,453,454,455,456,457,458]),(843,[39,66,271,298,436,438,452,453,454,459,460,461,462,463,464,465,466,467,468,469,470,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,488]),(907,[40,64,272,296,437,460,489,490,491,492,493,494,495,496,497,498,499,500,501,502,503,504,505,506,507,508,509,510,511,512,513,514,515,516]),(971,[15,100,243,327,439,459,489,490,507,508,517,518,519,520,521,522,523,524,525,526,527,528,529,530,531,532]),(531,[16,42,90,110,128,156,194,220,244,245,276,314,339,340,533,534,535,536,537,538,539,540,541,542,543,544,545,546,547,548,549,550,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565,566,567,568,569,570,571,572,573,574,575,576,577,578,579,580,581,582,583]),(787,[124,180,240,246,296,341,366,376,410,430,455,461,509,529,534,535,584,585,586,587,588,589,590,591,592,593,594,595,596,597,598,599,600,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615]),(851,[151,204,271,327,533,584,586,604,605,616,617,618,619,620,621,622,623,624,625,626,627,628,629,630,631]),(915,[152,200,247,272,323,342,585,617,632,633,634,635,636,637,638,639,640,641,642,643,644,645,646,647,648,649,650])]
def block8x1 : List Node := [(723,[17,43,91,111,129,157,195,221,248,277,315,343,534,535,632,651,652,653,654,655,656,657,658,659,660,661,662,663,664,665,666,667,668,669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688,689,690,691,692,693,694,695,696,697,698]),(979,[127,182,243,298,367,377,411,431,456,462,510,530,534,535,587,616,633,634,647,648,699,700,701,702,703,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721,722,723,724]),(803,[356,368,400,432,444,463,495,511,596,606,639,715,725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740,741,742,743,744]),(867,[381,422,476,523,607,623,705,716,725,727,739,740,745,746,747,748,749,750,751,752,753,754,755,756,757,758]),(931,[358,402,446,497,598,608,641,717,726,746,759,760,761,762,763,764,765,766,767,768,769,770,771,772,773,774,775,776]),(995,[369,382,418,433,464,477,512,521,609,624,703,718,728,745,759,760,771,772,777,778,779,780,781,782,783,784,785,786,787,788]),(811,[360,404,448,465,499,513,600,610,643,719,735,767,789,790,791,792,793,794,795,796,797,798,799,800,801,802,803,804,805,806,807,808]),(875,[387,428,482,527,611,627,711,720,754,785,789,791,801,802,809,810,811,812,813,814,815,816,817,818,819,820]),(939,[362,406,450,503,602,612,645,721,737,769,790,814,821,822,823,824,825,826,827,828,829,830,831,832,833,834,835,836,837,838]),(1003,[388,426,466,483,514,525,613,628,707,722,755,783,792,813,821,822,831,832,839,840,841,842,843,844,845,846,847,848]),(772,[18,68,130,208,356,418,558,673,849,850,851,852,853,854,855,856,857,858,859,860,861,862,863,864,865,866]),(836,[22,45,104,112,161,164,186,224,253,344,381,402,559,674,741,773,849,851,861,862,867,868,869,870,871,872,873,874,875,876,877,878,879,880,881,882,883,884,885,886,887,888,889,890,891,892,893,894,895,896]),(900,[46,102,162,184,254,345,382,400,560,675,742,774,850,868,897,898,899,900,901,902,903,904,905,906,907,908,909,910,911,912,913,914,915,916,917,918]),(964,[21,23,72,113,133,165,212,225,358,422,561,676,852,867,897,898,909,910,919,920,921,922,923,924,925,926,927,928,929,930,931,932]),(780,[18,102,249,331,444,521,562,677,869,911,933,934,935,936,937,938,939,940,941,942,943,944,945,946,947,948,949,950]),(844,[45,72,279,302,476,497,563,678,933,935,945,946,951,952,953,954,955,956,957,958,959,960,961,962,963,964,965,966,967,968]),(908,[46,68,280,300,477,495,564,679,934,952,969,970,971,972,973,974,975,976,977,978,979,980,981,982,983,984,985,986,987,988,989,990,991,992]),(972,[21,104,252,333,446,523,565,680,870,912,936,951,969,970,989,990,993,994,995,996,997,998,999,1000,1001,1002,1003,1004,1005,1006,1007,1008]),(788,[130,184,249,300,554,596,669,703,871,913,1009,1010,1011,1012,1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023,1024,1025,1026,1027,1028,1029,1030]),(852,[161,212,279,333,555,623,641,670,1009,1011,1025,1026,1031,1032,1033,1034,1035,1036,1037,1038,1039,1040,1041,1042,1043,1044,1045,1046,1047,1048]),(916,[162,208,280,331,556,624,639,671,1010,1032,1049,1050,1051,1052,1053,1054,1055,1056,1057,1058,1059,1060,1061,1062,1063,1064,1065,1066,1067,1068]),(980,[133,186,252,302,557,598,672,705,872,914,1012,1031,1049,1050,1065,1066,1069,1070,1071,1072,1073,1074,1075,1076,1077,1078,1079,1080,1081,1082,1083,1084]),(812,[566,681,735,783,857,873,905,915,941,981,1021,1061,1085,1086,1087,1088,1089,1090,1091,1092,1093,1094,1095,1096,1097,1098,1099,1100,1101,1102,1103,1104]),(876,[567,682,754,769,888,927,962,1005,1044,1079,1085,1087,1095,1096,1105,1106,1107,1108,1109,1110,1111,1112,1113,1114,1115,1116])]
def block8x2 : List Node := [(940,[568,683,737,785,859,907,943,985,1023,1063,1086,1110,1117,1118,1119,1120,1121,1122,1123,1124,1125,1126,1127,1128,1129,1130,1131,1132,1133,1134,1135,1136,1137,1138]),(1004,[569,684,755,767,874,889,916,925,963,1003,1045,1075,1088,1109,1117,1118,1131,1132,1139,1140,1141,1142,1143,1144,1145,1146,1147,1148]),(773,[24,76,134,216,360,426,574,689,803,833,857,893,925,929,1097,1133,1149,1150,1151,1152,1153,1154,1155,1156,1157,1158,1159,1160,1161,1162,1163,1164,1165,1166,1167]),(837,[51,108,169,190,387,406,575,690,888,907,1149,1151,1157,1158,1159,1168,1169,1170,1171,1172,1173,1174,1175,1176,1177,1178,1179]),(901,[52,106,170,188,388,404,576,691,889,894,905,930,1150,1169,1180,1181,1182,1183,1184,1185,1186,1187,1188,1189,1190,1191,1192,1193]),(965,[27,80,137,218,362,428,577,692,804,834,859,927,1098,1134,1152,1168,1180,1181,1190,1191,1194,1195,1196,1197,1198,1199,1200,1201,1202,1203,1204,1205,1206,1207,1208,1209]),(525,[28,56,92,114,138,174,196,226,259,260,290,316,317,346,370,392,412,434,457,487,515,531,578,614,630,649,693,723,743,757,775,787,865,895,917,931,949,967,991,1007,1029,1047,1067,1083,1210,1211,1212,1213,1214,1215,1216,1217,1218,1219,1220,1221,1222,1223,1224,1225,1226,1227,1228]),(781,[24,106,255,261,318,335,448,525,579,694,805,815,835,847,941,1003,1099,1111,1135,1147,1160,1170,1192,1206,1211,1212,1229,1230,1231,1232,1233,1234,1235,1236,1237,1238,1239,1240,1241,1242,1243,1244,1245,1246]),(845,[51,80,285,308,482,503,580,695,962,985,1210,1229,1231,1237,1238,1247,1248,1249,1250,1251,1252,1253,1254,1255,1256]),(909,[52,76,262,286,304,319,483,499,581,696,963,981,1230,1248,1257,1258,1259,1260,1261,1262,1263,1264,1265,1266,1267,1268,1269]),(717,[29,57,93,115,139,175,197,227,263,291,320,347,371,393,413,435,458,488,516,532,582,615,631,650,697,724,744,758,776,788,866,896,918,932,950,968,992,1008,1030,1048,1068,1084,1211,1212,1257,1270,1271,1272,1273,1274,1275,1276,1277,1278,1279,1280,1281,1282,1283,1284,1285,1286,1287]),(973,[27,108,258,337,450,527,583,698,806,816,836,848,943,1005,1100,1112,1136,1148,1161,1171,1193,1207,1211,1212,1232,1247,1258,1259,1268,1269,1288,1289,1290,1291,1292,1293,1294,1295,1296,1297,1298,1299,1300,1301,1302,1303]),(789,[134,188,255,304,570,600,685,707,1021,1075,1162,1208,1239,1300,1304,1305,1306,1307,1308,1309,1310,1311,1312,1313,1314,1315,1316,1317]),(853,[169,218,285,337,571,627,645,686,807,837,1044,1063,1101,1137,1240,1301,1304,1306,1312,1313,1318,1319,1320,1321,1322,1323,1324,1325,1326,1327,1328,1329,1330,1331,1332,1333,1334,1335]),(917,[170,216,286,335,572,628,643,687,808,838,1045,1061,1102,1138,1241,1302,1305,1327,1336,1337,1338,1339,1340,1341,1342,1343,1344,1345,1346,1347,1348,1349,1350,1351]),(981,[137,190,258,308,573,602,688,711,1023,1079,1163,1209,1242,1303,1307,1326,1336,1337,1350,1351,1352,1353,1354,1355,1356,1357,1358,1359])]
def block9x0 : List Node := [(0,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63])]
def blocks : Nat → List (List Node)
  | 4 => [block4x0]
  | 5 => [block5x0,block5x1]
  | 6 => [block6x0,block6x1,block6x2,block6x3,block6x4,block6x5,block6x6,block6x7,block6x8,block6x9,block6x10,block6x11,block6x12,block6x13,block6x14,block6x15,block6x16,block6x17,block6x18,block6x19,block6x20,block6x21,block6x22,block6x23,block6x24,block6x25,block6x26,block6x27,block6x28,block6x29,block6x30,block6x31,block6x32,block6x33,block6x34,block6x35,block6x36,block6x37,block6x38,block6x39,block6x40,block6x41,block6x42,block6x43,block6x44,block6x45,block6x46,block6x47,block6x48,block6x49,block6x50,block6x51,block6x52,block6x53,block6x54,block6x55]
  | 7 => [block7x0,block7x1,block7x2,block7x3,block7x4,block7x5,block7x6,block7x7,block7x8,block7x9,block7x10,block7x11,block7x12,block7x13,block7x14,block7x15,block7x16,block7x17,block7x18,block7x19,block7x20,block7x21,block7x22,block7x23,block7x24,block7x25,block7x26,block7x27,block7x28,block7x29,block7x30,block7x31,block7x32,block7x33,block7x34,block7x35,block7x36,block7x37,block7x38,block7x39,block7x40,block7x41,block7x42,block7x43,block7x44,block7x45,block7x46,block7x47,block7x48,block7x49,block7x50,block7x51,block7x52,block7x53,block7x54,block7x55,block7x56]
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
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem valid5 : ValidLevel 5 := by
  apply liftLevel valid4
  simp only [blocks,List.all_cons,List.all_nil,vblock5x0,vblock5x1,Bool.true_and]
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
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem valid6 : ValidLevel 6 := by
  apply liftLevel valid5
  simp only [blocks,List.all_cons,List.all_nil,vblock6x0,vblock6x1,vblock6x2,vblock6x3,vblock6x4,vblock6x5,vblock6x6,vblock6x7,vblock6x8,vblock6x9,vblock6x10,vblock6x11,vblock6x12,vblock6x13,vblock6x14,vblock6x15,vblock6x16,vblock6x17,vblock6x18,vblock6x19,vblock6x20,vblock6x21,vblock6x22,vblock6x23,vblock6x24,vblock6x25,vblock6x26,vblock6x27,vblock6x28,vblock6x29,vblock6x30,vblock6x31,vblock6x32,vblock6x33,vblock6x34,vblock6x35,vblock6x36,vblock6x37,vblock6x38,vblock6x39,vblock6x40,vblock6x41,vblock6x42,vblock6x43,vblock6x44,vblock6x45,vblock6x46,vblock6x47,vblock6x48,vblock6x49,vblock6x50,vblock6x51,vblock6x52,vblock6x53,vblock6x54,vblock6x55,Bool.true_and]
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
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem valid7 : ValidLevel 7 := by
  apply liftLevel valid6
  simp only [blocks,List.all_cons,List.all_nil,vblock7x0,vblock7x1,vblock7x2,vblock7x3,vblock7x4,vblock7x5,vblock7x6,vblock7x7,vblock7x8,vblock7x9,vblock7x10,vblock7x11,vblock7x12,vblock7x13,vblock7x14,vblock7x15,vblock7x16,vblock7x17,vblock7x18,vblock7x19,vblock7x20,vblock7x21,vblock7x22,vblock7x23,vblock7x24,vblock7x25,vblock7x26,vblock7x27,vblock7x28,vblock7x29,vblock7x30,vblock7x31,vblock7x32,vblock7x33,vblock7x34,vblock7x35,vblock7x36,vblock7x37,vblock7x38,vblock7x39,vblock7x40,vblock7x41,vblock7x42,vblock7x43,vblock7x44,vblock7x45,vblock7x46,vblock7x47,vblock7x48,vblock7x49,vblock7x50,vblock7x51,vblock7x52,vblock7x53,vblock7x54,vblock7x55,vblock7x56,Bool.true_and]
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
theorem window12to13 : PEqualNP.MetaComplexity.HasCircuitSize 6 target 13 ∧ ¬ PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 := by
  refine ⟨PEqualNP.Outside.Budget139160.upper,noEleven ?_⟩
  exact valid9 (0,(block9x0.head! : Node).2) (by decide +kernel)
theorem noAtEleven : ¬ PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17872602316788479253 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := window12to13.2
end PEqualNP.Outside.Signed139160
