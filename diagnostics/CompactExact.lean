import PEqualNP.Defs
import Std.Tactic.BVDecide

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


/-!
# Relabelling the inputs of a circuit, and fixing many inputs with two-gate savings

Helper module (proofs only, no statement may use it).

* `relabel_size`: if `h` on `n` inputs has a circuit with at most `s` gates, then for every map
  `π : Fin n → Fin m` the function `x ↦ h (x ∘ π)` on `m` inputs has one too. The input wires
  of the circuit are renamed along `π` and the gate wires are shifted by `m - n`; a wire that
  does not exist stays one that does not exist, so every wire keeps its value.
* `dep_lower_set`: a function that depends on every input of a set `T` has no circuit with
  fewer than `|T| - 1` gates (L-meta-011 for a set of inputs).
* `gate_elim_at`: the two-gate elimination `gate_elim_two` at any input position, the arity
  kept: the restriction is `x ↦ f (update x p b)`.
* `fix_many`: fixing the inputs of a list `L` one at a time, each saving two gates, then the
  inputs of `T` all matter: at least `|T| + 2 |L| - 1` gates.
-/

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

private theorem getD_snoc_eq {α : Type} (l : List α) (v d : α) :
    (l ++ [v]).getD l.length d = v := by
  rw [List.getD_append_right _ _ _ _ (by omega), Nat.sub_self]
  rfl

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

namespace PEqualNP.Outside.NotFloor139240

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

end PEqualNP.Outside.NotFloor139240

open PEqualNP.Outside.NotFloor139240

theorem PEqualNP.Outside.NotFloor139240 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (1291444580518767104 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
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
  have e11 : C.eval (List.ofFn (board 9)) = true := (computes _).trans (by decide +kernel)
  have e27 : C.eval (List.ofFn (board 25)) = false := (computes _).trans (by decide +kernel)
  have e59 : C.eval (List.ofFn (board 31)) = true := (computes _).trans (by decide +kernel)
  have e63 : C.eval (List.ofFn (board 63)) = false := (computes _).trans (by decide +kernel)
  have ab := drop (board 9) (board 25) (by intro i; fin_cases i <;> decide) e11 e27
  have bc : rank (board 25) ≤ rank (board 31) := mono (by intro i; fin_cases i <;> decide)
  have cd := drop (board 31) (board 63) (by intro i; fin_cases i <;> decide) e59 e63
  have upper := bound (board 63)
  have cnt : PEqualNP.NotBracket.notCount D = PEqualNP.NotBracket.notCount C := padCount C
  rw [cnt] at upper
  by_contra! small
  have casesN : PEqualNP.NotBracket.notCount C = 0 ∨ PEqualNP.NotBracket.notCount C = 1 := by omega
  rcases casesN with eq | eq <;> rw [eq] at upper <;> norm_num at upper <;> omega

-- The two-mode live-state and cofactor checker follows L_meta_1674 and L_meta_670.
-- The truth table, restrictions and search certificates below are instance-specific.

-- Shared forest and cofactor certificates from L_meta_1674 and PR 11111 for L_meta_1677.
-- The original credit line is retained below.

-- The checker and the bound certificates are adapted from PEqualNP/Outside/L_meta_1667.lean (Apache-2.0).
-- Two modes: u=false are monotone runs (AND, OR); u=true are runs up to complement, where negation is free.
namespace PEqualNP.Outside.Binary139240
open PEqualNP.CircuitLowerBounds
def natLimbs (xs : List Nat) : Nat := xs.foldl (fun a n => (a <<< 80) + n) 0
def bitLimbs {n : Nat} (xs : List Nat) : BitVec n := BitVec.ofNat n (natLimbs xs)
abbrev Sig := BitVec 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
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

def bit (i : Fin 64) (a : Sig) : Bool := a.getLsbD i.val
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

abbrev Row := Fin 64
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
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

def graph : Sig := 0x11ec2200ececaa00
theorem graph_proper : proper graph := by unfold proper; decide +kernel
def target (x : Fin 6 → Bool) := (1291444580518767104 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)
def instanceInputs : List Sig := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def sampleInstance (r : Row) (i : Fin 6) : Bool := bit r (instanceInputs.getD i.val zero)
theorem instanceList : List.ofFn (fun i : Fin 6 => instanceInputs.getD i.val zero) = instanceInputs := rfl
theorem instanceSampled (r : Row) : List.ofFn (sampleInstance r) = instanceInputs.map (bit r) := by
  rw [←instanceList,List.map_ofFn]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem instanceTable : ∀ r : Row, bit r graph = target (sampleInstance r) := by decide +kernel

theorem instanceEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates instanceInputs).getD i zero) =
      (C.wires (List.ofFn (sampleInstance r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),instanceSampled]
  rfl

def lowRow (i : Fin 6) : Row := Fin.ofNat 64 (([8, 16, 17, 1, 2, 11] : List Nat).getD i.val 0)
def highRow (i : Fin 6) : Row := Fin.ofNat 64 ((1 <<< i.val) ||| (([8, 16, 17, 1, 2, 11] : List Nat).getD i.val 0))

set_option maxHeartbeats 1000000 in
theorem allInstanceRequired :
    (∀ i : Fin 6, bit (lowRow i) graph ≠ bit (highRow i) graph) ∧
    (∀ i j : Fin 6, i ≠ j →
      bit (lowRow i) (instanceInputs.getD j.val zero) =
      bit (highRow i) (instanceInputs.getD j.val zero)) := by decide +kernel

theorem physicalSigned (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x)=target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k instanceInputs.toFinset := by
  have goalEq : (execute C.gates instanceInputs).getD C.output zero = graph := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    exact (instanceEval C legal C.output r).trans ((computes (sampleInstance r)).trans (instanceTable r).symm)
  have out := get_rep (u:=true) (execute C.gates instanceInputs) C.output
  rw [goalEq] at out
  unfold Repr at out
  have pg : bit 0 graph = false := by decide +kernel
  rw [nrm_id pg] at out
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
theorem count_split (C : Circuit) :
    C.gates.countP (fun g => !isNot g) + PEqualNP.NotBracket.notCount C = C.size := by
  have eq : (C.gates.filter isNot).length = PEqualNP.NotBracket.notCount C := by
    unfold PEqualNP.NotBracket.notCount
    congr 1
    apply List.filter_congr
    intro g _
    cases h : g.op <;> simp [isNot,h]
  rw [← eq]
  change C.gates.countP (fun g => !isNot g) + (C.gates.filter isNot).length = C.gates.length
  generalize C.gates = l
  induction l with
  | nil => rfl
  | cons g gs ih => cases h : isNot g <;> simp [List.countP_cons,List.filter_cons,h] at ih ⊢ <;> omega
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


private theorem stepExact {A : Type} {roots bank : List (Wire A)} {p d : Nat}
    {x y : Wire A} (hd : allowed true d) (h : Reach true roots p bank)
    (hx : Available true bank x) (hy : Available true bank y) :
    ∃ next, Reach true roots (p+1) next ∧ Available true next (comb d x y) ∧
      ∀ z, Available true bank z → Available true next z := by
  obtain ⟨op,l,r,eq,hl,hr,_,_⟩ := comb_prime hd hx hy
  refine ⟨_,Reach.two op h hl hr,?_,fun _ hh => available_cons _ hh⟩
  rw [eq]
  exact Or.inl (List.mem_cons_self)

private theorem kept_old {A : Type} {a b z : A} {l : List A} {ka kb : Bool}
    (h : z ∈ kept ka a (kept kb b l)) : z ∈ a::b::l := by
  rcases mem_kept h with rfl | h
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept h))

private theorem forceSide {A B : Type} (f : Bool → B → A) (x : Wire A)
    (proj : ∀ w q, x (f w q) = w) {a b : Wire A} {d : Nat}
    (hd : allowed true d) (used : x=a ∨ x=b) :
    ∃ w, Constant (restrictRows (f w) (comb d a b)) := by
  rcases used with rfl | rfl
  · rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact ⟨false,false,by funext q; simp [restrictRows,comb,combine,proj]⟩
    · exact ⟨true,true,by funext q; simp [restrictRows,comb,combine,proj]⟩
    · exact ⟨false,false,by funext q; simp [restrictRows,comb,combine,inv,proj]⟩
    · exact ⟨true,false,by funext q; simp [restrictRows,comb,combine,inv,proj]⟩
  · rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact ⟨false,false,by funext q; simp [restrictRows,comb,combine,proj]⟩
    · exact ⟨true,true,by funext q; simp [restrictRows,comb,combine,proj]⟩
    · exact ⟨true,false,by funext q; simp [restrictRows,comb,combine,inv,proj]⟩
    · exact ⟨false,false,by funext q; simp [restrictRows,comb,combine,inv,proj]⟩

theorem twoPin {A B : Type} (f : Bool → B → A) (x g : Wire A)
    (proj : ∀ w q, x (f w q) = w) (nc : ∀ w, ¬Constant (restrictRows (f w) g))
    (roots : Bool → List (Wire B)) {s ws} (run : Run true g s ws)
    (pivot : x ∈ ws) {p : Nat} (bank : Bool → List (Wire B))
    (hr : ∀ w, Reach true (roots w) p (bank w))
    (hs : ∀ w z, z ∈ ws → Available true (bank w) (restrictRows (f w) z)) :
    ∃ w n bs, Reach true (roots w) n bs ∧ Available true bs (restrictRows (f w) g) ∧ n+2 ≤ p+s := by
  classical
  induction run using Run.ind generalizing p bank with
  | stop =>
    have eq : x=g := by simpa using pivot
    exact False.elim (nc false ⟨false,by subst g; funext q; exact proj false q⟩)
  | perm h _ ih =>
    exact ih (h.mem_iff.mpr pivot) bank hr (fun w z hz => hs w z (h.mem_iff.mp hz))
  | @two s a b rest d hd ka kb tail ih =>
    by_cases used : x=a ∨ x=b
    · obtain ⟨w,hc⟩ := forceSide f x proj hd used
      have moved := restrict_run (f w) tail
      have supplied : supply true (bank w)
          ((comb d a b :: kept ka a (kept kb b rest)).map (restrictRows (f w))) := by
        intro z hz
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
        rcases List.mem_cons.mp hv with rfl | hb
        · exact Or.inr (Or.inl hc)
        · exact hs w v (kept_old hb)
      obtain ⟨n,bs,hb,hg,hh⟩ := contraction (nc w) moved (roots w) (hr w) supplied
      rw [List.map_cons,mass_cons,show cost (restrictRows (f w) (comb d a b))=1 from if_pos hc] at hh
      exact ⟨w,n,bs,hb,hg,by omega⟩
    · have px : x ∈ rest := by
        rcases List.mem_cons.mp pivot with h | h
        · exact False.elim (used (Or.inl h))
        · rcases List.mem_cons.mp h with h | h
          · exact False.elim (used (Or.inr h))
          · exact h
      have px' : x ∈ comb d a b :: kept ka a (kept kb b rest) := by
        cases ka <;> cases kb <;> simp [kept,px]
      have advance (w : Bool) := stepExact hd (hr w) (hs w a (by simp)) (hs w b (by simp))
      choose nb hb ha keep using advance
      have hnew (w : Bool) (z : Wire A) (hz : z ∈ comb d a b :: kept ka a (kept kb b rest)) :
          Available true (nb w) (restrictRows (f w) z) := by
        rcases List.mem_cons.mp hz with rfl | hold
        · rw [restrict_comb]
          exact ha w
        · exact keep w _ (hs w z (kept_old hold))
      obtain ⟨w,n,bs,hn,hg,hbound⟩ := ih px' nb hb hnew
      exact ⟨w,n,bs,hn,hg,by omega⟩


end PEqualNP.Outside.Binary139240

namespace PEqualNP.Outside.AigFour139240
abbrev W := BitVec 16
abbrev Ix := BitVec 5
def mux : List W → BitVec 4 → W
  | [],_ => 0
  | a::rest,i => if i=0 then a else mux rest (i-1)
def sel (w : List W) (i : Ix) : W :=
  let a := mux w (i.truncate 4)
  if i.getLsbD 4 then ~~~a else a
def push (w : List W) (a b : Ix) : List W := (sel w a &&& sel w b) :: w
def raw : List W := [0xaaaa,0xcccc,0xf0f0,0xff00,0]
def hit (t : W) (w : List W) : Bool := w.any fun v => v == t || ~~~v == t
def seven (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : Ix) := (push (push (push (push (push (push (push raw a0 b0) a1 b1) a2 b2) a3 b3) a4 b4) a5 b5) a6 b6)
open PEqualNP.Outside.Binary139240
abbrev R := Fin 16
def obs (v : W) : Wire R := fun r => v.getLsbD r.val
def tab (f : Wire R) : W :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn
theorem readTab (f : Wire R) (r : R) : (tab f).getLsbD r.val = f r := by
  simp only [tab,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [r.isLt]
theorem tabObs (v : W) : tab (obs v)=v :=
  BitVec.eq_of_getLsbD_eq (fun j hj => readTab _ ⟨j,hj⟩)
theorem tinv (f : Wire R) : tab (inv f) = ~~~(tab f) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [readTab (inv f) ⟨j,hj⟩,BitVec.getLsbD_not,readTab f ⟨j,hj⟩]
  simp [inv,hj]
theorem tand (a b : Wire R) : tab (combine false a b) = tab a &&& tab b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [readTab _ ⟨j,hj⟩,BitVec.getLsbD_and,readTab a ⟨j,hj⟩,readTab b ⟨j,hj⟩]
  rfl
theorem tor (a b : Wire R) : ~~~(tab (combine true a b)) = (~~~(tab a)) &&& (~~~(tab b)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_not,BitVec.getLsbD_and,hj,decide_true,Bool.true_and]
  rw [readTab _ ⟨j,hj⟩,readTab a ⟨j,hj⟩,readTab b ⟨j,hj⟩]
  cases h:a ⟨j,hj⟩ <;> cases h':b ⟨j,hj⟩ <;> simp [combine,h,h']
def Oriented (w : List W) (v : W) := v ∈ w ∨ ~~~v ∈ w
theorem revFull {w : List W} {v : W} (hv : Oriented w v) : Oriented w (~~~v) := by
  simpa [Oriented,or_comm] using hv
def eval : List (Ix × Ix) → List W
  | [] => raw
  | (a,b)::cs => push (eval cs) a b
theorem len (cs : List (Ix × Ix)) : (eval cs).length = 5 + cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => obtain ⟨a,b⟩ := c; simp [eval,push,ih]; omega
theorem zeroIn (cs : List (Ix × Ix)) : (0:W) ∈ eval cs := by
  induction cs with
  | nil => decide
  | cons c cs ih => obtain ⟨a,b⟩ := c; exact List.mem_cons_of_mem _ ih

theorem muxIndex (w : List W) (i : Fin 16) : mux w (BitVec.ofNat 4 i.val) = w.getD i.val 0 := by
  induction w generalizing i with
  | nil => simp [mux]
  | cons a w ih =>
    fin_cases i
    · rfl
    · exact ih 0
    · exact ih 1
    · exact ih 2
    · exact ih 3
    · exact ih 4
    · exact ih 5
    · exact ih 6
    · exact ih 7
    · exact ih 8
    · exact ih 9
    · exact ih 10
    · exact ih 11
    · exact ih 12
    · exact ih 13
    · exact ih 14

theorem selIndex (w : List W) (i : Fin 16) :
    sel w (BitVec.ofNat 5 i.val) = w.getD i.val 0 ∧
    sel w (BitVec.ofNat 5 (16+i.val)) = ~~~(w.getD i.val 0) := by
  fin_cases i
  · exact ⟨muxIndex w 0, congrArg (fun z : W => ~~~z) (muxIndex w 0)⟩
  · exact ⟨muxIndex w 1, congrArg (fun z : W => ~~~z) (muxIndex w 1)⟩
  · exact ⟨muxIndex w 2, congrArg (fun z : W => ~~~z) (muxIndex w 2)⟩
  · exact ⟨muxIndex w 3, congrArg (fun z : W => ~~~z) (muxIndex w 3)⟩
  · exact ⟨muxIndex w 4, congrArg (fun z : W => ~~~z) (muxIndex w 4)⟩
  · exact ⟨muxIndex w 5, congrArg (fun z : W => ~~~z) (muxIndex w 5)⟩
  · exact ⟨muxIndex w 6, congrArg (fun z : W => ~~~z) (muxIndex w 6)⟩
  · exact ⟨muxIndex w 7, congrArg (fun z : W => ~~~z) (muxIndex w 7)⟩
  · exact ⟨muxIndex w 8, congrArg (fun z : W => ~~~z) (muxIndex w 8)⟩
  · exact ⟨muxIndex w 9, congrArg (fun z : W => ~~~z) (muxIndex w 9)⟩
  · exact ⟨muxIndex w 10, congrArg (fun z : W => ~~~z) (muxIndex w 10)⟩
  · exact ⟨muxIndex w 11, congrArg (fun z : W => ~~~z) (muxIndex w 11)⟩
  · exact ⟨muxIndex w 12, congrArg (fun z : W => ~~~z) (muxIndex w 12)⟩
  · exact ⟨muxIndex w 13, congrArg (fun z : W => ~~~z) (muxIndex w 13)⟩
  · exact ⟨muxIndex w 14, congrArg (fun z : W => ~~~z) (muxIndex w 14)⟩
  · exact ⟨muxIndex w 15, congrArg (fun z : W => ~~~z) (muxIndex w 15)⟩
theorem chooseWire {v : W} {w : List W} (h : Oriented w v) (b : w.length ≤ 16) :
    ∃ i : Ix, sel w i = v := by
  rcases h with hv | hv
  · obtain ⟨i,hi⟩ := List.mem_iff_get.mp hv
    let j : Fin 16 := ⟨i.val,lt_of_lt_of_le i.isLt b⟩
    exact ⟨_,(selIndex w j).1.trans (by simpa [j,List.getD_eq_getElem _ _ i.isLt] using hi)⟩
  · obtain ⟨i,hi⟩ := List.mem_iff_get.mp hv
    let j : Fin 16 := ⟨i.val,lt_of_lt_of_le i.isLt b⟩
    refine ⟨_,(selIndex w j).2.trans ?_⟩
    have hi' : w.getD j.val 0 = ~~~v := by simpa [j,List.getD_eq_getElem _ _ i.isLt] using hi
    rw [hi']; simp

theorem fromAvail {bank : List (Wire R)} {cs : List (Ix × Ix)} {a : Wire R}
    (h : Available true bank a) (supply : ∀ v ∈ bank, Oriented (eval cs) (tab v)) :
    Oriented (eval cs) (tab a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨_,hm⟩
  · exact supply _ hm
  · cases b
    · have e : tab (fun _ : R => false) = (0:W) := by decide +kernel
      rw [e]; exact Or.inl (zeroIn cs)
    · have e : ~~~(tab (fun _ : R => true)) = (0:W) := by decide +kernel
      exact Or.inr (e.symm ▸ zeroIn cs)
  · have hh := revFull (supply _ hm)
    rwa [tinv,BitVec.not_not] at hh

def roots : List (Wire R) := raw.map obs
theorem toProgram {p : Nat} {bank : List (Wire R)} (h : Reach true roots p bank) (cap : p ≤ 7) :
    ∃ cs : List (Ix × Ix), cs.length=p ∧ ∀ v ∈ bank, Oriented (eval cs) (tab v) := by
  induction h using Reach.ind with
  | start =>
    refine ⟨[],rfl,?_⟩
    intro v hv
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
    rw [tabObs]
    exact Or.inl hz
  | @two p bank a b d prior ha hb ih =>
    obtain ⟨cs,ln,all⟩ := ih (by omega)
    have lx : (eval cs).length≤16 := by rw [len,ln]; omega
    have x := fromAvail ha all
    have y := fromAvail hb all
    have extend (i j : Ix) (z : W) (hz : Oriented (push (eval cs) i j) z)
        (eq : z=tab (combine d a b)) :
        ∃ cs' : List (Ix × Ix), cs'.length=p+1 ∧
          ∀ v ∈ combine d a b :: bank, Oriented (eval cs') (tab v) := by
      refine ⟨(i,j)::cs,by simp [ln],?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hm
      · exact eq ▸ hz
      · exact (all _ hm).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    cases d
    · obtain ⟨i,hi⟩ := chooseWire x lx
      obtain ⟨j,hj⟩ := chooseWire y lx
      apply extend i j _ _ rfl
      exact Or.inl (by simp [push,tand,hi,hj])
    · obtain ⟨i,hi⟩ := chooseWire (revFull x) lx
      obtain ⟨j,hj⟩ := chooseWire (revFull y) lx
      apply extend i j _ _ rfl
      exact Or.inr (by simp [push,tor,hi,hj])

theorem padMember {cs : List (Ix × Ix)} {v : W} (h : Oriented (eval cs) v) (n : Nat) :
    Oriented (eval (List.replicate n (0,0) ++ cs)) v := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    exact ih.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

def NoSeven := ∀ a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : Ix,
  hit 0x1c20 (seven a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6) = false ∧ hit 0x1e20 (seven a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6) = false

theorem fourNeg (no : NoSeven) (cs : List (Ix × Ix)) (hc : cs.length=7) :
    hit 0x1c20 (eval cs)=false ∧ hit 0x1e20 (eval cs)=false := by
  cases cs with
  | nil => simp at hc
  | cons c cs =>
    obtain ⟨a6,b6⟩ := c
    cases cs with
    | nil => simp at hc
    | cons c cs =>
      obtain ⟨a5,b5⟩ := c
      cases cs with
      | nil => simp at hc
      | cons c cs =>
        obtain ⟨a4,b4⟩ := c
        cases cs with
        | nil => simp at hc
        | cons c cs =>
          obtain ⟨a3,b3⟩ := c
          cases cs with
          | nil => simp at hc
          | cons c cs =>
            obtain ⟨a2,b2⟩ := c
            cases cs with
            | nil => simp at hc
            | cons c cs =>
              obtain ⟨a1,b1⟩ := c
              cases cs with
              | nil => simp at hc
              | cons c cs =>
                obtain ⟨a0,b0⟩ := c
                have he : cs=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hc; omega)
                subst cs
                exact no a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6

theorem depthEight (no : NoSeven) (t : W) (which : t=0x1c20 ∨ t=0x1e20)
    {n : Nat} {bs : List (Wire R)} (hr : Reach true roots n bs) (hitT : Available true bs (obs t)) : 8 ≤ n := by
  by_contra! few
  obtain ⟨cs,ln,supply⟩ := toProgram hr (by omega)
  have hv := fromAvail hitT supply
  rw [tabObs] at hv
  let padded := List.replicate (7-n) ((0,0) : Ix × Ix) ++ cs
  have hl : padded.length=7 := by simp [padded,ln]; omega
  have invalid := fourNeg no padded hl
  have member := padMember hv (7-n)
  have yes : hit t (eval padded)=true := by
    apply List.any_eq_true.mpr
    rcases member with h | h
    · exact ⟨_,h,by simp⟩
    · exact ⟨_,h,by simp⟩
  rcases which with rfl | rfl
  · exact Bool.noConfusion (invalid.1.symm.trans yes)
  · exact Bool.noConfusion (invalid.2.symm.trans yes)


set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem noSeven (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : Ix) : hit 0x1c20 (seven a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6) = false ∧ hit 0x1e20 (seven a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6) = false := by
  simp only [hit, seven, push, raw, List.any_cons, List.any_nil, Bool.or_false, sel, mux]
  bv_decide (config := { timeout := 100 })

end PEqualNP.Outside.AigFour139240
namespace PEqualNP.Outside.Binary139240
abbrev FourWord := BitVec 16
def ob4 (a : FourWord) : Wire (Fin 16) := fun r => a.getLsbD r.val
def fourRaw : List FourWord := [0xaaaa,0xcccc,0xf0f0,0xff00,0]
def fourRoots := fourRaw.map ob4

def TwoSaving : Prop :=
  ∀ (f : Bool → Fin 16 → Row) (x g : Wire Row),
    (∀ w q, x (f w q) = w) → (∀ w, ¬Constant (restrictRows (f w) g)) →
    ∀ {k ws}, Run true g k ws → x ∈ ws →
    (∀ w z, z ∈ ws → Available true fourRoots (restrictRows (f w) z)) →
    ∃ w n bs, Reach true fourRoots n bs ∧ Available true bs (restrictRows (f w) g) ∧ n+2 ≤ k

def SmallFloors : Prop := ∀ {n : Nat} {bs : List (Wire (Fin 16))} (w : Bool),
  Reach true fourRoots n bs → Available true bs (ob4 (if w then 0x1e20 else 0x1c20)) → 8 ≤ n

def fiveRaw : List Sig := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def sixAt (j : Fin 6) := instanceInputs.getD j.val zero
def fiveAt (j : Fin 5) := fiveRaw.getD j.val zero
def g5 : Sig := 0x11ec220011ec2200
def pin5 (r : Row) : Row := Fin.ofNat 64 (32+r.val%32)
def pin4 (b : Bool) (r : Fin 16) : Row := Fin.ofNat 64 (32+r.val%4+(if b then 4 else 0)+8*(r.val/4))
theorem sixIx {a : Sig} (h : a ∈ instanceInputs) : ∃ i : Fin 6, sixAt i=a := by
  rw [←instanceList] at h
  exact List.mem_ofFn.mp h
theorem fiveIx {a : Sig} (h : a ∈ fiveRaw) : ∃ i : Fin 5, fiveAt i=a := by
  have hh : List.ofFn fiveAt = fiveRaw := rfl
  rw [←hh] at h
  exact List.mem_ofFn.mp h

private theorem ncAt {A : Type} {f : Wire A} {a b : A} (h : f a=false) (h' : f b=true) : ¬Constant f := by
  rintro ⟨v,eq⟩
  exact Bool.noConfusion (h.symm.trans ((congrFun eq a).trans ((congrFun eq b).symm.trans h')))
theorem fiveMatches : restrictRows pin5 (observe graph) = observe g5 := by
  funext r
  exact (by decide +kernel : ∀ r, restrictRows pin5 (observe graph) r = observe g5 r) r
theorem fourMatches (b : Bool) : restrictRows (pin4 b) (observe g5) = ob4 (if b then 0x1e20 else 0x1c20) := by
  funext r
  exact (by decide +kernel : ∀ b r, restrictRows (pin4 b) (observe g5) r = ob4 (if b then 0x1e20 else 0x1c20) r) b r

theorem cov5 (j : Fin 6) : Available true (fiveRaw.map observe) (restrictRows pin5 (observe (sixAt j))) := by
  fin_cases j
  · have e : restrictRows pin5 (observe (sixAt 0)) = observe (fiveAt 0) := by
      funext r
      exact (by decide +kernel : ∀ r, restrictRows pin5 (observe (sixAt 0)) r = observe (fiveAt 0) r) r
    exact Or.inl (List.mem_map.mpr ⟨fiveAt 0,by decide +kernel,e.symm⟩)
  · have e : restrictRows pin5 (observe (sixAt 1)) = observe (fiveAt 1) := by
      funext r
      exact (by decide +kernel : ∀ r, restrictRows pin5 (observe (sixAt 1)) r = observe (fiveAt 1) r) r
    exact Or.inl (List.mem_map.mpr ⟨fiveAt 1,by decide +kernel,e.symm⟩)
  · have e : restrictRows pin5 (observe (sixAt 2)) = observe (fiveAt 2) := by
      funext r
      exact (by decide +kernel : ∀ r, restrictRows pin5 (observe (sixAt 2)) r = observe (fiveAt 2) r) r
    exact Or.inl (List.mem_map.mpr ⟨fiveAt 2,by decide +kernel,e.symm⟩)
  · have e : restrictRows pin5 (observe (sixAt 3)) = observe (fiveAt 3) := by
      funext r
      exact (by decide +kernel : ∀ r, restrictRows pin5 (observe (sixAt 3)) r = observe (fiveAt 3) r) r
    exact Or.inl (List.mem_map.mpr ⟨fiveAt 3,by decide +kernel,e.symm⟩)
  · have e : restrictRows pin5 (observe (sixAt 4)) = observe (fiveAt 4) := by
      funext r
      exact (by decide +kernel : ∀ r, restrictRows pin5 (observe (sixAt 4)) r = observe (fiveAt 4) r) r
    exact Or.inl (List.mem_map.mpr ⟨fiveAt 4,by decide +kernel,e.symm⟩)
  · exact Or.inr (Or.inl ⟨true,by funext r; exact (by decide +kernel : ∀ r, restrictRows pin5 (observe (sixAt 5)) r=true) r⟩)
theorem cov4 (b : Bool) (j : Fin 5) : Available true fourRoots (restrictRows (pin4 b) (observe (fiveAt j))) := by
  fin_cases j
  · have e : restrictRows (pin4 b) (observe (fiveAt 0)) = ob4 0xaaaa := by
      funext r
      exact (by decide +kernel : ∀ b r, restrictRows (pin4 b) (observe (fiveAt 0)) r = ob4 0xaaaa r) b r
    exact Or.inl (List.mem_map.mpr ⟨(0xaaaa : FourWord),by decide +kernel,e.symm⟩)
  · have e : restrictRows (pin4 b) (observe (fiveAt 1)) = ob4 0xcccc := by
      funext r
      exact (by decide +kernel : ∀ b r, restrictRows (pin4 b) (observe (fiveAt 1)) r = ob4 0xcccc r) b r
    exact Or.inl (List.mem_map.mpr ⟨(0xcccc : FourWord),by decide +kernel,e.symm⟩)
  · exact Or.inr (Or.inl ⟨b,by funext r; exact (by decide +kernel : ∀ b r, restrictRows (pin4 b) (observe (fiveAt 2)) r=b) b r⟩)
  · have e : restrictRows (pin4 b) (observe (fiveAt 3)) = ob4 0xf0f0 := by
      funext r
      exact (by decide +kernel : ∀ b r, restrictRows (pin4 b) (observe (fiveAt 3)) r = ob4 0xf0f0 r) b r
    exact Or.inl (List.mem_map.mpr ⟨(0xf0f0 : FourWord),by decide +kernel,e.symm⟩)
  · have e : restrictRows (pin4 b) (observe (fiveAt 4)) = ob4 0xff00 := by
      funext r
      exact (by decide +kernel : ∀ b r, restrictRows (pin4 b) (observe (fiveAt 4)) r = ob4 0xff00 r) b r
    exact Or.inl (List.mem_map.mpr ⟨(0xff00 : FourWord),by decide +kernel,e.symm⟩)

theorem fiveLower (two : TwoSaving) (small : SmallFloors)
    (p : Nat) (bank : List (Wire Row)) (hr : Reach true (fiveRaw.map observe) p bank)
    (hit : Available true bank (observe g5)) : 10 ≤ p := by
  classical
  obtain ⟨k,S,cost,live,sub⟩ := reach_live (T:=g5) (by unfold proper; decide +kernel)
    (by decide +kernel) (by decide +kernel) hr hit
  have mid : fiveAt 2 ∈ S := by
    apply raw_required live fiveRaw (fiveAt 2) sub 17 21 (by decide +kernel)
    intro v hv hn
    obtain ⟨j,rfl⟩ := fiveIx hv
    exact (by decide +kernel : ∀ j : Fin 5, fiveAt j ≠ fiveAt 2 → bit 17 (fiveAt j) = bit 21 (fiveAt j)) j hn
  have moves := list_run live S.toList S.nodup_toList (by simp)
  have pivot : observe (fiveAt 2) ∈ S.toList.map observe := List.mem_map.mpr ⟨_,Finset.mem_toList.mpr mid,rfl⟩
  have nc (b : Bool) : ¬Constant (restrictRows (pin4 b) (observe g5)) := by
    apply ncAt (a:=0) (b:=5)
    · exact (by decide +kernel : ∀ b, restrictRows (pin4 b) (observe g5) 0=false) b
    · exact (by decide +kernel : ∀ b, restrictRows (pin4 b) (observe g5) 5=true) b
  have covered (b : Bool) (z : Wire Row) (hz : z ∈ S.toList.map observe) :
      Available true fourRoots (restrictRows (pin4 b) z) := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    obtain ⟨j,rfl⟩ := fiveIx (sub v (Finset.mem_toList.mp hv))
    exact cov4 b j
  obtain ⟨b,n,bs,built,goal,bound⟩ := two pin4 (observe (fiveAt 2)) (observe g5)
    (by decide +kernel) nc moves pivot covered
  rw [fourMatches b] at goal
  have := small b built goal
  omega

theorem const_mass {A : Type} {v : Wire A} {ws : List (Wire A)} (hc : Constant v) (hm : v ∈ ws) :
    1 ≤ mass ws := by
  classical
  induction ws with
  | nil => simp at hm
  | cons a ws ih =>
    rw [mass_cons]
    rcases List.mem_cons.mp hm with rfl | h
    · have : cost v=1 := if_pos hc
      omega
    · have := ih h
      omega

theorem compactRefutation (two : TwoSaving) (small : SmallFloors) :
    ¬ PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (1291444580518767104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  rintro ⟨C,fan,cap,computes⟩
  have invCount := PEqualNP.Outside.NotFloor139240 C fan computes
  obtain ⟨k,hk,live⟩ := physicalSigned C fan computes
  have run := list_run live instanceInputs (by decide +kernel) rfl
  have nc : ¬Constant (restrictRows pin5 (observe graph)) := by
    rw [fiveMatches]
    exact ncAt (a:=0) (b:=9) (by decide +kernel) (by decide +kernel)
  have cover : supply true (fiveRaw.map observe) ((instanceInputs.map observe).map (restrictRows pin5)) := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    obtain ⟨j,rfl⟩ := sixIx hu
    exact cov5 j
  have lo := projected_bound pin5 run nc (p:=0) (roots:=fiveRaw.map observe) Reach.start cover
    (L:=10) (by rw [fiveMatches]; exact fiveLower two small)
  have hc : Constant (restrictRows pin5 (observe (sixAt 5))) :=
    ⟨true,by funext r; exact (by decide +kernel : ∀ r, restrictRows pin5 (observe (sixAt 5)) r = true) r⟩
  have hm := const_mass hc
    (ws:=(instanceInputs.map observe).map (restrictRows pin5))
    (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,by decide +kernel,rfl⟩,rfl⟩)
  have split := count_split C
  omega


theorem signedSavings : TwoSaving := by
  intro f x g proj nc k ws run pivot hs
  obtain ⟨b,n,bs,built,hit,pr⟩ := twoPin f x g proj nc (fun _ => fourRoots) run pivot
    (p:=0) (fun _ => fourRoots) (fun _ => Reach.start) hs
  exact ⟨b,n,bs,built,hit,by omega⟩

theorem exactSmall : SmallFloors := by
  intro n bs w hr hv
  apply PEqualNP.Outside.AigFour139240.depthEight PEqualNP.Outside.AigFour139240.noSeven
    (if w then 0x1e20 else 0x1c20) (by cases w <;> simp)
  · exact hr
  · exact hv

theorem fullNegative : ¬ PEqualNP.MetaComplexity.HasCircuitSize 6
  (fun x : Fin 6 → Bool => (1291444580518767104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  compactRefutation signedSavings exactSmall

end PEqualNP.Outside.Binary139240


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem PEqualNP.Outside.control13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1291444580518767104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  let C : Circuit :=
    ⟨[⟨.and, [3, 0]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [5, 3]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [9, 1]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [11, 0]⟩, ⟨.and, [13, 4]⟩, ⟨.or, [14, 1]⟩, ⟨.not, [15]⟩, ⟨.or, [16, 12]⟩, ⟨.and, [17, 7]⟩], 18⟩
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Or.inl rfl, by decide⟩
    · exact ⟨Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨Or.inl rfl, by decide⟩
    · exact ⟨Or.inl rfl, by decide⟩
    · exact ⟨Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨Or.inr (Or.inr rfl), by decide⟩
    · exact ⟨Or.inl rfl, by decide⟩
    · exact ⟨Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨Or.inl rfl, by decide⟩
    · exact ⟨Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨Or.inr (Or.inr rfl), by decide⟩
    · exact ⟨Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨Or.inl rfl, by decide⟩
  · exact (by decide +kernel : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (1291444580518767104 : ℕ).testBit (tableIndex x))


theorem PEqualNP.Outside.exactSize139240 (k : Nat) :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (1291444580518767104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) k ↔ 13 ≤ k := by
  constructor
  · rintro ⟨C,fan,cap,rep⟩
    by_contra! lt
    exact PEqualNP.Outside.Binary139240.fullNegative ⟨C,fan,by omega,rep⟩
  · intro hk
    obtain ⟨C,fan,cap,rep⟩ := PEqualNP.Outside.control13
    exact ⟨C,fan,by omega,rep⟩
