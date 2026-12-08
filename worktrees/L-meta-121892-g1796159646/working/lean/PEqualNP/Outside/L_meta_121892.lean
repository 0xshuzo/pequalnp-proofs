import PEqualNP.Defs

-- The two-mode live-state and cofactor checker follows L_meta_1674 and L_meta_670.
-- The graph, restrictions and all search certificates below are for L_meta_121892.

-- Shared forest and cofactor certificates from L_meta_1674 and PR 11111 for L_meta_1677.
-- The original credit line is retained below. The two root certificates here cover the unpinned graph.

-- The checker and the bound certificates are adapted from PEqualNP/Outside/L_meta_1667.lean (Apache-2.0).
-- Two modes: u=false are monotone runs (AND, OR); u=true are runs up to complement, where negation is free.
namespace PEqualNP.Outside.L_meta_121892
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

def inputs : List Sig := [(bitLimbs [0xaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa]),(bitLimbs [0xcccccccc,0xcccccccccccccccccccc,0xcccccccccccccccccccc,0xcccccccccccccccccccc,0xcccccccccccccccccccc,0xcccccccccccccccccccc,0xcccccccccccccccccccc]),(bitLimbs [0xf0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0]),(bitLimbs [0xff00ff00,0xff00ff00ff00ff00ff00,0xff00ff00ff00ff00ff00,0xff00ff00ff00ff00ff00,0xff00ff00ff00ff00ff00,0xff00ff00ff00ff00ff00,0xff00ff00ff00ff00ff00]),(bitLimbs [0xffff0000,0xffff0000ffff0000ffff,0xffff0000ffff0000,0xffff0000ffff0000ffff,0xffff0000ffff0000,0xffff0000ffff0000ffff,0xffff0000ffff0000]),(bitLimbs [0xffffffff,0xffffffff0000,0xffffffff00000000,0xffffffff00000000ffff,0xffff00000000ffffffff,0xffffffff0000,0xffffffff00000000]),(bitLimbs [0xffffffff,0xffffffff000000000000,0xffffffffffffffff,65535,0xffffffffffff00000000,0xffffffffffff,0xffff0000000000000000]),(bitLimbs [0xffffffff,0xffffffffffffffffffff,0xffff0000000000000000,65535,0xffffffffffffffffffff,0xffffffff000000000000,0]),(bitLimbs [0xffffffff,0xffffffffffffffffffff,0xffffffffffffffffffff,0xffffffffffffffff0000,0,0,0])]
def graph : Sig := (bitLimbs [0xffffffff,0xfffffffeffffffffffff,0xfefefffffffeffffffee,0xfffefffeeeeeee00ffff,0xfffffffffffeffffffff,0xfffffefefffffffeffff,0xffeefffefffeeeeeee00])
def sample (r : Row) (j : Fin 9) := bit r (inputs.getD j.val zero)
def edge (x : Fin 9 → Bool) : Bool :=
  (x 0 && x 3) || (x 1 && x 3) || (x 0 && x 4) || (x 1 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 2 && x 5) || (x 3 && x 5) || (x 0 && x 6) || (x 1 && x 6) || (x 3 && x 6) || (x 4 && x 6) || (x 0 && x 7) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 5 && x 7)
theorem edge_table : ∀ r : Row, bit r graph = edge (sample r) := by decide +kernel
theorem graph_proper : proper graph := by unfold proper; decide +kernel
theorem input_list : List.ofFn (fun j : Fin 9 => inputs.getD j.val zero) = inputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = inputs.map (bit r) := by
  rw [←input_list]
  rw [List.map_ofFn]
  rfl

theorem table_eval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates inputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]
  rfl

def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) :
    bit r (rename f a) = bit (f r) a := bit_table _ _
theorem observe_rename (f : Row → Row) (a : Sig) :
    observe (rename f a) = restrictRows f (observe a) := by funext r; exact bit_rename f a r
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) :
    rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext
  intro r
  simp only [bit_rename,bit_bin]

theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) :
    Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩ := onto ⟨j,hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [bit_rename,bit_rename,hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (bit_rename f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz,fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)),fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simpa using Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm
      obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hm
      exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih

theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩

def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
theorem reach_up {R u} {roots : List (Wire R)} {p bank} (h : Reach false roots p bank) : Reach u roots p bank := by
  have up {bank : List (Wire R)} {a} (h : Available false bank a) : Available u bank a :=
    h.imp id (Or.imp id (fun h => Bool.noConfusion h.1))
  induction h using Reach.ind with
  | start => exact Reach.start
  | two op h ha hb ih => exact Reach.two op ih (up ha) (up hb)
theorem lower_down {u roots T L} (h : Lower true roots T L) : Lower u roots T L := by
  cases u
  · exact fun p bank hr ha => h p bank (reach_up hr) (ha.imp id (Or.imp id (fun h => Bool.noConfusion h.1)))
  · exact h

def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S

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

theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv

theorem mass_append {R} (a b : List (Wire R)) : mass (a++b) = mass a + mass b := by
  simp [mass]
theorem mass_constants {R} (xs : List (Wire R)) (hc : ∀ x ∈ xs, Constant x) :
    mass xs = xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have ha := hc a (by simp)
    simp only [mass_cons,List.length_cons,cost,if_pos ha,ih (fun x hx => hc x (by simp [hx]))]
    omega

theorem lower_slice {u} {roots other : List Sig} {T G : Sig} (pT : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true) (pG : proper G)
    (r : Row → Row) (eq : rename r T = G)
    (covered : ∀ a ∈ roots, Available u (other.map observe) (observe (rename r a)))
    (singles : Finset Sig) (necessary : ∀ a ∈ singles, Essential T roots a)
    (constant : ∀ a ∈ singles, Constant (observe (rename r a)))
    (L : Nat) (prior : Lower u other G L) : Lower u roots T (L + singles.card) := by
  classical
  intro p bank hh ha
  obtain ⟨k,S,hk,run,sub⟩ := reach_live pT nT nR hh ha
  have subS : singles ⊆ S := by
    intro a hs
    obtain ⟨i,j,hd,hiso⟩ := necessary a hs
    exact raw_required run roots a sub i j hd hiso
  let front := singles.toList ++ (S \ singles).toList
  have nd : front.Nodup := by
    simp only [front,List.nodup_append]
    refine ⟨Finset.nodup_toList _,Finset.nodup_toList _,?_⟩
    intro a ha b hb he
    subst b
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  have fe : front.toFinset=S := by ext a; simp [front,Finset.union_sdiff_of_subset subS]
  have run' := list_run run front nd fe
  have gc : restrictRows r (observe T) = observe G := (observe_rename _ _).symm.trans (congrArg observe eq)
  have supp : supply u (other.map observe) ((front.map observe).map (restrictRows r)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
    rw [←observe_rename]
    exact covered a (sub _ (fe ▸ List.mem_toFinset.mpr hmem))
  have bound := projected_bound r run' (gc ▸ observe_proper pG) Reach.start supp
    (L:=L) (gc ▸ prior)
  have massLo : singles.card ≤ mass ((front.map observe).map (restrictRows r)) := by
    simp only [front,List.map_append,mass_append]
    let xs := (singles.toList.map observe).map (restrictRows r)
    have only : ∀ v ∈ xs, Constant v := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
      rw [←observe_rename]
      exact constant _ (Finset.mem_toList.mp hmem)
    have sz := mass_constants xs only
    simp only [xs,List.length_map,Finset.length_toList] at sz
    change singles.card ≤ mass xs + _
    rw [sz]
    omega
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

def Sep (T : Sig) (width : Nat) (pos negRow : Fin width → Row)
    (asig : Sig → BitVec width × BitVec width) : Prop :=
  (∀ i, bit (pos i) T = true ∧ bit (negRow i) T = false) ∧
  ∀ w i, (asig w).1.getLsbD i.val = bit (pos i) w ∧
    (asig w).2.getLsbD i.val = bit (negRow i) w

def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2

def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws

theorem covered_bit {n : Nat} {oriented : Bool} {sig : Sig → BitVec n × BitVec n} {ws : List Sig} {i : Fin n} :
    (covered oriented sig ws).getLsbD i.val = true ↔
    ∃ a ∈ ws, (column oriented (sig a)).getLsbD i.val = true := by
  induction ws with
  | nil => simp [covered]
  | cons a ws ih =>
    simp only [covered,BitVec.getLsbD_or,Bool.or_eq_true,ih,List.mem_cons,exists_eq_or_imp]

theorem cover_sound {u T k S} (h : Live u T k S) {ws : List Sig} (he : ws.toFinset=S)
    {width : Nat} {r s : Fin width → Row} {sig} (correct : Sep T width r s sig)
    (oriented : Bool) (zeroNot : oriented=true → u=false) :
    covered oriented sig ws = BitVec.allOnes width := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin width := ⟨j,hj⟩
  have yes := (correct.1 i).1
  have no := (correct.1 i).2
  rw [BitVec.getLsbD_allOnes]; simp only [hj,decide_true]
  apply (covered_bit (i:=i)).mpr
  cases oriented with
  | false =>
    obtain ⟨a,ha,hd⟩ := live_row_difference h (show bit (r i) T ≠ bit (s i) T by simp [yes,no])
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,Bool.false_eq_true,ite_false,BitVec.getLsbD_xor,(correct.2 a i).1,(correct.2 a i).2]
    cases hx : bit (r i) a <;> cases hy : bit (s i) a <;> simp_all
  | true =>
    obtain ⟨a,ha,hp,hn⟩ := mono_row_difference h (zeroNot rfl) yes no
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,ite_true,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,decide_true,
      Bool.true_and,(correct.2 a i).1,(correct.2 a i).2,hp,hn,Bool.not_false,Bool.and_self]

theorem cover_required {u T ws k} (h : Live u T k (List.toFinset ws)) {n : Nat} {r s : Fin n → Row} {sig}
    (correct : Sep T n r s sig) :
    covered (!u) sig ws = BitVec.allOnes n := by
  apply cover_sound h rfl correct
  simp

def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p

def masked (d a : Sig) := a &&& d
def availableB (u : Bool) (d : Sig) (pool : List Sig) (a : Sig) :=
  let m := masked d a
  m == zero || m == d || (pool.map (masked d)).any (fun v => v==m) ||
    (u && (let c := masked d (neg a); (pool.map (masked d)).any (fun v => v==c)))

theorem masked_eq {f : Row → Row} {d a b : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = masked d b) :
    restrictRows f (observe a) = restrictRows f (observe b) := by
  funext r
  have h := congrArg (bit (f r)) eq
  change bit (f r) a = bit (f r) b
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using h

theorem masked_zero {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = zero) : restrictRows f (observe a) = fun _ => false := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = false
  rw [bit_zero] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

theorem masked_one {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = d) : restrictRows f (observe a) = fun _ => true := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = true
  rw [dom r] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

def poolSupply (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (pool : List Sig) :=
  ∀ a ∈ pool, Available u bank (restrictRows f (observe a))

theorem availableB_sound {u} {f : Row → Row} {d a : Sig} {bank pool}
    (dom : ∀ r, bit (f r) d = true) (supplyB : poolSupply u f bank pool)
    (check : availableB u d pool a = true) : Available u bank (restrictRows f (observe a)) := by
  simp only [availableB,List.any_map,Function.comp_def,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at check
  rcases check with ((hz | ho) | ⟨v,hv,he⟩) | ⟨hu,v,hv,he⟩
  · exact Or.inr (Or.inl ⟨false,masked_zero dom hz⟩)
  · exact Or.inr (Or.inl ⟨true,masked_one dom ho⟩)
  · exact masked_eq dom he ▸ supplyB v hv
  · have h := avail_inv hu (masked_eq dom he ▸ supplyB v hv)
    rw [obs_neg] at h
    have e : inv (restrictRows f (inv (observe a))) = restrictRows f (observe a) := by
      funext r
      simp [inv,restrictRows]
    rwa [e] at h

abbrev Choice := Nat × Sig × Sig
def choiceVal (c : Choice) := bin c.1 c.2.1 c.2.2
def allowedB (u : Bool) (d : Nat) := decide (d<2) || (u && decide (d<4))
theorem allowedB_ok {u d} (h : allowedB u d=true) : allowed u d := by
  simpa [allowedB,allowed] using h
def choiceOK (u : Bool) (d : Sig) (pool : List Sig) (c : Choice) :=
  allowedB u c.1 && (availableB u d pool c.2.1 && availableB u d pool c.2.2)

theorem pay_choice {u} {f : Row → Row} {d : Sig} {roots bank pool q}
    (dom : ∀ r, bit (f r) d = true) (hp : Reach u roots q bank) (hs : poolSupply u f bank pool)
    (c : Choice) (valid : choiceOK u d pool c = true) :
    ∃ next, Reach u roots (q+1) next ∧ poolSupply u f next (choiceVal c :: pool) := by
  simp only [choiceOK,Bool.and_eq_true] at valid
  obtain ⟨op,x,y,e,hx,hy,_,_⟩ := comb_prime (allowedB_ok valid.1) (availableB_sound dom hs valid.2.1)
    (availableB_sound dom hs valid.2.2)
  refine ⟨_,Reach.two op hp hx hy,?_⟩
  intro a hm
  rcases List.mem_cons.mp hm with rfl | hm
  · rw [choiceVal,obs_bin,restrict_comb,e]
    exact Or.inl (by simp)
  · exact available_cons _ (hs _ hm)

def makePool (u : Bool) (d : Sig) (pool : List Sig) : List Choice → Option (List Sig)
  | [] => some pool
  | c::cs => if choiceOK u d pool c then makePool u d (choiceVal c::pool) cs else none

theorem makePool_sound {u} {d : Sig} {f : Row → Row} (dom : ∀ r, bit (f r) d = true)
    {roots bank q pool} (hp : Reach u roots q bank) (hs : poolSupply u f bank pool)
    (cs : List Choice) {result} (ok : makePool u d pool cs = some result) :
    ∃ next, Reach u roots (q+cs.length) next ∧ poolSupply u f next result := by
  induction cs generalizing bank q pool with
  | nil => cases ok; exact ⟨_,hp,hs⟩
  | cons c cs ih =>
    simp only [makePool] at ok
    split at ok
    next h =>
      obtain ⟨next,hr,sh⟩ := pay_choice dom hp hs c h
      obtain ⟨out,hr',sh'⟩ := ih hr sh ok
      exact ⟨out,by simpa [Nat.add_assoc,Nat.add_comm 1] using hr',sh'⟩
    next => contradiction

def isMaskedConstant (d a : Sig) := masked d a == zero || masked d a == d
theorem count_constants {d : Sig} {f : Row → Row} (dom : ∀ r, bit (f r) d = true)
    (ws : List Sig) : ws.countP (isMaskedConstant d) ≤ mass ((ws.map observe).map (restrictRows f)) := by
  classical
  induction ws with
  | nil => simp [mass]
  | cons a ws ih =>
    simp only [List.countP_cons,List.map_cons,mass_cons]
    cases h : isMaskedConstant d a
    · simpa using (Nat.le_add_left _ _ |> ih.trans)
    · have hc : Constant (restrictRows f (observe a)) := by
        have hh : masked d a = zero ∨ masked d a = d := by simpa only [isMaskedConstant,Bool.or_eq_true,beq_iff_eq] using h
        rcases hh with hz | ho
        · exact ⟨false,masked_zero dom hz⟩
        · exact ⟨true,masked_one dom ho⟩
      simpa [cost,hc,Nat.add_comm] using Nat.succ_le_succ ih

def poolCut (u : Bool) (d : Sig) (L k p : Nat) (pool ws : List Sig) :=
  decide (k+p < L+ws.countP (isMaskedConstant d)) && ws.all (availableB u d pool)

theorem poolCut_sound {u raw T d L} (slice : Slice u raw T d L) (cs : List Choice)
    {pool ws cap} (built : makePool u d raw cs = some pool)
    (nd : ws.Nodup) (cut : poolCut u d L cap cs.length pool ws = true) :
    Impossible u T cap ws.toFinset := by
  intro k hk h
  obtain ⟨f,roots,dom,base,nc,lo⟩ := slice
  obtain ⟨bank,hr,hs⟩ := makePool_sound dom (Reach.start (roots:=roots.map observe)) base cs built
  simp only [poolCut,Bool.and_eq_true,decide_eq_true_eq] at cut
  obtain ⟨ineq,all⟩ := cut
  have coveredS : supply u bank ((ws.map observe).map (restrictRows f)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    exact availableB_sound dom hs (List.all_eq_true.mp all a ha)
  have b := projected_bound f (list_run h ws nd rfl) nc hr coveredS lo
  have massLo := count_constants dom ws
  have hu := ineq
  simp only [Nat.zero_add] at b
  omega



abbrev Move := Sig × Sig × Row
def shifted (d r : Row) : Row :=
  if h : r.val < 512-d.val then ⟨d.val+r.val,by omega⟩ else ⟨r.val-(512-d.val),by omega⟩
def backwards (d : Row) : Row := Fin.ofNat 512 (512-d.val)
def rowMove (m : Move) (r : Row) : Row :=
  if bit r m.1 then shifted m.2.2 r else if bit r m.2.1 then shifted (backwards m.2.2) r else r
def mux (m a b : Sig) := (m &&& a) ||| (~~~m &&& b)
def wordMove (m : Move) (a : Sig) :=
  mux m.1 (a.rotateRight m.2.2.val) (mux m.2.1 (a.rotateRight (backwards m.2.2).val) a)

theorem bit_shift (d r : Row) (a : Sig) : bit r (a.rotateRight d.val) = bit (shifted d r) a := by
  unfold bit
  rw [BitVec.getLsbD_rotateRight_of_lt d.isLt]
  by_cases h : r.val < 512-d.val <;> simp [shifted,h,r.isLt]

theorem bool_mux (p x y : Bool) : (p && x || !p && y) = (if p then x else y) := by cases p <;> simp

theorem bit_mux (r : Row) (m a b : Sig) :
    bit r (mux m a b) = if bit r m then bit r a else bit r b := by
  simp only [bit,mux,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,r.isLt,
    decide_true,Bool.true_and]
  exact bool_mux _ _ _

theorem bit_move (r : Row) (m : Move) (a : Sig) : bit r (wordMove m a) = bit (rowMove m r) a := by
  simp only [wordMove,bit_mux,bit_shift,rowMove]
  cases bit r m.1 <;> cases bit r m.2.1 <;> rfl

def movedRow (ms : List Move) (r : Row) := ms.foldl (fun j m => rowMove m j) r
def movedWord (ms : List Move) (a : Sig) := ms.foldr wordMove a
theorem bit_moved (ms : List Move) (a : Sig) (r : Row) :
    bit r (movedWord ms a) = bit (movedRow ms r) a := by
  induction ms generalizing r with
  | nil => rfl
  | cons m ms ih => exact (bit_move r m _).trans (ih _)
theorem moved_eq_rename (ms : List Move) (a : Sig) : movedWord ms a = rename (movedRow ms) a := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact (bit_moved ms a ⟨j,hj⟩).trans (bit_rename _ _ ⟨j,hj⟩).symm

def freeWord (roots : List Sig) (w : Sig) := w==zero || w==one || roots.contains w
theorem freeWord_ok {u roots w} (ok : freeWord roots w = true) :
    Available u (roots.map observe) (observe w) := by
  simp only [freeWord,Bool.or_eq_true,beq_iff_eq,List.contains_eq_mem,decide_eq_true_eq] at ok
  rcases ok with (rfl | rfl) | hm
  · exact Or.inr (Or.inl ⟨false,funext bit_zero⟩)
  · exact Or.inr (Or.inl ⟨true,funext bit_one⟩)
  · exact Or.inl (List.mem_map_of_mem hm)

def checkMap (ms : List Move) (raw : List Sig) (T : Sig) (base : List Sig) (G : Sig) :=
  movedWord ms T == G && raw.all (fun a => freeWord base (movedWord ms a))

theorem map_correct {u ms raw T base G} (ok : checkMap ms raw T base G = true) :
    rename (movedRow ms) T = G ∧
    ∀ a ∈ raw, Available u (base.map observe) (observe (rename (movedRow ms) a)) := by
  simp only [checkMap,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,moved_eq_rename] at ok
  exact ⟨ok.1,fun a ha => freeWord_ok (ok.2 a ha)⟩

theorem lower_map {u ms raw T base G L} (ok : checkMap ms raw T base G = true)
    (pT : proper T) (nT : plainWord T=true) (nR : raw.all plainWord=true) (pG : proper G)
    (hL : Lower u base G L) : Lower u raw T L := by
  obtain ⟨eq,supp⟩ := map_correct ok
  simpa using lower_slice pT nT nR pG (movedRow ms) eq supp ∅ (by simp) (by simp) L hL

theorem slice_correct {u ms raw T base G L d} (ok : checkMap ms raw T base G = true)
    (all : movedWord ms d = one) (properG : proper G) (hL : Lower u base G L) :
    Slice u raw T d L := by
  obtain ⟨eq,supp⟩ := map_correct ok
  have obs : restrictRows (movedRow ms) (observe T) = observe G :=
    (observe_rename _ _).symm.trans (congrArg observe eq)
  refine ⟨movedRow ms,base,?_,?_,?_,?_⟩
  · intro r
    rw [←bit_moved,all,bit_one]
  · intro a ha
    rw [←observe_rename]
    exact supp a ha
  · rw [obs]
    exact observe_proper properG
  · rw [obs]
    exact hL

def witnessB (T : Sig) (roots : List Sig) (a : Sig) (rs : Row × Row) :=
  (bit rs.1 T != bit rs.2 T) &&
  roots.all (fun w => w == a || bit rs.1 w == bit rs.2 w)
theorem witnessB_sound {T roots a rs} (ok : witnessB T roots a rs = true) : Essential T roots a := by
  simp only [witnessB,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  exact ⟨rs.1,rs.2,ok.1,fun w hw hne => (ok.2 w hw).resolve_left hne⟩

def checkEssential (T : Sig) (raw : List Sig) (xs : List (Sig × Row × Row)) :=
  plainWord T && raw.all plainWord && xs.all (fun a => witnessB T raw a.1 a.2)
theorem essential_ok {T raw xs} (ok : checkEssential T raw xs = true) :
    ∀ a ∈ (xs.map Prod.fst).toFinset, Essential T raw a := by
  simp only [checkEssential,Bool.and_eq_true] at ok
  intro a ha
  obtain ⟨⟨a,r,s⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  exact witnessB_sound (List.all_eq_true.mp ok.2 _ hm)

theorem essential_plain {T raw xs} (ok : checkEssential T raw xs = true) :
    plainWord T=true ∧ raw.all plainWord=true := by
  simp only [checkEssential,Bool.and_eq_true] at ok
  exact ok.1
theorem lower_count {u raw T} (properT : proper T) (xs : List (Sig × Row × Row))
    (ok : checkEssential T raw xs = true) :
    Lower u raw T ((xs.map Prod.fst).toFinset.card-1) := by
  intro p bank hr hit
  obtain ⟨k,S,hk,run,sub⟩ := reach_live properT (essential_plain ok).1 (essential_plain ok).2 hr hit
  have le : (xs.map Prod.fst).toFinset.card ≤ S.card := by
    apply Finset.card_le_card
    intro a ha
    obtain ⟨r,s,hd,iso⟩ := essential_ok ok a ha
    exact raw_required run raw a sub r s hd iso
  have bound := live_size run
  omega

def checkLift (ms : List Move) (T : Sig) (raw : List Sig) (base : List Sig) (G : Sig)
    (xs : List (Sig × Row × Row)) :=
  checkMap ms raw T base G && checkEssential T raw xs &&
    xs.all (fun a => movedWord ms a.1 == zero || movedWord ms a.1 == one)

theorem lift_ok {u ms T raw base G xs L} (ok : checkLift ms T raw base G xs = true)
    (properT : proper T) (properG : proper G) (low : Lower u base G L) :
    Lower u raw T (L+(xs.map Prod.fst).toFinset.card) := by
  simp only [checkLift,Bool.and_eq_true] at ok
  obtain ⟨eq,supp⟩ := map_correct ok.1.1
  apply lower_slice properT (essential_plain ok.1.2).1 (essential_plain ok.1.2).2 properG _ eq supp _ (essential_ok ok.1.2) _ L low
  intro a ha
  obtain ⟨⟨v,r,s⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  have hh := List.all_eq_true.mp ok.2 _ hm
  simp only [Bool.or_eq_true,beq_iff_eq,moved_eq_rename] at hh
  rcases hh with h | h
  · rw [h]
    exact ⟨false,funext bit_zero⟩
  · rw [h]
    exact ⟨true,funext bit_one⟩



def selected (m : Nat) : List (Nat × Sig) :=
  (List.range 9).filterMap fun i => if m.testBit i then some (i,inputs.getD i zero) else none
def vars (m : Nat) := (selected m).map Prod.snd
def typeWord (t : Nat) : Sig := bin (t/81) (inputs.getD (t/9 % 9) zero) (inputs.getD (t % 9) zero)
def varsX (m : Nat) : List Sig := if m<512 then vars m else vars m ++ [typeWord (m/512-1)]
def vertex (m j : Nat) := if m.testBit j then inputs.getD j zero else zero
def graphGoal (m : Nat) : Sig :=
  let x := vertex m
  (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) ||| (x 2 &&& x 5) ||| (x 3 &&& x 5) ||| (x 0 &&& x 6) ||| (x 1 &&& x 6) ||| (x 3 &&& x 6) ||| (x 4 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 7) ||| (x 2 &&& x 7) ||| (x 4 &&& x 7) ||| (x 5 &&& x 7)
def cube0 : Nat → Nat
  | 0 => 0xff
  | 1 => 0x55
  | 2 => 0x33
  | 3 => 0x11
  | 4 => 0xf
  | 5 => 0x5
  | 6 => 0x3
  | _ => 0x1
def cube3 : Nat → Nat
  | 0 => 0x101010101010101
  | 1 => 0x1000100010001
  | 2 => 0x10100000101
  | 3 => 0x100000001
  | 4 => 0x1010101
  | 5 => 0x10001
  | 6 => 0x101
  | _ => 0x1
def cube6 : Nat → Nat
  | 0 => (natLimbs [0x1000000000000,0x10000000000000001,65536,4294967296,0x1000000000000,0x10000000000000001])
  | 1 => (natLimbs [0x10000000000000000,65536,0,0x1000000000000,1])
  | 2 => (natLimbs [1,65536,0,0,0x10000000000000001])
  | 3 => (natLimbs [65536,0,0,1])
  | 4 => (natLimbs [4294967296,0x1000000000000,0x10000000000000001])
  | 5 => (natLimbs [0x1000000000000,1])
  | 6 => 0x10000000000000001
  | _ => 0x1
def subcube (z o : Nat) : Sig :=
  let fixed := z ||| o
  if z &&& o != 0 then zero else
    BitVec.ofNat 512 ((cube0 (fixed &&& 7)*cube3 ((fixed >>> 3) &&& 7)*cube6 ((fixed >>> 6) &&& 7)) <<< o)
def fixRows (z o : Nat) : List Move :=
  (List.range 9).filterMap fun j =>
    let x := inputs.getD j zero
    let step := Fin.ofNat 512 (1 <<< j)
    if z.testBit j then some (zero,x,step)
    else if o.testBit j then some (~~~x,zero,step) else none
def swapRows (v : Nat) : Move :=
  let i := v &&& 15
  let j := v >>> 4
  let a := inputs.getD i zero
  let b := inputs.getD j zero
  let d := (1 <<< j)-(1 <<< i)
  (a &&& ~~~b,b &&& ~~~a,Fin.ofNat 512 d)

def supportPairs (t : Nat) (mask : Nat) : List (Sig × Row × Row) :=
  (selected mask).map fun (i,a) =>
    let r := if t/81==2 && i==t/9 % 9 then 1 <<< (t % 9) else if t/81==2 && i==t % 9 then 1 <<< (t/9 % 9) else 0
    (a,Fin.ofNat 512 r,Fin.ofNat 512 (r ||| (1 <<< i)))

def graphPairs (m hints : Nat) : List (Sig × Row × Row) :=
  (selected m).map fun (i,a) =>
    let r := 1 <<< ((hints >>> (4*i)) &&& 15)
    (a,Fin.ofNat 512 r,Fin.ofNat 512 (r ||| (1 <<< i)))

def properB (T : Sig) := T != zero && T != one
theorem proper_of (T : Sig) (h : properB T = true) : proper T := by
  simpa only [properB,proper,Bool.and_eq_true,bne_iff_ne] using h
abbrev ColumnInfo := Nat × Nat × Nat × Nat × Nat
def colFree (m z o : Nat) := m ^^^ (m &&& (z ||| o))
def chartGoal (m : Nat) : Sig := graphGoal m
def rawMask (m : Nat) (c : ColumnInfo) : Nat := m % 512+512*(c.1/512)
def colCheck (m : Nat) (c : ColumnInfo) (prior : Nat → Nat) : Bool :=
  let (z,o,q,s,L) := c
  let ms := fixRows z o
  let raw := rawMask m c
  let free := colFree raw (z % 512) o
  let G := movedWord ms (chartGoal m)
  let xs := supportPairs (z/512+80) s
  let count := (xs.map Prod.fst).toFinset.card
  properB G && checkMap ms (varsX raw) (chartGoal m) (varsX free) G &&
    (movedWord ms (subcube z o)==one) &&
    (if q=0 then checkEssential G (varsX free) xs && decide (L ≤ count-1)
     else properB (graphGoal q) &&
       checkLift (fixRows (colFree free q 0) 0) G (varsX free) (varsX q) (graphGoal q) xs &&
       decide (L ≤ prior q+count))

theorem col_sound {u} {m : Nat} (c : ColumnInfo) (prior : Nat → Nat)
    (valid : ∀ q, Lower u (varsX q) (graphGoal q) (prior q))
    (ok : colCheck m c prior = true) : Slice u (varsX (rawMask m c)) (chartGoal m) (subcube c.1 c.2.1) c.2.2.2.2 := by
  revert ok
  obtain ⟨z,o,q,s,L⟩ := c
  intro ok
  let ms := fixRows z o
  let raw := rawMask m (z,o,q,s,L)
  let free := colFree raw (z % 512) o
  let G := movedWord ms (chartGoal m)
  let xs := supportPairs (z/512+80) s
  change (((properB G && checkMap ms (varsX raw) (chartGoal m) (varsX free) G) &&
    (movedWord ms (subcube z o)==one)) && _) = true at ok
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  apply slice_correct ok.1.1.2 ok.1.2 (proper_of _ ok.1.1.1)
  intro p bank hr ha
  have hh := ok.2
  by_cases hq : q=0
  · simp only [colCheck,hq,if_true,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.2.trans (lower_count (proper_of _ ok.1.1.1) xs hh.1 p bank hr ha)
  · simp only [colCheck,hq,if_false,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.2.trans (lift_ok hh.1.2 (proper_of _ ok.1.1.1) (proper_of _ hh.1.1) (valid q) p bank hr ha)

def carryOK (old rep : Nat) (swaps : List Nat) :=
  (properB (graphGoal old) && plainWord (graphGoal old) && (varsX old).all plainWord) && properB (graphGoal rep) &&
    checkMap (swaps.map swapRows) (varsX old) (graphGoal old) (varsX rep) (graphGoal rep)
theorem carry_of {u old rep L swaps} (ok : carryOK old rep swaps = true)
    (h : Lower u (varsX rep) (graphGoal rep) L) : Lower u (varsX old) (graphGoal old) L := by
  simp only [carryOK,Bool.and_eq_true] at ok
  exact lower_map ok.2 (proper_of _ ok.1.1.1.1) ok.1.1.1.2 ok.1.1.2 (proper_of _ ok.1.2) h

def boundsBefore (entries : List (Nat × Nat)) (q : Nat) :=
  ((entries.find? (fun a => a.1 == q)).map Prod.snd).getD 0
theorem before_sound {u} (entries : List (Nat × Nat))
    (sound : ∀ e ∈ entries, Lower u (varsX e.1) (graphGoal e.1) e.2) (q : Nat) :
    Lower u (varsX q) (graphGoal q) (boundsBefore entries q) := by
  unfold boundsBefore
  cases h : entries.find? (fun a => a.1 == q) with
  | none => exact fun _ _ _ _ => Nat.zero_le _
  | some e =>
    have he := List.mem_of_find?_eq_some h
    have hit : (fun a : Nat × Nat => a.1 == q) e = true := List.find?_some (p:=fun a : Nat × Nat => a.1 == q) (a:=e) h
    have eq : e.1=q := beq_iff_eq.mp hit
    simpa only [Option.map_some,Option.getD_some,eq] using sound e he


abbrev BoundPool := Sig × Nat × Nat × List Sig
def BoundPool.domain (c : BoundPool) : Sig := c.1
def BoundPool.bound (c : BoundPool) : Nat := c.2.1
def BoundPool.paid (c : BoundPool) : Nat := c.2.2.1
def BoundPool.wires (c : BoundPool) : List Sig := c.2.2.2

def ValidPool (u : Bool) (raw : List Sig) (T : Sig) (c : BoundPool) :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)),
    (∀ r, bit (f r) c.domain = true) ∧ ¬Constant (restrictRows f (observe T)) ∧
    (∀ q ws, Reach u (roots.map observe) q ws → Available u ws (restrictRows f (observe T)) → c.bound ≤ q) ∧
    Reach u (roots.map observe) c.paid bank ∧ poolSupply u f bank c.wires ∧ True

theorem build_valid {u raw T d lb} (h : Slice u raw T d lb) (cs : List Choice) {ws}
    (build : makePool u d raw cs = some ws) : ValidPool u raw T ⟨d,lb,cs.length,ws⟩ := by
  obtain ⟨f,roots,dom,sup,nc,prior⟩ := h
  obtain ⟨bank,hr,hs⟩ := makePool_sound dom (Reach.start (roots:=roots.map observe)) sup cs build
  exact ⟨f,roots,bank,dom,nc,prior,by simpa [BoundPool.paid] using hr,hs,trivial⟩

theorem valid_exclude {u raw T c} (valid : ValidPool u raw T c) (k : Nat) (rest : List Sig)
    (choice : Choice) (paid : Bool)
    (known : ∀ a ∈ rest, availableB u c.domain c.wires a = true)
    (buy : if paid then choiceOK u c.domain c.wires choice = true
       else availableB u c.domain c.wires (choiceVal choice) = true)
    (bound : k+c.paid+paid.toNat <
      c.bound+(choiceVal choice :: rest).countP (isMaskedConstant c.domain))
    (nd : (choiceVal choice :: rest).Nodup) :
    Impossible u T k (choiceVal choice :: rest).toFinset := by
  intro t ht run
  obtain ⟨f,roots,bank,dom,nc,lo,hp,hs,_⟩ := valid
  let ws := choiceVal choice::rest
  have done (n : Nat) (out : List (Wire Row)) (reach : Reach u (roots.map observe) n out)
      (zs : poolSupply u f out (choiceVal choice::rest)) (le : n = c.paid+paid.toNat) : False := by
    have covered : supply u out ((ws.map observe).map (restrictRows f)) := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      exact zs _ ha
    have b := projected_bound f (list_run run ws nd rfl) nc reach covered lo
    have cm := count_constants dom ws
    change k+c.paid+paid.toNat < c.bound+ws.countP (isMaskedConstant c.domain) at bound
    omega
  cases paid with
  | false =>
    apply done _ _ hp _ rfl
    intro a h
    rcases List.mem_cons.mp h with rfl | hm
    · exact availableB_sound dom hs buy
    · exact availableB_sound dom hs (known _ hm)
  | true =>
    obtain ⟨out,hr,hc⟩ := pay_choice dom hp hs choice buy
    apply done _ _ hr _ rfl
    intro a h
    rcases List.mem_cons.mp h with rfl | hm
    · exact hc _ (by simp)
    · have point : ∀ v ∈ c.wires, Available u out (restrictRows f (observe v)) :=
        fun v hu => hc v (List.mem_cons_of_mem _ hu)
      exact availableB_sound dom point (known _ hm)

def scalarPoolCut (u : Bool) (c : BoundPool) (k : Nat) (rest : List Sig) (op : Choice) :=
  let z := choiceVal op
  let extra := !(availableB u c.domain c.wires z)
  ((k+c.paid+extra.toNat < c.bound+(z::rest).countP (isMaskedConstant c.domain)) &&
    rest.all (availableB u c.domain c.wires)) && (!extra || choiceOK u c.domain c.wires op)

theorem scalarPoolCut_sound {u raw T c} (valid : ValidPool u raw T c) {k rest op}
    (nd : (choiceVal op::rest).Nodup) (cut : scalarPoolCut u c k rest op = true) :
    Impossible u T k (choiceVal op::rest).toFinset := by
  let extra := !(availableB u c.domain c.wires (choiceVal op))
  apply valid_exclude valid k rest op extra _ _ _ nd
  · simp only [scalarPoolCut,Bool.and_eq_true,List.all_eq_true] at cut
    exact cut.1.2
  · simp only [scalarPoolCut,Bool.and_eq_true,Bool.or_eq_true] at cut
    cases he : availableB u c.domain c.wires (choiceVal op) <;> simp_all [extra]
  · simp only [scalarPoolCut,Bool.and_eq_true,decide_eq_true_eq] at cut
    exact cut.1.1

def materialize (u : Bool) (raw : List Sig) (cs : List Choice) (d : Sig) (lb : Nat) : Option BoundPool :=
  (makePool u d raw cs).map (fun pool => ⟨d,lb,cs.length,pool⟩)
theorem materialize_sound {u raw T d L cs c} (slice : Slice u raw T d L)
    (h : materialize u raw cs d L = some c) : ValidPool u raw T c := by
  unfold materialize at h
  cases he : makePool u d raw cs with
  | none => simp [he] at h
  | some pool =>
    simp only [he,Option.map_some,Option.some.injEq] at h
    subst c
    exact build_valid slice cs he


abbrev Bits := BitVec 152
abbrev Signals := Bits × Bits
abbrev Decor := Sig × Signals

def ofRows {n : Nat} (r : Fin n → Row) (v : Sig) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn (fun i => bit (r i) v))).cast List.length_ofFn
theorem ofRows_bit {n : Nat} (r : Fin n → Row) (v : Sig) (i : Fin n) :
    (ofRows r v).getLsbD i.val = bit (r i) v := by
  simp only [ofRows,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]
def pairSig (r s : Fin 152 → Row) (a : Sig) : Signals := (ofRows r a,ofRows s a)
def properPairs (T : Sig) (r s : Fin 152 → Row) :=
  ∀ i, bit (r i) T = true ∧ bit (s i) T = false
theorem pair_sep {T r s} (h : properPairs T r s) : Sep T 152 r s (pairSig r s) := by
  exact ⟨h,fun a i => ⟨ofRows_bit _ _ _,ofRows_bit _ _ _⟩⟩
def faithful (r s : Fin 152 → Row) (x : Decor) := x.2 = pairSig r s x.1
def bv {n : Nat} (d : Nat) (a b : BitVec n) : BitVec n :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def dbin (d : Nat) (x y : Decor) : Decor := (bin d x.1 y.1,bv d x.2.1 y.2.1,bv d x.2.2 y.2.2)

theorem ofRows_bin {n : Nat} (r : Fin n → Row) (d : Nat) (a b : Sig) :
    ofRows r (bin d a b) = bv d (ofRows r a) (ofRows r b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h := ofRows_bit r (bin d a b) ⟨j,hj⟩
  rw [bit_bin,←ofRows_bit r a ⟨j,hj⟩,←ofRows_bit r b ⟨j,hj⟩] at h
  rw [h]
  unfold bv
  split_ifs <;> simp [hj]
theorem faithful_bin {r s x y} (d) (hx : faithful r s x) (hy : faithful r s y) :
    faithful r s (dbin d x y) := by
  change x.2 = _ at hx
  change y.2 = _ at hy
  simp only [faithful,dbin,pairSig,ofRows_bin,hx,hy]

def defaultDecor : Decor := (zero,0,0)
theorem faithful_default (r s) : faithful r s defaultDecor := by
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · change (0 : Bits).getLsbD j = (ofRows r zero).getLsbD j
    rw [show (ofRows r zero).getLsbD j = bit (r ⟨j,hj⟩) zero from ofRows_bit _ _ ⟨j,hj⟩,bit_zero]
    simp
  · change (0 : Bits).getLsbD j = (ofRows s zero).getLsbD j
    rw [show (ofRows s zero).getLsbD j = bit (s ⟨j,hj⟩) zero from ofRows_bit _ _ ⟨j,hj⟩,bit_zero]
    simp
theorem faithful_get {r s ws} (all : ∀ v ∈ ws, faithful r s v) (i : Nat) :
    faithful r s (List.getD ws i defaultDecor) := by
  simp only [List.getD_eq_getElem?_getD]
  cases e : ws[i]? with
  | none => exact faithful_default _ _
  | some v => exact all _ (List.mem_of_getElem? e)
def decodeBank (n : Nat) (bits : Nat) (ws : List Decor) : List Decor :=
  match n with
  | 0 => ws
  | k+1 =>
    let a := ws.getD (bits &&& 15) defaultDecor
    let b := ws.getD ((bits >>> 4) &&& 15) defaultDecor
    decodeBank k (bits >>> 10) (ws++[dbin ((bits >>> 8) &&& 3) a b])
theorem decode_faithful (n bits) (ws) (r s) (base : ∀ v ∈ ws, faithful r s v) :
    ∀ v ∈ decodeBank n bits ws, faithful r s v := by
  induction n generalizing ws bits with
  | zero => exact base
  | succ n ih =>
    apply ih
    intro v hv
    rcases List.mem_append.mp hv with hw | hz
    · exact base _ hw
    · obtain rfl := List.mem_singleton.mp hz
      exact faithful_bin _ (faithful_get base _) (faithful_get base _)

def asRow (cols : Nat → Bits) (i : Fin 152) : Row :=
  (BitVec.ofBoolListLE (List.ofFn (fun j : Fin 9 => (cols j.val).getLsbD i.val))).toFin.cast
    (by simp [List.length_ofFn])
theorem coordinate0 : ∀ r : Row, bit r (inputs.getD 0 zero) = r.val.testBit 0 := by decide +kernel
theorem coordinate1 : ∀ r : Row, bit r (inputs.getD 1 zero) = r.val.testBit 1 := by decide +kernel
theorem coordinate2 : ∀ r : Row, bit r (inputs.getD 2 zero) = r.val.testBit 2 := by decide +kernel
theorem coordinate3 : ∀ r : Row, bit r (inputs.getD 3 zero) = r.val.testBit 3 := by decide +kernel
theorem coordinate4 : ∀ r : Row, bit r (inputs.getD 4 zero) = r.val.testBit 4 := by decide +kernel
theorem coordinate5 : ∀ r : Row, bit r (inputs.getD 5 zero) = r.val.testBit 5 := by decide +kernel
theorem coordinate6 : ∀ r : Row, bit r (inputs.getD 6 zero) = r.val.testBit 6 := by decide +kernel
theorem coordinate7 : ∀ r : Row, bit r (inputs.getD 7 zero) = r.val.testBit 7 := by decide +kernel
theorem coordinate8 : ∀ r : Row, bit r (inputs.getD 8 zero) = r.val.testBit 8 := by decide +kernel
theorem input_coords : ∀ (j : Fin 9) (r : Row),
    bit r (inputs.getD j.val zero) = r.val.testBit j.val := by
  intro j r
  fin_cases j
  · exact coordinate0 r
  · exact coordinate1 r
  · exact coordinate2 r
  · exact coordinate3 r
  · exact coordinate4 r
  · exact coordinate5 r
  · exact coordinate6 r
  · exact coordinate7 r
  · exact coordinate8 r
theorem asRow_bit (cols : Nat → Bits) (i : Fin 152) (j : Fin 9) :
    bit (asRow cols i) (inputs.getD j.val zero) = (cols j.val).getLsbD i.val := by
  rw [input_coords]
  change (BitVec.ofBoolListLE (List.ofFn (fun h : Fin 9 => (cols h.val).getLsbD i.val))).getLsbD j.val = _
  simp only [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [j.isLt]
def rawDecor (m : Nat) (p q : Nat → Bits) : List Decor :=
  (selected m).map (fun (j,a) => (a,p j,q j))
theorem selected_entry {m j a} (h : (j,a) ∈ selected m) :
    j<9 ∧ a=inputs.getD j zero := by
  obtain ⟨v,hv,hh⟩ := List.mem_filterMap.mp h
  simp only [List.mem_range] at hv
  split at hh
  next =>
    cases hh
    exact ⟨hv,rfl⟩
  next => contradiction
theorem raw_faithful (m) (p q : Nat → Bits) :
    ∀ a ∈ rawDecor m p q, faithful (asRow p) (asRow q) a := by
  intro a ha
  obtain ⟨⟨j,v⟩,hv,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hj,rfl⟩ := selected_entry hv
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · exact (asRow_bit p ⟨i,hi⟩ ⟨j,hj⟩).symm.trans (ofRows_bit _ _ ⟨i,hi⟩).symm
  · exact (asRow_bit q ⟨i,hi⟩ ⟨j,hj⟩).symm.trans (ofRows_bit _ _ ⟨i,hi⟩).symm

def liftGoal (m : Nat) (v : Nat → Bits) : Bits :=
  let x := fun j => if m.testBit j then v j else 0
  (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) ||| (x 2 &&& x 5) ||| (x 3 &&& x 5) ||| (x 0 &&& x 6) ||| (x 1 &&& x 6) ||| (x 3 &&& x 6) ||| (x 4 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 7) ||| (x 2 &&& x 7) ||| (x 4 &&& x 7) ||| (x 5 &&& x 7)
theorem bit_vertex (m : Nat) (v : Nat → Bits) (i : Fin 152) (j : Fin 9) :
    bit (asRow v i) (vertex m j.val) =
    ((if m.testBit j.val then v j.val else 0) : Bits).getLsbD i.val := by
  by_cases hh : m.testBit j.val = true
  · simpa [vertex,hh] using asRow_bit v i j
  · simp [vertex,hh,bit_zero]
theorem bit_liftGoal (m : Nat) (v : Nat → Bits) (i : Fin 152) :
    bit (asRow v i) (graphGoal m) = (liftGoal m v).getLsbD i.val := by
  have pos (j : Nat) (hj : j<9) : (vertex m j).getLsbD (asRow v i).val = ((if m.testBit j then v j else 0) : Bits).getLsbD i.val := bit_vertex m v i ⟨j,hj⟩
  simp only [bit,graphGoal,liftGoal,BitVec.getLsbD_and,BitVec.getLsbD_or]
  simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide),pos 6 (by decide),pos 7 (by decide),pos 8 (by decide)]
abbrev Cov := Bits × Bits × Bits

def addCov (z : Bits) (c : Cov) : Cov :=
  (z ||| c.1, (z &&& ~~~c.1) ||| (c.2.1 &&& ~~~z),
   (z &&& c.2.1) ||| (c.2.2 &&& ~~~z))

def coverage (d : Bool) (v : List Decor) : Cov :=
  v.foldr (fun a c => addCov (column d a.2) c) (0,0,0)

def takeOne (c : Cov) (a : Bits) : Bits := c.1 &&& ~~~(c.2.1 &&& a)
def takeTwo (c : Cov) (a b : Bits) : Bits :=
  c.1 &&& ~~~((c.2.1 &&& (a ||| b)) ||| (c.2.2 &&& (a &&& b)))

private theorem cov_one (c : Cov) (a : Bits) : takeOne (addCov a c) a=c.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeOne,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases c.1.getLsbD i <;> cases c.2.1.getLsbD i <;> rfl

private theorem cov_two (c : Cov) (a b : Bits) : takeTwo (addCov a (addCov b c)) a b=c.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeTwo,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;>
    cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl

private theorem add_swap (c : Cov) (a b : Bits) : addCov a (addCov b c)=addCov b (addCov a c) := by
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [addCov,BitVec.getLsbD_or]
    cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
  · apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      simp only [addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and] <;>
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;>
      cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl

private theorem cov_perm (d : Bool) {l r : List Decor} (h : l.Perm r) : coverage d l=coverage d r := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (addCov (column d a.2)) ih
  | swap a b t => exact add_swap _ _ _
  | trans _ _ h1 h2 => exact h1.trans h2



theorem cov_word (d : Bool) (v : List Decor) {r s} (good : ∀ a ∈ v, faithful r s a) :
    (coverage d v).1 = covered d (pairSig r s) (v.map Prod.fst) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    change (column d a.2 ||| (coverage d v).1) = column d (pairSig r s a.1) ||| _
    rw [show a.2=pairSig r s a.1 from good _ (by simp),ih (fun a ha => good a (by simp [ha]))]

def delOne (ws : List Decor) (a : Decor) (keep : Bool) :=
  if keep then ws else ws.erase a
def delTwo (ws : List Decor) (a b : Decor) (ka kb : Bool) :=
  delOne (delOne ws a ka) b kb

theorem delOne_perm {ws : List Decor} (a : Decor) (ha : a ∈ ws) :
    ws.Perm (a::ws.erase a) := List.perm_cons_erase ha

theorem cover_one {ws : List Decor} (d : Bool) (a : Decor) (ha : a ∈ ws) (keep : Bool) :
    (coverage d (delOne ws a keep)).1 =
      (if keep then (coverage d ws).1 else takeOne (coverage d ws) (column d a.2)) := by
  cases keep
  · change (coverage d (ws.erase a)).1 = takeOne (coverage d ws) _
    rw [cov_perm d (delOne_perm a ha)]
    exact (cov_one _ _).symm
  · rfl
theorem delTwo_perm {ws : List Decor} (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws) (hne : a≠b) :
    ws.Perm (a::b::(ws.erase a).erase b) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm hne)).mpr hb
  exact (delOne_perm a ha).trans (List.Perm.cons _ (delOne_perm b hm))

theorem cover_two {ws : List Decor} (d : Bool) (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws)
    (ne : a ≠ b) (ka kb : Bool) :
    (coverage d (delTwo ws a b ka kb)).1 =
      (if ka then (if kb then (coverage d ws).1 else takeOne (coverage d ws) (column d b.2))
       else if kb then takeOne (coverage d ws) (column d a.2)
       else takeTwo (coverage d ws) (column d a.2) (column d b.2)) := by
  cases ka <;> cases kb
  · change (coverage d ((ws.erase a).erase b)).1 = takeTwo (coverage d ws) _ _
    rw [cov_perm d (delTwo_perm a b ha hb ne)]
    exact (cov_two _ _ _).symm
  · exact cover_one d a ha false
  · exact cover_one d b hb false
  · rfl

def sameWords (a b : List Sig) := (a.all (fun x => b.contains x)) && (b.all (fun x => a.contains x))
theorem sameWords_sound {xs ys} (h : sameWords xs ys = true) : xs.toFinset=ys.toFinset := by
  simp only [sameWords,Bool.and_eq_true,List.all_eq_true,List.contains_eq_mem,decide_eq_true_eq] at h
  ext a
  simp only [List.mem_toFinset]
  exact ⟨h.1 a,h.2 a⟩


def keyWord (v : Sig) :=
  let n := v.toNat % 2305843009213693921
  (n*(n+971)) % 2305843009213693921
def keySet (xs : List Sig) := xs.foldl (fun v x => v+keyWord x) 0

def closeChild (u : Bool) (pools : List BoundPool) (links : Nat → List (List Sig)) (k : Nat)
    (rest : List Sig) (op : Choice) :=
  let ws := choiceVal op::rest
  (links (keySet ws)).any (sameWords ws) || pools.any (fun p => scalarPoolCut u p k rest op)

theorem closeChild_sound {u raw T pools links k rest op}
    (pValid : ∀ p ∈ pools, ValidPool u raw T p)
    (lValid : ∀ tag xs, xs ∈ links tag → Impossible u T k (List.toFinset xs))
    (nd : (choiceVal op :: rest).Nodup)
    (h : closeChild u pools links k rest op = true) :
    Impossible u T k (choiceVal op :: rest).toFinset := by
  simp only [closeChild,Bool.or_eq_true,List.any_eq_true] at h
  rcases h with ⟨xs,hx,ok⟩ | ⟨p,hp,ok⟩
  · rw [sameWords_sound ok]
    exact lValid _ _ hx
  · exact scalarPoolCut_sound (pValid _ hp) nd ok

abbrev CovPair := Cov × Bool
def preCov (u : Bool) (ws : List Decor) : CovPair := (coverage (!u) ws,u)
def restCov (v : Cov) (a b : Bits) (ka kb : Bool) :=
  if ka then (if kb then v.1 else takeOne v b) else if kb then takeOne v a else takeTwo v a b

theorem delOne_sub (ws : List Decor) (a : Decor) (k : Bool) : (delOne ws a k).Sublist ws := by
  cases k
  · exact List.erase_sublist
  · exact List.Sublist.refl _
theorem keep_sub (ws : List Decor) (a b : Decor) (ka kb : Bool) :
    (delTwo ws a b ka kb).Sublist ws := (delOne_sub _ _ _).trans (delOne_sub _ _ _)
theorem len_keep (ws : List Decor) (a b : Decor) (ka kb : Bool) (ha : a ∈ ws) (hb : b ∈ ws) (ne : a≠b) :
    (delTwo ws a b ka kb).length =
      ws.length - (if ka then 0 else 1) - (if kb then 0 else 1) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm ne)).mpr hb
  cases ka <;> cases kb <;> simp [delTwo,delOne,List.length_erase_of_mem ha,List.length_erase_of_mem hb,List.length_erase_of_mem hm]

def movedChoice (op : Nat) (a b : Decor) : Choice := (op,a.1,b.1)

abbrev NodeContext := Nat × Nat × List Decor × CovPair × List BoundPool × (Nat → List (List Sig))
def evalMove (c : NodeContext) (op : Nat) (a b z : Decor) (ka kb : Bool) :=
  let (cap,n,ws,cov,pools,links) := c
  let len := 1+(n - (if ka then 0 else 1) - (if kb then 0 else 1))
  if len>cap then true else
    let d := !cov.2
    let rs := restCov cov.1 (column d a.2) (column d b.2) ka kb
    if (rs ||| column d z.2) != BitVec.allOnes 152 then true else
    if !properB z.1 || ws.any (fun v => v.1==z.1) then true else
      let rest := (delTwo ws a b ka kb).map Prod.fst
      closeChild cov.2 pools links (cap-1) rest (movedChoice op a b)

def moveFront (ws : List Decor) (op : Nat) (a b : Decor) (ka kb : Bool) :=
  (dbin op a b).1 :: (delTwo ws a b ka kb).map Prod.fst
theorem evalMove_sound {u raw T r s ws pools links cap a b op ka kb}
    (pairs : properPairs T r s) (faith : ∀ w ∈ ws, faithful r s w)
    (nd : (ws.map Prod.fst).Nodup) (ha : a ∈ ws) (hb : b ∈ ws)
    (ne : a≠b) (hcap : 0<cap)
    (pv : ∀ p ∈ pools, ValidPool u raw T p)
    (lv : ∀ tag xs, xs ∈ links tag → Impossible u T (cap-1) (List.toFinset xs))
    (pro : proper (dbin op a b).1) (fresh : (dbin op a b).1 ∉ ws.map Prod.fst)
    (test : evalMove (cap,ws.length,ws,preCov u ws,pools,links) op a b (dbin op a b) ka kb = true) :
    Impossible u T (cap-1) (moveFront ws op a b ka kb).toFinset := by
  let z := dbin op a b
  let rest := delTwo ws a b ka kb
  let child := z.1 :: rest.map Prod.fst
  have sub : rest.Sublist ws := keep_sub _ _ _ _ _
  have ndc : child.Nodup := List.nodup_cons.mpr ⟨fun hm => fresh ((sub.map _).subset hm),
    nd.sublist (sub.map _)⟩
  have fr : ws.any (fun v => v.1==z.1) = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    obtain ⟨x,hx,he⟩ := List.any_eq_true.mp hh
    exact fresh (beq_iff_eq.mp he ▸ List.mem_map_of_mem hx)
  have pp : properB z.1 = true := by simpa [properB,proper] using pro
  have leq : 1+(ws.length-(if ka then 0 else 1)-(if kb then 0 else 1)) = child.length := by
    change _ = (z.1::rest.map Prod.fst).length
    rw [List.length_cons,List.length_map,len_keep _ _ _ _ _ ha hb ne,Nat.add_comm 1]
  intro k hk h
  have hsz := live_size h
  change child.toFinset.card ≤ k+1 at hsz
  rw [List.toFinset_card_of_nodup ndc] at hsz
  have len : child.length ≤ cap := by omega
  unfold evalMove at test
  change (if 1+(ws.length-_ - _) > cap then true else _) = true at test
  rw [leq,if_neg (by omega)] at test
  have sep := cover_required h (pair_sep pairs)
  let d := !u
  have g : (coverage d rest).1 = covered d (pairSig r s) (rest.map Prod.fst) :=
    cov_word _ _ (fun v hv => faith _ (sub.subset hv))
  have rz : (coverage d rest).1 = restCov (coverage d ws) (column d a.2) (column d b.2) ka kb :=
    cover_two d a b ha hb ne ka kb
  have hf := faithful_bin op (faith _ ha) (faith _ hb)
  change column d (pairSig r s z.1) ||| covered d (pairSig r s) (rest.map Prod.fst) = _ at sep
  change z.2 = pairSig r s z.1 at hf
  rw [←hf,←g,rz,BitVec.or_comm] at sep
  have be : ((restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 152) = false := by
    simpa using sep
  change (if (restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 152 then true else if !properB z.1 || ws.any (fun v => v.1==z.1) then true else _) = true at test
  rw [be,pp,fr] at test
  exact closeChild_sound (op:=movedChoice op a b) (rest:=rest.map Prod.fst) pv lv ndc test k hk h

def testPair (ctx : NodeContext) (a b : Decor) (op : Nat) :=
  let z := dbin op a b
  let attempt := evalMove ctx op a b z
  attempt false false && attempt true false && attempt false true && attempt true true
def opsOf (u : Bool) : List Nat := if u then [0,1,2,3] else [0,1]
theorem opsOf_mem {u d} (h : allowed u d) : d ∈ opsOf u := by
  rcases allowed_four h with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · cases u <;> simp [opsOf]
  · cases u <;> simp [opsOf]
  · simp [opsOf]
  · simp [opsOf]
def testRow (ctx : NodeContext) (a : Decor) (bs : List Decor) :=
    bs.all (fun b => (opsOf ctx.2.2.2.1.2).all (testPair ctx a b))
def testAll (ctx : NodeContext) : List Decor → Bool
  | [] => true
  | a::bs => testRow ctx a bs && testAll ctx bs

theorem all_binary {ctx ws} (h : testAll ctx ws=true) {a b : Decor} (ha : a∈ws) (hb : b∈ws)
    (ne : a≠b) : (∀ d, allowed ctx.2.2.2.1.2 d → testPair ctx a b d=true) ∨
      (∀ d, allowed ctx.2.2.2.1.2 d → testPair ctx b a d=true) := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    simp only [testAll,Bool.and_eq_true,testRow,List.all_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | haTail
    · have bm := (List.mem_cons.mp hb).resolve_left (Ne.symm ne)
      exact Or.inl fun d hd => h.1 b bm d (opsOf_mem hd)
    · rcases List.mem_cons.mp hb with rfl | hbTail
      · exact Or.inr fun d hd => h.1 a haTail d (opsOf_mem hd)
      · exact ih h.2 haTail hbTail

theorem testPair_at {ctx a b d} (h : testPair ctx a b d = true) (ka kb : Bool) :
    evalMove ctx d a b (dbin d a b) ka kb = true := by
  simp only [testPair,Bool.and_eq_true] at h
  cases ka <;> cases kb <;> first | exact h.1.1.1 | exact h.1.2 | exact h.1.1.2 | exact h.2

theorem keep_mem {v : List Sig} {w : Sig} (a : Sig) (k : Bool) :
    w ∈ kept k a v ↔ (w=a ∧ k=true) ∨ w∈v := by cases k <;> simp [kept]
theorem mem_delone {v : List Decor} (nd : v.Nodup) (a w : Decor) (k : Bool) :
    w ∈ delOne v a k ↔ w∈v ∧ (w≠a ∨ k=true) := by
  cases k <;> simp [delOne,nd.mem_erase_iff,and_comm]

theorem unique_value {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a∈ws) (hb : b∈ws) (eq : a.1=b.1) : a=b := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl | haTail <;> rcases List.mem_cons.mp hb with rfl | hbTail
    · rfl
    · exact False.elim (hn (eq ▸ List.mem_map_of_mem hbTail))
    · exact False.elim (hn (eq.symm ▸ List.mem_map_of_mem haTail))
    · exact ih ht haTail hbTail

theorem kept_value {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a ∈ ws) (hb : b ∈ ws) (ka kb : Bool) (v : Sig) :
    v ∈ (delTwo ws a b ka kb).map Prod.fst ↔
    v ∈ ws.map Prod.fst ∧ (v≠a.1 ∨ ka=true) ∧ (v≠b.1 ∨ kb=true) := by
  have wn := nd.of_map
  have dn := wn.sublist (delOne_sub ws a ka)
  simp only [delTwo,List.mem_map,mem_delone wn,mem_delone dn]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨⟨_,hw.1.1,rfl⟩,hw.1.2.imp (fun ne eq => ne (unique_value nd hw.1.1 ha eq)) id,
          hw.2.imp (fun ne eq => ne (unique_value nd hw.1.1 hb eq)) id⟩
  · rintro ⟨⟨w,hm,rfl⟩,h1,h2⟩
    exact ⟨w,⟨⟨hm,h1.imp (fun ne eq => ne (congrArg Prod.fst eq)) id⟩,
        h2.imp (fun ne eq => ne (congrArg Prod.fst eq)) id⟩,rfl⟩

theorem binary_front {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a∈ws) (hb : b∈ws) (ne : a.1≠b.1) (d : Nat) (ka kb : Bool) :
    (moveFront ws d a b ka kb).toFinset =
      (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
  ext v
  have av := List.mem_map_of_mem (f:=Prod.fst) ha
  have bv' := List.mem_map_of_mem (f:=Prod.fst) hb
  simp only [moveFront,childTwo,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,
    kept_value nd ha hb,keep_mem,(nd.erase _).mem_erase_iff,nd.mem_erase_iff,dbin]
  by_cases va : v=a.1 <;> by_cases vb : v=b.1 <;> cases ka <;> cases kb <;> simp_all

theorem childTwo_swap {u} (v : List Sig) (nd : v.Nodup) (a b : Sig) (d : Nat) (hd : allowed u d) (ka kb : Bool) :
    (childTwo v a b d ka kb).toFinset = (childTwo v b a (flipOp d) kb ka).toFinset := by
  ext x
  simp only [childTwo,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,
    keep_mem,(nd.erase _).mem_erase_iff,nd.mem_erase_iff,bin_flip hd a b]
  tauto

theorem node_sound {u raw T r s ws pools links cap}
    (pairs : properPairs T r s) (faith : ∀ w ∈ ws, faithful r s w)
    (nd : (ws.map Prod.fst).Nodup) (out : T ∉ ws.map Prod.fst)
    (pv : ∀ p ∈ pools, ValidPool u raw T p)
    (lv : ∀ tag xs, xs ∈ links tag → Impossible u T (cap-1) (List.toFinset xs))
    (checks : testAll (cap,ws.length,ws,preCov u ws,pools,links) ws = true) :
    Impossible u T cap (ws.map Prod.fst).toFinset := by
  by_cases hc : cap=0
  · intro k hk h
    have ke : k=0 := by omega
    subst k
    generalize he : (ws.map Prod.fst).toFinset = S at h
    obtain ⟨hS,_⟩ := h
    exact out (List.mem_toFinset.mp (by rw [he,hS]; exact Finset.mem_singleton_self _))
  have hc' : 0<cap := by omega
  apply enum_step nd out
  intro a ha b hb d hd ka kb ne fresh pro len
  obtain ⟨a,haW,rfl⟩ := List.mem_map.mp ha
  obtain ⟨b,hbW,rfl⟩ := List.mem_map.mp hb
  have ab : a≠b := fun e => ne (congrArg Prod.fst e)
  have one (a b : Decor) (d : Nat) (aa : a∈ws) (bb : b∈ws) (ne' : a.1≠b.1) (ka kb : Bool)
      (pr : proper (bin d a.1 b.1)) (fr : bin d a.1 b.1 ∉ ws.map Prod.fst)
      (test : testPair (cap,ws.length,ws,preCov u ws,pools,links) a b d = true) :
      Impossible u T (cap-1) (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
    rw [←binary_front nd aa bb ne']
    exact evalMove_sound pairs faith nd aa bb (fun e => ne' (congrArg Prod.fst e)) hc' pv lv
      pr fr (testPair_at test ka kb)
  rcases all_binary checks haW hbW ab with hh | hh
  · exact one a b d haW hbW ne ka kb pro fresh (hh d hd)
  · rw [childTwo_swap _ nd _ _ d hd]
    exact one b a (flipOp d) hbW haW (Ne.symm ne) kb ka (bin_flip hd a.1 b.1 ▸ pro)
      (bin_flip hd a.1 b.1 ▸ fresh) (hh _ (flip_flip hd).1)


theorem agree_inputs (r s : Row) (h : ∀ a ∈ inputs, bit r a = bit s a) : r=s := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<9
  · let i : Fin 9 := ⟨j,hj⟩
    have hm : inputs.getD i.val zero ∈ inputs := by
      rw [← input_list]
      exact List.mem_ofFn.mpr ⟨i,rfl⟩
    exact (input_coords i r).symm.trans ((h _ hm).trans (input_coords i s))
  · have le : 512 ≤ 2^j := by
      change 2^9 ≤ 2^j
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le r.isLt le)).trans
      (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le s.isLt le)).symm

def composedOK (p q : List Move) := inputs.all (fun a => movedWord p (movedWord q a) == a)
theorem composed_id {p q} (h : composedOK p q = true) (r : Row) :
    movedRow q (movedRow p r) = r := by
  apply agree_inputs
  intro a ha
  rw [←bit_moved,←bit_moved]
  have eq := beq_iff_eq.mp (List.all_eq_true.mp h a ha)
  rw [eq]

def autoOK (T : Sig) (p : List Move) :=
  (movedWord p T == T) && composedOK p p.reverse && composedOK p.reverse p
theorem rotate_excluded {u T n} {ws : List Sig} (hi : Impossible u T n ws.toFinset)
    (p : List Move) (ok : autoOK T p = true) : Impossible u T n (ws.map (movedWord p.reverse)).toFinset := by
  simp only [autoOK,Bool.and_eq_true,beq_iff_eq] at ok
  have onto : Function.Surjective (movedRow p) := fun r => ⟨movedRow p.reverse r,composed_id ok.2 r⟩
  intro k hk h
  have run := live_rename h (movedRow p) onto
  have goal : rename (movedRow p) T = T := (moved_eq_rename p T).symm.trans ok.1.1
  have inv (x : Sig) : rename (movedRow p) (movedWord p.reverse x) = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    change bit ⟨j,hj⟩ _ = bit ⟨j,hj⟩ _
    rw [bit_rename,bit_moved,composed_id ok.1.2]
  have back : (ws.map (movedWord p.reverse)).toFinset.image (rename (movedRow p)) = ws.toFinset := by
    ext a
    simp only [Finset.mem_image,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨v,⟨w,hw,rfl⟩,rfl⟩
      simpa only [inv] using hw
    · intro ha
      exact ⟨_,⟨a,ha,rfl⟩,inv a⟩
  rw [goal,back] at run
  exact hi k hk run

abbrev Packing := Nat × Nat × Nat × Nat × Nat × Nat × Nat × (Nat → Nat)
def emptyPacking : Packing := (0,0,0,0,0,0,0,fun _ => 0)
def packedAt (word : Nat → Nat) (pos len : Nat) :=
  let i := pos/8192
  let shift := pos % 8192
  let lo := word i >>> shift
  if shift+len ≤ 8192 then lo &&& ((1 <<< len)-1)
  else (lo ||| (word (i+1) <<< (8192-shift))) &&& ((1 <<< len)-1)


def lookupWord (nb slots sw vw iw pw : Nat) (data : Nat → Nat) (h : Nat) : Option (Nat × Nat) :=
  let a := h % nb
  let sh := packedAt data (a*sw) sw
  let row := (h/nb+sh) % slots
  let word := packedAt data (nb*sw+row*vw) vw
  if (word >>> (iw+pw)) == h/(nb*slots) % 16 then
    some (word &&& ((1 <<< iw)-1),(word >>> iw) &&& ((1 <<< pw)-1))
  else none


def lookupShort (nb slots sw vw iw pw : Nat) (data : Nat → Nat) (h : Nat) : Option (Nat × Nat) :=
  let a := h % nb
  let sh := packedAt data (a*sw) sw
  let row := (h/nb+sh) % slots
  let word := packedAt data (nb*sw+row*vw) vw
  if (word >>> (iw+pw)) == h/(nb*slots) % 4 then
    some (word &&& ((1 <<< iw)-1),(word >>> iw) &&& ((1 <<< pw)-1))
  else none


abbrev Forest := Nat × Nat × (Nat → Bits × Bits) × List ColumnInfo × List (List Nat) ×
  (Nat → Packing) × (Nat → Nat → Option (Nat × Nat))
def Forest.mask (g : Forest) : Nat := g.1
def Forest.mode (g : Forest) : Bool := !(g.1.testBit 10)
def Forest.cap (g : Forest) : Nat := g.2.1
def Forest.samples (g : Forest) : Nat → Bits × Bits := g.2.2.1
def Forest.cols (g : Forest) : List ColumnInfo := g.2.2.2.1
def Forest.autos (g : Forest) : List (List Nat) := g.2.2.2.2.1
def Forest.levels (g : Forest) : Nat → Packing := g.2.2.2.2.2.1
def Forest.index (g : Forest) : Nat → Nat → Option (Nat × Nat) := g.2.2.2.2.2.2

def wiresOf (g : Forest) :=
  let ws := rawDecor g.mask (fun j => (g.samples j).1) (fun j => (g.samples j).2)
  ws
theorem wires_faithful (g : Forest) : ∀ a ∈ wiresOf g,
    faithful (asRow fun j => (g.samples j).1) (asRow fun j => (g.samples j).2) a := by
  exact raw_faithful g.mask (fun j => (g.samples j).1) (fun j => (g.samples j).2)

def targetOf (g : Forest) := chartGoal g.mask
def chartSamples (m : Nat) (v : Nat → Bits) :=
  liftGoal m v
theorem chart_bit (m : Nat) (v : Nat → Bits) (i : Fin 152) :
    bit (asRow v i) (chartGoal m) = (chartSamples m v).getLsbD i.val := by
  exact bit_liftGoal m v i
theorem chart_pairs {m : Nat} {p q : Nat → Bits}
    (hp : chartSamples m p = BitVec.allOnes 152) (hq : chartSamples m q = 0) :
    properPairs (chartGoal m) (asRow p) (asRow q) := by
  intro i
  simp only [chart_bit,hp,hq,BitVec.getLsbD_allOnes,i.isLt,decide_true,BitVec.getLsbD_zero]
  simp
def selectLive {α : Type} (bits : Nat) : List α → List α
  | [] => []
  | w::ws => if bits &&& 1 == 1 then w::selectLive (bits >>> 1) ws else selectLive (bits >>> 1) ws
theorem selectLive_sub {α : Type} (bits : Nat) (ws : List α) : (selectLive bits ws).Sublist ws := by
  induction ws generalizing bits with
  | nil => exact List.Sublist.slnil
  | cons a ws ih =>
    unfold selectLive
    split
    · exact List.Sublist.cons₂ _ (ih _)
    · exact List.Sublist.cons _ (ih _)

def prefixWidth (d : Nat) := 10*(d-1)
def denseRowWidth (d flags : Nat) := flags % 16 + (if d=0 then 0 else 10) + flags/16
def denseRowStart (d raw dict : Nat) :=
  (dict % 65536)*prefixWidth d + (dict/65536)*(raw+d)

def forestRecord (tab : Packing) (raw i : Nat) : Nat :=
  let (_,d,_,dict,flags,_,marker,word) := tab
  let width := 10*d+raw+d
  if marker<1024 then packedAt word (i*width) width else
    let off := denseRowStart d raw dict+i*denseRowWidth d flags
    let pre := packedAt word off (flags % 16)
    let lastBits := if d=0 then 0 else 10
    let last := packedAt word (off+flags % 16) lastBits
    let mask := packedAt word (off+flags % 16+lastBits) (flags/16)
    let base := (dict % 65536)*prefixWidth d
    packedAt word (pre*prefixWidth d) (prefixWidth d) |||
      (last <<< prefixWidth d) ||| (packedAt word (base+mask*(raw+d)) (raw+d) <<< (10*d))


def storedDepth (_g : Forest) (depth : Nat) := depth
def readNode (g : Forest) (k i : Nat) : Nat × List Decor × List Decor :=
  let raw := wiresOf g
  let (_,depth,_,_,_,_,_,data) := g.levels k
  let len := 10*storedDepth g depth
  let width := len+raw.length+depth
  let recp := forestRecord (g.levels k) raw.length i
  let stored := recp &&& ((1 <<< len)-1)
  let ops := stored
  let bank := decodeBank depth ops raw
  (ops,bank,selectLive (recp >>> len) bank)

def getFieldV (x pos width : Nat) := (x >>> pos) &&& ((1 <<< width)-1)
def chosenSteps (bank : List Decor) (ops paid : Nat) : Nat → List Choice
  | 0 => []
  | n+1 =>
    let more := chosenSteps bank (ops >>> 10) (paid >>> 1) n
    if paid &&& 1 == 0 then more else
      (getFieldV ops 8 2,(bank.getD (ops &&& 15) defaultDecor).1,
        (bank.getD (getFieldV ops 4 4) defaultDecor).1) :: more

def buildRule (g : Forest) (ops d : Nat) (bank : List Decor) (idx paid : Nat) : Option BoundPool :=
  (g.cols[idx]?).bind fun ci =>
    materialize g.mode (varsX (rawMask g.mask ci)) (chosenSteps bank ops paid d) (subcube ci.1 ci.2.1) ci.2.2.2.2

theorem buildRule_sound (g : Forest)
    (cols : ∀ ci ∈ g.cols, Slice g.mode (varsX (rawMask g.mask ci)) (targetOf g) (subcube ci.1 ci.2.1) ci.2.2.2.2)
    {i ops depth bank paid c} (h : buildRule g ops depth bank i paid = some c) :
    ValidPool g.mode (vars g.mask) (targetOf g) c := by
  unfold buildRule at h
  cases e : g.cols[i]? with
  | none => simp [e] at h
  | some ci =>
    simp only [e,Option.bind_some] at h
    apply materialize_sound _ h
    exact cols ci (List.mem_of_getElem? e)

def getPairs (data : Nat → Nat) (w v : Nat) : Nat → Nat → List (Nat × Nat)
  | 0,_ => []
  | n+1,pos =>
    let x := packedAt data pos (w+v)
    (x &&& ((1 <<< w)-1),x >>> w) :: getPairs data w v n (pos+w+v)

def forceDatum {α : Type} : Nat → (Nat → α) → α
  | 0, next => next 0
  | n+1, next => next (n+1)

def readSortedHints (data : Nat → Nat) (dict cw d gapBits : Nat) :
    Nat → Nat → Nat → List (Nat × Nat)
  | 0,_,_ => []
  | left+1,st,first =>
    forceDatum st fun pos => forceDatum first fun base =>
    forceDatum (packedAt data pos 32) fun head =>
    forceDatum (Nat.log2 (head ^^^ (head+1))) fun ones =>
    forceDatum (base+(ones <<< gapBits)+packedAt data (pos+ones+1) gapBits) fun key =>
    forceDatum (packedAt data (dict+key*(cw+d)) (cw+d)) fun pair =>
      (pair &&& ((1 <<< cw)-1),pair >>> cw) ::
        readSortedHints data dict cw d gapBits left (pos+ones+1+gapBits) (key+1)

def promoteHints {α : Type} (a b : Nat) (xs : List α) : List α :=
  let rec collect : List α → Nat → List α → List α → List α → List α
    | [],_,first,second,other => first ++ second ++ other.reverse
    | x::tail,i,first,second,other =>
      if i=a then collect tail (i+1) [x] second other
      else if i=b then collect tail (i+1) first [x] other
      else collect tail (i+1) first second (x::other)
  collect xs 0 [] [] []

def forestHints (tab : Packing) (raw i : Nat) : List (Nat × Nat) :=
  let (num,d,cw,dict,flags,ow,marker,data) := tab
  if marker<1024 then
    let start := num*(10*d+raw+d)
    let pos := start+num*ow+packedAt data (start+i*ow) ow
    getPairs data cw d (packedAt data pos 6) (pos+6+marker)
  else
    let off := denseRowStart d raw dict + num*denseRowWidth d flags
    let pairs := off+num*ow
    let priority := decide (4096≤marker)
    let pos := pairs+(marker-(if priority then 4096 else 1024))*(cw+d)+packedAt data (off+i*ow) ow
    let n := packedAt data pos 5
    let gap := packedAt data (pos+5) 3
    if !priority || decide (n≤1) then readSortedHints data pairs cw d gap n (pos+8) 0 else
      let width := (n-1).log2+1
      let a := packedAt data (pos+8) width
      let b := if n=2 then 1-a else packedAt data (pos+8+width) width
      let extra := if n=2 then width else 2*width
      let xs := readSortedHints data pairs cw d gap n (pos+8+extra) 0
      promoteHints a b xs

def stateSet (g : Forest) (k i : Nat) := (readNode g k i).2.2.map Prod.fst
def linkedSet (g : Forest) (k : Nat) (pair : Nat × Nat) : Option (List Sig) :=
  if pair.1 ≥ (g.levels k).1 then none else
    (g.autos[pair.2]?).map fun perm => (stateSet g k pair.1).map (movedWord (perm.map swapRows).reverse)

theorem linkedSet_sound (g : Forest) (k : Nat)
    (names : ∀ x ∈ g.autos, autoOK (targetOf g) (x.map swapRows) = true)
    (earlier : ∀ i < (g.levels k).1, Impossible g.mode (targetOf g) k (stateSet g k i).toFinset)
    {pair out} (h : linkedSet g k pair = some out) :
    Impossible g.mode (targetOf g) k out.toFinset := by
  unfold linkedSet at h
  split at h
  · contradiction
  next valid =>
    cases e : g.autos[pair.2]? with
    | none => simp [e] at h
    | some perm =>
      simp only [e,Option.map_some,Option.some.injEq] at h
      subst out
      exact rotate_excluded (earlier _ (by omega)) _ (names _ (List.mem_of_getElem? e))

def nodeVerified (g : Forest) (k i : Nat) :=
  let raw := wiresOf g
  let (num,depth,cw,iw,pw,offw,lw,data) := g.levels k
  let (ops,bank,ws) := readNode g k i
  let values := ws.map Prod.fst
  let rules := (forestHints (g.levels k) raw.length i).filterMap (fun (a,b) => buildRule g ops depth bank a b)
  let ls := fun tag => ((g.index k tag).bind (linkedSet g (k-1))).toList
  decide values.Nodup && !(values.contains (targetOf g)) &&
    (if k=0 then true else testAll (k,ws.length,ws,preCov g.mode ws,rules,ls) ws)

theorem nodeVerified_sound (g : Forest) (k i : Nat)
    (samples : properPairs (targetOf g) (asRow fun j => (g.samples j).1) (asRow fun j => (g.samples j).2))
    (cols : ∀ ci ∈ g.cols, Slice g.mode (varsX (rawMask g.mask ci)) (targetOf g) (subcube ci.1 ci.2.1) ci.2.2.2.2)
    (names : ∀ x ∈ g.autos, autoOK (targetOf g) (x.map swapRows) = true)
    (prior : k>0 → ∀ j < (g.levels (k-1)).1, Impossible g.mode (targetOf g) (k-1) (stateSet g (k-1) j).toFinset)
    (checked : nodeVerified g k i = true) : Impossible g.mode (targetOf g) k (stateSet g k i).toFinset := by
  simp only [nodeVerified,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.contains_eq_mem] at checked
  have hN := checked.1.1
  have hT : targetOf g ∉ stateSet g k i := by simpa [stateSet] using checked.1.2
  by_cases h0 : k=0
  · subst k
    intro t lo h
    have ht : t=0 := by omega
    subst t
    generalize he : (stateSet g 0 i).toFinset = S at h
    obtain ⟨hS,_⟩ := h
    exact hT (List.mem_toFinset.mp (by rw [he,hS]; exact Finset.mem_singleton_self _))
  apply node_sound (raw:=vars g.mask) samples _ hN hT _ _ (by simpa only [h0,if_false] using checked.2)
  · intro v hv
    apply decode_faithful _ _ _ _ _ (wires_faithful g) v
    exact (selectLive_sub _ _).subset hv
  · intro p hp
    obtain ⟨⟨a,b⟩,_,h⟩ := List.mem_filterMap.mp hp
    exact buildRule_sound g cols h
  · intro tag xs hx
    have e : ((g.index k tag).bind (linkedSet g (k-1)))=some xs := by simpa using hx
    obtain ⟨pair,_,h⟩ := Option.bind_eq_some_iff.mp e
    exact linkedSet_sound g _ names (prior (by omega)) h


def block (g : Forest) (k start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => nodeVerified g k (start+n) && block g k start n
theorem block_at {g k start n} (h : block g k start n=true) (j : Nat) (lo : start≤j) (hi : j<start+n) :
    nodeVerified g k j=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [block,Bool.and_eq_true] at h
    by_cases eq : j=start+n
    · simpa [eq] using h.1
    · exact ih h.2 (by omega)
theorem block_merge {g k start a b} (h : block g k start a=true)
    (h' : block g k (start+a) b=true) : block g k start (a+b)=true := by
  induction b with
  | zero => simpa using h
  | succ b ih =>
    simp only [block,Bool.and_eq_true] at h'
    simp only [Nat.add_succ,block,Bool.and_eq_true]
    exact ⟨by simpa [Nat.add_assoc] using h'.1,ih h'.2⟩

def checkedTables (g : Forest) (top : Nat) :=
  ∀ k ≤ top, block g k 0 (g.levels k).1 = true
def graphValid (g : Forest) (prior : Nat → Nat) :=
  (chartSamples g.mask (fun j => (g.samples j).1) == BitVec.allOnes 152) &&
  (chartSamples g.mask (fun j => (g.samples j).2) == 0) &&
  g.cols.all (fun c => colCheck g.mask c prior) &&
  g.autos.all (fun p => autoOK (targetOf g) (p.map swapRows))

theorem forest_all (g : Forest) (top : Nat) (prior : Nat → Nat)
    (lower : ∀ q, Lower g.mode (varsX q) (graphGoal q) (prior q))
    (geometry : graphValid g prior = true) (rows : checkedTables g top) :
    ∀ k ≤ top, ∀ i < (g.levels k).1, Impossible g.mode (targetOf g) k (stateSet g k i).toFinset := by
  simp only [graphValid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at geometry
  intro k
  induction k with
  | zero =>
    intro hk i hi
    apply nodeVerified_sound g 0 i (chart_pairs geometry.1.1.1 geometry.1.1.2)
      (fun x hx => col_sound _ prior lower (geometry.1.2 x hx)) geometry.2 (by omega)
    exact block_at (rows 0 hk) i (by omega) (by omega)
  | succ k ih =>
    intro hk i hi
    apply nodeVerified_sound g _ i (chart_pairs geometry.1.1.1 geometry.1.1.2)
      (fun x hx => col_sound _ prior lower (geometry.1.2 x hx)) geometry.2
      (fun _ => by simpa using ih (by omega))
    exact block_at (rows _ hk) i (by omega) (by omega)

def indexedRoot (g : Forest) (k i : Nat) (ws : List Sig) :=
  decide (i < (g.levels k).1) && sameWords (stateSet g k i) ws
theorem root_index {g top prior k i ws} (low : ∀ q, Lower g.mode (varsX q) (graphGoal q) (prior q))
    (geom : graphValid g prior = true) (blocks : checkedTables g top) (le : k ≤ top)
    (idx : indexedRoot g k i ws = true) : Impossible g.mode (targetOf g) k ws.toFinset := by
  simp only [indexedRoot,Bool.and_eq_true,decide_eq_true_eq] at idx
  rw [←sameWords_sound idx.2]
  exact forest_all g top prior low geom blocks _ le i idx.1

theorem lower_forest {g prior i hints} (low : ∀ q, Lower g.mode (varsX q) (graphGoal q) (prior q))
    (geom : graphValid g prior = true) (blocks : checkedTables g g.cap)
    (idx : indexedRoot g g.cap i (vars g.mask) = true) (hp : properB (targetOf g) = true)
    (ess : checkEssential (targetOf g) (vars g.mask) (graphPairs g.mask hints) = true)
    (all : (graphPairs g.mask hints).map Prod.fst = vars g.mask) :
    Lower g.mode (vars g.mask) (targetOf g) (g.cap+1) := by
  apply lower_impossible (proper_of _ hp) (essential_plain ess).1 (essential_plain ess).2 _ (root_index low geom blocks (Nat.le_refl _) idx)
  intro a ha
  apply essential_ok ess a
  rw [all]
  exact List.mem_toFinset.mpr ha

def Known (u : Bool) (entries : List (Nat × Nat)) := ∀ e ∈ entries, Lower u (varsX e.1) (graphGoal e.1) e.2
def extendKnown (old : List (Nat × Nat)) (L : Nat) (carries : List (Nat × List Nat)) :=
  carries.map (fun v => (v.1,L)) ++ old
theorem extend_ok {u old L m carries} (previous : Known u old)
    (main : Lower u (varsX m) (graphGoal m) L)
    (ok : carries.all (fun v => carryOK v.1 m v.2) = true) :
    Known u (extendKnown old L carries) := by
  intro e he
  rcases List.mem_append.mp he with hx | h
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    exact carry_of (List.all_eq_true.mp ok _ hv) main
  · exact previous e h
theorem baseKnown : Known true [] := by simp [Known]
theorem known_down {u es} (h : Known true es) : Known u es := fun e he => lower_down (h e he)
def lanePlace (v : Nat) (upper : Nat) := 2^153*upper+v
def combineLanes {α : Type} (f : α → Bits) : List α → Nat
  | [] => 0
  | x::xs => lanePlace (f x).toNat (combineLanes f xs)
def units : Nat → Nat
  | 0 => 0
  | n+1 => lanePlace 1 (units n)
theorem laneSmall (x : Bits) : x.toNat < 2^153 :=
  lt_trans x.isLt (by decide +kernel)
theorem place_and (a b : Bits) (u v : Nat) :
    lanePlace a.toNat u &&& lanePlace b.toNat v = lanePlace (a &&& b).toNat (u &&& v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lanePlace,Nat.testBit_and,Nat.testBit_two_pow_mul_add _ (laneSmall _)]
  by_cases h : i<153 <;> simp only [h,ite_true,ite_false,BitVec.toNat_and,Nat.testBit_and]
theorem place_or (a b : Bits) (u v : Nat) :
    lanePlace a.toNat u ||| lanePlace b.toNat v = lanePlace (a ||| b).toNat (u ||| v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lanePlace,Nat.testBit_or,Nat.testBit_two_pow_mul_add _ (laneSmall _)]
  by_cases h : i<153 <;> simp only [h,ite_true,ite_false,BitVec.toNat_or,Nat.testBit_or]
theorem place_xor (a b : Bits) (u v : Nat) :
    lanePlace a.toNat u ^^^ lanePlace b.toNat v = lanePlace (a ^^^ b).toNat (u ^^^ v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lanePlace,Nat.testBit_xor,Nat.testBit_two_pow_mul_add _ (laneSmall _)]
  by_cases h : i<153 <;> simp only [h,ite_true,ite_false,BitVec.toNat_xor,Nat.testBit_xor]
theorem lanes_and {α} (f g : α → Bits) (xs) :
    combineLanes f xs &&& combineLanes g xs = combineLanes (fun x => f x &&& g x) xs := by
  induction xs with
  | nil => simp [combineLanes]
  | cons a xs ih => simp only [combineLanes,place_and,ih]
theorem lanes_or {α} (f g : α → Bits) (xs) :
    combineLanes f xs ||| combineLanes g xs = combineLanes (fun x => f x ||| g x) xs := by
  induction xs with
  | nil => simp [combineLanes]
  | cons a xs ih => simp only [combineLanes,place_or,ih]
theorem lanes_xor {α} (f g : α → Bits) (xs) :
    combineLanes f xs ^^^ combineLanes g xs = combineLanes (fun x => f x ^^^ g x) xs := by
  induction xs with
  | nil => simp [combineLanes]
  | cons a xs ih => simp only [combineLanes,place_xor,ih]
def fullMarks (r packed : Nat) := ((packed+r) >>> 152) &&& r
theorem unit_bit (n i : Nat) (hi : i<n) : (units n).testBit (153*i) = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [units,lanePlace,Nat.testBit_two_pow_mul_add _ (by decide +kernel : 1 < 2^153)]
    cases i with
    | zero => simp
    | succ i =>
      have di : 153*(i+1)-153=153*i := by omega
      have ge : ¬153*(i+1)<153 := by omega
      simp only [ge,ite_false,di]
      exact ih _ (by omega)
set_option maxRecDepth 8192 in
theorem guardBit (a : Bits) : (a.toNat+1).testBit 152 = (a==BitVec.allOnes 152) := by
  by_cases h : a=BitVec.allOnes 152
  · subst a
    decide +kernel
  · have lim := a.isLt
    have ne : a.toNat ≠ 2^152-1 := by
      intro eq
      apply h
      apply BitVec.eq_of_toNat_eq
      simpa only [BitVec.toNat_allOnes] using eq
    have lt : a.toNat+1<2^152 := by omega
    rw [Nat.testBit_eq_false_of_lt lt]
    exact (beq_eq_false_iff_ne.mpr h).symm

set_option maxRecDepth 8192 in
theorem mark_at {α} (f : α → Bits) (xs : List α) (i : Nat) (hi : i<xs.length) :
    (fullMarks (units xs.length) (combineLanes f xs)).testBit (153*i) =
      (f xs[i]==BitVec.allOnes 152) := by
  simp only [fullMarks,Nat.testBit_and,Nat.testBit_shiftRight,unit_bit _ _ hi,Bool.and_true]
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    simp only [combineLanes,List.length_cons,units,lanePlace]
    have sum (u v x : Nat) : 2^153*u+x+(2^153*v+1)=2^153*(u+v)+(x+1) := by omega
    rw [sum,Nat.testBit_two_pow_mul_add _ (show (f a).toNat+1<2^153 from by have := (f a).isLt; omega)]
    have hi' : i < xs.length+1 := hi
    cases i with
    | zero => simpa using guardBit (f a)
    | succ i =>
      have ge : ¬153*(i+1)+152<153 := by omega
      have di : 153*(i+1)+152-153=153*i+152 := by omega
      simp only [ge,ite_false,di,List.getElem_cons_succ]
      apply ih i (by omega)


abbrev PackedSig := Nat × Nat
abbrev PackedCov := Nat × Nat × Nat

def packedSig {α} (s : α → Signals) (xs : List α) : PackedSig :=
  (combineLanes (fun x => (s x).1) xs,combineLanes (fun x => (s x).2) xs)
def packedCov {α} (c : α → Cov) (xs : List α) : PackedCov :=
  (combineLanes (fun x => (c x).1) xs,combineLanes (fun x => (c x).2.1) xs,
   combineLanes (fun x => (c x).2.2) xs)
def packedColumn (d : Bool) (a : PackedSig) :=
  if d then a.1 ^^^ (a.1 &&& a.2) else a.1 ^^^ a.2

theorem xor_meet (a b : Bits) : a ^^^ (a &&& b) = a &&& ~~~b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

theorem packed_column {α} (s : α → Signals) (xs : List α) (d : Bool) :
    packedColumn d (packedSig s xs) = combineLanes (fun x => column d (s x)) xs := by
  cases d <;> simp only [packedColumn,packedSig,column,Bool.false_eq_true,ite_false,ite_true,lanes_and,lanes_xor,xor_meet]

def packedOp (op : Nat) (a b : PackedSig) : PackedSig :=
  if op=0 then (a.1 &&& b.1,a.2 &&& b.2) else if op=1 then (a.1 ||| b.1,a.2 ||| b.2)
  else if op=2 then (a.1 ^^^ (a.1 &&& b.1),a.2 ^^^ (a.2 &&& b.2))
  else (b.1 ^^^ (b.1 &&& a.1),b.2 ^^^ (b.2 &&& a.2))
theorem packed_op {α} (a b : α → Decor) (xs : List α) (op : Nat) :
    packedOp op (packedSig (fun x => (a x).2) xs) (packedSig (fun x => (b x).2) xs) =
    packedSig (fun x => (dbin op (a x) (b x)).2) xs := by
  by_cases h0 : op=0
  · simp only [packedOp,h0,ite_true,packedSig,lanes_and,dbin,bv]
  by_cases h1 : op=1
  · simp [packedOp,h1,packedSig,lanes_or,dbin,bv]
  by_cases h2 : op=2
  · simp [packedOp,h2,packedSig,lanes_and,lanes_xor,xor_meet,dbin,bv]
  · have e (x y : Bits) : ~~~x &&& y = y &&& ~~~x := BitVec.and_comm _ _
    simp only [packedOp,h0,h1,h2,ite_false,packedSig,lanes_and,lanes_xor,xor_meet,dbin,bv,e]

def takePacked (c : PackedCov) (a b : Nat) (ka kb : Bool) :=
  let without1 := fun w => c.1 ^^^ (c.1 &&& (c.2.1 &&& w))
  let without2 := c.1 ^^^ (c.1 &&& ((c.2.1 &&& (a ||| b)) ||| (c.2.2 &&& (a &&& b))))
  if ka then (if kb then c.1 else without1 b)
  else if kb then without1 a else without2

theorem takePacked_ok {α} (c : α → Cov) (a b : α → Bits) (xs : List α) (ka kb : Bool) :
    takePacked (packedCov c xs) (combineLanes a xs) (combineLanes b xs) ka kb =
    combineLanes (fun x => restCov (c x) (a x) (b x) ka kb) xs := by
  cases ka <;> cases kb <;>
    simp only [takePacked,packedCov,lanes_and,lanes_or,lanes_xor,xor_meet,restCov,takeOne,takeTwo,
      Bool.false_eq_true,ite_false,ite_true]

def contextWire (c : NodeContext) (i : Nat) := c.2.2.1.getD i defaultDecor
def checkAt (c : NodeContext) (i j op : Nat) (ka kb : Bool) :=
  let a := contextWire c i
  let b := contextWire c j
  evalMove c op a b (dbin op a b) ka kb
def combField (c : NodeContext) (d ka kb : Bool) (op i j : Nat) :=
  let a := contextWire c i
  let b := contextWire c j
  restCov c.2.2.2.1.1 (column d a.2) (column d b.2) ka kb |||
    column d (dbin op a b).2

def onMarks {α : Type} (f : α → Bool) (mask : Nat) : List α → Bool
  | [] => true
  | x::xs => if mask=0 then true else
    ((mask &&& 1 == 0) || f x) && onMarks f (mask >>> 153) xs
theorem marked_ok {α} (f : α → Bool) (mask : Nat) (xs : List α) (i : Nat) (hi : i<xs.length)
    (bitOn : mask.testBit (153*i)=true) (ok : onMarks f mask xs=true) : f xs[i]=true := by
  induction xs generalizing mask i with
  | nil => simp at hi
  | cons x xs ih =>
    have ne : mask≠0 := by intro e; simp [e] at bitOn
    simp only [onMarks,ne,ite_false,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
    cases i with
    | zero =>
      have nonzero : mask &&& 1 ≠ 0 := by
        intro he
        have at0 := congrArg (fun n : Nat => n.testBit 0) he
        simp only [Nat.testBit_and] at at0
        change mask.testBit 0=true at bitOn
        simp [bitOn] at at0
      exact ok.1.resolve_left nonzero
    | succ i =>
      apply ih (mask:=mask >>> 153) (i:=i) (by simpa using hi) _ ok.2
      simpa only [Nat.testBit_shiftRight,Nat.mul_succ,Nat.add_comm] using bitOn

abbrev Batch := Nat × Nat × Nat × List PackedSig × PackedCov
def makeBatch (k n : Nat) (xs : List NodeContext) : Batch :=
  (k,n,units xs.length,(List.range n).map (fun i => packedSig (fun c => (contextWire c i).2) xs),
    packedCov (fun c => c.2.2.2.1.1) xs)
def laneWire (b : Batch) (i : Nat) := b.2.2.2.1.getD i (0,0)
theorem laneWire_at (k n) (xs) {i : Nat} (h : i<n) :
    laneWire (makeBatch k n xs) i = packedSig (fun c => (contextWire c i).2) xs := by
  simp [laneWire,makeBatch,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,h]

theorem masked_comp (d x : Sig) : masked d (neg x) = d ^^^ masked d x := by
  apply bit_ext
  intro r
  simp only [masked,neg,bit,BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_xor,r.isLt,decide_true,Bool.true_and]
  cases d.getLsbD r.val <;> cases x.getLsbD r.val <;> rfl
def constantLoss (p : Decor → Bool) (a : Decor) (keep : Bool) :=
  if keep then 0 else (p a).toNat
theorem lossBound (p : Decor → Bool) (ws : List Decor) (a : Decor) (keep : Bool) :
    ws.countP p ≤ (delOne ws a keep).countP p + constantLoss p a keep := by
  cases keep
  · simp only [delOne,Bool.false_eq_true,ite_false,constantLoss,List.countP_erase]
    split
    next h => simp [h.2]; omega
    next => omega
  · simp [delOne,constantLoss]

theorem keptCount (p : Decor → Bool) (ws : List Decor) (a b : Decor) (ka kb : Bool) :
    ws.countP p - constantLoss p a ka - constantLoss p b kb ≤
    (delTwo ws a b ka kb).countP p := by
  have h1 := lossBound p ws a ka
  have h2 := lossBound p (delOne ws a ka) b kb
  simp only [delTwo]
  omega

noncomputable def force {β : Type} (n : Nat) (f : Nat → β) : β := Nat.rec (f 0) (fun k _ => f (Nat.succ k)) n
theorem force_eq {β : Type} (n : Nat) (f : Nat → β) : force n f = f n := by cases n <;> rfl
noncomputable def forceMap {α β : Type} (f : α → Nat) (l : List α) : (List Nat → β) → β :=
  List.rec (fun k => k []) (fun a _ ih k => force (f a) fun x => ih fun xs => k (x::xs)) l
theorem forceMap_eq {α β : Type} (f : α → Nat) (l : List α) (k : List Nat → β) : forceMap f l k = k (l.map f) := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    change force (f a) (fun x => forceMap f l fun xs => k (x::xs)) = _
    rw [force_eq,ih]
    rfl
def nmask (d : Nat) (a : Sig) : Nat := Nat.land a.toNat d
noncomputable def anyEq (m : Nat) (l : List Nat) : Bool := List.rec false (fun v _ ih => or (Nat.beq m v) ih) l
def nconst (d m : Nat) : Bool := or (Nat.beq m 0) (Nat.beq m d)
noncomputable def navail (u : Bool) (d : Nat) (pm : List Nat) (m : Nat) : Bool :=
  or (or (nconst d m) (anyEq m pm)) (and u (anyEq (Nat.xor d m) pm))
theorem nmask_eq (d a : Sig) : nmask d.toNat a = (masked d a).toNat := (BitVec.toNat_and _ _).symm
theorem beq_toNat (a b : Sig) : Nat.beq a.toNat b.toNat = (a==b) := by
  rw [Bool.eq_iff_iff,Nat.beq_eq,beq_iff_eq]
  exact BitVec.toNat_inj
theorem nconst_eq (d a : Sig) : nconst d.toNat (nmask d.toNat a) = isMaskedConstant d a := by
  rw [nmask_eq]
  have e : Nat.beq (masked d a).toNat 0 = (masked d a == zero) := by
    have z0 : zero.toNat=0 := by simp [zero]
    rw [←beq_toNat,z0]
  rw [nconst,e,beq_toNat]
  rfl
theorem anyEq_eq (x d : Sig) (pool : List Sig) : anyEq x.toNat (pool.map (nmask d.toNat)) = (pool.map (masked d)).any (fun v => v==x) := by
  induction pool with
  | nil => rfl
  | cons a l ih =>
    change or (Nat.beq x.toNat (nmask d.toNat a)) (anyEq x.toNat (l.map (nmask d.toNat))) = _
    rw [ih,nmask_eq,beq_toNat,List.map_cons,List.any_cons,Bool.beq_comm]
theorem navail_eq (u : Bool) (d a : Sig) (pool : List Sig) :
    navail u d.toNat (pool.map (nmask d.toNat)) (nmask d.toNat a) = availableB u d pool a := by
  have x : Nat.xor d.toNat (masked d a).toNat = (masked d (neg a)).toNat := by
    rw [masked_comp]
    exact (BitVec.toNat_xor _ _).symm
  rw [navail,nconst_eq,nmask_eq,x,anyEq_eq,anyEq_eq]
  simp only [availableB,isMaskedConstant]
def unav (u : Bool) (p : BoundPool) (w : Decor) : Nat := cond (availableB u p.domain p.wires w.1) 0 1
def slowCost (u : Bool) (p : BoundPool) (ws : List Decor) (k : Nat) (a b : Decor) (op : Nat) (ka kb : Bool) : Bool :=
  let const := fun w : Decor => isMaskedConstant p.domain w.1
  let z := bin op a.1 b.1
  let cm := ws.countP const - constantLoss const a ka - constantLoss const b kb + (isMaskedConstant p.domain z).toNat
  (((ws.map (unav u p)).sum == cond ka 0 (unav u p a) + cond kb 0 (unav u p b)) &&
    decide (k+p.paid+(!availableB u p.domain p.wires z).toNat < p.bound+cm)) &&
    (availableB u p.domain p.wires z || (availableB u p.domain p.wires a.1 && availableB u p.domain p.wires b.1))
def zN (op x y : Nat) : Nat := cond (Nat.beq op 0) (Nat.land x y) (cond (Nat.beq op 1) (Nat.lor x y)
  (cond (Nat.beq op 2) (Nat.xor x (Nat.land x y)) (Nat.xor y (Nat.land x y))))
theorem zN_eq (op : Nat) (d a b : Sig) : zN op (nmask d.toNat a) (nmask d.toNat b) = nmask d.toNat (bin op a b) := by
  have tn (x y : Sig) : Nat.land x.toNat y.toNat = (x &&& y).toNat := (BitVec.toNat_and x y).symm
  have tx (x y : Sig) : Nat.xor x.toNat y.toNat = (x ^^^ y).toNat := (BitVec.toNat_xor x y).symm
  have tor (x y : Sig) : Nat.lor x.toNat y.toNat = (x ||| y).toNat := (BitVec.toNat_or x y).symm
  simp only [nmask_eq]
  unfold zN
  by_cases h0 : op=0
  · subst h0
    change Nat.land _ _ = _
    rw [tn]
    congr 1
    apply bit_ext
    intro r
    simp only [masked,bin,bit,ite_true,BitVec.getLsbD_and]
    cases a.getLsbD r.val <;> cases b.getLsbD r.val <;> cases d.getLsbD r.val <;> rfl
  by_cases h1 : op=1
  · subst h1
    change Nat.lor _ _ = _
    rw [tor]
    congr 1
    apply bit_ext
    intro r
    simp only [masked,bin,bit,Nat.one_ne_zero,ite_true,ite_false,BitVec.getLsbD_and,BitVec.getLsbD_or]
    cases a.getLsbD r.val <;> cases b.getLsbD r.val <;> cases d.getLsbD r.val <;> rfl
  have e0 : Nat.beq op 0=false := Bool.eq_false_iff.mpr (fun h => h0 (Nat.eq_of_beq_eq_true h))
  have e1 : Nat.beq op 1=false := Bool.eq_false_iff.mpr (fun h => h1 (Nat.eq_of_beq_eq_true h))
  by_cases h2 : op=2
  · subst h2
    change Nat.xor _ (Nat.land _ _) = _
    rw [tn,tx]
    congr 1
    apply bit_ext
    intro r
    simp only [masked,bin,bit,OfNat.ofNat_ne_zero,OfNat.ofNat_ne_one,ite_true,ite_false,BitVec.getLsbD_and,BitVec.getLsbD_xor,BitVec.getLsbD_not,r.isLt,decide_true,Bool.true_and]
    cases a.getLsbD r.val <;> cases b.getLsbD r.val <;> cases d.getLsbD r.val <;> rfl
  have e2 : Nat.beq op 2=false := Bool.eq_false_iff.mpr (fun h => h2 (Nat.eq_of_beq_eq_true h))
  rw [e0,e1,e2]
  change Nat.xor _ (Nat.land _ _) = _
  rw [tn,tx]
  congr 1
  apply bit_ext
  intro r
  simp only [masked,bin,bit,h0,h1,h2,ite_false,BitVec.getLsbD_and,BitVec.getLsbD_xor,BitVec.getLsbD_not,r.isLt,decide_true,Bool.true_and]
  cases a.getLsbD r.val <;> cases b.getLsbD r.val <;> cases d.getLsbD r.val <;> rfl
def nloss (d x : Nat) (keep : Bool) : Nat := cond keep 0 (cond (nconst d x) 1 0)
theorem nloss_eq (d : Sig) (a : Decor) (keep : Bool) :
    nloss d.toNat (nmask d.toNat a.1) keep = constantLoss (fun w : Decor => isMaskedConstant d w.1) a keep := by
  rw [nloss,nconst_eq,constantLoss]
  cases keep
  · cases isMaskedConstant d a.1 <;> rfl
  · rfl
abbrev QS := Nat × Nat × Nat × Nat × Nat × List Nat × List Nat × Bool
noncomputable def quickSpec (u : Bool) (k : Nat) (ws : List Decor) (p : BoundPool) : QS :=
  let d := p.domain.toNat
  let ms := ws.map (fun w : Decor => nmask d w.1)
  (d,ms.countP (nconst d),p.bound,Nat.add k p.paid,(ms.map fun m => cond (navail u d (p.wires.map (nmask d)) m) 0 1).sum,ms,p.wires.map (nmask d),u)
noncomputable def forceBool {β : Type} (b : Bool) (f : Bool → β) : β := Bool.rec (f false) (f true) b
noncomputable def forcePool {β : Type} (u : Bool) (k : Nat) (ws : List Decor) (p : BoundPool) (f : QS → β) : β :=
  force p.domain.toNat fun d => forceMap (nmask d) p.wires fun pm => forceMap (fun w : Decor => nmask d w.1) ws fun ms =>
  force (ms.countP (nconst d)) fun c => force p.bound fun l => force (Nat.add k p.paid) fun t =>
  force (ms.map fun m => cond (navail u d pm m) 0 1).sum fun v => forceBool u fun u => f (d,c,l,t,v,ms,pm,u)
theorem forcePool_eq {β : Type} (u k ws p) (f : QS → β) : forcePool u k ws p f = f (quickSpec u k ws p) := by
  have e (b : Bool) (f : Bool → β) : forceBool b f = f b := by cases b <;> rfl
  simp only [forcePool,force_eq,forceMap_eq,e]
  rfl
noncomputable def forcePools {β : Type} (u : Bool) (k : Nat) (ws : List Decor) (ps : List BoundPool) : (List QS → β) → β :=
  List.rec (fun f => f []) (fun p _ ih f => forcePool u k ws p fun q => ih fun qs => f (q::qs)) ps
theorem forcePools_eq {β : Type} (u k ws ps) (f : List QS → β) : forcePools u k ws ps f = f (ps.map (quickSpec u k ws)) := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    change forcePool u k ws p (fun q => forcePools u k ws ps fun qs => f (q::qs)) = _
    rw [forcePool_eq,ih]
    rfl
def kwN (v : Nat) : Nat :=
  let n := v % 2305843009213693921
  (n*(n+971)) % 2305843009213693921
abbrev Lane := NodeContext × Nat × Nat × List QS × List Nat × Nat
noncomputable def laneOf (c : NodeContext) : Lane :=
  let ws := c.2.2.1.map (fun w : Decor => w.1.toNat)
  (c,c.2.2.1.length,cond c.2.2.2.1.2 4 2,c.2.2.2.2.1.map (quickSpec c.2.2.2.1.2 (c.1-1) c.2.2.1),ws,(ws.map kwN).sum)
noncomputable def forceLanes {β : Type} (cs : List NodeContext) : (List Lane → β) → β :=
  List.rec (fun f => f []) (fun c _ ih f => force c.2.2.1.length fun n => force (cond c.2.2.2.1.2 4 2) fun l =>
    forceMap (fun w : Decor => w.1.toNat) c.2.2.1 fun ws => force (ws.map kwN).sum fun t =>
    forcePools c.2.2.2.1.2 (c.1-1) c.2.2.1 c.2.2.2.2.1 fun qs => ih fun ys => f ((c,n,l,qs,ws,t)::ys)) cs
theorem forceLanes_eq {β : Type} (cs) (f : List Lane → β) : forceLanes cs f = f (cs.map laneOf) := by
  induction cs generalizing f with
  | nil => rfl
  | cons c cs ih =>
    change force c.2.2.1.length (fun n => force (cond c.2.2.2.1.2 4 2) fun l =>
      forceMap (fun w : Decor => w.1.toNat) c.2.2.1 fun ws => force (ws.map kwN).sum fun t =>
      forcePools c.2.2.2.1.2 (c.1-1) c.2.2.1 c.2.2.2.2.1 fun qs => forceLanes cs fun ys => f ((c,n,l,qs,ws,t)::ys)) = _
    rw [force_eq,force_eq,forceMap_eq,force_eq,forcePools_eq,ih]
    rfl
noncomputable def fastCost (s : QS) (i j op : Nat) (ka kb : Bool) : Bool :=
  force (s.2.2.2.2.2.1.getD i 0) fun x => force (s.2.2.2.2.2.1.getD j 0) fun y =>
  let av := navail s.2.2.2.2.2.2.2 s.1 s.2.2.2.2.2.2.1
  let hi := Nat.add s.2.2.1 (Nat.sub (Nat.sub s.2.1 (nloss s.1 x ka)) (nloss s.1 y kb))
  let lo := s.2.2.2.1
  and (Nat.beq s.2.2.2.2.1 (Nat.add (cond ka 0 (cond (av x) 0 1)) (cond kb 0 (cond (av y) 0 1))))
  (cond (Nat.ble (Nat.succ lo) hi)
    (force (zN op x y) fun z => or (av z) (and (Nat.ble (Nat.add lo 2) hi) (and (av x) (av y))))
    (cond (Nat.ble lo hi) (nconst s.1 (zN op x y)) false))
theorem spec_get {d : Nat} (ws : List Decor) (i : Nat) (hd : nmask d zero=0) :
    (ws.map (fun w : Decor => nmask d w.1)).getD i 0 = nmask d (ws.getD i defaultDecor).1 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases ws[i]? with
  | none => exact hd.symm
  | some v => rfl
theorem fast_slow {u k p ws i j op ka kb} (h : fastCost (quickSpec u k ws p) i j op ka kb=true) :
    slowCost u p ws k (ws.getD i defaultDecor) (ws.getD j defaultDecor) op ka kb=true := by
  have z0 : nmask p.domain.toNat zero=0 := by
    have : zero.toNat=0 := by simp [zero]
    simp [nmask,this]
  have su : (((ws.map (fun w : Decor => nmask p.domain.toNat w.1)).map fun m => cond (navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat)) m) 0 1).sum) =
      (ws.map (unav u p)).sum := by
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left ?_)
    intro w _
    change cond (navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat)) (nmask p.domain.toNat w.1)) 0 1 = _
    rw [navail_eq]
    rfl
  simp only [fastCost,quickSpec,force_eq,spec_get _ _ z0,su,List.countP_map,Function.comp_def,nconst_eq] at h
  generalize ws.getD i defaultDecor=a at h ⊢
  generalize ws.getD j defaultDecor=b at h ⊢
  replace h : and (Nat.beq (ws.map (unav u p)).sum (Nat.add (cond ka 0 (cond ((navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat))) (nmask p.domain.toNat a.1)) 0 1)) (cond kb 0 (cond ((navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat))) (nmask p.domain.toNat b.1)) 0 1))))
   (cond (Nat.ble (Nat.succ (Nat.add k p.paid)) (Nat.add p.bound (Nat.sub (Nat.sub (ws.countP (fun w : Decor => isMaskedConstant p.domain w.1)) (nloss p.domain.toNat (nmask p.domain.toNat a.1) ka)) (nloss p.domain.toNat (nmask p.domain.toNat b.1) kb))))
    (or ((navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat))) (zN op (nmask p.domain.toNat a.1) (nmask p.domain.toNat b.1))) (and (Nat.ble (Nat.add (Nat.add k p.paid) 2) (Nat.add p.bound (Nat.sub (Nat.sub (ws.countP (fun w : Decor => isMaskedConstant p.domain w.1)) (nloss p.domain.toNat (nmask p.domain.toNat a.1) ka)) (nloss p.domain.toNat (nmask p.domain.toNat b.1) kb)))) (and ((navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat))) (nmask p.domain.toNat a.1)) ((navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat))) (nmask p.domain.toNat b.1)))))
    (cond (Nat.ble (Nat.add k p.paid) (Nat.add p.bound (Nat.sub (Nat.sub (ws.countP (fun w : Decor => isMaskedConstant p.domain w.1)) (nloss p.domain.toNat (nmask p.domain.toNat a.1) ka)) (nloss p.domain.toNat (nmask p.domain.toNat b.1) kb)))) (nconst p.domain.toNat (zN op (nmask p.domain.toNat a.1) (nmask p.domain.toNat b.1))) false)) = true := h
  rw [zN_eq,nconst_eq,navail_eq,navail_eq,navail_eq,nloss_eq,nloss_eq] at h
  have ca : isMaskedConstant p.domain (bin op a.1 b.1)=true → availableB u p.domain p.wires (bin op a.1 b.1)=true := by
    intro zc
    simp only [availableB,isMaskedConstant,Bool.or_eq_true] at zc ⊢
    exact Or.inl (Or.inl zc)
  simp only [Nat.add_eq,Nat.sub_eq,Nat.succ_eq_add_one,Bool.and_eq_true,Nat.beq_eq] at h
  obtain ⟨hu,h⟩ := h
  simp only [slowCost,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  refine ⟨⟨hu,?_⟩,?_⟩
  all_goals
    generalize ws.countP (fun w => isMaskedConstant p.domain w.1) - constantLoss (fun w : Decor => isMaskedConstant p.domain w.1) a ka -
      constantLoss (fun w : Decor => isMaskedConstant p.domain w.1) b kb = c at h ⊢
    generalize isMaskedConstant p.domain (bin op a.1 b.1)=r at h ca ⊢
    generalize availableB u p.domain p.wires (bin op a.1 b.1)=q at h ca ⊢
    cases h1 : Nat.ble (k+p.paid+1) (p.bound+c)
    · rw [h1] at h
      cases h2 : Nat.ble (k+p.paid) (p.bound+c)
      · simp [h2] at h
      · have := Nat.ble_eq.mp h2
        simp only [h2,cond_true,cond_false] at h
        subst h
        rw [ca rfl]
        simp <;> omega
    · rw [h1] at h
      have l1 := Nat.ble_eq.mp h1
      simp only [cond_true,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at h
      rcases h with rfl | ⟨l2,ha,hb⟩
      · simp <;> omega
      · first
        | (have : (!q).toNat ≤ 1 := Bool.toNat_le _
           omega)
        | simp [ha,hb]

theorem anyEq_iff (m : Nat) (l : List Nat) : anyEq m l=true ↔ m ∈ l := by
  induction l with
  | nil => simp [anyEq]
  | cons a l ih =>
    change or (Nat.beq m a) (anyEq m l)=true ↔ _
    rw [Bool.or_eq_true,ih,Nat.beq_eq,List.mem_cons]
noncomputable def linkAt (fl : Nat → Option (List Nat)) (l : Lane) (i j op : Nat) (ka kb : Bool) : Bool :=
  force (l.2.2.2.2.1.getD i 0) fun x => force (l.2.2.2.2.1.getD j 0) fun y => force (zN op x y) fun z =>
  Option.rec false (fun ys => forceMap (fun v => v) ys fun ys =>
    and (anyEq z ys) (and (l.2.2.2.2.1.all fun v => or (and (not ka) (Nat.beq v x)) (or (and (not kb) (Nat.beq v y)) (anyEq v ys)))
      (ys.all fun v => or (Nat.beq v z) (and (and (or ka (not (Nat.beq v x))) (or kb (not (Nat.beq v y)))) (anyEq v l.2.2.2.2.1)))))
    (fl (Nat.add (kwN z) (Nat.sub (Nat.sub l.2.2.2.2.2 (cond ka 0 (kwN x))) (cond kb 0 (kwN y)))))
theorem keySet_sum (xs : List Sig) : keySet xs = (xs.map keyWord).sum := by
  have go (a : Nat) : xs.foldl (fun v x => v+keyWord x) a = a+(xs.map keyWord).sum := by
    induction xs generalizing a with
    | nil => rfl
    | cons x xs ih => rw [List.foldl_cons,ih,List.map_cons,List.sum_cons,Nat.add_assoc]
  exact (go 0).trans (Nat.zero_add _)
theorem delTwo_sum (f : Decor → Nat) {ws : List Decor} {a b : Decor} (ha : a ∈ ws) (hb : b ∈ ws) (ne : a≠b) (ka kb : Bool) :
    ((delTwo ws a b ka kb).map f).sum = (ws.map f).sum - (cond ka 0 (f a)) - (cond kb 0 (f b)) := by
  have er {l : List Decor} {x : Decor} (hx : x ∈ l) : (l.map f).sum = f x + ((l.erase x).map f).sum := by
    have := ((List.perm_cons_erase hx).map f).sum_eq
    rwa [List.map_cons,List.sum_cons] at this
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm ne)).mpr hb
  have e1 := er ha
  have e2 := er hb
  have e3 := er hm
  cases ka <;> cases kb <;> simp only [delTwo,delOne,Bool.false_eq_true,ite_true,ite_false,cond_true,cond_false] <;> omega
theorem fastCost_good {u p k ws a b op ka kb} (ha : a∈ws) (hb : b∈ws) (ne : a≠b) (al : allowedB u op=true)
    (h : slowCost u p ws k a b op ka kb=true) :
    scalarPoolCut u p k ((delTwo ws a b ka kb).map Prod.fst) (movedChoice op a b)=true := by
  let const := fun w : Decor => isMaskedConstant p.domain w.1
  let z := bin op a.1 b.1
  let rest := delTwo ws a b ka kb
  have ck := keptCount const ws a b ka kb
  change ws.countP const - constantLoss const a ka - constantLoss const b kb ≤ rest.countP const at ck
  simp only [slowCost,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨hu,hc⟩,hz⟩ := h
  have sum := delTwo_sum (unav u p) ha hb ne ka kb
  rw [hu] at sum
  have zs : ((delTwo ws a b ka kb).map (unav u p)).sum=0 := by omega
  have hs : (rest.map Prod.fst).all (availableB u p.domain p.wires)=true := by
    apply List.all_eq_true.mpr
    intro _ hm
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
    have v := List.sum_eq_zero_iff.mp zs _ (List.mem_map_of_mem hw)
    cases e : availableB u p.domain p.wires w.1
    · simp [unav,e] at v
    · rfl
  have opOK : (!(!availableB u p.domain p.wires z) || choiceOK u p.domain p.wires (movedChoice op a b))=true := by
    simp only [Bool.or_eq_true,Bool.and_eq_true] at hz
    rcases hz with hz | ⟨x,y⟩
    · simp [z,hz]
    · simp [choiceOK,movedChoice,x,y,al]
  change k+p.paid+(!availableB u p.domain p.wires z).toNat < p.bound+(ws.countP const - constantLoss const a ka -
        constantLoss const b kb+(isMaskedConstant p.domain z).toNat) at hc
  dsimp only [rest] at hs
  have ez : choiceVal (movedChoice op a b)=z := rfl
  simp only [scalarPoolCut,ez,hs,opOK,Bool.and_true,decide_eq_true_eq,List.countP_cons,
      List.countP_map,Function.comp_def]
  change k+p.paid+(!availableB u p.domain p.wires z).toNat <
      p.bound+(rest.countP const + if isMaskedConstant p.domain z then 1 else 0)
  cases hc' : isMaskedConstant p.domain z <;> simp [hc'] at hc ⊢ <;> omega

theorem zN_full (op : Nat) (a b : Sig) : zN op a.toNat b.toNat = (bin op a b).toNat := by
  have e (v : Sig) : nmask one.toNat v = v.toNat := by
    rw [nmask_eq]
    congr 1
    exact BitVec.and_allOnes
  have := zN_eq op one a b
  rwa [e,e,e] at this
theorem getW (ws : List Decor) (i : Nat) :
    (ws.map (fun w : Decor => w.1.toNat)).getD i 0 = (ws.getD i defaultDecor).1.toNat := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases ws[i]? with
  | none =>
    have z0 : zero.toNat=0 := by simp [zero]
    exact z0.symm
  | some v => rfl
theorem wire_ne {c : NodeContext} {i j} (nd : (c.2.2.1.map Prod.fst).Nodup)
    (hi : i<c.2.2.1.length) (hj : j<c.2.2.1.length) (hij : i≠j) : (contextWire c i).1 ≠ (contextWire c j).1 := by
  have gi : contextWire c i = c.2.2.1[i] := by simp [contextWire,List.getD_eq_getElem?_getD,hi]
  have gj : contextWire c j = c.2.2.1[j] := by simp [contextWire,List.getD_eq_getElem?_getD,hj]
  rw [gi,gj]
  intro e
  apply hij
  apply (List.Nodup.getElem_inj_iff nd (hi:=by simpa using hi) (hj:=by simpa using hj)).mp
  simpa using e
theorem link_sound {c : NodeContext} {fl i j op ka kb} (nd : (c.2.2.1.map Prod.fst).Nodup)
    (hfl : ∀ tag ys, fl tag=some ys → ∃ xs ∈ c.2.2.2.2.2 tag, ys=xs.map BitVec.toNat)
    (hi : i<c.2.2.1.length) (hj : j<c.2.2.1.length) (hij : i≠j) (h : linkAt fl (laneOf c) i j op ka kb=true) :
    (c.2.2.2.2.2 (keySet (choiceVal (movedChoice op (contextWire c i) (contextWire c j)) ::
      (delTwo c.2.2.1 (contextWire c i) (contextWire c j) ka kb).map Prod.fst))).any (sameWords
      (choiceVal (movedChoice op (contextWire c i) (contextWire c j)) ::
      (delTwo c.2.2.1 (contextWire c i) (contextWire c j) ka kb).map Prod.fst))=true := by
  have mem (t) (ht : t<c.2.2.1.length) : contextWire c t ∈ c.2.2.1 := by
    simp [contextWire,List.getD_eq_getElem?_getD,ht]
  have hne := wire_ne nd hi hj hij
  have ha := mem i hi
  have hb := mem j hj
  have hab : contextWire c i ≠ contextWire c j := fun e => hne (congrArg Prod.fst e)
  have kv (v : Sig) := kept_value nd ha hb ka kb v
  have sum := delTwo_sum (fun w : Decor => keyWord w.1) ha hb hab ka kb
  have wi : contextWire c i = c.2.2.1.getD i defaultDecor := rfl
  have wj : contextWire c j = c.2.2.1.getD j defaultDecor := rfl
  simp only [linkAt,laneOf,force_eq,getW,←wi,←wj,zN_full] at h
  generalize contextWire c i=a at *
  generalize contextWire c j=b at *
  change Option.rec false _ (fl (keyWord (bin op a.1 b.1)+(((c.2.2.1.map (fun w : Decor => w.1.toNat)).map kwN).sum -
    (cond ka 0 (keyWord a.1)) - (cond kb 0 (keyWord b.1)))))=true at h
  have tot : ((c.2.2.1.map (fun w : Decor => w.1.toNat)).map kwN).sum = (c.2.2.1.map (fun w : Decor => keyWord w.1)).sum := by
    rw [List.map_map]
    rfl
  rw [tot,←sum] at h
  have tag : keySet (choiceVal (movedChoice op a b) :: (delTwo c.2.2.1 a b ka kb).map Prod.fst) =
      keyWord (bin op a.1 b.1)+((delTwo c.2.2.1 a b ka kb).map (fun w : Decor => keyWord w.1)).sum := by
    rw [keySet_sum,List.map_cons,List.sum_cons,List.map_map]
    rfl
  rw [←tag] at h
  generalize keySet (choiceVal (movedChoice op a b) :: (delTwo c.2.2.1 a b ka kb).map Prod.fst)=t at h ⊢
  cases hf : fl t with
  | none => simp [hf] at h
  | some ys =>
    obtain ⟨xs,hx,rfl⟩ := hfl t ys hf
    rw [hf] at h
    simp only [forceMap_eq,List.map_id',Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,anyEq_iff,Nat.beq_eq,Bool.not_eq_true'] at h
    obtain ⟨h1,h2,h3⟩ := h
    have back {v : Sig} (hv : v.toNat ∈ xs.map BitVec.toNat) : v ∈ xs := by
      obtain ⟨w,hw,e⟩ := List.mem_map.mp hv
      exact BitVec.toNat_inj.mp e ▸ hw
    apply List.any_eq_true.mpr
    refine ⟨xs,hx,?_⟩
    simp only [sameWords,Bool.and_eq_true,List.all_eq_true,List.contains_eq_mem,decide_eq_true_eq]
    constructor
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact back h1
      · obtain ⟨hw,va,vb⟩ := (kv v).mp hv
        obtain ⟨w,hm,rfl⟩ := List.mem_map.mp hw
        rcases h2 _ (List.mem_map_of_mem hm) with ⟨x,y⟩ | ⟨x,y⟩ | x
        · rcases va with va | va
          · exact absurd (BitVec.toNat_inj.mp y) va
          · simp [va] at x
        · rcases vb with vb | vb
          · exact absurd (BitVec.toNat_inj.mp y) vb
          · simp [vb] at x
        · exact back x
    · intro v hv
      rcases h3 _ (List.mem_map_of_mem hv) with x | ⟨⟨x,y⟩,m⟩
      · exact List.mem_cons.mpr (Or.inl (BitVec.toNat_inj.mp x))
      · refine List.mem_cons_of_mem _ ((kv v).mpr ⟨?_,?_,?_⟩)
        · obtain ⟨w,hw,e⟩ := List.mem_map.mp m
          exact BitVec.toNat_inj.mp e ▸ List.mem_map_of_mem hw
        · rcases x with x | x
          · exact Or.inr x
          · refine Or.inl fun e => ?_
            subst e
            simp at x
        · rcases y with x | x
          · exact Or.inr x
          · refine Or.inl fun e => ?_
            subst e
            simp at x
noncomputable def fallbackAt (fl : Nat → Option (List Nat)) (l : Lane) (i j op : Nat) (ka kb : Bool) : Bool :=
  or (and (and (Nat.ble (Nat.succ i) l.2.1) (and (Nat.ble (Nat.succ j) l.2.1) (and (Nat.ble (Nat.succ op) l.2.2.1) (not (Nat.beq i j)))))
    (or (l.2.2.2.1.any fun s => fastCost s i j op ka kb) (linkAt fl l i j op ka kb))) (checkAt l.1 i j op ka kb)
theorem fallback_sound {c : NodeContext} {fl i j op ka kb} (nd : (c.2.2.1.map Prod.fst).Nodup)
    (hfl : ∀ tag ys, fl tag=some ys → ∃ xs ∈ c.2.2.2.2.2 tag, ys=xs.map BitVec.toNat)
    (h : fallbackAt fl (laneOf c) i j op ka kb=true) :
    checkAt c i j op ka kb=true := by
  simp only [fallbackAt,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with ⟨⟨hi,hj,ho,hn⟩,h | h⟩ | h
  · have hi := Nat.ble_eq.mp hi
    have hj := Nat.ble_eq.mp hj
    have ho := Nat.ble_eq.mp ho
    change Nat.succ i ≤ c.2.2.1.length at hi
    change Nat.succ j ≤ c.2.2.1.length at hj
    change Nat.succ op ≤ cond c.2.2.2.1.2 4 2 at ho
    have al : allowedB c.2.2.2.1.2 op=true := by
      cases hu : c.2.2.2.1.2 <;> simp [hu] at ho <;> simp [allowedB] <;> omega
    have mem (t) (ht : t<c.2.2.1.length) : contextWire c t ∈ c.2.2.1 := by
      simp [contextWire,List.getD_eq_getElem?_getD,ht]
    obtain ⟨_,hm,ok⟩ := List.any_eq_true.mp h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    have hne := wire_ne nd hi hj (fun e => by simp [e] at hn)
    have closed := fastCost_good (mem i hi) (mem j hj) (fun e => hne (congrArg Prod.fst e)) al (fast_slow ok)
    have cut : c.2.2.2.2.1.any (fun p => scalarPoolCut c.2.2.2.1.2 p (c.1-1)
        ((delTwo c.2.2.1 (contextWire c i) (contextWire c j) ka kb).map Prod.fst)
        (movedChoice op (contextWire c i) (contextWire c j)))=true :=
      List.any_eq_true.mpr ⟨p,hp,closed⟩
    simp only [checkAt,evalMove,closeChild,cut,Bool.or_true]
    repeat' split
    all_goals rfl
  · have cut := link_sound nd hfl (Nat.ble_eq.mp hi) (Nat.ble_eq.mp hj) (fun e => by simp [e] at hn) h
    simp only [checkAt,evalMove,closeChild,cut,Bool.true_or]
    repeat' split
    all_goals rfl
  · exact h
def swapIdx (v t : Nat) : Nat := cond (Nat.beq t (v &&& 15)) (v >>> 4) (cond (Nat.beq t (v >>> 4)) (v &&& 15) t)
def validSwap (v : Nat) : Bool := and (Nat.ble ((v &&& 15)+1) (v >>> 4)) (Nat.ble ((v >>> 4)+1) 9)
set_option maxRecDepth 8192 in
theorem swap_table : ∀ v : Fin 144, validSwap v.val=true → ∀ t : Fin 9, swapIdx v.val t.val<9 ∧
    wordMove (swapRows v.val) (inputs.getD t.val zero) = inputs.getD (swapIdx v.val t.val) zero := by decide +kernel
theorem swap_input {v t : Nat} (hv : validSwap v=true) (ht : t<9) : swapIdx v t<9 ∧
    wordMove (swapRows v) (inputs.getD t zero) = inputs.getD (swapIdx v t) zero := by
  have lt : v<144 := by
    simp only [validSwap,Bool.and_eq_true,Nat.ble_eq,Nat.shiftRight_eq_div_pow] at hv
    omega
  exact swap_table ⟨v,lt⟩ hv ⟨t,ht⟩
def idxOf (perm : List Nat) (t : Nat) : Nat := perm.foldl (fun t v => swapIdx v t) t
theorem idx_move {perm : List Nat} (ok : perm.all validSwap=true) {t : Nat} (ht : t<9) :
    movedWord (perm.map swapRows).reverse (inputs.getD t zero) = inputs.getD (idxOf perm t) zero := by
  rw [movedWord,List.foldr_reverse,List.foldl_map]
  induction perm generalizing t with
  | nil => rfl
  | cons v perm ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨lt,e⟩ := swap_input ok.1 ht
    rw [List.foldl_cons,e,ih ok.2 lt]
    rfl
noncomputable def decodeN : Nat → Nat → List Nat → List Nat
  | 0,_,ws => ws
  | n+1,bits,ws => force (zN ((bits >>> 8) &&& 3) (ws.getD (bits &&& 15) 0) (ws.getD ((bits >>> 4) &&& 15) 0))
      fun z => decodeN n (bits >>> 10) (ws++[z])
theorem decodeN_eq (F : Sig → Nat) (F0 : F zero=0) (Fb : ∀ op a b, F (bin op a b)=zN op (F a) (F b))
    (n bits : Nat) (ds : List Decor) :
    (decodeBank n bits ds).map (fun w => F w.1) = decodeN n bits (ds.map fun w => F w.1) := by
  have gd (ds : List Decor) (i : Nat) : (ds.map fun w => F w.1).getD i 0 = F (ds.getD i defaultDecor).1 := by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
    cases ds[i]? with
    | none => exact F0.symm
    | some v => rfl
  induction n generalizing bits ds with
  | zero => rfl
  | succ n ih =>
    rw [decodeN,force_eq,decodeBank,ih,gd,gd,←Fb,List.map_append]
    rfl
theorem selectLive_map {α β : Type} (f : α → β) (bits : Nat) (ws : List α) :
    (selectLive bits ws).map f = selectLive bits (ws.map f) := by
  induction ws generalizing bits with
  | nil => rfl
  | cons w ws ih =>
    rw [List.map_cons,selectLive,selectLive]
    split
    · rw [List.map_cons,ih]
    · exact ih _
noncomputable def fastState (g : Forest) (k i : Nat) (perm : List Nat) : List Nat :=
  let raw := (selected g.mask).map fun e => (inputs.getD (idxOf perm e.1) zero).toNat
  let (_,depth,_,_,_,_,_,data) := g.levels k
  let len := 10*depth
  force (forestRecord (g.levels k) (selected g.mask).length i) fun rec =>
  selectLive (rec >>> len) (decodeN depth (rec &&& ((1 <<< len)-1)) raw)
theorem fastState_eq (g : Forest) (k i : Nat) {perm : List Nat} (ok : perm.all validSwap=true) :
    fastState g k i perm = ((stateSet g k i).map (movedWord (perm.map swapRows).reverse)).map BitVec.toNat := by
  let ms := (perm.map swapRows).reverse
  let F (a : Sig) : Nat := (movedWord ms a).toNat
  have F0 : F zero=0 := by
    change (movedWord ms zero).toNat=0
    rw [moved_eq_rename,(rename_constants _).1]
    simp [zero]
  have Fb (op a b) : F (bin op a b)=zN op (F a) (F b) := by
    change (movedWord ms (bin op a b)).toNat = zN op (movedWord ms a).toNat (movedWord ms b).toNat
    rw [zN_full,moved_eq_rename,rename_bin,moved_eq_rename,moved_eq_rename]
  have raw : (wiresOf g).map (fun w => F w.1) = (selected g.mask).map fun e => (inputs.getD (idxOf perm e.1) zero).toNat := by
    simp only [wiresOf,rawDecor,List.map_map]
    apply List.map_congr_left
    rintro ⟨j,a⟩ hm
    obtain ⟨hj,rfl⟩ := selected_entry hm
    exact congrArg BitVec.toNat (idx_move ok hj)
  have len : (wiresOf g).length = (selected g.mask).length := by simp [wiresOf,rawDecor]
  unfold fastState stateSet readNode
  rcases g.levels k with ⟨a,depth,b,c,d,e,f,data⟩
  simp only [force_eq,storedDepth,len]
  rw [List.map_map,List.map_map,selectLive_map,←raw,←decodeN_eq F F0 Fb]
  rfl
noncomputable def linkedFast (g : Forest) (k : Nat) (pair : Nat × Nat) : Option (List Nat) :=
  if pair.1 ≥ (g.levels k).1 then none else
    (g.autos[pair.2]?).bind fun perm => cond (perm.all validSwap) (some (fastState g k pair.1 perm)) none
noncomputable def flOf (g : Forest) (k : Nat) : Nat → Option (List Nat) := fun tag => (g.index k tag).bind (linkedFast g (k-1))
noncomputable def batchMove (fl : Nat → Option (List Nat)) (u : Bool) (b : Batch) (xs : List Lane) (i j op : Nat) (ka kb : Bool) :=
  let (k,n,r,_,cov) := b
  let len := 1+(n-(if ka then 0 else 1)-(if kb then 0 else 1))
  if len>k then true else
    let a := laneWire b i
    let b' := laneWire b j
    let z := packedOp op a b'
    let mask := fullMarks r (takePacked cov (packedColumn (!u) a) (packedColumn (!u) b') ka kb ||| packedColumn (!u) z)
    onMarks (fun c => fallbackAt fl c i j op ka kb) mask xs

theorem batchMove_at {fl u} (k n) (xs : List NodeContext) {i j op : Nat} {ka kb}
    (hi : i<n) (hj : j<n) {q : Nat} (hq : q<xs.length)
    (budget : xs[q].1=k) (arity : xs[q].2.1=n) (mode : xs[q].2.2.2.1.2=u) (nd : (xs[q].2.2.1.map Prod.fst).Nodup)
    (hfl : ∀ tag ys, fl tag=some ys → ∃ zs ∈ xs[q].2.2.2.2.2 tag, ys=zs.map BitVec.toNat)
    (pass : batchMove fl u (makeBatch k n xs) (xs.map laneOf) i j op ka kb=true) :
    checkAt xs[q] i j op ka kb=true := by
  let len := 1+(n-(if ka then 0 else 1)-(if kb then 0 else 1))
  have eval : checkAt xs[q] i j op ka kb =
      if len>k then true else if combField xs[q] (!u) ka kb op i j != BitVec.allOnes 152 then true
      else if !properB (dbin op (contextWire xs[q] i) (contextWire xs[q] j)).1 ||
        xs[q].2.2.1.any (fun v => v.1==(dbin op (contextWire xs[q] i) (contextWire xs[q] j)).1)
      then true else closeChild u xs[q].2.2.2.2.1 xs[q].2.2.2.2.2 (k-1)
        ((delTwo xs[q].2.2.1 (contextWire xs[q] i) (contextWire xs[q] j) ka kb).map Prod.fst)
        (movedChoice op (contextWire xs[q] i) (contextWire xs[q] j)) := by
    simp only [checkAt,evalMove,budget,arity,mode,len,combField] <;> rfl
  by_cases small : len>k
  · simp [eval,small]
  · let r := units xs.length
    let a := laneWire (makeBatch k n xs) i
    let b := laneWire (makeBatch k n xs) j
    let cov := packedCov (fun c : NodeContext => c.2.2.2.1.1) xs
    change (if len>k then true else onMarks _ (fullMarks r
       (takePacked cov (packedColumn (!u) a) (packedColumn (!u) b) ka kb |||
        packedColumn (!u) (packedOp op a b))) (xs.map laneOf)) = true at pass
    rw [if_neg small] at pass
    have ca : a = _ := laneWire_at k n xs hi
    have cb : b = _ := laneWire_at k n xs hj
    dsimp only [r,cov] at pass
    rw [ca,cb,packed_op,packed_column,packed_column,packed_column,takePacked_ok,lanes_or] at pass
    by_cases hit : combField xs[q] (!u) ka kb op i j = BitVec.allOnes 152
    · apply fallback_sound nd hfl
      have m := marked_ok _ _ _ q (by simpa using hq) (by
        rw [mark_at _ _ _ hq]
        exact beq_iff_eq.mpr hit) pass
      simpa only [List.getElem_map] using m
    · rw [eval,if_neg small,if_pos (bne_iff_ne.mpr hit)]


noncomputable def batchPair (fl : Nat → Option (List Nat)) (u : Bool) (b : Batch) (xs : List Lane) (i j op : Nat) :=
  let f := batchMove fl u b xs i j op
  f false false && f true false && f false true && f true true
noncomputable def batchRow (fl : Nat → Option (List Nat)) (u : Bool) (b : Batch) (xs : List Lane) (i : Nat) (js : List Nat) :=
    js.all (fun j => (opsOf u).all (batchPair fl u b xs i j))
noncomputable def batchRows (fl : Nat → Option (List Nat)) (u : Bool) (b : Batch) (xs : List Lane) : List Nat → Bool
  | [] => true
  | i::js => batchRow fl u b xs i js && batchRows fl u b xs js

theorem batchRows_at {fl u} (k n) (xs : List NodeContext) {q : Nat} (hq : q<xs.length)
    (budget : xs[q].1=k) (arity : xs[q].2.1=n) (mode : xs[q].2.2.2.1.2=u) (nd : (xs[q].2.2.1.map Prod.fst).Nodup)
    (hfl : ∀ tag ys, fl tag=some ys → ∃ zs ∈ xs[q].2.2.2.2.2 tag, ys=zs.map BitVec.toNat)
    (js : List Nat)
    (bounds : ∀ j ∈ js, j<n) (allRows : batchRows fl u (makeBatch k n xs) (xs.map laneOf) js=true) :
    testAll xs[q] (js.map (contextWire xs[q])) = true := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    simp only [batchRows,Bool.and_eq_true,batchRow,List.all_eq_true] at allRows
    simp only [List.map_cons,testAll,testRow,Bool.and_eq_true,List.all_eq_true,List.mem_map]
    have hi := bounds i List.mem_cons_self
    refine ⟨?_,ih (fun j hj => bounds j (List.mem_cons_of_mem _ hj)) allRows.2⟩
    rintro _ ⟨j,hj,rfl⟩ op hop
    have hj' := bounds j (List.mem_cons_of_mem _ hj)
    rw [mode] at hop
    have pass := allRows.1 j hj op hop
    have check := @batchMove_at fl u k n xs i j op
    simp only [batchPair,Bool.and_eq_true] at pass
    simp only [testPair,Bool.and_eq_true]
    exact ⟨⟨⟨check hi hj' hq budget arity mode nd hfl pass.1.1.1,check hi hj' hq budget arity mode nd hfl pass.1.1.2⟩,
      check hi hj' hq budget arity mode nd hfl pass.1.2⟩,check hi hj' hq budget arity mode nd hfl pass.2⟩

noncomputable def runBatch (fl : Nat → Option (List Nat)) (u : Bool) (k n : Nat) (xs : List NodeContext) :=
    batchRows fl u (makeBatch k n xs) (xs.map laneOf) (List.range n)
theorem runBatch_at {fl u k n} {xs : List NodeContext} {q} (hq : q<xs.length)
    (hb : xs[q].1=k) (ha : xs[q].2.1=n) (hm : xs[q].2.2.2.1.2=u) (nd : (xs[q].2.2.1.map Prod.fst).Nodup)
    (hfl : ∀ tag ys, fl tag=some ys → ∃ zs ∈ xs[q].2.2.2.2.2 tag, ys=zs.map BitVec.toNat)
    (hn : xs[q].2.2.1.length=n)
    (pass : runBatch fl u k n xs=true) : testAll xs[q] xs[q].2.2.1=true := by
  have all := batchRows_at k n xs hq hb ha hm nd hfl (List.range n) (fun _ => List.mem_range.mp) pass
  have eq : (List.range n).map (contextWire xs[q]) = xs[q].2.2.1 := by
    apply List.ext_getElem
    · simp [hn]
    · intro i h1 h2
      simp [contextWire,List.getD_eq_getElem?_getD,h2]
  rwa [eq] at all

def contextOf (g : Forest) (k i : Nat) : NodeContext :=
  let raw := wiresOf g
  let (num,depth,cw,iw,pw,offw,lw,data) := g.levels k
  let (ops,bank,ws) := readNode g k i
  let rules := (forestHints (g.levels k) raw.length i).filterMap (fun (a,b) => buildRule g ops depth bank a b)
  let ls := fun tag => ((g.index k tag).bind (linkedSet g (k-1))).toList
  (k,ws.length,ws,preCov g.mode ws,rules,ls)


theorem flOf_ok (g : Forest) (k i tag : Nat) (ys) (h : flOf g k tag=some ys) :
    ∃ xs ∈ (contextOf g k i).2.2.2.2.2 tag, ys=xs.map BitVec.toNat := by
  change ∃ xs ∈ ((g.index k tag).bind (linkedSet g (k-1))).toList, _
  unfold flOf at h
  cases hp : g.index k tag with
  | none => simp [hp] at h
  | some pair =>
    simp only [hp,Option.bind_some,linkedFast] at h
    simp only [Option.bind_some,linkedSet]
    split at h
    · contradiction
    next v =>
      cases ha : g.autos[pair.2]? with
      | none => simp [ha] at h
      | some perm =>
        simp only [ha,Option.bind_some] at h
        cases hv : perm.all validSwap with
        | false => simp [hv] at h
        | true =>
          simp only [hv,cond_true,Option.some.injEq] at h
          refine ⟨(stateSet g (k-1) pair.1).map (movedWord (perm.map swapRows).reverse),?_,?_⟩
          · simp [v]
          · exact h.symm.trans (fastState_eq g _ _ hv)

def prelim (T : Sig) (c : NodeContext) :=
  let ws := c.2.2.1.map Prod.fst
  decide ws.Nodup && !(ws.contains T)
theorem from_context (g : Forest) (k i : Nat) :
    nodeVerified g k i = (prelim (targetOf g) (contextOf g k i) &&
      (if k=0 then true else testAll (contextOf g k i) (contextOf g k i).2.2.1)) := rfl

theorem makeBlock {g k start n} (h : ∀ (i : Nat), start ≤ i → i < start + n → nodeVerified g k i = true) :
    block g k start n=true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [block,Bool.and_eq_true]
    exact ⟨h _ (by omega) (by omega),ih (fun i le lt => h i le (by omega))⟩

def contexts (g : Forest) (k start n : Nat) :=
  ((List.range n).map (start+·)).map (contextOf g k)
def header (g : Forest) (k start n ar : Nat) :=
  (contexts g k start n).all (fun c => c.2.1==ar && prelim (targetOf g) c)
noncomputable def rowCut (g : Forest) (k start n ar lo len : Nat) :=
  let xs := contexts g k start n
  let b := makeBatch k ar xs
  forceLanes xs fun ys => (List.range len).all (fun d =>
    let i := lo+d
    batchRow (flOf g k) g.mode b ys i (List.range' (i+1) (ar-(i+1))))
theorem rowCut_at {g k start n ar lo len} (h : rowCut g k start n ar lo len=true)
    (i : Nat) (l : lo ≤ i) (r : i < lo+len) :
    batchRow (flOf g k) g.mode (makeBatch k ar (contexts g k start n)) ((contexts g k start n).map laneOf)
      i (List.range' (i+1) (ar-(i+1)))=true := by
  simp only [rowCut,forceLanes_eq] at h
  have ha := List.all_eq_true.mp h (i-lo) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le l] using ha

theorem rowCut_merge {g k start n ar lo a b}
    (h : rowCut g k start n ar lo a=true) (t : rowCut g k start n ar (lo+a) b=true) :
    rowCut g k start n ar lo (a+b)=true := by
  simp only [rowCut,forceLanes_eq]
  apply List.all_eq_true.mpr
  intro j hj
  have jlt := List.mem_range.mp hj
  by_cases first : j<a
  · exact rowCut_at h (lo+j) (by omega) (by omega)
  · exact rowCut_at t (lo+j) (by omega) (by omega)

theorem cutsRun {g k start n ar} (h : rowCut g k start n ar 0 ar=true) :
    runBatch (flOf g k) g.mode k ar (contexts g k start n)=true := by
  let xs := contexts g k start n
  have go (lo num : Nat) (eq : lo+num=ar) :
      batchRows (flOf g k) g.mode (makeBatch k ar xs) (xs.map laneOf) (List.range' lo num)=true := by
    induction num generalizing lo with
    | zero => rfl
    | succ num ih =>
      simp only [List.range'_succ,batchRows,Bool.and_eq_true]
      refine ⟨?_,ih (lo+1) (by omega)⟩
      have ok := rowCut_at h lo (by omega) (by omega)
      simpa only [show ar-(lo+1)=num by omega] using ok
  unfold runBatch
  rw [List.range_eq_range']
  exact go 0 ar (by omega)

theorem cutsBlock {g k start n ar} (hd : header g k start n ar=true)
    (h : rowCut g k start n ar 0 ar=true) : block g k start n=true := by
  apply makeBlock
  intro i lo hi
  let xs := contexts g k start n
  have hm : contextOf g k i ∈ xs := by
    apply List.mem_map.mpr
    exact ⟨i,List.mem_map.mpr ⟨i-start,List.mem_range.mpr (by omega),by omega⟩,rfl⟩
  obtain ⟨q,hq,e⟩ := List.getElem_of_mem hm
  have one := List.all_eq_true.mp hd _ hm
  simp only [Bool.and_eq_true,beq_iff_eq] at one
  have hb : xs[q].1=k := by rw [e]; rfl
  have ha : xs[q].2.1=ar := e ▸ one.1
  have nd : (xs[q].2.2.1.map Prod.fst).Nodup := by
    have p := one.2
    simp only [prelim,Bool.and_eq_true,decide_eq_true_eq] at p
    rw [e]
    exact p.1
  have hfl : ∀ tag ys, flOf g k tag=some ys → ∃ zs ∈ xs[q].2.2.2.2.2 tag, ys=zs.map BitVec.toNat := by
    rw [e]
    exact fun tag ys h => flOf_ok g k i tag ys h
  have hm : xs[q].2.2.2.1.2=g.mode := by rw [e]; rfl
  have hn : xs[q].2.2.1.length=ar := by rw [e]; exact one.1
  rw [from_context,Bool.and_eq_true]
  refine ⟨one.2,?_⟩
  split
  · rfl
  · exact e ▸ runBatch_at hq hb ha hm nd hfl hn (cutsRun h)

def boxes (g : Forest) (k start n ar lo num : Nat) : Nat → Prop
  | 0 => rowCut g k start n ar lo num=true
  | d+1 => boxes g k start n ar lo (num/2) d ∧ boxes g k start n ar (lo+num/2) (num-num/2) d
theorem boxesCut {g k start n ar lo num d} (h : boxes g k start n ar lo num d) :
    rowCut g k start n ar lo num=true := by
  induction d generalizing lo num with
  | zero => exact h
  | succ d ih =>
    have v := rowCut_merge (ih h.1) (ih h.2)
    simpa only [Nat.add_sub_of_le (Nat.div_le_self num 2)] using v

def cells (g : Forest) (k start n ar rows : Nat) : Nat → Prop
  | 0 => header g k start n ar=true ∧ boxes g k start n ar 0 ar rows
  | d+1 => cells g k start (n/2) ar rows d ∧ cells g k (start+n/2) (n-n/2) ar rows d
theorem cellsBlock {g k start n ar rows d} (h : cells g k start n ar rows d) :
    block g k start n=true := by
  induction d generalizing start n with
  | zero => exact cutsBlock h.1 (boxesCut h.2)
  | succ d ih =>
    have v := block_merge (ih h.1) (ih h.2)
    simpa only [Nat.add_sub_of_le (Nat.div_le_self n 2)] using v

def listPieces {α} (f : α → Bool) (xs : List α) : Nat → Prop
  | 0 => xs.all f=true
  | d+1 => listPieces f (xs.take (xs.length/2)) d ∧ listPieces f (xs.drop (xs.length/2)) d
theorem pieces_all {α f xs d} (h : @listPieces α f xs d) : xs.all f=true := by
  induction d generalizing xs with
  | zero => exact h
  | succ d ih =>
    have ap : ((xs.take (xs.length/2)) ++ (xs.drop (xs.length/2))).all f=true := by
      simp only [List.all_append,ih h.1,ih h.2,Bool.and_self]
    simpa only [List.take_append_drop] using ap
theorem slice_self {u} {raw : List Sig} {T : Sig} {L : Nat} (pT : proper T) (h : Lower u raw T L) :
    Slice u raw T one L := by
  refine ⟨id,raw,fun r => bit_one r,fun a ha => ?_,observe_proper pT,h⟩
  exact Or.inl (List.mem_map_of_mem ha)

theorem plainA {u} {m q cap : Nat} {prior : Nat → Nat} (low : ∀ q, Lower u (varsX q) (graphGoal q) (prior q))
    (e : (graphGoal q == graphGoal m && (varsX q == vars m) && (prior q == cap+1) && properB (graphGoal m) &&
      decide (vars m).Nodup && poolCut u one (cap+1) cap 0 (vars m) (vars m)) = true) :
    Impossible u (graphGoal m) cap (vars m).toFinset := by
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at e
  obtain ⟨⟨⟨⟨⟨e1,e2⟩,e3⟩,e4⟩,e5⟩,e6⟩ := e
  have h := low q
  rw [e1,e2,e3] at h
  exact poolCut_sound (slice_self (proper_of _ e4) h) [] rfl e5 e6

theorem cut_root {u} {m cap : Nat} {prior : Nat → Nat} {ws : List Sig}
    (low : ∀ q, Lower u (varsX q) (graphGoal q) (prior q)) (ci : ColumnInfo)
    (ok : colCheck m ci prior = true)
    (cut : (decide ws.Nodup && poolCut u (subcube ci.1 ci.2.1) ci.2.2.2.2 cap 0 (varsX (rawMask m ci)) ws)=true) :
    Impossible u (graphGoal m) cap ws.toFinset := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at cut
  exact poolCut_sound (col_sound ci prior low ok) [] rfl cut.1 cut.2

theorem index_root {u} {g : Forest} {m cap i : Nat} {prior : Nat → Nat} {ws : List Sig}
    (hm : g.mask=m) (hu : g.mode=u) (low : ∀ q, Lower u (varsX q) (graphGoal q) (prior q))
    (geom : graphValid g prior = true) (blocks : checkedTables g cap)
    (idx : indexedRoot g cap i ws = true) : Impossible u (graphGoal m) cap ws.toFinset := by
  subst hm
  subst hu
  exact root_index low geom blocks (Nat.le_refl _) idx

def essOK (m hints : Nat) : Bool :=
  let xs := graphPairs m hints
  properB (graphGoal m) && checkEssential (graphGoal m) (vars m) xs && (xs.map Prod.fst == vars m)
theorem plain_low {u} {m hints cap : Nat} (ok : essOK m hints = true)
    (a : Impossible u (graphGoal m) cap (vars m).toFinset) : Lower u (vars m) (graphGoal m) (cap+1) := by
  simp only [essOK,Bool.and_eq_true,beq_iff_eq] at ok
  apply lower_impossible (proper_of _ ok.1.1) (essential_plain ok.1.2).1 (essential_plain ok.1.2).2 _ a
  intro v hv
  apply essential_ok ok.1.2 v
  rw [ok.2]
  exact List.mem_toFinset.mpr hv



def target (x : Fin 8 → Bool) : Bool := decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)
def smallCircuit : Circuit := ⟨[⟨.or,[4,3]⟩,⟨.or,[1,0]⟩,⟨.or,[6,9]⟩,⟨.or,[2,9]⟩,⟨.or,[4,11]⟩,⟨.or,[3,11]⟩,⟨.or,[7,13]⟩,⟨.and,[14,5]⟩,⟨.and,[7,12]⟩,⟨.and,[10,8]⟩,⟨.and,[6,9]⟩,⟨.or,[15,16]⟩,⟨.or,[19,17]⟩,⟨.or,[20,18]⟩], 21⟩

theorem witnessMonotone : ∀ g ∈ smallCircuit.gates,
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [smallCircuit,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨Or.inl rfl,by decide⟩ | exact ⟨Or.inr rfl,by decide⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem witnessCorrect : ∀ x : Fin 8 → Bool, smallCircuit.eval (List.ofFn x) = target x := by
  decide +kernel

theorem witnessSize : smallCircuit.gates.length = 14 := rfl

theorem noNotReuse {gates : List Gate} (fit : ∀ g ∈ gates,
    (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2)
    (h : ∀ g ∈ gates, g.op ≠ GateOp.not) :
    ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  obtain ⟨ops,arity⟩ := fit g hg
  refine ⟨?_,arity⟩
  rcases ops with a | b | c
  · exact Or.inl a
  · exact Or.inr b
  · exact (h g hg c).elim


def sevenInputs : List Sig := vars 255
def sampleSeven (r : Row) (i : Fin 8) : Bool := bit r (sevenInputs.getD i.val zero)
theorem sevenList : List.ofFn (fun i : Fin 8 => sevenInputs.getD i.val zero) = sevenInputs := rfl
theorem sevenSampled (r : Row) : List.ofFn (sampleSeven r) = sevenInputs.map (bit r) := by
  rw [←sevenList,List.map_ofFn]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem sevenTable : ∀ r : Row, bit r graph = target (sampleSeven r) := by decide +kernel

theorem sevenEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates sevenInputs).getD i zero) =
      (C.wires (List.ofFn (sampleSeven r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sevenSampled]
  rfl

def lowRow (i : Fin 8) : Row := Fin.ofNat 512 (1 <<< ([3, 3, 5, 0, 0, 0, 0, 0] : List Nat).getD i.val 0)
def highRow (i : Fin 8) : Row := Fin.ofNat 512 ((1 <<< i.val) ||| (1 <<< ([3, 3, 5, 0, 0, 0, 0, 0] : List Nat).getD i.val 0))

set_option maxHeartbeats 1000000 in
theorem allSevenRequired :
    (∀ i : Fin 8, bit (lowRow i) graph ≠ bit (highRow i) graph) ∧
    (∀ i j : Fin 8, i ≠ j →
      bit (lowRow i) (sevenInputs.getD j.val zero) =
      bit (highRow i) (sevenInputs.getD j.val zero)) := by decide +kernel

theorem physicalSigned (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x)=target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k sevenInputs.toFinset := by
  have goalEq : (execute C.gates sevenInputs).getD C.output zero = graph := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    exact (sevenEval C legal C.output r).trans ((computes (sampleSeven r)).trans (sevenTable r).symm)
  have out := get_rep (u:=true) (execute C.gates sevenInputs) C.output
  rw [goalEq] at out
  unfold Repr at out
  have pg : bit 0 graph = false := by decide +kernel
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u:=true) C.gates sevenInputs legal (by simp) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : sevenInputs.all plainWord = true := by decide +kernel
  rw [nrm_map ns] at sub
  have idx (a : Sig) (ha : a ∈ sevenInputs) : ∃ i : Fin 8, sevenInputs.getD i.val zero = a := by
    rw [←sevenList] at ha
    exact List.mem_ofFn.mp ha
  have eq : S = sevenInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨i,rfl⟩ := idx a (List.mem_toFinset.mp ha)
      apply raw_required run sevenInputs (sevenInputs.getD i.val zero) sub (lowRow i) (highRow i)
        (allSevenRequired.1 i)
      intro v hv hn
      obtain ⟨j,rfl⟩ := idx v hv
      apply allSevenRequired.2 i j
      rintro rfl
      exact hn rfl
  exact ⟨k,hk,eq ▸ run⟩

theorem replaceShort 
    (lower : Impossible true graph 12 sevenInputs.toFinset) (gates : List Gate) (o : Nat)
    (fit : ∀ g ∈ gates, (g.op=GateOp.and ∨ g.op=GateOp.or ∨ g.op=GateOp.not) ∧ g.inputs.length≤2)
    (correct : ∀ x : Fin 8 → Bool, (Circuit.mk gates o).eval (List.ofFn x)=target x) :
    ∃ (gs : List Gate) (out : Nat), (∀ g ∈ gs, (g.op=GateOp.and ∨ g.op=GateOp.or) ∧ g.inputs.length≤2) ∧
       gs.length≤gates.length ∧ ∀ x : Fin 8 → Bool, (Circuit.mk gs out).eval (List.ofFn x)=target x := by
  classical
  by_cases big : 14 ≤ gates.length
  · exact ⟨smallCircuit.gates,smallCircuit.output,witnessMonotone,witnessSize.symm ▸ big,witnessCorrect⟩
  by_cases mono : ∀ g ∈ gates, g.op ≠ GateOp.not
  · exact ⟨gates,o,noNotReuse fit mono,Nat.le_refl _,correct⟩
  push Not at mono
  obtain ⟨g,hg,hop⟩ := mono
  have lt : gates.countP (fun q => !isNot q) < gates.length := by
    rcases Nat.lt_or_ge (gates.countP (fun q => !isNot q)) gates.length with h | h
    · exact h
    · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg
      simp [isNot,hop] at eq
  have legal : PEqualNP.MetaComplexity.FanInTwo (Circuit.mk gates o) := by
    intro g hg
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using fit g hg
  obtain ⟨k,hk,run⟩ := physicalSigned (Circuit.mk gates o) legal correct
  change k ≤ gates.countP (fun q => !isNot q) at hk
  exact (lower k (by omega) run).elim
def g41Y : Array (Bits × Bits) := #[((bitLimbs [0x3ff63ff63ff63ff63f,0xf63ff63ff63ff63ff63f]),(bitLimbs [0x492049204920492049,0x20492049204920492049])),(0x0,0x0),(0x0,0x0),((bitLimbs [0xc7fbc7fbc7fbc7fbc7,0xfbc7fbc7fbc7fbc7fbc7]),(bitLimbs [0x924092409240924092,0x40924092409240924092])),(0x0,0x0),((bitLimbs [0xf8fdf8fdf8fdf8fdf8,0xfdf8fdf8fdf8fdf8fdf8]),(bitLimbs [0x248124812481248124,0x81248124812481248124])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g41C : List ColumnInfo := []
def g41A : List (List Nat) := [[],[83],[48],[48,80],[80,48],[80]]
def g41D3 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x7
def g41L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g41D3)
  | _ => emptyPacking
def g41I (_ _ : Nat) : Option (Nat × Nat) := none
def g41 : Forest := ⟨41,3,fun i => g41Y[i]?.getD (0,0),g41C,g41A,g41L,g41I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g41P3_0 : block g41 3 0 1=true := by
  apply cellsBlock (ar:=3) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g41B3 : block g41 3 0 1=true := g41P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g41T : checkedTables g41 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g41 0 0 0 = true)
  · exact (rfl : block g41 1 0 0 = true)
  · exact (rfl : block g41 2 0 0 = true)
  · exact g41B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g41G : graphValid g41 (boundsBefore []) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low41 : Lower true (varsX 41) (graphGoal 41) 4 := lower_forest (g:=g41) (i:=0) (hints:=3) (before_sound [] baseKnown) g41G g41T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K41 := extendKnown [] 4 [(41,[]),(42,[16]),(73,[101]),(81,[67,101]),(145,[67,117,101]),(161,[83,67,116,100])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V41 : Known true K41 := extend_ok (m:=41) baseKnown low41 (by decide +kernel)
def g43Y : Array (Bits × Bits) := #[((bitLimbs [0xfe7d01c7fc0fc7cfe7,0xd01c7fc0fc7cfe7d01c7]),(bitLimbs [0x51d124928a290a051,0xd124928a290a051d1249])),((bitLimbs [0x3f8b8e38fff007f3f8,0xb8e38fff007f3f8b8e38]),(bitLimbs [0x884b924930c3210884,0xb924930c3210884b9249])),(0x0,0x0),((bitLimbs [0x3fe7703ffffff803fe,0x7703ffffff803fe7703f]),(bitLimbs [0x100024924104020100,0x2492410402010002492])),(0x0,0x0),((bitLimbs [0xc018ffc0fffffffc01,0x8ffc0fffffffc018ffc0]),(bitLimbs [0x200049248208040200,0x4924820804020004924])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g43C : List ColumnInfo := [(1,0,42,0,4)]
def g43A : List (List Nat) := [[],[83],[16],[16,83]]
def g43D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1f
def g43L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g43D4)
  | _ => emptyPacking
def g43I (_ _ : Nat) : Option (Nat × Nat) := none
def g43 : Forest := ⟨43,4,fun i => g43Y[i]?.getD (0,0),g43C,g43A,g43L,g43I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g43P4_0 : block g43 4 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g43B4 : block g43 4 0 1=true := g43P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g43T : checkedTables g43 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g43 0 0 0 = true)
  · exact (rfl : block g43 1 0 0 = true)
  · exact (rfl : block g43 2 0 0 = true)
  · exact (rfl : block g43 3 0 0 = true)
  · exact g43B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g43G : graphValid g43 (boundsBefore K41) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low43 : Lower true (varsX 43) (graphGoal 43) 5 := lower_forest (g:=g43) (i:=0) (hints:=51) (before_sound K41 V41) g43G g43T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K43 := extendKnown K41 5 [(89,[48,65,33,101]),(105,[80,97,33,48,66]),(169,[48,113,33,66,100]),(177,[64,81,33,48,50,115,99]),(209,[96,113,33,48,66,84])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V43 : Known true K43 := extend_ok (m:=43) V41 low43 (by decide +kernel)
def g45Y : Array (Bits × Bits) := #[((bitLimbs [0xfdf00fff81fc7e3ffb,0xe01fff03f8fc7ff7c03f]),(bitLimbs [0x45c09245142904808b,0x81248a28520901170249])),(0x0,0x0),((bitLimbs [0xe6a8703ffe007fc7cd,0x50e07ffc00ff8f9aa1c0]),(bitLimbs [0x96a9b6d618b228112d,0x536dac316450225aa6db])),((bitLimbs [0xfbb781ffffff8007f7,0x6f03ffffff000feede07]),(bitLimbs [0x235249820c0312204,0x6a49304180624408d492])),(0x0,0x0),((bitLimbs [0x64ffe3ffffffff80c,0x9ffc7ffffffff0193ff8]),(bitLimbs [0x249204100400400,0x4924082008008000924])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g45C : List ColumnInfo := [(4,0,41,0,4)]
def g45A : List (List Nat) := [[],[48]]
def g45D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1f
def g45L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g45D4)
  | _ => emptyPacking
def g45I (_ _ : Nat) : Option (Nat × Nat) := none
def g45 : Forest := ⟨45,4,fun i => g45Y[i]?.getD (0,0),g45C,g45A,g45L,g45I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g45P4_0 : block g45 4 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g45B4 : block g45 4 0 1=true := g45P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g45T : checkedTables g45 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g45 0 0 0 = true)
  · exact (rfl : block g45 1 0 0 = true)
  · exact (rfl : block g45 2 0 0 = true)
  · exact (rfl : block g45 3 0 0 = true)
  · exact g45B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g45G : graphValid g45 (boundsBefore K43) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low45 : Lower true (varsX 45) (graphGoal 45) 5 := lower_forest (g:=g45) (i:=0) (hints:=1283) (before_sound K43 V43) g45G g45T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K45 := extendKnown K43 5 [(57,[48,66,80]),(113,[64,82,99,32]),(153,[64,50,114,32,80,101]),(201,[48,114,96,66,80,84]),(225,[80,98,115,66,67])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V45 : Known true K45 := extend_ok (m:=45) V43 low45 (by decide +kernel)
def g53Y : Array (Bits × Bits) := #[((bitLimbs [0xe6de3fff03fff1ffe6,0xde3fff03fff1ffe6de3f]),(bitLimbs [0x648490a2850240206,0x48490a28502402064849])),(0x0,0x0),((bitLimbs [0x19e9c0fffc07fe3f19,0xe9c0fffc07fe3f19e9c0]),(bitLimbs [0x50e8db2c3161408450,0xe8db2c3161408450e8db])),(0x0,0x0),((bitLimbs [0xece607fffff8003fec,0xe607fffff8003fece607]),(bitLimbs [0x8a7b6b04185892808,0xa7b6b04185892808a7b6])),((bitLimbs [0x1b3df8ffffffffc01b,0x3df8ffffffffc01b3df8]),(bitLimbs [0x891524c08206003089,0x1524c082060030891524])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g53C : List ColumnInfo := []
def g53A : List (List Nat) := [[],[80,66]]
def g53D3 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xf
def g53L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g53D3)
  | _ => emptyPacking
def g53I (_ _ : Nat) : Option (Nat × Nat) := none
def g53 : Forest := ⟨53,3,fun i => g53Y[i]?.getD (0,0),g53C,g53A,g53L,g53I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g53P3_0 : block g53 3 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g53B3 : block g53 3 0 1=true := g53P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g53T : checkedTables g53 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g53 0 0 0 = true)
  · exact (rfl : block g53 1 0 0 = true)
  · exact (rfl : block g53 2 0 0 = true)
  · exact g53B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g53G : graphValid g53 (boundsBefore K45) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low53 : Lower true (varsX 53) (graphGoal 53) 4 := lower_forest (g:=g53) (i:=0) (hints:=1284) (before_sound K45 V45) g53G g53T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K53 := extendKnown K45 4 [(120,[48,16,66,82,98]),(184,[112,16,50,33,98]),(216,[64,16,50,33,114,101,82]),(232,[80,16,98,49,116]),(240,[64,16,82,49,99,114,50])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V53 : Known true K53 := extend_ok (m:=53) V45 low53 (by decide +kernel)
def g121Y : Array (Bits × Bits) := #[((bitLimbs [0xfff807fc7fc7ffc07f,0xffc7ffff9519100f0fff]),(bitLimbs [0x201010080080008101,0x800100000001111111])),(0x0,0x0),(0x0,0x0),((bitLimbs [0xffff8007ff87fff80,0x7ff87f878aaf60f0f00f]),(bitLimbs [0x40a02051050105020a,0x5010210028d42222222])),((bitLimbs [0xfffffff80007fffff,0x80007ff87b48cf0000f0]),(bitLimbs [0x82c14160161216040c,0x161214015b4846666666])),((bitLimbs [0xf000000000007fffff,0xffff80000ff28000ff00]),(bitLimbs [0xb0585825824582850,0x580058220d728ccccccc])),((bitLimbs [0xffffffffffff800000,0x6446ffff0000]),(bitLimbs [0xc0606006000603060,0x602460442402b8888888])),(0x0,0x0),(0x0,0x0)]
def g121C : List ColumnInfo := [(8,0,113,0,5),(16,0,105,0,5),(32,0,89,0,5),(64,0,57,0,5)]
def g121A : List (List Nat) := [[],[99,84]]
def g121D6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x4e09f
def g121L : Nat → Packing
  | 6 => (1,0,2,0,0,0,0,g121D6)
  | _ => emptyPacking
def g121I (_ _ : Nat) : Option (Nat × Nat) := none
def g121 : Forest := ⟨121,6,fun i => g121Y[i]?.getD (0,0),g121C,g121A,g121L,g121I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g121P6_0 : block g121 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g121B6 : block g121 6 0 1=true := g121P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g121T : checkedTables g121 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g121 0 0 0 = true)
  · exact (rfl : block g121 1 0 0 = true)
  · exact (rfl : block g121 2 0 0 = true)
  · exact (rfl : block g121 3 0 0 = true)
  · exact (rfl : block g121 4 0 0 = true)
  · exact (rfl : block g121 5 0 0 = true)
  · exact g121B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g121G : graphValid g121 (boundsBefore K53) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low121 : Lower true (varsX 121) (graphGoal 121) 7 := lower_forest (g:=g121) (i:=0) (hints:=3) (before_sound K53 V53) g121G g121T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K121 := extendKnown K53 7 [(121,[]),(185,[115,67,84,101]),(217,[67,117]),(233,[83,100,115,67]),(241,[67,83,99,115])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V121 : Known true K121 := extend_ok (m:=121) V53 low121 (by decide +kernel)
def g248Y : Array (Bits × Bits) := #[(0x0,0x0),(0x0,0x0),(0x0,0x0),((bitLimbs [0xf003ff0ff87ff007ff,0xff87fffcd47c560003ff]),(bitLimbs [0xa4280a201120a45214,0x81102080501c1694a529])),((bitLimbs [0xfffc000ffffffff801,0xfff87fc35353a20ffc00]),(bitLimbs [0xc0302c40a002c06058,0xa01010a425122318c63])),((bitLimbs [0xfffffff0007ffffffe,0x7ffcafd11df0001f]),(bitLimbs [0x140b002c20b008060,0x2c220a00a741086318c6])),((bitLimbs [0x7fffffff,0xffff80004d2fe8007fe0]),(bitLimbs [0x982c08b044c090481,0x30004c100d22c94a5294])),((bitLimbs [0xffffffffff80000000,0x33aa61bff8000]),(bitLimbs [0xe03000c00700e0701,0xc044702118a6118c6318])),(0x0,0x0)]
def g248C : List ColumnInfo := [(8,0,240,0,4),(16,0,232,0,4),(32,0,216,0,4),(64,0,184,0,4),(128,0,120,0,4)]
def g248A : List (List Nat) := [[],[116,101],[67,117],[67,83,99,115],[83,118],[83,100,115,67],[99,84],[99,116,83,84],[115,67,84,101],[115,100]]
def g248D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x57d4d10
def g248D5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xc1a0fd20fd10
def g248H5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x50
def g248D6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x23440bf
def g248H6 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x5e00000000,0xc5006a00d30000a01b,0,0xa60000c20097a1])
def g248L : Nat → Packing
  | 4 => (1,2,3,0,0,0,0,g248D4)
  | 5 => (2,1,3,0,0,4,0,g248D5)
  | 6 => (1,0,3,0,0,0,0,g248D6)
  | _ => emptyPacking
def g248I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 2 0 4 0 0 g248H5
  | 6 => lookupWord 2 37 0 8 1 3 g248H6
  | _ => fun _ => none
def g248 : Forest := ⟨248,6,fun i => g248Y[i]?.getD (0,0),g248C,g248A,g248L,g248I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g248P4_0 : block g248 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g248B4 : block g248 4 0 1=true := g248P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g248P5_0 : block g248 5 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g248B5 : block g248 5 0 2=true := g248P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g248P6_0 : block g248 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g248B6 : block g248 6 0 1=true := g248P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g248T : checkedTables g248 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g248 0 0 0 = true)
  · exact (rfl : block g248 1 0 0 = true)
  · exact (rfl : block g248 2 0 0 = true)
  · exact (rfl : block g248 3 0 0 = true)
  · exact g248B4
  · exact g248B5
  · exact g248B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g248G : graphValid g248 (boundsBefore K121) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low248 : Lower true (varsX 248) (graphGoal 248) 7 := lower_forest (g:=g248) (i:=0) (hints:=1127632896) (before_sound K121 V121) g248G g248T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K248 := extendKnown K121 7 [(248,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V248 : Known true K248 := extend_ok (m:=248) V121 low248 (by decide +kernel)
def g249Y : Array (Bits × Bits) := #[((bitLimbs [0xfffffe1ffffff9123,0x3010a000fc003f03ffff]),(bitLimbs [0x200400400004000000,0x41041041041041])),(0x0,0x0),(0x0,0x0),((bitLimbs [0xf001fffe0ffe0fde08,0x8d03f000000fc0fc003f]),(bitLimbs [0x442882802408205400,0x8501f492492492492492])),((bitLimbs [0xfffe00000ffff05096,0xdfc103f03f000000fc0]),(bitLimbs [0x80300b044050011092,0xd341186186186186186])),((bitLimbs [0xfffffffff000002956,0xda225fc0000000fff000]),(bitLimbs [0x1402c000160420956,0x5822030c30c30c30c30c])),((bitLimbs [4013,0x4669000003ffff000000]),(bitLimbs [0x98130088980840b2d,0x42480a28a28a28a28a28])),((bitLimbs [26193,0x63c4cffffc0000000000]),(bitLimbs [0xe01c0110e01086601,0x22c0cc30c30c30c30c30])),(0x0,0x0)]
def g249C : List ColumnInfo := [(1,0,248,0,7),(8,0,241,0,7),(16,0,233,0,7),(32,0,217,0,7),(64,0,185,0,7),(128,0,121,0,7),(24,0,225,0,5),(40,0,209,0,5),(48,0,201,0,5),(72,0,177,0,5),(80,0,169,0,5),(96,0,153,0,5),(136,0,113,0,5),(144,0,105,0,5),(160,0,89,0,5),(192,0,57,0,5),(9,0,240,0,4),(17,0,232,0,4),(33,0,216,0,4),(65,0,184,0,4),(88,0,161,0,4),(104,0,145,0,4),(129,0,120,0,4),(168,0,81,0,4),(176,0,73,0,4),(208,0,41,0,4)]
def g249A : List (List Nat) := [[],[116,101],[67,117],[67,83,99,115],[83,118],[83,100,115,67],[99,84],[99,116,83,84],[115,67,84,101],[115,100]]
def g249D4 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0xc60ca16139258c634,0x8510a64e8d855d1418c1,0x10a6468f84dd1214c110])
def g249D5 (j : Nat) : Nat := if 2 ≤ j then 0 else (if j<1 then (natLimbs [0x424428bf,0x26c32ea212210df9361d,0x651091086ecbf06b2884,0x88437e61655cc4244296,0xf28b2ae2212214d79359,0x57110910a73c92cab888,0x488536e4d655c0424429,0xd724b2ae02122189d746,0xf62cc910a72c96cab8c,0x648860fe17845d932443,0x7f0a422ec992218b484,0xe05764c910c73c1702bb,0x2648842fe5186dd53244,0x28eb23baeca9922186f7,0x560b654c91083fcab0fb,0x22648852d64774d91324,0x4315ee8c16c89922107f,0x9561d644c91086fcc2ec,0x31a64886275d98418d32,0x44259d3031ac49922164,0xd9518d624c910b46ca0c,0x6b126488635e1f835963,0x1442b8f2eb126518a21c,0xc676589328c510b4aca0,0xc6b12628843765f83597,0x214428bf2ac32e790a21,0x49f9461973c8510a66c9,0x6cab9e4288437e61655c,0xf214433a302c02e790a2,0x10bf9461f63c8510c66b,0x9f04b1e428853365f634,0xcb21442ae720c12eb10a,0x2195575e0d6588510c9a,0xbaf08b14428857464c80,0x5d521442d8b27416ca90,0xa216e190a0b6548510c6,0xa43f06b2a42886b120f8,0x25952144334ee9c12a89,0xa215b1942017348510c,0xcac22e631a42886a5611,0x6318d21442d8f24b18c6,0x90a219d1736024348510,0xb6249acbb1242886a961,0x364d4921443c4ec8aa6a,0x490a216a794596424851,0xd53b230121242887895,0x9554509214425cb31b2c,0x6490a212e79859632485,0x10d53c26c899242885d1,0x654634c921442f0b2831,0xa6490a217c19094d3248,0x510f22b2aa699242885f,0x642434c921443d0ac8a,0x1a6490a2129f9460b63c,0xc110e98ba2a8a8c60886,0x745d383546304427a726,0xc2a83182219b1855d141,0x8c1109e9c9b0a90c6088,0x66c6117448630443b42e,0x8a1243182213d19160c6,0x24c1109b9cab05b8a608,0x86f064d821c5304427a3,0x26c10e298221bc19360a,0x514c110f88aa286a8a60,0x885d464e525453044372,0x30aa1a82982213d192e1,0x1314c110ec9ba2e898a6,0x884f4661544c530442f,0x2728b1262982213d1989,0x9314c110ce8c3a6390a,0x60884f464f8548530442,0x7a327c2242982219b384,0xdd1214c110bc8ca50690,0xa60884f4e51834853044,0x33a6e8c1a42982219d17,0x460d214c110ba8ca8c69,0xa60885e465063485304,0x42f832431a42982213d1,0x9894d214c110be0c94a6,0x90a60887945955348530,0x4427a33121a42982217c,0x19290d214c1109e8cc28,0x690a60886e4e11434853,0x442f832631242982217,0xc193909214c110fc0a1c,0x8490a60885e465332485,0x30442dc52d1924298221,0x7c1938c9214c110be1ca,0x26490a60885f06513248,0x530443b86e8992429822,0x1dc1744c9214c110be0c,0x966290a60884f4661314,0x85304422ef2ac16e2982,0x210bf9461f63c8110ae8,0xcba6298640885f064d21,0x4c320443b82e690a6190,0x2210bf9461d6348110cd,0x3ba30520a4088729dd36,0x4485204439c6c5b8a809,0x221ea3625054048110b,0xd0ca242a0240887a8d91,0x2150120442f832690a60,0x90221dc3734853048110]) else (natLimbs [0x2b820488190,0x61606594234084000000,0,0,0,0,0,0,0x6941000b040b04000890,0x40000000000000000000,0,0x70c1000000008104,0x8048104434082000000,0,0,67121168,0x40000c04100001010601,0x4000000090410000000,0x6060400040ba973a,0xe45c2b796dabf550a955,0x129f538a654b293520a3,0x545287508a053f27b4f0,0x9d53926f4d89a5332634,0xc09752d2574a89452724,0xb4909152123f4788e51b,0x2334608b515227448885,0xf21b4308550920f4188,0x25032034007f4fd1f73e,0x87c4f71eb3d0794f11df,0x3b8764eb1d33a0734e51,0xc7388704df1bb3706d4d,0x91af358690d099932263,0x8c59833005f4bd1772e8,0x5c4b716b2d0594b115f2,0xb8564ab1532a0534a514,0x72885049f13b2704d499,0x12f2584909091e236460,0x8a90d20a3f4780ed1d43,0x9c720e11bc36c6c0d51a,0x433c660c918c30c600bd,0x1742dc5a0b115c2ac540,0xa514427c4e09912c24c4,0x808d11421c420810f21d,0x83986b0d01943105a0ae,0x150288490820f81d8380,0x6a0c8150270480840f01,0xb02602c0180062e90180,0xdd1634861f730b80e0b1,0xa434bb946197014d21c5,0xbc2702bb28690c3ee418,0x75954348696f28b2ee2a,0x1a43f055450d3254521e,0xc2baa869928290f9154d,0x325476048617b31ba4c6,0xb024307f9560f7458a10,0x936c970ab1ca508617e1,0x57358e528430daebc12c,0xba14212ad94e0965d0a1,0x83fcab0eb1c850861b5,0xd782594428429cf24b2a,0xe2214214eb925957010a,0x1083fcab0eb22650852d,0xe45745913284349f0b29,0xac49942164f9558e524c,0xa10877cc2e4392c68862,0x75d38258c6344295f28c,0x32e521a214759520573d,0x8910c66b9b0521ec4884,0x3de458750f624428bf2a,0xc32e73122149f9461973,0x98910ce8c0b00b9cc488,0x6335cf8258e6244287f2,0xac1ee8b122143c9560f7,0x458910c4ec1907ba2c48,0x852b64883dd1624420ff,0x2ac1ee8b122189e4360f,0x7458910c1fc2ee8b9ac4,0x8860f217745cd6244217,0xd303a2e6b122183f851d,0x1735891086fcc2e639ac,0x48861bdd782595624421,0x7b3132ee8b122149f935,0x977458910a4fc9aca3a2,0xc48852be49651d162442,0x17f31ba0c6b122183e85,0xdd06358910c1ec2ee831,0xac488729dd362dc56244,0x3948e9b16e2b12218af8,0x7e11621891085fca30fb,0x1ca48842fe5187d8d524,0x421bf26c2ceda12210df,0x9361d6590910956c9708,0xb2c848862be5d82d9242,0x4420ff2ac3ac7212212a,0xd92e116390910956c950,0xca1c84885a3e4d65d0a4,0x244296f28b2ae3212218,0xb784e057650910c73c17,0x2bb28488437e4d859d8]))
def g249H5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x4040042d80000000
def g249D6 (j : Nat) : Nat := if 11 ≤ j then 0 else (if j<5 then (if j<2 then (if j<1 then (natLimbs [927237424,0x4437c5d1214c110bf383,0x48530443f4a0d214c110,0xfd18348530443f4d8d21,0x4c110fd06348530443f4,0x94d214c110fd15348530,0x443f490d214c110fd143,0x48530443f89c9214c110,0xfe17248530443f8d8921,0x4c110fe06248530443f8,0x909214c110fe14248530,0x443f4cc9214c110fe232,0x48530443f44c9214c110,0xbd98348530443f24c921,0x4c110fd33148530443f4,0x4c5214c1108ff825d930,0x4427de05744c1109f585,0xdc5304427d613714c110,0x9f582dc5304433dd8b71,0x4c110bd58394530442f9,0x60a514c110ed76354530,0x442f560e414c110f9543,0x50530442f560e314c110,0xbd7844c530442f561131,0x4c110dd7744c53044375,0x5d1314c110bd7824c530,0x443f4601314c110b7585,0x88530442f560e214c110,0xbd58348530443f14c921,0x4c1108fd87d9720442b7,0xe0d65c8110aef8259720,0x4423f61f63c8110cdd73,0xd8f20442bbe0963c8110,0xaed85d8b20442bb60f62,0xc8110ecf634cb204433d,0xd9571c8110cf5655c720,0x443794c971c81109f587,0x54720443b9d8951c8110,0x9f5874c720442f961521,0xc8110ee76548720443b9,0x59521c8110be58348720,0x443795cd21c8110df171,0x4c320443f44c530c8110,0xfe1214c3204432fe1176,0x481108ff835d9204432f,0xdd36448110aef8259120,0x4425fe1573481109f781,0x5cd20443375cf6348110,0x8fd8758d20442bbe0963,0x481109f585dc5204427d,0x61371481109f583dc520,0x4426fe117148110be582,0x945204433d5d95148110,0xd777554520443b9d8951,0x48110db77490520442f9,0x60a4148110ee76250520,0x442f960a3148110fc532,0x8c520442dd6162148110,0xbe58288520442f9e1121,0x48110be58448520443b9,0xd912148110ee56448520,0x442f9e0d2148110be583,0x4852044379dcd2148110,0xde57348520443aed9140,0x48110df37150120443ec,0x5054048110fe12150120,0x4437cdc53048110fd131,0x4c120443f84853048110,0xcba405c3644872dd9371,0x50d21f85434c94148778,0x609700c521dc5325c031,0x4873358d7290e10cb564,0xdc543843275d163cca10,0xce5625c6328421fe1576,0x4ca10ccd7358b218422f,0xe1172d8d108df8758c63,0x443275d16318d108ef87,0x588624422fe117694910,0xaad82d92424432dd9171,0x90910c3d75d90424432d,0xd917110910cbb645c042,0x4422fe11764c910b9584,0x18d31442f4602434c510,0xd6775d4921442b9a1852,0x48510ba58414921442f1,0x60c5248510be18014921,0x443a9d924248510ae686,0x8c921442f860a518c110,0xbd383546304436c5d141,0x8c110b718588630442dc,0x614714c110bb1841c530,0x442f8608714c110bd183,0x94530442f860a514c110,0xbd18390530443e450d41,0x4c110bd1838c530442f4,0xe11314c110bd1844c530,0x44374dd1314c110dd174,0x4c530442f4e09314c110,0xb718588530442f460e21,0x4c110bd18348530443f0,0x4c9214c1108bf845d920,0x44339d8b7148110d8574,0x4c831487704c9700c521]) else (natLimbs [0x4d492144,0x2f96035248510af686d4,0x921442bd61b5248510be,0x58014921443b9d964248,0x510ee56590921443e9d9,0x24248510be5839092144,0x3e950e4248510be58090,0x921443b9d954248510ee,0x56550921443e95514248,0x510af686cc921442bd61,0xb3248510bb584cc92144,0x2fc6033248510de5758c,0x921443b9d963248510ee,0x5658c921442f960e3248,0x510be5808c92144379dd,0x53248510de5754c92144,0x3b9d953248510ee5654c,0x921442f9e113248510be,0x5844c921443b9d913248,0x510ee5644c921443f1d8,0xd3248510fc4634c92144,0x3f194d3248510fc5534c,0x921443f190d3248510fc,0x5434c921442f9e013248,0x510bb7845c1214427ee0,0x17548510aed82d952144,0x2b7e0d6548510aef8259,0x5214427ee017348510cd,0xd73d8d21442bbe096348,0x510af78158d21442bb60,0xf6248510ecf634c92144,0x39dd975148510bb584d4,0x521442f960b5148510bf,0x180d45214427d61d5148,0x510ee76254521442f960,0xb3148510ee762cc52144,0x2fc60331485109f5874c,0x521442b760b63cc110cd,0xf635cb304423f61f62cc,0x1109f58748730442f560,0xd21cc110de5724873044,0x3f14c921cc110edb8359,0x630442f6e0d658c110db,0x974552304427e61e628c,0x110bd98398a30442fc60,0x6628c1109fb8758a3044,0x2eee11628c110bf18194,0xa30442fc606428c110db,0x97450a30442be61a328c,0x110bf1818ca30442fc60,0xa518c110df1745463044,0x3dc551518c110f725254,0x630442fc60a418c110bf,0x18550630442fc60a318c,0x110fd1328c6304427e61,0xf218c110bd983c863044,0x2fc60a218c110bf38548,0x630442fc615218c110ef,0x36548630443bc595218c,0x110bf38448630442fc61,0x1218c110df1744863044,0x2fce0d218c110bf18348,0x630443f8909218c110fe,0x14248630443f88c9218c,0x110fe132486304437ce0,0x5744c110dbb745d13044,0x2fce05744c110bdb8359,0x130442f660e624c110bb,0xb8458930442f6e0d624c,0x110bd98318930442f660,0xe424c110bf1819093044,0x2fc617714c110bf184dc,0x5304437c5d3714c110fd,0x363dc530442fc60b714c,0x110bf2861c530442fc60,0x8714c110bf2869453044,0x2fc60a514c110f717554,0x530443dcd95514c110df,0x37454530443dc551514c,0x110fd36354530443f450,0xd514c110f72525453044,0x2fca1a414c110bf18290,0x530442fc615414c110fb,0x17450530443ecd91414c,0x110fd36350530443f454,0xd414c110bf1828c53044,0x3f41d9314c110fd3744c,0x530443f45d1314c110fd,0x3644c530443f4591314c,0x110fd1544c530443f4a0,0x9314c110fd1824c53044,0x3f4d89314c110fd2624c,0x530443f4589314c110fd,0x624c530443f4909314c,0x110fd1424c530443f4d8,0xd314c1109fa87c853044,0x27e61f214c110bd983c8,0x530443f44c7214c110bf,0x28688530442fc60a214c,0x110bf38548530442fc61,0x5214c110ef3654853044,0x3bc595214c110bf38448,0x530442fc611214c110df])) else (if j<3 then (natLimbs [0x8931442e,0xde11624c510bd7835893,0x1443b518d624c5109f58,0x7949314427d61e424c51,0xf954390931442bda1a3,0x24c510af5868c931442a,0xfe11624c510adf835893,0x14423f61f65c8510aed8,0x2d97214423fe1d65c851,0xc7d7559721442b7e0d6,0x5c8510aef82597214433,0x7a1973c8510cdd865cf2,0x144337d9573c8510cdd6,0x55cf214437560573c851,0xdda805cf21443766017,0x3c85108fd87d8f214433,0x75cf63c85108ff8758f2,0x1443375cd63c8510aef8,0x258f21442bb60f62c851,0xecf634cb21443755cd3,0x1c8510ee7624c7214433,0xed9570c8510cf9655c32,0x14427ee0d70c8510de93,0x25c3214437c4c570c851,0x9f5859da214427d6127,0x6885109f5839da214435,0xd6117588510d75825d62,0x14435d6017588510af58,0x4d96214433de1d658851,0xaf78459621443b5e0d6,0x5885109f787596214435,0xd5d56588510bd7835962,0x1442bd6176488510cf78,0x759221442bde15648851,0x9f787592214435d5d56,0x4885109f58755221442b,0xd6195488510d75755522,0x1443add9154885109f78,0x758e214435d5d5638851,0xd757558a21442ede116,0x288510d757554a214435,0xd5d53288510dd5734ca2,0x14427d60f7548510bb58,0x49d521442fc602754851,0x9f7835d5214437ce017,0x548510df0805d521442f,0xce017548510af584d952,0x1443b9a0b6548510ee58,0x2d9521442f960b654851,0xe776599521442ed6126,0x548510be582995214433,0xd21d6548510af7845952,0x1443b5e0d6548510ed48,0x359521443b9e09654851,0xee482595214439dd956,0x548510bd78359521442f,0x520d6548510be7825952,0x1442bda1865485109f58,0x5dd1214427d60f744851,0xaf585d91214436ddd36,0x448510af78559121443b,0x9e096448510eb7645912,0x1442f9e0964485109f58,0x7d5121442bda1b544851,0xaf586d51214439d5975,0x448510af68655121442b,0xd6195448510e75655512,0x14436ddd15448510eb76,0x455121442f9e09544851,0x9f585dcd214433dd977,0x348510cf565dcd21442e,0xd6127348510bf1809cd2,0x14427de157348510cf76,0x55cd214433d595734851,0x9f7845cd214437ce017,0x348510df0805cd21442f,0xce017348510dd573d8d2,0x1442f960a6348510be78,0x258d21442dda14634851,0xb758518d21442ed6106,0x348510dd57318d21443b,0x558c6348510be58218d2,0x14427d61f5348510af68,0x6d4d21442bd61b534851,0xe7565d4d214427d61e5,0x348510f575394d21442f,0x960a5348510bf18094d2,0x14427d61d5348510e756,0x554d214427d61c534851,0xaf68614d21442bd6185,0x348510bb58414d21442f,0x96085348510bf18014d2,0x14427d61e4348510dd57,0x390d21442f960a434851,0xbf18090d214427d61d4,0x348510db77450d21443a,0xd5914348510dd57350d2,0x1443b95976248510be58,0x4d8921443b9593624851,0xbe583d8921443b998f6,0x248510be58318921442f,0x96135248510ee764d492,0x1443b95935248510f655]) else (if j<4 then (natLimbs [0x424436d5,0xd7190910cbf645c2424,0x423f61676509108fd839,0xd9424432fe1176509108,0xff835d9424433de05765,0x9108fd87d9542442bb6,0xb65509108ff87595424,0x42b7e0d65509108fd87d,0x8d42442bb60b63509108,0xff8758d424423f616761,0x9108ff855d8424431fa,0x197510910c7d865d4424,0x435d60575109108fd87d,0x94424431f5d765109108,0xff87594424423f61d651,0x910adf8359442442bbe,0x96510910cbd87d90424,0x432f5d76410910cbd76d,0x90424434f5d76410910c,0xdf655cc4244337595731,0x910cf7655c4424433d5,0x957110910db7645c4424,0x433ed957010910cf9655,0xc0424436ed917010910c,0xbf645c0424433761f63c,0xc910cdd76d8f324432f5,0xd362cc910add83d8b324,0x4375d8d71cc910cf7625,0xc73244376d8d70cc910c,0xfb625c33244337d8d70c,0xc9108fd859da324423fe,0x15768c9108fd87d96324,0x42bb60b658c9108ff875,0x96324423f61d658c910a,0xdf8359632442bb60b638,0xc910cf7655c6324433d5,0x95718c910cf7635c6324,0x423f616764c9108fd849,0xd9324423fe11764c910c,0xbf845d9324432f211764,0xc910cef825d9324433de,0x5764c9108ff805d9324,0x433ee01764c91097f855,0xd9324426fe11764c910a,0x7f855d932442afe11764,0xc9108fd86dd5324427d6,0x7754c9108fd87d95324,0x431fdd7654c910aed82d,0x95324423fe1d654c910a,0xdf83595324423f61b744,0xc9109f581dd1324423fe,0x19744c9108fd87d91324,0x432fdd3644c910aed82d,0x91324423fe1d644c9108,0xfd8759132442bbe09644,0xc910cde87d8d32442b76,0x17634c910add84d8d324,0x43b3a0b634c910ecd82d,0x8d32442bb60b634c910c,0xdf76d8d32443375db634,0xc910cdd7618d32442d76,0x14634c910b9d8418d324,0x42b7a1a534c910bd9809,0x4d32442b7a19534c910a,0xde8690d32442f6602434,0xc910ade8650d32442b76,0xf624c910ecf63989324,0x43b3d8d624c910ecc635,0x8932442bb61a524c910e,0xcf6394932442f9606524,0xc910ecf635493244337d,0x8f714c9109f980dc5324,0x42dd616714c910cdf63d,0xc1324427d607704c910c,0xdf635cb314423f61f62c,0xc5108ff8758b31442afe,0x1162cc510adf8358b314,0x433b5c962cc5109f5859,0xda314427d612768c5109,0xf5829da314433de1d658,0xc510ed783596314427de,0x1d658c510bd783596314,0x427de1d648c5109f5875,0x52314435d5d5548c510c,0xf7655ca314433d595728,0xc5109f78758a314433d9,0xd9628c510bb78458a314,0x427d61d528c510dd6764,0xca31443755d5328c510e,0xd7654ca31443b5595328,0xc510fc5624ca31443f15,0x49328c510de5724ca314,0x427d60b754c510ed7835,0x95314439dd95654c510b,0xd783595314427d60b744,0xc510bd78359131443b55,0x97634c510bd584d8d314,0x42f5602434c510ed7655,0xd31443b5595434c510f,0x956450d31443e5551434,0xc510dd763dc931442fc6,0x2724c510bf3805c9314,0x42f560e624c510ee7629]) else (natLimbs [0x4433bdca,0x7258d10af9809c963442,0xafe117258d10afb805c9,0x634433b5c87258d10adf,0x8359163442b76136358d,0x10cdf63dc963443b5d8f,0x7158d10cdf8758c63442,0xb7e096318d10de5815c8,0x634427d6057218d108fd,0x829da434423fe097690d,0x10cee865ca434433b619,0x7290d10de5815ca43442,0x3f60a7650d10e9d6458d,0x43442af61275d8910af5,0x819d762442be60275d89,0x108ff845d7624423fe0d,0x75d89108fd815d762442,0x3fe1574d89108ff835d3,0x624423fe1573d89108ff,0x845cf624433de0573d89,0x108fd815cf624433d205,0x73d8910af7815cf62442,0x3f61e43d8910cdd7390f,0x62442bb60a43d89108fd,0x8750f624432f5d143d89,0x10cdd7350f6244337619,0x7398910cdf655ce62443,0x756057398910dd9805ce,0x62443375cd6398910aef,0x8258e62442bb60f62989,0x10cbf83dd1624432fa0f,0x7458910cbd83dd162443,0x2f20f7458910cbf81dd1,0x624432f6077458910cbd,0x80dd1624423f60f74589,0x10eb781dd1624423f617,0x73589108fd84dcd62443,0x2fdd37358910cbc74dcd,0x62442af6127358910cbf,0x749cd6244337dce73589,0x10af9809cd624429fe15,0x7358910a7c855cd62442,0xafe117358910cbf745cd,0x624432f1d17358910afb,0x805cd624432fdd073589,0x10cdd731cd624431fdd6,0x6558910abd8499562442,0xbb60a6558910aef82595,0x624432fd977458910cbe,0x65dd1624432f59774589,0x10db781dd1624432fd94,0x7458910cbd651d162443,0x2fdd16458910aef82591,0x624432fdd36358910cbf,0x7498d6244337dce63589,0x10aed8298d624432fdd1,0x6358910cdf7358d62442,0xbbe0963589108fe8718d,0x624429fa146358910a7d,0x8518d62442af61063589,0x10cbf7418d62442bb613,0x6258910eaf74d8962443,0xab1d36258910aed83d89,0x624432fdd36258910db7,0x74dc5624436d1d371589,0x10ee762dc5624427d605,0x75189108ff8759462442,0xb7e0d65189109f5815cc,0x624423fe1d6318910cef,0x8758862443abe1162189,0x10ced73588624423f60e,0x7694910cbf845da52442,0x3fe0d76949109bf845da,0x52442bb60b65949108fd,0x87d8e52443375cf63949,0x10cf7655c6524423f60e,0x76549109df835d952442,0xb7e0d76549108fd86dcd,0x524427d60773549108fd,0x87d8d5244337dcf63549,0x10a7d85d89524427e603,0x71549109f581dc152442,0x3f61676d09108ff855db,0x424423f61f65d09108fd,0x859da424423f60e76909,0x108ff855da424432fe11,0x76909108ff835da42442,0x3f61f6590910aed82d96,0x424423fe1d65909108fd,0x8759642442afe1165909,0x10adf83596424432f61f,0x6490910cbd75d9242442,0xaf60f6490910ead82d92,0x424432f5db6490910bad,0x82d92424423f61f63909,0x10cdd73d8e42442bb60b,0x63909108ff8758e42442,0x3f61d6390910abf8458e,0x42442afa194390910cbd,0x7650e42443abd9162909,0x10eaf65d0a42443ab597,0x4290910cf7655c642443,0x3d5957190910db7645c6])))) else (if j<8 then (if j<6 then (natLimbs [729157234,0x58e10af5819c9638429f,0xe157258e10ced865ca43,0x8433758d7290e108ff82,0x5d9438433de057650e10,0xadf8258d438423f61375,0x58a108fd83dd562842bb,0x60a7558a108fd85dd162,0x8423f60f7458a108fd85,0xdcd628423f6137358a10,0xabd849cd62842bb60a73,0x58a10a7f855cd628429f,0x2157358a108fd8790d62,0x842bb60a4358a10cbf74,0x50d62842bde054358a10,0xabf845c5628423f61d63,0x94a10a7f8558e5284337,0x5cd6394a10ced7558a52,0x8433b5cd6294a108ff83,0x5d9528423f61b7354a10,0xcef7458952842bbe0d62,0x54a10cef73589528433b,0x58b7154a109f980dc552,0x8423f61d65d0a10c7d75,0x59742842bbe0965d0a10,0xcbd75593428423f61d65,0x90a10c7d75596428423f,0x61d6390a10cdd7358e42,0x8432f5d94390a10e9d63,0x50e428433b5d56290a10,0xced7358a42843ab50d62,0x90a10ead65d0a428423f,0xe157650a108ff835d942,0x842afe156450a10c7d86,0x5d4428423f61d6510a10,0xc7d7559442842bbe0965,0x10a10cdd655cc428433d,0x5957110a10cf9655c042,0x8432f5d162cca10cf962,0x5c3328423f61d658ca10,0xc7d7559632843375cd63,0x8ca10ced7558a328433b,0x5cd628ca10aed8654a32,0x8433b5d9528ca10e6d65,0x54a328433d595718ca10,0xcf5635c6328423fe1576,0x4ca10c7f855d9328431f,0x215764ca108ff845d932,0x8429fe15764ca108fd86,0xdd5328423f61d654ca10,0xc7d75595328423f61b74,0x4ca108ff865d1328427d,0xe05744ca108fd8759132,0x8432f5d1644ca10aef82,0x59132842b7e15634ca10,0xcdf7558d32843375d563,0x4ca10adf8458d3284337,0xdd1634ca10cdd7458d32,0x842b761a534ca10cdd76,0x94d32842f6602534ca10,0xadd8654d32843375d953,0x4ca10e5d6554d32842b7,0x61a434ca10cdd7690d32,0x842f6602434ca10add86,0x50d32843375d9434ca10,0xe9d6450d32842bbe1562,0x4ca10cef75589328433b,0x5d5624ca10cef7458932,0x8433b5d1624ca10ece53,0x58932843b354d624ca10,0xece4358932843b350d62,0x4ca10aed86949328433b,0x5da524ca10ecd6394932,0x842bb619524ca10ced76,0x549328439b595524ca10,0xecd63549328433758f71,0x4ca10ced62dc5328427e,0x603714ca10cdd635cb31,0x8433b5c962cc610c7d75,0x59721842bbe0965c8610,0xcdd865cf218433759573,0xc8610dd9805cf2184337,0x5cd63c8610ced7558b21,0x8433b5cd62c8610aed86,0x4cb21843b358d32c8610,0xcf9655c3218437a4c970,0xc86109fb805d521842bb,0xe0965486109fb805cd21,0x843375cd6348610ced75,0x58921842bbe0d6248610,0xced7358921842bb61932,0x48610ecd634c921843b9,0x5895148610ed563cc521,0x843b958b3148610bf180,0xcc5218423fe1175d8d10,0x8ff825d7634423fe1574,0xd8d108ff825d3634423f,0xe1572d8d108ff845cb63,0x4432fe1172d8d10cbc84,0x5cb63442afe1172d8d10,0x9bf845cb6344337d8d72,0x98d108fd85dd1634423f,0x60b7458d108fd84dc963]) else (if j<7 then (natLimbs [0x9264c984,0x25d4966255c951250893,0x3246c90c23f48ee23348,0xbe2298897222087921cc,0x86d2154846210083a20d,0x82e20a081020047f21f,0xb07dd1f387bf1e9c7981,0xe2477a1dac75c1d34747,0x1ce07291c8c7141bf06e,0x41b546cf1b246ba1ad06,0xa51a346871a0467b19b0,0x666195c6511908633189,0x615183c60017c45e217,0x4c5b2166858b15cc55b1,0x53053d149451613f84d4,0x12f04a4125448611dc46,0x8116444a111043e10744,0x50ffc3f00f843c90ee8,0x3a20e703840db03540cf,0x3240c302f40b942cd0a,0xd429d0a1426d093022b0,0x8281e907201a70618165,0x4ec12304500fc036c0b,0xa026406f011403f00c00,0x1800023f61375582318f,0xd82dd5608c6b7e0d7558,0x2318fd85dd1608c63f61,0x77258231abf845c9608c,0x63fe0172d91318ff825c,0x3644c63fe017690931af,0xb8058a604c73bdca6258,0x131dd773dc5604c6afe0,0x17559031abd859c1640c,0x6afe157059031cbd755c,0x1640c7ade057059031af,0x985dd1600c6bee157458,0x31ef3815d1600c63f61,0x77458031a7f805d16588,0x69fe017259621a7d849c,0x1658869f60a7059621a7,0xf845c1658871f5d17059,0x621a7f825c1658871f5c,0x970596218fd84dd56088,0x63f6177458221abf845c,0x9608863fe1573d91218f,0xf805cf644863fe0d70d9,0x1218ff805d7634863fe1,0x570d8d218fd85dd16348,0x63f6037458d218fd84dc,0x163486bb60a7058d21cf,0xb709c163486afe117058,0xd21aef825c163486af61,0x7058d21cf9701c16348,0x6b7e0d6558d218ff805d,0xa534867de057094d218f,0xd87d91534863fe017614,0xd21cfa865c0534873e61,0x97014d21df1815c05348,0x63fe017690d219f7815c,0x2434863fe157650d21cf,0x7815d9434863fe017650,0xd218ff87595434863f61,0xd6550d21adf835954348,0x67d6177150d21cf565dc,0x5434867d6037150d21af,0x78058e514873d58d7094,0x521de5825c251486bd60,0x36354521b778558d5148,0x6f96023254521fc5434c,0x9514867de157090521de,0x5325c24148779e097550,0x5219f7805d5414876d5d,0x54350521de5754c94148,0x7f154d32505219f7845c,0x3314877550d70cc521de,0x5825c3314877950970cc,0x521de5825c0314863fe1,0x573d81218fd8794f6048,0x797d4e53d8121aed8294,0xf604863f61d53d81218f,0xd8714f60486af61053d8,0x121af58114f60486be60,0x53d8121cf5735476048,0x79dd4d51d8121e755354,0x760487b94c951d8121cd,0xd7358e60486bee016398,0x121d757554660487755c,0xf3198121db781dd16048,0x6af6126358121cbf7498,0xd6048737dce6358121cb,0xf7458d6048737dcd6358,0x121db774dc56048779dc,0xb7158121d77755456048,0x76ddd15158121db774cc,0x56048775dcf31581219f,0x581dc152c433b58b704c,0xb109f581dc132c433de1,0x97548710cf7865cd21c4,0x2f9e0132487108fd84dd,0x5638423f60b7558e108f,0xd85dd1638423f60b7458,0xe10af7815d1638423f61,0x77258e108fd84dc96384]) else (natLimbs [0xde63198a,0xe61c983660797e25f297,0x8e5d4973a5b696c25aa9,0x66e58c961a58095c6562,0x954e53b94d652f94a652,0x3945250593fe4f093864,0xd2930e4bd92ba4a89266,0x4939236487920647b91d,0x6466918245a915244e91,0x2244290ce42d909e4189,0x264038fd23ee8fa23e2,0x8f4e3cd8efa3af8e5e39,0x18e0a37c8dda3708d863,0x5b8d3233d8cba3288c8a,0x31c8c363078b9a2e08b6,0xa2b98a862928a0e26b89,0x2a229888e21d885e2088,0x7e61f387921de871a1c0,0x86ea199862a18485fa16,0xf8582151850a13c84da1,0x3084aa11284321068402,0xe883660ca82ee0ac825,0x208e822208281f206d81,0x7a04f810203a80ae0258,0x7e019804e0047fd5fef,0x7fa5fda7f51fc57efdfb,0x7ea9f9b7e55f867e01f,0x717d89f5c7d59f477d05,0xf327c8df1d7c15ef67b9,0xded87b49ec37ad1ea57a,0x59e7e79bde697945e397,0x8a9e247855e067801df1,0x77adde57759dd07729dc,0x476f9db87681d9a762dd,0x8575d9d677561d527531,0xd467501d3a74add25745,0x9d107405cfb73b1ce673,0x5dcbf72e5caa7291c957,0x219c6e71a1c597129c3b,0x70d5c2f7081c087009bf,0x36fb5bde6f3dbc96ee9b,0xab6e71b8d6df9b786da5,0xb5a6d51b456cfdb396ca,0x9b1b6c55b0f6c25af16b,0x89ad36b11abe6abda976,0xa21a7969a9a646979a58,0x6925a4368f5a2e68a1a1,0x6829a0467f99f867c99,0xda672d9c566d99b06685,0x99265e99746595956654,0x194164c992c645190e64,0x2190263cd8db63558c66,0x3018b162ad89c6259887,0x61e187261b185d615d84,0x860e5833609181e603d8,0x95fe97eb5f957d65f1d,0x7b85ea57a35e517855df,0xd7705d857525d317345c,0xb971f5c1d6f85ba56da5,0xb096b35ab569e5a19677,0x59c5662594d64d591d64,0x158c962c587560e58215,0xf957a95e457555c656b9,0x59f566558a55ed56c557,0x554e54fd53054a951b54,0x314fd53b94df531d4b85,0x28148851e54735191455,0x511942e505941050293f,0xb4fd53e64f813da4f513,0xce4efd3b94ecd3ad4e55,0x3864ddd3684d893534d1,0x133e4cbd3204c4530b4b,0xf12ed4b9d2e14b6d2cc4,0xaf52ae4aa12a24a2927b,0x49d526f498124848c122,0x148491fa47891d347111,0xb54699197464518245cd,0x164455514644dd128444,0x110143c90ec43750ce42,0xfd0b942cd0a442790984,0x20107141890534111035,0x40bd029408d01d405d01,0x1402d0053ffcff93fccf,0xed3f9cfe13f6cfcc3f18,0xfc03ee8fb43eb8fa83e8,0x8f933e10f7e3dbcf603d,0x68f543d38f3f3ce4f333,0xc90f153bd0ee53b34ebe,0x3abcea03a44e8239cce6,0x43954e3d3894e16381cd,0xf837a4dda372cdbc36b4,0xda73684d923630d7d35b,0x8d683588d533510d3534,0xbcd2033fcce7333ccb73,0x258c7e31bcc4530b4c1e,0x2ff4bee2f7cbd02ee0bb,0x22e8cb942e14b762d9cb,0x582d24b432cd0b2e2ca0,0xb222c4cb042bd4add2b3,0x8ac82b08ab32ab4aa72a,0x3ca6e297ca592928a3b2,0x8b0a1d28389f6279c9d8,0x27009ba26ac9a5267c99]))) else (if j<9 then (natLimbs [772276320,0xc82105f06120c2008101,0x6020c04180830104010,0x10a02080410381820000,0x8000000001c0030c040,0x800004000854001054,0x10082000406010007800,0x5060008000c041000200,0x400054104000000061,0x80826182000400002000,0x4820b0c0410001618241,0x40e0904102020504100,0x2000015280820281020,0x200180040000205420,0x40000000100000818004,0xe0010002000810002,0x40e0a9586010c2122,0x8220850221018001044,0x10882000304140456460,0x811650a85040c05020c0,0x5026002c0068008501a0,0x2140400025650386110,0xa0402881910215510415,0x42b220800805420b854,0x20b85020b85020b85020,0xb85020b85028302100a0,0x5800a8407c004000a858,0xa84170805430b8402a,0x185c20150c2e100a8617,0x805430b8402a1848201,0x50c00170a8615090402e,0x20002a10541098542088,0x5c2a185c20150c20170a,0x86070401800204820080,0x308060010c05020c0502,0xd95f651d92f645d8ff63,0x9d8cf62dd89f621d86f6,0x15d83f600d7eb5e2d74f,0x5c4d6fb5afd68359ad60,0xb57cd5db567d563552d5,0xf53dd4df531d4af525d,0x47f519d44f504d3fb4f8,0xd3a74e3d3774ced3234c,0x2d2cf4add27b498d24b4,0x8cd1af453d13743ed0e3,0x429d08f414d0173f6cf9,0xf3d8cf4b3cccf1b3b7ce,0xc73a2ce4f360cd47342c,0xcf3336cc572fdcb732d6,0xcb1f2afcaa729aca5328,0xeca23282c9f326dc99f2,0x61c94b24cc91b240c8eb,0x22bc897216c843201c7c,0xb1ecc79b1e0c7471c2c6,0xcf1a4c657186c60317ac,0x5d316ec55b147c50713b,0xc4d7126c48311ac45310,0xec3ff0f9c3cf0edc39f0,0xe1c36f0ccc31b0c0c2c7,0xabc273096c21f081c1c,0xb06cc19b060c147039c0,0xcf02dc09f021c04b003b,0xff6ff7bfc6febbf96fdf,0xbf66fd3bf36fbebee2fb,0x2beb2f9dbe3af7fbde6f,0x6abd92f5ebd62f52bd32,0xf46bd02f31bc8af13bc3,0x6f07bbe2ee9bb8eeddbb,0x5eec8bae6eb3ba92e9eb,0xa62e92ba32e86ba02e71,0xb9aee65b97ee59b94ee4,0x4b8fae38b8cae23b852e,0x5b7fedf9b7aaddbb732,0xdbdb6deda8b68ad93b61,0x2d7eb5bed60b56ad4bb4,0xced24b47ad18b426d03b,0x3d2ceeb3a2cd9b306cbb,0xb2b2ca6b25ec88b20ac7,0xcb1dac67b186c5bb132c,0x3db0dec31b0aec25b05a,0xc07b006bf2af8ebddaf5,0xebd1af0abbcaeb6b9eae,0x3eb80ada2b59ad2ab44a,0xcd6b2faca6b23ac52b0e,0xac22b02abceaedab9eae,0x1ab6eaccab1aac0aaeaa,0xabaa96a96aa42a81a9ee,0xa75a9bea69a98ea54a91,0x6a36a8c2a21a84aa03a7,0xf69e5a77e9d9a74e9cda,0x71e9b8a6ca9aca69a997,0xa622982a5f2976a59e96,0x1a54a943a4d2925a4369,0x7a3e28e9a36a8d4a33a,0x8c8a30a8bca2b68a7a26,0x2889a1ea86ba196856a1,0x42841a0ca82ca09a817a,0x467f99faa7db9f327bd,0x9ede7a89e8a7939e1277,0x59dbe7609d6a7429cce7,0x1b9c326fd9bde6f19bae,0x6dc9b5a6c79ae26a09a4,0x668299ce65b995664698]) else (if j<10 then (natLimbs [264192,0x400002000000030010,0x204040018284058008,0x241184000000000c100,0x4080410000004080,0x30402080c102020d050,0x40300160820004000000,0x5102030416002050428,0x8002040910214040000,0x800f0704140416083c,0x10002003810028080010,0x202881010cc0098208,0x2d44148810002000002c,0x10000080010200820582,0xb04160d002810106068,0x8005001a0020000103,0x80010028110800002,0x810100001020404040a,0x94041000000000102020,0x10002000406080010,0x40008200000000003040,0x140800008102,0x2001410000014080c30,0x4040b0c041008b040000,0xa020000100820404000,0x202000c02000c00008,0xc3010704600402040408,0xc04101006020e4b81c0,0x6000001010202002010,0x186020800008c3010604,0x400004080c120824104,0x6010800000180,0x82018381048808081418,0x8200000002020f04000,0x80010000080000001010,0x200003040010200001,0xa0800304002820304,0x4080150488080a50,0x104a5041008201008208,0x81040241042a0208820,0x801504040b608444040c,0x18223040000200000040,0xa2000200200801,0x406084010000000106,0x8009040000200181001,0xa240c101030400b820,0xc0419800800482230412,0x80002c1048402010208,0x6070008180040c0a04,0x1000200040c002000400,0x2000030400080000c5,0x62040204100b00101020,0x81004150010102000400,0xa00200002040046042,0x1ac009800801,0x402182100418070802,0x18210040080209040218,0x82000000e08240c1000,0xd0402182041810000080,0x1000030200081c00206,0x100100804304100800,0x804180e001c002000810,0x2010c1a0020204004c,0x8820000080b001008161,0x82020486020986081220,0x40380080008043070408,0x804003020604080,0x8243040c002100486100,0xa0208180040008081010,0x24304000e00100020800,0x12182000700090c04160,0x121e00221a002000206,0x100820004974008868,0x20800020080100400000,0x408000043000581040,0x40b0c10186092c100140,0xb0c1110200081c002000,0x10c121820104000ca08,0x810080010c121808221,0xa042030243049c22080c,0x4308960d0c1a00200070,0x800004000808100020,0x2040208181416002c002,0x1040000245048608000,0x100000800200020005,0x60c0410b82000000000,6033408,0x2e0800101060,0xe0010000000080004014,0x182130942c3090213c18,0x41307020e04108838107,0x20a0410b02130904122,0x8410042208401038210,0x40e0848108020001004,0xb82100400024084010,0x80200041018060018560,0x104c2a10002a104c122,0x30c2e15090008200c800,0x38901800423042215030,0x607042a081c180c00200,0x20c0411182100402085,0xc10902020c100000020c,0x4180820703041004000]) else (natLimbs [193,0x202600802080c100020,0x80c1001a600800002098,0x100c008000000000000,0xc100000020000004000,0x800204000002b1006,0x188d8410002040000200,0x34100020404040834100,0xc08042041808ac10,0x692b105010223040020,0xc2341066504048981108,0x3001008b810100060400,0x200003040000,0x808204061020b04,0x306040c0a0818,0x30342040000001806080,0xe0800000304000000000,0x80000000001010000002,0x141000408000040000,0x203a0840000000004,0x80000000000000000,0x40000000205040008015,0x4000000000001020204,0x80000810102000000,0x1000200001000000000,0x2820000000000100000,0xa080010182000000404,0x8541000200141000408,0x14100040a14100040a14,0x8120810000002000010,0x88244608400141000,0x60814100002820800000,0x1000200000000048a080,0x45042408000001040000,0x20004020800122804240,0x82450401102000000c10,0x8080000000c1000])))))
def g249H6 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0xa41dd8420000902c,0x604420c510660000,0x6133a04de00823c2d068,0xf29aa026c3560083307a,0xb808c02a60aee0766424,0x1731309440bff4215943,0x8980f71fe45f200af71a,0x50790000a4187444904c,0xc18f7065d43b70b30000,0x71c196260b60000206d,0x3047b015000050bb0000,0xf362000000000000,0xc0a80000c41500bc,0xc6ae000000b20477b009,0xb05f40bda0110000,0x20a230c720b165552410,0x400c54aa2056d018b03e,0x242790b4e05ae4aec429,0x3030c017108750a72604,0x2006a2ae009b0000f504,0xa412412e80930000802b,0x4200000c0c90000e095,0x2021107020079409701a,0x204b58724c35077b005,0x409e773d9800106bf0a5,0x9061b4263003506e5080,0x740d0000e4782357605c,0xc07e7051c019314ff416,0x8261b0ad4067d42a6033,0x671e10be009f60a4114d,0x505300910423306c1428,0xa07110a3941bc0a9d132,0x797ff08da01bf03fa8ae,0xd207f049a09c00008055,0xf01ea08a000051b5e0c4,0x507d2102b4500000506a,0x90af2436408c007c3092,0x70a02064c0864802f202,0x313d004e9054d425f762,0x5479e09d4081b001,0xb417905045050000141f,0xa0ca205d373f0000171d,0xb97da0ba000050880422,0xd01d0000a43190c3e08b,0xa0ab70b00158904f200e,0xc4c7a052809690350000,0x2002f0aac03b887b700d,0x919ba04870167089,0x5028e73c505b440870b9,0x2720e078a07252888413,0x10451981d400d08296b8,0xa04be02de0b87013,0x90223032e09871bcf024,0x8159a42c4110007530a6,0x914e3039d437a03c8020,0xd91e304670433038a42b,0xc37dd43a335a30365099,0x6034d04ad439b097,0x402ec43560acb1313040,0x4090f40f10c65042001c,0xc03a915a909a300b0000,0x30c89411301fe124d05e,0x50c1e07f508f407b400f,0x7074602f7029e0622343,0x943210c00000141c0000,0x742f206940c2c08e,0xd059b023825540007085,0xe06f006380121031a057,0x87179060d5030037e014,0x40b5217d0000,0x14340000000026b90000,0x30583073b01020b7f025,0x90a14041b0278443,0xd24af03d0000273e0004,0xb13400003608,0xa430b084c20800003d00,0x79603351d0a18190046,0x4c344702113e071c2400,0x201494a0a124966007d,0xa8030904480042072117,0xb0415002e01060b0000,0x1013f32001a21060709,0x102102a060e011a0e0b,0x11b440c1d0011050402])
def g249D7 (j : Nat) : Nat := if 9 ≤ j then 0 else (if j<4 then (if j<2 then (if j<1 then (natLimbs [929763941,0x84fd760ca10bf2e0194,0x21b758f31842fcb86630,0x86dd634c610bbce790c2,0x1775cf2184376b164308,0x5f970c8610ddac490c21,0x3f5d7634427eba6c6884,0xfd72d8d10dbec731a213,0xfdd1634427fb92c6886d,0xf6358d109fcec31a215f,0x9d463442beba8c6885be,0x7418d10b7ae831a21b75,0x8c63442f7390c6885ed7,0x218d109fced21a213f5d,0xa43443cfa1c86885ee72,0x90d10bdae521a217d5c6,0x43442fcb8486884fe765,0xd109fcec21a213f5d84,0x3442fab8886885f97010,0xd109faebb12213f5d362,0x4427eb9ec4885de73989,0x10bbae731221bbd8a624,0x427fba2c4886bf745891,0xd78e8b12213fdcd6244,0x2dfba2c4885bc7458910,0xddec4b12213f9d862443,0x76b10c4884fe76949109,0xfaed29221dbd4a52442f,0xab8ca4884fe76549109f,0xcec292213f5d852442ef,0x398a4885dd7314910bea,0xe2292217e5c0524427f3,0xb684884fd76d0910beae,0x3a12217e5c3424427f3b,0x484884fd7690910d7ec9,0x21221ebd0a42442fab8c,0x84884fe76509109faeca,0x12213f9d8424427ebb08,0x48857e7510910afaea21,0x221afd9042442ef39884,0x885dd7310910beae2212,0x217e5c0424427f3b6648,0x84fd76cc910b7ce99922,0x16f5d3324436fb1e6488,0x5f571cc910bf2e199221,0x3f9da324427ebb464885,0xf5718c9109fcec992213,0xf5d9324436fb1a64884f,0xe760c9109faec192217d,0x5c432442fcb8064886df,0x63cc510bf2e198a217d9,0xda31442fabac62886f76,0x58c510deacb18a217d5d,0x231442fab9c62885f572,0x8c510fae6518a21f54ca,0x31442fbbaa62886f7654,0xc510deaca98a217ddd13,0x1442faba262887d7634c,0x510fa8c698a21f590d31,0x443eaa1a62885f7724c5,0x10dbec698a21779cf214,0x42eeb9e42886ef62c851,0xbf2e190a217d9da2144,0x2fabac42886f76588510,0xdeacb10a217d5d221443,0x7bb2442886f56488510b,0xeae710a217d5ca21442f,0xbbaa42885f57548510de,0xeca90a21bd59521442fb,0xba242885f57448510dee,0xc890a21bd59121442fbb,0x9a42885f57348510fcec,0x490a21f918921443f3a9,0x242887e45248510fcc84,0x90a21f950921443f3192,0x42887e53248510ddec49,0xa21b7d8f30442fab8e6,0x887d531cc110df6cb18,0x221be59630442fcba460,0x885f9738c110fe4a3182,0x21fc54630443f920c608,0x87f1418c110fe4631822,0x1fc4c630443f910c6088,0x7f1218c110bf6e898221,0x7e5d130443f9b8a60887,0xf0714c110fe4a298221f,0xc54530443f920a60887f,0x1414c110fe46298221fc,0x4c530443f910a60887f1,0x214c1109faec982217dd,0xc530443ea98a60886ef6,0x2c8110beae390221f948,0x7204427ebb240885f771,0x48110fca4290221b75c9,0x6304376baac4086ed735,0x88109faeca9021b758d5,0x204376b12a4084fd764c,0x810cfaca99021af99132,0x435eb2264086dd634c8,0x10ddac4990215d5d4314,0x86daba06290fc5320c52,0x1be2e018a432fdd16244,0x2babac42887d1314c110]) else (natLimbs [0xfea4398,0x221fe59630443fcb2460,0x887f9548c110ff2c7182,0x21fe98a30443fcb14608,0x87fa528c110ff2a51822,0x1fe90a30443fca146088,0x7fa328c110ff26518221,0xfec8630443fc90c60887,0xf8764c110ff6e898221f,0xe5d130443fdb2260887f,0x9644c110ff2a898221fe,0xd8930443fd31260887f9,0x624c110ff0c498221fe9,0x930443fca1260887fb7,0x14c110ff2e298221fec8,0x530443fc90a60885ff74,0x4c110bfae898221bfd91,0x304437fb1260885ff714,0xc110bfae298221fd9453,0x443faa8a60887f6414c,0x110fea8298221fd8c530,0x443fa98a60887f6214c1,0x10fea42982217f5d7204,0x437fb2e40886fd65c811,0xbfae790221bfd8f2044,0x37eb1e40887ed52c8110,0xfda6590221fd54720443,0xfa98e40887f930c8110d,0xfec890221bf59120442f,0xfb9a40885fd7348110df,0xec690221bf58d20442ff,0xb8a40885fd7148110fec,0xa290221fd54520443fb2,0xa40887f54148110fec6,0x290221fd4c520443fb10,0xa40887f52148110ff280,0x90221fe4c1204437ebb2,0xa4086fd764c8109feeab,0x4633fdd1608c67fb92c,0x118cfd72d91319fae1b2,0x2633f5c3624c67ebb484,0x98cfd72d8131d7aeab20,0x63af9c1640c75eb82c81,0x8eee7058831ddae0b106,0x3bedd1600c77cba2c018,0xefb7258031df2e4b0063,0x3fdd1600c67fb92c018e,0x7d7459621cfae4b2c439,0xf9c1658873eb82cb10e7,0xd6554a21beae198c433f,0xdd5608867fba2c110cff,0x7358221dea82b04433f5,0xcf644867eb86c890cfd7,0x5d8d219fae1b1a436f5d,0x2634867fba2c690cff70,0x58d219faed29a43d7d4e,0x53486f6b94a690cfd761,0x4d21b7ae829a437d5c45,0x3486fd380a690df97014,0xd219faed21a437b5ca43,0x4867ebb28690df77150d,0x21b7ae9a8a437b5cb514,0x86fabaca290ef5639452,0x1beae128a43bdd8d5148,0x7f3192a290fe53254521,0xbeaeb20a43f94ca41486,0xfab848290df57550521f,0x6a86a0a43f94c941486f,0xaba66290fd543cc521fc,0xa8598a437d5c331486f6,0xb966290cfd764c521bea,0xe018a433f5cf604877aa,0x8ec090dbf74581219fee,0x8b00433fdcd600867ebb,0x2a5884fd764cb10ddac4,0x996217d5d521c437ab2a,0x43885f57348710fca649,0xe213fdd5638427fba2c,0x7084ff7258e109faed21,0xc21b758e43843cfa1c87,0x85ee7290e10bdae521c,0x217e5c2438427ebb2870,0x86dd6350e10beee2a1c2,0x13f5d843842fcb808708,0x4ff7558a109fee8b1421,0x3fdcd628427ebb4a5086,0xed6294a10edea5294213,0xf5d95284376b12a5084f,0xd7614a10bbce62942177,0x5cc52842fab88a5085f9,0x7014a109faeda1421af5,0x9342842fcb8685084fd7,0x690a10ddac521421ebd0,0xa428427ebb285086bd64,0x50a10ddac4a14213f5d8,0x42842bf3a8850857d751,0xa10bbce621421775cc4,0x2842fab8885085f97010,0xa109faed994216f9d332,0x842deba665086dd63cca,0x10bf2e1994213f5da328,0x4376b1465085f5718ca1,0x9faec99421b758d3284])) else (if j<3 then (natLimbs [0x42febacc,0x4886ff6598910bfae731,0x221bfd8e624437eb1cc4,0x886ff7458910dfae8b12,0x21bfdcd624437f39ac48,0x86fd7358910df8e6b122,0x17fdd5624437fb2ac488,0x6fe6558910dfacab1221,0x7fdd162443dfba2c4887,0xbc7458910dfec8b1221b,0xf59162442ffb9ac4886f,0xf6358910dfcc6b1221bf,0x58d624437e31ac4886ff,0x6258910feee2b12217f5,0xd4624437eb28c4885fd7,0x318910dfac6312217f5d,0xa52442febaca4886ff65,0x94910bfae729221bfd8e,0x52442feb84a4885ff765,0x4910dfceca92217f5d95,0x24437ebb2a4885ff7354,0x910dfec6a9221bfd8952,0x442ffb8aa4887f671549,0x10feae2a92217fdc1524,0x42febb0a4885fd701491,0xbfaeda12217f5d74244,0x37fb2e84885fd70d0910,0xbfaed212217f5d642443,0x7fb2c84886fd6590910f,0x7ec9212217f5ce424437,0xfb1c84886fd6390910f7,0xa8721221fb58a42442fe,0xb8484885fd7650910dfe,0xcaa1221bf595424437fb,0x1a84886fd6350910fdac,0x4a12217f5d842442feba,0x884886ff6510910dfaca,0x21221efd9042442feb80,0x84885fd76cc910fbec79,0x9221bfd8b32442feb866,0x4885fd768c910bfaeb19,0x221bfd96324437eb2c64,0x885fd738c910dfec7192,0x21fb58a32443f6a94648,0x85fd708c910bfeec9922,0x1bf9d932442febb26488,0x6fd764c910bfeea99221,0x7f5d5324437fb2a64886,0xfd654c910bfee8992217,0xf5d1324437fb2264886f,0xd644c910dfec699221f7,0xd8d32443ee31a64887de,0x534c910fbaa699221f79,0xd32443eea1a64886ff6,0x24c910fdcc499221fb58,0x932443f729264887ed52,0x4c910bfee299221fd9c5,0x32443fab8a64885ff704,0xc910bfaec192217f5c03,0x2442feb9662886ff62cc,0x510dfac598a217f5c331,0x443fab2c62887f5648c5,0x10feaa918a21fd58e314,0x43fab1462887f5528c51,0xfea6518a21fdd953144,0x3fab2a62887f7644c510,0xfeac898a21fd55131443,0xfbb1a62887f6724c510f,0xeae498a21fdd8931443f,0xb31262887f5624c510fe,0x8c498a21fd94931443fa,0xa9262887f6424c510fea,0x8498a21fd8c931443fa9,0x9262887f5704c510dfec,0x498a21bf58931442feba,0xe42886ff65c8510dfacb,0x90a217f5cf214437fb1e,0x42886fd63c8510fda659,0xa21fd4c721442feb864,0x2887f56588510feac910,0xa21fd55221443fab1c42,0x887f56288510feaa510a,0x21fd4ca21443fb3aa428,0x87f57548510feeca90a2,0x1fd99521443fab2a4288,0x7f46548510feec890a21,0xfd59121443fbaa242887,0xf55448510fece690a21f,0xd5cd21443fbb1a42887f,0x66348510feac690a21fd,0x18d21443fba9a42887f6,0x5348510feaa690a21fd1,0x4d21443fb21a42887f54,0x348510feec490a21fdd4,0x921443faa9242887f732,0x48510fea6490a21fd5c1,0x21442febaa42886ff654,0x8510dfaca90a217f5cd2,0x14437fb1a42886fd6348,0x510fda6490a21fdd4521,0x443faa8a42887f731485,0x10fea6290a217f5cb304,0x437fb1660887dd32cc11]) else (natLimbs [661147040,0x98e12d0250848e08fe11,0xd02328456088e10d0212,0x841608060fd01f083ce0,0x7760ea01cc838a06f60d,0xa01ae834a066e0c80188,0x830205e60b9016a82c20,0x5660a8014a828a04f609,0x901288242045e0880106,0x81fe03d607400dc81a60,0x31e06100ba815e028e04,0xe008e810e01fe03c0070,0x80d2018602d005280920,0x10601d0032805a009e01,0x1001c802e00360001bf5,0xd5608c77eba2c118efd7,0x358231dfae4b04637f5c,0x2624c6ffb82c498dfd70,0x90931bfae530263bf58a,0x604c6ffb92c098efe625,0x8131dfac4b0263fddc56,0x4c77eba2c018efd7258,0x31dfaeab0443bf5d160,0x8877eb9ac110efd72582,0x21dfaa4b04437f5c2634,0x877fba2c690efd7458d2,0x1dfee0b1a43bf9c16348,0x77eb82c690efc7058d21,0xbfeeab1a43bf59563486,0xffb82c690dfd7694d21b,0xfae129a437f5d9534877,0xfb22a690efd6454d21bf,0xaec29a437f5c053486fe,0xb848690efd6550d21bfa,0xe1a8a43fd58d51487faa,0x1aa290ff57254521feaa,0x6a0a437f5c3314877f29,0xec090efd53d8121df8a7,0xb02437f5ce604877eb1c,0xc090ff55198121fee633,0x243efdd160486ffb9ac,0x90efe6358121dfac6b0,0x243fddc560487faa8ac0,0x90ff73158121dfae8b00,0x43bf5cd600877ebb2a58,0x87f57154b10bfee0a962,0x1bf5d932c43fab8a6588,0x5ff704cb10dfaeab1c21,0xbf5d1638437f392c7086,0xfd7258e10dfae2b1c217,0xf5ca438437f3aac5086f,0xd7558a10dfae8b1421bf,0x9cd628437eb9ac5086fe,0x4358a10dfa86b1421bf5,0xc562842febaca5086fd6,0x594a10bfae729421bf58,0xe528437ebb2a5085ff73,0x54a10dfac6a9421bf589,0x52842ffb8aa5085fd75d,0xa10dfacba14217f5d64,0x28437eb2c85085fd7390,0xa10dfac721421ef50e42,0x8437eb2a85086fd6350a,0x10bfaea21421bf594428,0x437eb1665085fd758ca1,0xdfacb194217f5ce3284,0x37eb1c65087ed528ca10,0xdfaec994217fdd532842,0xfebaa65086fd654ca10b,0xfee8994217f5d1328437,0xeb2265086fd634ca10fb,0xca699421f754d32843ef,0x21a65087dd434ca10dfa,0xc499421fb94932843f6a,0x9265085ff714ca10bfae,0x598c21bf58b318437eb1,0x263085fd75c8610dfacb,0x90c217f5cf218437eb1e,0x43087ed32c8610bfaea9,0xc21bf59521842feb9a4,0x3086fd6348610fda6490,0xc21fd54521843fb98a43,0x86fd75d8d10dfae9b1a,0x21bf9cb634437eb96c68,0x85fd75d8d10bfae9b1a2,0x17f5cb63442feb94c688,0x6ff7458d10dfae8b1a21,0xbfdc9634437f392c6886,0xfd7258d10df8e4b1a217,0xfdd563442ffba2c6886f,0xf6458d10dfac8b1a21bf,0xd8d63442ffb92c6887f7,0x7158d10bfae431a217f5,0xda43443eeb1c86885fd7,0x290d10bfae121a217f5d,0x943443eeb1a86885fd76,0x10d10bfae021a21bf9d7,0x624437ebaec4886fd74d,0x8910dfce7b1221bf5cf6,0x24437f21ec4886fd43d8,0x910bfaebb12217f5d362,0x4437eb26c4885fd73d89,0x10dfcc7b1221bf58f624]))) else (if j<6 then (if j<5 then (natLimbs [0x48de9191,0x22ca44a487e90d1214a4,0x1e482690311faa3ee47b,0xe8f411e2a3ba47568e81,0x1c8a38646ee8da11b0a3,0x52468e8ce1194a31a461,0x68c21182a2f645ce8b61,0x164a2be455e8aa114aa2,0x8644f689b1130a256449,0x688f1118a222442e8811,0xfca1ea43b687410e2a1,0xb6434686710c8a18642f,0x685d10b4a15a428e84e1,0x90a116420683e1076a0,0xde419e831105ca0ae413,0xe8241040a07240d68171,0x28a04e407e80c1010a0,0x16400e7ff0ff69fe23fa,0x67f30fde9fae3f3e7e40,0xfbe9f6e3ebe7d50fa09f,0x323e4e7c60f849f023de,0x67ba0f6e9ece3d867ad0,0xf529e963d0e7a00f3c9e,0x6a3cbe7960f249e3e3c6,0x678a0f0a9e0a3bf677c0,0xeee9dd63b9676e0ed69d,0xa63b367650ec49d823ae,0x675a0eac9d463a7674b0,0xe8e9d0e39fe73d0e709c,0xd2398672d0e549c9e392,0xe7220e3e9c7238ce7150,0xe249c3e38567060e069c,0x237ee6fb0dee9bca377,0x66eb0dcc9b8a36ee6d90,0xdaa9b4236666c80d8a9b,0xe35fe6bc0d729ada359,0x66af0d549a9a350e69f0,0xd369a6234ae6910d1c9a,0x2e34466850d0299f633d,0x66790cea99ce338666f0,0xcda99ae334e6680cca99,0x8a32fe65c0cb0995a329,0x66500c9a992632366440,0xc7e98f631ce6360c6498,0xbe315e6290c4c988e30f,0xe61c0c309852308660e0,0xc14981e30266010bf897,0xe62fb65f30bde97ae2f4,0x65e70bc6977e2ee65d90,0xba8974a2e765cb0b8c97,0xe2dfe5bb0b6e96d22d7,0xe5ad0b5696a62d365a40,0xb44967a2cde5990b2896,0x3e2c565870b0695fe2bd,0xe5780ae695ba2b4e5660,0xac495762ac65550aa295,0x322a465440a7e94ea29a,0xe5310a5a94a2291e51f0,0xa38945e289650f0a1694,0x1a280e4fb09ec93c6276,0xe4e909c8937e26d64d60,0x9a29332263e4c3097c92,0xea25be4b4096092b6255,0x64a60946927e24d64960,0x9229232243e483090091,0xf223c647408e291b6235,0x646808c8917e22de4580,0x8aa9146227644b088e91,0xa21ee439086890c2216,0x64290848908220ce4150,0x824903a205640608028f,0xf21fbe3f407e08fa61f2,0xe3e207ba8f661eae3d20,0x79a8f261e2e3c1077c8e,0xe61d963af07568e9e1d1,0x639e07328e521c7e38c0,0x70e8e0e1bf637a06ec8d,0xc61b6e36906c48d761ab,0xe35406a08d321a463440,0x6808cee19be33506608c,0xae1936321063a8c66189,0x630f06148c1618062fd0,0x5f08bd217862ec05ce8b,0x8a16f62db05ac8b4a167,0x62ca058e8b0e15fe2bc0,0x56c8ac615562a705448a,0x7e14d6299052a8a3e146,0x6288050a8a0213ee2790,0x4e889c2135e26804c889,0x8212de25804a88942125,0xe247048688fe11d62360,0x46888be115e227044688,0x7a10ce21504208836104,0x620403fe87ea0fae1f10,0x3da87a20f261e103ba87,0x620e9e1cf039687220e1,0xe1c1037a86e60dae1b20,0x35a86a60d2e1a3034086,0x720cc6194032086320c4,0x6187030886020bee17b0,0x2ee85ce0b8616d02d285,0x960b0615d02b2855a0a8,0xe14e0294851a0a1613f0]) else (natLimbs [0x40c50414,0x43c2c50311050410061,0x7005020fc01415101840,0x20503141010445020503,0x10141044140c504c0171,0x40e970c005040403100f,0x5c5031117140f00948,0xc504c014170c005c5031,0x117140c1454405041305,0x15141000505431314150,0xc140c405041105031412,0x181c5c02215130c00503,0x503141010140c503052,0x2101510441488544c025,0x22151037008854415860,0xb0088905c4c5c0221513,0x14008854411c52215100,0x8545c404120217151300,0x5c50382c017151054085,0xc30017150c485c543050,0x310141044140c504c583,0x141014104030504090,0x69408544171408445c50,0x30014170c445c5031710,0x150c40485c5440912100,0xc18405c3101708405c21,0x410150c5c405430c8310,0x141048505c32308140c5,0xc405431704585c217101,0x50c00542071008044054,0x31017150c40542101715,0xc5c40543c014170c231,0x7005044510140c404450,0x31110082688405c40217,0x100c40085c31410150d0,0xc405031015140c5c4054,0x30cc3101411940440504,0xd0c060011950e041841,0x643020c1043005030014,0x8410c5031343140c410,0xc5030806000711941840,0x36510140c4004185c410,0x17140c41970c5041065c,0x3141041950c504106508,0x61114405031710150c5,0xc405430100171510405c,0x216108017104c4000544,0x1210001715145c405431,0x80170c5c40543108015,0xc54405c310178015105,0xc4054306101780104854,0x28015090400483120017,0x101514485c4054412801,0x70c48405c5441280150c,0x48405c5448017150c484,0x5c54483800012061718,0x4840085c54510c441121,0x5c0c045600510140b0c,0x40503a501c3801414444,0x140c5051041110c0806,0x970c1a0068017140c5e0,0x5038017140c5d005031,0x740140c5d00503401714,0xd005c503a2444017110,0x5c5034017140d005c50,0x31418086050218140860,0x502c0860854405c50403,0x1800017151ad765ad6b,0x5716a6ad425a66b4a168,0xead125a0eb3f1678acea,0x59beb351664acbe5966b,0x28164aac8a5906b1e163,0x2ac5e589eb0f1618ac2a,0x5836b041602abfa57d6a,0xf815eaabc25766aea15c,0xeab8a56e6ada15aeab4e,0x5686ace1594ab1e5626a,0xc2157eaaee55c6ab5156,0x2aabe555eaa9154caa8e,0x5506a9d1534aa5e549ea,0x91151caa2a543ea84150,0xa9f653dea7914eca9ce,0x5386a6d14d2a9965316a,0x6014baa96652b6a5414a,0x2a93a525ea49148aa90a,0x51fea3d1472a8da519ea,0x31145ca8aa5136a24144,0xa87650cea181428a846,0x5076a0c1410a80a4ff69,0xfc13f4a7da4f9e9f013d,0xaa7ae4f3e9e413c2a776,0x4ed69d713a6a7424e669,0xca138ea70e4e069be137,0x6a6e24da69b1135ca6ae,0x4d3e9a41340a66e4cc69,0x961328a64a4c8698d131,0x6a6224c2e9831302a5fa,0x4bd697712e6a5c24b669,0x6912caa58e4b0695e12b,0x4a55e4aa695212a0a536,0x4a4e9471286a4fe49e69,0x39126ea4d64996931125,0xaa4aa493e9241244a47a])) else (if j<7 then (natLimbs [538457089,0x40830182804322401018,0x1c206080904402100881,0xc001a0c31610170c544,0xc2170448401c32304544,0x42170504115050411005,0x4202230008190424112,0x100c0054483150440005,0x432309085c5424100100,0xe048c21506088e050400,0x415048e050430012410c,0x40490432301088c19043,0x12150a00542101508210,0x44031083410c48401c34,0x112100c4a005c3128008,0x4a005430380088e00212,0x83800c481a0e0040d0c0,0x904402430c020c18201c,0x32341100c1c082100440,0x182030c00a20c1c00241,0x23810c40910428414044,0x4881c32508010c208d04,0x40407020842090431110,0x2406104441043110c084,0x44091044111408441110,0x40a00200220850141238,0x10c3018207060810085c,0x40405151014101400504,0x40014170c085c543001,0x7150c00605030017150d,0x80320c50465836014119,0x5820c5041814600d8060,0x503658310141041960c5,0x41018140c4060503058,0x31014105060403600c15,0x141035805c5046442176,0x119109805c4a00d1714,0x1054205c304001710101,0x45440504001517101054,0x502150500141180140c5,0x40017140c1400503121,0x78615105414005040807,0x60504001820005c544c,0x8251510205c5430008,0x251513002094544c0082,0x51513089480544120825,0x15102000505c4c008141,0x71054140050417c02b14,0x121b00645c40d17140c5,0xc5021814170e948c5031,0x714085c50206c4181710,0x5c5020817140c40308c5,0x40c23191410645c5450,0x408651514120618ac604,0x8186182b106050281061,0x80c205c5030800141710,0x605020500140c30502a0,0x86085464403158217101,0x5c5030017140c5c50,0x20017140c505c2001417,0xc205c50304021712101,0x40854484050401121008,0x5c485441715120f005c5,0x3c017140c205f005441,0x740150c4c49001408546,0x1245401510af00217141,0x20d005c5030403011110,0x140c5044405040111100,0xc00445040514110f005c,0x50316110403014018144,0x50031117140c948c5300,0x4c014170f005c5031117,0x140c14504c5441514130,0xc5100543050311141044,0x502c522c015104c45001,0x40c5061340140c450050,0x30511150c948b005440d,0x22c015108893005c4c52,0x2c01513148b00544c511,0x150c005c54484c017140,0xe085f005440217151210,0x5d0054305001411100c5,0x443c583c01410484410,0x4150061202154011130,0x40c450051417110c505c,0x4431710150c5d0054312,0x1740151300505c308c51,0x4c011144450311140845,0x15005041004021710401,0x4085441105041006145c,0x405430502150c48401c1,0x410086a510070c085440,0x5c40825101510205c405,0x441714100c205c405441,0x265150f005c503081710,0x1510085c405441202171,0x513005c503c017140c23,0x5c5440017150c485c5,0x4305021510105c502121,0x7140c005c5031217140c,0x58100c30405100503141,0x48401c1410086c01417,0xc34230050410140b001]) else (if j<8 then (natLimbs [0xc340420,0x70608201c18308010858,0x4824113120d044821712,0x110c48401c3c00808441,0x1611084c442141108484,0x421411030d04442c3111,0x140c003424016080020,0x21217020c58442000d08,0x4834205110800342000f,0x80858103000d0808582,0x80854084838215085,0x82820a12083700217021,0x60c5100443000d0a0458,0x8300080a05004830d04,0x491444308c0080060216,0x8080054203448382010,0x14544c2030212082012,0x20e080c882024108150c,0xc44208048c342034100,0x80c002020301110c1c4,0x4201000d0c085c58308c,0xa04480832308080034,0x2160c060c00202120608,0x20182450608890e08305,0x23100c10402231008085,0x4403160c100c4c405431,0x12406101088202101508,0x54102040811715020c08,0x1121708485420b100854,0x1120708488c883121007,0xc208840312070848401,0xc31007080c8c04483150,0x4405421207088c044831,0x41008144020410084010,0x3100840500c3100b0858,0x944031310140c2a04212,0x23100e04108043494217,0x418208c32310088c082,0x1110140c5011003220c5,0x2c2140308882c211222,0x50c35042140f08948821,0x11408921821404289105,0x405140444188c30815,0x100c882c2221509002c5,0x3111408444018325100,0x822060030223100e0011,0x124060c344022510020c,0x40182031017020c88044,0x430000d24230c41110c3,0xd43100c408c34310050,0x835040030d0500303418,0x40d40010c4418222c111,0xc4c242100f084010224,0x1130c445020d84100c4,0x820443810210128821,0x6080c405408315020a,0x85421110140e1088044,0x44140440282430a08402,0x820a04184021106240c4,0x10183440217100c110e,0x5c08504a208108b044,0x44120709048c21403100,0xc8c04483061108344021,0x2080e040831006080c,0x8c400831110140c34122,0x1110c20882002094903,0x1045440c211440318100,0x89440203810808402054,0x38210084054203080440,0x8c0830322410c8821043,0x382410e088904384224,0x1080d042054310030840,0x188c2041506100e0c182,0xd83230d042000308041,0xc1820308010844182220,0x1110c402020180400d10,0x880c38110400c408c303,0x9060411012070c24182,0x1048c04203171008585,0xc21015084c26008c4171,0x50804408c38340082019,0x1c41006008c2110680,0x15101e00217041e00215,0x41e002070604201c310,0x70a041d003114481031,0x344021702800e005c08,0x38110080c8d004032302,0x8408e042044023800e0,0x441003100c070c402421,0x81081c10911060c0434,0x2010809005020d0c4006,0x10884028014085832008,0x84068040651050402131,0x409945028006090c5100,0x307400806110c0440343,0x80220c4a001c88443101,0x40c190e0194480400643,0x101a005c343804014110,0x10c5038040064b100088,0x2060594341834340140c,0x20182101408360400381,0x40060c590e0408408810,0xc408d0018412020840]) else (natLimbs [0x10430c0c402,0x421210070c4024183112,0x820188031107088844,0x22200080088220020888,0x80207044024210060840,0x302100908401c2111009,0x6104034212200850115,0x140820001c18400045c5,0x30800171410205c21,0x704201c8030807084818,0x21817083890183140e08,0x201c20807120610488c1,0x83810b08581820725080,0x6106450ad2c6050c060a,0x85c21281060c0c1820e,0x6080c805031223088c0,0x2250609088c224a0860,0xc408c214200b0c508c80,0x314044494503422b0840,0x242100708301820d0c06])))))
def g249H7 (j : Nat) : Nat := if 6 ≤ j then 0 else (if j<3 then (if j<1 then (natLimbs [0x6c000030,0x4770118000018005342,0x13d817d40189a2b9e409,0x671052b05822050e008d,0xd081b0000180d85103c3,0x17b80315a08fc000030,0x20700006a0366c0d3738,0x20a20a1207b8416db200,0x9301a6410c59100082ee,0x13e50038a4137792f77,0x70c0a2f9047aa10700,0x2c28821642093811f903,0x4b80904c0dbf02faa05f,0x3a09db013e182fc00001,0xe01ac840bd2094105efc,0x2973412eb1b19c101ce0,0x1cdc0e0813f6e22b9601,0x811071c00b561592e002,0x2044150a873018460def,0x8085b812ba01a02461de,0x1ef4043f1016060eba00,0xb6e021e302f960b0a021,0x200381813bba8940d005,0x20260907eb208410143b,0x3b7d11be80dfd4210b2,0x79512262025c41fc000,0x2109968dcb4cd2d313,0xe5057df071ec002b0247,0xd03208002cd04e884144,0x6b900065851eaa98bc0,0xd9406fa00f350445a02,0x1fc0d3a4072083a9412c,0x820e4cc198880fe800e2,0x3e703bd205812,0xb30c898921063047dc8,0x232c07cb0428d33f6404,0xac10f809f052606a03d,0x348ad000fc900690032c,0x80925804f8080a000030,0xa5603878085ce82480a,0xf9020c5020b86642806,0x46208d220a3601b904c3,0x282e8c0878924ef40956,0x185971bd827cec0a588,0x85089308411342cb6c00,0x150021385b1f8eb02811,0x3c0b00407068394313a,0x2a82900c5a054010000c,0x128020b44c0040202405,0x1442f294302780000c64,0x817034020240c06c06,0x1480324c080181827c64,0x1ccc080040485219c03,0x541200dc80043236400,0x70085200c0e04461,0x10170b8022248019430,0x4c010148f0201108400,0x2d1e2f81206c030bc9c,0x43211c0c00d5100028,0x2a407038a40142d0e800,0x3c121ac7a0181642003,0x13010391ac2e05419,0xf42d098001e01601412,0x30020000d1180000408,0x540800c090248b00000,0x7481010081e8480144b,0x6807008000000f00009,0x2905c1e81b42c1c03894,0x1f4050cc160003901812,0x120289d1a05104811,0x3440005c0a0142d01c12,0xf4061080306c6500c00,0x204319c3c0000c0fc2b,0x43e05c0d034060280d,0x1a4021243e0240f0bc05,0xb4040c4002105000001,0x140902002004170000b,0xc0002b0080002c18,0x40d1fc00010281bc03,0x2c062a402030a904014,0x1015803004000a805,0x5807060160141b00004,0x23c263282e07c0100428,0xe068000042904000,0x20b00002c443f821,0x3f090020580625442,0x802014290005c04c09,0xc020400102c0602810,0x2808116401064302d078,0x1840001c8b0043c01c00,0xac5f0044f0885804409,0xcc7203c0308c0000489,0x102c0806e0001a00c00,0x5811010080140a00001,0x7402c0208c0608808,0x1d040310040301008,0x380009c030001702c04,0x10010003a008040704a,0x40b0341a0ec3d0480a,0xac0043d128180004e,0x2c0603c1f02c080581f,0x2c1e01c450b42d01836,0x4000128360080002024]) else (if j<2 then (natLimbs [0x58800004,0x38ca50509e828ec4cdea,0x9b747c200b6280b5b02,0x623135682478404a8000,0xa03d06444a813ad02e3,0x5002c200a5c02d920a97,0x78300099c47c5a85bc0,0x55cae32c4073191a8012,0xb362909c0cac03e6a41d,0xda83c5c058d0bc0d22fc,0x4194d11d0902342,0x8204c9a6a09f74415f80,0xbf544ce68121c002e206,0x60000d3a0fc880c76110,0x7412070206b4029800b6,0xc06b003a62004bc0f40c,0x1839040c843dd2089b04,0xcf409b0a04b580bc0c21,0x6e82538808680deb801f,0x113eb917112010be091a,0x1fc00000a290f00a850,0x3c8f226540823448a109,0x8dc40b2e900dd0f3b013,0xf14233a01a6019b10b81,0x8878056c000068b7e6,0x319b019c01bef011690,0x820a4bf24896fa0bcf41,0xac082a0541e100f84683,0x7404f4c0276044e00000,0x26e4505280000108754,0x8808c031102d3c417a66,0x727801ff00df101ba410,0x23817c53c1f20122a83a,0x18033103145332cc0b37,0xc1448000000001e0bd08,0x5724822300000c0d69c1,0x4f8196a00a3a8cad04b,0xa19dca1811423154219,0x588182057aaa6c5c1fe6,0x1053271056475659c231,0x995b03d7a4ba3c04e782,0xecd26aa00984dc7a5008,0x3c01ddc40f3d067500c0,0x9625240ead8000aa0adb,0x23c44111c1a6e803da0,0x3cf204eb41879001da03,0xe44265c40f8702ef802a,0x8a88a00186482fe5825f,0xc065f8c969820a000008,0xe3df2096412fb9406be2,0xede4097ab8f35053e000,0x18488e883c703e7809a,0x173800005262600764,0x412f28300a423460ed5c,0x1f880000003aae2a9cc0,0x4a2004700000802d3044,0x1f13e79019fe05474109,0x2042b9070aec08fd063e,0xa058a04d60000044ef5a,0xc0a112d08e03a8165800,24634,0x11054c80d2c80c6893ef,0xf4439808ce41e3800001,0x16d2006c81cc391e231,0x322c0193c8eb4811df07,0x1806813815e08286201c,0xec046710036808c4083b,0xa2542c1bcd810da082be,0x2ba78a0cb82ca00001c0,0x2b44033b234b8682922a,0x914ccd00000a010c4113,0x1018df8ae1413f7b09f7,0x100880000322956035e8,0x14e612f8022c6406b800,0x28ae8105da805b9c03,0x800000e153a000038156,0x109058234f40d041c66e,0x80d4307d1008a908e618,0x65b019b687f44194382,0x6ca381c00002403a50b9,0x14411180c2509a4ba1ed,0xb41650f0930091000c53,0x176c07c440572a0bf40,0x451ec9a60193b03cde07,0xc600000418f08c09c37e,0xa0000000003c132a020d,0xa038108a3381ddc71022,0xe8d812430a3b0000000,0x209e9025a4c0,0xf0507293c043026e0000,0x110bc382f2c41c400003,0x40f19a097604524501c4,0x89700355028b708ff88,0x9d90252e0532e690604c,0xc9029e3039be09dc4407,0xc29b3e02d0204274201e,0xdba033f0012dc4eb80,0x70891025f80000292,0x1681305429dfa1a73a00,0x15060ac04b988e300000,0x80012a0d614167e810cf,0x27e2a839941be78aa240,0x6a220c7fc00808128913]) else (natLimbs [92211751,0xc00556a0fa01887208e4,0x25de60dadc82a80000d5,0x7a00001404ea1432415,0x7d82ae51205a005d8084,0xac088541b8c221de0173,0xc08aec4dea0216307ffc,0xf3280a6302d5b0762c0,0x8e4c05d00874745b3680,0x8b000f00000c03890041,0x200cd388ecc40c2c07ec,0x4155d224760840206020,0xd07c03e5d073ba0dbd81,0x17111a46402fc848ec4d,0x97c8ea910a2a07d60098,0xb80377130a00fe5812f9,0x32d742c00020214c178,0x3998082d603254041580,0x4a20cda478591f5381b,0xd049ac258ec1cff83c0,0xd03a60827fc158e83193,0x7c1e06f3c186e8c1750,0x1e4e0f4d90e87033c003,0x5a005380000683250000,0x14503ac43f49a59b226c,0x809f8000068a9f1268d4,0x9614204b23783228e00,0x34596d839040826e80,0xd1812dc2099f02d82a82,0x80000790424024d80091,0x61106804a502b3a0e6a8,0x4358a26070808c10f8c2,0x29580a1e227a8018720f,0x1d207e300fa2261285bc,0x48140932778c3805604d,0x9056e06300000081d980,0x5082f2258004d2910,0x5d91295c45a140bce800,0xe406474268480f500000,0xa029fe0876c139483150,0x1406a5c5b8f034a50,0x41e00002c07da81e5440,0x2b221a50d2b50ab8a010,0xe80730854278a852076c,0xc2a4bc0e848b77000000,0xcb24507800001063a00,0x2e091780d80281bc0f,0xb80000012b1303bcec79,0x580745001f00000c02a9,0xc442803d9b035822d824,0xc5b006d441618033b01,0xfbf02b4b0534a219b04e,0xe00000e058ce4bbb0157,0xc83a08084620dd400000,0x84301051fe0f2c418768,0x81e7848f0a8e1415c001,0xb86031100227dd908000,0xb05d20418dc15c80000,0x142ec2011e800005,0x2242a83574464881af20,0x478601d908ad80000142,0xae0000341ebe08ca600a,0x720d40081e9035ee0830,0x80fb6c1d68836aa01328,0xccc000000000000010a,0x6d9d0849821c9164040d,0xb440ce98059f20b6c0b7,0x181dcd041ba421a20814,0x61239106be000038,0x1fb00000406ac2268288,0x26b0370a0202a0f16008,0x3e13e5f4803007fd9043,0x90868453010e3ed401e0,0x8b83000001085189a671,0x1439230ac02f40016502,0xa443400a419c00005021,0x4d025200003416d38139,0x201ea60c220127501743,0x22820a52001491005aa0,0x587e09538022a20b6d01,0xa480f568188901b55010,0x360c84809db823b00784,0x844c00000220a6a02018,0xd9f91ae0842f4044b61,0xd00cb070b76c07d7202,0x8e00a218a6e00000a6ad,0xf097ae39f2f075144124,0x407fa0916704754e03e0,0x19ce912b808851074741,0x5dd03d840655c09d3415,0xd501aad04cf811400060,0xe424024145a0a4d00709,0x838a5062626fdbc01d48,0x95eb03c244c64c089800,0x1205fe889a981a,0x4f0279c0a875213683d6,0xa652bc29160821b82b68,0x416ba0d8800000211c00,0xc640d578101a0204000,0x1e0d499c53283683424,0xbc0625c0aff095c74031,0x409efc4cc000003005f2,0x803980b2590548450240]))) else (if j<4 then (natLimbs [2261104,0x7c0adc814048011c1312,0xc83a440c880000d08340,0x180758000000000c0,0xe584604b28e541b0000,0x140ee3809310792402c,0x981a9cc02f24198a676c,0xe0be833d901d440d248,0x1b750a70e0026301aa85,0xc100000503b1e264b01e,0xa30232307b840158c223,0x407ba001be489d3,0x8068907b4e09f5c5c9f8,0x38450063e88c144c5909,0xbc202a7c0a0d802a6898,0x1c0024c05a4815570238,0x684f8e02b181fd801925,0x73960afdc0db7011c12,0x7f129da415410172a08,0x4ca27eac225c806a3130,0x60000281e2103db03266,0x62eec4154a8155000000,0x6a42c02f642fe3453080,0x439202d7819ea081a607,0x6dc4c3888cea067e800c,0x9c05058ac8b133e86822,0x4108d81f600001609700,0x4234a0000040b1e80,0xd8902178059c00002408,0x4503ce643c6010f400bf,0x40176312ed4c8e000002,0x24bc02c1707866020b1,0x9b270724c665f8820311,0x1f441f120e2fd0589824,0xca08a6005c7852ca899d,0xc16f5106ab00f780000b,0x43044070000000000d0,0x157483bc40af78079708,0x8e0000380a338200d234,0xcc07e1818521c0761006,0x2008ab0182871334,0x10df81f9d83324228841,0xcfc00678b68502ef60a,0xd5c5bcc12d1e00386061,0xd01e7e00231015220214,0x404b48ab3605c5010018,0xa6d808f103bf4ca2144,0x800000d259c62553d12,0x7780bf944a22008544a3,0x601650445732298111c8,0xb954aa09b79c0b50,0x3a4f013ee8348412a800,0xa004f604cb016b9822,0xf5033381151822210170,0xa0544624d70153800007,0x72d8c0f788b320a2af0,0x246e07dc0175d01c6983,0x52a014205cf0a0e1830c,0x82832740667031c905c2,0x40b5b0113b20919068de,0x24128105908c15137182,0x31940d3c033ac12cdc0a,0x55907d680de511450073,0x9c1dd9840e72767ef05a,0xc02ff03e7906e420fa6c,0x2050343c0292c257681,0x78b819b3051aa01138ce,0xf191486847c482724029,0x5034c341f24657f400ad,0xb415212884076a408a60,0x21380329e0e45407b088,0xf5827f3e068280f20987,0x4e4126e0e8981626913f,0x240250849a00068840fc,0x1f4883d748ace8884f4,0x143285d2011aa0269005,0x5ac213b80017083b1500,0x660ff9c1f080000d23a8,0xc4fd4c4fb1200b04169c,0xfc90827003a71421041,0x47c192520f23480ae0e,0xfec07ea0201044356002,0x806065034f706c82675f,0xc40ea0a7860566e01ff0,0xb3583038050bacf41d1,0x290041c316ea42640808,0x1e80e38128a6448081bf,0x68b6f8022fe0892cd3b3,0x997b102ae000000926f0,0x39e0000164b43046eb99,0xbce04cc00000c0c20000,0xa03a500b780000703c6,0x708706412ac467e800ff,0x30600001002bc81c700,0x1e204548e4200dc906,0x6e4c090000048357b284,0xc223cc0000581ba62036,0x80ef0410c98967b842ea,0x647ac10729976f41c8aa,0x82dc04929a5af05ca002,0x92c02e00000701db806e,0xdc1959880b54071a0368,0x600c7f1198400a34]) else (if j<5 then (natLimbs [807270924,0xc201a10103890460401d,0xe055d48134806cb203cf,0xc14118058b3546c08d04,0x3ab02d1441fbe4fa702,0x113191db1189d2595c60,0x9781c0402eae090f40bc,0x503800014f604e001a07,0x1c931411490a0dca880,0x4297041ae8263819ae01,0xd4805a446505c0f6e815,0xdb2090e10e5000c6a089,0x5251302da6c8c7f93001,0x80baa0a6049442821570,0x485810a9013c301d6233,0x4cf05000003a1fef41a,0x1e06a104bfca08450145,0x6468e497f992ecb017d2,0xf9198aa70345314d624,0x7794074e03975008600d,0x5201e52813e20090e0a3,0x385b10bb22305e720c12,0xc1011a98ab413500ec94,0xe2c021ad005c607f800,0x2a88186d181b60729c18,0xbc2333a080d805208845,0x8036c9048ae0d6f00f04,0xc11911916044141efd8,0x93a70041a873f419f501,0x276026180d8d09f1b804,0xda16b180b15403d40158,0x2017920e3744dfd831ac,0x339400021198389f101,0xf8807f4c072e0133941,0xd440eea849780388304f,0xe0000240f1203aa706ee,0x1591f2840b00384a,0x87f3416a7818fa40bb00,0xb2680f60099480561a02,0x230180e828eb0769e41a,0xdc0035829b11150a2907,0x503f80000104e1f2a430,0x4c9db8d47980f6010784,0x8ad8386e089520efa483,0x100000e0591481680000,0x72ae0201e3c09c6c152e,0x822d707f54468b5c4de0,0x27a505d42804110555b8,0xc3e0511a0f88d8a9c009,0x304e6011254135503f4,0x2052c806c9c003b016a4,0x1688607a6c04f6b8f667,0x13500ce10078681fa134,0x85a846c45433186ba154,0x1c8fcd005bf8259f11e8,0x40cbd64f910b4c516d88,0x1102c4ef9a4130000184,0xf9949738c03800001a0b,0xd5ccb2d01a1904940000,0x39683fd206b320445,0x9a0100395102dfa05078,0xceec844f741db203b3c1,0x2b321d17418940f78407,0xbd030bf94dda885cc0de,0xb03aca07e0a0e6fc0ae0,0xbc20f419ae4ac8918313,0x9f0d008c002cec1b0702,0x3600001c0b6400000901,0xd7011a6666381b4f9217,0xf048800000c0e7800007,0x607ca0fb08127c8302c2,0xc94415c000009041041,0xe120b40c21b2203a3053,0xb80ee1d053e904b5065d,0xc2d254228902a0f03e98,0xe27280a140098e04a3c2,0xa5ac0e4089c90226e810,0x1fc42928290052746064,0xf012bd0049a485a2086d,0x41830833b4026c606388,0x1988264125be2048301,0x4bc82507154740e24015,0x1e0167c068fe01e00000,0x113f3c820c41bb0,0x8a3a4006c21064c0b9d0,0x152841767012648af0a0,0xac408058026840183390,0x300000402e0000008947,0x9417500d10420fba42a5,0x41d8810ec417f8041e50,0x7de000029065011d9f08,0x59406cf5c62902913018,0x6a44e3d05218adf9048c,0x781b4948254,0x22a01b9f80ca605c800,0x3017d8000000000000,0x201455884b0000000d7,0x400004308a00001c6ada,0x80c0c01a300000000010,0x5e8b20ae9170e0000140,0x4de83ea141aec074600e,0xb9891f7783a00354c173,0x7b8c4b04f36098d40d10]) else (natLimbs [0x894328248e0c890,0x1e1883740000080e0a44,0xc40808bb074be04288c3,0x9a0a2bd40f96231dc189,0x300842448de0295817b0,0x88f66044504130000038,0xbb4e11858e02d5006683,0xb08037f007e5c1c7c81c,0xbb41668209c90b9c0316,0x31102e09975c6ff13013,0x14c602a1c4add0125e0,0xf7628b2502fb8231614,0x1aa258b01591802bb844,0x5e2e88011bd0220502ad,0xe41a441e92028100803a,0x8b040dcf2007401a348,0x1f58137ea0e781012e05,0x8d098118378f06918830,0x4d009a0147470fd41029,0x41ca2b9f4405bbe05e94,0x631a0a0906cce2ee401,0x24801c34007700f455c0,0xbe0320b00fd025250193,0x412fed0099e10d641c76,0x13edb0357f257f009a89,0x4fa05c15101e0d52800,0x405bf8056944ad3829,0x4a5364c0cd2881f103af]))))
def g249D8 (j : Nat) : Nat := if 2 ≤ j then 0 else (if j<1 then (natLimbs [0xe4114202,0xb951c19084889012e5,0x4012412a38b0c0802840,0x221152c4490d19182880,0x8034c98805ca0a620172,0x8200285c30030a941000,0x62e5448600b9410a8120,0x5ca0a00a942e200445ca,0x88090172a200180ca080,0xc140c818020ca0a00a1,0x70c00c2a50402021172a,0x288005ca0830a940cb88,0x2a1950240b94140192a5,0x40064a9411182005ca0,0xa5c015305054608b9410,0x119305ca0a8cb940d182,0x3254a0a0809430202305,0x30a0d014100192a1802,0xe08a88640972008a8c1a,0x172a2402e5030d00b95,0x121c02e5040448b802a2,0x85064401414a900200b9,0x418082005c815181402e,0x54402141802050608141,0xc0282802e500902a3010,0x5e0151401728048151a,0x1810100a0a40b802a203,0x200b9514317005442e0,0xa060c20130218020ca0,0x808181322030260a080c,0x8030505300419410c01,0x2a14a0a5409728203020,0xc1414a812e00a0a5c10,0x10064a8c54b8028259ae,0xc85620af8571eb4b57ca,0xad54e2a114d1a50d1e28,0x91426a024f8a7733899b,0x3cd166472fa961caa24f,0xf23a90c47be37f18f8af,0xc4f621b0d685dc24a0d3,0x398083f81f60f877a83,0xc49d9ae9d736b8d9c1ad,0xcf6cc3515a2acd764cb1,0x6d83abe65d7ada9674b0,0x35662a554bca274f1269,0x128691a47c2375176899,0x43ba13905880a3f41f18,0xf567823b39d14e386fa3,0x6f9b10d3667932b98b8c,0xa5e32dd167caec55429,0xc945c9f84da25512208d,0xa44b21490007ae3a71bb,0x8d5464a2fc1660a8c4e6,0x24a11407fc3ba1c20d00,0x5f82b813a08883bc18c0,0xa403d8148044000ff989,0x31ff58931ff90931ff50,0x931ff98131ff58131ff5,0x4a21ff98d21ff58d21ff,0x94d21ff54d21ff14d21f,0xf90d21ff50d21ffd4521,0xff54521ffcc521ff4c52,0x1ff98121ff58121ff54b,0x10ff4cb10ff90e10ff50,0xe10ff10e10ff94a10ff5,0x4a10ff14a10ffd0a10ff,0x90a10ff50a10ff10a10f,0xfcca10ff8ca10ff4ca10,0xff0ca10ffcc610ff4c61,0xffc8610ff48610ffd8d,0x10ff98d10ff58d10ff18,0xd10ff90d10ff50d10ff1,0xd10ffd8910ff98910ff,0x58910ff18910ff94910f,0xf54910ff14910ffd0910,0xff90910ff50910ff1091,0xffcc910ff8c910ff4c9,0x10ff0c910ffcc510ff4c,0x510ffc8510ff48510ffc,0xc110ff4c110ffc8110ff,0x48110ff54810ff4c810b,0xf59631bf59231bf58e31,0xbf58a31bf58231bfd913,0x1bfd8931bfd8131bf590,0x31bf58831bf58031bf59,0x621bf59221bf58e21bf5,0x8a21fd50621fdcc621bf,0x58221bfd9121bf59121b,0xfd8d21bf58d21fd94521,0xfd54521fd90521fd5052,0x1fdcc521fd0c521bfd81,0x21bf59021bf58c21bf58,0x21bf58f10bf58b10fd4,0xc710fd48710bf58e10bf,0x58a10bf58610bfd8d10b,0xf58d10bfd8910bf58910,0xfd8c510fd4c510fd8851,0xfd48510fe8c110fe4c1,0x10bf58c10bf58810af99,0x31af59031bb98831bb5,0x8831be98031be580319f,0x996219f59621b798c10b,0x758c10bb98810bb58810]) else (natLimbs [0x2280a17110080c5ca8b,0x10182a2454b01015283,0x11445d015151202e5448,0x80a0d2e292405ca0880,0x417282208018b882a324,0x401a240305c741004144,0xa54680811942e2998080,0xb9528340405ca0901017,0x28240405ca088e0202e5,0x52c492a3405064a8d01,0x4106c02e5041100b9412,0x1222f00a8b152c244060,0x151e017281c346960141,0x6243488e0a5443601206,0x17282454a52015162a5,0x868e0141a2a5868e0141,0xa2a5028a015191178054,0x48a940a3805068a96088,0x445600f00b940e1222f0,0xa8b0911780545868c08,0xc80506868c640282a202,0x5c0152031044220172a3,0x222e42015144220200b9,0x2a3904404042805ca90,0x412a202022c280549200,0x40402e5064a8c0802840,0x6209518d1100a0e95190,0x805051a212a30200a102,0x823030d2c0283812111,0x24346951408234b20040,0x402e50620940808b00a1,0x52082546062c38050820,0x951818b0e01420825020,0x22c0445482004022805c,0xa8e412818a8e0141c090,0x8a960a28020a92400808,0x5ca0c411428000b951c,0x82284060172a390470e0,0xc00507208e1811900a0]))
def g249H8 (j : Nat) : Nat := if 5 ≤ j then 0 else (if j<2 then (if j<1 then (natLimbs [759169327,0x80ae611974140041bc00,0x74102d17c803100000,0xb098c896300001622900,0x21e300215800f70000,0x802791a29000000,0xa5149d5c03b9408,0x9a05f642e100002c2ab0,3980,0x900000c0468423db1be0,0x892d0af9062a9028800,0x20000082367623c4521,0x81c20000000001023780,0x76e8a6e617b800000291,0xc0010308ef825b00001d,0x196000015c21302d102e,0xb0028e431ed485bc2fa4,0x111bc0f900003c28b005,0x26403e00001c0eb70a28,0xe0583c09100000c2,0xbd000029918d05c20208,0x9054642c600000457b21,0x5800aeb00000c0f500ae,0x4422e30242c90a344ffc,0x43c462985bca01ebe08,0x373fc02e844698c16ec,0x4624906b00003810f42b,0x5c000000003c49470165,0x822bf41880000e0ac9c2,0xb3c01100965405918067,0x904fcc093420e80000e0,0x46d8df0000382b11881,0x30069f19d24907000018,0x3be460c0008f25a8000,17152,0x6043a8523a41,0x86c098f086c0000e6202,0x89bb214474c950000000,0xe1870b942c400002c112,0x50addc09700003427c80,0x129c5c6c0b6dc9ba1416,0x2608cb06724976143359,0x28818ef42f6a645c101,0xda10b5024790466c19b3,0x98340de24c7586f190b,0x940000a0938000020b98,0x89b2b846b5192808ea01,0x85f44a74aeeb023585cf,0x5243800009488380fe61,0x82e91fdc4af5029a6158,0xc0000a09b002880163f5,0xabaa078e40fb901915d2,0xaa48e3c19227c204012a,0x48c3c28da2bc68284511,0x1c11797479982fda0a8d,0x124000000000515fa46,0x4a0244941423837380f4,0x7017405dbb7ad342cfb1,0xc9812a9256a015b9015,0x600aba2b640000e82152,0x89904c38314d02e905f,0x4e03c422a884abed0208,0x9cad02e40258822d705,0xd118fb9008ea63c20528,0x6213940cac0a9c0c59c1,0x4e24ba1421cd466e889b,0x295b0502190f04001702,0x421308070442300115,0x3000136011314010e03,0x160108061a110100062a,0x3020d02501a00230d01,0x472401000108011905,0x14a271d01000d04b7,0x8091d00312f03011807,0x8000004010314031c01,0x200009012a0907010309,0x143d01060707002c0100,0xb1004000c01380740,0x140c3731015303000107,0x9021220021e0b0b0102,0x241a2f2805000801050f,0x82c02190306332b0207,0x261805010000450c3600,0x18000c051a0a152e0002,0x70b0f00071304013059,0x411159260b000415013a,0xa00031a010208010203,0x1030102575c141b0600,0xd0d2c04030f0f061b44,0x4c0380060206000104,0x2220200100d03000d02,0x120901113916041d02,0x515042d1a0901011a,0xe0a030606070f0200,0x2000402020304100506,0xb0e0b0d000b1500040a,0x51604160a0033021b01,0x5b000a00000314010200,0x1000213042903320002,0x801070e07040504121e,0x1040403000200072000,0x10818000b0004000229,0x70714020805070308]) else (natLimbs [56824002,0x20c380000b021e40db00,0x3c1d34014280f05660,0xd463d401d40000000000,0x96d10a934564408f0517,0xd0000081cb00002c5f20,0x5bf02ee508bfc183000,0x1a16800002caf900003,0xd185000000000e4ad800,0xc0908000050a440300,0x8463600c04764b41e020,0xa7fc079226c74073e089,0x545b020a31017841b35c,0x6d00003807f87a2241b,0xe10371c048026ae9d311,0x998000000001023300c,0xa504e462258000091830,0x843c513bdc1,0xad346330663d103b82ae,0x106a67056841ba62,0x73601693837c00000000,0xe02680000d0c040,0x27ab7a1f221c444d4000,0x1227fa075672d00000b,0x2c20804a03880000e0b,0x3401b8121f01b2d04a0,0x918eb835309bdb0ad000,0xe486000007400e585d,0x40475c13981136c20b91,0x74b0a493052f8197502e,0xf489ef07f10182810888,0x246916d402a94021645b,0x658ae9d210b185b421af,0x1474c191809120180a03,0x9b41f27678dc5f7908fd,0x99280000382857469198,0x7ee06e6403ae87f841d1,0x70c1a009dd97bb5a8338,0xa8c511a418800000674c,0x40d160765818bd46b34,0x49ec008800000480dc51,0xcd1ae7c921304cf82ff4,0x125e07ef01044163008,0x340000902e0c6d480536,0x57f53930d2179020549,0xd820a71483b785a68814,0xe0341808b4875fc13de0,0x800804554421c8397214,0xe8134505999d845764d4,0xc67712080000f09b6448,0x8c1ad00000f4ac141bdd,0x4084000010995c1aed40,0xacc611304b40000a01bb,0x83cd047bcaf20000000,0x1084e4a4d000000000,0x507cf00bcb74b7c16100,0x38102a15c0c18a0102,0x842a0c0395c69048211c,0x1e88325000000000141a,0x910a434215a4794a205e,0x468c4224000000000308,0xf81130000280b62049c,0x209d50326f0c90c4,0x2088b38dd18803e892be,0xe081802d8126d5420a90,0x5560083808d006d2c094,0x7c13cd87ee06ba90a4a4,0x96bd06ddc015d057e80b,0x3b00b9a1077181000009,0x275b4872b34840000c06,0x100000108e0000000003,0xdad877ac086525a7c9,0x6400003c1a8404468116,0xb4620000080c480000c4,0x6034281e09af4311c089,0xc0061c03f40000507fb0,0x1e9000000000000034b0,0x4095f02a6416aa84424,0xa5c000020aa80000701,0xe3c2a7b122f40e8009f8,0x2066a817f31482d2,0x1400c151d9900001cdaf,0xa66e0c20792bfe9c2ca3,0x500867c307b0459b906b,0xdd8e900003caf3e01389,0xad0200e2c1d0505c949c,0xc70b0800000000000000,0x409b82533419681cd503,0x2c85ba303e2e0e044527,0x20cfd00c400000000280,0x1300000c1e2203054634,0x2d190503a8c2e354,0x44dc56220c260aac80bb,0x6dd2b2407940e720323c,0x7d5713a1b3a0595857,0xde09a18af8f0339c4233,0x24b80000604de82d1000,0x9042889da807a8,0xc3850000040b5409,0x3a802540000000000000,0x34f030000280b550,0x1b101a600000463790a3,0x80000518740000f00c88])) else (if j<3 then (natLimbs [0xe2c01097,0x80000f079b08ec50b5ec,0x5f9e035a82c900001040,0x900027d18690c40e16da,0x48dc232c11284a5cf04,0x718286013f089c4f01bf,0xc173f0795e081b085800,0x9034d4837b10bc5116,0x18205940a915ee70,0x2b1c19e0000240af600a,0x34150000038aec50607e,0x74b110c4307a0bfb895,0xe40638920a613aac9ddb,0x29b8198f03bc0000d11,0x7d8204000039cb381b29,0x9881075ee4cefc171101,0x3318cb06c080c6c05ef,0x104040000f8b1c0000a0,0x1f40000d47626212609c,0x641f5d08310afdd088c0,0x9089b02cb609d2008,0x4188d722c4a18881b01f,0x15b94421e257c4269e00,0x5f8256208e7029606903,0x51e0e40701c22900d880,0x1e70094d11ed0c80120c,0x1291ac2caa0691408020,0x48242bf9195349174058,0xa810000000000091b0d8,0xc5c21200000d556e025,0xdc6c1200058684980b11,0x4ad60235c70b40000000,0x1f1304efc43d80ca8,0x40d9d1112c1a70000081,0x3ef055e06d8000000000,0x786af01c400000000067,0x827951ca20e0062b8075,0x4c1cf208640415b051c0,0x3855b116e040d,0x50000000002013081aba,0x427d2b7000008276000,0x1c6000000077100a8,0xd19a3466400000000000,0x202c5b04194047,0xd02200000000000,0x2e16ae574984ee0000,0x19314000004026d02f60,0xc5f00001d8267294e9f0,0x6a03b5811800002895c7,0x1037223ea0c2c98de404,0x9a00c2f070b4e21d0888,0xc6c92047d00a530af180,0x1d50a540000129b00000,0xa0758000012447846000,0x85150c0068dcc004b033,0x1083de087a4282f4018c,0x5b3192e9c5aa0c9c000,0x505dd4974418cdc23e3,0x17200000141f2406a107,0x5c0000302a8000000001,0xd029b2bc1c3231015c00,0x29ac544210c600000,0x688018129b72c9063c40,0x7500000b043581890000,0x105af904b94029613c7c,0x2cc401880000009fe495,0xd707bb5cb1825a3d8acb,0x7bf056a77682d56a70b,0x8b008ca0714462cf465c,0xc074a1641c0f2016f400,0x20653025c50a0d05a0,0x18301ffb0018206d00,0x3852470091ca6d81b6,0xf8159314270971a024a4,0x1b6b42fd6614e04d605c,0x7f820c06c6b022000004,0x4646005a904b00000e61,0xfd891e2043242c7e75f4,0x8039c87891d2f0000285,0xf1c37d1c202a8af45034,0xb7ec41b770c589b4e4,0x6610561a07ac00000000,0xc57c0000241b4000000,0x179c45dc00005031bd1f,0x3c0957c2e450666d01a7,0xfc0000206ff8af5000,0x386b60053342dc347b0,0x349e1c27a409481,0x1b00003426e50b5a451f,0x142d30000040ca70,0x96500a48050e8114b0b6,0x80000b092c0000041e00,0xe09f4000000000000,0x381fb0000102872,0xbaa00cd905b686fff0a,0xe908ed408c2c1d2b0948,0x804978a55b0841a2,0xc2f482c4c46f00c092fe,0xe009d82af82157102f78,0xb30000010ab00000406e,0xdc2cd92bd0c29b0000c5,0x8ad90c70c16a8038c000,0x28a510000300e99]) else (if j<4 then (natLimbs [549682282,0xbb003581a10000351780,0x200c90000242f2118,0x43c2f400002d0cc300ae,0xc1417139689146087700,0xfc802f909b6a0be70433,0xd12569885538f3456b00,0x54a380000b00c,0xc000090c5c0000235d14,0x28fc160942ecb064c496,0x200002424db164400008,0xbe192a5607c18201474,0xba118bc1716030300000,0xe22d0000000008292310,0x774231f0328000010267,0x30826406623498808ad0,0x23f07027224c00000000,0x222344ad101dc104120,0x270000000000505b0812,0x100000000013b5045cb3,0x2320944c0000080e4409,0xec0000845ef429990178,0xb4c564d201857903,0x1f000020ad1605f8c277,0x60738000000915919500,0x588611200d07e,0x241f730031c278612fc8,0x22c30b4082f730704000,0x624241870000000002,0x179605a2a45ff80cff0b,0x200000001631ee250374,0x44f9079f4325b193148,0xa201add0cee405f381fa,0x418274034e0575c05240,0x92b60385407c0000919a,0x800a000004000201a28,0xbd0b760929508c5929,0x8e15d1022a9005000005,0x3cf8467d40d60685801,0x1b906df04c706d300000,0xc158400d40000f0c1040,0xf30b48000044608206f,0xc8ac58211c00380000b4,0x78654870000200184054,0xe9d0030b0d81e4006a94,0x20b04ac824000000000,0xc171b435d86412,0x45faa0de205e84250000,0x3816b10c4c022101848,0x82b60000200a80000281,0xde104e8000021af6019f,0x2c614c051842f530,0x697042ea461000009464,0xd007bb0c64c5d3d02c80,0x42c000051b3d5a3,0x52587c2620,0xe44654669000,0xf48040000a083b,0x50cf0000381ed0000102,0x28000018241708a64145,0x80440000000002824831,0x2c9297a076800000000,0x988e445a31d89585cf5,0xa428205c9c20e02ffc22,0x30bf1002c00000409b2,0xc8800dfa63700000709,0x3c4844e885845f8e0bcc,0xc05f0000302f1316ec00,0x305d440ff000000000,0x111405f05d015b8aaaa0,0xb79c1b10000202bb0000,0x382a550c84c1c0e04e00,0xb0962491a305a0c15,0x2524940000501c80000c,0x25c302b5c0a8a0280306,0x300000f15d68053f09bf,0x42e700000403c80ae201,0x830109c6796445682b0,0x710b1827300003c1f600,0x31146406d6919c0000,0x180510000261cea07209,0x1818051308cb20924c14,0xff0382e23a000035effe,0x83d8167918840000f11,0xa001c3541ec0000f3797,0x484aa88820016f0a2400,0xe1ac7c122341bb1d2c,0x674cddcb6e226422bea0,0x9329225d8aec02fbd041,0x609fbb077d82f0c18540,0x5086202e9a47ad009,0x400002c2e0002720ddb0,0x2500c03d302e50154806,0x34c96e2067581bce02b4,0x4c4fa259982a1b716400,0x9e40000000000000,0x305ef45d49030dc01c30,0x68e82ad345e9c30a3854,0x40000302dd8459b1af3c,0x19162b9c07680280c11,0x77096b11fe5085c826a5,0x725caf76027f9057443,0x68000082be9c04f00002]) else (natLimbs [0xc10782581c1,0xb3205dac1a267c2fe0e1,0x7035e425474b08c9c560,0x87c1ccd0c75c84580b0,0x762b2b0c2181956061b4,0x5ce259fc15ce0521844,0xc107d09d7c224994293e,0xb394261c0285029ee2c,0x110849f4092216fa1989,0x8ca20559c082b205b81,0xfd00267821fb61091aca,0x506b202a8c0c3fc522e0,0x72a8037117c0006b0000,0xc0990000050c540,0x10c6b507a70349402,0xd4885dc01a3063cc29d7,0xbf0001000008065706,0x2141960172545ca90774,0x173fac1c70000082,0x98207e7d124402395d28,0x4045640c7506c1c212e2,0xa9e196a2097e80d44007,0xd012ff090f01b8d01354,0x635029fd1fa00001c19,0xd29134136000000000e,0x168400000000081e1f0c,0x800001452840ecc409f,0x5063a26cd1023d0bbfa2,0xe8f88740000c04c80000,0xc2a8f491c000034071b8,0x479d1ae363e40000c436,0x6405491964c9de701f2d,0x31e2637400000480901d,0x8b0c3180400000100f69,0x1f80000000000000c01,0xc15209d4ba4000030b64,0x177000002068000,0xa05780000657dc0000]))))
def g249D9 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x5451030805d404914408,0xc15d52051020140d80,0x485451030805d4049144,0xc00815075c510301509,0x90495451030805d40491,0x440c2040185103081006,0x5451030815d4009f06aa,0xe9388433120661e003fc,0x63fd31fe18ff887fa43f,0xc21ff887f843fa21fc10])
def g249H9 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0xc071805bf16400000055,0x7272c84fe06c00005225,0xd10046507154664d4027,0x9018903af00aa05c2046,0x25f2161711c6053410e,0x744af05e3024e64e3029,0xd05f201e201bb103e165,0xf017c03ff002a044a016,0xa8636378001410388032,0x708021560031684ee84d,0xb1140000907a611b802a,0x410c62760062d2450003,0xf210e1444449a04ab11d,0x3113f063115f82241464,0x405d70070000b14bb111,0x102ff04b00000000822a,0x817094445112015bb034,0x51460010f871b03e7868,0x427820010000204ff07b,0xa47600000000c280303c,0x9865f06b507c566f5036,0x4081603960560000b275,0x169640b304ee463,0x3047c240c279b00cf02e,0x128f242d085344c,0x30581079552570056119,0xd07f111ed12bd8690484,0x870fb27a41100101a06d,0x3065c260101d7043e223,0x44757082127ee77b502b,0xd000905a6060f150b155,0xc084d4660000b006b057,0x938000000116021b015c,0x266e6153512f0000406f,0xe00ba149e171e0649246,0xd072700900000000d84a,0xe0770000014c5424d041,0xc0110000d07090504126,0x7744606956592023d076,0xd083602c91600000a11a,0x26de04d700ef41cf14d,0x8066404c60190000877a,0x440a00000000,0x883ff8670000d2537086,0xf15e0000e13f70681770,0x7061814814477074706e,0xd1411462a26cc14a727f,0xa8490000d040f117514e,0xc01ce0422658984bf842,0x6021000072520000d27d,0xb05212290000b884226b,0x3022316af1477423e004,0xa0450000b52ba030302d,0x35407eb471100f0013,0x10590000b4614102b015,0xb436b03b00001073c115,0xc157f251c77d566a7020,0xa16d00005033e145b277,0xe01a5143e163f42e8168,0x60253439500d510f2067,0xd06a4166a012175a2008,0xd2270000c4120000,0xc028c054c049d0486078,0xf668515a677cf142a10d,0xe125222800003167e864,0x7448701fd52fd037c162,0xb40f4026b05154831220,0x522600007667203d0000,0xe43f3075c14f915d0000,0xf07ddb37c3061c0d,0x16051e01061b00172513,0x1c160402f9001701043a,0x172417550205066f0800,0x31000002093d0a0d0801,0x13036f08111634020f17,0x100004020009010a7422,0x2000008070d160d])
def g249D10 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3f
def g249H10 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [4595712,0x105000000000b35d9,0x9326000000c79437582d,0x80000c96175174000000,0x406f16f36000a7600041,0x8558403322f490001577,0x38515c66000543660589,0xd0100000000000000,0x727000808169000d040,0x834000b41529000,0xe07000b4200046,0x1000000446217000f02c,0x14683540a39d63000559,0xd09428000000d5600,0x686920821b19a23f542,0x8165530c113811020040])
def g249L : Nat → Packing
  | 4 => (3,6,5,0,0,4,0,g249D4)
  | 5 => (203,5,5,0,0,11,0,g249D5)
  | 6 => (1109,4,5,0,0,14,0,g249D6)
  | 7 => (811,3,5,0,0,15,0,g249D7)
  | 8 => (135,2,5,0,0,13,0,g249D8)
  | 9 => (10,1,5,0,0,9,0,g249D9)
  | 10 => (1,0,5,0,0,0,0,g249D10)
  | _ => emptyPacking
def g249I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 7 0 9 2 3 g249H5
  | 6 => lookupWord 82 379 8 16 8 4 g249H6
  | 7 => lookupWord 467 2027 10 19 11 4 g249H7
  | 8 => lookupWord 370 1823 8 18 10 4 g249H8
  | 9 => lookupWord 76 347 8 16 8 4 g249H9
  | 10 => lookupWord 15 97 4 12 4 4 g249H10
  | _ => fun _ => none
def g249 : Forest := ⟨249,10,fun i => g249Y[i]?.getD (0,0),g249C,g249A,g249L,g249I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249P4_0 : block g249 4 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g249B4 : block g249 4 0 3=true := g249P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249P5_0 : block g249 5 0 96=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249P5_96 : block g249 5 96 96=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249P5_192 : block g249 5 192 11=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g249B5 : block g249 5 0 203=true := (@block_merge g249 5 0 96 107 g249P5_0 (@block_merge g249 5 96 96 11 g249P5_96 g249P5_192))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249P6_0 : block g249 6 0 2=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249P6_2 : block g249 6 2 54=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249P6_56 : block g249 6 56 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249P6_152 : block g249 6 152 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249P6_248 : block g249 6 248 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249P6_344 : block g249 6 344 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249P6_440 : block g249 6 440 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249P6_536 : block g249 6 536 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249P6_632 : block g249 6 632 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249P6_728 : block g249 6 728 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249P6_824 : block g249 6 824 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249P6_920 : block g249 6 920 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249P6_1016 : block g249 6 1016 93=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g249B6 : block g249 6 0 1109=true := (@block_merge g249 6 0 440 669 (@block_merge g249 6 0 152 288 (@block_merge g249 6 0 2 150 g249P6_0 (@block_merge g249 6 2 54 96 g249P6_2 g249P6_56)) (@block_merge g249 6 152 96 192 g249P6_152 (@block_merge g249 6 248 96 96 g249P6_248 g249P6_344))) (@block_merge g249 6 440 288 381 (@block_merge g249 6 440 96 192 g249P6_440 (@block_merge g249 6 536 96 96 g249P6_536 g249P6_632)) (@block_merge g249 6 728 192 189 (@block_merge g249 6 728 96 96 g249P6_728 g249P6_824) (@block_merge g249 6 920 96 93 g249P6_920 g249P6_1016))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249P7_0 : block g249 7 0 7=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249P7_7 : block g249 7 7 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249P7_103 : block g249 7 103 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249P7_199 : block g249 7 199 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249P7_295 : block g249 7 295 49=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249P7_344 : block g249 7 344 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249P7_440 : block g249 7 440 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249P7_536 : block g249 7 536 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249P7_632 : block g249 7 632 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249P7_728 : block g249 7 728 83=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g249B7 : block g249 7 0 811=true := (@block_merge g249 7 0 344 467 (@block_merge g249 7 0 103 241 (@block_merge g249 7 0 7 96 g249P7_0 g249P7_7) (@block_merge g249 7 103 96 145 g249P7_103 (@block_merge g249 7 199 96 49 g249P7_199 g249P7_295))) (@block_merge g249 7 344 192 275 (@block_merge g249 7 344 96 96 g249P7_344 g249P7_440) (@block_merge g249 7 536 96 179 g249P7_536 (@block_merge g249 7 632 96 83 g249P7_632 g249P7_728))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249P8_0 : block g249 8 0 12=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249P8_12 : block g249 8 12 51=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249P8_63 : block g249 8 63 72=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g249B8 : block g249 8 0 135=true := (@block_merge g249 8 0 12 123 g249P8_0 (@block_merge g249 8 12 51 72 g249P8_12 g249P8_63))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249P9_0 : block g249 9 0 10=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g249B9 : block g249 9 0 10=true := g249P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249P10_0 : block g249 10 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g249B10 : block g249 10 0 1=true := g249P10_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249T : checkedTables g249 10 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g249 0 0 0 = true)
  · exact (rfl : block g249 1 0 0 = true)
  · exact (rfl : block g249 2 0 0 = true)
  · exact (rfl : block g249 3 0 0 = true)
  · exact g249B4
  · exact g249B5
  · exact g249B6
  · exact g249B7
  · exact g249B8
  · exact g249B9
  · exact g249B10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249G : graphValid g249 (boundsBefore K248) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low249 : Lower true (varsX 249) (graphGoal 249) 11 := lower_forest (g:=g249) (i:=0) (hints:=3) (before_sound K248 V248) g249G g249T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K249 := extendKnown K248 11 [(249,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V249 : Known true K249 := extend_ok (m:=249) V248 low249 (by decide +kernel)
def g253Y : Array (Bits × Bits) := #[((bitLimbs [0x900363904c6c3d8000,0x7f0003f8001fffff]),(bitLimbs [0x60100c0c290000,0x20408102040810204081])),(0x0,0x0),((bitLimbs [0xad87486e79693a200,0x3f800000000fe00000]),(bitLimbs [0x2d07482c69693a001,0x62c58b162c58b162c58b])),((bitLimbs [0x2a728889905dc0ad10,0x1fc07f000007f]),(bitLimbs [0x2a5280889050c08c14,0x48912244891224489122])),((bitLimbs [0xc0b7249ab000925ce0,0x1fc000fe000000003f80]),(bitLimbs [0x80b70488b0009214a0,0xc183060c183060c18306])),((bitLimbs [0x5a999692412e442af,0xe00000000007ffffc000]),(bitLimbs [0x529090120000442a2,0x850a142850a142850a14])),((bitLimbs [0x7154152740a10967d0,0xfffff800000000]),(bitLimbs [0x5100112740a100634b,0x162c58b162c58b162c58])),((bitLimbs [0x3f00c2649b8102186f,0xffffff00000000000000]),(bitLimbs [0x38008264010100084c,0x183060c183060c183060])),(0x0,0x0)]
def g253C : List ColumnInfo := [(4,0,249,0,11)]
def g253A : List (List Nat) := [[],[67,117]]
def g253D11 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xff
def g253L : Nat → Packing
  | 11 => (1,0,1,0,0,0,0,g253D11)
  | _ => emptyPacking
def g253I (_ _ : Nat) : Option (Nat × Nat) := none
def g253 : Forest := ⟨253,11,fun i => g253Y[i]?.getD (0,0),g253C,g253A,g253L,g253I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253P11_0 : block g253 11 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g253B11 : block g253 11 0 1=true := g253P11_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253T : checkedTables g253 11 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g253 0 0 0 = true)
  · exact (rfl : block g253 1 0 0 = true)
  · exact (rfl : block g253 2 0 0 = true)
  · exact (rfl : block g253 3 0 0 = true)
  · exact (rfl : block g253 4 0 0 = true)
  · exact (rfl : block g253 5 0 0 = true)
  · exact (rfl : block g253 6 0 0 = true)
  · exact (rfl : block g253 7 0 0 = true)
  · exact (rfl : block g253 8 0 0 = true)
  · exact (rfl : block g253 9 0 0 = true)
  · exact (rfl : block g253 10 0 0 = true)
  · exact g253B11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253G : graphValid g253 (boundsBefore K249) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low253 : Lower true (varsX 253) (graphGoal 253) 12 := lower_forest (g:=g253) (i:=0) (hints:=1283) (before_sound K249 V249) g253G g253T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K253 := extendKnown K249 12 [(254,[16])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V253 : Known true K253 := extend_ok (m:=253) V249 low253 (by decide +kernel)
def g255Y : Array (Bits × Bits) := #[((bitLimbs [0xe410013200000007f0,0x7f000007f01fc07f]),(bitLimbs [0x840001100102040810,0x20408102040810204081])),((bitLimbs [0x90031484000003f800,0x3f800003f80fe03f80]),(bitLimbs [0x800200000102040810,0x20408102040810204081])),((bitLimbs [0xa8a448ed8001fc0000,0x1fc0000000000]),(bitLimbs [0xa82408ed0b162c58b1,0x62c58b162c58b162c58b])),((bitLimbs [0x704e02cd0000000000,0x1fc000fe000000003fff]),(bitLimbs [0x700c02cd2244891224,0x48912244891224489122])),((bitLimbs [0xaf0c04ab00fe00000f,0xe000000000000fffc000]),(bitLimbs [0x290c04ab060c183060,0xc183060c183060c18306])),((bitLimbs [0x3cca812ff00000000,0xfffffff0000000]),(bitLimbs [0x3c08002942850a142,0x850a142850a142850a14])),((bitLimbs [0x3817301000000000f,0xffffff00000000000000]),(bitLimbs [0x281700058b162c58b,0x162c58b162c58b162c58])),((bitLimbs [0x4830f0487ffffffff0,0]),(bitLimbs [0x4010700060c183060c,0x183060c183060c183060])),(0x0,0x0)]
def g255C : List ColumnInfo := [(1,0,254,0,12)]
def g255A : List (List Nat) := [[],[67,117],[16],[16,67,117]]
def g255D12 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1ff
def g255L : Nat → Packing
  | 12 => (1,0,1,0,0,0,0,g255D12)
  | _ => emptyPacking
def g255I (_ _ : Nat) : Option (Nat × Nat) := none
def g255 : Forest := ⟨255,12,fun i => g255Y[i]?.getD (0,0),g255C,g255A,g255L,g255I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P12_0 : block g255 12 0 1=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B12 : block g255 12 0 1=true := g255P12_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255T : checkedTables g255 12 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g255 0 0 0 = true)
  · exact (rfl : block g255 1 0 0 = true)
  · exact (rfl : block g255 2 0 0 = true)
  · exact (rfl : block g255 3 0 0 = true)
  · exact (rfl : block g255 4 0 0 = true)
  · exact (rfl : block g255 5 0 0 = true)
  · exact (rfl : block g255 6 0 0 = true)
  · exact (rfl : block g255 7 0 0 = true)
  · exact (rfl : block g255 8 0 0 = true)
  · exact (rfl : block g255 9 0 0 = true)
  · exact (rfl : block g255 10 0 0 = true)
  · exact (rfl : block g255 11 0 0 = true)
  · exact g255B12
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255G : graphValid g255 (boundsBefore K253) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255R : Impossible true graph 12 sevenInputs.toFinset := by
  rw [show graph = targetOf g255 by decide +kernel]
  exact root_index (g:=g255) (top:=12) (i:=0) (before_sound K253 V253) g255G g255T (by decide) (by decide +kernel)

end PEqualNP.Outside.L_meta_121892

open PEqualNP.Outside.L_meta_121892 in
theorem PEqualNP.Outside.L_meta_121892 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gates o fit _ correct
  exact replaceShort g255R gates o fit correct
