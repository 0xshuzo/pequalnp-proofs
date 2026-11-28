import PEqualNP.Defs

-- The two-mode live-state and cofactor checker follows L_meta_1674 and L_meta_670.
-- The graph, restrictions and all search certificates below are for L_meta_52624.

-- Shared forest and cofactor certificates from L_meta_1674 and PR 11111 for L_meta_1677.
-- The original credit line is retained below. The two root certificates here cover the unpinned graph.

-- The checker and the bound certificates are adapted from PEqualNP/Outside/L_meta_1667.lean (Apache-2.0).
-- Two modes: u=false are monotone runs (AND, OR); u=true are runs up to complement, where negation is free.
namespace PEqualNP.Outside.L_meta_52624
open PEqualNP.CircuitLowerBounds
private def word80 (xs : List Nat) : Nat :=
  xs.foldl (fun a b => (a <<< 80) ||| b) 0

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

def inputs : List Sig := [(BitVec.ofNat 512 (word80 [0xaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa])),(BitVec.ofNat 512 (word80 [0xcccccccc,0xcccccccccccccccccccc,0xcccccccccccccccccccc,0xcccccccccccccccccccc,0xcccccccccccccccccccc,0xcccccccccccccccccccc,0xcccccccccccccccccccc])),(BitVec.ofNat 512 (word80 [0xf0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0])),(BitVec.ofNat 512 (word80 [0xff00ff00,0xff00ff00ff00ff00ff00,0xff00ff00ff00ff00ff00,0xff00ff00ff00ff00ff00,0xff00ff00ff00ff00ff00,0xff00ff00ff00ff00ff00,0xff00ff00ff00ff00ff00])),(BitVec.ofNat 512 (word80 [0xffff0000,0xffff0000ffff0000ffff,0xffff0000ffff0000,0xffff0000ffff0000ffff,0xffff0000ffff0000,0xffff0000ffff0000ffff,0xffff0000ffff0000])),(BitVec.ofNat 512 (word80 [0xffffffff,0xffffffff0000,0xffffffff00000000,0xffffffff00000000ffff,0xffff00000000ffffffff,0xffffffff0000,0xffffffff00000000])),(BitVec.ofNat 512 (word80 [0xffffffff,0xffffffff000000000000,0xffffffffffffffff,0xffff,0xffffffffffff00000000,0xffffffffffff,0xffff0000000000000000])),(BitVec.ofNat 512 (word80 [0xffffffff,0xffffffffffffffffffff,0xffff0000000000000000,0xffff,0xffffffffffffffffffff,0xffffffff000000000000,0])),(BitVec.ofNat 512 (word80 [0xffffffff,0xffffffffffffffffffff,0xffffffffffffffffffff,0xffffffffffffffff0000,0,0,0]))]
def graph : Sig := (BitVec.ofNat 512 (word80 [0xffffffff,0xffffffffffffffffffff,0xfefefffffffefffffefe,0xfffeffeefefaeca0ffff,0xffffffffffffffffffff,0xfffffefefffffffeffff,0xfefefffeffeefefaeca0]))
def sample (r : Row) (j : Fin 9) := bit r (inputs.getD j.val zero)
def edge (x : Fin 9 → Bool) : Bool :=
  (x 0 && x 2) || (x 1 && x 3) || (x 0 && x 4) || (x 2 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 3 && x 5) || (x 0 && x 6) || (x 1 && x 6) || (x 2 && x 6) || (x 4 && x 6) || (x 0 && x 7) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 5 && x 7) || (x 6 && x 7)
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
  (x 0 &&& x 2) ||| (x 1 &&& x 3) ||| (x 0 &&& x 4) ||| (x 2 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) ||| (x 3 &&& x 5) ||| (x 0 &&& x 6) ||| (x 1 &&& x 6) ||| (x 2 &&& x 6) ||| (x 4 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 7) ||| (x 2 &&& x 7) ||| (x 4 &&& x 7) ||| (x 5 &&& x 7) ||| (x 6 &&& x 7)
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
  | 0 => (word80 [0x1000000000000,0x10000000000000001,0x10000,0x100000000,0x1000000000000,0x10000000000000001])
  | 1 => (word80 [0x10000000000000000,0x10000,0,0x1000000000000,1])
  | 2 => (word80 [1,0x10000,0,0,0x10000000000000001])
  | 3 => (word80 [0x10000,0,0,1])
  | 4 => (word80 [0x100000000,0x1000000000000,0x10000000000000001])
  | 5 => (word80 [0x1000000000000,1])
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
  (x 0 &&& x 2) ||| (x 1 &&& x 3) ||| (x 0 &&& x 4) ||| (x 2 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) ||| (x 3 &&& x 5) ||| (x 0 &&& x 6) ||| (x 1 &&& x 6) ||| (x 2 &&& x 6) ||| (x 4 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 7) ||| (x 2 &&& x 7) ||| (x 4 &&& x 7) ||| (x 5 &&& x 7) ||| (x 6 &&& x 7)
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
private def limbs80 (pages : Array (Array Nat)) (i : Nat) : Nat :=
  ((pages[i/32]?).getD #[])[i%32]?.getD 0

def packedAt (word : Nat → Nat) (pos len : Nat) :=
  let i := pos/80
  let shift := pos % 80
  let lo := word i >>> shift
  if shift+len ≤ 80 then lo &&& ((1 <<< len)-1)
  else (lo ||| (word (i+1) <<< (80-shift))) &&& ((1 <<< len)-1)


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



def target (x : Fin 8 → Bool) : Bool := decide (∃ i < ([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)
def smallCircuit : Circuit := ⟨[⟨.or,[0,7]⟩,⟨.or,[0,4]⟩,⟨.or,[2,4]⟩,⟨.or,[1,5]⟩,⟨.or,[5,6]⟩,⟨.or,[1,8]⟩,⟨.or,[2,7]⟩,⟨.or,[3,7]⟩,⟨.or,[6,8]⟩,⟨.and,[15,11]⟩,⟨.and,[13,12]⟩,⟨.and,[14,9]⟩,⟨.and,[16,10]⟩,⟨.or,[17,18]⟩,⟨.or,[21,19]⟩,⟨.or,[22,20]⟩], 23⟩

theorem witnessMonotone : ∀ g ∈ smallCircuit.gates,
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [smallCircuit,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨Or.inl rfl,by decide⟩ | exact ⟨Or.inr rfl,by decide⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem witnessCorrect : ∀ x : Fin 8 → Bool, smallCircuit.eval (List.ofFn x) = target x := by
  decide +kernel

theorem witnessSize : smallCircuit.gates.length = 16 := rfl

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

def lowRow (i : Fin 8) : Row := Fin.ofNat 512 (1 <<< ([2, 3, 0, 1, 0, 0, 0, 0] : List Nat).getD i.val 0)
def highRow (i : Fin 8) : Row := Fin.ofNat 512 ((1 <<< i.val) ||| (1 <<< ([2, 3, 0, 1, 0, 0, 0, 0] : List Nat).getD i.val 0))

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
    (lower : Impossible true graph 14 sevenInputs.toFinset) (gates : List Gate) (o : Nat)
    (fit : ∀ g ∈ gates, (g.op=GateOp.and ∨ g.op=GateOp.or ∨ g.op=GateOp.not) ∧ g.inputs.length≤2)
    (correct : ∀ x : Fin 8 → Bool, (Circuit.mk gates o).eval (List.ofFn x)=target x) :
    ∃ (gs : List Gate) (out : Nat), (∀ g ∈ gs, (g.op=GateOp.and ∨ g.op=GateOp.or) ∧ g.inputs.length≤2) ∧
       gs.length≤gates.length ∧ ∀ x : Fin 8 → Bool, (Circuit.mk gs out).eval (List.ofFn x)=target x := by
  classical
  by_cases big : 16 ≤ gates.length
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
def g21Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x3ff63ff63ff63ff63f,0xf63ff63ff63ff63ff63f])),(BitVec.ofNat 152 (word80 [0x492049204920492049,0x20492049204920492049]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xc7fbc7fbc7fbc7fbc7,0xfbc7fbc7fbc7fbc7fbc7])),(BitVec.ofNat 152 (word80 [0x924092409240924092,0x40924092409240924092]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xf8fdf8fdf8fdf8fdf8,0xfdf8fdf8fdf8fdf8fdf8])),(BitVec.ofNat 152 (word80 [0x248124812481248124,0x81248124812481248124]))),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g21C : List ColumnInfo := []
def g21A : List (List Nat) := [[],[66],[32],[32,64],[64,32],[64]]
def g21D3 (j : Nat) := if j=0 then 0x7 else 0
def g21L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g21D3)
  | _ => emptyPacking
def g21I (_ _ : Nat) : Option (Nat × Nat) := none
def g21 : Forest := ⟨21,3,fun i => g21Y[i]?.getD (0,0),g21C,g21A,g21L,g21I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g21P3_0 : block g21 3 0 1=true := by
  apply cellsBlock (ar:=3) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g21B3 : block g21 3 0 1=true := g21P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g21T : checkedTables g21 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g21 0 0 0 = true)
  · exact (rfl : block g21 1 0 0 = true)
  · exact (rfl : block g21 2 0 0 = true)
  · exact g21B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g21G : graphValid g21 (boundsBefore []) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low21 : Lower true (varsX 21) (graphGoal 21) 4 := lower_forest (g:=g21) (i:=0) (hints:=2) (before_sound [] baseKnown) g21G g21T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K21 := extendKnown [] 4 [(21,[]),(42,[16,50,84]),(69,[100,84]),(81,[66,50,99,83]),(84,[32,16,65,49,99,83]),(133,[116,84,101]),(145,[66,50,115,83,101]),(148,[32,16,65,49,115,83,101]),(161,[82,50,116,100]),(162,[16,82,50,116,100]),(193,[98,50,116,83,84]),(196,[32,16,97,49,116,83,84]),(208,[64,16,98,49,115,82,83])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V21 : Known true K21 := extend_ok (m:=21) baseKnown low21 (by decide +kernel)
def g39Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xe6de3fff03fff1ffe6,0xde3fff03fff1ffe6de3f])),(BitVec.ofNat 152 (word80 [0x648490a2850240206,0x48490a28502402064849]))),((BitVec.ofNat 152 (word80 [0x19e9c0fffc07fe3f19,0xe9c0fffc07fe3f19e9c0])),(BitVec.ofNat 152 (word80 [0x50e8db2c3161408450,0xe8db2c3161408450e8db]))),((BitVec.ofNat 152 (word80 [0xece607fffff8003fec,0xe607fffff8003fece607])),(BitVec.ofNat 152 (word80 [0x8a7b6b04185892808,0xa7b6b04185892808a7b6]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x1b3df8ffffffffc01b,0x3df8ffffffffc01b3df8])),(BitVec.ofNat 152 (word80 [0x891524c08206003089,0x1524c082060030891524]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g39C : List ColumnInfo := []
def g39A : List (List Nat) := [[],[80,33]]
def g39D3 (j : Nat) := if j=0 then 0xf else 0
def g39L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g39D3)
  | _ => emptyPacking
def g39I (_ _ : Nat) : Option (Nat × Nat) := none
def g39 : Forest := ⟨39,3,fun i => g39Y[i]?.getD (0,0),g39C,g39A,g39L,g39I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g39P3_0 : block g39 3 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g39B3 : block g39 3 0 1=true := g39P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g39T : checkedTables g39 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g39 0 0 0 = true)
  · exact (rfl : block g39 1 0 0 = true)
  · exact (rfl : block g39 2 0 0 = true)
  · exact g39B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g39G : graphValid g39 (boundsBefore K21) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low39 : Lower true (varsX 39) (graphGoal 39) 4 := lower_forest (g:=g39) (i:=0) (hints:=82) (before_sound K21 V21) g39G g39T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K39 := extendKnown K21 4 [(39,[]),(45,[80,33,49]),(51,[66,50]),(57,[49,66]),(75,[16,50,101]),(78,[16,32,48,101]),(90,[96,49,66,16,81]),(102,[16,32,80,48,67,100]),(142,[16,32,48,117,101]),(172,[80,33,49,16,65,116,100]),(184,[112,49,66,16,33,98])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V39 : Known true K39 := extend_ok (m:=39) V21 low39 (by decide +kernel)
def g43Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xe6e00e3f80fc7e3fcd,0xc01c7f01f8fc7f9b8038])),(BitVec.ofNat 152 (word80 [0x56e1b6d52a292480ad,0xc36daa545249015b86db]))),((BitVec.ofNat 152 (word80 [0xfdb871ffff007fc7fb,0x70e3fffe00ff8ff6e1c7])),(BitVec.ofNat 152 (word80 [0x858892460c3208110b,0x11248c18641022162249]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfbb781ffffff8007f7,0x6f03ffffff000feede07])),(BitVec.ofNat 152 (word80 [0x23524983040312204,0x6a49306080624408d492]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x64ffe3ffffffff80c,0x9ffc7ffffffff0193ff8])),(BitVec.ofNat 152 (word80 [0x249204080400400,0x4924081008008000924]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g43C : List ColumnInfo := [(1,0,42,0,4)]
def g43A : List (List Nat) := [[],[49]]
def g43D4 (j : Nat) := if j=0 then 0x1f else 0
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
theorem g43G : graphValid g43 (boundsBefore K39) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low43 : Lower true (varsX 43) (graphGoal 43) 5 := lower_forest (g:=g43) (i:=0) (hints:=4149) (before_sound K39 V39) g43G g43T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K43 := extendKnown K39 5 [(43,[]),(53,[80,33,67]),(71,[16,50,101]),(101,[80,33,99,67]),(106,[96,49,32,81,66]),(135,[16,50,117,101]),(150,[16,32,67,117,101]),(166,[32,83,67,116,100]),(169,[48,16,33,114,66,100]),(178,[64,32,83,115,99]),(180,[80,33,16,67,49,115,99]),(228,[80,33,16,99,65,116])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V43 : Known true K43 := extend_ok (m:=43) V39 low43 (by decide +kernel)
def g85Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xdf7ec03c3ffe0fbefd,0x80787ffc1f7dfb00f0ff])),(BitVec.ofNat 152 (word80 [0x820404444444210408,0x8888888420810111111]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x1fbf43c3c3fff03f7e,0x878787ffe07efd0f0f0f])),(BitVec.ofNat 152 (word80 [0x40808888888420810,0x11111110841020222222]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xe03fbc03fc3fffc07f,0x7807f87fff80fef00ff0])),(BitVec.ofNat 152 (word80 [0x81011111110841020,0x22222221082040444444]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffc03ffc003fffff80,0x7ff8007fffff00fff000])),(BitVec.ofNat 152 (word80 [0x102022222221082040,0x44444442104080888888]))),(0x0,0x0),(0x0,0x0)]
def g85C : List ColumnInfo := [(1,0,84,0,4),(4,0,81,0,4),(16,0,69,0,4),(64,0,21,0,4)]
def g85A : List (List Nat) := [[],[100],[66],[66,98],[98,66],[98],[32],[32,100],[32,64],[32,64,96],[32,96,64],[32,96],[64,32],[64,32,98],[64],[64,96],[64,98],[64,98,32],[96,32,66],[96,32],[96,64],[96],[96,66,32],[96,66]]
def g85D3 := limbs80 #[#[0x23ea6a1221e12148110,0x8028]]
def g85D4 := limbs80 #[#[0x2fd0910bd42443e48110,0x609085870]]
def g85H4 (j : Nat) := if j=0 then 0xe8 else 0
def g85D5 (j : Nat) := if j=0 then 0xd1027d10 else 0
def g85H5 := limbs80 #[#[0x2e0000046b0c004,0x69584007236]]
def g85D6 (j : Nat) := if j=0 then 0x3904f else 0
def g85H6 := limbs80 #[#[0x681d00082002442a,0x3c000]]
def g85L : Nat → Packing
  | 3 => (2,3,2,0,0,5,0,g85D3)
  | 4 => (3,2,2,0,0,5,0,g85D4)
  | 5 => (1,1,2,0,0,0,0,g85D5)
  | 6 => (1,0,2,0,0,0,0,g85D6)
  | _ => emptyPacking
def g85I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 1 2 0 5 1 0 g85H4
  | 5 => lookupWord 2 13 3 9 2 3 g85H5
  | 6 => lookupWord 1 11 0 9 0 5 g85H6
  | _ => fun _ => none
def g85 : Forest := ⟨85,6,fun i => g85Y[i]?.getD (0,0),g85C,g85A,g85L,g85I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g85P3_0 : block g85 3 0 2=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g85B3 : block g85 3 0 2=true := g85P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g85P4_0 : block g85 4 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g85B4 : block g85 4 0 3=true := g85P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g85P5_0 : block g85 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g85B5 : block g85 5 0 1=true := g85P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g85P6_0 : block g85 6 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g85B6 : block g85 6 0 1=true := g85P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g85T : checkedTables g85 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g85 0 0 0 = true)
  · exact (rfl : block g85 1 0 0 = true)
  · exact (rfl : block g85 2 0 0 = true)
  · exact g85B3
  · exact g85B4
  · exact g85B5
  · exact g85B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g85G : graphValid g85 (boundsBefore K43) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low85 : Lower true (varsX 85) (graphGoal 85) 7 := lower_forest (g:=g85) (i:=0) (hints:=2) (before_sound K43 V43) g85G g85T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K85 := extendKnown K43 7 [(85,[]),(149,[118]),(197,[100,84,117]),(209,[66,50,99,83,117]),(212,[32,16,65,49,99,83,117])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V85 : Known true K85 := extend_ok (m:=85) V43 low85 (by decide +kernel)
def g163Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfe7d01c7fc0fc7cfe7,0xd01c7fc0fc7cfe7d01c7])),(BitVec.ofNat 152 (word80 [0x51d124928a290a051,0xd124928a290a051d1249]))),((BitVec.ofNat 152 (word80 [0x3f8b8e38fff007f3f8,0xb8e38fff007f3f8b8e38])),(BitVec.ofNat 152 (word80 [0x884b924930c3210884,0xb924930c3210884b9249]))),(0x0,0x0),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x3fe7703ffffff803fe,0x7703ffffff803fe7703f])),(BitVec.ofNat 152 (word80 [0x100024924104020100,0x2492410402010002492]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xc018ffc0fffffffc01,0x8ffc0fffffffc018ffc0])),(BitVec.ofNat 152 (word80 [0x200049248208040200,0x4924820804020004924]))),(0x0,0x0)]
def g163C : List ColumnInfo := [(1,0,162,0,4)]
def g163A : List (List Nat) := [[],[117],[16],[16,117]]
def g163D4 (j : Nat) := if j=0 then 0x1f else 0
def g163L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g163D4)
  | _ => emptyPacking
def g163I (_ _ : Nat) : Option (Nat × Nat) := none
def g163 : Forest := ⟨163,4,fun i => g163Y[i]?.getD (0,0),g163C,g163A,g163L,g163I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g163P4_0 : block g163 4 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g163B4 : block g163 4 0 1=true := g163P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g163T : checkedTables g163 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g163 0 0 0 = true)
  · exact (rfl : block g163 1 0 0 = true)
  · exact (rfl : block g163 2 0 0 = true)
  · exact (rfl : block g163 3 0 0 = true)
  · exact g163B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g163G : graphValid g163 (boundsBefore K85) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low163 : Lower true (varsX 163) (graphGoal 163) 5 := lower_forest (g:=g163) (i:=0) (hints:=85) (before_sound K85 V85) g163G g163T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K163 := extendKnown K85 5 [(163,[]),(165,[32,81,16]),(170,[48,113,32,81]),(198,[16,32,101]),(225,[80,97,33,50,67]),(226,[80,97,32,50,67,65])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V163 : Known true K163 := extend_ok (m:=163) V85 low163 (by decide +kernel)
def g31Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xc00fff0ffffffc00ff,0xfff0fffeea3a5303f03f])),(BitVec.ofNat 152 (word80 [0x84a08a210802284a02,0x80220882200a53145145]))),((BitVec.ofNat 152 (word80 [0xfff0000ffc3fffff00,0x3fffffc009adfd000fc0])),(BitVec.ofNat 152 (word80 [0xc42c405090b10c4b,0x11404108092d994d34d3]))),((BitVec.ofNat 152 (word80 [0xfffffff0003fffffff,0xc000fffd77e88afc003f])),(BitVec.ofNat 152 (word80 [0x90130026104c0100c,0x584120152a08828a28a]))),((BitVec.ofNat 152 (word80 [0x3fffffff,0xffff00012697f4000fc0])),(BitVec.ofNat 152 (word80 [0x2e09c08b8227026090,0x26009c11269264b2cb2c]))),((BitVec.ofNat 152 (word80 [0xffffffffffc0000000,0x39d530dfff000])),(BitVec.ofNat 152 (word80 [0x300e000c00380380e0,0x3808e0208d5104c30c30]))),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g31C : List ColumnInfo := [(0,2,21,8,5)]
def g31A : List (List Nat) := [[],[66],[49],[49,66],[32],[32,64],[32,49],[32,49,64],[64,32],[64],[64,49,32],[64,49]]
def g31D5 (j : Nat) := if j=0 then 0x3f else 0
def g31L : Nat → Packing
  | 5 => (1,0,1,0,0,0,0,g31D5)
  | _ => emptyPacking
def g31I (_ _ : Nat) : Option (Nat × Nat) := none
def g31 : Forest := ⟨31,5,fun i => g31Y[i]?.getD (0,0),g31C,g31A,g31L,g31I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P5_0 : block g31 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g31B5 : block g31 5 0 1=true := g31P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31T : checkedTables g31 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g31 0 0 0 = true)
  · exact (rfl : block g31 1 0 0 = true)
  · exact (rfl : block g31 2 0 0 = true)
  · exact (rfl : block g31 3 0 0 = true)
  · exact (rfl : block g31 4 0 0 = true)
  · exact g31B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31G : graphValid g31 (boundsBefore K163) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low31 : Lower true (varsX 31) (graphGoal 31) 6 := lower_forest (g:=g31) (i:=0) (hints:=4146) (before_sound K163 V163) g31G g31T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K31 := extendKnown K163 6 [(31,[]),(62,[16,32,48,64,80]),(124,[32,49,64,81,96,16])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V31 : Known true K31 := extend_ok (m:=31) V163 low31 (by decide +kernel)
def g47Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xffc01ffffe1fffc01f,0xfff87fffe4d2a4007c1f])),(BitVec.ofNat 152 (word80 [0x228944508440228940,0xa01108826012a45294a5]))),((BitVec.ofNat 152 (word80 [0xffffe007ffe1ffffe0,0xfffffc03359f20f83e0])),(BitVec.ofNat 152 (word80 [0xb01816028040b0182,0xc0a00108205932318c63]))),((BitVec.ofNat 152 (word80 [0xfffffff80001ffffff,0xf0007ffccfd11c00001f])),(BitVec.ofNat 152 (word80 [0x4c12098530894c2213,0xac252008fc119ad6b5a]))),((BitVec.ofNat 152 (word80 [0x1ffffff,0xffff80004d2fe9f003e0])),(BitVec.ofNat 152 (word80 [0x701c0e01c110700c04,0x3001c104506c8c6318c]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffffffffffe000000,0x33aa61bfffc00])),(BitVec.ofNat 152 (word80 [0x802010060001803018,0xc0460211aa001084210]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g47C : List ColumnInfo := [(0,4,42,1,5),(4,0,43,0,5),(1,4,42,0,4),(2,0,45,0,4),(8,0,39,0,4)]
def g47A : List (List Nat) := [[],[49]]
def g47D4 (j : Nat) := if j=0 then 0x57d4d41 else 0
def g47D5 := limbs80 #[#[0x260d140ff41fd41fd31,0x2012]]
def g47H5 (j : Nat) := if j=0 then 0x0 else 0
def g47D6 (j : Nat) := if j=0 then 0x18d09f else 0
def g47H6 := limbs80 #[#[0x8c000000000500,0x1880000000000000000,0x1000000003d000000000]]
def g47L : Nat → Packing
  | 4 => (1,2,3,0,0,0,0,g47D4)
  | 5 => (3,1,3,0,0,5,0,g47D5)
  | 6 => (1,0,3,0,0,0,0,g47D6)
  | _ => emptyPacking
def g47I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 2 0 4 0 0 g47H5
  | 6 => lookupWord 1 43 0 7 2 1 g47H6
  | _ => fun _ => none
def g47 : Forest := ⟨47,6,fun i => g47Y[i]?.getD (0,0),g47C,g47A,g47L,g47I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P4_0 : block g47 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g47B4 : block g47 4 0 1=true := g47P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P5_0 : block g47 5 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g47B5 : block g47 5 0 3=true := g47P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P6_0 : block g47 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g47B6 : block g47 6 0 1=true := g47P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47T : checkedTables g47 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g47 0 0 0 = true)
  · exact (rfl : block g47 1 0 0 = true)
  · exact (rfl : block g47 2 0 0 = true)
  · exact (rfl : block g47 3 0 0 = true)
  · exact g47B4
  · exact g47B5
  · exact g47B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47G : graphValid g47 (boundsBefore K31) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low47 : Lower true (varsX 47) (graphGoal 47) 7 := lower_forest (g:=g47) (i:=0) (hints:=4146) (before_sound K31 V31) g47G g47T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K47 := extendKnown K31 7 [(47,[]),(55,[80,33,67]),(59,[66]),(61,[80,33,49,65]),(79,[16,50,101]),(91,[16,50,66,101]),(94,[16,32,48,64,101]),(109,[80,33,49,97,65]),(110,[96,49,81,64]),(121,[80,65,50,98]),(122,[96,49,66,81,32]),(143,[16,50,117,101]),(155,[16,50,66,117,101]),(158,[16,32,48,64,117,101]),(188,[80,33,49,65,16,113,97]),(236,[80,33,49,97,64,116]),(248,[80,65,50,98,16,113,33])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V47 : Known true K47 := extend_ok (m:=47) V31 low47 (by decide +kernel)
def g87Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfe1ff00ff87f87ffc0,0x7fc7ffffd3b94000f0ff])),(BitVec.ofNat 152 (word80 [0x1440a0a05101100285,0x2902008418941111111]))),((BitVec.ofNat 152 (word80 [0x1ffff0007ff87fff,0x8007f1fc231ee00f0000])),(BitVec.ofNat 152 (word80 [0x588ac4c5622a012b06,0x2b214491231ee7777777]))),((BitVec.ofNat 152 (word80 [0x1fffffff80007fff,0xfff801ff9c1f30f00f0f])),(BitVec.ofNat 152 (word80 [0x61030101800c220c08,0xc0188201c1602222222]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffe000000000007fff,0xfffffe000be4bf000ff0])),(BitVec.ofNat 152 (word80 [0x800c06060430443010,0x300200c20260b4444444]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffffffffff8000,0x6442cffff000])),(BitVec.ofNat 152 (word80 [0x1008080040004020,0x40040100000008888888]))),(0x0,0x0),(0x0,0x0)]
def g87C : List ColumnInfo := [(2,0,85,0,7)]
def g87A : List (List Nat) := [[],[66],[32],[32,64],[64,32],[64]]
def g87D7 (j : Nat) := if j=0 then 0x3f else 0
def g87L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,g87D7)
  | _ => emptyPacking
def g87I (_ _ : Nat) : Option (Nat × Nat) := none
def g87 : Forest := ⟨87,7,fun i => g87Y[i]?.getD (0,0),g87C,g87A,g87L,g87I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g87P7_0 : block g87 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g87B7 : block g87 7 0 1=true := g87P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g87T : checkedTables g87 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g87 0 0 0 = true)
  · exact (rfl : block g87 1 0 0 = true)
  · exact (rfl : block g87 2 0 0 = true)
  · exact (rfl : block g87 3 0 0 = true)
  · exact (rfl : block g87 4 0 0 = true)
  · exact (rfl : block g87 5 0 0 = true)
  · exact (rfl : block g87 6 0 0 = true)
  · exact g87B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g87G : graphValid g87 (boundsBefore K47) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low87 : Lower true (varsX 87) (graphGoal 87) 8 := lower_forest (g:=g87) (i:=0) (hints:=98) (before_sound K47 V47) g87G g87T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K87 := extendKnown K47 8 [(87,[]),(117,[32,81,64,49,96]),(151,[118])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V87 : Known true K87 := extend_ok (m:=87) V47 low87 (by decide +kernel)
def g103Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xff007fe1ff0fffc03f,0xfff0fffff95e0200f0ff])),(BitVec.ofNat 152 (word80 [0xa0501440220028281,0x40220020980602111111]))),((BitVec.ofNat 152 (word80 [0xffff8001fff0ffffc0,0x1fff0ff01c35b90f0f00])),(BitVec.ofNat 152 (word80 [0x2c06058814020b0305,0x81402042183511333333]))),((BitVec.ofNat 152 (word80 [0xfffffffe0000ffffff,0xe0000fff23b566f0000f])),(BitVec.ofNat 152 (word80 [0xb028160058442c0406,0x5844280213164666666]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffff,0xfffff000134bf8000ff0])),(BitVec.ofNat 152 (word80 [0xc0b058116088b02828,0x16000b040348e8cccccc]))),((BitVec.ofNat 152 (word80 [0xffffffffffff000000,0xcea8c5fff000])),(BitVec.ofNat 152 (word80 [0xc060018000c03030,0x18088c08468880888888]))),(0x0,0x0),(0x0,0x0)]
def g103C : List ColumnInfo := [(2,0,101,0,5)]
def g103A : List (List Nat) := [[],[96,81]]
def g103D5 (j : Nat) := if j=0 then 0x3f else 0
def g103L : Nat → Packing
  | 5 => (1,0,1,0,0,0,0,g103D5)
  | _ => emptyPacking
def g103I (_ _ : Nat) : Option (Nat × Nat) := none
def g103 : Forest := ⟨103,5,fun i => g103Y[i]?.getD (0,0),g103C,g103A,g103L,g103I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g103P5_0 : block g103 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g103B5 : block g103 5 0 1=true := g103P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g103T : checkedTables g103 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g103 0 0 0 = true)
  · exact (rfl : block g103 1 0 0 = true)
  · exact (rfl : block g103 2 0 0 = true)
  · exact (rfl : block g103 3 0 0 = true)
  · exact (rfl : block g103 4 0 0 = true)
  · exact g103B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g103G : graphValid g103 (boundsBefore K87) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low103 : Lower true (varsX 103) (graphGoal 103) 6 := lower_forest (g:=g103) (i:=0) (hints:=82) (before_sound K87 V87) g103G g103T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K103 := extendKnown K87 6 [(103,[]),(107,[16,50,101])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V103 : Known true K103 := extend_ok (m:=103) V87 low103 (by decide +kernel)
def g167Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfe1ff00ff87f87ffc0,0x7fff8fffd8b95000f0ff])),(BitVec.ofNat 152 (word80 [0x1440a0a05101100285,0x5012008488941111111]))),((BitVec.ofNat 152 (word80 [0x1ffff0007ff87fff,0x807ff1fc2b1e600f0f00])),(BitVec.ofNat 152 (word80 [0x5882c0c1620a010b06,0x160a0411291e43333333]))),((BitVec.ofNat 152 (word80 [0x1fffffff80007fff,0xff8001ff941fb0f0000f])),(BitVec.ofNat 152 (word80 [0x610b0505802c222c08,0x182c48a01416b6666666]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffe000000000007fff,0xfffffe000be4bf000ff0])),(BitVec.ofNat 152 (word80 [0x800c06060430443010,0x203000c20260b4444444]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffffffffff8000,0x6442cffff000])),(BitVec.ofNat 152 (word80 [0x1008080040004020,0x40400100000008888888]))),(0x0,0x0)]
def g167C : List ColumnInfo := [(1,0,166,0,5),(2,0,165,0,5),(4,0,163,0,5),(32,0,135,0,5)]
def g167A : List (List Nat) := [[],[80,33]]
def g167D6 (j : Nat) := if j=0 then 0x4e09f else 0
def g167L : Nat → Packing
  | 6 => (1,0,2,0,0,0,0,g167D6)
  | _ => emptyPacking
def g167I (_ _ : Nat) : Option (Nat × Nat) := none
def g167 : Forest := ⟨167,6,fun i => g167Y[i]?.getD (0,0),g167C,g167A,g167L,g167I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g167P6_0 : block g167 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g167B6 : block g167 6 0 1=true := g167P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g167T : checkedTables g167 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g167 0 0 0 = true)
  · exact (rfl : block g167 1 0 0 = true)
  · exact (rfl : block g167 2 0 0 = true)
  · exact (rfl : block g167 3 0 0 = true)
  · exact (rfl : block g167 4 0 0 = true)
  · exact (rfl : block g167 5 0 0 = true)
  · exact g167B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g167G : graphValid g167 (boundsBefore K103) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low167 : Lower true (varsX 167) (graphGoal 167) 7 := lower_forest (g:=g167) (i:=0) (hints:=82) (before_sound K103 V103) g167G g167T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K167 := extendKnown K103 7 [(167,[]),(171,[16,50,117]),(179,[66,50]),(230,[16,32,80,48,67,100]),(234,[112,49,98,16,66])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V167 : Known true K167 := extend_ok (m:=167) V103 low167 (by decide +kernel)
def g173Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xffc03ffff0fffc03f,0xe1ffffffe9561600f0ff])),(BitVec.ofNat 152 (word80 [0x204848081220048480,0x44120020890602111111]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffc03fff0ffffc0,0x1ff0fff24b5730f000f])),(BitVec.ofNat 152 (word80 [0x42911150a40229010a,0x88242240209171666666]))),((BitVec.ofNat 152 (word80 [0xffffffc0000ffffff,0xfe000ff01bb52c000f00])),(BitVec.ofNat 152 (word80 [0x88e0606238448e2623,0x13848820bb50cbbbbbb]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xf00000000000ffffff,0xfffff000134bf8f00ff0])),(BitVec.ofNat 152 (word80 [0x3018180c08830080c,0x400304104870444444]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffffffff000000,0xcea8c5fff000])),(BitVec.ofNat 152 (word80 [0xc0202030000c03030,0x11808c08462084888888]))),(0x0,0x0)]
def g173C : List ColumnInfo := [(0,8,133,32,5),(4,0,169,0,5),(8,0,165,0,5),(1,0,172,0,4),(32,8,133,0,4),(128,0,45,0,4)]
def g173A : List (List Nat) := [[],[112]]
def g173D4 (j : Nat) := if j=0 then 0x5dd4540 else 0
def g173D5 (j : Nat) := if j=0 then 0xc8404fd40 else 0
def g173H5 (j : Nat) := if j=0 then 0xc0 else 0
def g173D6 (j : Nat) := if j=0 then 0x2b460bf else 0
def g173H6 (j : Nat) := if j=0 then 0x6 else 0
def g173L : Nat → Packing
  | 4 => (1,2,3,0,0,0,0,g173D4)
  | 5 => (1,1,3,0,0,0,0,g173D5)
  | 6 => (1,0,3,0,0,0,0,g173D6)
  | _ => emptyPacking
def g173I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 2 0 4 0 0 g173H5
  | 6 => lookupWord 1 2 0 4 0 0 g173H6
  | _ => fun _ => none
def g173 : Forest := ⟨173,6,fun i => g173Y[i]?.getD (0,0),g173C,g173A,g173L,g173I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g173P4_0 : block g173 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g173B4 : block g173 4 0 1=true := g173P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g173P5_0 : block g173 5 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g173B5 : block g173 5 0 1=true := g173P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g173P6_0 : block g173 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g173B6 : block g173 6 0 1=true := g173P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g173T : checkedTables g173 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g173 0 0 0 = true)
  · exact (rfl : block g173 1 0 0 = true)
  · exact (rfl : block g173 2 0 0 = true)
  · exact (rfl : block g173 3 0 0 = true)
  · exact g173B4
  · exact g173B5
  · exact g173B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g173G : graphValid g173 (boundsBefore K167) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low173 : Lower true (varsX 173) (graphGoal 173) 7 := lower_forest (g:=g173) (i:=0) (hints:=20482) (before_sound K167 V167) g173G g173T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K173 := extendKnown K167 7 [(173,[]),(174,[16,50,117]),(185,[66]),(186,[16,50,66,117]),(203,[96,33,16,81]),(206,[96,16,81]),(218,[96,16,66,81]),(233,[98,66])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V173 : Known true K173 := extend_ok (m:=173) V167 low173 (by decide +kernel)
def g181Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x3fc7f807f8ff1ffe0,0x7fffffcfd609000ff0ff])),(BitVec.ofNat 152 (word80 [0x80801010100200041,0x2040080000011111111]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfc007fff800ffe1fff,0x80fe3ff1cdec00f00f0f])),(BitVec.ofNat 152 (word80 [0x109112121222404482,0x240889040cac22222222]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x7ffffff0001fff,0xff003ffe31e30f000ff0])),(BitVec.ofNat 152 (word80 [0xa12224242404848904,0x8511200b14344444444]))),((BitVec.ofNat 152 (word80 [0xffff80000000001fff,0xffffc0003b98f000f000])),(BitVec.ofNat 152 (word80 [0xc1c038383847090e08,0x30601c293b9866666666]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffffffffffe000,0x2816ffff0000])),(BitVec.ofNat 152 (word80 [0x20040404008001010,0x40802000000088888888]))),(0x0,0x0)]
def g181C : List ColumnInfo := [(32,0,149,0,7)]
def g181A : List (List Nat) := [[],[66],[112],[112,66]]
def g181D7 (j : Nat) := if j=0 then 0x3f else 0
def g181L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,g181D7)
  | _ => emptyPacking
def g181I (_ _ : Nat) : Option (Nat × Nat) := none
def g181 : Forest := ⟨181,7,fun i => g181Y[i]?.getD (0,0),g181C,g181A,g181L,g181I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g181P7_0 : block g181 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g181B7 : block g181 7 0 1=true := g181P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g181T : checkedTables g181 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g181 0 0 0 = true)
  · exact (rfl : block g181 1 0 0 = true)
  · exact (rfl : block g181 2 0 0 = true)
  · exact (rfl : block g181 3 0 0 = true)
  · exact (rfl : block g181 4 0 0 = true)
  · exact (rfl : block g181 5 0 0 = true)
  · exact (rfl : block g181 6 0 0 = true)
  · exact g181B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g181G : graphValid g181 (boundsBefore K173) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low181 : Lower true (varsX 181) (graphGoal 181) 8 := lower_forest (g:=g181) (i:=0) (hints:=2) (before_sound K173 V173) g181G g181T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K181 := extendKnown K173 8 [(181,[]),(199,[96,49,32,65,33,81]),(229,[100])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V181 : Known true K181 := extend_ok (m:=181) V173 low181 (by decide +kernel)
def g182Y : Array (Bits × Bits) := #[(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffc00ff87fc3fff00,0xffffffe257e300007fe0])),(BitVec.ofNat 152 (word80 [0x20a82a051048802a2a,0xa12004a546306318c63]))),((BitVec.ofNat 152 (word80 [0xfffff0007ffc3ffff,0xff1ffd9276c00f801f])),(BitVec.ofNat 152 (word80 [0x42308c262110088c0c,0x4c0444811226ca5294a5]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffff80003ffff,0xff001ffce8f541f0001f])),(BitVec.ofNat 152 (word80 [0x84c130480261113030,0x10588900e8d114a5294a]))),((BitVec.ofNat 152 (word80 [0xf0000000000003ffff,0xffffe0005f98fe0003e0])),(BitVec.ofNat 152 (word80 [0x701c070438221c040,0x60600e100b98d8c6318c]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffffffffffffc0000,0x3280bbffffc00])),(BitVec.ofNat 152 (word80 [0x80200800400020080,0x80801000000021084210]))),(0x0,0x0)]
def g182C : List ColumnInfo := [(2,0,180,0,5),(4,0,178,0,5),(16,0,166,0,5),(32,0,150,0,5),(20,0,162,0,4),(34,0,148,0,4)]
def g182A : List (List Nat) := [[],[66],[33,84],[33,81,65],[65,33,82],[65,82],[81],[81,66]]
def g182D4 := limbs80 #[#[0x9bd89544426d6215110,0x31826f625474]]
def g182D5 := limbs80 #[#[0x7c54443f2808857d4d40,0xfea8885f95110beaa221,0x7d4d40bfa8a81fb40502,0xcc8d018160c02faa3a07,0x882188201161080d176b,0x8118204c10001]]
def g182H5 (j : Nat) := if j=0 then 0x3921f000827800 else 0
def g182D6 := limbs80 #[#[0x540a0380ff40fd40fd10,0x2150c8543]]
def g182H6 := limbs80 #[#[0x2d30000000000001b,0x700191c6554002e15200,0x42278361b02001810018,0x285f5c0000180000c]]
def g182D7 (j : Nat) := if j=0 then 0x1605f else 0
def g182H7 := limbs80 #[#[0x58a5001c4b0e,0x158ba0062400000,0x12400ec800040,0x850000]]
def g182L : Nat → Packing
  | 4 => (3,3,3,0,0,4,0,g182D4)
  | 5 => (10,2,3,0,0,7,0,g182D5)
  | 6 => (3,1,3,0,0,6,0,g182D6)
  | 7 => (1,0,3,0,0,0,0,g182D7)
  | _ => emptyPacking
def g182I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 7 0 8 2 2 g182H5
  | 6 => lookupWord 4 29 4 10 4 2 g182H6
  | 7 => lookupWord 3 31 1 9 2 3 g182H7
  | _ => fun _ => none
def g182 : Forest := ⟨182,7,fun i => g182Y[i]?.getD (0,0),g182C,g182A,g182L,g182I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g182P4_0 : block g182 4 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g182B4 : block g182 4 0 3=true := g182P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g182P5_0 : block g182 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g182P5_1 : block g182 5 1 9=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g182B5 : block g182 5 0 10=true := (@block_merge g182 5 0 1 9 g182P5_0 g182P5_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g182P6_0 : block g182 6 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g182B6 : block g182 6 0 3=true := g182P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g182P7_0 : block g182 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g182B7 : block g182 7 0 1=true := g182P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g182T : checkedTables g182 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g182 0 0 0 = true)
  · exact (rfl : block g182 1 0 0 = true)
  · exact (rfl : block g182 2 0 0 = true)
  · exact (rfl : block g182 3 0 0 = true)
  · exact g182B4
  · exact g182B5
  · exact g182B6
  · exact g182B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g182G : graphValid g182 (boundsBefore K181) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low182 : Lower true (varsX 182) (graphGoal 182) 8 := lower_forest (g:=g182) (i:=0) (hints:=269616208) (before_sound K181 V181) g182G g182T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K182 := extendKnown K181 8 [(182,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V182 : Known true K182 := extend_ok (m:=182) V181 low182 (by decide +kernel)
def g213Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xc0fc0fc0fdf81fbf7f,0x3f7efec0007c00f83ff])),(BitVec.ofNat 152 (word80 [0x820820820810410202,0x8204040210842108421]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xff000fff01ffe03fbf,0xfc07f7f400f801f07c1f])),(BitVec.ofNat 152 (word80 [0x41041041020820404,0x10408080421084210842]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffff00001ffffc03f,0xfff807f81f003e007fe0])),(BitVec.ofNat 152 (word80 [0x82082082041040808,0x20810100842108421084]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffffffffe0000003f,0xfffff803e0003fff8000])),(BitVec.ofNat 152 (word80 [0x104104104082081010,0x41020201084210842108]))),((BitVec.ofNat 152 (word80 [0xffffffffffffffffc0,0x3ffffc0000000])),(BitVec.ofNat 152 (word80 [0x208208208104102020,0x82040402108421084210]))),(0x0,0x0)]
def g213C : List ColumnInfo := [(1,0,212,0,7),(4,0,209,0,7),(16,0,197,0,7),(64,0,149,0,7),(128,0,85,0,7),(5,0,208,0,4),(17,0,196,0,4),(20,0,193,0,4),(65,0,148,0,4),(68,0,145,0,4),(80,0,133,0,4)]
def g213A : List (List Nat) := [[],[118],[100],[100,116],[116,100],[116],[66],[66,118],[66,98],[66,98,114],[66,114,98],[66,114],[98,66],[98,66,116],[98],[98,114],[98,116],[98,116,66],[114,66,100],[114,66],[114,98],[114],[114,100,66],[114,100],[32],[32,118],[32,100],[32,100,116],[32,116,100],[32,116],[32,64],[32,64,118],[32,64,96],[32,64,96,112],[32,64,112,96],[32,64,112],[32,96,64],[32,96,64,116],[32,96],[32,96,112],[32,96,116],[32,96,116,64],[32,112,64,100],[32,112,64],[32,112,96],[32,112],[32,112,100,64],[32,112,100],[64,32],[64,32,118],[64,32,98],[64,32,98,114],[64,32,114,98],[64,32,114],[64],[64,118],[64,96],[64,96,112],[64,112,96],[64,112],[64,98],[64,98,114],[64,98,32],[64,98,32,112],[64,98,112,32],[64,98,112],[64,114,98],[64,114],[64,114,32,96],[64,114,32],[64,114,96],[64,114,96,32],[96,32,66],[96,32,66,116],[96,32],[96,32,114],[96,32,116],[96,32,116,66],[96,64],[96,64,116],[96],[96,112],[96,116],[96,116,64],[96,66,32],[96,66,32,114],[96,66],[96,66,112],[96,66,114],[96,66,114,32],[96,114,64,66],[96,114,64],[96,114,66],[96,114,66,64],[96,114],[96,114,32],[112,32,66,100],[112,32,66],[112,32,98],[112,32],[112,32,100,66],[112,32,100],[112,64,100],[112,64],[112,96],[112],[112,100,64],[112,100],[112,66,32,98],[112,66,32],[112,66,96],[112,66],[112,66,98,32],[112,66,98],[112,98,64],[112,98,64,66],[112,98,66,64],[112,98,66],[112,98,32],[112,98]]
def g213D3 := limbs80 #[#[0x887805915350d2148110,0x4180360709aa26498a40,0x2]]
def g213D4 := limbs80 #[#[0x48110f415350d2148110,0x54d2148110b618550d21,0xe636454d2148110e6164,0x48110b638454d2148110,0xd4d2148110e6364d4d21,0xf41544c93148110b6184,0x48110f43544c93148110,0xd913148110f814350931,0xcb374d913148110ad183,0x4c91087b805d9544c910,0x82a4854300c3874dc165,0x808103df5df82d4b78d9,0x4002820a04000000120,0x1]]
def g213H4 := limbs80 #[#[0x0,0x0,0xfc4c0d00000010,0x30000000201000000000,0x7]]
def g213D5 := limbs80 #[#[0xa4290221d854d2148110,0x4887c1324c520443b1a9,0x850d214811087ee8b2a6,0xc520443f0a9a4290221f,0x10fc2e498a40887e1424,0xaa26290221dc55131481,0xa40886f1644c520443b9,0x15e5d54348110de6c898,0x254d20442f5b92a69022,0x8110cf2c8a9a408876b7,0xbdba2a6902219ed91534,0xa9a408867b64d4d20442,0x221bc585604c910af2e9,0xf76551324423ebb2a899,0x44c910adae5aa2648847,0x423ebb6a8992218fd935,0xe8b2a648856f72595324,0x992219edc1654c910a7e,0x63f74595324431e3a2ca,0xa654c9108fee8b2a6488,0x24423ebb4ca992215b5c,0x7ee8b1aa48856f7254d5,0xc7a92211f5d36354910a,0xb62007a1502e0023fba2,0x364a11a43106400e2370,0xbe681926317e5e16a531,0x16821fa7b1e6781d2711,0x669825a9323e8c22a872,0xc19cc144090805739216,0x7381801800a090605101,0x300242048144070605,0x8202041810904000241d],#[0x3481002410805020c200,0xc1d2040d221200c0810,0x404000074810204000,0x41010204]]
def g213H5 := limbs80 #[#[0x8000482242d520012002,0xc14f040e33182f831c33,0x14e0079e3c86b500da1,0x38920000c30355380000,0xcc0002992826fac32019,0x3c25237de40000301a47,0x58e100000001c8111823,0xc0004c8ca0a50614000,0x19787c3d868000101706,0x80000000000000060ca8,0x4941000000021b1,0x3d7030c7011a4b70f400,0xa01c8063b128,0x29e3a0200000000,0x31860240001804749400,0x180555c00002cc68000a,0x1c7218030001a920000,0xd00000ca0724720e600,0xe18480100008,0x606050100000000]]
def g213D6 := limbs80 #[#[0xfc4c520443e12148110,0x10ded4d2044379534811,0x9109fd8d524427d654c9,0x8110fe50d204427d63d4,0x4c910fe58132443f9534,0x54c910dfd51324437d54,0x5354910df995324437d6,0xd6354910bfd8d524437d,0x40600dc00dfd8d524437,0xf1935a94847d0436cb22,0x414795e43886067e5de6,0x12199d20a2870d03a732,0x333a414412202b3c3486,0x5d30e0662d3a58700414,0x4467083058228466143a,0x14288a42836114488241,0x2520ca5214144294a0c0,0x7c019989809920e90215,0x1c305662346610]]
def g213H6 := limbs80 #[#[0xe0080000a00220428a8a,0x6000a1836c06199004,0x400364127ccd051000,0x1200000321f808a0000a,0x800002343d8034000180,0xcf8a20a033c0082364e1,0xc2cc09f001c1389b732a,0x561e8a4f0ae185a01010,0xa001f322a4c9e0000d0c,0x1c1e0002005c499103c8,0x560184005d044d1e288,0x401de30ab0889800640,0x8717c044410cd007f8c0,0x11520000041a21011e,0x1b00c80001c303c34800,0x1002800014d0cc02,0x1440006c3c82b232190c,0x4c83a0000000001007d0,0x1860000000000e024480,0x4851ca31da230097e686,0x1aa02011c1800002016e,0x2068d53c599a380001e0,0x160d7648380000402,0x23dcd14730c13e0a0238,0xebb418000000001485e6,0x3801c00012004b00,0x7c030249872bc1ac0000,0x10f02a,0x9c020478a90e006d2800,0x72c0001e00cc1c04802,0xad9a2e8318001466474,0xe30e51e1c41356c1c30],#[0xa01e100de81044e22c19,0x317a024c012ec8734013]]
def g213D7 := limbs80 #[#[0x7f52442faa4887e48110,0x3015007f54910fe99221,0x94301030ba6694235a3f,0xa5011a6690a20e30ba66,0x38da6690a3c8a142a70,0x4]]
def g213H7 := limbs80 #[#[0x1061708a080,0x80800000000000000000,0x82470134006181200007,0x6400000000000000007,0x9e080001001f81878003,0x80080002005901180000,0x549c1800051a440710,0x101130c0f041d8172,0x12e3210000000008028,0xbc5800000000bc680000,0xa408000000000006018b,0x3c650350000000068088,0x6100000000000000006,0x6426780480005,0x80300000000000008218,0x0,0x7198618000000000000,0x1a180004006d81400000,0x6080000000000000006,0x80100005007abc480006,0x69c10000600748179,0x10410,0x50038,0x73410000000000000,0x3c500000000000000000,0x1ca14,0x9e100000000000000000,0x5583c184a8211,0x0,0x0,0x1a100000000000000000,0x31c479c3e810e0040],#[0x584420438,0x28358000000000000,0x707098740,0x403bc2480000,0x100265448]]
def g213D8 (j : Nat) := if j=0 then 0x2d2720806fd10 else 0
def g213H8 := limbs80 #[#[0x50403,0xc0000000000210f00000,0x20008140000000003129,0xe2,0xd01000000321,0xb0000000000000000000,0x60,0x206e0e030000006d0000,0xc1b000f11a,0xf02000000b2400]]
def g213D9 (j : Nat) := if j=0 then 0x219080bf else 0
def g213H9 := limbs80 #[#[0x9000000318003895808,0xb8f40600000000000785,0x1da5790a]]
def g213L : Nat → Packing
  | 3 => (2,6,4,0,0,5,0,g213D3)
  | 4 => (14,5,4,0,0,7,0,g213D4)
  | 5 => (38,4,4,0,0,10,0,g213D5)
  | 6 => (18,3,4,0,0,10,0,g213D6)
  | 7 => (5,2,4,0,0,8,0,g213D7)
  | 8 => (1,1,4,0,0,0,0,g213D8)
  | 9 => (1,0,4,0,0,0,0,g213D9)
  | _ => emptyPacking
def g213I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 1 29 0 12 1 7 g213H4
  | 5 => lookupWord 16 101 4 15 4 7 g213H5
  | 6 => lookupWord 30 149 7 17 6 7 g213H6
  | 7 => lookupWord 17 179 3 16 5 7 g213H7
  | 8 => lookupWord 4 67 2 12 3 5 g213H8
  | 9 => lookupWord 2 17 2 11 0 7 g213H9
  | _ => fun _ => none
def g213 : Forest := ⟨213,9,fun i => g213Y[i]?.getD (0,0),g213C,g213A,g213L,g213I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g213P3_0 : block g213 3 0 2=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g213B3 : block g213 3 0 2=true := g213P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g213P4_0 : block g213 4 0 14=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g213B4 : block g213 4 0 14=true := g213P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g213P5_0 : block g213 5 0 4=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g213P5_4 : block g213 5 4 34=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g213B5 : block g213 5 0 38=true := (@block_merge g213 5 0 4 34 g213P5_0 g213P5_4)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g213P6_0 : block g213 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g213P6_1 : block g213 6 1 6=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g213P6_7 : block g213 6 7 11=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g213B6 : block g213 6 0 18=true := (@block_merge g213 6 0 1 17 g213P6_0 (@block_merge g213 6 1 6 11 g213P6_1 g213P6_7))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g213P7_0 : block g213 7 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g213P7_3 : block g213 7 3 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g213B7 : block g213 7 0 5=true := (@block_merge g213 7 0 3 2 g213P7_0 g213P7_3)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g213P8_0 : block g213 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g213B8 : block g213 8 0 1=true := g213P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g213P9_0 : block g213 9 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g213B9 : block g213 9 0 1=true := g213P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g213T : checkedTables g213 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g213 0 0 0 = true)
  · exact (rfl : block g213 1 0 0 = true)
  · exact (rfl : block g213 2 0 0 = true)
  · exact g213B3
  · exact g213B4
  · exact g213B5
  · exact g213B6
  · exact g213B7
  · exact g213B8
  · exact g213B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g213G : graphValid g213 (boundsBefore K182) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low213 : Lower true (varsX 213) (graphGoal 213) 10 := lower_forest (g:=g213) (i:=0) (hints:=2) (before_sound K182 V182) g213G g213T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K213 := extendKnown K182 10 [(213,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V213 : Known true K213 := extend_ok (m:=213) V182 low213 (by decide +kernel)
def g227Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x1fe1fe01fe1fc3ffc,0x7ffe3ff1ecd460071c7])),(BitVec.ofNat 152 (word80 [0x141441414144088028,0x50a04802424506249249]))),((BitVec.ofNat 152 (word80 [0xfe001fffe001ffc3ff,0xf80ffc7fe17493038e38])),(BitVec.ofNat 152 (word80 [0x181881818188100830,0x60c08104095412249249]))),(0x0,0x0),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x1ffffffe0003ff,0xfff0007ffcc2f51c003f])),(BitVec.ofNat 152 (word80 [0xa0a10a0a0a00a11140,0x810512280082e1492492]))),((BitVec.ofNat 152 (word80 [0xffffe00000000003ff,0xffffff80003b4be00fc0])),(BitVec.ofNat 152 (word80 [0xc0c00c0c0c10c22181,0x2060030902a49492492]))),((BitVec.ofNat 152 (word80 [0xfffffffffffffffc00,0x30628fff000])),(BitVec.ofNat 152 (word80 [0x10010101001000202,0x4080040000000924924]))),(0x0,0x0)]
def g227C : List ColumnInfo := [(1,0,226,0,5)]
def g227A : List (List Nat) := [[],[101],[16],[16,101],[80,97],[80,97,16],[96,81,16],[96,81]]
def g227D5 (j : Nat) := if j=0 then 0x3f else 0
def g227L : Nat → Packing
  | 5 => (1,0,1,0,0,0,0,g227D5)
  | _ => emptyPacking
def g227I (_ _ : Nat) : Option (Nat × Nat) := none
def g227 : Forest := ⟨227,5,fun i => g227Y[i]?.getD (0,0),g227C,g227A,g227L,g227I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g227P5_0 : block g227 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g227B5 : block g227 5 0 1=true := g227P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g227T : checkedTables g227 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g227 0 0 0 = true)
  · exact (rfl : block g227 1 0 0 = true)
  · exact (rfl : block g227 2 0 0 = true)
  · exact (rfl : block g227 3 0 0 = true)
  · exact (rfl : block g227 4 0 0 = true)
  · exact g227B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g227G : graphValid g227 (boundsBefore K213) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low227 : Lower true (varsX 227) (graphGoal 227) 6 := lower_forest (g:=g227) (i:=0) (hints:=85) (before_sound K213 V213) g227G g227T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K227 := extendKnown K213 6 [(227,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V227 : Known true K227 := extend_ok (m:=227) V213 low227 (by decide +kernel)
def g63Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x7fffffe0ffffd92a29,0x2351cb0000ff00ff00ff])),(BitVec.ofNat 152 (word80 [0x2800420110182201,0x141c805050505050505]))),((BitVec.ofNat 152 (word80 [0x8003fffffff80a75a4,0xd6e15000ff000000ff00])),(BitVec.ofNat 152 (word80 [0x4b0228008208a7124,0xc6404013131313131313]))),((BitVec.ofNat 152 (word80 [0xfffc0000ffffefc3b2,0x2c8429000000ff0000ff])),(BitVec.ofNat 152 (word80 [0x20c10b0442402701b0,0x2484214a4a4a4a4a4a4a]))),((BitVec.ofNat 152 (word80 [0xffffffff0000209251,0x65fb34ff00000000ff00])),(BitVec.ofNat 152 (word80 [0x9004c001381208201,0x21bb302c2c2c2c2c2c2c]))),((BitVec.ofNat 152 (word80 [0x24dd4e,0xb16d0000000ffff0000])),(BitVec.ofNat 152 (word80 [0x4e0270089c0200dc4e,0xa1210b0b0b0b0b0b0b0]))),((BitVec.ofNat 152 (word80 [0x1324dd,0x980e26ffffff00000000])),(BitVec.ofNat 152 (word80 [0x70038010e0040104d8,0x180406c0c0c0c0c0c0c0]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g63C : List ColumnInfo := [(2,0,61,0,7),(4,0,59,0,7),(8,0,55,0,7),(16,0,47,0,7),(0,2,21,40,6),(0,4,42,17,6),(0,8,21,34,6),(0,16,42,5,6),(32,0,31,0,6),(1,4,42,16,5),(1,16,42,4,5),(2,8,21,32,5),(4,16,42,1,5),(10,0,53,0,5),(32,2,21,8,5),(32,8,21,2,5),(5,0,42,0,4),(5,16,42,0,4)]
def g63A : List (List Nat) := [[],[66],[49],[49,66],[80,33,67],[80,33,49,65],[80,65,33,50],[80,65,50]]
def g63D5 (j : Nat) := if j=0 then 0x327d937354520 else 0
def g63D6 := limbs80 #[#[0x2efb9aa2906bf644c520,0x9faeda8c41afd935148,0x2801c306801a9c38]]
def g63H6 (j : Nat) := if j=0 then 0xc0 else 0
def g63D7 := limbs80 #[#[0xd58450afd9120b758e10,0x59650bf59620ded4250b,0x4520ff54520ff4c520bf,0x931ffd4620ff4c620ffd,0x331547a2f8f43600ff50,0x220612383b7d52731777,0xe1218a08204898b0071,0x2870910304040208a185,0xb0d104161a01a1041e,0x10340342070d0100a21,0x8600d082054]]
def g63H7 := limbs80 #[#[0x6a000000600d100001b5,0x78000,0x0,0xcc40000000000000000,0x2]]
def g63D8 := limbs80 #[#[0xc50ff107f483fc21fd10,0x1fd31fe90ff943faa1f,0x1ed13e8a37950782a0c0,0x4b08a38914384a88b24e,0x81848a004a1c38a01511,0x28e24818304008a38920,0x460a03ca3891a38a180f,0x8e134e1433222ce2]]
def g63H8 := limbs80 #[#[0xa000388b1206781ca18,0x2c29a270f38843000f04,0xd8400025b2100000000,0xc8300c9e95000e163624,0x450]]
def g63D9 (j : Nat) := if j=0 then 0x1882013f else 0
def g63H9 := limbs80 #[#[0x11e18000000004a01,0x24c00000000c04000000,0x80000000038400000000,0x4c600000000000001a1,0x1a1cc1c480,0xda600041603a4e000a08,0x1a21cb84216e001c3800,0x2a0001a140000000,0x1f48004800000,0x448480000]]
def g63L : Nat → Packing
  | 5 => (1,4,5,0,0,0,0,g63D5)
  | 6 => (4,3,5,0,0,6,0,g63D6)
  | 7 => (12,2,5,0,0,9,0,g63D7)
  | 8 => (9,1,5,0,0,9,0,g63D8)
  | 9 => (1,0,5,0,0,0,0,g63D9)
  | _ => emptyPacking
def g63I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupWord 1 2 0 4 0 0 g63H6
  | 7 => lookupWord 1 37 0 9 2 3 g63H7
  | 8 => lookupWord 5 29 3 11 4 3 g63H8
  | 9 => lookupWord 6 67 3 11 4 3 g63H9
  | _ => fun _ => none
def g63 : Forest := ⟨63,9,fun i => g63Y[i]?.getD (0,0),g63C,g63A,g63L,g63I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_0 : block g63 5 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B5 : block g63 5 0 1=true := g63P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_0 : block g63 6 0 4=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B6 : block g63 6 0 4=true := g63P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_0 : block g63 7 0 4=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_4 : block g63 7 4 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_6 : block g63 7 6 6=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B7 : block g63 7 0 12=true := (@block_merge g63 7 0 4 8 g63P7_0 (@block_merge g63 7 4 2 6 g63P7_4 g63P7_6))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_0 : block g63 8 0 9=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B8 : block g63 8 0 9=true := g63P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_0 : block g63 9 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B9 : block g63 9 0 1=true := g63P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63T : checkedTables g63 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g63 0 0 0 = true)
  · exact (rfl : block g63 1 0 0 = true)
  · exact (rfl : block g63 2 0 0 = true)
  · exact (rfl : block g63 3 0 0 = true)
  · exact (rfl : block g63 4 0 0 = true)
  · exact g63B5
  · exact g63B6
  · exact g63B7
  · exact g63B8
  · exact g63B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63G : graphValid g63 (boundsBefore K227) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low63 : Lower true (varsX 63) (graphGoal 63) 10 := lower_forest (g:=g63) (i:=0) (hints:=4146) (before_sound K227 V227) g63G g63T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K63 := extendKnown K227 10 [(63,[]),(126,[16,32,48,64,80,96])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V63 : Known true K63 := extend_ok (m:=63) V227 low63 (by decide +kernel)
def g95Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x3fffffc1ffff60ac8,0x4caee8000007f01fc07f])),(BitVec.ofNat 152 (word80 [0x280280084044060880,0x400ce80a142850a14285]))),((BitVec.ofNat 152 (word80 [0xfc003ffffffe021c2c,0x13d9d30003f800003f80])),(BitVec.ofNat 152 (word80 [0x304b04500208221c28,0x3c941264c993264c993]))),((BitVec.ofNat 152 (word80 [0xffffc0001ffffbf0cb,0x81210b01fc000fe0007f])),(BitVec.ofNat 152 (word80 [0x400c0160809009404a,0x12103142850a142850a]))),((BitVec.ofNat 152 (word80 [0xffffffffe0000824f7,0x691ab200000000003f80])),(BitVec.ofNat 152 (word80 [0x8290298014e04820d7,0x6812b2d9b366cd9b366c]))),((BitVec.ofNat 152 (word80 [0x93710,0xa28774fe00000fffc000])),(BitVec.ofNat 152 (word80 [0xe00e010700803700,0xa2821060c183060c1830]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x4c917,0x7e4005fffffff0000000])),(BitVec.ofNat 152 (word80 [0x30030021801008015,0x1c000481020408102040]))),(0x0,0x0),(0x0,0x0)]
def g95C : List ColumnInfo := [(0,8,85,2,8),(8,0,87,0,8),(1,0,94,0,7),(2,8,85,0,7),(4,0,91,0,7),(16,0,79,0,7),(64,0,31,0,6),(5,0,90,0,4),(17,0,78,0,4),(20,0,75,0,4)]
def g95A : List (List Nat) := [[],[66],[32],[32,64],[64,32],[64]]
def g95D4 (j : Nat) := if j=0 then 0x1a2b6460b5454120 else 0
def g95D5 := limbs80 #[#[0x50940483aa5954250120,0x483ca5515250120eab65,0x5915254120d697554940,0x54120e6b64549504839a,0xb6982d51504835add152,0x5d9544838ed935454120,0x4832ed9170d51208fb80,0x1d37059520a3d85d9354,0x8d01d345ca0d141c032e,0x8080002836294c]]
def g95H5 (j : Nat) := if j=0 then 0xe16 else 0
def g95D6 := limbs80 #[#[0x3b4a92a0907a94250120,0xfd2a4a02412fdd16548,0x837db2a80906f9655012,0x20fd6e4a8241fa549504,0x483bdaa2a09077954541,0x120df6c8a8241be59150,0x44833eb2aa8905fb7454,0x51209feecaa2413f5d95,0x544835fb26a8905f970d,0x591209faedaa2419f597,0x1654827ebaec8904ff75,0x59520b7ee8b2a417edc,0xd1654835e3a2ca906fb7,0x70995209fee8b2a41afd,0x5d3654827ebb4ca905f9,0xb7054950bf6e0a92a13f,0xfd93525433fb22a4a877,0xbf7458950afae9a92a19,0x3fdd162d427eba6c4a85,0x78a8431e4d85f258a401,0x5610fb7aba1b6d564309,0x75a2b74ea0cee5d288dc,0xee46ef5da1cde3b037bb,0x8178f049085f3f6ba9c,0x82141100f1e010649ce1,0x810000808205c7806102,0x80101c4080141c80801,0x400e0e2043820700400a,0x8604002005041020050,0x35040000a8]]
def g95H6 := limbs80 #[#[0x6200032492902e13f0,0x20c9094c0000,0x542000727d1784c00000,0x8bc022c00185fd330921,0xd8800a2800000405d672,0x3827220000000065461d,0x20f83000746e0654]]
def g95D7 := limbs80 #[#[0xf59120fe54120fe50120,0xd9520bf59520bfd9120b,0x8950dfd4950df54950bf,0x120ff55120bf58b50bfd,0x20ff59520ff59120ffd5,0xff58950ff54950ff995,0x90ba2585a0c000ffd895,0xc9ce691865a144481023,0xb1c159079aa528ba107,0x648b3242c461f3906207,0x3186c55cc7149207c465,0x522105c731c4c4792217,0x54d62cc51e2cd41851b3,0x51c6185887105506cc4c,0x88710920789516245019,0xf1c065221624501c4195,0x60940c75540]]
def g95H7 := limbs80 #[#[0xa008,0x0,0x0,0x0,0x345000000,0x50821f00,0x0,0x1c8b00041140000000,0x0,0x0,0x30000000000000000000,0x73151130054c,0x0,0x0,0x68200000000000,0xe1a0000000000,0x0,0x1246000000000000,0x0,0x4b1204400000000000,0xd0200000000000,0x1c480000000000,0xc0000004418000000000,0x588,0xc38000000000000000,0x5b4000000000000,0x7604200076998198860,0x4,0x4500000000,0x0,0x0,0x0],#[0x66d25800000000028440,0xb,0x0,0x0,0x2110000000000,0x0,0x0,0x28400000000039480000,0x1,0x0,0xa100000000000000000,0x0,0x0,0x1900000000,0x1c9a0000,0x0,0x184c0000000000000000,0x0,0x28c2000000000000000,0x11000,0x0,0x850000,0x0,0x70b0001824000000,0x0,0x2c8000000000000000,0x0,0xb01d8940000000,0x0,0x0,0x767827c000000000000,0xf000000000],#[0x0,0x349200000000000000,0x0,0x0,0x6014001b0a000,0x0,0x120f0000000001e1500,0x0,0x4900009048000001a170,0x6980000003,0x1a4c,0x0,0xd48000000000,0x106c00000000000,0x2c0200000000000000,0x70500000000000000,0x0,0x60e0000000000000000,0x0,0x40b00,0x0,0x0,0x14000000000000,0x0,0x5030000000000000,0x0,0x180e00000000,0x282600000000000000,0x60a0,0x0,0x9068001112000000,0x0],#[0x69c000000003000000]]
def g95D8 := limbs80 #[#[0xc79aa407fd43faa1fd20,0x98d13568298d131ea414,0x1ad046]]
def g95H8 := limbs80 #[#[0x3000f40000050a002e62,0x90854120968700020,0x470bb6bc31000a28b11,0x7006a2fd2900cf10000d,0x60a805c6a000f4,0x50110220f000827f21,0x6030107e24000b0d0000,0x60e000b0072]]
def g95D9 (j : Nat) := if j=0 then 0x1542317f else 0
def g95H9 := limbs80 #[#[0x92000000000000040000,0x54000000352,0x82000000098880,0x6003c400000000000000,0x7]]
def g95L : Nat → Packing
  | 4 => (1,5,4,0,0,0,0,g95D4)
  | 5 => (13,4,4,0,0,7,0,g95D5)
  | 6 => (39,3,4,0,0,9,0,g95D6)
  | 7 => (18,2,4,0,0,10,0,g95D7)
  | 8 => (3,1,4,0,0,7,0,g95D8)
  | 9 => (1,0,4,0,0,0,0,g95D9)
  | _ => emptyPacking
def g95I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 2 0 6 0 2 g95H5
  | 6 => lookupWord 7 47 4 11 4 3 g95H6
  | 7 => lookupWord 18 599 1 13 6 3 g95H7
  | 8 => lookupWord 8 47 5 12 5 3 g95H8
  | 9 => lookupWord 2 37 0 9 2 3 g95H9
  | _ => fun _ => none
def g95 : Forest := ⟨95,9,fun i => g95Y[i]?.getD (0,0),g95C,g95A,g95L,g95I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95P4_0 : block g95 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g95B4 : block g95 4 0 1=true := g95P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95P5_0 : block g95 5 0 13=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g95B5 : block g95 5 0 13=true := g95P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95P6_0 : block g95 6 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95P6_3 : block g95 6 3 36=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g95B6 : block g95 6 0 39=true := (@block_merge g95 6 0 3 36 g95P6_0 g95P6_3)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95P7_0 : block g95 7 0 10=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95P7_10 : block g95 7 10 8=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g95B7 : block g95 7 0 18=true := (@block_merge g95 7 0 10 8 g95P7_0 g95P7_10)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95P8_0 : block g95 8 0 3=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g95B8 : block g95 8 0 3=true := g95P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95P9_0 : block g95 9 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g95B9 : block g95 9 0 1=true := g95P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95T : checkedTables g95 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g95 0 0 0 = true)
  · exact (rfl : block g95 1 0 0 = true)
  · exact (rfl : block g95 2 0 0 = true)
  · exact (rfl : block g95 3 0 0 = true)
  · exact g95B4
  · exact g95B5
  · exact g95B6
  · exact g95B7
  · exact g95B8
  · exact g95B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95G : graphValid g95 (boundsBefore K63) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low95 : Lower true (varsX 95) (graphGoal 95) 10 := lower_forest (g:=g95) (i:=0) (hints:=4146) (before_sound K63 V63) g95G g95T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K95 := extendKnown K63 10 [(95,[]),(125,[32,81,64,96]),(252,[32,81,64,96,16,113])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V95 : Known true K95 := extend_ok (m:=95) V63 low95 (by decide +kernel)
def g111Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x3fffffc1ffff726c9,0xd02c890003f8001fc07f])),(BitVec.ofNat 152 (word80 [0x280280084044032480,0x100c890a142850a14285]))),((BitVec.ofNat 152 (word80 [0xfc003ffffffe039128,0x1dd9c201fc000fe03f80])),(BitVec.ofNat 152 (word80 [0x300b00500008238028,0x150940060c183060c183]))),((BitVec.ofNat 152 (word80 [0xffffc0001ffffad8ce,0x83211efe00000000007f])),(BitVec.ofNat 152 (word80 [0x404c0560829008984c,0x8121163468d1a3468d1a]))),((BitVec.ofNat 152 (word80 [0xffffffffe0000804f6,0x691ab3000007f0003f80])),(BitVec.ofNat 152 (word80 [0x8110118008e04004c6,0x6810b358b162c58b162c]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x91711,0xa28774000007ffffc000])),(BitVec.ofNat 152 (word80 [0x26026011300881311,0x828204a142850a142850]))),((BitVec.ofNat 152 (word80 [0x4e917,0x7e4005fffff800000000])),(BitVec.ofNat 152 (word80 [0x38038021c01044113,0x6a4000c183060c183060]))),(0x0,0x0),(0x0,0x0)]
def g111C : List ColumnInfo := [(1,0,110,0,7),(2,0,109,0,7),(32,0,79,0,7),(64,0,47,0,7),(0,4,42,65,6),(4,0,107,0,6)]
def g111A : List (List Nat) := [[],[16,50,101],[80,97,50],[96,81]]
def g111D8 (j : Nat) := if j=0 then 0x2c6881bf else 0
def g111L : Nat → Packing
  | 8 => (1,0,3,0,0,0,0,g111D8)
  | _ => emptyPacking
def g111I (_ _ : Nat) : Option (Nat × Nat) := none
def g111 : Forest := ⟨111,8,fun i => g111Y[i]?.getD (0,0),g111C,g111A,g111L,g111I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P8_0 : block g111 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g111B8 : block g111 8 0 1=true := g111P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111T : checkedTables g111 8 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g111 0 0 0 = true)
  · exact (rfl : block g111 1 0 0 = true)
  · exact (rfl : block g111 2 0 0 = true)
  · exact (rfl : block g111 3 0 0 = true)
  · exact (rfl : block g111 4 0 0 = true)
  · exact (rfl : block g111 5 0 0 = true)
  · exact (rfl : block g111 6 0 0 = true)
  · exact (rfl : block g111 7 0 0 = true)
  · exact g111B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111G : graphValid g111 (boundsBefore K95) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low111 : Lower true (varsX 111) (graphGoal 111) 9 := lower_forest (g:=g111) (i:=0) (hints:=4146) (before_sound K95 V95) g111G g111T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K111 := extendKnown K95 9 [(111,[]),(123,[16,50,66,101])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V111 : Known true K111 := extend_ok (m:=111) V95 low111 (by decide +kernel)
def g119Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x3ffe0ffffffff722a,0x900f2a40000fc0fc0fff])),(BitVec.ofNat 152 (word80 [0x28014200400040320a,0x30201041041041041]))),((BitVec.ofNat 152 (word80 [0xfc0000ffe0ffe03942,0x8762f48003f03f000000])),(BitVec.ofNat 152 (word80 [0x301584028204823802,0x8542f0871c71c71c71c7]))),((BitVec.ofNat 152 (word80 [0xffffff0000ffffad94,0xb0d84280fc000003f03f])),(BitVec.ofNat 152 (word80 [0x404600130411000990,0xb058400a28a28a28a28a]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffffff0000804d,0x6956a9bf00000003ffc0])),(BitVec.ofNat 152 (word80 [0x809800240026048044,0x904a994514514514514]))),((BitVec.ofNat 152 (word80 [0x9171,0x18b1dc4000003ffc0000])),(BitVec.ofNat 152 (word80 [0x2e008b808b8088171,0x18b00c78e38e38e38e38]))),((BitVec.ofNat 152 (word80 [0x4e93,0x4f80057fffffc0000000])),(BitVec.ofNat 152 (word80 [0x30010c010c0104401,0x42800460820820820820]))),(0x0,0x0),(0x0,0x0)]
def g119C : List ColumnInfo := [(2,0,117,0,8)]
def g119A : List (List Nat) := [[],[66],[96,81],[96,81,66]]
def g119D8 (j : Nat) := if j=0 then 0x7f else 0
def g119L : Nat → Packing
  | 8 => (1,0,1,0,0,0,0,g119D8)
  | _ => emptyPacking
def g119I (_ _ : Nat) : Option (Nat × Nat) := none
def g119 : Forest := ⟨119,8,fun i => g119Y[i]?.getD (0,0),g119C,g119A,g119L,g119I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P8_0 : block g119 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g119B8 : block g119 8 0 1=true := g119P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119T : checkedTables g119 8 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g119 0 0 0 = true)
  · exact (rfl : block g119 1 0 0 = true)
  · exact (rfl : block g119 2 0 0 = true)
  · exact (rfl : block g119 3 0 0 = true)
  · exact (rfl : block g119 4 0 0 = true)
  · exact (rfl : block g119 5 0 0 = true)
  · exact (rfl : block g119 6 0 0 = true)
  · exact (rfl : block g119 7 0 0 = true)
  · exact g119B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119G : graphValid g119 (boundsBefore K111) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low119 : Lower true (varsX 119) (graphGoal 119) 9 := lower_forest (g:=g119) (i:=0) (hints:=82) (before_sound K111 V111) g119G g119T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K119 := extendKnown K111 9 [(119,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V119 : Known true K119 := extend_ok (m:=119) V111 low119 (by decide +kernel)
def g175Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xc007ffffe0ffff7266,0xf00b2300000fc003f03f])),(BitVec.ofNat 152 (word80 [0x82500a004204403242,0x20032305145145145145]))),((BitVec.ofNat 152 (word80 [0xfff800ffffffe0390a,0x8766708003f000fc0fc0])),(BitVec.ofNat 152 (word80 [0x602c02800082380a,0x844250030c30c30c30c3]))),((BitVec.ofNat 152 (word80 [0xffffff0000ffffad84,0xb85846c0fc000000003f])),(BitVec.ofNat 152 (word80 [0x881302b0429008984,0x985840da69a69a69a69a]))),((BitVec.ofNat 152 (word80 [0xffffffffff0000804d,0x6156adc000003f000fc0])),(BitVec.ofNat 152 (word80 [0x2304408c008e040045,0x61142decb2cb2cb2cb2c]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x9171,0x18b1d83f00003ffff000])),(BitVec.ofNat 152 (word80 [0xc0180300830088130,0x18208010410410410410]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x4e93,0x4f80057fffffc0000000])),(BitVec.ofNat 152 (word80 [0x300600c010c0104401,0x43800420820820820820]))),(0x0,0x0)]
def g175C : List ColumnInfo := [(1,0,174,0,7),(2,0,173,0,7),(4,0,171,0,7),(8,0,167,0,7),(32,0,143,0,7),(128,0,47,0,7),(0,4,42,129,6),(0,8,133,34,6),(1,4,42,128,5),(2,8,133,32,5),(5,0,170,0,5),(9,0,166,0,5),(12,0,163,0,5),(32,8,133,2,5),(40,0,135,0,5),(128,4,42,1,5),(132,0,43,0,5),(3,0,172,0,4),(13,0,162,0,4),(14,0,161,0,4),(33,0,142,0,4),(34,0,133,0,4),(34,8,133,0,4),(42,0,133,0,4),(129,0,42,0,4),(129,4,42,0,4),(130,0,45,0,4),(133,0,42,0,4)]
def g175A : List (List Nat) := [[],[16,50,117]]
def g175D5 := limbs80 #[#[0x55140443cc5515150110,0x443cc5514154110e3965,0x5536154140e396455150,0x50550f1b80551535038e,0xb678523060333dcf62,0x50400]]
def g175D6 := limbs80 #[#[0x3d4a12808870d5454d42,0xe3aa8a9a81ce5515050,0x43f8a8a80884ed74d895,0x10df2caa0221ee551404,0x442fcbaa80886fb65501,0x110fe282a82217edd540,0x4437cb22a0887795454,0x5110d7ac8aa221bed915,0x644427fbb2a8884fd765,0x505209faebb22213fdd5,0x1515037db0aa0a05df73,0x4d8540f5a84b0a81cf55,0xc1545027ebaec2a06bd5,0x7059540bf6e0b2a81eed,0x5c7655027fb8acaa06fb,0xd5450550ddec4a0aa13f,0xedc15454376a1ec4a873,0xaf7155142f5ae2aa285d,0x520d0160027eb8ec0aa7,0x23d0d6320b22908e1e0,0xa2631865814a4f12e461,0x12811fe7c1ca711be6e1,0x8a9f2769c262932468a2,0xc505864319160aaea82,0x6c508171b00584a70419,0x31904641021604645820,0x911098e8821904648804,0x60302105814205041411,0x180820703080070,0x204040160454368e844,0xc107030801b14190c645,0xc216058c58219040028],#[0x1c]]
def g175H6 := limbs80 #[#[0x29002b55000000c10080,0xb39614602d000052]]
def g175D7 := limbs80 #[#[0x354d42bbd8950eb50940,0x94e42eb55142f394d42f,0x910fe54110fe50110f3,0x110bf59110fb90910fb5,0x40bfd8540fe54140bfd9,0xef55140f794d40f754d,0xdf55150bfd9540bf5954,0xfd8154fbd8542bfd8542,0x50520ff59110ff55110b,0x9540ff58540ff54540ff,0xd52ff50d50ff50550ff5,0xffd8154ff58154ff50,0x1dc2f8518810da164148,0x2834ee9bb3165349c925,0xc984ad957ca5532a3544,0x174137c6f05d33766b6c,0xc38c6991650c868d7142,0x1192c164c7860068a314,0x64b109078718d3221732,0xf1a2826472e508a21058,0x172c416361163211b229,0x305045888c508c00c141,0xc14116283144f10c885c,0x86c04a317321192c1170,0x282940e0c09b323148c9,0x4421e347486430e0c099,0x264546a44441e2870710,0x89469063258887103830,0x68c9628223141832a508,0x42888c8654a111a8d08c,0xc1c307087070d1c23054,0x432114446431]]
def g175H7 := limbs80 #[#[0xcc5800060400000210c8,0x9258340029d19046cd06,0xac3144947b0ea8808800,0x1e4e061174126fd9a70,0x4f195a1c28c006130200,0x20212fe6000080a3f350,0xc000000002a100122800,0x20c0000044a00221a1,0x207ca04f71f090000000,0x18c8008c791ae6800000,0x59000416001c2]]
def g175D8 := limbs80 #[#[0xd30fe907f443dc85ed42,0xa5fd42fe997f543fa81f,0xd257240a82a007f553fa,0xd8e11191b558cae4fa1c,0x22324024d8c28446c608,0x4b3459213d2111065922,0x75009628633481092222,0x1cc3492046c70a48e164,0x891340810d8e108420f,0x218223e33451]]
def g175H8 := limbs80 #[#[0x7d8e6389a38b00131811,0x9e0000b2d6b37c660e70,0x9242240319ce696c185c,0x747e02d3a002903c32a7,0x61005bce8730800001f4,0x9064f45a04e24837c,0x9200004736020c000e30,0x1080000010fe89,0x668c0006140000061e00,0x59592e00000111b281,0x72c00281194b40]]
def g175D9 (j : Nat) := if j=0 then 0xa4188201bf else 0
def g175H9 := limbs80 #[#[0x10250002d001a42,0x20000000000000000000,0xbec00410000000718002,0x638000000005a,0x66648000000b4,0x640000000000178,0x7a80000000000000,0xb05cf0a0000000]]
def g175L : Nat → Packing
  | 5 => (7,4,5,0,0,6,0,g175D5)
  | 6 => (38,3,5,0,0,10,0,g175D6)
  | 7 => (34,2,5,0,0,11,0,g175D7)
  | 8 => (11,1,5,0,0,9,0,g175D8)
  | 9 => (1,0,5,0,0,0,0,g175D9)
  | _ => emptyPacking
def g175I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupWord 2 17 4 8 3 1 g175H6
  | 7 => lookupWord 12 71 6 11 6 1 g175H7
  | 8 => lookupWord 13 73 5 11 6 1 g175H8
  | 9 => lookupWord 4 71 1 9 4 1 g175H9
  | _ => fun _ => none
def g175 : Forest := ⟨175,9,fun i => g175Y[i]?.getD (0,0),g175C,g175A,g175L,g175I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P5_0 : block g175 5 0 7=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g175B5 : block g175 5 0 7=true := g175P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P6_0 : block g175 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P6_1 : block g175 6 1 4=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P6_5 : block g175 6 5 33=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g175B6 : block g175 6 0 38=true := (@block_merge g175 6 0 1 37 g175P6_0 (@block_merge g175 6 1 4 33 g175P6_1 g175P6_5))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P7_0 : block g175 7 0 6=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P7_6 : block g175 7 6 17=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P7_23 : block g175 7 23 11=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g175B7 : block g175 7 0 34=true := (@block_merge g175 7 0 6 28 g175P7_0 (@block_merge g175 7 6 17 11 g175P7_6 g175P7_23))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P8_0 : block g175 8 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P8_2 : block g175 8 2 9=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g175B8 : block g175 8 0 11=true := (@block_merge g175 8 0 2 9 g175P8_0 g175P8_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P9_0 : block g175 9 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g175B9 : block g175 9 0 1=true := g175P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175T : checkedTables g175 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g175 0 0 0 = true)
  · exact (rfl : block g175 1 0 0 = true)
  · exact (rfl : block g175 2 0 0 = true)
  · exact (rfl : block g175 3 0 0 = true)
  · exact (rfl : block g175 4 0 0 = true)
  · exact g175B5
  · exact g175B6
  · exact g175B7
  · exact g175B8
  · exact g175B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175G : graphValid g175 (boundsBefore K119) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low175 : Lower true (varsX 175) (graphGoal 175) 10 := lower_forest (g:=g175) (i:=0) (hints:=4146) (before_sound K119 V119) g175G g175T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K175 := extendKnown K119 10 [(175,[]),(187,[16,50,66,117]),(238,[96,81,64]),(250,[80,97,50,66,32,114,33])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V175 : Known true K175 := extend_ok (m:=175) V119 low175 (by decide +kernel)
def g183Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xe007ff87ffffff98c2,0x903af000000fc0fc0fff])),(BitVec.ofNat 152 (word80 [0x4050051004001018c2,0x80006041041041041041]))),((BitVec.ofNat 152 (word80 [0xfff80007fe1ff83b0f,0x3485500003f03f000000])),(BitVec.ofNat 152 (word80 [0x806056202841213a0f,0x140551c71c71c71c71c7]))),((BitVec.ofNat 152 (word80 [0xfffffff8001fffd03d,0x79312000fc000003f03f])),(BitVec.ofNat 152 (word80 [0x48118013084400015,0x7931028a28a28a28a28a]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffffffe000462a,0x8b87903f00000003ffc0])),(BitVec.ofNat 152 (word80 [0x90260024009824628,0x2869514514514514514]))),((BitVec.ofNat 152 (word80 [0x4984,0x67ec8fc000003ffc0000])),(BitVec.ofNat 152 (word80 [0xe038043810e044100,0x63e88618618618618618]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x2651,0x42404fffffffc0000000])),(BitVec.ofNat 152 (word80 [0x100400040010000000,0x820820820820820]))),(0x0,0x0)]
def g183C : List ColumnInfo := [(1,0,182,0,8),(2,0,181,0,8),(32,0,151,0,8),(4,0,179,0,7),(16,0,167,0,7),(128,0,55,0,7),(20,0,163,0,5),(132,0,51,0,4),(144,0,39,0,4)]
def g183A : List (List Nat) := [[],[66]]
def g183D6 := limbs80 #[#[0xe5c5243e0374d5354932,0x5]]
def g183D7 := limbs80 #[#[0xf54d52bf59532fb54932,0x42a00ff58d52bfd8d52d,0xc70187cb1570186ae8a5,0x481c5cb15308c82071b2,0x81c60d4c72c071]]
def g183H7 (j : Nat) := if j=0 then 0x7 else 0
def g183D8 := limbs80 #[#[0xa3946061a403faa5fd32,0x1e851ca301c]]
def g183H8 := limbs80 #[#[0x30000a8b400d100,0x82000000500000]]
def g183D9 (j : Nat) := if j=0 then 0x5432101bf else 0
def g183H9 (j : Nat) := if j=0 then 0x3500000000070002f else 0
def g183L : Nat → Packing
  | 6 => (1,3,4,0,0,0,0,g183D6)
  | 7 => (5,2,4,0,0,8,0,g183D7)
  | 8 => (2,1,4,0,0,6,0,g183D8)
  | 9 => (1,0,4,0,0,0,0,g183D9)
  | _ => emptyPacking
def g183I : Nat → Nat → Option (Nat × Nat)
  | 7 => lookupWord 1 2 0 4 0 0 g183H7
  | 8 => lookupWord 1 17 0 8 3 1 g183H8
  | 9 => lookupWord 1 11 0 6 1 1 g183H9
  | _ => fun _ => none
def g183 : Forest := ⟨183,9,fun i => g183Y[i]?.getD (0,0),g183C,g183A,g183L,g183I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P6_0 : block g183 6 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g183B6 : block g183 6 0 1=true := g183P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P7_0 : block g183 7 0 4=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P7_4 : block g183 7 4 1=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g183B7 : block g183 7 0 5=true := (@block_merge g183 7 0 4 1 g183P7_0 g183P7_4)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P8_0 : block g183 8 0 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g183B8 : block g183 8 0 2=true := g183P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P9_0 : block g183 9 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g183B9 : block g183 9 0 1=true := g183P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183T : checkedTables g183 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g183 0 0 0 = true)
  · exact (rfl : block g183 1 0 0 = true)
  · exact (rfl : block g183 2 0 0 = true)
  · exact (rfl : block g183 3 0 0 = true)
  · exact (rfl : block g183 4 0 0 = true)
  · exact (rfl : block g183 5 0 0 = true)
  · exact g183B6
  · exact g183B7
  · exact g183B8
  · exact g183B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183G : graphValid g183 (boundsBefore K175) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low183 : Lower true (varsX 183) (graphGoal 183) 10 := lower_forest (g:=g183) (i:=0) (hints:=82) (before_sound K175 V175) g183G g183T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K183 := extendKnown K175 10 [(183,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V183 : Known true K183 := extend_ok (m:=183) V175 low183 (by decide +kernel)
def g189Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x3fffffc1fffff62ae,0xb00d1a00000fc0fc0fff])),(BitVec.ofNat 152 (word80 [0x48010048400040220a,0x30010201041041041041]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfc007fffe0ffff2d40,0x86caf28003f00003f03f])),(BitVec.ofNat 152 (word80 [0x104a08900210800500,0x84cad00a28a28a28a28a]))),((BitVec.ofNat 152 (word80 [0xffff800000ffe0bd86,0xb97040c000003f000000])),(BitVec.ofNat 152 (word80 [0x620c42e08485022c86,0xb97040e79e79e79e79e7]))),((BitVec.ofNat 152 (word80 [0xffffffffff0000804d,0x6156a9c0fc000003ffc0])),(BitVec.ofNat 152 (word80 [0x809013000026048045,0x1142994514514514514]))),((BitVec.ofNat 152 (word80 [0x9171,0x18b1dc3f00003ffc0000])),(BitVec.ofNat 152 (word80 [0xe01c010838089161,0x809c18618618618618]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x4e93,0x4f80057fffffc0000000])),(BitVec.ofNat 152 (word80 [0x300600210c0104890,0x4a000060820820820820]))),(0x0,0x0)]
def g189C : List ColumnInfo := [(0,8,149,32,8),(8,0,181,0,8),(1,0,188,0,7),(4,0,185,0,7),(16,0,173,0,7),(32,8,149,0,7),(128,0,61,0,7),(20,0,169,0,5),(5,0,184,0,4),(17,0,172,0,4),(132,0,57,0,4),(144,0,45,0,4)]
def g189A : List (List Nat) := [[],[66],[112],[112,66]]
def g189D5 := limbs80 #[#[0x4c530443b4595314c110,0x442f4615314c110ed365,0x5d5514c110f515354530,0x54110f51534c5504435c,0xe736354550442dc61531,0x5d9534435cdcd5154110,0xc03351cf71595108f781,0x80d49d221344c80d141,0x408402000000]]
def g189D6 := limbs80 #[#[0x3b8a8aa0887d1314c110,0xfe2a29822137dcd6544,0x437db2a60886f9654c11,0x10fe6e2a8221fc4c5504,0x4437cb1aa08877953541,0x510bf6e6a8221bed8d50,0x14437ab2a62887d5534c,0x4510beaea98a21bdd953,0x634427ebb2a6886f7635,0x595109faebb1a213fdd5,0x565442efb9aca885f771,0x359510db8e6b2a21bddc,0xcf654427fb9aca886df7,0x73585509fcec98aa13f5,0xe4b110027eb9ec2a85df,0xd64a54c22cfc7839194b,0xc822706803cdccd9662f,0xcadeabf59a9d1a813396,0x1710c8fac217882ea1c4,0x811008204000202071e0,0x204202101100e306b021,0x100802016c0f0040ac08,0xb8f00e98100180004040,0x18]]
def g189H6 := limbs80 #[#[0x2a0700000e0000b2000a,0x141000005,0x23600000b9800d9c000,0x44000000000000510000,0x6400419890000030f600,0x1c50000000114b41827]]
def g189D7 := limbs80 #[#[0xd4c510fe54110fe4c110,0xd8d10bf58d10fd54510f,0x8550bfd9510bf59510bf,0x510ff58d10ff54d10bfd,0x50ff58550ff4c550ff59,0x360a81f85a0c000ffd85,0x799bc679865d14a4b0fc,0x58d61892310b55231e16,0xd56886231d621c52310b,0x481492221b11f51ca203,0x810a2235848b51d4c76d,0x2c8093c748a6d46116d4,0x6088718a2145842481c3,0x885288522c704c71938,0x193c7]]
def g189H7 := limbs80 #[#[0xc0000060271040430860,0x386dc7813a0fc330fd1,0x4980000000092b230018,0xc3ba5084746000845,0x9160004b80000005462,0x1a9982b02000e100071,0x38c00000181ecb31a0,0xb06049000140003e6000,0x589c925e938ce4f5df22,0x430000000000045ba6c7,0xeac00b]]
def g189D8 := limbs80 #[#[0x479aa407f4c7faa1fd10,0x38d1a4cc2a8d145a8315,0x3b4655]]
def g189H8 := limbs80 #[#[0x149,0x0,0x529de0000000,0x84200000000000000000,0x57400204006180033,0x1240024023,0xc8800000000000000,0x2c7a8400e2c0000,0x38584400000000000000,0x183f6,0xd58001274d04800b2,0xf10000000,0xc13b200]]
def g189D9 (j : Nat) := if j=0 then 0x1643251bf else 0
def g189H9 := limbs80 #[#[0xe2002400000070,0xe100fc00002800]]
def g189L : Nat → Packing
  | 5 => (11,4,4,0,0,7,0,g189D5)
  | 6 => (30,3,4,0,0,9,0,g189D6)
  | 7 => (15,2,4,0,0,10,0,g189D7)
  | 8 => (3,1,4,0,0,7,0,g189D8)
  | 9 => (1,0,4,0,0,0,0,g189D9)
  | _ => emptyPacking
def g189I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupWord 4 53 1 10 4 2 g189H6
  | 7 => lookupWord 11 71 5 11 5 2 g189H7
  | 8 => lookupWord 6 97 3 10 4 2 g189H8
  | 9 => lookupWord 1 17 0 8 2 2 g189H9
  | _ => fun _ => none
def g189 : Forest := ⟨189,9,fun i => g189Y[i]?.getD (0,0),g189C,g189A,g189L,g189I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g189P5_0 : block g189 5 0 11=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g189B5 : block g189 5 0 11=true := g189P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g189P6_0 : block g189 6 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g189P6_3 : block g189 6 3 27=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g189B6 : block g189 6 0 30=true := (@block_merge g189 6 0 3 27 g189P6_0 g189P6_3)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g189P7_0 : block g189 7 0 9=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g189P7_9 : block g189 7 9 6=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g189B7 : block g189 7 0 15=true := (@block_merge g189 7 0 9 6 g189P7_0 g189P7_9)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g189P8_0 : block g189 8 0 3=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g189B8 : block g189 8 0 3=true := g189P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g189P9_0 : block g189 9 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g189B9 : block g189 9 0 1=true := g189P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g189T : checkedTables g189 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g189 0 0 0 = true)
  · exact (rfl : block g189 1 0 0 = true)
  · exact (rfl : block g189 2 0 0 = true)
  · exact (rfl : block g189 3 0 0 = true)
  · exact (rfl : block g189 4 0 0 = true)
  · exact g189B5
  · exact g189B6
  · exact g189B7
  · exact g189B8
  · exact g189B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g189G : graphValid g189 (boundsBefore K183) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low189 : Lower true (varsX 189) (graphGoal 189) 10 := lower_forest (g:=g189) (i:=0) (hints:=20482) (before_sound K183 V183) g189G g189T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K189 := extendKnown K183 10 [(189,[]),(207,[96,65,32,33,81]),(219,[96,33,16,81]),(222,[96,16,81]),(237,[100]),(249,[66,98])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V189 : Known true K189 := extend_ok (m:=189) V183 low189 (by decide +kernel)
def g190Y : Array (Bits × Bits) := #[(0x0,0x0),((BitVec.ofNat 152 (word80 [0x3fffffc1ffff64acc,0x4aee8000007f01fc07f])),(BitVec.ofNat 152 (word80 [0x280280084044060884,0xce80a142850a14285]))),((BitVec.ofNat 152 (word80 [0xfc003ffffffe029c28,0x13d9d30003f800003f80])),(BitVec.ofNat 152 (word80 [0x304b04500208229c28,0x3c940264c993264c993]))),((BitVec.ofNat 152 (word80 [0xffffc0001ffffbf0cb,0xa1210b0000000fe0007f])),(BitVec.ofNat 152 (word80 [0x420c2160909009c04b,0x212103952a54a952a54a]))),((BitVec.ofNat 152 (word80 [0xffffffffe0000824f7,0x491ab201fc0000003f80])),(BitVec.ofNat 152 (word80 [0x8090098004e04820d6,0x4012b258b162c58b162c]))),((BitVec.ofNat 152 (word80 [0x93710,0xa28774fe00000fffc000])),(BitVec.ofNat 152 (word80 [0xe00e010700803710,0x82821060c183060c1830]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x4c917,0x7e4005fffffff0000000])),(BitVec.ofNat 152 (word80 [0x30030021801004001,0x3c000581020408102040]))),(0x0,0x0)]
def g190C : List ColumnInfo := [(8,0,182,0,8),(2,0,188,0,7),(4,0,186,0,7),(16,0,174,0,7),(32,0,158,0,7),(0,4,42,144,6),(0,8,148,34,6),(0,16,42,132,6),(128,0,62,0,6),(2,8,148,32,5),(4,16,42,128,5),(20,0,170,0,5),(32,8,148,2,5),(128,4,42,16,5),(128,16,42,4,5),(34,0,148,0,4),(34,8,148,0,4),(132,0,42,0,4),(132,16,42,0,4)]
def g190A : List (List Nat) := [[],[66],[81],[81,66]]
def g190D5 := limbs80 #[#[0xd8b5150333dcf6254540,0x1832edd370595408ed87,0x1004003]]
def g190D6 := limbs80 #[#[0x276baec4a07395454140,0xf76e8a8281ee5515050,0x377b12a2a06ef624c54,0x40bf2e1a8a8177dcd515,0x5027ebb6a2a06ef62d45,0x150bf6e0aa2a1bedc165,0xb0027fba2c1a8f7b7055,0xc632c1448c3f1c0c4441,0xf142207803c687401e4d,0x68811004238040306071,0x81a882040707002a30,0x201100780402060]]
def g190H6 (j : Nat) := if j=0 then 0xa011700 else 0
def g190D7 := limbs80 #[#[0xb54b50db54950bbd8940,0x58b51b7d8d51bb58b50d,0x9540fe54140bfd9110bb,0x150df55150fb54950bf5,0x51bf59350bfd9150dfd5,0xff54540ff4c540bf583,0xff59150ff55150ffd454,0x881198520a400ffd9150,0x1d066570555253f0d32a,0x70abdadba927b94a1b80,0xc63b10d202e3c5103411,0x843e01a2c11a3031a402,0x3c10468b2b1c210245c9,0xc160203478b80410143e,0x1b812411470d201870a0,0x1101878e13070241a38e,0x10840e386900f0070a0c,0x8a8a0c01614542131cac,0x2a2830100f1d1c180442,0x1040240402c02080624]]
def g190H7 := limbs80 #[#[0x3a02000000a800304c23,0x64d0e00001b,0x6d0901c57a6300f678a0,0x10dcc1146165485a900]]
def g190D8 := limbs80 #[#[0xf50fea87f503fa21ed52,0x685400ffa8ff547fa63f,0x2238d4069c439c8c0481,0x389020408a8c180d1e30,0x92388e04d80720714182,0xa40a180b34610e060345,0x12a38022079038458121,0x92]]
def g190H8 := limbs80 #[#[0x21fe0448012b410020,0xec40034b000002c18,0x550684193001c31ca385,0x3ba3800900a24003b028,0x7c9a05a100018bb146,0x72200306e0680fd38]]
def g190D9 (j : Nat) := if j=0 then 0x41882017f else 0
def g190H9 := limbs80 #[#[0xc000000001cc00000020,0x8000000278008a00003c,0x8c016200001dc0034,0x67000000000000000000,0xe2005c8000000ca00000,0x2100001880000581]]
def g190L : Nat → Packing
  | 5 => (3,4,5,0,0,4,0,g190D5)
  | 6 => (14,3,5,0,0,9,0,g190D6)
  | 7 => (21,2,5,0,0,10,0,g190D7)
  | 8 => (8,1,5,0,0,9,0,g190D8)
  | 9 => (1,0,5,0,0,0,0,g190D9)
  | _ => emptyPacking
def g190I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupWord 1 5 0 6 2 0 g190H6
  | 7 => lookupWord 5 29 5 10 4 2 g190H7
  | 8 => lookupWord 7 41 4 11 5 2 g190H8
  | 9 => lookupWord 3 59 2 9 3 2 g190H9
  | _ => fun _ => none
def g190 : Forest := ⟨190,9,fun i => g190Y[i]?.getD (0,0),g190C,g190A,g190L,g190I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g190P5_0 : block g190 5 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g190B5 : block g190 5 0 3=true := g190P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g190P6_0 : block g190 6 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g190P6_2 : block g190 6 2 12=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g190B6 : block g190 6 0 14=true := (@block_merge g190 6 0 2 12 g190P6_0 g190P6_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g190P7_0 : block g190 7 0 6=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g190P7_6 : block g190 7 6 9=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g190P7_15 : block g190 7 15 6=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g190B7 : block g190 7 0 21=true := (@block_merge g190 7 0 6 15 g190P7_0 (@block_merge g190 7 6 9 6 g190P7_6 g190P7_15))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g190P8_0 : block g190 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g190P8_1 : block g190 8 1 7=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g190B8 : block g190 8 0 8=true := (@block_merge g190 8 0 1 7 g190P8_0 g190P8_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g190P9_0 : block g190 9 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g190B9 : block g190 9 0 1=true := g190P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g190T : checkedTables g190 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g190 0 0 0 = true)
  · exact (rfl : block g190 1 0 0 = true)
  · exact (rfl : block g190 2 0 0 = true)
  · exact (rfl : block g190 3 0 0 = true)
  · exact (rfl : block g190 4 0 0 = true)
  · exact g190B5
  · exact g190B6
  · exact g190B7
  · exact g190B8
  · exact g190B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g190G : graphValid g190 (boundsBefore K189) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low190 : Lower true (varsX 190) (graphGoal 190) 10 := lower_forest (g:=g190) (i:=0) (hints:=269620272) (before_sound K189 V189) g190G g190T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K190 := extendKnown K189 10 [(190,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V190 : Known true K190 := extend_ok (m:=190) V189 low190 (by decide +kernel)
def g215Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xf87ffe01ff8fffffe4,0x13c7300000f8000f83ff])),(BitVec.ofNat 152 (word80 [0x110014140520200420,0x11c13084210842108421]))),((BitVec.ofNat 152 (word80 [0xff87fffe000ff1fe09,0x4badd0001f0001f00000])),(BitVec.ofNat 152 (word80 [0xa01158185641444889,0x4badd39ce739ce739ce7]))),((BitVec.ofNat 152 (word80 [0x7fffffff001ffc7,0xaa986003e0003e007c1f])),(BitVec.ofNat 152 (word80 [0xc22060201801881007,0x82184108421084210842]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x7fffffffffe0012,0x6c4f807c0007c0007fe0])),(BitVec.ofNat 152 (word80 [0x44180406002006110,0x6c068210842108421084]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfff800000000000029,0x84009f800007ffff8000])),(BitVec.ofNat 152 (word80 [0x200808004008000,0x421084210842108]))),((BitVec.ofNat 152 (word80 [0x10,0x51304ffffff800000000])),(BitVec.ofNat 152 (word80 [0x401010008010000,0x842108421084210]))),(0x0,0x0)]
def g215C : List ColumnInfo := [(2,0,213,0,10)]
def g215A : List (List Nat) := [[],[118],[66],[66,118],[32],[32,118],[32,64],[32,64,118],[64,32],[64,32,118],[64],[64,118]]
def g215D10 (j : Nat) := if j=0 then 0x7f else 0
def g215L : Nat → Packing
  | 10 => (1,0,1,0,0,0,0,g215D10)
  | _ => emptyPacking
def g215I (_ _ : Nat) : Option (Nat × Nat) := none
def g215 : Forest := ⟨215,10,fun i => g215Y[i]?.getD (0,0),g215C,g215A,g215L,g215I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g215P10_0 : block g215 10 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g215B10 : block g215 10 0 1=true := g215P10_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g215T : checkedTables g215 10 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g215 0 0 0 = true)
  · exact (rfl : block g215 1 0 0 = true)
  · exact (rfl : block g215 2 0 0 = true)
  · exact (rfl : block g215 3 0 0 = true)
  · exact (rfl : block g215 4 0 0 = true)
  · exact (rfl : block g215 5 0 0 = true)
  · exact (rfl : block g215 6 0 0 = true)
  · exact (rfl : block g215 7 0 0 = true)
  · exact (rfl : block g215 8 0 0 = true)
  · exact (rfl : block g215 9 0 0 = true)
  · exact g215B10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g215G : graphValid g215 (boundsBefore K190) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low215 : Lower true (varsX 215) (graphGoal 215) 11 := lower_forest (g:=g215) (i:=0) (hints:=98) (before_sound K190 V190) g215G g215T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K215 := extendKnown K190 11 [(215,[]),(245,[32,81,64,49,96])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V215 : Known true K215 := extend_ok (m:=215) V190 low215 (by decide +kernel)
def g231Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfffc01ffffe1fffffa,0x8241b1000007c00f83ff])),(BitVec.ofNat 152 (word80 [0x28140500440020da,0x2011004210842108421]))),((BitVec.ofNat 152 (word80 [0x1ffffe007ffe1ff05d,0x2ccb088000f801f07c00])),(BitVec.ofNat 152 (word80 [0x40b018160280404259,0xc4b080c6318c6318c63]))),((BitVec.ofNat 152 (word80 [0x1fffffff80001fff20,0xf4695e001f003e00001f])),(BitVec.ofNat 152 (word80 [0x82c020180b08828020,0xe4684a18c6318c6318c6]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x1fffffffffffe00010,0xab846f83e00000007fe0])),(BitVec.ofNat 152 (word80 [0xb0140a02c000b0400,0xa18467b18c6318c6318c]))),((BitVec.ofNat 152 (word80 [0xe0000000000000000e,0x11ba877c00003fff8000])),(BitVec.ofNat 152 (word80 [0xc0180c030110c0804,0x11908521084210842108]))),((BitVec.ofNat 152 (word80 [0xc1,0x4514407fffffc0000000])),(BitVec.ofNat 152 (word80 [0x100201004000100000,0x42108421084210]))),(0x0,0x0)]
def g231C : List ColumnInfo := [(2,0,229,0,8),(32,0,199,0,8),(1,0,230,0,7),(34,0,197,0,7),(64,0,167,0,7),(4,0,227,0,6),(128,0,103,0,6),(3,0,228,0,5),(5,0,226,0,5),(6,0,225,0,5),(33,0,198,0,5),(65,0,166,0,5),(66,0,165,0,5),(68,0,163,0,5),(96,0,135,0,5),(130,0,101,0,5),(160,0,71,0,5),(35,0,196,0,4),(69,0,162,0,4),(98,0,133,0,4),(129,0,102,0,4),(192,0,39,0,4)]
def g231A : List (List Nat) := [[],[96,81]]
def g231D4 := limbs80 #[#[0xa0221393985954350110,0x7550d40442b232f32a86,0x89caac8a1aa088760e49,0x822171194a154354110b,0x750d50442b2728c3a86a,0x81c6564cb0c05646528,0x5282000014a094a]]
def g231D5 := limbs80 #[#[0x50d50443645d54350110,0x442f8e0965c8110f1154,0x60a65c8110bd38359720,0x501109f18799720442f8,0xf926550d40443e459543,0x55140443cc5955450110,0x442f4e0d6550110f3265,0x6126550110bb38459540,0x501109f18799540442ec,0xf61625495044378e0975,0x50d50442dce156254110,0x443e45914354110f9154,0x6154354110f917450d50,0x54110f528550d50443d4,0xdd28750d504437461d43,0x59150443cc5915454110,0x442f8e097454110b7385,0xe0d76549109f3805d952,0x549109b7845d95244275,0x9d7835db524427c60376,0x5c143443745d57050d10,0x44275e1d6550d10bd385,0x6126550d10bd18099543,0x55110e356559154442e5,0x9f3805d954442dc60265,0x5d95444279e097655110,0x4427c60376551109d783,0x61373595109d7835db54,0x782d1388436150780275,0xc5328a3d9d4de6931950,0xcca5914873d9bcc65ba,0x9bd5d2dd5facd4e9b47a],#[0x1b9d9eb74fa1cde571f8,0x10b8100000000240f3b9,0x822504000000480a1c48,0x40c43858204013408212,0x295001003043840b440,0x2000000400000001302,0x94100000000000005]]
def g231H5 := limbs80 #[#[0x28000000002d0cd,0x398000000000000,0x0,0x374000038,0x800036c00,0x1c4b00000019400]]
def g231D6 := limbs80 #[#[0x3f0a9640887914350110,0xf62a8a02217c5d72044,0x43b8a92a0885f1755011,0x10fa286a8221dcd49504,0x443b9aa2a08877154541,0x910be6e0a92217cdd150,0x4443e8b8286885f170d4,0x9510baee6b2a217c5c35,0x50503b4a92a0905f1709,0xc81109dee4b2a81ce551,0x540443f932e40887f165,0x254110fe4caa0221fc59,0xc950443f8b12a0887f15,0x6454110fe2a8a8221fc5,0xdc152443f8ba2a0887f1,0x57654910fcac4a9221fc,0xd5db52442fbbb2a4885f,0xf77558910deacab12217,0xf599543443eab2a86885,0x7f17055110faaeca1a21,0x1dd59554443dab22a888,0x85f57655110eeccaaa22,0x21dd59754442fbbb2a88,0x886f56559110beaedaa2,0xa217ddc965442fbbaac8,0xa885f77459510faee6b2,0x82417d5d265442fab94c,0xca907eb7054920fd2a4a,0xb2a81ee551505037db82,0x2a4a85fb7054950ddee4,0x260017bdc964543bdb8,0xe2303e86a0ae1101a826],#[0x80888fe1ce350628b213,0xca9822ee590ac9462664,0x9ea3b6730e09ba356680,0x246e8b10ea1241e810fa,0x1ea1140a764d697126a4,0xb3160ab6556a914ca925,0x182afe5eebc174ae25b6,0xb44432e8712131a626c3,0xf8448307e12d0c501f84,0x501f844841400e112101,0x211861c48307e1261210,0x12101f84984841407e11,0x1001210038448307e114,0x1210b8291e0c48526e,0x507e114123f0308326e1,0x6e1e01213801b844842,0x1c9420725610f1313082,0x625081c9020f07612410,0x60e0850208041c982432,0x83254208502c2030c072,0x830f21080242108249a0,0x24093cb8209020b09849,0x982142d0b0c4e0c44347,0xf04025210800f240830,0xf02083008224043c842,0x2040810f02210e3c842,0x414106042010504181,0x1810]]
def g231H6 := limbs80 #[#[0xa2000a200000010a5512,0x183800000000000002,0xc0fc280000000000000,0x5e422a96262580000000,0x8b800000000000000017,0x290001580,0xd580000029c00,0xe27ccc0003460000000,0xe280000000000000353f,0xab00000000000000001,0x10c00000147d3c00,0x316000308000000000,0xc480000071a001518000,0xa000000007420000032c,0x29dd51e3dca8000a,0x40f9400008229000d4a0,0x70c00000386800000000,0x739e480032600055000,0x1044000000040008480,0x5ce000e6dcc8000,0x2d5000000]]
def g231D7 := limbs80 #[#[0xc54110fc50110fcc8110,0x58452be58052f550d10f,0x4910fd54910dbd4a52bd,0x110fd55110fd58910fdd,0x10fd59510fd59110fdd5,0xfb54920fe54120fd995,0xbf59720fb54b20bf5952,0xf54950bf59540fe54140,0x55150bfd8950dfd4950d,0x4b50bfd9150dfd5150df,0x152bf59350bf58b50df5,0x50bf58352bf59652bfd8,0xff55150ff58950ff549,0xffd8152ff58152ff5915,0xc330550880be0d80d800,0x50f21bb3245a4a01171d,0x882ee598a8d40a5f47a8,0x41a7f0f59d33846c4ce5,0xca1139a6249b90117a1e,0x24187c2b43adb5669bd1,0x747242c0281c961143e1,0x218688130061a2044301,0xc00e9b092170061a204c,0x25307c24850f030a6242,0x78185312160074d8490a,0x520fc21c618983e12428,0x2984908952610e985809,0x294c1849098036124260,0x2130e08434429830c21a,0x490a54a61c0485298309,0x28484c18431210a06c18,0x31210a940d870121b0e0],#[0x1b092130e028484c380,0x830d8701210361c0484c,0xc04840d8700d102e1c04,0x503282020c1611410361,0x1065040454a08162422a,0xc15]]
def g231H7 := limbs80 #[#[0x955a9fd98001000d44a3,0x4003f300032200000000,0x4280033026,0x49c0000,0x1c6d4eabd000608,0xbfd000042000d1224000,0x880480000035f6540045,0x69400021b,0x0,0x1810000000000000000,0xa40002f8000000000000,0x3,0xd2761400000,0x2a199700,0xf9a00000000b680,0x0,0x34180012380000000000,0x5b7a0d650170a,0x39e000000000002190,0x8ca0005c000a58,0xa500000000000000,0xce000000000000000000,0x21d000000002189,0x2659800000000000079f,0xd5,0x72000000000000,0x6bbb4000000000000a20,0x7c885600000,0x183e9b10e000000cc00,0x2858000,0x127800000000,0xa8000000000000000000],#[0x3c3800a340015,0x2444980000031a001018,0x2ad00000000000]]
def g231D8 := limbs80 #[#[0xd50fea07fc83fa41f510,0xa5fe52fea97f14bfea1f,0x4d257210cc4212003fe,0x8214840070a1485a2482,0x861a18121060a180d146,0x81c28214861540868214,0x2051a181210408636084,0x218121841a180d]]
def g231H8 := limbs80 #[#[0xec71400008c20411a4,0x9882a080029b7b481410,0xac0000000001657c0d39,0xf512ba9d000999c54224,0xc002a190d43800189001,0xa5950940000000014032,0x938a1b1c000000000014,0xc4e0036e6c8838230006,0xd149310a528aa36493a4,0xc039772ce1d7380093,0x5300083eb8400388c460,0xf0600028c84b30512,0x58f402c4408]]
def g231D9 (j : Nat) := if j=0 then 0x2082013f else 0
def g231H9 := limbs80 #[#[0xc0000004a001f5280038,0x14153e4948000068,0x580000000000000000,0x22200007d10dc2,0x0,0x24a0000000000014800]]
def g231L : Nat → Packing
  | 4 => (7,5,5,0,0,6,0,g231D4)
  | 5 => (45,4,5,0,0,9,0,g231D5)
  | 6 => (63,3,5,0,0,11,0,g231D6)
  | 7 => (40,2,5,0,0,11,0,g231D7)
  | 8 => (10,1,5,0,0,9,0,g231D8)
  | 9 => (1,0,5,0,0,0,0,g231D9)
  | _ => emptyPacking
def g231I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 2 59 1 8 3 1 g231H5
  | 6 => lookupWord 14 149 2 11 6 1 g231H6
  | 7 => lookupWord 18 271 2 11 6 1 g231H7
  | 8 => lookupWord 15 83 6 11 6 1 g231H8
  | 9 => lookupWord 3 59 2 9 4 1 g231H9
  | _ => fun _ => none
def g231 : Forest := ⟨231,9,fun i => g231Y[i]?.getD (0,0),g231C,g231A,g231L,g231I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231P4_0 : block g231 4 0 7=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g231B4 : block g231 4 0 7=true := g231P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231P5_0 : block g231 5 0 2=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231P5_2 : block g231 5 2 43=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g231B5 : block g231 5 0 45=true := (@block_merge g231 5 0 2 43 g231P5_0 g231P5_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231P6_0 : block g231 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231P6_1 : block g231 6 1 19=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231P6_20 : block g231 6 20 43=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g231B6 : block g231 6 0 63=true := (@block_merge g231 6 0 1 62 g231P6_0 (@block_merge g231 6 1 19 43 g231P6_1 g231P6_20))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231P7_0 : block g231 7 0 7=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231P7_7 : block g231 7 7 27=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231P7_34 : block g231 7 34 6=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g231B7 : block g231 7 0 40=true := (@block_merge g231 7 0 7 33 g231P7_0 (@block_merge g231 7 7 27 6 g231P7_7 g231P7_34))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231P8_0 : block g231 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231P8_1 : block g231 8 1 9=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g231B8 : block g231 8 0 10=true := (@block_merge g231 8 0 1 9 g231P8_0 g231P8_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231P9_0 : block g231 9 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g231B9 : block g231 9 0 1=true := g231P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231T : checkedTables g231 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g231 0 0 0 = true)
  · exact (rfl : block g231 1 0 0 = true)
  · exact (rfl : block g231 2 0 0 = true)
  · exact (rfl : block g231 3 0 0 = true)
  · exact g231B4
  · exact g231B5
  · exact g231B6
  · exact g231B7
  · exact g231B8
  · exact g231B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231G : graphValid g231 (boundsBefore K215) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low231 : Lower true (varsX 231) (graphGoal 231) 10 := lower_forest (g:=g231) (i:=0) (hints:=82) (before_sound K215 V215) g231G g231T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K231 := extendKnown K215 10 [(231,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V231 : Known true K231 := extend_ok (m:=231) V215 low231 (by decide +kernel)
def g235Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x3ff83ff83fff82cb,0xc960a8500007c1f003e0])),(BitVec.ofNat 152 (word80 [0xa8050809080010ac1,0x496000506318c6318c63]))),((BitVec.ofNat 152 (word80 [0xffc0003fffc1fffdd4,0x614114ac00f83e007c1f])),(BitVec.ofNat 152 (word80 [0x300610020040201c0,0x60410004210842108421]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffc00001fffc97,0x853647440000000f801f])),(BitVec.ofNat 152 (word80 [0x4c248024c109240017,0x85260742d6b5ad6b5ad6]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffffffffffe000021,0x2e5c7a201f00000fffe0])),(BitVec.ofNat 152 (word80 [0x900900090000481020,0x187821084210842108]))),((BitVec.ofNat 152 (word80 [0x44,0x90bf89b3e0003ff00000])),(BitVec.ofNat 152 (word80 [0xe00e020e0210702004,0x809e88a18c6318c6318c]))),((BitVec.ofNat 152 (word80 [0x33a,0x528a034bffffc0000000])),(BitVec.ofNat 152 (word80 [0x300430042180401a,0x1200030a108421084210]))),(0x0,0x0)]
def g235C : List ColumnInfo := [(1,0,234,0,7),(2,0,233,0,7),(32,0,203,0,7),(64,0,171,0,7),(0,8,193,34,6),(8,0,227,0,6)]
def g235A : List (List Nat) := [[],[96,81]]
def g235D7 := limbs80 #[#[0x9156e2a45d03dca5ed52,0x4b8a]]
def g235D8 (j : Nat) := if j=0 then 0x2c6111bf else 0
def g235H8 (j : Nat) := if j=0 then 0x64 else 0
def g235L : Nat → Packing
  | 7 => (2,1,3,0,0,5,0,g235D7)
  | 8 => (1,0,3,0,0,0,0,g235D8)
  | _ => emptyPacking
def g235I : Nat → Nat → Option (Nat × Nat)
  | 8 => lookupWord 1 2 0 5 1 0 g235H8
  | _ => fun _ => none
def g235 : Forest := ⟨235,8,fun i => g235Y[i]?.getD (0,0),g235C,g235A,g235L,g235I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P7_0 : block g235 7 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g235B7 : block g235 7 0 2=true := g235P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P8_0 : block g235 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g235B8 : block g235 8 0 1=true := g235P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235T : checkedTables g235 8 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g235 0 0 0 = true)
  · exact (rfl : block g235 1 0 0 = true)
  · exact (rfl : block g235 2 0 0 = true)
  · exact (rfl : block g235 3 0 0 = true)
  · exact (rfl : block g235 4 0 0 = true)
  · exact (rfl : block g235 5 0 0 = true)
  · exact (rfl : block g235 6 0 0 = true)
  · exact g235B7
  · exact g235B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235G : graphValid g235 (boundsBefore K231) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low235 : Lower true (varsX 235) (graphGoal 235) 9 := lower_forest (g:=g235) (i:=0) (hints:=4149) (before_sound K231 V231) g235G g235T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K235 := extendKnown K231 9 [(235,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V235 : Known true K235 := extend_ok (m:=235) V231 low235 (by decide +kernel)
def g127Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x8c636947e400000000,0xffc00003ff003ff003ff])),(BitVec.ofNat 152 (word80 [0x84434841a400501405,0x1405014050140501405]))),((BitVec.ofNat 152 (word80 [0x81e981d880000003ff,0xffc0000000ffc00])),(BitVec.ofNat 152 (word80 [0x80e101888001304c13,0x4c1304c1304c1304c13]))),((BitVec.ofNat 152 (word80 [0x1037109618800ffc00,0xffc00003ff])),(BitVec.ofNat 152 (word80 [0x102010960084a1284a,0x1284a1284a1284a1284a]))),((BitVec.ofNat 152 (word80 [0x64108cf04580000000,0x3ff0000000000ffc00])),(BitVec.ofNat 152 (word80 [0x24108c704492c4b12c,0x4b12c4b12c4b12c4b12c]))),((BitVec.ofNat 152 (word80 [0x2714d7088afff00000,0xfffff00000])),(BitVec.ofNat 152 (word80 [0x23148308080b02c0b0,0x2c0b02c0b02c0b02c0b0]))),((BitVec.ofNat 152 (word80 [0xf9881a2a3b00000000,0x3fffffff0000000000])),(BitVec.ofNat 152 (word80 [0x590812021b2c0b02c0,0xb02c0b02c0b02c0b02c0]))),((BitVec.ofNat 152 (word80 [0x12402621577fffffff,0xffc00000000000000000])),(BitVec.ofNat 152 (word80 [0x242053700c0300,0xc0300c0300c0300c0300]))),(0x0,0x0),(0x0,0x0)]
def g127C : List ColumnInfo := [(1,0,126,0,10),(2,0,125,0,10),(32,0,95,0,10),(64,0,63,0,10),(0,8,85,34,9),(4,0,123,0,9),(8,0,119,0,9),(16,0,111,0,9),(0,4,42,81,7),(36,0,91,0,7)]
def g127A : List (List Nat) := [[],[66],[96,81],[96,81,66]]
def g127D9 := limbs80 #[#[0x1f003af21aa5d750d52,0x8975b1cf01c9897531cf,0x9]]
def g127D10 := limbs80 #[#[0xff50bde43f750f7d52,0x701ad4121319c08ed497,0xc67020e68ca7018e48ca,0xb50f22]]
def g127H10 (j : Nat) := if j=0 then 0x270 else 0
def g127D11 (j : Nat) := if j=0 then 0xeac8246047f else 0
def g127H11 (j : Nat) := if j=0 then 0xab3004001000000 else 0
def g127L : Nat → Packing
  | 9 => (2,2,4,0,0,6,0,g127D9)
  | 10 => (4,1,4,0,0,7,0,g127D10)
  | 11 => (1,0,4,0,0,0,0,g127D11)
  | _ => emptyPacking
def g127I : Nat → Nat → Option (Nat × Nat)
  | 10 => lookupWord 1 2 0 5 1 0 g127H10
  | 11 => lookupWord 1 11 0 6 2 0 g127H11
  | _ => fun _ => none
def g127 : Forest := ⟨127,11,fun i => g127Y[i]?.getD (0,0),g127C,g127A,g127L,g127I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P9_0 : block g127 9 0 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g127B9 : block g127 9 0 2=true := g127P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P10_0 : block g127 10 0 3=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P10_3 : block g127 10 3 1=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g127B10 : block g127 10 0 4=true := (@block_merge g127 10 0 3 1 g127P10_0 g127P10_3)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P11_0 : block g127 11 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g127B11 : block g127 11 0 1=true := g127P11_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127T : checkedTables g127 11 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g127 0 0 0 = true)
  · exact (rfl : block g127 1 0 0 = true)
  · exact (rfl : block g127 2 0 0 = true)
  · exact (rfl : block g127 3 0 0 = true)
  · exact (rfl : block g127 4 0 0 = true)
  · exact (rfl : block g127 5 0 0 = true)
  · exact (rfl : block g127 6 0 0 = true)
  · exact (rfl : block g127 7 0 0 = true)
  · exact (rfl : block g127 8 0 0 = true)
  · exact g127B9
  · exact g127B10
  · exact g127B11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127G : graphValid g127 (boundsBefore K235) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low127 : Lower true (varsX 127) (graphGoal 127) 12 := lower_forest (g:=g127) (i:=0) (hints:=4146) (before_sound K235 V235) g127G g127T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K127 := extendKnown K235 12 [(127,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V127 : Known true K127 := extend_ok (m:=127) V235 low127 (by decide +kernel)
def g191Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x88774e53a400000000,0xff80001ff007fc01ff])),(BitVec.ofNat 152 (word80 [0x260e13040028140a,0x5028140a05028140a05]))),((BitVec.ofNat 152 (word80 [0x110404f48b30000001,0xff00003fe0000003fe00])),(BitVec.ofNat 152 (word80 [0x100404608230984c26,0x130984c26130984c2613]))),((BitVec.ofNat 152 (word80 [0x80807c2cf0c00003fe,0xff80001ff])),(BitVec.ofNat 152 (word80 [0x8080402ca0c2512894,0x4a25128944a25128944a]))),((BitVec.ofNat 152 (word80 [0x9ab8a0be0c00000000,0x7fc000000003fe00])),(BitVec.ofNat 152 (word80 [0x88b8a09e0c0964b259,0x2c964b2592c964b2592c]))),((BitVec.ofNat 152 (word80 [0x692cb2c842a007fc00,0xffffc0000])),(BitVec.ofNat 152 (word80 [0x690830c0422582c160,0xb0582c160b0582c160b0]))),((BitVec.ofNat 152 (word80 [0x2748010167dff80000,0x7ffffff000000000])),(BitVec.ofNat 152 (word80 [0x2740000061c6030180,0xc06030180c06030180c0]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x64938102186fffffff,0xffff8000000000000000])),(BitVec.ofNat 152 (word80 [0x1181001808040201,0x804020100804020100]))),(0x0,0x0)]
def g191C : List ColumnInfo := [(1,0,190,0,10),(2,0,189,0,10),(4,0,187,0,10),(8,0,183,0,10),(16,0,175,0,10),(128,0,63,0,10)]
def g191A : List (List Nat) := [[],[66]]
def g191D11 (j : Nat) := if j=0 then 0x1b02637f else 0
def g191L : Nat → Packing
  | 11 => (1,0,3,0,0,0,0,g191D11)
  | _ => emptyPacking
def g191I (_ _ : Nat) : Option (Nat × Nat) := none
def g191 : Forest := ⟨191,11,fun i => g191Y[i]?.getD (0,0),g191C,g191A,g191L,g191I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P11_0 : block g191 11 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g191B11 : block g191 11 0 1=true := g191P11_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191T : checkedTables g191 11 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g191 0 0 0 = true)
  · exact (rfl : block g191 1 0 0 = true)
  · exact (rfl : block g191 2 0 0 = true)
  · exact (rfl : block g191 3 0 0 = true)
  · exact (rfl : block g191 4 0 0 = true)
  · exact (rfl : block g191 5 0 0 = true)
  · exact (rfl : block g191 6 0 0 = true)
  · exact (rfl : block g191 7 0 0 = true)
  · exact (rfl : block g191 8 0 0 = true)
  · exact (rfl : block g191 9 0 0 = true)
  · exact (rfl : block g191 10 0 0 = true)
  · exact g191B11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191G : graphValid g191 (boundsBefore K127) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low191 : Lower true (varsX 191) (graphGoal 191) 12 := lower_forest (g:=g191) (i:=0) (hints:=4146) (before_sound K127 V127) g191G g191T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K191 := extendKnown K127 12 [(191,[]),(254,[96,81])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V191 : Known true K191 := extend_ok (m:=191) V127 low191 (by decide +kernel)
def g223Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x4a2d875d400d000000,0xff000000ff00ff00ff])),(BitVec.ofNat 152 (word80 [0x4800831d000d050505,0x5050505050505050505]))),((BitVec.ofNat 152 (word80 [0x40d0268aedcb000000,0xff000000ff000000ff00])),(BitVec.ofNat 152 (word80 [0x40c02608cd41131313,0x13131313131313131313]))),((BitVec.ofNat 152 (word80 [0x7020858ec200000ff,0xff0000ff0000ff])),(BitVec.ofNat 152 (word80 [0x3000040ec200a0a0a,0xa0a0a0a0a0a0a0a0a0a]))),((BitVec.ofNat 152 (word80 [0xcf7a9000a0be000000,0xff00])),(BitVec.ofNat 152 (word80 [0x8f3a900020beececec,0xecececececececececec]))),((BitVec.ofNat 152 (word80 [0x2020fe2403b000ff00,0xff000000ffff0000])),(BitVec.ofNat 152 (word80 [0x20202c200190303030,0x30303030303030303030]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xbc0950031552ff0000,0xffffffff00000000])),(BitVec.ofNat 152 (word80 [0x140950020002404040,0x40404040404040404040]))),((BitVec.ofNat 152 (word80 [0x919621a01a05ffffff,0xffff0000000000000000])),(BitVec.ofNat 152 (word80 [0x801600801200808080,0x80808080808080808080]))),(0x0,0x0)]
def g223C : List ColumnInfo := [(0,8,213,2,11)]
def g223A : List (List Nat) := [[],[118],[66],[66,118],[32],[32,118],[32,64],[32,64,118],[64,32],[64,32,118],[64],[64,118]]
def g223D11 (j : Nat) := if j=0 then 0xff else 0
def g223L : Nat → Packing
  | 11 => (1,0,1,0,0,0,0,g223D11)
  | _ => emptyPacking
def g223I (_ _ : Nat) : Option (Nat × Nat) := none
def g223 : Forest := ⟨223,11,fun i => g223Y[i]?.getD (0,0),g223C,g223A,g223L,g223I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g223P11_0 : block g223 11 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g223B11 : block g223 11 0 1=true := g223P11_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g223T : checkedTables g223 11 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g223 0 0 0 = true)
  · exact (rfl : block g223 1 0 0 = true)
  · exact (rfl : block g223 2 0 0 = true)
  · exact (rfl : block g223 3 0 0 = true)
  · exact (rfl : block g223 4 0 0 = true)
  · exact (rfl : block g223 5 0 0 = true)
  · exact (rfl : block g223 6 0 0 = true)
  · exact (rfl : block g223 7 0 0 = true)
  · exact (rfl : block g223 8 0 0 = true)
  · exact (rfl : block g223 9 0 0 = true)
  · exact (rfl : block g223 10 0 0 = true)
  · exact g223B11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g223G : graphValid g223 (boundsBefore K191) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low223 : Lower true (varsX 223) (graphGoal 223) 12 := lower_forest (g:=g223) (i:=0) (hints:=4146) (before_sound K191 V191) g223G g223T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K223 := extendKnown K191 12 [(223,[]),(253,[32,81,64,96])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V223 : Known true K223 := extend_ok (m:=223) V191 low223 (by decide +kernel)
def g239Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x4e04095f440d000000,0xff0000ff0000ff00ff])),(BitVec.ofNat 152 (word80 [0x4000011e040d050505,0x5050505050505050505]))),((BitVec.ofNat 152 (word80 [0x60d9068ae849000000,0xff0000ff0000ff00ff00])),(BitVec.ofNat 152 (word80 [0x40c1020ac801030303,0x3030303030303030303]))),((BitVec.ofNat 152 (word80 [0x3026858e9a20000ff,0xff000000000000ff])),(BitVec.ofNat 152 (word80 [0x3006840e8a21a1a1a,0x1a1a1a1a1a1a1a1a1a1a]))),((BitVec.ofNat 152 (word80 [0x4b7a9000b4be000000,0xff0000ff00])),(BitVec.ofNat 152 (word80 [0xb1a8000349eacacac,0xacacacacacacacacacac]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xa420fe2403b000ff00,0xffffff0000])),(BitVec.ofNat 152 (word80 [0xa4207c200120505050,0x50505050505050505050]))),((BitVec.ofNat 152 (word80 [0xbc0950031552ff0000,0xffffff0000000000])),(BitVec.ofNat 152 (word80 [0xac0810011150606060,0x60606060606060606060]))),((BitVec.ofNat 152 (word80 [0x919621a01a05ffffff,0xffff0000000000000000])),(BitVec.ofNat 152 (word80 [0x101600800200808080,0x80808080808080808080]))),(0x0,0x0)]
def g239C : List ColumnInfo := [(1,0,238,0,10),(2,0,237,0,10),(8,0,231,0,10),(32,0,207,0,10),(64,0,175,0,10),(0,8,197,34,9),(4,0,235,0,9),(128,0,111,0,9)]
def g239A : List (List Nat) := [[],[96,81]]
def g239D10 := limbs80 #[#[0x775c8b91bc0ff58bdd63,0x19ee6b20]]
def g239D11 (j : Nat) := if j=0 then 0x3e8c843ff else 0
def g239H11 (j : Nat) := if j=0 then 0x45 else 0
def g239L : Nat → Packing
  | 10 => (2,1,3,0,0,5,0,g239D10)
  | 11 => (1,0,3,0,0,0,0,g239D11)
  | _ => emptyPacking
def g239I : Nat → Nat → Option (Nat × Nat)
  | 11 => lookupWord 1 2 0 5 1 0 g239H11
  | _ => fun _ => none
def g239 : Forest := ⟨239,11,fun i => g239Y[i]?.getD (0,0),g239C,g239A,g239L,g239I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P10_0 : block g239 10 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P10_1 : block g239 10 1 1=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g239B10 : block g239 10 0 2=true := (@block_merge g239 10 0 1 1 g239P10_0 g239P10_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P11_0 : block g239 11 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g239B11 : block g239 11 0 1=true := g239P11_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239T : checkedTables g239 11 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g239 0 0 0 = true)
  · exact (rfl : block g239 1 0 0 = true)
  · exact (rfl : block g239 2 0 0 = true)
  · exact (rfl : block g239 3 0 0 = true)
  · exact (rfl : block g239 4 0 0 = true)
  · exact (rfl : block g239 5 0 0 = true)
  · exact (rfl : block g239 6 0 0 = true)
  · exact (rfl : block g239 7 0 0 = true)
  · exact (rfl : block g239 8 0 0 = true)
  · exact (rfl : block g239 9 0 0 = true)
  · exact g239B10
  · exact g239B11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239G : graphValid g239 (boundsBefore K223) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low239 : Lower true (varsX 239) (graphGoal 239) 12 := lower_forest (g:=g239) (i:=0) (hints:=4146) (before_sound K223 V223) g239G g239T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K239 := extendKnown K223 12 [(239,[]),(251,[66])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V239 : Known true K239 := extend_ok (m:=239) V223 low239 (by decide +kernel)
def g247Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x84210184f2c6000000,0x3f800003f80fe03fff])),(BitVec.ofNat 152 (word80 [0x802000047006040810,0x20408102040810204081]))),((BitVec.ofNat 152 (word80 [0x58a03ed50852000000,0x1fc00001fc07f0000000])),(BitVec.ofNat 152 (word80 [0xa01cd508521c3870,0xe1c3870e1c3870e1c387]))),((BitVec.ofNat 152 (word80 [0x61c6c5d0130000000f,0xe00000fe0000001fc07f])),(BitVec.ofNat 152 (word80 [0x6182c59003002850a1,0x42850a142850a142850a]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x112c8c68ace80007f0,0x7f000000001fff80])),(BitVec.ofNat 152 (word80 [0x100408488ce850a142,0x850a142850a142850a14]))),((BitVec.ofNat 152 (word80 [0x5cd1cb23850c03f800,0x7ffe00000])),(BitVec.ofNat 152 (word80 [0x5c51c3228508e1c387,0xe1c3870e1c3870e1c38]))),((BitVec.ofNat 152 (word80 [0xaa493022092bfc0000,0x7ffffff800000000])),(BitVec.ofNat 152 (word80 [0xa4920220000810204,0x8102040810204081020]))),((BitVec.ofNat 152 (word80 [0x212401e4411ffffff,0xffff8000000000000000])),(BitVec.ofNat 152 (word80 [0x1020408,0x10204081020408102040]))),(0x0,0x0)]
def g247C : List ColumnInfo := [(2,0,245,0,11)]
def g247A : List (List Nat) := [[],[66],[96,81],[96,81,66]]
def g247D11 (j : Nat) := if j=0 then 0xff else 0
def g247L : Nat → Packing
  | 11 => (1,0,1,0,0,0,0,g247D11)
  | _ => emptyPacking
def g247I (_ _ : Nat) : Option (Nat × Nat) := none
def g247 : Forest := ⟨247,11,fun i => g247Y[i]?.getD (0,0),g247C,g247A,g247L,g247I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g247P11_0 : block g247 11 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g247B11 : block g247 11 0 1=true := g247P11_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g247T : checkedTables g247 11 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g247 0 0 0 = true)
  · exact (rfl : block g247 1 0 0 = true)
  · exact (rfl : block g247 2 0 0 = true)
  · exact (rfl : block g247 3 0 0 = true)
  · exact (rfl : block g247 4 0 0 = true)
  · exact (rfl : block g247 5 0 0 = true)
  · exact (rfl : block g247 6 0 0 = true)
  · exact (rfl : block g247 7 0 0 = true)
  · exact (rfl : block g247 8 0 0 = true)
  · exact (rfl : block g247 9 0 0 = true)
  · exact (rfl : block g247 10 0 0 = true)
  · exact g247B11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g247G : graphValid g247 (boundsBefore K239) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low247 : Lower true (varsX 247) (graphGoal 247) 12 := lower_forest (g:=g247) (i:=0) (hints:=82) (before_sound K239 V239) g247G g247T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K247 := extendKnown K239 12 [(247,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V247 : Known true K247 := extend_ok (m:=247) V239 low247 (by decide +kernel)
def g255Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x3ff800001ffc007ff,0x1ffc0024084631df48])),(BitVec.ofNat 152 (word80 [0x140280500a01402805,0xa0140020004200db48]))),((BitVec.ofNat 152 (word80 [0xfc00000ffe00000000,0xffe000093805784fbe2e])),(BitVec.ofNat 152 (word80 [0x4c0981302604c09813,0x2604c092805504fae08]))),((BitVec.ofNat 152 (word80 [0x3ff800,0x1ffc41c03181962714])),(BitVec.ofNat 152 (word80 [0x282504a0941282504a,0x9412841401100922414]))),((BitVec.ofNat 152 (word80 [0x7ff00000000000,0xffe0000000c0000838d7])),(BitVec.ofNat 152 (word80 [0xb29652ca594b29652c,0xa594b0024040000010d7]))),((BitVec.ofNat 152 (word80 [0x3fffff,0x8e030601efc020])),(BitVec.ofNat 152 (word80 [0xc0580b01602c0580b0,0x1602c08a0104016d0020]))),((BitVec.ofNat 152 (word80 [0x7fffffffc00000,0x2f003f801f00039])),(BitVec.ofNat 152 (word80 [0x1602c0580b01602c0,0x580b02d003b801b00020]))),((BitVec.ofNat 152 (word80 [0xffff80000000000000,0x30003fffe000080])),(BitVec.ofNat 152 (word80 [0x180300600c0180300,0x600c020002eaa4000080]))),(0x3fffc00000000c0,(BitVec.ofNat 152 (word80 [0x20040080100200400,0x80100124940000000000]))),(0x0,0x0)]
def g255C : List ColumnInfo := [(0,8,213,34,12),(1,0,254,0,12),(2,0,253,0,12),(4,0,251,0,12),(8,0,247,0,12),(16,0,239,0,12),(32,0,223,0,12),(64,0,191,0,12),(128,0,127,0,12),(2,8,213,32,11),(10,0,245,0,11),(32,8,213,2,11),(40,0,215,0,11),(3,0,252,0,10),(5,0,250,0,10),(6,0,249,0,10),(17,0,238,0,10),(18,0,237,0,10),(33,0,222,0,10),(34,8,213,0,10),(36,0,219,0,10),(48,0,207,0,10),(65,0,190,0,10),(66,0,189,0,10),(68,0,187,0,10),(80,0,175,0,10),(129,0,126,0,10),(130,0,125,0,10),(160,0,95,0,10),(192,0,63,0,10),(20,0,235,0,9),(128,8,85,34,9),(132,0,123,0,9),(136,0,119,0,9),(144,0,111,0,9),(0,2,21,232,8),(0,4,42,209,8),(0,16,42,197,8),(0,32,84,139,8),(1,4,42,208,7),(1,16,42,196,7),(1,32,84,138,7),(4,16,42,193,7),(7,0,248,0,7),(16,4,42,193,7),(19,0,236,0,7),(21,0,234,0,7),(22,0,233,0,7),(37,0,218,0,7),(49,0,206,0,7),(52,0,203,0,7),(64,2,21,168,7),(64,4,42,145,7),(64,16,42,133,7),(67,0,188,0,7),(69,0,186,0,7),(70,0,185,0,7),(81,0,174,0,7),(82,0,173,0,7),(84,0,171,0,7),(97,0,158,0,7),(100,0,155,0,7),(128,2,21,104,7),(128,4,42,81,7),(128,16,42,69,7),(128,32,84,11,7),(133,0,122,0,7),(134,0,121,0,7),(145,0,110,0,7),(146,0,109,0,7),(161,0,94,0,7),(164,0,91,0,7),(176,0,79,0,7),(194,0,61,0,7),(196,0,59,0,7),(208,0,47,0,7),(5,16,42,192,6),(17,4,42,192,6),(65,4,42,144,6),(65,16,42,132,6),(68,16,42,129,6),(80,4,42,129,6),(129,4,42,80,6),(129,16,42,68,6),(129,32,84,10,6),(131,0,124,0,6),(132,16,42,65,6),(144,4,42,65,6),(148,0,107,0,6),(192,2,21,40,6),(192,4,42,17,6),(192,16,42,5,6),(193,0,62,0,6),(69,16,42,128,5),(81,4,42,128,5),(85,0,170,0,5),(133,16,42,64,5),(145,4,42,64,5),(149,0,106,0,5),(193,4,42,16,5),(193,16,42,4,5),(196,16,42,1,5),(208,4,42,1,5),(212,0,43,0,5),(197,0,42,0,4)]
def g255A : List (List Nat) := [[],[66],[96,81],[96,81,66]]
def g255D7 := limbs80 #[#[0x8a9876d976e954250120,0x530ee374aba284b0241c,0x65dc6e95745096048351,0xa0298004d03dcc00692a,0x8015f00fa0258010d04f,0x1ade1bf009601e]]
set_option maxRecDepth 16000 in
def g255D8 := limbs80 #[#[0x83c2a65d865d94250120,0x120e8a9a761976509404,0x40483a2a61da65d94250,0x250120d8a9b761d64589,0x50960483c2a61d965d16,0x914258120d8a9b761d64,0x9745096048392a69d975,0xa65d14258120e8a98769,0x75d1644856044392a65d,0x65d745894258110f4b19,0xa9b75d16250960443d2a,0x93a69d975894258110dc,0xeca9a65d17250960443,0x44393a65da65c9425811,0xc110d4e997ed17258960,0x970443b2a69d64589425,0x4258510dca9b75916250,0x50961443b685d172e81,0xe814258510ece1765cba,0x9d765096144333c6dd76,0x162e81425c510acf3c06,0x7658ba050971443ba859,0xc6d976e81425c510ece1,0xcf3c0699765097144333,0x39aa69d6458b9050910a,0x10d6a9b759162e414244,0x2443d2a5d97458b90509,0x50910d5a9b75d162e414,0x414244393a69d7658b90,0xb9050910e5a9a65d172e,0x72e414244356aed9745c,0x75916250910e4e9a65d9],#[0x65d7658942442daaf019,0x1965d17250910b4ebc0,0xbc0659765c942442d6af,0x285d9425c56150120b4e,0xf8a9875d94258540483f,0x8372a6dd765096150120,0x120f8a9865d9425c5404,0x4048372a6d9765097150,0x250120cea9b65dba5509,0x50940483a6a61d76e954,0x954250120cda9b75dba5,0xba5509404823ea72d76e,0xb569d4250120cba9876d,0x6e9574509604823ea71b,0x71ba55d14258120eca97,0xa987e957450960482baa,0x96a65fa55d14258120e9,0xe8e9875dba550960483,0x48333a6dd76e95425812,0x81208ee9cb5dba550960,0x9604832ba61db6e95425,0x4258120c6e9976dba550,0x75096048317a6dd97e95,0x65d72581208ee9c6ed5a,0x957450970482d3af19b1,0x976e95425c120ada9c6e,0xcb5dba55097048333a6d,0xa71bb569d425c1208de9,0x9e9c6ed5845c97048237,0x323e6d976e95845c1209,0x20d4adb65db955d14248,0x248346b61db6e5574509],#[0x5c920e0ed8769976e554,0x117248266b71bb561174,0x5425c160c8edb65dba56,0xa15097058333a6d972e8,0x6e85425c160c9e9b85cb,0x5dba15097058323e6e17,0x2d76e85425c160c4f9b9,0x9c6e95725097058233e7,0x7a723a55c9425c160ace,0x8cf9c6ed5a750970582a,0x8396a5d1726839150960,0x960e1e9875c9a0e45425,0x4258392b699745cb9150,0x150960e1ada85d172e45,0x5896044383b61da65cb9,0xa17650910f4e9c465d72,0xd74589604830bf2e7b66,0xb165d6258120f4e9c165,0x16d197589604835ba6d1,0x705975917258120b6ebc,0xe9c565d645c960483d3a,0x57a6d1b165d7258120f4,0xf4ebc66c5975c960483,0x482d7af05b465d725812,0x8120d5e9b56d1975c960,0x160482d7af15b465d725,0x9161d60b4fbc66c5975d,0x8e02a00034afe9bb4649,0x7a832c16909784081aa0,0x3601930be45642781120,0x13589384482008f1c734,0x26a73299830bbe58b295],#[0x52040fac79c3b11c6cdc,0xb497949fa3e117c88442,0xe2adf966eac953428853,0xb60d5c68432d18c0c0c5,0x799bbe5d64e78725b7dd,0xa18708981ac055f9cf87,0xe94a49023d91988a8c42,0x7a8153b69c4cd7262b2c,0x15ae7561ea674eca5951,0xdfae6f717b685a5acb96,0x928c6a62030a780cbe95,0x9305a8d9e9ce4e6732c5,0x329208018a9240dc73bf,0xe087e4ca4828e77821f9,0x81fe4e05882a0c0a839d,0x34fc9a0a04fc9c0a905,0xca4836267f260630f42d,0xc62015234a9a2b0b7e4,0xb3d0fe898c0548147e4c,0xbf130318821a10b4e140,0xa16a14209fe262d0a3c1,0xfe26276140c7f130fc1b,0xb0a063f8988e162d2a09,0xfc4c4027818fe261806b,0x66504ff1315c35199413,0x7b41be17f098de0d70d4,0x8d3b19ef09888a585206,0xc3a017ec2f60fc263782,0x2f21dec2f60fc263f828,0xda0df0df84c629278280,0x69dfc0467832cc966033,0xc630e806fb0bd83f098a],#[0x4292006e43bd85ec1f84,0x4ff1312532f88413fc4c,0x14281cefc4c594cbe210,0x428dc3a09fe262027953,0xfe2620e77d0a827f8989,0xf0f428f89884287c3a09,0x8839df42a09fe2620a81,0x9fe2626266f10427f89,0x8af0e427f898b19df429,0xe33be85213fc4c4152e0,0x648997b082676c1d9931,0x1459dd0804d3b262d492,0xfd8a2cee840269d9317b,0x21601b9675649a10ec98,0x3b2cee84341dd9320430,0xbbc46e4c559208644300,0x3c46e4c2682f04381c03,0x75e1c383b931703dc10,0x8003af101c1fc00dc10e,0x7e09f11f8009a0c03b00,0x3b711786fc00d01edc3,0x3d015807c00c1a60080,0x6f0db88fc00d11ebc37c,0x51f8021a0ae16e07661,0xd11ef43fe00688f5e1a,0x9f8001a6478302e286af,0xeff002805b70dd85fc00,0x3f0149912f11b8600700,0x70cf88ec2fe00601a3e2,0x2db86ec2fe00530b006b,0xa00edc45e1bf00298680,0x69f0ff80180c97930bb0],#[0xbf01d851023df82bc368,0xb0a00edc37e005b0d6e1,0x4dd850095e1bf0028307,0xd78c1936e14039793143,0xb8c0937617e0601adc98,0xb52cef80f70df01fc00d,0xedc37e0be03f8011a0c0,0x262fc04069f8094c8901,0x9b9316f18326f808072f,0xd85dc987b8cec2fc0403,0x3726300b8037b930c035,0x726300cc05dd85ec1da2,0x26300f805dd85ec1dc1f,0x200f8067d85ec1f8077,0x1cbc98ba1abc37617f0,0x12fc05e186bc610a7b0a,0xef83f64c50937617b060,0xf83fa17b262a0a204e02,0x1a7c05867d931463401d,0x230cc05c01bec9884354,0x83f810a31d00d7a17b26,0x5011fa0c27c2816504e9,0x633e11f000634964174,0x420a96f08d03bc01e16a,0x92c8300a524207740df0,0x6342624b037c23e000c6,0x5bc25e00f0b5036818c0,0x2480daf15789e818c2a,0x62149081dd037c10805c,0x547c3062a5a819e15a0,0x1892c360d0ba0630ba06,0x217]]
def g255H8 := limbs80 #[#[0x2119c000621400,0xcea5ad]]
set_option maxRecDepth 16000 in
def g255D9 := limbs80 #[#[0xc0887ae1845892158110,0x248560443770d22c490a,0x32eb1242b0221eb861d6,0x86ee1a75892158110edc,0x560442f70dbac490ac08,0xb9242b0221f385d97248,0xb1845912158110ebc32e,0x443c78c3aec90ac0887a,0xe2b0221b3c69d7648560,0x66097158110f5c304b12,0x574d42c4a12c08878f17,0x221d3a65d7258960443,0x96258110b5d370b92c4b,0xcbb04b12c0885aebb460,0x1aba69d8258960443974,0x58110b5d76ec12c4b022,0x4b92c08878e97660972,0xe6a1765c9604438f4cbb,0x10b1f764c3aecb0221a3,0xae0887ce176589215c1,0x17248570442ef0dbac49,0xbc348b9242b8221e7861,0x8879e1865c9215c110d,0x485704436f0d32e490ae,0x8ba242b8221778ed972,0x78f1865d9215c110f363,0x70443678d32ec90ae088,0x12c2b8221e7860972585,0x9a85c9425c110f1e2ecc,0x434f4d42e4b12e08869e,0x4b8221e3a5d982589704,0x5d9625c110d3d34ec12c],#[0xf5da304b92e08868f9a8,0x221a7ae99825c970442c,0x765c110b3d76cc12e4b8,0x22c8b12428858fbb2619,0xda96516458921443d52c,0x8510f1cb0ebb2c490a21,0x8b92428874e5975d9624,0x651745c921443cd2c22e,0xf1cb0cbb2e490a21d69,0x2428874e5965d9724851,0x965d92144387acbb0cbb,0xcaecc12e4b0a21c3d61d,0x8868f5a85d97258510f1,0x8971442c7bd930ebb2c2,0xbb2c4b8a21e395d9825,0x8f7b2619765c510d1eb5,0x2443b54b22c5c8284885,0x2c4a1221d6a5d172e414,0x985d17250910e55b30b2,0x217fdb352c3a848871ad,0xb1221c3b661765c96244,0xa58758910d1db50bb2e4,0x4c32e6a12809043bfb46,0x41be26997350940483dc,0x250120df174cb9a84a02,0x4e6a1280907b89869cd4,0xe2e9a73509404837c4d3,0x120de534abaa84a0241b,0xa1280904fa9ba5d54250,0x1da5509404827d5db34a,0x9f576ed2a84a0241aea6,0x80904fa9b6e954250120],#[0x5509404835d4c3f4aa12,0x30cbb284a02413ea6dfa,0x6ea9a65d94250120f55,0x940483cd4c3aeca12809,0xbb284a0241b6a69d7650,0xa9ba5d94250120b75370,0x4839d4cbb0ca1280904f,0x84a0241aea69d8650940,0x76194250120d7574ec32,0x7d5dab4ca1280905babb,0x241aea61da650940482,0x942501209f576ed3284a,0xc3f4ca1280904fa9b5e9,0x13ea6dfa6509404835d4,0x50120b7576cc3a84a024,0x4ea1280904fabb569d42,0xa6d7a7509404827d5db3,0x209f536dd3a84a02413e,0x9280907b298755152501,0xd7454940483794d3aa8a,0xd12c8b9ac4a0241e6a61,0x9076c9965cd6250120f,0x58940483f44b24e6b128,0xeb22c4a0241db265a73,0x7ca9765d16250120f553,0x40483b54cb2e8b128090,0xa2c4a0241e6a61d74589,0x9875d96250120db534eb,0x83a74cbaecb12809078e,0x4a02415ba6e576589404,0x6596250120e5d30ecb2c,0xf4d3b2eb12809056ebb7],#[0x241e6a619745c9404832,0x7250120db574cba2e4a0,0x32ecb9280904fa9b4e95,0xd3a659765c940483c74c,0x120abd372bb2e4a0241,0xcb92809071e997619725,0x65fa65c9404827d4da74,0xabd76ccbae4a024197a,0x2c09070f997619765012,0x7350960483f44b22e6a1,0x12c939a84b0241bb2699,0x906ec9a69cd4258120fd,0x960483d54c3ac8a12c0,0xeb2284b0241daa65d645,0xeaba75914258120dd534,0x483e54bb2e8a12c0906,0x284b0241baa699745096,0x975d14258120f3530eba,0x2774db74aa12c09075a9,0xb0241e3a61d765096048,0xd94258120d9d34ebb284,0x5dab4ca12c0904ee9ba5,0x41aba61da65096048277,0x258120cdd32ed3284b02,0xb2ea12c0904eebb76994,0xba6dba7509604832f4d3,0x120f1d30ebb2a4b02413,0xb12c09078e9875d16258,0xc58758960483a74cbae8,0xb5d768c3ac4b02416bae,0xc09056ebb465d6258120,0x45c960483e54ba2c8b92],#[0x36eb22e4b0241d3a65d6,0x79a9845d17258120b9d,0x960483c74bb308b92c09,0xd22e4b0241c7a65d845c,0xe9b6e917258120d9d2ed,0x4832f4cbf48b92c0904e,0xe4b02413ba6dba55c960,0x761d6458120abd768cba,0x47cd42ecba2c09068f9a,0x24163eec5875d960483,0x1425c120b1f768c3aecb,0xd3ac8a12e0907ca97659,0x176a6dd64509704836d4,0x5c120db534aba284b824,0xe8a12e0906daba55d142,0xa6997450970483cd4c32,0x20db574cba284b8241b6,0x12e0905dabb65d1425c1,0x975509704836b4d2aeaa,0xbd36fd2a84b824137a6e,0x9078e9865d9425c1209,0x50970483674d32eca12e,0x4ec3284b824137a6e976,0x4de9b7e99425c120d3d3,0x704826f5dab4ea12e090,0xa2a4b824137aed9a7509,0x9a7551525c120fa52e8a,0x82eb4dbaa8a92e0906d6,0x4b824137aed1a7549704,0x5d1625c1209bd76cd3aa,0xf4d3b08b12e09079a984,0x24137aed1a7589704834],#[0x725c1209bd76ad3ac4b8,0xc2a8b92e090796985551,0x67a6e1645c970482cf4d,0xc120b3d762c22e4b8241,0x8b92e09059ebb5611725,0xed9845c9704834f5d330,0x9bd36bd22e4b824167a,0x2e09069e986e91725c12,0x855c9704826f4db748b9,0xd76cc2ae4b824167aed1,0x904de9b4e95725c120b3,0xc9704826f4db74ab92e0,0x8c32e4b824167aec5865,0x9ebb5619725c120b3d76,0x4826f4da74cb92e0905,0x2a8b824137a6d7a65c97,0xa85d5545c120f2730aba,0x34bcd3b0aaa2e0906979,0xb8241a3e6a1765917048,0x99745c1209bd365d2ae8,0xdda30abaae0904de9b2e,0x4165eed9855d570482cb,0x65c120b1f762c32ecb82,0xb0eb22849058fbb46197,0x6b61d955d1424834d6d3,0x920e35b0fcaae8a1241c,0xba2849059adb85d97450,0x1f965d1424838d6c3b2c,0x9f5361d32e8a1241c6b6,0x849069ad87e997450920,0x455152482cd7db30eba2,0xb0aba2a8b9241e4b61d7],#[0x69ada85d1545c920f25,0x1724834d6d42e8b22e49,0xc22e8b924166bec5845d,0xaf96611745c920b35f6a,0x482cd7db308ba2e49071,0xc8b9a4137a6c3a65d172,0x26a5875912093bf6ed42,0x1d652744cc2ec9043efb,0x82a1b5a6957250970543,0xd525c1509af374baa84b,0xdb34ea92e0a84d7bb469,0x135e6d7a45c9705426bd,0x509509af36bd32e4b82a,0x48b92e0b0752d955d172,0xe6dba55c97058267cdb7,0x70cbd2e4d0722a12e133,0x9284b855e9b0e5572509,0x9745c941486af4d872cb,0x35f60c22e8b9243b69e9,0x490f1af96611745c921b,0x6478050acd7db308ba2e,0x2aba2e5c0285c6b5d172,0x71ad965d172e0142e35b,0x8150b4d7d32e8b9700a1,0xa2e5c0a85c6b5d172643,0xfa65d172e0542e35b2cb,0xb2d6d32e9c82e4a169a,0x2b022156bed974e41725,0x5912158110fd62e8b224,0x78cbac890ac0887af187,0x2217bc6dd6448560443b,0x2158110f9e2ecba242b0],#[0x1284b8ac08875f1975d1,0xf3c5d9425c560443f70b,0x8110bde36ca12e2b0221,0x4a12c0887ea974589425,0x65d6250960443d74c3ac,0xddd34eb1284b0221dba,0x2c0886eeba7589425811,0x7250960442f74dbac4a1,0xd2ecb9284b0221f6a5d1,0x886ee9a65c94258110f9,0x960443af4cbae4a12c0,0xebb284b0221e3e61d765,0xef9ba5d94258110d9f34,0x44357cc3b4ca12c0884,0x284b02219be65da65096,0xa765d42581109df76ed3,0x23fddcb4ea12c08865f9,0xb02213be6dba75096044,0xc96258110f9d2e8b92c4,0xccbae8b12c0885eebb45,0x21b3e69d7458960443a7,0x258110edd764cbac4b02,0x748b92c0884efbb469d6,0xbe6dba45c96044367cbb,0x110cbf32fd22e4b02213,0xbb2c08875ebb265d7258,0xd1a265d60443c7dd930e,0xfb62e8b2242b82215eee,0xe0887cf176591215c110,0x448570442ef8dbac890a,0x2e4a12c2b8221e7c6197,0x87cf176509615c110fbc],#[0x570442ef8dba84b0ae08,0xb1284b822177ced17258,0xa974589425c110fd52c8,0x443e74bb2c4a12e0887d,0x84b8221b7a69d6250970,0x65c9425c110bbd36eb12,0x6f4d32e4a12e08879e98,0x8221b7ae997250970443,0x9425c110bbd76cb9284b,0xd32eca12e08878f9865d,0x137e6e9765097044367c,0x5c110d3f34ec3284b822,0x4ea12e0884df9b7e9942,0xa59172589704426fddb3,0x10bbd768b92c4b8221f3,0x12e0886cf9a7591625c1,0xba45c9704426fdda34eb,0xbf36dd22e4b8221a7e61,0x2884df9b4e99725c1109,0x59121443e5abb2e8b224,0xcbb2e890a21e3d61d76,0x6fe172e814258510f1eb,0x61443778bb740a12c288,0x284b0a219fc65fa0509,0x5745c942585109fe36fd,0x43e72bb2e4a12c2887da,0x4b0a21e3d61d76509614,0x69d4258510d9eb4ebb28,0x7abb748b92c2884ff3b0,0xa21e3dec9875d9614436,0x425c510dfc2c5d0284b8,0xb740a12e2886df176e81],#[0xfa959162509714427f8d,0xc510f9caecb1284b8a21,0xca12e28878f5865d9425,0xec1a65097144367ad32e,0xef52e8b1720a12213fc,0x2848876e97658b905091,0x62e41424433f4d3ac5c8,0xd2ecb9720a12215fa6dd,0x8867e9a65cb9050910eb,0x4142442bf5db2e5c8284,0xebb720a12219be69976e,0x7f9ba5db9050910cbf34,0x24423fddb34fc8284884,0x2c4a1221eab61d645894,0x975916250910ed5b2eb2,0x3756d3ac8b12848876af,0xa1221f2b5d9745894244,0xd96250910db5b4eba2c4,0x6cbaecb12848878ed875,0x215faec19758942443a7,0x250910f35b0cba2e4a12,0x2e8b92848875ad965d17,0x6be99745c942443ad7cb,0x910f1db0cbb2e4a1221b,0xb92848874ed965d97250,0x5d865d942442bf5d832c,0xadf760cb2eca1221c3f6,0x848870fd876597650910,0x95d942442afdd832ebb2,0x36fd032ca12211feec1a,0x852ffb661f96509108ff,0xd424423fdd834fcb2848],#[0xb22e4b12211fe6dba065,0xedb75917258910f95ae8,0x443676bb748b92c4885c,0x2cb9221c3f61976e5172,0x25c561501208ff760d27,0xe78bb2e2b0a80907fa14,0x241faa5d94258540483,0x96150120f7530ea12c2a,0xdba84b0a80906fa9a750,0x17eaedd4258540482fd4,0x50120fb52e8b92c2a024,0xe4b0a80907ce9765c961,0xe61d7658540483af4cba,0x20fb52eca12e2a0241e3,0x8a80907ba98650971501,0x9425c540482fd4db284b,0xd52c8b12e2a02417eaed,0x907ce9765897150120f,0x5c540483b74cb2c4b8a8,0xcbaa84a0241e3e61976,0x6fa9a65d54250120f753,0x404837d5d32eaa128090,0x8a82b0241bea5dba5509,0x1765c54158120fdc2c4b,0x83d74c3ac4a0ac0907cf,0x2b0241dba65d62505604,0x5c94158120bdd36eb128,0xf4cbae4a0ac0907ce976,0x241e3e61d7650560483a,0x7158120fd52c8a12e2b0,0xb284b8ac0907ce976509,0xeba611625c560482f74d],#[0x8120f1f2ecc22e2b0241,0xaa12c0906faba55d1425,0x61fa550960483774bb74,0xcfd32fd2a84b0241afa,0x2c0904fe9b7e95425812,0x97589604827f5dab4ea1,0xd368cbac4b0241dba6c5,0x907ce9765517258120ed,0xc960483af4cbaa8b92c0,0x8cbae4b0241d7a6c5975,0x5e9b565d7258120ebd36,0x483c7cc3aecaa2c0907,0x32eb02415beed9a165d6,0x72585415c120afd36bd1,0x3e78bb2c2a0ae0907de1,0xb8241f3a5d9625057048,0xc9415c120bbd36eb1282,0xcc32eca0ae09079e9865,0x41f6a5d14258570483c7,0x15c120f9d2eca12c2b82,0x2e4b0ae0905de9b75096,0x7aed17258570483cf4c2,0x120f1f2ecc22c2b82417,0xa12e0907da975591425c,0x997550970483cf4c32ea,0xdbd74cbaa84b8241b7a6,0xe0906de976e95425c120,0x4589704827f4db74aa12,0x34eaa2c4b8241f5a5d55,0x79e975611625c120dbd,0x170483cf4c32a8b92e09,0xbaac8b8241e5e6197555],#[0xfba65d5845c120d3f350,0x4834fcbb74ac22e09069,0xeab82412fe6dba561170,0x65c96150520b3f768c32,0xc7ac3aecb0a82907ce57,0xa41f395d9425c561483,0x14258520f1eaecc22e2b,0xc3ae8a12c2907cad765d,0x1e3b61d7650961483cd6,0x58520d9db4ebb284b0a4,0x8b92c29079ad845d172,0xb5dba45c961483c76bb3,0x20d1fb50bb2e8b0a41b3,0xa2849058ffb461d76585,0xb955d142483ad6bb72ab,0xddb4cbb72aa12415eb6d,0x49071ed875db9550920c,0xe55424832f6d3aedcaa8,0xed372aa12411fb6e976,0x47edb6e959750920c7db,0x724834f6bb74ac22e490,0x2b30ba2412fb6dba5611,0xda65db956112087fb6dd,0x830fed3aedcab089062f,0x4b82a10ff6e976e55844,0x5c9425c150dbd74cb928,0xbdd32eaa12e0a85debb6,0x2a137e6dfa6509705436,0x725c1509bf76cd3a84b8,0xa74cb92e0a84df9b6e91,0xd6be59745c9425426fcd,0xc160db5f4cba2e4a12a1],#[0x2a12e0b07cf176505215,0x5dba1509705836f4b974,0x9df36dd0a84b82c1b3e,0x2e0b04df9b7e85425c16,0xa1509705825fcdc742a1,0xd74ab9284b82c11fe6e7,0xb04ef9b6e95425c160db,0x9705826fcdbf4aa12e0,0x3d2a84b82c12fe6e3a55,0xdfbb569d425c1608ff37,0x25833f4b9341c8a84b04,0x722a12c18fe61da0e454,0xa65cb9150960eb5ae8b9,0x38f6c3ae5c8a84b066ed,0xa12c18fb6a172e454258,0x1f9150960c5fb0ed3722,0xedd30fc8a84b061fda76,0xc11fe6c3a165d425821f,0x7509608dfb6dd0b2ea12,0x342c3ae4b043fdb8e859,0x7b6c7a261d72582c7fdb,0x970a77f68c9322c3ac16,0xc8a84b865f9766839150,0x9976e45425c32f6d32e5,0xc3fb50bb722a12e193f6,0x84b845fdba5db9150970,0x65d5425c2af6db72ab92,0xb6dd2b2ea12e157e6c39,0x87afbb661d42581108bf,0x960443d7dda30eb12c08,0xcbae4b0221dbe6d19758,0xf9a46899758110ebf368],#[0x443d7bdb30ea12c28867,0xeca1221e3fed9875d942,0x96a17650910d5ff6cd42,0xd7fdb34ec32848863fcb,0x1221cbfed987e5942442,0x9985d910f1ff68c3aecb,0xd8b2eb22c09063ffa4e8,0x1d7e6c5975d160483b7c,0x58120ebf36acbae8b024,0x42cbac09067f9a468597,0xeec5a465d60483b7ddb3,0x20cff34ad232eb02415f,0x3a84a857fbb569197581,0x1a161d72582dfdd834cc,0x1ff6cd0b0eb92c1a7f69,0xeb059ffb1691875c960f,0x6458758397fd3324c8b0,0x29d0b24c3ac1cbfe9b92,0xae0054002a0000c7fb,0x1c80186015c012600f0,0x31e02c4029a024001f2,0x45c042603fc03c60354,0x56a051004da04b00486,0x660062a060005ca05a0,0x7c20774074a06fc06c6,0x90c08d608a00846081c,0x9f609d809ae09600936,0xb040aaa0a800a560a20,0xc120be80b820b580b2e,0xda40d620d080cc60c6c,0xf2a0ec40e760e340dda,0x1044100e0fd80f960f60],#[0x120611ac115210e01086,0x135c133212fc12d21278,0x149a1464140a13c81386,0x15d815961560152a14e8,0x1776172816c216801626,0x18f018ae184817fa17ac,0x1a3a19ec19aa19681932,0x1b781b1e1af41abe1a88,0x1d0a1cc81c861c2c1bd2,0x1e481e121de81d9a1d4c,0x1f921f441f1a1ed81e8a,0x211820ca204c20221fec,0x2292222c21de219c214e,0x246c242a23b8235e22ec,0x25aa255c252624d82496,0x26dc269a2658261625ec,0x283227e427ae2760272a,0x294c290a28e028aa285c,0x2a962a542a1e29dc299a,0x2bf82baa2b682b1a2acc,0x2d362d002cb22c642c3a,0x2ec82e862e2c2dd22d84,0x305a300c2f8e2f342f0a,0x31983162312c30f6309c,0x331232d0328e324031f2,0x341433ea33c033963354,0x355234f834aa3468343e,0x369c3666360035ca35a0,0x37e637b03756372036de,0x38dc38b2387c38523828,0x3a563a0839ba396c392a,0x3b883b523aec3ab63a80],#[0x3d0e3ca83c663c0c3bd6,0x3e883e2e3dd43d6e3d44,0x3fae3f843f423f0c3ed6,0x412840c2408c401a3fe4,0x42a24254420641b84176,0x43bc4392435c432642f0,0x454244f4448e4464440a,0x4644461a45d845a24560,0x472e46f846b6468c4662,0x4860481e47f4478e4770,0x49da498c4956490848ba,0x4be44b7e4b004a824a4c,0x4d5e4d104cc24c8c4c26,0x4ecc4e8a4e484e064dac,0x507650404ffe4fb04f62,0x51a85172513050ee50b8,0x52f252985256522c51f6,0x5478542a53e853a65340,0x562e55e05592551454d2,0x583857f6579c571e56a0,0x59be594c58fe58bc587a,0x5bb05b3e5ab45a725a0c,0x5d125cdc5c9a5c585bfe,0x5ea45e3e5dd85d7e5d54,0x60425ff45fa65f585ef2,0x623461c2613860ea6084,0x643e63e4638a632462d6,0x66006582651064c26480,0x680a67c86786672066ae,0x6960691e68dc688e684c,0x6ada6a686a2669d86996,0x6c786c126bc46b766b1c],#[0x6e6a6e046d626d206cde,0x704470026fb46f426ee8,0x71a67158711670d4709e,0x732072a27260722a71e8,0x74e27488744673d4737a,0x7668762675b475727524,0x788a7824779a773476b6,0x7a707a2279d4795678d8,0x7c927c087b8a7b307ab2,0x7e247dee7d947d3a7cec,0x7faa7f2c7ef67e9c7e5a,0x81cc816680dc805e8010,0x835e831082b682688226,0x851484de8478841283b8,0x868e8658861685c88562,0x882087de8790873686dc,0x89e289a0894688d48856,0x8b8c8b328ae48a7e8a30,0x8d368cdc8c8e8c4c8bfe,0x8eec8e9e8e2c8dde8d84,0x905a8ff48fa68f708f3a,0x927c922291bc913e90d8,0x941a93cc937e931892ca,0x95a0956a950494b69468,0x974a96d89672962495e2,0x98d09882985897fe978c,0x9a569a1499ba996c9906,0x9c3c9bd69b589b0a9a98,0x9de69d989d629d149cba,0x9f0c9eca9e949e3a9e10,0xa062a0089fc69f789f36,0xa230a1d6a188a13aa0e0],#[0xa36ea344a2f6a2cca296,0xa4d0a49aa464a3f2a3a4,0xa5f6a5a8a572a530a506,0xa740a6f2a6a4a662a62c,0xa896a848a806a7b8a782,0xa9bca96ea920a8dea8c0,0xaafaaad0aa8eaa34a9fe,0xac38abf6ab90ab66ab3c,0x744c1643acf2acbcac62,0xcf44c704fd130520c13,0x611414243e85a261e20,0x344c134421690fc0dd13,0x3c0d788d1304d12859e2,0xc0dd1305e1703744c178,0x131b43f44c558321a90f,0x44c7050a1629dd0f033d,0xc13f034a7685b60c0cf,0x68380cf44c7a16d13157,0x6f1313f1016d46d85927,0x1626383418fc4c9d85a1,0x2cf131019468006805be,0x71243fc4c55c3007b881,0x204b3c4c341690ff1315,0x4147c4c390ff131570de,0xc4c741a90ff138511127,0x100d760e2740cd4b285b,0x744c1843018c16051f13,0x1643c0db87d1304d1303,0xa1a785d1304e1013744c,0xe09e282869e1c0fb44c8,0x6a1a787d1304d1015a43,0xc15a43e86b03744c138],#[0x743c0fb44c6d0fd13150,0xad8303ed131c15a868a7,0x5f44c5443053c0d29da1,0x1761a49da0e03ed131f4,0x31361686bc4c4d0405b5,0x7415fc4c3d87a1a12cf1,0xa86bc4c649d12cf130d2,0xff131510c10227760c0f,0x90ff131510fc4c544290,0x4d0560c07706815fc4c4,0x3e131f83784d1483e090,0x343050c0f19d898f0103,0x83e1304d0500c67784d1,0xdf0103ee132383784d13,0x4d1343056c0fc278a019,0x9de83916223e131c6778,0xc0626088f84c705604f1,0xf01e130511414c140677,0xfc0627508f84c7e0a49d,0x7f01e13051140d685f60,0x1d277c0784c15c4018c1,0x40a1bd83f0189d423e13,0x31807406e45b84c15c50,0x4c8f0ad0d09e299298f1,0x8a810a209fe1f43427bc,0xd04f01899f1343f10a8,0xf01d88f1314023c07c4d,0x3c062750b3c4c4e85e83,0x623c4c5f0189df1342c1,0xb88c10b891fa1fa0fc07,0x303ae2c941840e616b8b,0x79065063041e1ee26e2],#[0xc10787b89c0eb88b8b1d,0x985ae32e23042e28741e,0x7b8ab88c0eb8c2506103,0x3ae30741e419418c1078,0x5a0d07b041e1ee2ae230,0xe230404d2e4c4c103931,0x684d2e4c3010b9315a0e,0xc5054032c1013fb93158,0xeb931ee330430380eee4,0x4c404240ec1013478881,0x10f9339d1b043038152e,0x43e4c4fc5c1e037524c,0x39dc10f9313410150e77,0x9312414e77043e4c4d04,0xe23e4c4906b87c10b88f,0x788f930b51c0a7042e1e,0x3e4c490501880e924837,0x7788c10f9323042e1de2,0x4c0dc680e12483741eb8,0x930541049307b041e23e,0xe1de23e4c4906c10c0e7,0xc0e788f9303b18153042,0x9e330404d1e4c8029c10,0x8f93134142d40c80a703,0x41e23e4c4d0581ec1078,0xc5c10b88f93134100a70,0x313417042e200a7039e4,0x200c9e4c6029c10b88f9,0x88f9303b180a704303ae,0xe2264c1444029c10c0eb,0x4c3a1078899305112255,0x8bb88c0eb891e0a81476],#[0xe2303ae247419418610b,0xc0eb8a1d065059842e2e,0xae287419418610b8cb88,0xc15065059842e32e2303,0x4c15c5a10899788f9302,0x88f9302a15460676843e,0xa80b3e4f4606518c0eb,0xa10d87f9302c18a8a842,0x50110b3e4c194382a2a2,0xe23e4c0a8519d057f930,0x839788f9342c1a46303a,0x3039e23e4c0e4581682a,0xe4c0b06f9342c0500e46,0x120f931e84228a0a985b,0x6e4c482a8a2a10c0e299,0xa42cf930650c03b6202d,0x3a4808e50a86770b3e4c,0xef9302a184d085ba170,0xe4e0b01404c2c920b87c,0xc0eb87d88f930a518063,0xba17038483e4c1405029,0x8c2c920c0e518f930441,0x5ba168b20dc677e4c140,0x16b8bb88c0eb891c0620,0xe26e2303ae2c941e4196,0xb8a1d07906506185b616,0x941e419616b8cb88c0e,0x6185b616e2ae2303ae3,0x89961af9303415079065,0x9302816267e4c18c3a16,0xe2047be4c6c0ea16788f,0xc0ef9304f1226685b039],#[0x185b03ae23e4c0a0629d,0x31a2828e16f934341415,0xc0e03bb931413fe4c18c,0x685b617e4c0d05b8c616,0x629da16d85f9303414a7,0x100a685b616e23e4c490,0x3e4c4906a16c0e793054,0x5f930631015285b615e2,0x5b039e23e4c0ec6054d8,0xc0ec6d85f930630c0a68,0x1d93100a585b03ae23e4,0x144b3e4c174329da1605,0xde4c6f8406305df93157,0x312c140d7062e230580c,0x23e4c0a85035c16b88f9,0x16051f9304c1306303ae,0xc13e1018c183e4e1445a,0x5be4d0d06a16051f9304,0x10f9303418164688c978,0xe17e4c18c505961649da,0x299c0e616f9318164076,0x585b623e4c4b0549d120,0x12ae4c6c0ef930640c0a,0xf9302a181580a185b038,0x7e4c130452c920c0ea16,0xdd85a16f930341b05814,0x770580ce839e4c603389,0x9dc16a0ef930351c0d62,0xa7586b03be4c70337858,0xc0ef93999160a2478664,0xb038a77e4c0a0561a028,0x479e4c7a1a79304f0d86],#[0xf93280a228be1e86b038,0x2491e4378a2828a1a616,0x869463e4c0a0602240e5,0xc0ea1af9304f1415303a,0xb03a86985828be4c711e,0x4a1ad8539305a100a247,0x54b931361686ae4c4d0,0xca7686b617e4c7d85c0e,0xad85f9303f1b4794900d,0x1686be4c490605429da1,0x85a16f93124140a6e1f6,0xa586b617e4c4d0561ad,0xd05d85a1a029c0e79314,0x9305d0c0a686b617e4c4,0x305d0d86a64c54439149,0x1510c4b013f64c391499,0x686b463e4c4d45914d93,0x961ad87a10f931241816,0x1686b03a463e4c0a0705,0x1ac0e029918793180a5e,0x313413068e4c5443028a,0x1706be4c4908b85c1ab9,0x93059101040f8c02e1ee,0x830680b9e4c501b02e7,0x59c1ab85f9313414493,0x107931f0680bbe4c4d04,0x4b04029c1ac0ef87047a,0x518f9312c17069e1fe4c,0x510e452e4c5443029c1a,0x4b03813ee4c4914b931,0x680dde4c606004ab930c,0x37f9312c141004930830],#[0x830680dde4c6040c1a0,0xc0ea16f9302818100493,0xb0380a6859e4c6029c1a,0x168404159305d0c0a306,0x12699305d1286b61664c,0x227761686be4c0fc800e,0x2d85134b93101040f940,0xa706b61685be4c490601,0x264c7e0105799305b100,0x31417410306a271e1c0c,0x4c0dc804089dc1a03779,0x1040f8102277069e17e,0xe4c8d0300ef938344281,0x42023460e81eb932146a,0xfc07e4c89070428284a2,0x9f932241c0170a228ae1,0x4c8d060548a54a2f0189,0x930b51207a0a128bc07e,0x28bc07e4c8d0460ed88f,0x443c288a2a0ef9323414,0xa2f015930511324c1301,0x342424023c050d364c48,0x3e500008125d87f01f9,0x932006c0b8165e4c4041,0x52248a2c2001cf8702e7,0x6649628bc07e4c8d0612,0x61258a202ef93234141,0x91b0b308183a863e4c11,0x4c6d87d85f03f01e8be8,0x931ba1fa14093c07623e,0x1384024e87f01e88785f,0xd85b1304e1286b615c4c],#[0x5e0ea2013744c13c4a12,0x49a84011dc4c6047d130,0xd83a161267131d84b068,0x1c49c4d1383028612c1a,0xc135c1a616518f93a102,0xa306985812ae4c60291a,0x80bae4c5d93062081580,0xa02ef930b41009f08146,0xe84703c14384c144551,0x4e0fc4c9382a0ff1324e,0x31643f64e1383a0ff132,0x4d09c404103222842779,0x28922f9344e148a00efe,0x103be9323a4c188281ea,0x88323543492292001bf8,0x22618f9342715e1fa4c1,0x60488986309fe4c7928a,0xc0d788d1305e1a87a083,0xde200cf44ea646d0f12a,0x6d0fd1305e0601285b60,0x244a80a0a7703744c178,0x4f29d616c0db85d13d0f,0x43f44c184174404d0500,0x298c0db85616d13d1b2b,0x6e0f44ca03332429e027,0x9c0cee1527546d85b03,0x299298c0dd1bd13208d2,0x1e23c4c13c51a429e416,0x3d8561a898f132383626,0x17c4c18c460d827a1603,0x85a16788027f131b8376,0x262859e2067bc4c6e0dd],#[0xa16788d85027f13180ce,0x78350a260fc4e1387e0d,0xd29dd85f1304e1427861,0x1585b616e2009fc4c5e0,0xbc4cc09ee0dd85f13063,0x1540d00cf614a7760e85,0xf1304e1a13886c868834,0x9fc4c6016e0d29dd85,0x9f130521403685b616e2,0x6b617c4c18c405560d89,0xc400da16788f130bb140,0x804ef131405b617c4c18,0x36e23c4c2ec5e0dd85b8,0xc6827785f1305d1185b8,0xd100ce261e17058683c4,0x4c1341743063061f1305,0xc7016e0d05cf1306117c,0x3705b60ee21e140a3c4,0x3349db856161a0f1318,0x185b60f623836e17c4c8,0xad83063f1304f140d46b,0x1806b834173c4c178541,0xc7064785498033f13055,0x10a173a1c13ee0f06bc4,0x3ca12ac0d399d1306116,0x40f8a7703586b44ce674,0xdc0dd130611815814c13,0x3de1c0fb44c612a02829,0x8561ad13d1726e1686b4,0x44ca29e1342a0027c0db,0xfae1527586b03545ee0f,0x83c0dd17d13284d209c0],#[0x71a42a22a029e41ab85b,0x68843035e1745ca8344c,0xc509ee0d199f13852160,0x30521783586a663c4c13,0x9e663c4c5e0d29dd85f1,0x87d85027f131986b6140,0x86985a283c4c9e0d61ab,0xf1319837c2b6140fa09e,0xbc4c8e0dd85198a1a027,0x9c2760800fa869e1c67,0x4cbe0da1ad85f1304e14,0x81380fb614a7760e86bc,0xda1af132485c837c280d,0xbb03e42729d199198e0,0xe86ae1f61409fc4f8346,0xdf0a208036d85f1304e1,0x15868037617c4c1385a0,0xc1804a1ae0dd85f1304e,0x50a0998f1315e14663c4,0xf131fc4c1341803a1a78,0xc800da1ad87d83785028,0x418358d985ae16283c4,0xc1ae0db850a0f1320496,0xc2800a3c4c61351ac787,0x319de0fe0d23068036e1,0x4c0cc604d82a828199e1,0x1303e1ba0fc046766678,0x85f84c6d8519df01e0fe,0xe1399e14292835e2067b,0x586e67b84c8a0d61769d,0x3e171812587782985ec0,0x4f85cb027788a0d19ee1],#[0x86220d209d61660f8378,0x729de13e0d2549529467,0x4cd99e8271a0034d8561,0x108f614a77c0760e85f8,0xe1b09c86c8688341540d,0x5c8e0d29da17d85e1304,0xc49361760d836e2384f8,0xdb856171a0e13e0d1c09,0x1526384c88c154782349,0x9819ee13e1b1419305de,0x86e835a7784e6785a0d5,0x27787a0d19ee13e1b19,0xa09c66466384f83786c9,0x529de13e0d280ce49067,0x3392499e82719861bd8,0xf614a77c0760e86f84ce,0x85c8588378294900d908,0x199198a1be13e0d2709c,0xf84f86c81bb52442329d,0x31409c49361760d836e1,0x4ce74542878809ea98f1,0x9ea98f1314a6343627bc,0xe2009e27bc4c50277880,0x2a0d0d89e39df131ae1d,0x5e1c09c27ae23c4c5827,0x2ec4d017872a089ef131,0xe85f1304e17434e77c4c,0xee23a1409fc4c6d0d39d,0xdb88e8504ef1314036e1,0x9c0ce265c6a263c4c9d0,0x88f1342715c6dc3407b0,0xe2027bc4fc3470338997],#[0x788f13427180ce266261,0x3c4c13fc34681ef0d899,0x5d87f134272207867526,0x63c4c822281ea28f0d08,0x4c6f09c6740cfa14c6a2,0xc4c5033e8519df134271,0x716f133409fa16e23263,0x1ef0aa28885c27c8303e,0xc4d09c871770d0220200,0x280ee088a97c34221e1f,0x2842709d78709ef13f0d,0xc37c4d138782282003e2,0x8a0f132608a07b20e8a3,0x17f0ae8503ec2719d316,0xefc37a14677c4d09c63,0x387e85b87027d88f1314,0x245fc284200dba17c4c1,0xc4c148570d0bb99df131,0xe85f1304e1546c156267,0xc09f621c37c4c670d99d,0x5d8771b027f1317a1761,0x1008fc06e23c4f2785e8,0x9fc4c5e85b8804ef13,0x9898f13f0d2ba15c5f62,0x1220a24200a0328c2729,0x2c1709fc36263c4c1307,0x8b850a049df13f0d1d08,0xd8c5b616283c4c903349,0x87f131509508c264c5cc,0x83a64e65c7e83028e88d,0x993e0e15490c9184266d,0x283967764c698a19de10],#[0x8134d93d971565c4d284,0xd284167683b64c9a1078,0x93d971566d65c07b62a4,0xe2364f65c6a10788134d,0xa0ed93d972887a842839,0x220a222012022c22a610,0x65e8386744d384364c82,0xe85a0ed93d972c880481,0x4422212021a210a2c22a,0x62867490bc0f84364c80,0xa10a0ed9359d198b086b,0x1e1e84364f66ca59b13f,0xb280de078860858838c9,0x218324a10787a0ed93d9,0xe83b66f64c603b21e219,0xa0ed88d931887a841e1,0x38c6384364c529931861,0x18e85a0ed93d9b286768,0x64c703921921621022a3,0x298b08586748dfc0f843,0x1640e524787c10b93b9c,0x3ae4ee70b03781e4184,0x790650614900a7041e1f,0xe78741eb93b9c1c0ed0,0x3a07ae4de746029c10c,0x99160e99399b1de1f043,0x664664f8387033618616,0xcd9305d1066d8580cca7,0x1417455f64c190478812,0x76447a0e78812cd9305d,0x410132839858a7764c14,0x7764f644a060851d9306],#[0xd48680ce8594b0908a,0x8299616a0ed93d9b2013,0xd2e1585b64c621e11e22,0x85a0ed9bd932a8392748,0xb03b21e219218324616b,0x380ccc91e1685b64f66c,0x9dd93200b887a0608408,0x7234033616a1059ba0e4,0x1b0380a047ae23e03858,0x6616c0eb9391e69d15e,0xe1ee1b805e23e024780d,0x5c80e616b8661af8091,0xfe0b03847b85be001506,0x6e87c0ed85b88f800291,0x29e14193039e4c18c701,0x3f82f8006305d200d9e,0x3ae4ee548039f86f845,0x5d110804824b127585b,0x3039e4c18c6064060b93,0x2f8006305d21e29e1419,0x4c18c6044f86f84503f8,0x9305114119e14193039e,0x192e4c18c4f0329da16d,0x3cb03054f800641bc0c,0x186a64664d83a65c7046,0x729d991993e0e1c4d04b,0x68a7764c15c603e61a19,0x8712cd93060141328398,0x129e1c4b364c1804a0eb,0x3ea1a52c23729dd93d9,0xa83b64f65c904c040216,0x31c8882888784788a186],#[0xd8aa0e49d134b8561ad9,0x971ae158684d364f65c5,0x65c602e785a1ad93134d,0xd9320882869e1683b64f,0x3e13461aa10a0e59749d,0x47a0a186b03a665e4c60,0xa1a524787437d85b931e,0x5492a7146286ae4c940e,0xe51eb931947a0380a761,0x6ae4e4785029a1a787c0,0x86f80e1a13b19a770398,0x868e54e4f4607f82c0eb,0x61ab9312c18a730380a5,0xae17461e4c7050028d87,0xab9312c1a49203986a0b,0x7264e6549050040787c1,0x98dd49010286985983a2,0x6a1ad87d85a9c03fb931,0x10498072869e1ee4d0b8,0x2e4c17c469d61ab9382e,0xcc1a040d932371806ba2,0x5c67724724ec388126c9,0x97c93c912a0b0c800d12,0x262432003519df0331a8,0x9125ee1527724ec38834,0x97b0e49dc932a892c7a4,0x8a24924b1e823b1049b4,0x8a479a5ca742d743ba4c,0x5f01e93434e971c4882,0xc076140d3a4c60a29281,0xd85034d0ee931ba28a77,0x3c07a4d0d3a5c8e8a29d],#[0xd034e93180b8288c9442,0x8343ba4c6697b8590e49,0x34e93a971ba29276e144,0xd6c3b25c689dd85f010,0xb93e0e59d1888e277a4c,0x1e1fe0383880b54a281e,0x339d102d7e0807ae1b62,0x764f0780d05e0e03bd9,0xc1e8539de0ed9314e23c,0x3ae20307c07e000ec60,0xf8203460e788f80a9920,0x7622e1be03c04981ed86,0x382e1429b80c039e1fa1,0x7a22e4c901d787620b9,0xc49ae3380c071e1f617c,0x8e85f03f01b8c026b931,0x41d931ae2364c17c3e8,0x17f64c4e85f03f01b87,0x1787a1a19ef132010763,0x1c283c4c602709d82004,0x1ab1359e1e86809f615e,0xc4c138501c012126787a,0xd85f1304e1586804b617,0xb84ae14283c4c9012a1a,0x8f13184d46b0499e1f06,0x4fc48ac1a012b870a002,0x1048a109c275e1c27bc,0x87870a0f13f122208a08,0x7664663ca82281e099a2,0x41300f80cd86985a64d8,0x9b61ae1619eb931c13,0x69859876e4e678602742],#[0x46616e1ab9313b126118,0xf0d86b61760f85ae4c16,0x1fc1ee4c1883e88b9305,0x2782009ca1ae1679319e,0x30541585b86ae4c4ec40,0x22e4c17c3d85d83e16b9,0xc6d85d83f07b9305417a,0x31761760e8680a7859e4,0x7764c702778802eb16d9,0x1628078c68c5ba17a0dc,0x222042882709b09ed93f,0x16e21c5b64c743583422,0x1dd9389e180d2a0d0cfa,0xbae2364c605c09b31a3,0xe8371ad931d0cfc1c06c,0xec5b64c801e31d316e85,0x310078c74c6b62ba17a0,0x1ee4c188305f059062d9,0x85e83d88f01033b931bc,0x4b93063100cc18ae4c3e,0x27068165e4c1786e8306,0x7c49e88b83d93241541,0x64e0b8485c24fc36591f,0xa20b1ad930bb10c69c77,0x930620cc76c6b64c2ec4,0xa17a0fc0764c1645b87d,0x4c8b86c20d1ab930bb13,0x930671029807146ae1f6,0x83760c1540cc4012f01b,0x8c6055702052c9803314,0x63181840e416560dc081,0xe0c505e0440595837020],#[0x20dd831018ce16c09c08,0x841fa0c1540cc6055023,0x9136e83023f091446c46,0x2409008fc2ba0fc24614,0x441c08c2e830231360e5,0xe0c6055702052c980331,0x86018094091c0808ce16,0xe1745036784780585063,0x585d06311e11e0161418,0x12e02c0dc0c944704658,0x8ab89063f031418c296e,0x3251148cfc0de083036b,0xde1815030a5b0306370,0xda0d1788e830261460fc,0x31418c496e10e0ae02a0,0x81643049b8ab89e8306,0x36023b85d89b831fa0de,0x1250db624170405c4494,0x2401198358311]]
def g255H9 := limbs80 #[#[0x10310200008101018,0xfa21000060004618b012,0x2606241121800,0x68040,0xb8a53e00000000000000,0x6e273680000000001,0x8000cb30000003d88000,0x26477510c3ac4d1acf42,0x1c04000000000000101,0xd1000000020800000000,0xa94434000591311d0286,0xe9e00000026029150006,0xe8ae11878861d60816a2,0x5a5bb18544ccc2a38c8e,0x14ce203c0dfb0,0x10321af800381ba0400,0xe21edc00049d00000000,0x5940001708d,0x0,0x48320000002d5de1a000,0x10000000000000000251,0xb190000000001ca,0x3387d3b00000,0x53c89591700000005820,0x3cba0000002,0x1e540000000002570,0x1abd7578000000000000,0xe0000000000000000000,0x2a9000000000000058,0x1f6c00000018600,0x9080002e300000,0xd00417a8100000000000],#[0xcc1d82f00068e4000000,0x28f8ba08c000000376,0x6dd000000000,0x9a76018000000a1280,0x496321c0,0x43500000016480000000,0x2d30000b10b228001c9c,0x0,0x28c7d03ca0e21800000,0x4eff03c00000,0x20bea1b00000000,0x1a0c00000000000000,0xb108000,0x30adc410002ee4000000,0xa11000000000089b800,0x1f1ad14685400000,0xa3000232789605500000,0x450001725c9180000000,0xb380007,0x213e126a3c4560000000,0x1bb23150000000000ab0,0x440000193000,0x41f00025c200b00,0x440000000000000000,0x1c8932d6a100000000,0x609000122c0003180,0xc422b0c0000c87136000,0xa0b0000000e0f000594,0x10000000c9b000000000,0x181506600036469,0x595c12e0,0x73a00000009a9c360000],#[0x7a2c001,0x8aae6f8000000000,0x220c00,0x1a1f00,0x0,0x32900000000000000,0xa290003c120000000000,0xf3080000005b00493d3f,0x30fc000459000452,0x3522d09100036d400000,0x390006a28000000a88c3,0x84c000c3d440546f54f5,0xc70007c3c0000000002,0xe99ac2e139,0x4000000288c000000000,0x141,0x3fb400000,0x148001e9400000060d00,0x84ea2d5838000000000e,0x46ec00000000e0000,0x63b0000000090000,0x8dd980038b8000000000,0x8a6800000055,0x1e0000001a04003f2a00,0x3884000000000126ad,0x0,0x33620000005188000,0x987caa0000000000000,0xb800284c0000001c4800,0x28250]]
set_option maxRecDepth 16000 in
def g255D10 := limbs80 #[#[0x7158110fb85892158110,0xeba6096258110f3c5d9,0x9215c110e3e61d765811,0x10f3c5d9615c110f785c,0x19765c110e7a609725c1,0x510e3d61d7658510e3e6,0x5cd4250120e3d619765c,0x120fe29cd4250120fe2,0xae954250120bea695425,0x50120eea6194250120be,0xeae994250120bea69942,0x250120eea61d4250120b,0xbeae9d4250120bea69d4,0x6250120fca5515250120,0xdba6596250120faa591,0xd7250120f6a5d1725012,0x20faa5914258120d7a65,0xcd6258120bba69942581,0x120fb29cd6258120fb25,0x65d6258120eba61d6258,0x8120f3a5d97258120dba,0xe61d7658120d7a65d725,0x5c120f6a5d1425c120e3,0x5a5d5525c120b7a69d42,0x25c120b7a69d525c120f,0xb7a69d625c120f3a5d96,0x725c120e7a611725c120,0xe7a615725c120b7ae91,0x9725c120b7ae95725c12,0x20b7ae99725c120e7a61,0x19765c120e5e615755c1,0x920e6b61d7450920e3e6],#[0xe91985d920e6b611745c,0xc150f5a5c9525c1508ef,0x95d17250521b5e69d525,0xe0142e6b611745c921f6,0x6b5d172e0542e6b5d172,0x158110d6b5d3905c942e,0xfbc5912158110ff85c92,0x2158110efc6112158110,0xfbc5d92158110bfc691,0xd2158110efc61d215811,0x10bfc69d2158110dfc65,0x97158110fbc58971581,0x110fba5894258110efc6,0x6a14258110bbe6994258,0x8110fba5c96258110afe,0xe61d6258110ebe611625,0x58110dbe65d6258110eb,0xfa6097258110bbe69d62,0x258110f3e5d97258110e,0xafe6a17258110d7e65d7,0x8258110afee918258110,0xcfe65d8258110ebe5d9,0x98758110afee9d825811,0x10ebee998758110afee8,0x89215c110dfce8597581,0x110f7c5d1215c110ff85,0x691215c110efc611215c,0xc110f7c5d9215c110bfc,0xc699215c110efc619215,0x5c110f7c5c9615c110bf,0x7a5c9425c110efc60961,0x25c110b7e69d425c110f],#[0xf7a5c9625c110afe6a14,0x625c110efa609625c110,0xb7e69d625c110f3e5d9,0x5725c110afe6a1625c11,0x10e7e611725c110f7c68,0x19725c110b7ee91725c1,0x110b7ee99725c110e7e6,0x5d9825c110afee91825c,0xc110afee99825c110e7e,0x95916248510afee89865,0x48510ef96116248510fb,0xb95d96248510df965162,0x248510ef961d6248510f,0xbf969d6248510df965d6,0x7248510f795d17248510,0xdf96517248510ef9611,0x97248510f795d9724851,0x10df96597248510ef961,0x116448510bf9e9972485,0x510afd6a16448510eed6,0x61174485109fd6a56448,0x8510afd6a17448510eed,0xd65984485109fd6a5744,0x48510afde998448510cf,0xfde9d8448510cfd65d84,0x448510cfd6199448510a,0xcfd61d94485109fde999,0x76485109fde9d9448510,0xdbd6597648510ebd619,0xd7648510e7d61d764851,0x10afd6a17648510d7d65,0x9186485109fd6a576485],#[0x510cfd65d8648510afde,0xe919648510afde9d8648,0x8510cfd61d96485109fd,0x9e8987485109fde9d964,0x48510afde918748510ef,0xfde919748510afde9987,0x2585109fde9997485109,0xafd6a14258510bfce814,0x7258510ef96097258510,0xafd6a17258510f3d5d9,0x98258510afde91825851,0x10cfd65d8258510ebd5d,0x898758510afde9d82585,0x510ebde998758510afde,0xe81425c5109fde899758,0xc510afd6a1425c510bfc,0xd5d9625c510ef9609625,0x5c510afd6a1625c510f3,0x7d5d9825c510afde9182,0x65c510afde99825c510e,0xdfa58b9050910afde898,0x9050910dfa5cb9050910,0x9fe69f90509109fe69b,0x16250910fab591625091,0x10f6b5d17250910cfb66,0xa58650910cfb66172509,0x9109fee8196509108ff6,0x6a396509109fd6879650,0x9108ff6a587509108ff,0xee8197509108ffea5875,0x509108ffea197509109f,0xff6a397509109fd68797],#[0x8509108ffe9998509108,0xf3b5d972589108ffe9d9,0x7258910cfb6617258910,0xebb5918258910afb6a1,0x98258910afbe91825891,0x10cfb65d8258910ebb5d,0x1d7658910afbe9d82589,0x910cbf6617658910e3f6,0xea587589108ff6a58758,0x89108ffe9198589108ff,0xb5d1825c9108ffe9d985,0x5c910afbe91825c910e7,0xfbe59825c910e7b5d982,0x45c910afbe99825c910c,0x8ff6a3945c9109fd6879,0x765c910e3f619765c910,0x9fd687965c910c7f661,0x9985c9108ff6a3965c91,0x10cfbe89985c910afbe8,0x99985c9108ffe91985c9,0x9108ff69b94609108ffe,0x69396609108ff69f9460,0x9108ff69f96609108ff,0xf6939760910afbe89976,0x5d9108ff69b97609108f,0x7fe89875d910abfe8986,0x85d910e3fe99875d910a,0x8ffe89985d910cfde859,0x9261910cbfe99985d910,0x8ff69f92619108ff693,0x99761910afde85976191,0x108ff68b9761910abfe9],#[0x9b9261d108ff6939261d,0xd10afde859661d108ff6,0x50961501208ff68b9661,0x120fea5097150120fea,0xa5d54250120fea685425,0x50120fea6954250120fe,0xea6994250120fea5d942,0x250120fea69d4250120f,0xfea5d15250120fea5915,0x5250120fda5d55250120,0xefa61d5250120dfa659,0xd5250120dfa65d525012,0x20ff25cd6250120bfa69,0xd16250120ff29cd62501,0x120fba5d96250120fea5,0x65d6250120efa61d6250,0x120bfa69d6250120dfa,0xae957250120fea691725,0x50120f7a5d97250120bf,0xfa6597250120efa61972,0x350120bfae997250120d,0xef661a7350120ef66197,0x7650120ebe6197650120,0xafe6a17650120e7e61d,0xd8650120cfe65d865012,0x20afee998750120afee9,0x914158120fba58941581,0x120fba5897158120fae5,0x5cd4258120f3e5d97158,0x8120ff29cd4258120ff2,0xa6954258120fea5d1425,0x58120bfae954258120bf],#[0xba6994258120fba5d942,0x258120efa61d4258120f,0xbfa69d4258120dfa65d4,0x5258120bfae9d4258120,0xfda5d55258120fda551,0xd5258120fba5d9525812,0x20dfa65d5258120efa61,0xd16258120bfa69d52581,0x120fba5917258120fba5,0x6117258120f7a5d17258,0x8120bfae917258120efa,0xa6997258120bfae95725,0x58120fb65917358120fb,0xb65927358120ef661173,0x458120ef66127358120f,0xdbe65d6458120ebe61d6,0x7458120f3e5d97458120,0xd7e65d7458120e7e61d,0x58458120afe6a1745812,0x20ebe5d98458120afee8,0x9d8458120cfe65d84581,0x120afee858758120afee,0xe899758120afee918758,0xc1209fee919758120dfa,0xe5d1415c120f7a5c9415,0x5c120f7a5c9615c120f6,0xea591425c120f3e5d961,0x25c120f7a5d5425c120f,0xbfae95425c120bfa6954,0x425c120f7a5d9425c120,0xbfa699425c120efa619,0xd425c120bfae99425c12],#[0x20fda551525c120f7a69,0xd9525c120f7a5d1525c1,0x120f7a5d1625c120f7a5,0x5d5625c120efa611625c,0xc120f7a685725c120f7a,0xa591725c120f7a551725,0x5c120f7a691725c120f7,0x7a699725c120f7a69572,0x45c120f6e5d1545c120f,0xede615545c120f5e5d55,0x545c120b7e69d545c120,0xf6e5d1645c120afe6a1,0xd645c120f3e5d9645c12,0x20afe6a1645c120b7e69,0x15745c120f7a689745c1,0x120b7ee95745c120e7e6,0xe99745c120e7e619745c,0xc120afee85845c120b7e,0xee95845c120e7e5d5845,0x5c120e7e5d9845c120af,0x7e619755c120afee9984,0x55c120afee91855c120e,0xafee99855c120e7e5d98,0x865c120afee85865c120,0xafee95865c120afee91,0xd7450520f6b5d1725052,0x20aefe918650520e6f61,0xd97158520aefe9187505,0x520f3b5d97258520f3d5,0x5917350920e3f61d7658,0x920ef36197350920fe3,0x3e597350920df3659735],#[0x50920fe35927350920df,0xf365a7350920ef361a73,0x450920df3e5a7350920d,0xdeb65d6450920eeb61d6,0x7450920debe5d6450920,0xdeb6557450920fea681,0x97450920debe55745092,0x20eeb6197450920f6b5d,0x597450920deb65974509,0x920bebe997450920debe,0x6a57550920ddb6557550,0x9209fbe9995509209fb,0xbe9d9550920cfb61d955,0x509209fb69b95509209f,0xfb69f9550920cfb61f95,0x650920e7b61d76509209,0xafb6a17650920d7b65d7,0x86509209fb6a57650920,0xcfbe5d8650920cfb65d,0x59650920afbe9d865092,0x20cfb61d96509209fbe9,0x9796509209fbe9d96509,0x920cfb61f96509209fb6,0xe9987509209fb69f9650,0x920bfae819750920afb,0xbe959750920dfae81975,0x509209fbe9997509209f,0xfb69b97509209fb69797,0x454920fcb5d154549209,0xddb65d5454920edb61d5,0x7454920bdb69d5454920,0xe7b61d7654920e7b61d],#[0x997549209fbe91975492,0x20e7b61d74589209fbe9,0x918758920afbe8587589,0x920f6b5d1545c920afbe,0x6a1545c920edb615545c,0xc920f6b5d1645c920afb,0xb6a1645c920b7b69d645,0x5c920f7a681745c920af,0x7b619745c920e7b61574,0x45c920d7be59745c920e,0xafbe85845c920b7be997,0x845c920afbe95845c920,0xcfbe59845c920e7b5d9,0x1945c920afbe99845c92,0x209fb697945c920bfae8,0x1b945c920d7b5db945c9,0x9209fb69b945c920cfb6,0x5d9855c920afbe91855c,0xc920afbe99855c920e7b,0xb69b955c9209fb693955,0x5c920afbe85865c9209f,0xfb693965c920afbe9186,0x45cd209fb697965c9209,0xaf7e99845cd20af76a16,0x649cd20af7e91865cd20,0xaf7e99849cd20af76a1,0x57455120af7e91869cd2,0x20e6f61d7455120ecf61,0xa17555120cdf66175551,0x120adfe998555120adf6,0xe9d8555120cdf65d8555,0x51208ff6a58755120adf],#[0xfe9d98551208ffe99985,0x59120c7f65d87591208f,0xffe8598591208ff6a587,0x5d1208ffe9d98591208,0x9fe683915d120dfa6499,0x915d1209fb68b915d120,0x9fe683955d1208ff6a3,0x3955d1209fb68b955d12,0x20c7f661765d1208ff6a,0x83965d120a7f6a1765d1,0x1209fb68b965d1209fe6,0x6a3965d120c7f61f965d,0xd120a7fe99875d1208ff,0xfe85985d120cfee81985,0x5d1208ffe95985d1208f,0xff69b91611208ffe9998,0x5611208ff69f91611208,0x8ff69f95611208ff69b9,0x96611208ff6879661120,0x8ff69f96611208ff697,0x79761120afee81976112,0x208ff69797611208ff68,0x91855d5208ff69b97611,0x520adfe99855d520adfe,0xe99985d5208ffe91985d,0x15208ff69b94615208ff,0xf69396615208ff69f946,0x615208ff69f96615208f,0xff69b97615208ff69397,0x75d920a7fe85875d9208,0x8ffe85985d920a7fe918,0x985d920cfbe89985d920],#[0xcefe91985d920cef291,0x391619208ffe91985d92,0x208ff69f91619208ff69,0x9f94619208ff68794619,0x920afbe8997619208ff6,0x6879761920aefe919761,0x1d208ff69397619208ff,0xf6939161d20afbe89916,0x61d208ff69b9161d208f,0xff6879461d20afee8194,0x461d208ff6979461d208,0x8ff6939561d208ff69b9,0x9661d208ff69b9561d20,0xaefe919661d20afbe89,0x39661d208ff6879661d2,0x508ff6979661d208ff69,0xd5425c150f7a5c9425c1,0x150bde695425c150f5e5,0x5d1525c150b7e69d425c,0xc150f5e5d9525c150f5e,0xe695725c150b7ee91725,0x50950b7ee99725c150f5,0xdb6557250950f6b5d172,0x5509509df6a57550950d,0xcdf61d95509509dfe999,0x96509509dfe9d9550950,0x8ff6a396509509df697,0x797509508ffea1975095,0x508ff6a397509509df69,0xd97254950f5b5d172549,0x950adfe918754950f5b5,0xe919754950adfe998754],#[0xc9509dfe9997549509df,0xf6a3945c9509df697945,0x5c9509df697965c9508f,0xff6939261d508ff6a396,0x661d508ff69b9261d508,0xadfe959661d50afee819,0x215c1608ff68b9661d50,0xf3e5d9215c160f7a5c9,0x9425c160f7a5c9425c16,0x60b7e69d425c160f3e5d,0xd5525c160f7a5c9525c1,0x160b7e69d525c160f5e5,0xe95725c160b7ee91725c,0x8560f3e699725c160b7e,0xfea58748560e7b61d724,0x50960dbe65990509608f,0xbf69b91509609fe68391,0x2509608ff6a391509609,0xe7b61d7250960f6b5d17,0x8750960c7f65d8750960,0x8ffea197509608ffea5,0x397509609fe683975096,0x60dbe659905c9608ff6a,0x9b915c9609fe683915c9,0x9608ff6a3915c9609bf6,0x61f945c9609fe683945c,0xc9608ff6a3945c960c7f,0xfe91875c960e7be89875,0x5c960afbe89985c960a7,0xbfe999161d60aefe9198,0x261d608ff68b9161d60a,0x8ff6879261d60aefe919],#[0x41485708ff6939261d60,0xd7b6517248570f795c9,0x99050970b7be99724857,0x70d7e65d9050970f7a5c,0xcb91509709fe68391509,0x97097f69f9150970d7b5,0x65572509708ff6a39150,0x970d7be557250970d7b,0xbe997250970d7be59725,0x50970d5f6557550970b7,0xfe683955097097f6a575,0x55097097f69f95509709,0x9fe68396509708ff6a39,0x965097097f69f9650970,0xd7ee8197509708ff6a3,0x9975097097fe95975097,0x70f5b551725497097fe9,0x919754970d5f65d54549,0x97097fe99975497097fe,0x697945c970b7ee81945c,0xc97097f69b945c97097f,0xf69b955c97097f693955,0x5c97097f693965c97097,0xf9e99725052197f69796,0x750521afde818750521b,0xafde81845c521afde998,0x745c921afde99845c521,0x1f79685745c921b7be81,0x9745c921d7be59745c92,0x21afbe81845c921b7be9,0x99845c921cfbe59845c9,0x121bf9e85945c921afbe],#[0x6a3905d1219fd687905d,0xd1219fd687965d1218ff,0xfe81985d1218ff6a3965,0x5d121cfde85985d1218f,0xff69b90611218ffe9998,0x6611218ff69f90611218,0x8ff69f96611218ff6839,0x9761121afde859761121,0x18ff69b97611218ff683,0x39061d21afbe899061d2,0x218ff69b9061d218ff69,0x839461d21afde859461d,0xd218ff69b9461d218ff6,0x6939661d218ff6839661,0x9719fd68790509718ff,0xd68796509718ff6a3905,0x601428ff6a396509719f,0xfb5c991e0142f6b5d172,0x2e0142cfb65572e0142c,0xafbe9972e0142cfb6597,0x73e0142cf765973e0142,0x28ffe8597e0142cf765a,0x997e01428ffe9597e014,0x42f6b5d172605428ffe9,0x5972e0542cfb5c990e05,0x542afbe9972e0542cfb6,0xe9997e05428ffe8197e0,0xc942f6b5d1905c9428ff,0xb5d1915c9429fb69b905,0x61d428ff6879061d42f6,0xff69b9061d428ff69790,0x161d428ff6839161d428],#[0xc7f65974e01728ff69b9,0x94e0172a7fe9974e0172,0x28ffe9594e01728ffe85,0x194e05728ffe9994e017,0x108ffe9994e05728ffe8,0x97158110ffc5d121581,0x110ffa5c94258110ffc5,0x6994258110fbe5d94258,0x8110efe61d4258110fbe,0xe69d4258110dfe65d425,0x58110bfee9d4258110bf,0x7e5d17258110fbe5d162,0x258110bfee917258110f,0xefee898758110fbe6997,0x9758110dfe6899758110,0xffc591215c110dfee89,0x9425c110ffc509615c11,0x10f7e5d9425c110ffa58,0x99425c110efe619425c1,0x110bfee99425c110bfe6,0x591625c110f7e69d425c,0xc110f7e5d1625c110fbe,0xe699725c110f7e691725,0x48510fed5d16448510f7,0xfd61d6448510fbd5d964,0x448510bfd69d6448510e,0xefd6197448510f7d5d97,0x4258510efde918748510,0xfbd5d94258510ff95c9,0xd4258510efd61d425851,0x10bfd69d4258510dfd65,0xd17258510bfde9d42585],#[0x510bfde917258510f7d5,0x589425c510efde898758,0xc510f7d5d9425c510ff9,0xd699425c510efd619425,0x5c510bfde99425c510bf,0xfe5db9050910fbd59162,0x250910feb5d16250910d,0xefb61d6250910fbb5d96,0x6250910dfb65d6250910,0xbfb69d6250910dfbe5d,0x97250910f7b5d9725091,0x10dfb6597250910efb61,0x997250910dfbe5972509,0x910ebf6197650910bfbe,0x61d7650910dbf6597650,0x910d7f65d7650910e7f,0xf6a57650910aff6a1765,0x50910cff65d86509109f,0xffe9d8650910cffe5d86,0x650910cff61d9650910a,0xcff61f96509109ffe9d9,0x87509109ff69f9650910,0xbfee819750910affe99,0x99750910dfee81975091,0x109ff69b97509109ffe9,0xd17258910fbb59172589,0x910bfbe917258910f7b5,0x65d6458910ebf61d6458,0x8910f3f5d97458910dbf,0xfe919758910d7f65d745,0x5c910e7f619745c9109f,0xfee81945c910d7fe5974],#[0x45c910d7f5db945c910b,0x9ff69b945c910cff61b9,0x875d9109ff693965c910,0xcffe89985d910e7fe89,0x99761910affe91926191,0x10cffe519261d10affe8,0x939261d10affe919261d,0xd10cff65b9261d10aff6,0xe899661d10aff69b9261,0x120ffc5c56150120aff,0xe5d96150120ffa5c9615,0x50120efe61d6150120fb,0xfa5897150120bfe69d61,0x150120f7e5d97150120f,0xffa5d56250120efe6197,0x4158120efe6197550120,0xffa5c94158120ffc5c5,0xd4158120fbe5d9415812,0x20dfe65d4158120efe61,0x917158120ffa50971581,0x120efe6117158120fbe5,0x5517258120ffa5d54258,0x8120fde5d55458120ffa,0xe61d5458120fbe5d9545,0x58120dfe65d5458120ef,0xfe6859758120efe5d584,0x758120dfe6919758120d,0xffc585415c120dfe6959,0x415c120ffa589415c120,0xefe619415c120f7e5d9,0x1615c120ffa509615c12,0x20efe611615c120f7e5d],#[0xd9545c120ffa551625c1,0x120efe619545c120f7e5,0x5c96150520f7e5d5645c,0x520fbd5d96150520ff9,0xd69d6150520efd61d615,0x50520ff95897150520bf,0xfd6197150520f7d5d971,0x250520efb61d6250520e,0xf7b5d97250520bfb69d6,0x7650520efb6197250520,0xaff6a17650520e7f61d,0x17158520ff9509715852,0x20feb5d14258520efd61,0x1d4258520fbb5d942585,0x520dfb65d4258520efb6,0xe9d4258520bfb69d4258,0x8520f7b5d17258520bfb,0xbe917258520efb611725,0x58520f3f5d97458520bf,0xff6a17458520e7f61d74,0x458520ebf5d98458520a,0xaffe9d8458520cff65d8,0x425c520affe918758520,0xf7b5d9425c520feb591,0x9425c520efb619425c52,0x20bfbe99425c520bfb69,0xa1645c520efb611625c5,0x520e7f5d9845c520aff6,0xe91865c520affe99845c,0x920dfbe597550920aff,0xb5d9545c920dfb5db955,0x61120e7f61d7655120f7],#[0xff5db9561120cffe5975,0x761920cffe85985d920c,0xaffe859661d20affe859,0x425c150affe959661d20,0xbfee99425c150f7e5d9,0x1725c150f7e69d425c15,0x50f7e699725c150f7e69,0x597250950f7b5d972509,0x950bfbe997250950dfbe,0x65d7650950ddfe597550,0x950cff61f9650950d7f,0xfe9987509509ff69f965,0x509509ffe999750950af,0x5f5d974549509ff69b97,0x45c950d7fe59745c950f,0x9ff69b945c950d7f5db9,0x9261d509ff693965c950,0xaffe999261d50affe91,0x5215c160affe899661d5,0x60f7e5d1215c160ffc50,0xd5425c160bfee85425c1,0x160bfee95425c160f7e5,0x5d1525c160fde551525c,0x8560efd61d4148560f7e,0xb5cb9150960e7f61d744,0x50960cff61f9150960df,0xffe8597509609ff69f91,0x75c960e7f685875c9609,0xaffe85985c960e7f6918,0x9161d60cff6499161d60,0xebfe999161d60cffe49,0x19261d60affe859261d6],#[0x60aff6879261d60cff65,0xd94148570cff6879261d,0x970f7e5d59050970f7d5,0x69b9150970d7f5db9150,0x970d7fe5975509709ff,0xf69b90509719ff69b955,0x509109ff68396509719f,0xff6998750910eff69d86,0x758910effe998750910e,0xdff6919758520effe918,0xa60000eff6998750950,0xf403540162007c802980,0xda806020298011d007,0x29a8133008f2042601e4,0x1603618193c0be2059e0,0x4088e041281ef00ed207,0x14b20a1104e482580120,0x16c17e40b89059582adc,0x8036f41aea0d2d065c83,0x7b383ca81dae0e6e070,0x127085f041ac20300fba,0x1012b509368486823361,0x428be142209dc84d6c26,0x56142aa615210a72052f,0x66059e42c8e160a0ae10,0xa0bf605ebc2ea216f30b,0x19a10ca18636830e2184,0x5fc1acc0d4d068c433a6,0xc37601b7e0dab86c943,0x872d439061c510e15070,0xf09076a43ad81d240e73,0x9b0fa407c2c3d2e1e440],#[0x20b0103f080543f9a1f,0x444621e610b3884a841f,0xc4845c022ae114388954,0x8eb8470e2360119c88,0x12598920448b4241d11f,0x59712b2894f84a1824da,0xfe26b71337898f44bd42,0xc4f62278a13ac09cc44d,0xa2ac50c6283c140509f8,0x98a6d452ae2925146e8,0xf15838ab5455462a5015,0x2c2d15f28aea057022b4,0xad22d2c16720b29c58be,0x705d122e5717128b7485,0xbf405f262f4b17870bb,0x8910c33c60f8304a1801,0x2718f50c6e0630c31541,0x83347196f0ca8464de32,0x69a034931a200d00c670,0x85c6b9e35921a9f8d408,0xf0dc846dc8369c1b350d,0x1c398e104700837c71ba,0x9a41c9d8e42471ae38a5,0x183aae1d3e0e8fc73ac3,0x77d43bb81dc30ed5076,0xf51c7a2a3c961e2c8f07,0x5d0fa207c6a3df81ecd0,0x51fc68fd6c7e683f0d1f,0x40d420511013c80243fd,0x48e41e920d610590820c,0xe0866042e8215b10a108,0x11158883243e721da90d],#[0x2ef916888a884507225a,0x10237491b088cde46322,0x447d823d311dd08e8447,0x91ba48b6244792148901,0x6d8931e4952249592410,0x812974946c4a0f24f412,0x25d212dc896964b03255,0xcd52657131c4987e4c0d,0xbc4e2c26e7135c09a504,0x49e784eff276693a409c,0x40d8a01e4fdd27d013de,0x92943cca182508f28341,0xb290c94744a354517828,0x5376299194b6ca526524,0x964548b2a2195044a77c,0xe4ab3655692a9095364a,0x15c64ad8c56732b1b157,0xc2515fb0af7457882bab,0x9c2cb5164b4b1b458922,0x85abc2d3a168b0b39c59,0xb7565b792da916cacb60,0x420b9805c832e1d96fcc,0x797874bbec5dae2ead97,0x2f8b97b94bd665e812f2,0x48300b17f64bef65f3e,0xf26126307a182dcc0f46,0xcc532623030f418680c2,0x8ed0c6c26324317e98b2,0x78192ccc8ec642e31f89,0x332919828cb42654e32,0x67fc33cf19d58ce1c66b,0x286690634649a25cd0b4],#[0x28d40069ce34d91a600d,0x1ae24d6ae6b0f35691aa,0x6471b170d8546bf835e3,0xd536c69b540da266ce13,0xa6f00375c1b994dc506d,0xe04c6fe937db9bde8de7,0x588e24a70e838501c1b8,0xe9c900e43271dc38d51c,0x39a81cc78e5c272af393,0x4763a171cf6ce7687382,0xe0753e3a8b9d368e9507,0x4ed4c76743b161d764ea,0xded8eef277313b7f9db3,0x791e2d4f10678303bff1,0xd3ced9e6a4f2ee792f3c,0x7b013d621e9f0f47e7a0,0x8a67c163dec9edecf692,0x68faa47d2b3e771f2c4f,0x1f9e0fc767e143eeb9f6,0xfc99fd84fe487ef23f55,0x1c407aa02e1009e80123,0xe81fa40dea065902b281,0x68282ee4158a09fd046,0x24d0896840341e8a0da1,0x2a16cd0aec8544427321,0x4382a1ac90cd4862d42f,0x8574412a1f1d0f148742,0xa2892a4481a2345113e8,0x114a089fd44daa260d12,0x2f0d17388b3e457022a6,0x9023361194c8c6945faa,0x9471aa37311b348d6846],#[0x8f9247aaa3c611db68ea,0x1b290864824a40051f9e,0xb5241e91a648a4244592,0x24f1126b693294960249,0xa75252b528e0943349fb,0x3c4affa57612b3695694,0x8970f4b7425a812cdc96,0x306a97f84be325e252e9,0x4e9321098cb4c52261c9,0x126969345099eb4cc6a6,0x4dbaa6ce136229ad44d5,0xc9b4e2f270dd37f49ba7,0x989d9a4ea927429399a9,0x13dac9ea44f39278a93b,0x81513fd69fb94fc3a7c2,0xe3a86294284a0e45053a,0x9516328a7d4482a20450,0xa42351f328e4d46c2a31,0xc08a5905293a935148ec,0x254d98a68f5334298d94,0x29e694ee6a74c539829c,0x44a2a1895076a80953e6,0xaf54b3aa4a951daa8c65,0x2aac45543aa8fd53d8a9,0x5766ab8c55ad2aca1560,0x391594eac75560baafc1,0x9ab6855af4ad5356962b,0x574dab94d5c58adfa56e,0xf8a57ac2bc995de8aecd,0x8cb08958262c03d5fa4a,0x5635eb17d58a5ac3e161,0xca7964eeb23a59042c78],#[0xcc2cd996668b30259682,0xe5a462d13d67f8b3ca59,0xb5a75ab52d4e169f6b4b,0xd58b66f5b1ead82d6bb2,0xa16f56b7585b98adba56,0xae2ed70e6b84c5c022df,0xceb2e66572b8b92a5c76,0x75d6aaea3574ccba085,0xabbfb5dceaedd9765cbb,0x7ab0bd105e53af17d785,0xc357d8abe7d5eff2f6d9,0x5300897fb4bf925faaaf,0x60d5b058d8236c0bd603,0x397619730ae984b8c214,0x2ac4ac623d310f587bec,0x58c54c5ed62cd315758a,0x1ecd8e94c7186368319f,0xdab25b5924ac89b640e3,0x1659c32b3d950eca3f64,0xcd45666e332519840cba,0xd86ce7b6709337299b04,0xe1a04acfa667af33c2d9,0x347eda33ad1296870b41,0x9ee34dcda640d2c2693d,0x916a99b53d9a946d4456,0x4d6d26b4535935abb2d5,0xaff0d7b06bbf35d5dae3,0x4fdb1c2d8af6c3936101,0xf3697db42ed9cf6cceb6,0x6e0fb6f31b708db3c6d6,0xd456e89b7359b932dc51,0x9cde706f19b77d9bb5cd],#[0xdbfdcdfb16faf37c2dbd,0x8501c1f0e0a5703f380a,0x43b88a5c3d8e1ba70beb,0x971c8b8d7dc62ee2b971,0xe4d87242b9121c816e3d,0xcd8e62f72f3b9651ca56,0x7dcf02e739736db9aa5c,0x3a321d12ce859740e39f,0x53eba8d5d3aee9797493,0xda75cebad81d65cead07,0xaece476433b125d818eb,0xdd5eee4676ff3b6adda9,0x5df88ef71779a3bbdd,0xbbc535e1def09c781f3c,0x7986bcae9e4e4f21478e,0x4cd7a37bd019e792f36b,0x54f5ed7ad2bd5a1ea56f,0xdee10f6d67b4cbd971ec,0xe009ef8af7937bb0bdcb,0xcb3e539f20cf8a87c253,0x7d713ea95f4baf9ff7c,0xfc4a7e06bef15f710fb4,0xb4efd5f7e80bf311f924,0xe5fd8efe7f7f163f791f,0xbff89ff4aff737f9b3fb,0xaac048e018b007d800f,0xde8156408e203cb01928,0x5044b820740e6a06a502,0xc0105b882bdc14a2099,0xd1e0dd306b78337c18f6,0xdc227a109707e283c241,0xa1681a186898f095a846],#[0xb11b81b44c7a1426087,0xae0b157e263f85f06275,0x62760b713244c00ee140,0xa26301b03403419f85f0,0x17a26382021e86a0685e,0x8f1317c2f8313a86a069,0x84ec1ae26400e057068a,0x5f099205bc2f8307c0d,0x40d81a447e17c189d41b,0xe0d1183613a8360de132,0x20e25c440e7164017f0b,0xa711039c6104fe0f7878,0x15a726393f83de1e0838,0xf3931c0f40e7180ca08,0x43c992e33c4787821038,0x7784f110781b92442d0,0x209203b820e1e0779324,0x79c3c0ef26381ef09e,0x4344d20879323c278882,0x34f26188a01de120f042,0x440800f40ef08e22081,0x84f0f0400f38881de4c7,0x621012b0388a0653263f,0x3c4099230842077931cc,0xa81c91842103bc993e1,0xe84207793240b784f10,0xef26502c05428890784f,0x580a890044f09e1d0840,0x823c2650b40ef26401a8,0xa16b0b03bc993e13c402,0xc389180c784f104901d,0x220c38a1a0b40e716e22],#[0xce220c793220b40e718e,0xf2618ca01de102112c82,0xa0680b784f0b061c440e,0x684804ea1681de4c803,0x8542d03bc986327c2785,0x7416f26481d035e10907,0xc8035e13c28340842750,0x27871444781421a81de4,0xbc25854344d3c98622bc,0x27033193181102003d03,0x28868a8d931807114434,0xd434462077931c1001c0,0x12c23103bc991e13c289,0x841af264820f081290d,0x4c701de13c3c2005c491,0x62f84f0f06a07020421e,0xc0e4c701c0c20d15172,0x1af26478583503bc3820,0xe03bc242006e858964,0xc7f0b06a0702042de4c3,0x481402483a0d09c0cc64,0x3c283f06e2750741af26,0x10a0f23441de4ca02de1,0x1de4cb040017c2428144,0xe10928a2f0e0ba102244,0x7c0743e88f26381e011,0x44350482f5131816025e,0x1144350482f5131c1011,0x9021181e177098e0800e,0x8907c8849dc4c80440b0,0xe0784d793240f01124a2,0xd262a2884e48890784f0],#[0x20221e4c803619c0f062,0x985e0fc222243de1c940,0x28550f81b44c2f0a1668,0xea261644c02142898591,0x40d42d43e8985915c284,0x62850c2d43dc45130663,0xa2617840b343e06d130c,0x1681b46d4c5131e06b88,0xc4c8c2d44c33061942ea,0x38519e04f8350b098821,0x9c5da1613226306f132,0x91616c1e16e261645e14,0x534009e0b60d71026389,0x6a4c713260b7130ca186,0x6485541be142803382c8,0x680b7850c7835c4498e2,0xf0584c09dc1bc4c80ca0,0xc2d6238985110328ca04,0x8334085b0689d09dc4c8,0x2a16c1b60c31f132432d,0xac47130a2206534006bc,0x30cc1816057c4c2d8985,0x98301e18f89866110b71,0xf85ac47130a22616e261,0x1be17c183342dc4c2a8,0x2cd130c2186462618c3,0x6a261644a1f036898611,0x64570a14a89859130085,0xf44c1f0d0350d50fa261,0x70f44c308a15b0d50f70,0x1a7070368bd1324c240d,0xbd130cc20650c0a80272],#[0x13e0d435043898f8068,0x86ac284ec1bc4ca33c28,0x2616450b02885009eb06,0xac1a663898f616c1e1ae,0x587e2615c40ca09c5021,0x32a1ac1a274cc7131b0d,0x7465027435834cc71324,0xd61f0d7130ae20651402,0x28806ec184d41ac4c270,0x5080a0e262820835c4c3,0xe1e5041a09dc4cb83583,0x26282041b60c2b03e46c,0xbe2616c4c1a1810b0a0e,0x98303a86b89866100d02,0x80681b7130ae261ae261,0x984d0b21e0d33384c308,0xb384c308784c278520f0,0x19e1309a2033c2618430,0x1406d8771184c268ae20,0x4d0b2182a3118370985e,0x178370a0fb0984e13098,0x88c101f6130bc2059c26,0x506130bc1b8707d84c26,0xc260f87e020cf0985610,0x1307c3904007c06c382a,0x985012c288400361c13e,0x6c402ac260cc6e020fb0,0x6c4027c260cc6007c0,0x8590e06a98c260f84b0a,0x21a1ba2184c19880b709,0x81ec5b0983e1016e130b,0xd8d613066202fc261643],#[0xfc260f8605f84c2c8703,0x99dc2618440ac67780e0,0x2819de0383f098331b06,0xc1f84c8c1a6770985e10,0x132015104e0361c11d88,0x5021341d8704762306e,0xb098e03f80d87c261585,0xd840ac13f41a1b04745,0xe13709853130783ec26,0x40a614011c9863584c6b,0xcf098550f0683ec260e0,0x331807f01b1184c280a0,0x984f101560fe03623098,0x741d88c260cc6b101370,0x82906e17c26678505183,0x8a01ec2f0106984c1f0d,0x6e13274270107d84c28,0x8650c06802758313a85f,0x1ad83e0208ec4617c263,0xc261984c2f43b0985b10,0x84a1c08d4ee131d0bd0e,0x2e1707d84c158816c262,0x261546c2fc06c46130a2,0x8c26134501be17c1823c,0x20dc3784ccf0803743d8,0xe2585b07c07446130663,0xc1a663098fc0419e130a,0x23c3784c70ca1744ea1b,0x76130b62040b0761f808,0x56221ba1d84c330806e8,0xba2d84c2b880cf0de130,0x4c6e154354c09ee26281],#[0x62ec454009dc450d13dc,0x7114344f713178550de2,0x2713c2644c713e1a484e,0x83fe260d4503dc2b844,0x85042713dc37899601f8,0xc4c503dc1c4288345028,0x20fb898fa1780d88069,0xde262ec5d0a01341d87e,0xd8705ec4c1f09c2b8430,0x7c4c7e03a141a71307c2,0xe262807d0ba0f80d8806,0x8809dc4c6d0bc06c4034,0xd88e260cc7d06c3742d,0x19b1305e2004d0ba0f8,0xa1741f01b11c4c198d62,0x8591742e83e03c4c2c8b,0x4c713e1a4e85d07c0789,0x4c50ca083828a084e274,0xe0b3898ba1f80d88059c,0xe02a67898571380d88d0,0x789857134382be2615c4,0x71380a9d059c4c4e02a7,0x91a931c4c9d0e0af8985,0x2b881548df850a00cc4e,0x6c4023e264f0193bc4c,0x9c4c504a01002e87d07c,0x59c4c2009a1f80d8805,0x4d0fa0f8083ee264701,0x4022e03c4c288c094028,0xa22701d11c4c28881314,0x1d11c4c2889c054ef130,0x4c198bc07447130a2270],#[0xb3898331741b0dd10c,0xe032804e84ee265f01d1,0x511010117d061581f136,0x458761ac4c7e03277898,0xf44587e264028d0608f4,0xd3898a09402e83e0208,0x100cc167131f8082c140,0x8059c4c1a8810815843d,0xf85d07a2380833e263e8,0x1c4c28860d7898570c12,0x5f131b80834e26100408,0x1671314128057100cc1,0xc06c471306a282b06762,0xa011c382b07dc4c7d07,0x28880741b7130ae20250,0xcc4ef130aa449de03c4c,0x6c4c318c06c0d785f060,0xe020b3898a1902483604,0x83e03a2019f1321c1e88,0x82ce2610050920dbc2f,0xc62583e03c4c2b8960f8,0x3b100db898c13c1b3130,0xf01b100b3898de17c183,0x80e88059c4c1a8a01343,0x62618c4e03a238985113,0x1d1161c167131429823,0x421e26884107597b2647,0x89fa1041d66ec98f62ac,0xbc9a4107264fc5b0e87,0xf0789fc1081ce71c990,0x703c4d01939327e281e7,0x81e01ce1dc2410f26568],#[0x8188703d043c983b27e2,0xcc182204007a0779326,0xc3308842c98660d08593,0x502f5930cc219cc2064,0xd930cc261071164c2888,0x361071164c288805030,0xc202b8981ce228c38bc2,0x930a015c381ce228c38c,0xb3c98650c2bf930ca1f,0x82cf261943f2615c2806,0x6194303c083c99340c42,0x287a16077930ca240e72,0xac1f930a21583059e4c3,0xeb13622c5e101fc98510,0x20eb11633080e8dd0b20,0x16037f26194646e85ac5,0xca2051f26194302da15,0x37711e4c281201416793,0x985d100c41681da16164,0x742b87f261804d0ae23c,0x30c01d8a41d646c985d1,0xa1842c83acdd931d0b59,0xcd89d42d83ac98c176c2,0x15c4c0e710e2f0b10174,0x5039c438cc2c413f83d6,0x711e4c27884fe0f58571,0x9c98a05827b930b4240e,0x617c985a11c640ec2c47,0xa0610b7930764fc542d,0xc98630f0b21ab0be4c1a,0x12c2b88c2de4c1a0b617,0x5d3261983c2c47bc985a],#[0x64c33066730b1930cc20,0x866130b388b26144442d,0xb388b26144402818ec9,0x600b00e70be4c2e9571f,0x930ba185142de4c30080,0xce16421623c98341828f,0x40e4c6c2c483c9851102,0x30944b0609e038306162,0x299b1383860310390b79,0xc5d88b13858742d62ec4,0x214cd8ac1c322e42083a,0xd632c458ac2c3a16b196,0xa305bc9860111721041,0x4302de1031866f261806,0xd1828f930ba1f930cc17,0x834180d7840c619bc985,0xc98591019d85c2d623c9,0x5a07410f26a74802c0b9,0xb617c9863142c83485c8,0x66e23c9e1605c285903,0x35e0762019860c2ce4c7,0x9b85e0785ac479306a38,0xc6201a02c83bc9864141,0x141d64c3009c0c157930,0x5ec9908390d5930ba259,0x63060b0a8809a21a41d6,0xc34306013a65d0d60eb2,0xe726382823d03bc9999,0x9854168f03fb0aa710d4,0xb0d11e726201ab0a169c,0x3c34421ab0be4c2d0903,0x8c03a8f03724885ac2f9],#[0x8f0c152c2918c35e4c1f,0xd0310c15207387f27868,0x864c33060800f21af264,0xd5930cc1a1ab2619830a,0x260fc60ae86bc985d110,0xea30e4c60b386908587f,0x41a7264b060baa710d40,0xcac0e726180503603c9a,0x800d40ef26544300c081,0x40781040ef264d0310e0,0x380509a41a7264b0704,0x2081d06bc984a2583020,0x270c9860110d5930ba18,0x85d10cae1a326198432a,0xc2e1ab26168401c86ac9,0xcc180309886bc986612,0xc801c1310d7930cc2f93,0x83e20161ec2e1af260f,0xcc2020045e4c27862142,0x2c1ce4c330808a0d3930,0x74504415e0d7930ba281,0xce4c2c880382bc1af261,0x43503a0829c726381a05,0xc2d0d868173930c1fc2e,0x868170c1640ea1a821e4,0x38c62c9921041f387f27,0xb102ea1641c0fd1bc1a9,0xa1ab2619840340c2c985,0x40ddc98b86ac98660c0e,0xc35e4c1b8401c2e840c3,0x40c34e4c1b8a1041f385,0x302c21c4834985d142e8],#[0x26282c24046a48e930ba,0x806ba4c5e07c06c3840d,0x89713b24f8711c0f80d8,0x4bd0ed2638600bbc144d,0x5d876932430034240275,0xc3060240468a103413b2,0x62c421eb176214cd89c1,0x8dd0c20eb17a16c4589,0xd0a8ed0c589b1162f071,0x8970f6210f58bc1c321e,0x421eb196214cd8ac1c35,0xd0c20eb19a16c458a62c,0x8eec5218b1163307108d,0xf6210f58cc1c2a1ed0a,0xc9828164cf936340d047,0x23c9c99c1c2e0e71161f,0x80401179316a188503ce,0x23930c4160eb10e4c278,0x11e4d8b186770779309e,0x861074289450791ba24b,0x1c862c479305030b5044,0x603d83ac479309e2854c,0x6840510790c793c1c288,0x1c041a59317428293261,0x9880042d59309e2685b1,0x82d5930a826856340d2c,0xeb263d8cc1d64c1d880c,0x8541021220068e210741,0x8d685f260d05d0b83ac9,0x18cee85e03e4c1a0a674,0xe1ec3f01b11a17c9824,0xb0a0a6c3e85049623c9e],#[0x3c9a1e1f42b88049e4e8,0xe4c1b8c0921bc1881ce2,0x1ce4c2a0a0930f685711,0x4049e4e4cb1a16c3e85c,0x504052e23c9e0e076285,0x107bc983414190347261,0xd0ae2380f93068370171,0x1a0da17c9d1a0682029,0xd02c0a0820f588f260a,0x5362307393141001ef26,0x9d0b6230779306836850,0x381d8ba1780b930b4202,0xa1524985d0c14d88f278,0x9851100af0171124c288,0x60a38892617447100a64,0x30a2204c311c07498511,0x60eb11a4c278867780e9,0x9e4c2e8762380e930a22,0xe0362019860c30e4c705,0x87e036201679306a3035,0x64c28880b1105930ba26,0xbc0744034b262f01082,0xc985109827930a21303b,0x1ec2f01d11e4c121203b,0xc113c98501c2083e2016,0xe02e4c288c06a1642041,0x22059e4c2e8813244022,0x147c985d1028f930ba18,0x393180d82e726164401c,0x880341412620f0ea7017,0x3910793068305953be4e,0xe0d3c9a9d05c2059b0b0],#[0x3c83813d85841e4c1a0,0xf0729d17808477261444,0x83a107930582820b0be4,0x52e1f80820f260b0670e,0xc98511380e88b2614440,0x1380e88b261444e02a76,0xe09564c501c082c984f,0x285d5360ddc98c194306,0xb4402cf260dc200a103c,0x11014e0eb0e083c98281,0x939d120fc8d11c05c985,0x4592e16c3d85e0208745,0x2f4468926e2b87d13a23,0xbc0746139d140fc870ba,0xd15a234612e140fd87b0,0x4370ba334468a26e2b87,0x46a4ae930ba329308217,0xb27380c930b4282c240,0x330601780d889261445d,0x38133889261745a1d24c,0x34d26349508324c18080,0xe930b42685009c06c40,0x2685e03a4c2d0ba178,0x40cfe4cb01de4c2884c1,0x4600002687d0b6238082,0x9d0bc0f8083e72628260,0x800009a1f42f01f260fc,0x4290e16be4c310a09811,0xe020d2c98bc0ec98660f,0x1d0ba201a5931742e88,0xc041a5931781d930cc1f,0x3a1744034b262e85d11],#[0x4067a1780c9df260d06e,0x1fc9857140282cf26174,0xba22c3f9361c3f030896,0x212147c985d0c14824d0,0x23009c0742e88b0fe4c1,0x1886d0a10bc985d10130,0x66e4c608810817034f26,0x6d10e4c7009c0742e880,0x7930684007e07c074282,0x2c8809811804d0bc0744,0xf80d930b22f03e0364c,0x931ac6008b2617c4009c,0xab931403e85e07c0420d,0x41ab930823703e020f81,0xe23c982e0683804e07c0,0x100d3c982e1413023008,0x5e07c06c43930663027b,0xfc8009a1780b930b42e8,0x13023000011c3f9305c0,0x9260c0603943a4985b10,0x2c06ba4c40ba101c3c9c,0x15c3e03a234985113440,0x84010206930a21835d26,0xc4030d261444e020d349,0x1c02703e036201ae9319,0xc1041280570e0c34983f,0xa8c1801a833a1d275c98,0x1c9900cdc2c9df274381,0x402500bc0f80e87047a2,0x821037d0fc0744793058,0x4f261a04049e4c340612,0xf01d0fa23c9825280282],#[0x205931413023008e1781,0x141f05db262687e07c04,0xc01380e8707c0b1c98c0,0xb88e2343f01081e4c160,0x1679386e2588f260b01,0xc0f80823d0f621c99362,0x3623c98252812805009,0x3101302300001343f03e,0xe8806b64c50681081659,0x44005066182c98bc0f80,0x7262827b0a0d3c984217,0x887261444e03a201982c,0x3f01d100d7c982c1b80e,0x263f03e03a201ad9315c,0x21781f01d11e15c3860b,0x7938842054b0fe4c1604,0x80823d1161dc99161c16,0x22c3f9304a482500bc0f,0xee4c804c08c02703e03a,0x1c12805e0609b80e88b0,0x26785002743584a08713,0xb068690e212b0a149899,0xc94256158986312cf787,0x10a0b0686ac284ec25c4,0xc62d1482544c30881605,0x141c4c50cb452095130,0x4e08ec4c268b06b0921,0x65e120c085850713140e,0xa142f8714520e13f12e2,0xa1058984e104f0a003c8,0x187a1689588a261385d0,0xb42826a2618c506544c3],#[0x3064251208344c190806,0xe85069c4c208cc4820b1,0x60c85e03c4c338601380,0xd0bc4c2d0a09ac431262,0x2a31184b0985e1402701,0x84c280b848cee130bc20,0x2811b09863140a701b11,0x2f0762026e1309e202ac,0x9ac2b1262611c508f84c,0x126263f01d11c4c28880,0x3f13201468304da22c3b,0xc504a01741f0104da22c,0xc4c2889c0744035059c4,0x761c14846e263701d11,0x898a14c233130c62785f,0x6ac985e0f80e88b0e0b3,0x4e100d58f42d64c318a8,0xb585f2618c7435617c98,0xac2f9309c281d0356110,0x30c62a1ab26178302c86,0x21ab2617840ba6504e19,0x630a0c2d06bc985e140b,0x9a304f0241830b0a072,0x930bc201d83485825793,0xf07b1008f499003c31e,0x81779317e302500ba0f8,0x6298b02eb26203bd0645,0x5930be258a62c0eec989,0x41a28145e4e271762804,0x8c446a0881001e10bc10,0xda17c9863100f685f261,0xe0fc0742d88f26090902],#[0x85b11e4c270e09811804,0x479362c0b8504c08c026,0x2707f260b81f900cec,0x45bc9842158302604600,0x6a1818b593084284ad06,0xc98a0a032b1609564c50,0x17c9b1620307850ca10a,0x619030662b014683d116,0x9a23c9b160583e83f2,0x1a006173c985e1813023,0xb07d060abc985e100e8,0x40284107dc1f808a0f26,0x3b261547d060b3c9d169,0x24b26421d42de0c3206,0x318e09402b83e0fc0744,0x4c989510bc205e09fe4c,0x2804e03c1c11e88b06e,0x1f80e88b07e4c1294094,0x524c2f0809811b85009c,0xf06e168d69309c249163,0x88d79305c2d05a35a4c2,0x30c8440e169e4c310a03,0x4c310764c3104c681759,0x9309c2007b2618830036,0x3c20a34279c98ba168d3,0x261883a3427bc984e101,0x2708473429930c6204ef,0x158d02eb261e85a3564c,0x930a82801d0ba0ec9854,0x3f936340b8600fa1741d,0x742b1af2613850820fac,0x8c02708f260b81a0e0a],#[0x440808d058f26138604c,0x270ba1741829a34e4c50,0x514985e0c14d1ad0be4c,0x9309e249563524c2f081,0x1605a35a4c2f0746826e,0x34e4c2f060890d04ef26,0x91582d70d7935314408c,0x285024082c984f101002,0xde4c140c1943061ab261,0xc34e4c2f060a70d020a2,0x21e130bc1e130ac1783,0xfc2618c3c220cf098431,0x4c2f060cf0de1305e202,0x76142620f6261406145c,0x985e0c28488e26178403,0x9c2585d11c4c270828b8,0x5d11c4c2709617447130,0xb0ab0a09e10034626358,0x60cc5d0ac3f443130662,0x61ec4c228bc0f44028e2,0x85d1161c13f131411d87,0xc4c198fa174471309c26,0x26138408a0bc21e8804e,0x470fa17898521342e88e,0xbf898590dc4685e26138,0x1305e2b8805fc4c27080,0x202fe26164304f62019b,0x660b3898801017f130a4,0x2689a2013f1306a20430,0x9c19b130862387d11c4c,0x1309a2688059c4c27880,0xf03d100cf898ee1f447],#[0xf44587051c4c504a015c,0x30662b1b066c4c1789c0,0xb1b6260bc5e11a1413f1,0x82f08d0bc4c270808ec3,0xb26138403c897c982e86,0xc4e0b621c984e1382b88,0x483c984e1013f939340e,0xb62f40d88b12878583c,0x19b931ac6681b116290f,0x5c98670dc5705e07a04,0xc08c02705b11e4c270fa,0x10407a1a02fd2709c504,0x2907819360ef498da4c3,0x1d26164670fa4c31060d,0x804d261884009c1781b8,0xe2020085e4e1a06215c3,0x86964e138bc17c9a9d04,0x5d1009dc9833140dc0f,0xe4c1391c174439309c27,0xc4182604601382b87d11,0x5e07a2019d931803d930,0x743b0a12bc985d1000f0,0x7a0784033726305ef261,0x98352340b930ce1804e0,0xc404c08c02681e07c23c,0xc234984f1381f08d2613,0xa013e0685ea261846e07,0x270b035c1d1ba2785890,0xd85711c4c270c0cd4f05,0x6d8509dc4d4e9027b06,0x5b898bb0a43059b0685b,0xa86ac1f13c2c58991308],#[0x181a21b41a15429033b0,0x4e1a0689e0b361789863,0x999e180b60db0ae23898,0xc3085d1419e0d71185b8,0x60c2f7130ba3385131c4,0x1ae170b713340360d30a,0xd13085b898ca09a3033c,0x38570785b898330aa389,0xc1b850b2193898632032,0x5b06b83e2619060840dd,0xc14e0685ea2618460340,0x70b035c1d17a2786890a,0x85331c4c290c0f94f04e,0x6d850a5c4d4e9027b06d,0xac1e1ae265059b0686b0,0x483641a1381f236b0a85,0x85d827333834cc713c34,0x835c3e1ae26678633c0f,0x68350d71333c138807d,0xd3061878986014510a0b,0x4c271228b8985d0c2260,0x2c0a213d069c2e0d141c,0x145041a13bc4c6504d18,0x9d0bc382ac1a17b09861,0x9861142b05307d837099,0xb06e130c2382ac1f84c1,0x677098611cce82a05017,0x260f82f0c14027833c1a,0xfc260cc2a88c101560fc,0x99eb0b84dc460dc2e4e0,0xc1e13c1aa7493400d013,0x4f0b976781f04eb0a85e],#[0x2a83404761506d834378,0x5ec1a1bc27834c84e868,0x1a59e50809c11a49b0a8,0x1ac2e0dc2ee230984e1a,0x173011b88c1b84f0b99e,0x9a130c4385b0783709e,0x13c2e680634468028850,0xb823c261546046e1706e,0x706e1333186c90c8e170,0x8354e920cc9202733d61,0xecf0330a56150dd83c27,0x8dac2a0d42f60f09e1b2,0x278370d940da13924046,0x6ec920a433c08ccc998c,0x9208dc3e0dc3784ccf0c,0x609a130cce0dc266630d,0x387a1b27b89b9d142b85,0x4301ee1b261c471309e3,0x9304c1ee1ba14cef130a,0x6c3613c9e067a158d713,0x67a15c4587e2609c663,0xc7066e224c71313dc346,0x341ee1b61dc4685e2609,0x265c1ee1ba14cef1309c,0x2824f03e84fa158b588e,0x31623898271d8bb0de15,0x8e2627b86920ef86e851,0x84e1a1009d07c09dc3d8,0x8999d2a0f70dd0a28389,0x11709c0f89b68522da0f,0x5d899131c4ccef0d201b,0x148d683e26674b44e0f8],#[0xc30342364342a852067a,0xc64033e1ba14cef1309,0xe5249b02303dc2b42f13,0x47a16c3d8804fc4f868,0x36047c2b42b88e261389,0x1b88a2dc4d4f1345e868,0xf89936228bd0d06dc281,0x148703d1381f685711a0,0x762b1b61a15411c99e26,0xae272788046e2386f131,0x84e198db0d0aa08ec3b1,0xc3f132811f0d71027b89,0x69e0aa0cf42f01b11a0d,0xc3683b1127b8984e1527,0x9c309e61ba16c471309,0x131762823e1ba16c4713,0x204de26180304762386f,0x26283868c26026f130ba,0x30c3c4c300c0cdc2c98e,0x88509bc4c3008c6d86c8,0x6174413027430f130ba2,0x70a0a389f0d204284de2,0x5ee261748047a0f43d88,0x985e118bb0d90bc2a418,0xec2ca0e26138610a1778,0x6145071353bc34613da0,0x6c08ec2b16e27280b067,0xe1a402c04ac5d86b046,0x8c0d45602370f617898a,0x2a8c08ec3828e2628386,0x4c318e191c2a98e260cc,0xd0d840c9c2801f85047c],#[0xb11c4c11c361ac1f1307,0x9eb0786819f131427f85,0x1844b07869c2f1306629,0x46154cc713242af130c8,0x30aa30640c1615c2b840,0xf130c22d830a66178983,0xcd997c1c64c500608ec3,0xd107388b27842cb91840,0xf840cee0eb262a202404,0x4848390d593c2165c732,0x97b1467708593c1c3a2c,0x2a0eb118418c59314cd9,0x2166c7337842c9e0e33a,0x30ca1a2c46e8390b593c,0x37459a16c98651c2bb9,0x1999bc2c64c300c85907,0x1428a0e0bb64c300b838,0x930ba260e0b2a76c985d,0x590bb64c320a0cc305,0x89fb8541d64f0b59b203,0xb2033216b26180443c47,0x680cd1721041d64f0b59,0x423ce730b58572616864,0x58c9860182885d726180,0x764c2e866102d0513398,0xb40c2885db261805a0,0xf0b39c1c3305d0c964c3,0xe4c318f0d21741081ce4,0xc6190906ce29c2864c1c,0x1101cf86f09e0b077800,0x8c0f1c2864c1ce4c318e,0x5c1c0f8cbe1a32617460],#[0x4c300a15d0705db26180,0xc176c9860130705953b6,0x268e1507593c3565c807,0x8a0cc86ac985d190f11e,0x721041d64f0d59721075,0x2a61a72617452680f91,0xd142840eb26198300b46,0x8660c0204108186ac985,0x1649771124c2e91039c9,0x5ccec930ba3b2061c0d0,0x325e4985d220883ee1c2,0x927c38824808d9031a92,0x60181602319225c4dc91,0x98601d87033936c62498,0xc301104419f0e1366764,0x2124046c618b49193724,0x59a4c300a0b0306930ba,0x1a1c67749860168705d0,0x4c300a0b02ee930c0205,0x20b349860141a83333ba,0x70b26e49b0e92e405dd2,0xe92726e4b928909231e,0x7697211212463c08d883,0x472442885a91e711a4e8,0x351e52e0d2c2e93a1ca7,0x1c4f017100d349d85d2e,0xa5f45434a3d6154ee93a,0xa0d1c4693a1da5c6536,0x2e8ae228769323da5c5b,0x4ec46971c8768a0a3a4c,0x64834b8a0b9c290e069a,0x245a4c2e86615c2d0ed2],#[0x1a259a5ec2e930ba468a,0xd88069a4f4b8e108901,0x14bd0e53ba4c80476178,0x4394ee93328f03e06944,0xd4b82ed150d024823a21,0x8dc4697d264b85a3ca6,0x7c06c4385d260d74b90,0x823d43b49999d363023e,0x29b07f61749d0e53a392,0x9210e231a4ec2e9b228f,0x148c693a1da6c883c4dc,0x74388f693148f1242776,0x70a43b49d18d364b87d3,0x3fd27a6c823c4901992e,0x9a9d2011904b0bc06c38,0x85a3c0cc1fd1053743b4,0x4df4d8a08dc3e9bd264b,0x1d64d0f59c1811840d26,0x7c1d64e0f39d1414b87c,0x4c300a14432d930c0238,0xf672c9a2e17018510cba,0x406e1ec9b9d85c202670,0x30b588058e4c47260b03,0x7058e4c4c3561c163931,0x9dc2561789863170d58,0xc4041c24e1f0d19ee263,0x8850583424868cf71309,0x5069c2e12141c4c27102,0x834277898ca09a305814,0x1ee25a14cef1309c30a0,0x82770f6238989ee244c,0xf42f13141c4888402742],#[0x44e8e29e1a0f09904ee1,0xa6778984e1413387a25,0x604d61d8d71393c4712d,0x38813dc4c270cc718904,0xf146d0bc4c318a09b89,0x1413712d0b6238984e18,0x130c23026b11c4b898bb,0x7130ba205009f848cee,0x2c28a0e26a77890b6145,0x2b013387b0bc4c507122,0x4d61c14713141c48606a,0x230d11829826e2618450,0x4c290e14cc2d83e2609a,0x217460a6615c1c4604dc,0xb2617443061802f1930c,0x84c34e4f0b19e14c2861,0x678482ca72c2b930c629,0xbc64c2a05d170b393c34,0x80a22882ed930c229830,0x5e92216647c930c2174,0x330610ba18f4985e1830,0x804d82771027ac9f1620,0x59164249eb2618c40688,0xb393066388413dc5ac98,0xdc98631c42685d076238,0x18c2e94125c53850c9a0,0x825844f0de1141f82f00,0x30c65688a2c0b1c98817,0x6c08ec558570a191c1d9,0x986d628c7d930c834498,0x836f0be0c2a859b26544,0x2cb930c6286409362831],#[0x8c1f800c6174b09fe14,0x8458670c616c2384b04e,0x5424836308166c1b930c,0x1c1f80b8ab06e4c160e1,0xd0d20c30c930b21805d1,0x64f0b0408d40e7270b82,0xc6ac98bb124231ab26c7,0x53471c3d1ab26a786e03,0x89f1b2380d93e342ec40,0xb8507629c11b87b0227b,0xc4d8319008ec3f1be262,0xc64949046e1341b8053,0xa5249b023709a0dc029e,0x23443741855066e1c70a,0xcb0aae1429698066291b,0x28ba051c3b45385d1208,0xca329e0c6305a1961246,0x13c04da0]]
set_option maxRecDepth 16000 in
def g255H10 := limbs80 #[#[0x30e8253800040280200,0x5a13028080c00028003a,0x54000800804444530008,0x200442160101400e3098,0xd1600448110000400090,0xc2f080d80c1a02000324,0xa120180c0000010580,0x2f0061220050aa024806,0xbb48520e040000f4719,0x90f1a86e2f000c00a1f,0x1e3116000180302004,0x3c021600078ca6317800,0x18102051060305405000,0x6148252a0d0292416020,0x81e0301010000d808003,0x42e2209a7c181a000326,0x1c08320981416000002,0x31a0c180015000443200,0x33a80002ba320005a07,0x40c1180000060001450,0xf252021884800010d084,0xb038061d0f914080a043,0x708008223d0a00024021,0x51780b030280b82400d,0x810131d1781e061a8180,0xf0604c3c98802001fbc,0x18140ad70403074ba21,0x1c3c0782603130000604,0x8c0018ae00a020489464,0xfc0cea0291e0400291ad,0xd13412405fb001e03704,0xa080086e060025d0e007],#[0x87604ccc023323010006,0x124e1cb64042b3b008e,0x41f185fe949c00040200,0xc6e4000105e5c8df48a8,0x60bb8551429e1795d347,0x811922fa056400024459,0x83e7a2fc000181dd65db,0x671733c9a5d2079e9483,0x74b491442a3a6340001,0x942ac311824c6656452d,0x225df0463d0e58048,0x48a06b8a0f5842cd4cc,0x3c041c3a00003c92c,0x4494061942dc000103b8,0x429a4088924800000000,0x366c3e748b772d33a,0xf3c201d8e4c7a16631bc,0xc3b7c11e0596880b6484,0x9325e02468621451c120,0x946c0002073b87d501c4,0xb224c58e37f0819b52cd,0x276144c3c8869155e151,0xc1ad190800008018251a,0x44f63717886d02daa839,0x920f263e093a323e,0x41a2c4f324a2a6b1c0fc,0xa6b7e0bca514c6037747,0xa7820b43b380749488,0x85c54214000108440002,0x2e8c4130db3bb,0xc4eea59ad34b65688480,0x4a05084d14e74638180],#[0x6115435862aac85bd1fa,0xb3ac041403489384e173,0xc17727fe071c538c98fc,0x453091c9d46a46700001,0x24b2a72c0001f7240003,0x91c6b74247a1e8bf3720,0x2b2c80001a768487f,0x2e1ce88a442b0,0x7c7252ac2c2216b04a8,0x27900003f7b6c290e5cc,0x475a641a21c811b91114,0xc014c19321c14512c76c,0x608883c087dd24b80000,0x60cca55b24ab426ed4da,0x592ab760e3d2e589c687,0x861ce33800010045666e,0xc7a8c2e0000092f004b2,0xc3f864cc022c0002a55d,0x837000005520000185d3,0xb3cd08829917869608b0,0x9597c71345b0c2180003,0x186591808000004b8,0xd0b3409ea7522264a0d0,0xc4680002882926100440,0x2be050342ca5887a450,0x411860de79c457d724a,0xa2a703a5a268000145ef,0x76ea14f4e631c549c0b5,0x433081cc91a9414db6b4,0x87215739616d578664d5,0xdf984642afe60776d0,0xc0ac0003e79400004653],#[0x7400003693245228803,0x86340003624e2325068b,0x15d0a62e850462566432,0x37e82372c92217d494a2,0x819fc5366892e29d,0xa00c0389c0f245f5a08c,0x268c9d533053d5466,0x83cf9058400d439a3268,0xb267088ec82dc73f545c,0x357bf24e8901c6e3818a,0x64d89306c4c4484c01d4,0x48979504c4857904053b,0xe7ec4563c570d29bd16b,0x4231c8e70621e02c2623,0xa016c69f1799e754489b,0x95da68a9a323d8dc05ab,0x45e3c197462642f74336,0x833dc2c78392462be8ba,0x83d11024a62583dc4406,0x53f896b6434105acd93e,0x6df116c67c7d0da088a,0xc51a408c07198733847a,0x6fd1636c8b79881a5f3,0xc27e0677439f05d420e1,0x203552594a731c05b,0xe09d678a48cf92fc6018,0xc12d811491d077eca05b,0x16e8517947cb8866c256,0x4ae02b80294f45c00d0,0x64fa4775c3ac20998133,0x2d1c559a85e50d5c3d9,0x3e48971ff803dd336],#[0x84e8c59914fc16e684e4,0xc6e8000195ac1022c91d,0xa4e8e6d513bac2d502b4,0x6564625aa10c65926411,0x17f43bf824013c3930b,0x95d7530248ead75281b1,0x1cbf92041689508c157,0x436064a648904517c409,0x823fa562c38d489cd5e3,0xc62d065f08d5e709a030,0x1754a1e608a396634027,0xd340f736c31ec472080c,0x875dc8acd60a4810e1d4,0xc4b7a628e03f80954575,0xd62901060203e10b8070,0x8066d49783ed857b25ca,0xa0eaa006507c900066da,0xc028a51ff469493fd1a7,0x881bc37f8735287863cc,0x66dc98886483e61ce49b,0xc6f843c7e071a2714475,0x434ce494918692e6c656,0x486127cbc74d686fd5aa,0x890893f2622150e30006,0x80e1826b967c81110606,0x41ef08c2953965b16427,0xc48d90c483a8e26e878d,0xc27b8140e73ec0f8f254,0x485748d986d807feb577,0x13cd479b852788429295,0xe15c44d1a49d52e88030,0xe777816ca7df87b0d37e],#[0xe250478705402244c2cd,0xc8492075d47425b8870a,0xc60908be403a146143c8,0x723b456d000846b356fa,0xa8d265485ef46444de,0x55592531830f0171133c,0x87616535c82015260324,0x87ea562ef222647ee8e0,0x900644360457c6f3e25f,0x548fc44e654b0754076b,0xa5af028846caa7d68011,0xe8c3e6f60135406ea4bd,0x569a463f44fba0fe61f5,0x670ec81fc32e88372083,0xe7d2c7bd816337c00001,0x441f40780109108f7251,0xe60e03f480ca86d5468e,0x8397d1c1083e260a07f5,0x6084d6b15484,0x952c0703a5a00492a704,0x8853828481ffa5fe51bc,0x91b287b4b244d068a547,0xc747458208380000639f,0x623a72c4c6a866b80002,0x63b486a6a414842445a4,0x609402f10275a50cd0f1,0x63ca41d0809a413d11e0,0x28875331e3bbf1dd091b,0x481558b4725f6929f70c,0x3476f5f91c00019575,0x270412a44a40003f701,0x23a9c24a05e990356662],#[0x89300000000000cdc5a3,0x51ccc59f3705844a5535,0x58c74091157e402dc51c,0x191821bdc3ff62d4c7c3,0x58a602624300f1fae7fa,0x3870f408791fc0003,0xc1c00001e86b404cc8c4,0x13205696830a054c6541,0x48fa2619581f40a00000,0x8546d1d690a351e80000,0x28381560d88ef,0xe60288cab28c000025c4,0x38205e5d42864d20a,0x15298790c386c49ac0d8,0xc184992e206081e30613,0xc6c5983c0003c2800422,0xa1e8e64e86afa0a28179,0xe510846d86c0d502e249,0x87171424d41fe5c2a8cc,0x82e5856862ae005fc8f1,0x92e2203a0167d85d0001,0x26bc949206ee01b5d1ee,0x62a3c061b7e7a7f1c0f4,0x5938c32a2329b2894234,0xc14b77fb58db92dc0003,0x961042e9821f8305c5ca,0x52020323279b50312477,0x223f65ea055c113ad632,0x1793c1a4472dc36c4876,0x24200000000093ab293e,0xd58288b8c7ef34fc0001,0xd4a68100923d87ba18d5],#[0x37c40001e0674054a3ac,0xd3ad015ca03446314704,0xc66c82469028c8e34069,0xc10e852ac34585b7c5dd,0xa1236639d6a283520831,0xe6472765a5efc26506d3,0x7cf658e86935392c661,0x81bfd06c000340815145,0xc67ec936e669c2130228,0x977d512033e98022f75d,0x8250000292ec012720ed,0x4644a87da6cf36ede7ba,0x225108280c7c1e830b6,0xa48d48fe675e8314,0x487bc31a90ee03e3657c,0xa6ad86f6c4d800029422,0xb24342a46803271bb75b,0x6203252cf235e7101913,0xc4c824d3c7aea5230643,0x87da156377c800000002,0xa8dc0000815a3504d1a0,0xd05f02fc0003652728db,0x440142aa20b4915e7501,0xa74f85be8804e47824dd,0x947277bbc925447c042b,0x428c81f9450fc43145fb,0x904a4f3e59c0001d091,0xd16502200002801ec766,0x96b80002614c00028447,0x446400000001277a7711,0x14648000365a567ce,0x92d6b90d058b51e58698],#[0xc6cc54d6232dc40ed6bc,0xe7d8f8000002c45ce78e,0x62b40003a582825d53c8,0xc35d13b16260a8b2c7f2,0x2299e2188590049c44e1,0x55df0782e5be07d3e493,0xb2daa4cb40be66f015be,0x8665284a472a863b8258,0x615c07dc20c2011b77a,0x25f842fa81e6a4ef8913,0xe8ac288ea6fa066bc0e6,0xb259f7cce1dc64ac646c,0x961646a1264af6f293e2,0xe0d405db24c1b3bc0003,0xc77247e4c0c180b3478a,0x15cc557805f1890df260,0x5c1c7a705874152a212,0x62f444cc6897e4e6a447,0x8682721890b4000263e3,0xd605e7be81a80001b2f8,0x4873a871e66792120826,0x40d4629411dc03384379,0xa2905433a7f6c64d33b4,0x977697ff1708e78244d7,0x44bda0dc000346b6793e,0x44530238961b03651693,0xf7b2437547e083f2676d,0xe1d000011807265c64b5,0x9280003931676e2e586,0xa841c79711f7d50c0000,0x604ac1b9086b67ae6614,0xf2f437f7144504195765],#[0x6044000088f666fc80eb,0x43d53020920400028724,0x46bed874e4e101f4843b,0xe00b850be02b043e018f,0x3e884fe2051e0dbd1f1,0xc556f3ab200311d805cf,0x5019332351c5b80003,0x3436a636d77804779,0x753c8d3e54f80b852d0,0x4139e0c1a83c0001c7fb,0xd2438146867982ef40ee,0x877e2643e5099935]]
set_option maxRecDepth 16000 in
def g255D11 := limbs80 #[#[0xdd2c4b0241fa94250120,0xbcbaae0a877a5c970483,0x5ae8b9285cf9765c160e,0x8b8ac0887fc48560443b,0x304b0221ef96258110ff,0xc3ac0887be5d9604437f,0x42b82217f99758110dfc,0x92e0887fc58570443fe2,0xcb8221bf9825c110efcb,0x242886fe61970443bf2e,0x90a21fe57248510ff2b1,0x42885fd651214437eb08,0xa217f59648510dfac32,0x2885fd65d214437eb0e9,0xa21ef57658510dfac12c,0x885fd65d614437eb0eb0,0x21df5765c510dfac12e2,0x85fee41424437eb0cb8a,0x1bed82589109fecc2848,0x6fb609724427fb30b122,0x3ff94609109fecc2e488,0xffe5d824427ff2cc1221,0xfd875d910d7ec32ec884,0xfe49864427fb30bb2219,0xf9261d109ffcbb0c884f,0x549404827ff2cc3a213f,0x7250120ff4b1280907fa,0xcd40483fb2e6a0241fe9,0x750120dfcc3280907f69,0x960483fd284b0241bf98,0x58120ff4b92c0907fa54,0x60483fb4e6b0241fd973],#[0x8120dfcc22c0907be591,0x4837f30eb0241ef9765,0x120ff4a12e0905fe65d6,0x483fd2c4b8241fe9525c,0x20dfcc22e09077e5d170,0x837f30ab8241df9755c1,0xdfcc32e09077e5d9704,0x3f9ce6a1241fcd735092,0xfd6ba284907eb5914248,0xfdf2aa12417ed9550920,0xf6cb284906fb61942482,0xdb0ea12417ef9650920b,0x7cba84905fb65d424837,0xaeaa9241f6d5454920bf,0xcbaa4906fb61d52483ed,0xe6b1241fcd7358920bf6,0xa2e4906fb61d62483f9c,0x8b9241bed845c920ef6b,0xae4906fb61572482fdf2,0xb9241ded765c920bf7ca,0xe6905fbe59724837db0c,0x9a41bdd865cd20deec22,0x8906f761a734837bb093,0x2413fd9855120dbec2aa,0x9067f61d744827fb30b2,0x413ff91611209fecc2e8,0x4ffe59844827ff2ac22,0x1b7d855d5209ffcbb089,0x4ffe51854827fb30baa4,0x3ff97615209ffcb30a90,0xff661764833fb0ebb241,0xff94619209ffc8b0c904],#[0xfe45874827ff2ec32413,0xf9561d209ffca30e904f,0x549705427ff2cc3a413f,0x765c150efcb92e0a87de,0xc952542efb2aa12a1df9,0x754950dbec3aa4a87db5,0x9875427ff24c3aa177d9,0x5c160efcb92e0b04ffe5,0x875833fb0eb92c1df975,0x85709ffc930eb04ffe45,0x25c3bdae4a12e1ded724,0x970ef6b92a4b857f65d4,0x5c2bfb2ea92e1d7d7554,0x70affcaae4b857fe5172,0x87fcae4a0a435ff965c9,0x1dfac22e290efd61d414,0x77db08b9243ded745c92,0x9fecc2e890dfbe597248,0x7ff2cc22433ff9061121,0xffc830e90cffe5d84486,0xff2cc3a433ff9461d219,0x6b9700a14ff6478050a7,0xce7c0285bdd73e0142df,0xcb700a14ff6578050b7b,0x21c0a853fd97e01429fe,0xb702a16fb5cb8150a7fb,0xb92853fd97e05429fec,0xb0ea14ffe418750afdf2,0xc3a853fd90e1d429ffc8,0xb94ff647805ca7fb23,0x2e53fd94e0172cfeba7,0x2b94ff65b805ca7fb2bc],#[0xae53fd94e05729fec870,0xb94ff643845ca7fb2dc0,0x21ff942581109fec8f08,0x87fe50970443ff2e4b02,0x1ff56448510ffcb12e08,0x7fd5d921443feae890a2,0xff57258510ffaa12c288,0xfd58971443fea84b8a21,0xed6250910ffac8a84887,0xf61942443fdae4a1221f,0xf9650910bfecb284886f,0x65d424437fb0ea12217f,0x9850910bffcba84885ff,0x9162443fdae4b1221bfd,0x658910dfec22c4887bf5,0xd624437fb0eb1221efd7,0x5c910ffac8ae4885ff65,0x724437fb08b9221dfd74,0xc910efebb2e4885ffe51,0x2442fff2cb9221bfd865,0x910dfeca304886ff6617,0x4437fb2cc1221bfd7660,0x10dfec930c886ff65d82,0x437fb24c3a21bfd97619,0xdfecb30e886ffe49874,0x3ff2c2a0241bff9661d1,0xffcbaa80907fe5c54048,0xff282b0241ff97650120,0xfcaa2c0907fe5c560483,0xf2eab0241ff97458120f,0xcb0ae0907fe50570483f,0x2c8b8241ff9545c120ff],#[0xb8a82907fd58541483ff,0xe4a0a41fed6250520ffa,0xa282907ef59141483fda,0xca0a41bfd8650520fdeb,0xa82906ff61d41482ffb2,0xb0a41ff57158520bfecb,0xc2907fb5c961483fda84,0xa41efd7658520dfec22,0x2905ff65d614837fb0eb,0xa41fed625c520ff6a12e,0x9077f5d9714837fb08b8,0x41fed9150920dfec32e2,0x7fb65542483fdaeaa12,0x1fed9650920ff6bb2849,0x7fb5d152483fdb2ea124,0xfed7458920ff6bb2a490,0xfb55172483fdb22b9241,0xed945c920ff6b22e4907,0xb65972483fdb2ab9241f,0xd649cd20feeb22e6907f,0x5d554483f7ae8aa241fd,0x9755120dfec3aa8907df,0x41744837fb0eb22417fd,0x25d120bffc8ae8907fe6,0x5744837fb0aba241fed9,0x5d120efebb2e8905ffe5,0x74482fff2cba241bfd86,0x1120dfec8b08906ff661,0x44837fb2ac2241bfd756,0x120dfecb308906ff5d98,0x4837fb28c2a41bfd9761,0x20dfecb30a906ff5d985],#[0x837fb22c3241bfd97615,0xdfecbb0c906ff651864,0x37fb28c3a41bfd9161d2,0xdfecb30e906ff6558748,0xfdae4a12a1ff9425c150,0xbecaa84a87df5d542543,0xfb0ea12a17ff9650950f,0xfcba84a85ff65d425437,0xae8a92a1bfd9850950bf,0xba2e4a87df5d952543ef,0x2ab92a17ff945c950efe,0xb2e4a877f5d972543efb,0x4c3aa1bfd985c950bffc,0xae0b06ff659875437fb2,0xb82c1ff9425c160ffc90,0x42b07fd50521583ff2a4,0xac1fed7248560ffab8a,0x2b06ff61d21582ffb289,0x2c1ff99050960bfecba4,0xb07fb5c942582fff22a1,0xc1fde7350960feeb9a84,0x5ff65d425837fb0ea12,0x1bfd9850960bffcba84b,0x5ffe4572583ff320b92c,0x7ff945c960efeba2e4b0,0xff645875837fb30b92c1,0xfd9261d60dffc8b0eb06,0xd505215c37ff24c3ac1b,0xd9448570efeba242b87f,0x641425c3bfaec90ae17f,0x7550970bffc8a84b87fe,0x55425c2ffb2aa12e1dfd],#[0x650970efebb284b85ffe,0x1425c3bfb2ea12e17ff9,0x54970fbeaa2a4b86ff66,0x725c3bfb22b92e1dfd74,0xc970efecaae4b877f651,0x2487fdb20b9243dfd965,0x121ff6cb2e490ffb6517,0x487feb22ba2437ff905d,0x21dfecc2e890dffe5974,0x877fb2cc2243bfd90611,0x1dfec830e90eff65d844,0x77fb2cc3a43bfd9461d2,0xffac8a84b8dffe41425c,0x7fb30a12e37ff9650971,0xf6b9300a16ff6058050b,0xbce6c0285fdd7360142f,0xec3300a16ff6158050bf,0xae4c0a85bfd8760142df,0xc82e4a16ff61d8150bfd,0x20c3a85fed915c942ff6,0x830ea15ffe458750afff,0x2c3a85bff9061d42dfec,0xb00b96ffe458750b7fb2,0xc02e5dfd7460172dfec0,0xb96ff615805cb7fb08,0xae5dfd7460572dfec33,0x8b95ffe41845cb7fb08c,0x221ffd7650910bffc8b0,0x887ff65d42443ffb2ca1,0x21ffd945c910ffeba2c4,0x7ff5d941483ffb2cb92,0x1ffd645c520ffeba2c29],#[0x7ff5d942543ffaecaa24,0xffd9750950ffecb284a8,0xff65972543ffb28b92a1,0xfd425c560ffeba242b07,0xf659425c7ffb20a12e3f,0x980072004c002600007f,0x5b0135011400ee00be00,0x1401f301cd01a2018101,0xc8029d027c025b023502,0x8603560330030a02e902,0x3f041e03f303d203ac03,0x1104e104c0049a046a04,0xfc05db059c0571053205,0xce069e067d0657063105,0x9607700754072e06f906,0x4a082e080307e207c107,0x808e708bc0891086608,0xb7098c096b094f093309,0x750a590a2e0a0309d809,0x2e0b0d0aec0ac10a960a,0xf10bcb0ba50b7f0b4f0b,0xcd0c9d0c680c470c1c0b,0x950d740d530d1e0cee0c,0x350e190dfd0dd70db10d,0x70ee60ec50e900e600e,0xca0f9a0f790f490f230f,0xc41085105a102a0ffa0f,0xc811ac118b114c111210,0x81125b1226120011e411,0x53133212f812c812a712,0xe913cd13b11390136f13,0x9814721451142b140a13],#[0x421526150514e414b914,0x1415e915be158e156d15,0xcd16ac1690165b163016,0x7217511730171416f316,0x21180517df17b4179317,0xe418c318a2187c185618,0x931972194c1926190518,0x3d1a2119f619da19b419,0xf61ac61aa01a751a591a,0xaa1b841b631b421b261a,0x541c331c171bf61bd51b,0x121ce21cad1c8c1c701c,0xc61da51d841d631d421d,0x9d1e7c1e561e2b1df61d,0x9c1f7b1f461efd1ecd1e,0x8c205c203120151fdb1f,0x4f211a20ea20c920ad20,0xd21dd21c121a0217021,0xe922c822a2227c225b22,0xc5239a236f233f231922,0x8324672446241623e623,0x23250224e124c5249f24,0xb9259d257c2565254425,0x4f2638261c25fb25d525,0xe526c926a82687266b26,0xb2277d27522727270126,0x8928682842280827d327,0x5b2930290f28da28b928,0xa29ee29c829a7298129,0xa02a842a682a472a262a,0x452b292b0d2aec2ac62a,0xcc2bb02b942b782b5c2b],#[0x712c5a2c392c0e2bf22b,0x112ceb2cca2cae2c8d2c,0xe82dc22d972d6c2d412d,0xba2e8f2e642e392e182d,0x7d2f572f312f102ee52e,0x4f302e30032fd32fa82f,0x3a310a30ee30b4307030,0xee31cd31b13181315b31,0xbb32953265323a321931,0x5b333a331432f832d732,0xe733c633aa338e337233,0xaf348934593429340333,0x5e3533351234f134d534,0x1c360535d035a5358935,0xda36b9369d3677365136,0x8437633738371736f636,0x2e380d37e237c137a037,0xce38ad3887386b384f38,0x6e39523931390b38ef38,0x2c39fc39d639ab398f39,0xe03ac43a943a733a523a,0x8f3b6e3b483b1d3b013a,0x343c133bf73bd63bb53b,0xe33cbd3c9c3c7b3c5a3c,0x8d3d763d503d2a3d043c,0x283e0c3deb3dca3da93d,0xe13ea73e863e603e443e,0xa43f833f533f323f023e,0x5d4032400c3ff03fca3f,0x2540ff40de40ae407e40,0x3820077263c16c414b41,0xb030077263f080f711c],#[0xfc2834077263f09c470a,0x60d038092263f081070,0xf060e835c982c3f0fc2f,0x1f0fc08400f7264f09c2,0x6a1f0b226380a117090,0x606a370b2263215c470a,0x11c282d06931898fc2f0,0xe141581c3342d898f857,0x470bc182d0693b898c06,0xd81a19f0bc18350b626,0xc0ef0bc1c1a0b035898e,0x226370fc281a87c34898,0xd41b898fc2f0606a2f0d,0x33435898dc3f0a503060,0x60d41a4ee26301a1581c,0x61f06c0b4358991c2f0,0x1f068c24c426301bc2f,0x384007b102f41b098d05,0x63c1416822068b307c26,0x264c1417822078b306c2,0x110570a1181a0b86d07c,0x87007c140bc1a30c263f,0x3035c28660683707c263,0xf09902181e0dc1a2f426,0x2630560781b050cc8742,0xc2f0991c2f060bc1a4ec,0x6c26483411f0bc181a0d,0x3f0a427061182e0d8930,0x630560781a3321d0dc26,0x370993c2f060dc1a4ec2,0x8c0b81bc2f061186c8b4,0x76266615c470e8693d89],#[0x5e140400f42d07808b21,0x8521a2b93189901785a1,0x543e022be2660560781d,0xc1c06e1b0560400b41e1,0xe26501e1581c28d11898,0x8841580e02d0780d1028,0x501003b0a2de26158e21,0x85010c380a33626158f8,0x26480e02b1033626158d,0x2e0b70bc187c1b21a4ee,0x83419f0bc1a1a4ee2640,0x3e03c2f074406d89940d,0xc18af8986c389211e154,0xbc1b118986c2e140400a,0x60380b4460228e263f0,0xe034470bc18aac3e2643,0x33180722833420c98c19,0x70811c2710077268c420,0x1c2f09c38589001cc472,0x420c641c2b12c4420c5c,0x602c0706fc9c204314c4,0x2101c0d7270811c27101,0xcc281dc9c2c4709c3858,0x283342cc98dc27101a23,0x240c401dc9c2c4318072,0x4b110b317070bc270a1a,0x3070cc53110b319070ac,0x5dc9c2c4709c402dc993,0xc1c4e8dc27101a020070,0x7035c9c2c4709c282dc9,0xd7270711c270a1a0840,0xdc9c34403bc20c7c282c],#[0x34c98bc270e1fa3cc281,0x81dc9a310d0c07228334,0x61440d30bc9c1c4709c2,0x801c177270d11c270e2,0xa0d139073263709c387e,0x241801c33434c98dc3f0,0xd13c270a0d7264ec1c30,0xb01dc270a1f86fc9a310,0x1fc3d42b12c4317070e0,0xe1fc3cc550ac4319070e,0x11c27101403dc9933070,0x709c39440f050c472707,0xf028c6065428b5073264,0xc5319c470e0f41cc98c0,0xdc27110f06e1250bc9a2,0x49428301df2707120c01,0x30fc983d070c0f709c40,0xf0841a50bc9a344f09c4,0xc40c5c9c1c5040077090,0xd070c110400f70942868,0xcd071263709c3b11c983,0x1383341c498a460284a8,0x850a310070a3498e0a,0x1002823b1028c1d498e1,0x19070ac4b110c317070a,0x310217270c10c53110c3,0x30bc9c1c4841c205807,0xc9a205708260585170e1,0xf01dc270f1005c12511,0x263709c3b0bc9c1c100c,0x40c98a0a060070a3443,0xa041c993b070e3070b07],#[0x1b859447268b13c270a1,0xfc9841070c0c01dc2440,0xf45d108751248c1c2b0,0xd1087512487e9723c887,0x7514487e9ba308b70b45,0x487e9723c8870f465108,0x9ba308b70b4651087514,0x8091184aa1c33126407e,0x74650b808b549981802,0x8be7864188601701003e,0x118180943d0b8087fc9,0x9a1c58761c86e1770800,0xd09816145c2085c3d0bc,0x42e0344069c98c460400,0x6170c220841700f81f09,0xec985c281003b142cb2,0xf09c430fc985c2b19c47,0x4e1263f09c3b11c985c2,0x28d2650600a024870cc,0xe238841808c0380b80d1,0xf4601003b0a2dd26180,0x80d46010c380a3352618,0x8713a480e02b10335261,0x658400d709c286821726,0x602f0943e03440581bf2,0x15c470ac986e30942160,0xb8dc2710c2f261b8a2eb,0xc988430082ef0ac47261,0xec2f26210a30009c3f0a,0xc3070fc2b26210bc270,0xd22630083070ac3f2621,0xc1c25898fc3f0a092290],#[0x50913b898dc3f0a50034,0x280a8c6892263f0bc183,0x28c40bd094263218190,0x284c0903823429099010,0xa08e0e0bd09426370fc,0x8c280e02b0628e26230c,0x307c9c2c470bc1b0f898,0xe42cc98dc270a271400d,0x31d07c9a2c4f0bc18344,0x831b26403a0d7085070a,0x2632118380b80d11c18c,0x5262e0fc2e0344708c1f,0x3d0bc9a344040478bc8d,0x277268d15c270e4f0401,0x628441003dc20c541d0a,0x288d12630404a0bc8d52,0x1282f235498fc3f0a0e1,0x3c35c9840880c238400e,0xc30c1c2c34103262f09c,0x23098c3070b0d7261022,0xc222f426304007b102f4,0x782231c37098c2181e0d,0x51040c2c1e2f626405e0,0xc07a2227511898e330c2,0x94c3c1e100bd898a1783,0x85e03e0600d0b4409d89,0x400ec08c78985e388a21,0x430e008c78985e3e140,0xc03802c40c78985e3614,0x886300e02b022f626218,0xf626218c03b0a0089f89,0x2cd02c985e3b0e028022],#[0x1c3f260f1343b140400e,0x2c5b10c4c3c370813a4,0xc0f40b18c43150f0d03d,0x2b180400f408c6c98643,0x3c983c4709c4503c9876,0x26170a2c00fc209cc450,0x8c44d83d498b45711c3d,0x499145711c0d261d8a33,0x38b345002c470e0f0c5,0x264f0813c3dc3f261022,0xfc260782d10273022c7,0x382e074470e313264f,0x3709c3d11c985c2866c5,0x6218c03803440c6c985e,0x2610120380e02d022f32,0xd03c9840470826245c3f,0xf326238cc280fc20b01a,0xc2d03c9894300e02d022,0xc3070fc2d26210a020cb,0x894280ec280227841498,0x3d0bc988428cbc2f0349,0x3803428bcc98863709c,0xc27710c2b0706c2d8994,0x6c441b0b6264b3d8513,0xc1b0d62648cad009dc2b,0xc626333c4f0a5c3b0ac1,0x6c262f0c32b0b06c34c,0xb07c1b098c23414c441f,0xec2c1f06c262c8cc3b0,0x9dc430ac1c1b09c2e4b,0x2b06c441b09c2e5414cf,0xdc1b0990328c0d009dc],#[0x709b303b3c2970ec2b07,0x5e898a430ca2eb0b06c3,0x50b8993186920881e270,0x462786920f6158404e4f,0x899c0f60e5013c13d0ac,0x8503c2726dc450b41a2d,0x189e1a506c8ba1a11d3d,0xc1d93d8517613f104c93,0x6266615c430f86e264f0,0x8460f53c2970f42d068d,0x2b102762786968da1a2a,0x4f0a2c1445013c43d074,0x84f6261f91c3b1186e26,0x264c61a485a15d068686,0x61a30ca1060a13940c46,0xe26328b856104ce264c,0x829318993b868c168318,0xa28067c2a3589d3048cb,0xa4c13b89e1a50aa8da1,0xa26270c329945009413f,0x2d0786e2648360789a21,0x898ca309a261445070ec,0xb86e26500a16d0610603,0x9c505078993b8693c3b0,0xd074422d899e32841828,0xa1a820ac270401f26dc2,0x2b0f86e26500c1b5408b,0x41a1a161418986838c1c,0xe1705a19e261587c3857,0x1215b0e0ec1d898cc305,0x6e1b3081630e15e261f,0x18841631189856198e1c],#[0x15b0ac23061b6261f122,0xbc1b1011e261b101c06e,0xac1c35898664092c270,0xf0ac1e262a8c2188415f,0x2f06c3c3411e264835c3,0xc3867898aa48921b309c,0x10732630360d01bc2f06,0x370841cc98ac5310cbc2,0x28ec3c20c9c1cce0ac3b,0x2e8a3330ec2421077263,0x70b41cc98cc532307326,0xf81b2ac98ba30bac2b3,0x30a0b41dc98ba330cc61,0x30082eb0ace42d073263,0xacbc1d0d326332307326,0xa4432b07326300a3030,0xb9262e8e0d41dc98cc30,0x4d926300d87115841224,0x548a1d498ba2e1d83922,0xd26300b48a1d498c0251,0x8a1cc45262e8a08a1c4c,0x306f4521148d262e8c0,0x26300a1d1080730f498c,0x81cc45262e8a2120f48d,0xbb829364b927870e22,0x440688f30b4ba1d49903,0xa1a240c452e875264515,0x69c4220875274b943050,0x93b87526325c8f514170,0x2a1c8d5274b943060a4b,0x49e1c58c0a124021069c,0x119364b90826193c293b],#[0xe1fa3cc2d36875263892,0x922ed0b4da3087526350,0x23c1707fc3a20875274d,0x50bb829364ee1d498c97,0x8c06e1ff0a8722d49d36,0xf80868c987e178c2ea6e,0xe1fc3d42b2707338401,0x2980868c987e190e0f3,0xf30ec250b077262d0e0f,0x4383c0c603c987e1d8c0,0xcc2844102020f7261a0c,0xe03498cc2828c2e03498,0x2831077262b8ba3028c3,0x281f80868c9858218cc,0x26288c02840cac1cc98c,0x202107261a0c43841077,0xa6021a3261608e38440f,0x10031077261609430400,0x33870b45d1144b33870a,0x82ac45262e8946511453,0x498c02e0e4a938498c02,0x7311498ba2a0e2152b,0x8a0383221726288c0289,0x98cc28440d020877262b,0x87726278c440444261cc,0x580b26330c110400f50a,0xa1161cc98cc20614284,0x98ae2e8c1113bc98ba33,0x77262b8ba2d0a1106fc,0xe2150a177261a8c43044,0x121785a15868173261f8,0x43c1707fc3c2107326ce],#[0x8860c2068173261f9117,0x177080ef27080b440641,0xe1730fc987e2f902cb0e,0x5cc47261a0c438761c86,0x30a1a0614987e4888210,0xee03498cc30641885cc2,0xc3858185261f901830e0,0x8c406149858407a1e06e,0x581bb261f902388c2106,0xf261f8be40701b056c20,0x986e16101d8721b85cc2,0xc985830942130ac2311c,0xbc9868310e218561a084,0x6821326160e220841730,0x30fc988416102388c180,0x1c250d62640941bb0ac2,0xc46258992cf0a5c3b0ac,0x889900f60e5013c13d0a,0xa4353c2970f42d068923,0x6264f0c0a82827064898,0x2d068d6266e19c430f89,0xf2388904c2353c2970f4,0x41d0ac409d89e245a8c0,0x58993c28b0511404f10f,0x241a13d8987e4f0ec462,0x425098c230621820941a,0x2c2909426318ec3b0b0a,0xc3b0b41e25899232b0ec,0xb89626500a2689851141,0x380a09c23a26268dc3b0,0xe0a2714141e244ee2640,0x40c1c2b0f89626500c32],#[0x2306141a241a14189858,0x41870fc2b06136262312,0xbc1b0e13626230e2388,0x18c0d31f0b326318a1e7,0xc98c62b080d42cc2f263,0xc4891e498ba3910ca42c,0xa47936498c63115840b,0x98c6281ec45262f082ee,0xd1f498c6285e0b30b4,0xb430860b311498bc2a0b,0x3264f0a0801c8b726170,0x250ac4726270ec57118b,0xc5d06c43138b121003d8,0x6c43158b122d0a50f50a,0x26318e2d0a50f50ac650,0x726270e4422dc203d42f,0x993c318b01f080b50ac4,0x4186fc987e2f8d8202dc,0xd01c8b726210a23073,0xca279083070b8b326501,0x418230b418bdc98ba40,0x16118262dc99402f0a11,0x6506e82a0941941c9a2c,0x424c2dc2f063243431b2,0x8c6503a3232631881b31,0x841bb0bc23063270bc9,0xe8340b708c1f26320e25,0x83e023092247926300e0,0x26318c42d1e8d526308b,0xa35498c6285f80834c2d,0x801c8d726170b4310f47,0x6410980f0f8d3264f0c0],#[0xd4f0a5c3d0b41a388d32,0xe342e021903542b26318,0xd50bc98c63603c393cc9,0x80835c993c318d4203a8,0xf5068d726270c44609,0x8941885c9868310c1104,0x8b83e024a928498a830,0x21b26268a115288d5263,0xc80841c989c310e0d89c,0x400e09c23b26268c1103,0x10a1003b0d7262509a30,0x10626138e07068166262,0x813e26250c1103cc2868,0x4407b03898cc28400c05,0x8a0d8222608a898a030,0x516261a9007844c3e263,0x61787c388617d0a87850,0x261787c485c1685619e2,0x86638761d070c204ec3e,0x9866308a2184ec405f89,0x21e26198c21056160878,0x8c38878984e488a1784e,0x364f626289424870c205,0x81e2905e898b4370ec0e,0x1a11c0b0f8d93d898a08,0xe388a21d0613a364f626,0x5c305f0841c1a05cc987,0xc5c2d0e0f01cc47261a0,0x545c2d0d0f420c5c1cc4,0x1a07ec985c343d0841cc,0xd07077c987e170a19606,0x85e385c4441dc9868310],#[0x984e303c07b101a52613,0xc9868310d81b101a05f4,0xa1a32613886304007085,0x610303c98b0270e07e0,0x8104260631326338c116,0x38882105cc0f261a0c43,0xe38441003cc0f262c09c,0xc4208a1788744068c984,0x86821326160ac20cec98,0x30400d085c98a2300c21,0x6210c2110b077261a0c4,0x2616084288f818681632,0x836288874989a2c1c257,0x2c09c3b0a1a0874984e2,0x4c98ce30458183cc0f26,0x789e1ace9642606110c,0xc2913cc38b34f09d42d,0x989c493c4c9318997629,0x30b05114141e1ac413d8,0x62712c29444c6262e8c2,0xc2c1444f50786b0a5062,0x8ba39404e93189994268,0xe8cc3e1c300b348b3b49,0x330c02b0b45244875262,0xc32d262e8cc3a3287526,0x3b8950b898c640c04ac1,0x93189976290d0f30e4f1,0x1e24c413d8989c493c4c,0xc29418989c48b0511414,0x66509a30b05113d41e24,0xbd498c22e8e5013a4c62,0x536c2d26318e3310b478],#[0x811d8995c2d0c4f23c8b,0x4f1324c6265d8a4313c4]]
set_option maxRecDepth 16000 in
def g255H11 := limbs80 #[#[0x6040280182087281101,0x60010000060000c40,0x208428b0c100400110,0x4808324408234914d011,0x400c50540c30021440,0x20100510008510104200,0x82001c30080011000c1,0x70400079023050000130,0x18b0c7c8108138100008,0x890440c0400004005140,0x300c2410071100001804,0x820032c90001c100034,0xe200a002003042080740,0x81c51850004400c70180,0x62400821002000c50c,0x420031050c01480ea2c0,0x60003091c03801804810,0x1c500000014009630104,0x4050400914000b002044,0x120920003800c04850,0x41500a08b04102c1c228,0x5018000040302e0500c3,0xc1405800c010108c0461,0x8320000138200c0020c,0x2280240140048084101,0x34402010002800401c60,0x920000c33401051c104,0x450821c0348403007010,0x5724a2860023828060,0x10081425c20c201630,0x1100e2411060403191c4,0x34c20806822805830056],#[0x208204100009118326,0x81041c7500002140604,0x41430050000401032811,0xc5a45000004538e04010,0x8624460a70000000006e,0x1034dceddc89f0000816,0x9b5b6b4870000470bc57,0xc748f0000b01b0000f44,0x38cab35bed9d90a,0xd3458437b000010ec1ba,0x71d0fefa317,0xd8bc7315f00000000000,0xce2f585fd9110d8bc70b,0x4cf74d35574a5256f02b,0xff07100d5514979bc150,0x6d270000126f4042a71,0x89f000000000fde9000,0x50000baf2abb20000000,0x3308200005553009ac24,0xf976910c03940bb,0xf03e306918657554000,0xa1bc90000a3622df8000,0x3aec000000000000105,0x4028000,0xd68318f7900000000000,0x14a6023c3e0d1e23a845,0x83a4c9a40000708eac2,0xe0063000000000000000,0xb108000005171f6,0x52ac0000115615fad4d,0xbf67b22d910053de000,0xd33a8c1f00000b0e7000],#[0x706,0xd37700000000025e000,0x2ba432f412254a61000,0x3f38010005da121cf000,0x80000000000008124f48,0x102530000392d5339828,0x6835a0000684b144e6d6,0x790ea807e3346230bd9,0xc24600000dfc8f69000,0xa69c2ef7f00000000000,0x5f7,0x6137a121f1b8000,0x74a24247000,0x40000492a00003285000,0x31fbc03c0000e7c395e,0x600000000c19b92519d4,0xd6d98000000000000e50,0x4c50e3936352cc14e7b8,0xe04a0000dbd70000b52,0xe00004085bb0a2552000,0x7651420072369f2b280a,0xc141000014dd0000584,0xc0c9a6f900005dad000,0x9c16f4318aadd911b000,0xe7191000000000000509,0xa14680770000000071f,0xd27d00000000d211000,0xcdb36ba98857543e000,0x626c424d6b31000,0x25f23e690aab50b000,0x300000000317b0000000,0x99259000000005f6a90e],#[0x989413669eac000012a,0x4dba2b1352096f273000,0x9000092eed0abe1bc009,0x50000d27c00000000155,0x6da440000000000001b9,0xcd0f819d6ea51d1b4118,0x2a851f2dc61ad43d39af,0x90000c22fd13c53b9e57,0x3c66563515451b0fd132,0xf442580,0x7000082f900000000000,0xbe87100000000000013c,0xe00000000000050e0751,0xf0000a71642ccc44b601,0xab97d930fc89129b1405,0x303213310d9a08ba36bb,0x584282195b328f8,0xc05900000000e06e43e,0x274b00000e2b76b3d000,0x90000e056727532cba75,0x4d9e0000615b0000137,0x6490000,0x29057e3a1f25c0000000,0x4538ba1c6e42813d1772,0x29b2608c00002ad5611,0x1708332adb2c00b6000,0xe779e2bbe00000000000,0xbaf500000000bb9,0x70000e2ca00000000000,0xf000099c10000000031a,0x200001367c2ea0000eb3,0x618890000b2180000a47],#[0x889840000126e85e5039,0xbb6f3048e370a47d5112,0x1c38ed38100980000f16,0x80c753c83a3b359,0x2a4340000c5cf4235000,0xb10ffb102995d0000e9d,0x100007762b1300000fb6,0xef7b0000944a000069d,0x8014ad25000000000000,0x48c800005a52e9b9630,0xd3bb000000000000000,0xa000032f800000000000,0xb0000000063b8626970f,0xd5185000000000000899,0x2204c0000faa31fa541c,0x737d0885a6dd35c19aa,0xc7758000000000000000,0xa00000000000069b7e3b,0xaf46c1,0xe00000357a7400000000,0x852990a6413e0000fd8,0xdad80000000,0xbd22ec36d182731e1000,0xd000000000000089689b,0x423d5319d000052d0fa8,0x4511998b834f93805feb,0x53e3980e418,0xe89e0000ba483073000,0xb000000005d050202000,0xe9ac024c40d9803ff46,0xb960000cde4206672a,0xd8983322aea94b229000],#[0x850d1988e57f6105d20,0x313480ee3295e2ba158,0xe0000000000000000000,0x921f00000097000081c,0xbf63b4112000089a1000,0xe000000000000000090c,0x31ee0000583e5287029,0xe0000000000000000000,0x591ab1a5e0000000048a,0xd0000000000000000700,0x12e,0x9b75000032820000000,0x200000000275a3469000,0xc00000000f6f7b15a122,0x231dc28440c3e6c,0xe30a8f265574a02cd000,0xe2c8f1ea3dcab398a12,0xc0a48535eacb6aed000,0xb11097bbbb8988b8e000,0x331721c40000f27,0x13c9000,0xb541000,0x33caaae000,0x80340000d0ed000,0x8115000000003044000,0xff8b71bfd3d47916000,0xa5af90000b3650000000,0xe00000513a0270000499,0xb000039b4e5650000c2b,0x33ab6388c92,0x1074000000000000000,0xb904e000000000000000],#[0x4b7cc0000f0900000f26,0x103a092e651770000f27,0xdf7da9380000ebd081f,0xf31ec000000000000000,0xe3890000b2960000e43,0x3e55dd2d71a6552e5000,0x228818054c2e3324174b,0x8b448f5086b030000835,0xb0000b3cebb250000422,0xb489127f0e43d1ffa1,0xe902bc658ada20000000,0xc0000000000000000094,0xb00000bbcc391b4b8935,0x900000000535fdc30533,0x929a00000000c5670ac,0x6f6fa3319587e5cd000,0x7694551479fe75890000,0x300003309ad9951a50b8,0xc000091c511816b27635,0xf9da80000a322cb3ed07,0x3aa1f363628c0000737,0xe000050db3a430000000,0xabda0000e0720000c95,0x3595b3400000000000,0x473e7711e2f933d83000,0x71182393e28132dde22,0x6000000000000c004000,0x20000000000000af8e56,0xd0000976c000000005a9,0xf92eeb2e00000000754,0x9037bb3a00000000000,0x2375d4b8200000000102],#[0x23e20000522052d,0x40000000000000000000,0xe1bd00000000dd3,0x5e743f872f291138f000,0xf92305c631980000f21,0x64ae0000e5120000000,0x915190000208ba985000,0xb74dc00000000632ebb1,0x628f0000591,0x62aa0000000,0x949767d2f687000,0x3a18d820b50615315000,0xd81f0000d09b3a6,0xb2df0000d6820000429,0xa000011d8cbd90000000,0xc513d31e011746684f90,0xe00000000844f0000b2f,0x3e3823d8d0000a6cd69c,0xa24f565020000445ec0d,0x8a801f349000000003b9,0xdbbf0000b0e,0x0,0xd000050f3000013c1000,0xa1d10000100a2a6f71f,0xdd3376d2200000000000,0x82de818b5ba,0x0,0xf3a70000e30c2040000,0xbb0c5000099d443cbc72,0x29931ca3f12d60000bb1,0x8b9100000000318,0x1856052a600000000000],#[0x6602c334a0000966bd76,0xfb0651954a64d00007d2,0x61ca00008f9c665,0x600000000101c274c000,0x40000000000007386910,0x626d4dfbb1a3000062c,0x500000000539fba5a000,0x83260000609e00005d2,0x63b7e7482000076d778d,0x3000000000000727612c,0xc7373bc7f0000ed28d02,0x7d33aa09f50e9e232f8d,0x1205f2161188e443a25,0x7248a31971760000000,0x60000f148f370e51a000,0x10000b8b3684e00006d5,0x50b900000000747,0xd44141f300000000000,0x80000515e35c50000000,0x7db8f349b6845000013e,0x51b02f772b8b72a,0x68c0000d070000,0x729f706b00000000000,0x714f000051daa2ef000,0x9dc,0xf0000364a3a8e90e2000,0xb74ca418f86810000706,0xf0a5891c11ac62c5875,0x9000000000000142e000,0xd92c0000000000001c3,0x154c00002fcca6ea000,0x690f0000bb0f0000000],#[0x3026f047000,0x6000031b700000000000,0x84403a4700000000f87,0x650c000000000000000,0xe03000000000000,0xaaf60000a180a200000,0xaa46000011a8000,0xa0000000000000000000,0x67bdc36800000000425,0x7b11ef6d000,0x61400000b6aec091000,0x9da488bbb136000,0x9d97000000003d94000,0x80af84529293e092000,0x1f5f5000050258104000,0xb00000000301062d3898,0xaa075516cc99fc97ac07,0xc3b437340917f00003b8,0x7000061a6375cd239687,0x8015000000000000889,0xdffa4000000009edb000,0x822100000000a99c0d2,0x91a09298331ed88f375,0x45baa71ae43d0e91e000,0xa053000000006465a38,0xf48a000000000a1d5000,0x90000e2c10000019af3c,0xeb31100005213c4a1d43,0x7b24d2520000801d100,0x2000000000000fb2f000,0x8000040eab6d6e2d480f,0xd49a151],#[0xd1d2aeb2ad67902a2000,0x900007873000012a84f8,0xb000000000000718a300,0x7083532,0x20000000030c849d8000,0x7ec4d,0x394f00007d4192d9000,0xe36c0000732feb29000,0x693473068f324c27a000,0xc3784f0b500000000272,0x1479f38a00000000e82,0xab2b000083031122000,0x5b8103b30000d9ba000,0x8e060000030160000000,0xba64a65a773a36f,0xd24912103f9bdf821000,0xbc223510740b4f867c16,0xad0ca0000a2eb000099a,0x5e095b3970000000083c,0x786b4055005c1b6,0x34c0000000080ba000,0xd23f8df680c00000000,0x1000000000000ef08000,0x4267c63ad0510000b2e,0x7b768a4a0a9588a1000,0x512f0f63a20f000,0x2a3a42366a4c39d000,0xaf11661cb80080000e2e,0x78d76041000079a,0xb0000d7214d420000000,0x7b18571d3a4f00001b5,0xb0000d93250ebfdb1ada],#[0x7364f0b008cfeb8660b,0x55fa315e7f0dc0aab000,0x81fa000000004374f33,0xebb7daf3d301000,0x40000ea7ff00259b6000,0xc377800000000d1a212b,0xc00000000000025b0a43,0xa39ba19711d493dcda9,0x263d66262fdb2a830000,0xcb3380000d9376376c1c,0xbbdc00000000015,0x5c05e0000f90b0000000,0x2b8c0000107803b,0xf33e00002493000,0x55360000214c000,0xb4264c4864495d3d7000,0x40c413c5916e0000a28,0x60000a2720000424042f,0x3120e18e0f6,0x32a8c21f9e35d73da000,0x62ab81957038fb9,0x8086000050360000000,0x2348b2d10000000,0x47850000a089000,0x645c0000000052c2000,0x798cbb7363a9f22c000,0x478b000000000e170000,0xd519083dd60cd47e6d7d,0x8428661d30000a9da01e,0xf41b3000000005d9ba97,0xbcf7c000092920000ed4,0x6000080fc630529355d4],#[0x67929d43000000000c0f,0xa515891720000f22670e,0x11e500000000320,0xb9f980a200003db8000,0xc21d104b000,0x90000c5a561f70000000,0x624a9a45900000000f98,0xc1e6028dc772fb4,0x57470503331b2d3b6000,0x297240000b300a06c548,0x36b9f00000b0d03028b1,0x93d9eaee62cf51dfb20,0x4730000790d000,0x313bf01c00000a0c18a9,0x833df0f5f00000000a7b,0x710a62f720dd0000ed8,0xc12ae4b46aff7875846,0x22e700008361f217000,0xd0000000000005212000,0x86236a1dc73460bce099,0x1b84728a8b1f0000b1c,0xf0000817c00000000000,0xd917c23d0000033,0x41ff000011be24ba000,0xa693b496d00000000000,0xdc3cd45050000e522606,0xe1640000f4a7d0be808,0x466000000000000,0x205cb000000007eb34b2,0x2d87dc31f11c138de4b4,0x8208e32c17860000c31,0x4000000008927430d000],#[0x5085e8837b231f332706,0xd784894ec091a981dff8,0xe000082b95f8e287b28c,0x7279df896299b40,0x631574bb58a9791e8000,0x13a910000e3236b02e1f,0xe509302a00350000a92,0xebdf794a202d000,0x6890c53afc3420000000,0x265c20444b6b10000c70,0xe266979d3bd3ba22c39,0x1e5a0db4000,0xdf58ba1dd40120000000,0x223b236bc0a25d9b2,0x6c7bc1d9a98929b26139,0x7c14d8a9800000000b04,0x1b809d2b12ce9f68d1e,0xa6237468beb70695be64,0x8fbd113db895cf05b33b,0x1238c72da0000d372f48,0x540a10000937c988da77,0xf000089dd9399cbb4115,0x485780000728e29dcc0c,0xd000060934f09a9e6914,0x9e8a2000078a42a50d32,0x235671a1a5ac9bcae02,0x590e500003178519fa3c,0x701380000ab2865f4338,0x9827e34224a42011c232,0xa0000bbb800000000cda,0xb033038d19516000071a,0x900007d93837a0000273],#[0xca9e0000e10d0000d17,0x22e8e3b15a532808000,0x48fa60000642f1af0000,0xee48d0000cbcb0000135,0x2013f065d92302,0x238379ad00000000000,0xe0000df87121e0000000,0x980d2b07f0000b2c0c0c,0xe102f60674a4e0000801,0xfe9b3ca9a2249000022f,0xaf2b690d40000f1cc411,0xe93043b173a267dfeb0d,0xe0000303a18ac58c733a,0x339cd00002260700d223,0x9160024e0000676d91e,0x0,0xb0000000000000000000,0xb457a3913bdc4d254ea9,0x8b062c50f000002c9f4e,0xa26a168a700b0000255,0x4be0b07d0636000,0xcd230bd551a4000,0x30000545b8b1482b3000,0x8b1c0000000050a,0xfaca0000000,0x70000b45f0000219c000,0x3000067cd000018dd82c,0xb5e922e9d09c917,0x600005206e23c0000000,0xe000086fcb1e46416c31,0x5d21a1c3097,0x6384ad44d00000000000],#[0xf4941d27780f00000194,0xa06990000546ed3a3c0b,0xd60e1718c524b0000952,0xe836bc2f10000f0cce70,0xab087d3e1530badfd699,0x600000000000000000f9,0x6734e457096dbf21b807,0x9613a11b68723f169c46,0x939e5595c314d5a6820,0x2fb38916622b04058000,0xf000022a163b2db13116,0x1400c58add877000074c,0x708800000000bb9b0a4,0xfb3410000d2d50000000,0x63450000d20c85f3c47,0x200000000f36a329b000,0xdf280838700007238914,0xb7900000c0a,0xa71ef00006145b6ce000,0xfed54eb22bbd486b2d21,0x24d1743b00002769aa8,0xbb4500002a5d0557000,0x68a5000079960db5000,0x42bf49200a620000000,0xc0000d17ec8020000000,0x90000a0060227708a185,0x30140000c9d,0x5b94b7036a759955000,0xa0150037eb3065b78882,0x3000031d660435b21239,0x4412b13137048c542900,0xc000070f7a3b45325908],#[0xaf85fe8090000935823a,0x19c700000000881,0x767d000,0xb27fe193af8f00004a4,0xb0000b754e0b22336000,0xce756019422db0000c03,0x23b708b70a8b2afefb5,0xb0000000000001199000,0xeb70c619e80b122adf1d,0x60000b4ef000000003b0,0x916395ccea8a0000e86,0xc000000000000e709000,0x50000e0d00000e011e1f,0xfa10eec3be1d2710b316,0x5ce0000501368d,0x8a0f1ad2c0000325b000,0x3818313b000000000437,0x200000000a328e171914,0x4875ee1a9c9390510749,0xa00000000000031f2dd1,0xd2d24d8630000000076a,0xa4d3e0000f7c5c2149bb,0xb7605a5fd07,0xb480f9a9a3a610f5000,0x2278c1deb9eb000,0x2204f3c600000000000,0xa2024000031614167000,0x2a350f343179b42d8a24,0x712655117a4b1a49f2e,0xeb2bd00000000db16000,0x20000c132000059c9088,0xe30d6d54b81310000005],#[0x22a,0xa34a4000072fb0000000,0xf8,0xdc101a1af93a50000000,0x2000000000000051512f,0xc000f712300000000b19,0x731,0x10000904f00000000000,0x71e74adf6fa315,0x30000000000000000000,0x550bcf1f50000e3d2624,0x107b248cc93c20000437,0x4f10f0b394d8500004b4,0x5113fe0a962970000823,0xb258b1eb0bb6b8c9d3e,0xc2af0000000,0x1f472f300000000000,0x10000000000000000000,0x21df7c930326300009af,0x500000000015d0000a03,0xe2e4fa9f000050f4a1b,0x70000e3be0000574d000,0xc9a2af9900000000b9e,0x7e111e23352830000000,0x742fae2425117c33381c,0x71c90000c29d20b,0x290b3d0b872700000000,0x89a99c1d9e56e0000b3a,0xc838900141f,0x5000000000000b36f000,0xd0000000004540000412,0x600000000c9990000133],#[0x7811a000071537b1de25,0xc3f92d1bbd2f2430a6f0,0xbf725000090fbb9a852e,0xeb0bf1d700006da,0xf00005371db90ef658d5,0x2b109154373,0xf849dbdd780,0x800005b3cd2c3c6ad000,0x85c72175eadb25c,0x8dc80a34f88440000000,0xb00a00000004531ba056,0x234,0xde5947883c4000,0xd92f0000312d0000000,0x5421000000004daa000,0x3049f13300000000000,0x900006918d2a4152b000,0xdd65ba0d7024f0000807,0xbb400000a4110000e05,0x9939c564c00003207000,0xa0000709d44672839f1e,0xe59f18a900006d0253a,0x5a100000000e129000,0xb0c294d5747aa360000,0xf469aa03110dfb261000,0x10000cb720000504d8ac,0xfe21cba5bcd6cbafb697,0xa000000000000000090e,0x10000000000000000d16,0xb2bb000087d,0x6f21000000000ff8c000,0xf3bccab3ba84d823b719],#[0x512c98360000598d008,0x673bd000000000000000,0x916a9bd6a0000415252f,0x8d715b41815073255928,0xc0fe00005039db8,0x20000f30e1bcdc2b5000,0xc268000085555b6e892,0x9885d0000b1e27bc8000,0xa943c3e4a3d8e0d8c0f,0x93ad935e0000000,0x28f730000e344801a000,0x77490000e0214d8cebe,0x58bd0000000,0x90000e0de67ca0503000,0x7e3200000a017ab9c318,0x6d01800007707329c6b4,0x966af003d0000fd3590c,0x9926315,0x7925b1130081f874000,0x90000b294414be13b000,0xec8640000c3950000cd8,0x1c31a0000e20eeafd18b,0xd780411d4523e271055,0x30928b59cd01f0000000,0x90000000064948909ca9,0x784b26050c93d131b58b,0x9bdb0000118,0x692a575af00000000000,0x617a895,0x300000000aaa052b8000,0x82ff01b1722b0b1ed5a,0xc3070000000],#[0x95f20000a38d000,0xe0000c36e450ad139000,0x81b93080c3cca2b1e73]]
set_option maxRecDepth 16000 in
def g255D12 := limbs80 #[#[0x48510ff970443fe58110,0x443fd5c510ff561443fd,0xbfd87442ff61910bfd82,0x5c120ff960483fe50120,0x483fb54920fed42483fe,0xfdd73483fb5c920fed62,0x61520bfd84483f79cd20,0x542ff61d20bfd86482ff,0xf7d75543df54950ff970,0x5cd60ff970582ff61d50,0x5c2ff61d60fde73583f7,0xdfd765c37f5d570dfd72,0x5c921ff571487fd50521,0x50aff61d21bfd84487fb,0xfed7250affe0542bff80,0x61d42fde7350bf75cd42,0x5caffe0172bff8750aff,0xbff845cb7f5d172bff81,0x5c910ffd62443ff50910,0x483ff50520ffd76443ff,0xffd54483ff5c520ffd61,0x5d520ffd74483ff59120,0x543ff50950ffd76483ff,0xffd21583ff5d950ffd72,0x5c960ffd42583ff5c560,0x5c3ff50970ffd215c3ff,0xffd425c7ff5d121ffd52,0x61d42ffd8150bff60142,0x5cbff60572ffd805cbff,0xb063020408a000ffd84,0xac84ec23a0fa867828e1,0x4351fc8ed06f03331770],#[0x97b8b6456428b12fc8e2,0xc77139a9be4d7a66f319,0xca3d117087341b9fecf6,0xe4aa452b28693bc99049,0x513151830bdc5d02d015,0xc6edfb6dfb5c5a6acde6,0x7cfbdb1e2aee275339cd,0xa2570f885e4202064fdb,0x69844ac64eb2158ecc60,0x1eaa34e8a44507e75b35,0xa26342b1185c18342d13,0x507834263e1f0b830686,0x17060d0b84c7056230f8,0x87c2e0c1a1b098c0ac46,0x836142bc461f0a0e8993,0xb0a1b6230b830b44c907,0xd8370f85c186a26385c1,0x386c26230f930803860,0xb930d0386c26230b930b,0x461c3c85c98387c261f0,0x1988c3e14280e498f84c,0x60e1f0988c2e4c300e19,0x422e1c36130f85102232,0xa8a442321c361f0a894,0x1761311870864c1c461f,0x91830c461f0a0e49921e,0x7c26230a16c983880a04,0xb0987c286b260e20303,0xc7c3e1706120d44c6101,0xc098c0cc461f0a140904,0x17061a899187c2e0c241,0x83c98682c30702446c3e],#[0x617068b442262c36130b,0x4c2c3e17068c4422a2c3,0x83c986870ee130b830d6,0xe0c381a498d84c3e1440,0xf84c2e0f261d0d0d87c2,0x13181588c3e04220f098,0x3d11131f0f85c083c36,0x211078be264e1f0b8110,0x86c8713203d0ac461f0,0xe81c987861003f0f85c,0x456230f810f24c6c2623,0x308200f61f03054464c8,0x88f61f030545c0d10892,0x2a3d87c0c15190344228,0x200f6130f8182c0d1193,0x1b0987c0a23261e1844,0x440931b0987c2a07262,0x87c0a160793200987c2e,0x61f0285c98806c208841,0x49ec461d0a8389c349c2,0x442b118589a621a307a1,0x8c205061f0a834443626,0x293870c87c2e0e1b134e,0x46152f0e498c8ac461d2,0x2546c3e15370e498a8ac,0x1934cc385466230e9387,0x16130e8842e4e1c4e131,0x8d87c2a4e1c9c14444c5,0x713891287c2617270e4e,0x944c80f4313d88c3a150,0x269d1840a0c3e1506888,0xc2a4e2c8f190f85c1c4a],#[0xb1385c1a6e2c93151588,0x90f1393d84c421507938,0x809ca0c26151083c9c58,0xe3454070f8547a4e3430,0x7a02524f6130e8541e4,0x3e264c070f854a24e343,0x1320cc22c0e1cc285444,0x8b890f27b0f8142a0e37,0xe60782188c383b085ac9,0x8228a07e1f03882724c5,0x1c22209d930f165a2907,0x4726422a0658110830f8,0x432c401a3061f0a0ec21,0x9c200d83f0b81c393526,0xc3e0708852764c405944,0x81960441e]]
set_option maxRecDepth 16000 in
def g255H12 := limbs80 #[#[0xa080010c807960000084,0x505251a04185102c1000,0xc0800214107200000228,0x8e568c00f0004407041,0xb7081ca82061c0862018,0x200001060004b05002c6,0x183c00278a001b1a0060,0x80008a20041060a18299,0x308000820004a802,0x188680018c18441a200,0x3840a1998362481ac007,0xb000070112000001624,0x10218d0000107182034d,0xc0032214300121864,0x944c02124c102542ca01,0x1080000008510507920,0x802d020c283220440200,0x588104000002300003a0,0x885c3c1980d2d088122e,0x2a0003461551ce51e08b,0x947051055d724ac19306,0x1d24170178f2f9600005,0x580b5fa89690ce25a000,0xcd302a019af48a8256e3,0x165730b87482000277a7,0x1f687ed6c110b0000000,0x6012c722f0000696b53,0x43d846b00007eee13a4,0x260003157105e0000000,0x8510000000289ecda251,0x3648dafb207bf5fa8609,0xbe443b44838550000000],#[0x5963ac3c81d0b7165,0x4a6e0871b24deb0d5078,0x243c14e26b87782cd269,0xa6b42ce84dec656d4ae3,0xd0caec50eb78e6ed0310,0x34b93104dd11f770bc52,0x8792c731ecc064800043,0x78df1026b03b61000d73,0x7d815b05548ea41296a2,0x465e61248cc91,0xfadbbd9a132db1650568,0x1a6abca200004814b2f,0xd4e8b3081fc000198600,0xc3a014cda6061a40007,0xe93107379e4d53950000,0xa494a8496e000012cab5,0x26d8a4de800cc5a00000,0x4b9383579acf52,0x783a1add800f92100,0x99b78d2000156a60b80,0x280001b28e907e434000,0x450929,0x1238000000000000,0x4472000,0x88ee8c96088c31d71b00,0xacba800000000003a065,0x8e345db97117bca64751,0xcca3123c39647eb46c00,0x1d74800066a6a5f80005,0xe400000009084000,0x101d16d8000000000,0x800000000000000080d8],#[0xae24cbab880000001029,0xcc7bab00001c7900009c,0x18b88000000120200000,0xf404000011694268000,0xd15da29e1e00007209ef,0xcc71000032b1cbc6d609,0x12a500005898114f467,0x81cd26c80b2c720e9c00,0x30188989c0820002288e,0x86000000000007468000,0x62a20000000000009,0x2fda70950000cadced00,0xeb141ad000020d0000,0x3f8d000000,0x126c000096af2264ccc0,0x6a082332fa8b08af2630,0xc0920003045000009,0x64c26d74c8a705b40000,0x48512a47d1456821a19e,0x80ea0000000721760,0x1f86e16d26f5e898,0x5200000004a4cf877e40,0x3a400000003054a5a48a,0x3b968000000000000002,0xf24b40f886b0000000,0x14676862077ad6b00,0x8f692b60003a830,0x640002ea800000000000,0x633a8954000217664,0xc0000000827c0000ca08,0xa6e467000000000922,0x6a88f335da4bd5500],#[0xe808f89a5998000002e0,0x185dc00000009d88420,0x23640003aae195500,0xb88f00bf000000014260,0xc150f6725408b0000653,0xf71000065240006d0451,0x105b80009b60000191b9,0xd4000000028b20000000,0x93bb29f202c1341142fa,0x30b658abd36fa3f2ca9d,0x50e866d0000000155e,0x72b800024af54e400,0x6ca33230001f5e94398,0x649c0005a6e0000000,0xa119cc092adec3f00,0xb8acf1791c7a00000000,0x9c1107d8000514b303,0xa57815c000283f09b100,0xf60e1d0f42c16e1c384e,0xa8356741048ecca0f22b,0x4f760fb6928846f9a858,0xd847898b08cfb56981f9,0xc5c40800020812af7d1b,0xd91391c0537449715748,0x39500000001bbe9427b,0x26aee4f181710e4000,0xc40217bb551a845ac400,0xccc18000131c00000003,0x1609c0000000b2a5215,0xd4f0001602aca01afd00,0x283d6b9904be000362c2,0xee00014ad000012a8000],#[0x91958110d5405d80009d,0xbb20349fb2340000004c,0x629d000186d,0x21ba1210000000000,0x0,0x7bb0b40007886d9be000,0xb2c88720001c8b001834,0xc0001a839349bc200007,0x788d382d580009516c46,0x84a536986210d0ca0,0x9c02f84ef9eb44fc6098,0x45817c727bd0565c1448,0xd300007ca2c9e3111d1,0x6bb00007e2404280006,0x51713000065ad552aa12,0x1b80000e36d09d6194ab,0x4000464282dc825f2377,0x19e90000536f00010b3,0x5aef94f366e4c6d96100,0x10b224660000dbd742a1,0xba3c94c1a09b30001203,0x9bc002a401f0c3975aaa,0xfc6e48b16ca1c187462c,0xebc4e2e678326ba9a151,0xc37423ae3c6c33912c38,0xa5d7e451c0ec00004903,0x153389660000305e88b,0xf21983d8293326800000,0x8cb1345ec0003bfb8675,0x1a51986a00001138334,0x3001a920000c3699a71a,0x264c000000006a3664e1],#[0x32000008c0000016863e,0x5ac090e5428000000064,0x6860a1f14000010a43,0x752f1c9d4a90000000,0xb5b0000e5154d056f900,0x8173f03671052633a60b,0x237,0xf8e990b30b5282300,0xa0a51e6ee064160f87c8,0x28645b91800081d3490,0xf0a0000a4ad02338c483,0x10dad19e464e627c0004,0x6a0002add397385e461b,0x8da62876983832db2951,0x3106ea155a982cb80004,0xafa41b844c8370001f3f,0xedd842b0cccd7f8e8e9,0xe0447d1d00003c93a9cc,0xaae2d7c57ab55c00,0x5900000003563556600,0x219c0000c35c0001,0xc6000183e00009166062,0xd369b3c0eed68b759f68,0xb518136c0000a2140001,0x240a798028bfb6f,0xb1900001b8a341700,0x15278000000163d52bf8,0x48dd9460f00000c6d,0x5a1e34712f8000000000,0xb62000000003,0x8a0000000718a81ac000,0x819d7519c540000f11ba],#[0x2cc2ec25b92fb21bc735,0xa0000000044b3000155f,0xb44b84c3873a0a849,0x92308000f9680002c928,0x2e689cc86a90098a0,0xd1e0001f2dda15941200,0xc00000005ca664700004,0xad2664881b02b0000e0c,0x19b00000001c88502dbc,0x80000000b0880008a25f,0x531bcc80000810863b,0x49be0680007d9c00,0xcc43eb4aa1e800004320,0x3155825d01210dd83f,0x59900e0a3df8ab4c9600,0x3291eb00dc880006,0x4a50f288909081f5100e,0x117b2280003d7fc8663b,0x9c2ef029813be354e446,0x78ac624942e,0x15964d3071300,0x3026ed93253483340000,0xa32f8bc3c7b0000c6c,0x83ea2fb30800000a7900,0x2c17605b11b2603f1be7,0x8a9c6464850c8c0e0a,0x9ba000123ce829827a00,0x2412dc9d61a3a90e71e7,0xfcac2c11596218cf30,0x50eb0600db506f844500,0xd581cd43c5915ed40001,0x5a8059c29517a7255e86],#[0x974c53244b80b78058e3,0x9022d5b9c2bfe4bf070b,0xc2e4a7887c2d98a834ba,0xd9d80b4ab76082349339,0x6421e82174d5ca73c809,0x3c428cbd96933101b165,0x105e82200020be0000b0,0x62428000d263c2780003,0xc60002889ba109e1c442,0x81376a2906ccd0800091,0x3467c287d2ba00009036,0xa8b6410940c188304000,0x24b909524d5063ecd9ec,0xa59224685c921bdd7b2,0x3c4b3c69944ef32,0xb0b15b4a5fd9a0fdaf31,0x196561fdebe38d4a,0xe30ed1e000000000e1,0x18d79c75bc5b00,0xc6c000094eac0ec0000,0x9344000]]
def g255D13 := limbs80 #[#[0xffa41ff443ef39fdd73,0x71ffa43ff5c3feb07fd5,0xf81f001ff5cbfea17fd,0xcb90b3c0d12c8971e05d,0x4050f0f0b07021610123,0xb061a263c3c2c1c0860,0xc24443c2c9870c15110f,0x98b0c19110f0b0624263,0xf0b0726343c24442c1c,0x54443c2c087898e0309,0x281c9910f0b070236263,0x210072640f424443c08,0x41090f0b]]
def g255H13 := limbs80 #[#[0x20280044000140350110,0x20951500111001000101,0x400000000007ccc086a8,0xbfda05133c52dba0005a,0xa140008,0x1194560000000,0x603c000,0x246a000000,0x7dcfc000000f0d700c00,0x646422e30000001bb718,0x15000000000000000038,0x1c19a961,0x5887c1c0002130000,0x0,0x121c000000000,0x100d7060005cd465a79,0x3e000410400000000000,0x63000030b40014,0x425cd10a480000000,0xd630001016,0x80007315630000000,0x3870676217192800000,0x1f89c1c8c7400130b00,0x0,0x964000f6100000006890,0xb0500000000000000002,0x59280000005d1c001238,0xe0c8000000000f0b2cf,0xc480e000000000240200,0xe440000003a,0x348e8240,0xc4de12e8a006c43d9478],#[0xac440000009618001409,0x1a1fc80190162953cd5c,0x1674000000000000,0xd11800000000000,0x11400001100000000,0x6988cf804e0000,0x71e6008,0x45d0ffe9864a,0x116000,0x5d1400000,0x3c3c8a100000,0xd080e3c0000,0x691177370c0000,0xa2000000dbc48000,0x397a00018f,0x3e45c001620000000000,0x143a000b5,0x5ed742a00000060900,0x108a00000000000000,0x51700000000008c58000,0x3a120000000000000000,0x30000000001b26000000,0x3632000000152ce2c69,0x51b800000000000000,0xa6462f1dd800356c0,0x1bf000452448e4130000,0x360600000038ec001,0x40000000000000c31000,0xa330003d2084,0xe0d000000000000000,0x98000000000000022d00,0x40a448d490a74000a097],#[0x60a0000000f2cf24a292,0x3002860000000,0x91d000000000001a000]]
def g255D14 (j : Nat) := if j=0 then 0x4101c283024c7ff else 0
def g255H14 := limbs80 #[#[0x400000690db90aed000c,0x5000e104de080143dc55,0x181a,0x20000000051800000000,0x18c0022e00001a48003,0xe2000003060,0x6984e00000007660]]
def g255L : Nat → Packing
  | 7 => (3,7,7,0,0,7,0,g255D7)
  | 8 => (99,6,7,0,0,13,0,g255D8)
  | 9 => (592,5,7,0,0,16,0,g255D9)
  | 10 => (1001,4,7,0,0,17,0,g255D10)
  | 11 => (447,3,7,0,0,16,0,g255D11)
  | 12 => (78,2,7,0,0,13,0,g255D12)
  | 13 => (11,1,7,0,0,10,0,g255D13)
  | 14 => (1,0,7,0,0,0,0,g255D14)
  | _ => emptyPacking
def g255I : Nat → Nat → Option (Nat × Nat)
  | 8 => lookupWord 2 13 0 8 2 2 g255H8
  | 9 => lookupWord 55 557 4 13 7 2 g255H9
  | 10 => lookupWord 306 1327 9 16 10 2 g255H10
  | 11 => lookupWord 474 3037 6 16 10 2 g255H11
  | 12 => lookupWord 219 1201 7 15 9 2 g255H12
  | 13 => lookupWord 39 401 4 13 7 2 g255H13
  | 14 => lookupWord 5 59 1 10 4 2 g255H14
  | _ => fun _ => none
def g255 : Forest := ⟨255,14,fun i => g255Y[i]?.getD (0,0),g255C,g255A,g255L,g255I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P7_0 : block g255 7 0 3=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B7 : block g255 7 0 3=true := g255P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P8_0 : block g255 8 0 9=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P8_9 : block g255 8 9 76=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P8_85 : block g255 8 85 14=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B8 : block g255 8 0 99=true := (@block_merge g255 8 0 9 90 g255P8_0 (@block_merge g255 8 9 76 14 g255P8_9 g255P8_85))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P9_0 : block g255 9 0 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P9_96 : block g255 9 96 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P9_192 : block g255 9 192 87=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P9_279 : block g255 9 279 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P9_375 : block g255 9 375 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P9_471 : block g255 9 471 93=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P9_564 : block g255 9 564 28=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B9 : block g255 9 0 592=true := (@block_merge g255 9 0 279 313 (@block_merge g255 9 0 96 183 g255P9_0 (@block_merge g255 9 96 96 87 g255P9_96 g255P9_192)) (@block_merge g255 9 279 192 121 (@block_merge g255 9 279 96 96 g255P9_279 g255P9_375) (@block_merge g255 9 471 93 28 g255P9_471 g255P9_564)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_0 : block g255 10 0 58=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_58 : block g255 10 58 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_154 : block g255 10 154 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_250 : block g255 10 250 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_346 : block g255 10 346 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_442 : block g255 10 442 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_538 : block g255 10 538 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_634 : block g255 10 634 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_730 : block g255 10 730 16=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_746 : block g255 10 746 96=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_842 : block g255 10 842 96=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_938 : block g255 10 938 57=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_995 : block g255 10 995 6=true := by
  apply cellsBlock (ar:=11) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B10 : block g255 10 0 1001=true := (@block_merge g255 10 0 538 463 (@block_merge g255 10 0 250 288 (@block_merge g255 10 0 58 192 g255P10_0 (@block_merge g255 10 58 96 96 g255P10_58 g255P10_154)) (@block_merge g255 10 250 96 192 g255P10_250 (@block_merge g255 10 346 96 96 g255P10_346 g255P10_442))) (@block_merge g255 10 538 208 255 (@block_merge g255 10 538 96 112 g255P10_538 (@block_merge g255 10 634 96 16 g255P10_634 g255P10_730)) (@block_merge g255 10 746 192 63 (@block_merge g255 10 746 96 96 g255P10_746 g255P10_842) (@block_merge g255 10 938 57 6 g255P10_938 g255P10_995))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P11_0 : block g255 11 0 6=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P11_6 : block g255 11 6 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P11_102 : block g255 11 102 90=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P11_192 : block g255 11 192 96=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P11_288 : block g255 11 288 96=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P11_384 : block g255 11 384 44=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P11_428 : block g255 11 428 19=true := by
  apply cellsBlock (ar:=11) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B11 : block g255 11 0 447=true := (@block_merge g255 11 0 192 255 (@block_merge g255 11 0 6 186 g255P11_0 (@block_merge g255 11 6 96 90 g255P11_6 g255P11_102)) (@block_merge g255 11 192 192 63 (@block_merge g255 11 192 96 96 g255P11_192 g255P11_288) (@block_merge g255 11 384 44 19 g255P11_384 g255P11_428)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P12_0 : block g255 12 0 48=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P12_48 : block g255 12 48 30=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B12 : block g255 12 0 78=true := (@block_merge g255 12 0 48 30 g255P12_0 g255P12_48)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P13_0 : block g255 13 0 2=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P13_2 : block g255 13 2 9=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B13 : block g255 13 0 11=true := (@block_merge g255 13 0 2 9 g255P13_0 g255P13_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P14_0 : block g255 14 0 1=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B14 : block g255 14 0 1=true := g255P14_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255T : checkedTables g255 14 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g255 0 0 0 = true)
  · exact (rfl : block g255 1 0 0 = true)
  · exact (rfl : block g255 2 0 0 = true)
  · exact (rfl : block g255 3 0 0 = true)
  · exact (rfl : block g255 4 0 0 = true)
  · exact (rfl : block g255 5 0 0 = true)
  · exact (rfl : block g255 6 0 0 = true)
  · exact g255B7
  · exact g255B8
  · exact g255B9
  · exact g255B10
  · exact g255B11
  · exact g255B12
  · exact g255B13
  · exact g255B14
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255G : graphValid g255 (boundsBefore K247) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255R : Impossible true graph 14 sevenInputs.toFinset := by
  rw [show graph = targetOf g255 by decide +kernel]
  exact root_index (g:=g255) (top:=14) (i:=0) (before_sound K247 V247) g255G g255T (by decide) (by decide +kernel)

end PEqualNP.Outside.L_meta_52624

open PEqualNP.Outside.L_meta_52624 in
theorem PEqualNP.Outside.L_meta_52624 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gates o fit _ correct
  exact replaceShort g255R gates o fit correct
