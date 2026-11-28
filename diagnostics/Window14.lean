import PEqualNP.Defs

-- The two-mode live-state and cofactor checker follows L_meta_1674 and L_meta_670.
-- The graph, restrictions and all search certificates below are for L_meta_52458.

-- Shared forest and cofactor certificates from L_meta_1674 and PR 11111 for L_meta_1677.
-- The original credit line is retained below. The two root certificates here cover the unpinned graph.

-- The checker and the bound certificates are adapted from PEqualNP/Outside/L_meta_1667.lean (Apache-2.0).
-- Two modes: u=false are monotone runs (AND, OR); u=true are runs up to complement, where negation is free.
namespace PEqualNP.Outside.L_meta_52458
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
def graph : Sig := (BitVec.ofNat 512 (word80 [0xffffffff,0xffffffffffffffffffff,0xfffefffffffefffffefc,0xfffefffaeeeeee00ffff,0xffffffffffffffffffff,0xfffffffefffffffeffff,0xfefcfffefffaeeeeee00]))
def sample (r : Row) (j : Fin 9) := bit r (inputs.getD j.val zero)
def edge (x : Fin 9 → Bool) : Bool :=
  (x 0 && x 3) || (x 1 && x 3) || (x 0 && x 4) || (x 1 && x 4) || (x 0 && x 5) || (x 2 && x 5) || (x 3 && x 5) || (x 1 && x 6) || (x 2 && x 6) || (x 4 && x 6) || (x 0 && x 7) || (x 1 && x 7) || (x 2 && x 7) || (x 3 && x 7) || (x 4 && x 7) || (x 5 && x 7) || (x 6 && x 7)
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
  (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 0 &&& x 5) ||| (x 2 &&& x 5) ||| (x 3 &&& x 5) ||| (x 1 &&& x 6) ||| (x 2 &&& x 6) ||| (x 4 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 7) ||| (x 2 &&& x 7) ||| (x 3 &&& x 7) ||| (x 4 &&& x 7) ||| (x 5 &&& x 7) ||| (x 6 &&& x 7)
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
  (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 0 &&& x 5) ||| (x 2 &&& x 5) ||| (x 3 &&& x 5) ||| (x 1 &&& x 6) ||| (x 2 &&& x 6) ||| (x 4 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 7) ||| (x 2 &&& x 7) ||| (x 3 &&& x 7) ||| (x 4 &&& x 7) ||| (x 5 &&& x 7) ||| (x 6 &&& x 7)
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



def target (x : Fin 8 → Bool) : Bool := decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)
def smallCircuit : Circuit := ⟨[⟨.or,[0,1]⟩,⟨.or,[0,2]⟩,⟨.or,[3,9]⟩,⟨.or,[1,2]⟩,⟨.or,[4,11]⟩,⟨.or,[3,4]⟩,⟨.or,[5,6]⟩,⟨.or,[5,7]⟩,⟨.or,[6,7]⟩,⟨.and,[15,10]⟩,⟨.and,[16,12]⟩,⟨.and,[13,8]⟩,⟨.and,[7,14]⟩,⟨.or,[17,18]⟩,⟨.or,[21,19]⟩,⟨.or,[22,20]⟩], 23⟩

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

def lowRow (i : Fin 8) : Row := Fin.ofNat 512 (1 <<< ([3, 3, 5, 0, 0, 0, 1, 0] : List Nat).getD i.val 0)
def highRow (i : Fin 8) : Row := Fin.ofNat 512 ((1 <<< i.val) ||| (1 <<< ([3, 3, 5, 0, 0, 0, 1, 0] : List Nat).getD i.val 0))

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
    (lower : Impossible true graph 13 sevenInputs.toFinset) (gates : List Gate) (o : Nat) (hsize : gates.length ≠ 15)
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
def g41Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x3ff63ff63ff63ff63f,0xf63ff63ff63ff63ff63f])),(BitVec.ofNat 152 (word80 [0x492049204920492049,0x20492049204920492049]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xc7fbc7fbc7fbc7fbc7,0xfbc7fbc7fbc7fbc7fbc7])),(BitVec.ofNat 152 (word80 [0x924092409240924092,0x40924092409240924092]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xf8fdf8fdf8fdf8fdf8,0xfdf8fdf8fdf8fdf8fdf8])),(BitVec.ofNat 152 (word80 [0x248124812481248124,0x81248124812481248124]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g41C : List ColumnInfo := []
def g41A : List (List Nat) := [[],[83],[48],[48,80],[80,48],[80]]
def g41D3 (j : Nat) := if j=0 then 0x7 else 0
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
def K41 := extendKnown [] 4 [(41,[]),(82,[16,67,101]),(137,[117,101]),(138,[16,117,101]),(145,[67,117,101]),(146,[16,67,117,101]),(161,[83,67,116,100]),(164,[32,16,83,67,116,100]),(168,[48,16,33,82,66,116,100]),(194,[16,99,67,117]),(196,[32,16,99,67,117])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V41 : Known true K41 := extend_ok (m:=41) baseKnown low41 (by decide +kernel)
def g43Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x3de871ff81fc7ffc7b,0xd0e3ff03f8fff8f7a1c7])),(BitVec.ofNat 152 (word80 [0x81a892451429080903,0x51248a2852101206a249]))),((BitVec.ofNat 152 (word80 [0xc6980e3ffe007cff8d,0x301c7ffc00f9ff1a6038])),(BitVec.ofNat 152 (word80 [0x169adb66193212902d,0x35b6cc326425205a6b6d]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfb978fffffff80fff7,0x2f1fffffff01ffee5e3f])),(BitVec.ofNat 152 (word80 [0x124882040202000,0x2491040804040000492]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x66ff03fffffff000c,0xdfe07ffffffe0019bfc0])),(BitVec.ofNat 152 (word80 [0x26464930418040c24c,0x8c926083008184991924]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g43C : List ColumnInfo := [(2,0,41,0,4)]
def g43A : List (List Nat) := [[],[80]]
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
theorem g43G : graphValid g43 (boundsBefore K41) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low43 : Lower true (varsX 43) (graphGoal 43) 5 := lower_forest (g:=g43) (i:=0) (hints:=51) (before_sound K41 V41) g43G g43T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K43 := extendKnown K41 5 [(43,[]),(45,[33,83]),(57,[48,65,33]),(142,[16,32,115,83,101]),(149,[33,115,67,84,101]),(150,[16,32,115,67,84,101]),(163,[115,67,100]),(166,[32,115,67,100]),(178,[16,80,32,115,66,99]),(180,[32,65,115,99]),(184,[48,65,32,114,98]),(204,[32,49,113,65,101,84]),(226,[16,80,32,115,66,100,67]),(232,[48,97,32,114,65,66])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V43 : Known true K43 := extend_ok (m:=43) V41 low43 (by decide +kernel)
def g46Y : Array (Bits × Bits) := #[(0x0,0x0),((BitVec.ofNat 152 (word80 [0xf5e207ff01fc7e3ff5,0xe207ff01fc7e3ff5e207])),(BitVec.ofNat 152 (word80 [0x15616d8a942904a215,0x616d8a942904a215616d]))),((BitVec.ofNat 152 (word80 [0x1bd038fffe007fff1b,0xd038fffe007fff1bd038])),(BitVec.ofNat 152 (word80 [0x5ac0db2c18b228045a,0xc0db2c18b228045ac0db]))),((BitVec.ofNat 152 (word80 [0xecefc7ffffff803fec,0xefc7ffffff803fecefc7])),(BitVec.ofNat 152 (word80 [0x88a923020c0310808,0x8a923020c03108088a92]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x1b3df8ffffffffc01b,0x3df8ffffffffc01b3df8])),(BitVec.ofNat 152 (word80 [0x813524c0c100403081,0x3524c0c1004030813524]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g46C : List ColumnInfo := []
def g46A : List (List Nat) := [[],[33,83]]
def g46D3 (j : Nat) := if j=0 then 0xf else 0
def g46L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g46D3)
  | _ => emptyPacking
def g46I (_ _ : Nat) : Option (Nat × Nat) := none
def g46 : Forest := ⟨46,3,fun i => g46Y[i]?.getD (0,0),g46C,g46A,g46L,g46I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g46P3_0 : block g46 3 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g46B3 : block g46 3 0 1=true := g46P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g46T : checkedTables g46 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g46 0 0 0 = true)
  · exact (rfl : block g46 1 0 0 = true)
  · exact (rfl : block g46 2 0 0 = true)
  · exact g46B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g46G : graphValid g46 (boundsBefore K43) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low46 : Lower true (varsX 46) (graphGoal 46) 4 := lower_forest (g:=g46) (i:=0) (hints:=2102576) (before_sound K43 V43) g46G g46T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K46 := extendKnown K43 4 [(46,[]),(51,[32,80,67]),(53,[16,32,64,83,48]),(58,[65,82,49,50]),(75,[32,16,97,81]),(78,[33,49,97,81]),(102,[82,99,67]),(106,[81,98,66]),(108,[49,98,81,65,66])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V46 : Known true K46 := extend_ok (m:=46) V43 low46 (by decide +kernel)
def g139Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfe7d01c7fc0fc7cfe7,0xd01c7fc0fc7cfe7d01c7])),(BitVec.ofNat 152 (word80 [0x51d124928a290a051,0xd124928a290a051d1249]))),((BitVec.ofNat 152 (word80 [0x3f8b8e38fff007f3f8,0xb8e38fff007f3f8b8e38])),(BitVec.ofNat 152 (word80 [0x884b924930c3210884,0xb924930c3210884b9249]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x3fe7703ffffff803fe,0x7703ffffff803fe7703f])),(BitVec.ofNat 152 (word80 [0x100024924104020100,0x2492410402010002492]))),(0x0,0x0),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xc018ffc0fffffffc01,0x8ffc0fffffffc018ffc0])),(BitVec.ofNat 152 (word80 [0x200049248208040200,0x4924820804020004924]))),(0x0,0x0)]
def g139C : List ColumnInfo := [(1,0,138,0,4)]
def g139A : List (List Nat) := [[],[115],[16],[16,115]]
def g139D4 (j : Nat) := if j=0 then 0x1f else 0
def g139L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g139D4)
  | _ => emptyPacking
def g139I (_ _ : Nat) : Option (Nat × Nat) := none
def g139 : Forest := ⟨139,4,fun i => g139Y[i]?.getD (0,0),g139C,g139A,g139L,g139I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g139P4_0 : block g139 4 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g139B4 : block g139 4 0 1=true := g139P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g139T : checkedTables g139 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g139 0 0 0 = true)
  · exact (rfl : block g139 1 0 0 = true)
  · exact (rfl : block g139 2 0 0 = true)
  · exact (rfl : block g139 3 0 0 = true)
  · exact g139B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g139G : graphValid g139 (boundsBefore K46) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low139 : Lower true (varsX 139) (graphGoal 139) 5 := lower_forest (g:=g139) (i:=0) (hints:=51) (before_sound K46 V46) g139G g139T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K139 := extendKnown K46 5 [(147,[67]),(153,[48,65,33]),(154,[48,65,32,33]),(165,[33,83,67]),(170,[16,80,32,66]),(172,[32,49,81,65]),(177,[64,81,33,48,50]),(198,[16,32,99,67,84]),(202,[48,97,32,33,66,84]),(228,[80,97,32,50,65])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V139 : Known true K139 := extend_ok (m:=139) V46 low139 (by decide +kernel)
def g169Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xdf7ec03c3ffe0fbefd,0x80787ffc1f7dfb00f0ff])),(BitVec.ofNat 152 (word80 [0x820404444444210408,0x8888888420810111111]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x1fbf43c3c3fff03f7e,0x878787ffe07efd0f0f0f])),(BitVec.ofNat 152 (word80 [0x40808888888420810,0x11111110841020222222]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xe03fbc03fc3fffc07f,0x7807f87fff80fef00ff0])),(BitVec.ofNat 152 (word80 [0x81011111110841020,0x22222221082040444444]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffc03ffc003fffff80,0x7ff8007fffff00fff000])),(BitVec.ofNat 152 (word80 [0x102022222221082040,0x44444442104080888888]))),(0x0,0x0)]
def g169C : List ColumnInfo := [(1,0,168,0,4),(8,0,161,0,4),(32,0,137,0,4),(128,0,41,0,4)]
def g169A : List (List Nat) := [[],[117],[83],[83,115],[115,83],[115],[48],[48,117],[48,80],[48,80,112],[48,112,80],[48,112],[80,48],[80,48,115],[80],[80,112],[80,115],[80,115,48],[112,48,83],[112,48],[112,80],[112],[112,83,48],[112,83]]
def g169D3 := limbs80 #[#[0x23ea6a1221e12148110,0x8028]]
def g169D4 := limbs80 #[#[0x2fd0910bd42443e48110,0x609085870]]
def g169H4 (j : Nat) := if j=0 then 0x22e else 0
def g169D5 (j : Nat) := if j=0 then 0xd1027d10 else 0
def g169H5 := limbs80 #[#[0xa00716920c004c5720,0x241410000]]
def g169D6 (j : Nat) := if j=0 then 0x3904f else 0
def g169H6 := limbs80 #[#[0x0,0x88274228000000002a0,0x281]]
def g169L : Nat → Packing
  | 3 => (2,3,2,0,0,5,0,g169D3)
  | 4 => (3,2,2,0,0,5,0,g169D4)
  | 5 => (1,1,2,0,0,0,0,g169D5)
  | 6 => (1,0,2,0,0,0,0,g169D6)
  | _ => emptyPacking
def g169I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 1 2 0 5 1 0 g169H4
  | 5 => lookupWord 2 13 3 9 2 3 g169H5
  | 6 => lookupWord 1 23 0 9 0 5 g169H6
  | _ => fun _ => none
def g169 : Forest := ⟨169,6,fun i => g169Y[i]?.getD (0,0),g169C,g169A,g169L,g169I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g169P3_0 : block g169 3 0 2=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g169B3 : block g169 3 0 2=true := g169P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g169P4_0 : block g169 4 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g169B4 : block g169 4 0 3=true := g169P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g169P5_0 : block g169 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g169B5 : block g169 5 0 1=true := g169P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g169P6_0 : block g169 6 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g169B6 : block g169 6 0 1=true := g169P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g169T : checkedTables g169 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g169 0 0 0 = true)
  · exact (rfl : block g169 1 0 0 = true)
  · exact (rfl : block g169 2 0 0 = true)
  · exact g169B3
  · exact g169B4
  · exact g169B5
  · exact g169B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g169G : graphValid g169 (boundsBefore K139) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low169 : Lower true (varsX 169) (graphGoal 169) 7 := lower_forest (g:=g169) (i:=0) (hints:=3) (before_sound K139 V139) g169G g169T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K169 := extendKnown K139 7 [(169,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V169 : Known true K169 := extend_ok (m:=169) V139 low169 (by decide +kernel)
def g47Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x7ff003ff80fffffff0,0x3ffffe03ff4b19901c7])),(BitVec.ofNat 152 (word80 [0x2a1a8251a148a02a1,0xa84a0a458a44b1811249]))),((BitVec.ofNat 152 (word80 [0x7ffffc0000ffc07fff,0xfc00ffffc068db260038])),(BitVec.ofNat 152 (word80 [0x44c132362c191344c9,0x326c8c891360d3265b6d]))),((BitVec.ofNat 152 (word80 [0x7fffffffff00007fff,0xffff0000000ff00e8e00])),(BitVec.ofNat 152 (word80 [0x1705c0b8305e1c1701,0xc0702f0e1c0db00eb6db]))),((BitVec.ofNat 152 (word80 [0x800000000000007fff,0xffffffffff99af6d703f])),(BitVec.ofNat 152 (word80 [0x180600c04060201802,0x80300000190c082492]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffffffffff8000,0x6754f2ffc0])),(BitVec.ofNat 152 (word80 [0x60080300008000600c,0x300c010202240704924]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g47C : List ColumnInfo := [(2,0,45,0,5)]
def g47A : List (List Nat) := [[],[33,83]]
def g47D5 (j : Nat) := if j=0 then 0x3f else 0
def g47L : Nat → Packing
  | 5 => (1,0,1,0,0,0,0,g47D5)
  | _ => emptyPacking
def g47I (_ _ : Nat) : Option (Nat × Nat) := none
def g47 : Forest := ⟨47,5,fun i => g47Y[i]?.getD (0,0),g47C,g47A,g47L,g47I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P5_0 : block g47 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g47B5 : block g47 5 0 1=true := g47P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47T : checkedTables g47 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g47 0 0 0 = true)
  · exact (rfl : block g47 1 0 0 = true)
  · exact (rfl : block g47 2 0 0 = true)
  · exact (rfl : block g47 3 0 0 = true)
  · exact (rfl : block g47 4 0 0 = true)
  · exact g47B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47G : graphValid g47 (boundsBefore K169) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low47 : Lower true (varsX 47) (graphGoal 47) 6 := lower_forest (g:=g47) (i:=0) (hints:=1331) (before_sound K169 V169) g47G g47T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K47 := extendKnown K169 6 [(47,[]),(61,[48,33,65,80])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V47 : Known true K47 := extend_ok (m:=47) V169 low47 (by decide +kernel)
def g55Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xe003ffc07ffffffe00,0x3fffff80ffd386b20f0f])),(BitVec.ofNat 152 (word80 [0x41a8128d052280541a,0x82502916291304a21111]))),((BitVec.ofNat 152 (word80 [0xfffc00007ff01fffff,0xc007ffff01a37d4800f0])),(BitVec.ofNat 152 (word80 [0x81311b160644c89893,0x136232244d835c485555]))),((BitVec.ofNat 152 (word80 [0xffffffff80001fffff,0xfff80000003f407df000])),(BitVec.ofNat 152 (word80 [0x5c05c18178702e01c,0x380bc38703340753333]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x1fffff,0xfffffffffe663f7600ff])),(BitVec.ofNat 152 (word80 [0x160260205808130120,0x2404c00000642314aaaa]))),((BitVec.ofNat 152 (word80 [0xffffffffffffe00000,0x19dd38dff00])),(BitVec.ofNat 152 (word80 [0x1803800060001c01c0,0x38070040808c9308cccc]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g55C : List ColumnInfo := []
def g55A : List (List Nat) := [[],[33,84]]
def g55D4 (j : Nat) := if j=0 then 0x1f else 0
def g55L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g55D4)
  | _ => emptyPacking
def g55I (_ _ : Nat) : Option (Nat × Nat) := none
def g55 : Forest := ⟨55,4,fun i => g55Y[i]?.getD (0,0),g55C,g55A,g55L,g55I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55P4_0 : block g55 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g55B4 : block g55 4 0 1=true := g55P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55T : checkedTables g55 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g55 0 0 0 = true)
  · exact (rfl : block g55 1 0 0 = true)
  · exact (rfl : block g55 2 0 0 = true)
  · exact (rfl : block g55 3 0 0 = true)
  · exact g55B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55G : graphValid g55 (boundsBefore K47) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low55 : Lower true (varsX 55) (graphGoal 55) 5 := lower_forest (g:=g55) (i:=0) (hints:=1348) (before_sound K47 V47) g55G g55T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K55 := extendKnown K47 5 [(55,[]),(79,[16,67,101]),(103,[32,16,84,100])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V55 : Known true K55 := extend_ok (m:=55) V47 low55 (by decide +kernel)
def g59Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfe00ffc3fffff007ff,0xfe1fff0fe563130f0f0f])),(BitVec.ofNat 152 (word80 [0x140a02880800a05028,0x4400220814203111111]))),((BitVec.ofNat 152 (word80 [0xffff0003fc3ffff803,0xffe1fff0159ea900f0f0])),(BitVec.ofNat 152 (word80 [0x180c43101090c46231,0x8048402058e09555555]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffffffc003ffffffc,0x1ffff2a9766f000ff])),(BitVec.ofNat 152 (word80 [0xa0501400a105008040,0x50882800281160222222]))),((BitVec.ofNat 152 (word80 [0x3fffffff,0xfffe00001369f800ff00])),(BitVec.ofNat 152 (word80 [0xc1609822c226090482,0x600130441221f0aaaaaa]))),((BitVec.ofNat 152 (word80 [0xffffffffffc0000000,0xcea8c5ff0000])),(BitVec.ofNat 152 (word80 [0x180e00300380e0703,0x8111c08846a884cccccc]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g59C : List ColumnInfo := [(2,0,57,0,5)]
def g59A : List (List Nat) := [[],[48,65]]
def g59D5 (j : Nat) := if j=0 then 0x3f else 0
def g59L : Nat → Packing
  | 5 => (1,0,1,0,0,0,0,g59D5)
  | _ => emptyPacking
def g59I (_ _ : Nat) : Option (Nat × Nat) := none
def g59 : Forest := ⟨59,5,fun i => g59Y[i]?.getD (0,0),g59C,g59A,g59L,g59I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59P5_0 : block g59 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g59B5 : block g59 5 0 1=true := g59P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59T : checkedTables g59 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g59 0 0 0 = true)
  · exact (rfl : block g59 1 0 0 = true)
  · exact (rfl : block g59 2 0 0 = true)
  · exact (rfl : block g59 3 0 0 = true)
  · exact (rfl : block g59 4 0 0 = true)
  · exact g59B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59G : graphValid g59 (boundsBefore K55) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low59 : Lower true (varsX 59) (graphGoal 59) 6 := lower_forest (g:=g59) (i:=0) (hints:=51) (before_sound K55 V55) g59G g59T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K59 := extendKnown K55 6 [(59,[]),(91,[16,67,101])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V59 : Known true K59 := extend_ok (m:=59) V55 low59 (by decide +kernel)
def g107Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xe007fffe1ffc00ffe1,0xfffffc3cf28ce6007c1f])),(BitVec.ofNat 152 (word80 [0x4850280444288a2144,0x420208803208c65294a5]))),((BitVec.ofNat 152 (word80 [0xfff803ffffffff0001,0xff0fffc3517a93f003e0])),(BitVec.ofNat 152 (word80 [0x8261304801300c0988,0x420900a413882318c63]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffffc001ffffffffe,0xffffcadd91c0f83ff])),(BitVec.ofNat 152 (word80 [0x8041108841104200,0x8844200084c018842108]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x1fffffffff,0xfff000004f27e80ffc00])),(BitVec.ofNat 152 (word80 [0x130582611182208c01,0x1008c110492721294a52]))),((BitVec.ofNat 152 (word80 [0xffffffffe000000000,0x33aa61bf00000])),(BitVec.ofNat 152 (word80 [0x1c0603801e03c0f011,0xe08f02213a8619ce739c]))),(0x0,0x0),(0x0,0x0)]
def g107C : List ColumnInfo := [(0,64,41,2,5),(64,0,43,0,5),(1,0,106,0,4),(2,64,41,0,4),(32,0,75,0,4)]
def g107A : List (List Nat) := [[],[80]]
def g107D4 (j : Nat) := if j=0 then 0x57d4d20 else 0
def g107D5 := limbs80 #[#[0x480e140fd30ff20fd20,0x4088]]
def g107H5 (j : Nat) := if j=0 then 0x0 else 0
def g107D6 (j : Nat) := if j=0 then 0x18989f else 0
def g107H6 (j : Nat) := if j=0 then 0x186af839c8000 else 0
def g107L : Nat → Packing
  | 4 => (1,2,3,0,0,0,0,g107D4)
  | 5 => (3,1,3,0,0,5,0,g107D5)
  | 6 => (1,0,3,0,0,0,0,g107D6)
  | _ => emptyPacking
def g107I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 2 0 4 0 0 g107H5
  | 6 => lookupWord 1 7 0 7 2 1 g107H6
  | _ => fun _ => none
def g107 : Forest := ⟨107,6,fun i => g107Y[i]?.getD (0,0),g107C,g107A,g107L,g107I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g107P4_0 : block g107 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g107B4 : block g107 4 0 1=true := g107P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g107P5_0 : block g107 5 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g107B5 : block g107 5 0 3=true := g107P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g107P6_0 : block g107 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g107B6 : block g107 6 0 1=true := g107P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g107T : checkedTables g107 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g107 0 0 0 = true)
  · exact (rfl : block g107 1 0 0 = true)
  · exact (rfl : block g107 2 0 0 = true)
  · exact (rfl : block g107 3 0 0 = true)
  · exact g107B4
  · exact g107B5
  · exact g107B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g107G : graphValid g107 (boundsBefore K59) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low107 : Lower true (varsX 107) (graphGoal 107) 7 := lower_forest (g:=g107) (i:=0) (hints:=16777267) (before_sound K59 V59) g107G g107T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K107 := extendKnown K59 7 [(107,[]),(109,[33,83]),(115,[16,67,101]),(121,[48,65,33]),(122,[64,49,32,101])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V107 : Known true K107 := extend_ok (m:=107) V59 low107 (by decide +kernel)
def g110Y : Array (Bits × Bits) := #[(0x0,0x0),((BitVec.ofNat 152 (word80 [0xf007ffff87fff003ff,0xff87fffa0f5a40f801f])),(BitVec.ofNat 152 (word80 [0xa25114211008a1280a,0x201108822015a45294a5]))),((BitVec.ofNat 152 (word80 [0xfff801fff87ffffc00,0xfffffc0335af3f003e0])),(BitVec.ofNat 152 (word80 [0xc060580a0102c0302c,0x40a00108215832318c63]))),((BitVec.ofNat 152 (word80 [0xfffffe00007fffffff,0xf0007ffccfd11c007c1f])),(BitVec.ofNat 152 (word80 [0x80608c2223044130,0x4c22200c3c018a5294a]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x7fffffff,0xffff80004d2fe8007fe0])),(BitVec.ofNat 152 (word80 [0xb058130444c098240,0x9004c100c27c14a5294]))),((BitVec.ofNat 152 (word80 [0xffffffffff80000000,0x33aa61bff8000])),(BitVec.ofNat 152 (word80 [0xc0601c000700e0380,0x8e0470211aa2098c6318]))),(0x0,0x0),(0x0,0x0)]
def g110C : List ColumnInfo := [(2,0,108,0,4),(4,0,106,0,4),(8,0,102,0,4),(32,0,78,0,4),(64,0,46,0,4)]
def g110A : List (List Nat) := [[],[82,99],[33,83],[33,49,97,81],[49,101],[49,98,81,33],[81,33,50,99],[81,98],[97,50],[97,82,49,50]]
def g110D4 (j : Nat) := if j=0 then 0x4fd5110 else 0
def g110D5 (j : Nat) := if j=0 then 0x101a0fd20fd10 else 0
def g110H5 (j : Nat) := if j=0 then 0xe else 0
def g110D6 (j : Nat) := if j=0 then 0x23440bf else 0
def g110H6 := limbs80 #[#[0x9c008daa2cd801794309,0x306d4]]
def g110L : Nat → Packing
  | 4 => (1,2,3,0,0,0,0,g110D4)
  | 5 => (2,1,3,0,0,4,0,g110D5)
  | 6 => (1,0,3,0,0,0,0,g110D6)
  | _ => emptyPacking
def g110I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 2 0 4 0 0 g110H5
  | 6 => lookupWord 2 13 1 8 1 3 g110H6
  | _ => fun _ => none
def g110 : Forest := ⟨110,6,fun i => g110Y[i]?.getD (0,0),g110C,g110A,g110L,g110I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g110P4_0 : block g110 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g110B4 : block g110 4 0 1=true := g110P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g110P5_0 : block g110 5 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g110B5 : block g110 5 0 2=true := g110P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g110P6_0 : block g110 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g110B6 : block g110 6 0 1=true := g110P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g110T : checkedTables g110 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g110 0 0 0 = true)
  · exact (rfl : block g110 1 0 0 = true)
  · exact (rfl : block g110 2 0 0 = true)
  · exact (rfl : block g110 3 0 0 = true)
  · exact g110B4
  · exact g110B5
  · exact g110B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g110G : graphValid g110 (boundsBefore K107) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low110 : Lower true (varsX 110) (graphGoal 110) 7 := lower_forest (g:=g110) (i:=0) (hints:=18879792) (before_sound K107 V107) g110G g110T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K110 := extendKnown K107 7 [(110,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V110 : Known true K110 := extend_ok (m:=110) V107 low110 (by decide +kernel)
def g143Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xffc00ffc07fe03fff,0xe00ffffe07f469d401c7])),(BitVec.ofNat 152 (word80 [0xa0a86a128d0a458a05,0x46a250a4b29029d49249]))),((BitVec.ofNat 152 (word80 [0xfffff00007fffc07f,0xfff007fff813a68c0e38])),(BitVec.ofNat 152 (word80 [0xc1304c1b160c891309,0x84c360c924d1a28c9249]))),((BitVec.ofNat 152 (word80 [0xfffffffff8000007f,0xfffff800000bc8b47000])),(BitVec.ofNat 152 (word80 [0x5c1705c182f0e1c2e,0x70382f1c70bc8b5b6db]))),((BitVec.ofNat 152 (word80 [0xf0000000000000007f,0xffffffffffe6fe67803f])),(BitVec.ofNat 152 (word80 [0x60180602030102030,0x8040300000654212492]))),(0x0,0x0),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffffffffffff80,0x1911bbffc0])),(BitVec.ofNat 152 (word80 [0x80200800040000040,0x10080400000000024924]))),(0x0,0x0)]
def g143C : List ColumnInfo := [(1,0,142,0,5)]
def g143A : List (List Nat) := [[],[16]]
def g143D5 (j : Nat) := if j=0 then 0x3f else 0
def g143L : Nat → Packing
  | 5 => (1,0,1,0,0,0,0,g143D5)
  | _ => emptyPacking
def g143I (_ _ : Nat) : Option (Nat × Nat) := none
def g143 : Forest := ⟨143,5,fun i => g143Y[i]?.getD (0,0),g143C,g143A,g143L,g143I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g143P5_0 : block g143 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g143B5 : block g143 5 0 1=true := g143P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g143T : checkedTables g143 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g143 0 0 0 = true)
  · exact (rfl : block g143 1 0 0 = true)
  · exact (rfl : block g143 2 0 0 = true)
  · exact (rfl : block g143 3 0 0 = true)
  · exact (rfl : block g143 4 0 0 = true)
  · exact g143B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g143G : graphValid g143 (boundsBefore K110) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low143 : Lower true (varsX 143) (graphGoal 143) 6 := lower_forest (g:=g143) (i:=0) (hints:=1843) (before_sound K110 V110) g143G g143T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K143 := extendKnown K110 6 [(151,[67]),(167,[33,83,67])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V143 : Known true K143 := extend_ok (m:=143) V110 low143 (by decide +kernel)
def g155Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x1fe1fe01fe1fc3ffc,0x7ffe3ff1ecd460071c7])),(BitVec.ofNat 152 (word80 [0x141441414144088028,0x50a04802424506249249]))),((BitVec.ofNat 152 (word80 [0xfe001fffe001ffc3ff,0xf80ffc7fe17493038e38])),(BitVec.ofNat 152 (word80 [0x181881818188100830,0x60c08104095412249249]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x1ffffffe0003ff,0xfff0007ffcc2f51c003f])),(BitVec.ofNat 152 (word80 [0xa0a10a0a0a00a11140,0x810512280082e1492492]))),((BitVec.ofNat 152 (word80 [0xffffe00000000003ff,0xffffff80003b4be00fc0])),(BitVec.ofNat 152 (word80 [0xc0c00c0c0c10c22181,0x2060030902a49492492]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffffffffffffffc00,0x30628fff000])),(BitVec.ofNat 152 (word80 [0x10010101001000202,0x4080040000000924924]))),(0x0,0x0)]
def g155C : List ColumnInfo := [(1,0,154,0,5)]
def g155A : List (List Nat) := [[],[67],[16],[16,67],[48,65],[48,65,16],[64,49,16],[64,49]]
def g155D5 (j : Nat) := if j=0 then 0x3f else 0
def g155L : Nat → Packing
  | 5 => (1,0,1,0,0,0,0,g155D5)
  | _ => emptyPacking
def g155I (_ _ : Nat) : Option (Nat × Nat) := none
def g155 : Forest := ⟨155,5,fun i => g155Y[i]?.getD (0,0),g155C,g155A,g155L,g155I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g155P5_0 : block g155 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g155B5 : block g155 5 0 1=true := g155P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g155T : checkedTables g155 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g155 0 0 0 = true)
  · exact (rfl : block g155 1 0 0 = true)
  · exact (rfl : block g155 2 0 0 = true)
  · exact (rfl : block g155 3 0 0 = true)
  · exact (rfl : block g155 4 0 0 = true)
  · exact g155B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g155G : graphValid g155 (boundsBefore K143) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low155 : Lower true (varsX 155) (graphGoal 155) 6 := lower_forest (g:=g155) (i:=0) (hints:=51) (before_sound K143 V143) g155G g155T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K155 := extendKnown K143 6 [(155,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V155 : Known true K155 := extend_ok (m:=155) V143 low155 (by decide +kernel)
def g171Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x1fe3fc03fc3f8ffe0,0x3fc7fff1d67c000f0f0f])),(BitVec.ofNat 152 (word80 [0x141482828288120142,0x82904024047c11111111]))),((BitVec.ofNat 152 (word80 [0xfe003fffc003ff1fff,0xc007e7fe313b00f000f0])),(BitVec.ofNat 152 (word80 [0x189913131311204983,0x13209240b13b55555555]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x3ffffffc001fff,0xfff807ffc5a10f00f0ff])),(BitVec.ofNat 152 (word80 [0x202004040400400204,0x4010080000022222222]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffc0000000001fff,0xfffff8003bc8f000ff00])),(BitVec.ofNat 152 (word80 [0x40c018181821848c08,0x180203093b8044444444]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffffffffffe000,0x2816ffff0000])),(BitVec.ofNat 152 (word80 [0x810020202002001010,0x20040400000088888888]))),(0x0,0x0)]
def g171C : List ColumnInfo := [(2,0,169,0,7)]
def g171A : List (List Nat) := [[],[115],[80],[80,115]]
def g171D7 (j : Nat) := if j=0 then 0x3f else 0
def g171L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,g171D7)
  | _ => emptyPacking
def g171I (_ _ : Nat) : Option (Nat × Nat) := none
def g171 : Forest := ⟨171,7,fun i => g171Y[i]?.getD (0,0),g171C,g171A,g171L,g171I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g171P7_0 : block g171 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g171B7 : block g171 7 0 1=true := g171P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g171T : checkedTables g171 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g171 0 0 0 = true)
  · exact (rfl : block g171 1 0 0 = true)
  · exact (rfl : block g171 2 0 0 = true)
  · exact (rfl : block g171 3 0 0 = true)
  · exact (rfl : block g171 4 0 0 = true)
  · exact (rfl : block g171 5 0 0 = true)
  · exact (rfl : block g171 6 0 0 = true)
  · exact g171B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g171G : graphValid g171 (boundsBefore K155) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low171 : Lower true (varsX 171) (graphGoal 171) 8 := lower_forest (g:=g171) (i:=0) (hints:=51) (before_sound K155 V155) g171G g171T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K171 := extendKnown K155 8 [(171,[]),(185,[48,65,33])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V171 : Known true K171 := extend_ok (m:=171) V155 low171 (by decide +kernel)
def g174Y : Array (Bits × Bits) := #[(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfe1ff00ff87f87ffc0,0x3fc7f1ffd31dc000f00f])),(BitVec.ofNat 152 (word80 [0x1448a4a45121102292,0x82902488430dc5555555]))),((BitVec.ofNat 152 (word80 [0x1ffff0007ff87fff,0xc007fffc23ba600f00f0])),(BitVec.ofNat 152 (word80 [0x5882c0c1620a010b03,0xb214011219a63333333]))),((BitVec.ofNat 152 (word80 [0x1fffffff80007fff,0xfff801ff9c1f30f00f0f])),(BitVec.ofNat 152 (word80 [0x61030101800c220c04,0xc0188201c1222222222]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffe000000000007fff,0xfffffe000be4bf000ff0])),(BitVec.ofNat 152 (word80 [0x800c06060430443018,0x100200c2026494444444]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffffffffff8000,0x6442cffff000])),(BitVec.ofNat 152 (word80 [0x1008080040004020,0x20040100000008888888]))),(0x0,0x0)]
def g174C : List ColumnInfo := [(2,0,172,0,5),(4,0,170,0,5),(8,0,166,0,5),(32,0,142,0,5)]
def g174A : List (List Nat) := [[],[33,83]]
def g174D6 (j : Nat) := if j=0 then 0x2709f else 0
def g174L : Nat → Packing
  | 6 => (1,0,2,0,0,0,0,g174D6)
  | _ => emptyPacking
def g174I (_ _ : Nat) : Option (Nat × Nat) := none
def g174 : Forest := ⟨174,6,fun i => g174Y[i]?.getD (0,0),g174C,g174A,g174L,g174I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g174P6_0 : block g174 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g174B6 : block g174 6 0 1=true := g174P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g174T : checkedTables g174 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g174 0 0 0 = true)
  · exact (rfl : block g174 1 0 0 = true)
  · exact (rfl : block g174 2 0 0 = true)
  · exact (rfl : block g174 3 0 0 = true)
  · exact (rfl : block g174 4 0 0 = true)
  · exact (rfl : block g174 5 0 0 = true)
  · exact g174B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g174G : graphValid g174 (boundsBefore K171) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low174 : Lower true (varsX 174) (graphGoal 174) 7 := lower_forest (g:=g174) (i:=0) (hints:=270538032) (before_sound K171 V171) g174G g174T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K174 := extendKnown K171 7 [(174,[]),(179,[32,80,67]),(181,[16,32,64,83,48]),(186,[65,82,49,50]),(203,[32,16,97,81]),(206,[33,49,97,81]),(230,[82,99,67]),(234,[81,98,66]),(236,[49,98,81,65,66])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V174 : Known true K174 := extend_ok (m:=174) V171 low174 (by decide +kernel)
def g182Y : Array (Bits × Bits) := #[(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffc01ff87fc3fff00,0xffff1ffed2e680007c1f])),(BitVec.ofNat 152 (word80 [0x222894451108808a4a,0xa02444252268a5294a5]))),((BitVec.ofNat 152 (word80 [0xffffe0007ffc3ffff,0xffffe11773400f83e0])),(BitVec.ofNat 152 (word80 [0x40b018162050082c0c,0x2c140089146346318c63]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffff80003ffff,0xff001ffce8f541f0001f])),(BitVec.ofNat 152 (word80 [0x84c120980261113010,0x30588900a8d154a5294a]))),((BitVec.ofNat 152 (word80 [0xf0000000000003ffff,0xffffe0005f98fe0003e0])),(BitVec.ofNat 152 (word80 [0x701c0e0438221c060,0x40600e104b9898c6318c]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffffffffffffc0000,0x3280bbffffc00])),(BitVec.ofNat 152 (word80 [0x80201000400020080,0x80801000000021084210]))),(0x0,0x0)]
def g182C : List ColumnInfo := [(2,0,180,0,5),(4,0,178,0,5),(16,0,166,0,5),(32,0,150,0,5),(18,0,164,0,4),(36,0,146,0,4)]
def g182A : List (List Nat) := [[],[82],[33,84],[33,65,81],[65],[65,82],[81,33,66],[81,66]]
def g182D4 := limbs80 #[#[0x9bd89544426d6215110,0x31825f635474]]
def g182D5 := limbs80 #[#[0x7c54443f280885bd4940,0xfea8885f95110beaa221,0xbd4940bfa8a81fb40502,0xcc8d018160c02faa3a07,0x882188201141080d176b,0xc110204810001]]
def g182H5 := limbs80 #[#[0x0,0x1000000000000000900,0x88400000c20000]]
def g182D6 := limbs80 #[#[0x540a0380ff40fd40fd10,0x3140cc503]]
def g182H6 := limbs80 #[#[0xc0000000000000000089,0x4020000000000003c045,0x22170,0x18400,0x319f0c000000000,0xc0000000000000000000,0xc4,0x0,0x30700,0x0,0x1c60000000,0x0,0x0,0x6200000111c240000,0x0,0xf1400000000000000,0x5]]
def g182D7 (j : Nat) := if j=0 then 0x1605f else 0
def g182H7 := limbs80 #[#[0x58a500000004,0x20000358ba0062400000,0x391240000764000,0x2c200850000]]
def g182L : Nat → Packing
  | 4 => (3,3,3,0,0,4,0,g182D4)
  | 5 => (10,2,3,0,0,7,0,g182D5)
  | 6 => (3,1,3,0,0,6,0,g182D6)
  | 7 => (1,0,3,0,0,0,0,g182D7)
  | _ => emptyPacking
def g182I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 29 0 8 2 2 g182H5
  | 6 => lookupWord 4 137 2 10 4 2 g182H6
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
theorem g182G : graphValid g182 (boundsBefore K174) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low182 : Lower true (varsX 182) (graphGoal 182) 8 := lower_forest (g:=g182) (i:=0) (hints:=270599488) (before_sound K174 V174) g182G g182T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K182 := extendKnown K174 8 [(182,[]),(227,[32,16,84,100])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V182 : Known true K182 := extend_ok (m:=182) V174 low182 (by decide +kernel)
def g233Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xf87fc01ff0ff87ffc0,0x7fffff1fdb1b1000f0ff])),(BitVec.ofNat 152 (word80 [0x110884422211100891,0x2042240490b01111111]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x7fffe000fff87fff,0x80ffffe3b3e5200f0f0f])),(BitVec.ofNat 152 (word80 [0x221108844422011102,0x2408440832c402222222]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x7fffffff00007fff,0xff01fffc08bcf0f00ff0])),(BitVec.ofNat 152 (word80 [0x442211088044222204,0x85088010030f4444444]))),((BitVec.ofNat 152 (word80 [0xff8000000000007fff,0xfffe00000f46bf000000])),(BitVec.ofNat 152 (word80 [0x803c1e0f0878443c18,0x3060f0920f46b7777777]))),((BitVec.ofNat 152 (word80 [0xffffffffffffff8000,0x6442cffff000])),(BitVec.ofNat 152 (word80 [0x4020100080004020,0x40810000000008888888]))),(0x0,0x0)]
def g233C : List ColumnInfo := [(64,0,169,0,7)]
def g233A : List (List Nat) := [[],[83],[48],[48,80],[80,48],[80]]
def g233D7 (j : Nat) := if j=0 then 0x3f else 0
def g233L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,g233D7)
  | _ => emptyPacking
def g233I (_ _ : Nat) : Option (Nat × Nat) := none
def g233 : Forest := ⟨233,7,fun i => g233Y[i]?.getD (0,0),g233C,g233A,g233L,g233I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g233P7_0 : block g233 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g233B7 : block g233 7 0 1=true := g233P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g233T : checkedTables g233 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g233 0 0 0 = true)
  · exact (rfl : block g233 1 0 0 = true)
  · exact (rfl : block g233 2 0 0 = true)
  · exact (rfl : block g233 3 0 0 = true)
  · exact (rfl : block g233 4 0 0 = true)
  · exact (rfl : block g233 5 0 0 = true)
  · exact (rfl : block g233 6 0 0 = true)
  · exact g233B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g233G : graphValid g233 (boundsBefore K182) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low233 : Lower true (varsX 233) (graphGoal 233) 8 := lower_forest (g:=g233) (i:=0) (hints:=117440515) (before_sound K182 V182) g233G g233T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K233 := extendKnown K182 8 [(233,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V233 : Known true K233 := extend_ok (m:=233) V182 low233 (by decide +kernel)
def g63Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xffc0007fffffff001f,0xff4f09067e04b00f0f0f])),(BitVec.ofNat 152 (word80 [0xa8035004a005202c0,0x53060806620481111111]))),((BitVec.ofNat 152 (word80 [0xffffff8000ffffffe0,0x1b4baf6011d2000f0f0])),(BitVec.ofNat 152 (word80 [0x131026206c40640480,0x99b408b6001c25555555]))),((BitVec.ofNat 152 (word80 [0xffffffffff00000000,0x777c2b265300f00000])),(BitVec.ofNat 152 (word80 [0x5c05380a7015782f05,0xe0577c2a261303333333]))),((BitVec.ofNat 152 (word80 [0xffffffffffffffffff,0xfc81261697b3df0000ff])),(BitVec.ofNat 152 (word80 [0x6006400c8019804809,0x12600958312222222]))),(0x45d5e0f96d0000ff00,(BitVec.ofNat 152 (word80 [0x8027804f009e00700e,0x41d54099610aaaaaaa]))),(0x33a4dd980e26fff0000,(BitVec.ofNat 152 (word80 [0x38007000e0008010,0x2801d100606ccccccc]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g63C : List ColumnInfo := [(2,0,61,0,6)]
def g63A : List (List Nat) := [[],[48,65]]
def g63D6 (j : Nat) := if j=0 then 0x7f else 0
def g63L : Nat → Packing
  | 6 => (1,0,1,0,0,0,0,g63D6)
  | _ => emptyPacking
def g63I (_ _ : Nat) : Option (Nat × Nat) := none
def g63 : Forest := ⟨63,6,fun i => g63Y[i]?.getD (0,0),g63C,g63A,g63L,g63I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_0 : block g63 6 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B6 : block g63 6 0 1=true := g63P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63T : checkedTables g63 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g63 0 0 0 = true)
  · exact (rfl : block g63 1 0 0 = true)
  · exact (rfl : block g63 2 0 0 = true)
  · exact (rfl : block g63 3 0 0 = true)
  · exact (rfl : block g63 4 0 0 = true)
  · exact (rfl : block g63 5 0 0 = true)
  · exact g63B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63G : graphValid g63 (boundsBefore K233) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low63 : Lower true (varsX 63) (graphGoal 63) 7 := lower_forest (g:=g63) (i:=0) (hints:=1331) (before_sound K233 V233) g63G g63T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K63 := extendKnown K233 7 [(95,[16,67,101])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V63 : Known true K63 := extend_ok (m:=63) V233 low63 (by decide +kernel)
def g111Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xf8001fffffff00ff55,0xa23193a23c000003f03f])),(BitVec.ofNat 152 (word80 [0x510d44251052161455,0x822190a2289249249249]))),((BitVec.ofNat 152 (word80 [0xffffe0007fffff00eb,0x7e8d8016080fc0000fc0])),(BitVec.ofNat 152 (word80 [0x6049813604642426e9,0x76098006005145145145]))),((BitVec.ofNat 152 (word80 [0xffffffff800000001d,0x8e4ae985c3f000fc0000])),(BitVec.ofNat 152 (word80 [0x800e00380178383819,0x8a0a8185c030c30c30c3]))),((BitVec.ofNat 152 (word80 [0xffffffffffffffff20,0x49c585ecf4003f000fff])),(BitVec.ofNat 152 (word80 [0x21008402180000000,0x8c40508d52492492492]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x11,0x75383e5b40003ffff000])),(BitVec.ofNat 152 (word80 [0x46011804600404000,0x75102a50024924924924]))),((BitVec.ofNat 152 (word80 [0xce,0x937660389bffc0000000])),(BitVec.ofNat 152 (word80 [0x7801e007800808006,0x17460381b8e38e38e38]))),(0x0,0x0),(0x0,0x0)]
def g111C : List ColumnInfo := [(1,0,110,0,7),(2,0,109,0,7),(4,0,107,0,7),(0,64,41,6,6),(64,0,47,0,6),(8,0,103,0,5),(32,0,79,0,5)]
def g111A : List (List Nat) := [[],[33,83]]
def g111D5 (j : Nat) := if j=0 then 0x4fb7059243 else 0
def g111D6 := limbs80 #[#[0xed8143bd58443be58043,0x59243fed8143e7d0e43b,0x401413142f3185b400bf,0x1002628]]
def g111H6 (j : Nat) := if j=0 then 0x9 else 0
def g111D7 := limbs80 #[#[0x47888807f90ffa87fc43,0x6a1474365a981d90ea61,0x190e]]
def g111H7 := limbs80 #[#[0x200000a952132500,0x100008400000000]]
def g111D8 (j : Nat) := if j=0 then 0x468817f else 0
def g111H8 (j : Nat) := if j=0 then 0x43f9012 else 0
def g111L : Nat → Packing
  | 5 => (1,3,3,0,0,0,0,g111D5)
  | 6 => (6,2,3,0,0,6,0,g111D6)
  | 7 => (3,1,3,0,0,7,0,g111D7)
  | 8 => (1,0,3,0,0,0,0,g111D8)
  | _ => emptyPacking
def g111I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupWord 1 2 0 4 0 0 g111H6
  | 7 => lookupWord 1 19 0 8 3 1 g111H7
  | 8 => lookupWord 1 5 0 7 2 1 g111H8
  | _ => fun _ => none
def g111 : Forest := ⟨111,8,fun i => g111Y[i]?.getD (0,0),g111C,g111A,g111L,g111I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P5_0 : block g111 5 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g111B5 : block g111 5 0 1=true := g111P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P6_0 : block g111 6 0 4=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P6_4 : block g111 6 4 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g111B6 : block g111 6 0 6=true := (@block_merge g111 6 0 4 2 g111P6_0 g111P6_4)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P7_0 : block g111 7 0 3=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g111B7 : block g111 7 0 3=true := g111P7_0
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
  · exact g111B5
  · exact g111B6
  · exact g111B7
  · exact g111B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111G : graphValid g111 (boundsBefore K63) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low111 : Lower true (varsX 111) (graphGoal 111) 9 := lower_forest (g:=g111) (i:=0) (hints:=16778547) (before_sound K63 V63) g111G g111T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K111 := extendKnown K63 9 [(111,[]),(119,[16,67,101]),(125,[48,33,65,80]),(126,[64,33,49,97,81])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V111 : Known true K111 := extend_ok (m:=111) V63 low111 (by decide +kernel)
def g123Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xffffe0ffffc1f41266,0x15fc49000007f01fc07f])),(BitVec.ofNat 152 (word80 [0x288042010084040064,0x4544922448912244891]))),((BitVec.ofNat 152 (word80 [0x3ffff07fffe0e29e9,0x483e201fc000fe03f80])),(BitVec.ofNat 152 (word80 [0x3010801021002e0061,0x81e00a142850a14285]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfc000007fffff30c28,0xdb611e0003f800003fff])),(BitVec.ofNat 152 (word80 [0x410504220a00010c08,0x59200644891224489122]))),((BitVec.ofNat 152 (word80 [0xfffffff8000000d4d0,0x691ab3fe00000fffc000])),(BitVec.ofNat 152 (word80 [0x802600004c08405480,0x610a12142850a142850a]))),((BitVec.ofNat 152 (word80 [0x11717,0xa287740003fff0000000])),(BitVec.ofNat 152 (word80 [0x23808447010801313,0xa28330993264c993264c]))),((BitVec.ofNat 152 (word80 [0xce917,0x7e4005fffc0000000000])),(BitVec.ofNat 152 (word80 [0x3c01087802100a916,0x1e4005e1c3870e1c3870]))),(0x0,0x0),(0x0,0x0)]
def g123C : List ColumnInfo := [(1,0,122,0,7),(2,0,121,0,7),(8,0,115,0,7),(16,0,107,0,7),(0,32,82,9,6),(32,0,91,0,6)]
def g123A : List (List Nat) := [[],[16,67,101],[48,65],[64,49,101]]
def g123D8 (j : Nat) := if j=0 then 0x2c6881bf else 0
def g123L : Nat → Packing
  | 8 => (1,0,3,0,0,0,0,g123D8)
  | _ => emptyPacking
def g123I (_ _ : Nat) : Option (Nat × Nat) := none
def g123 : Forest := ⟨123,8,fun i => g123Y[i]?.getD (0,0),g123C,g123A,g123L,g123I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P8_0 : block g123 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g123B8 : block g123 8 0 1=true := g123P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123T : checkedTables g123 8 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g123 0 0 0 = true)
  · exact (rfl : block g123 1 0 0 = true)
  · exact (rfl : block g123 2 0 0 = true)
  · exact (rfl : block g123 3 0 0 = true)
  · exact (rfl : block g123 4 0 0 = true)
  · exact (rfl : block g123 5 0 0 = true)
  · exact (rfl : block g123 6 0 0 = true)
  · exact (rfl : block g123 7 0 0 = true)
  · exact g123B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123G : graphValid g123 (boundsBefore K111) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low123 : Lower true (varsX 123) (graphGoal 123) 9 := lower_forest (g:=g123) (i:=0) (hints:=16777267) (before_sound K111 V111) g123G g123T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K123 := extendKnown K111 9 [(123,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V123 : Known true K123 := extend_ok (m:=123) V111 low123 (by decide +kernel)
def g183Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xffffe001ffffff01fc,0x5eab85c0600001f07c1f])),(BitVec.ofNat 152 (word80 [0x500540d40940522c50,0x5e8300c0610842108421]))),((BitVec.ofNat 152 (word80 [0x3fffffe001ffffe01,0x9993613740003e0003e0])),(BitVec.ofNat 152 (word80 [0x988984984d84644899,0x9993013545294a5294a5]))),((BitVec.ofNat 152 (word80 [0x3ffffffffe0000002,0x54dc3874c007c00f8000])),(BitVec.ofNat 152 (word80 [0xe02e00e00e017870e0,0x548c3874c318c6318c63]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x3fffffffffffffffe,0xa08ef66320f8000003ff])),(BitVec.ofNat 152 (word80 [0x13009009009800002,0x200cf6020a5294a5294a]))),((BitVec.ofNat 152 (word80 [0xfc0000000000000002,0x4970938fdf00000ffc00])),(BitVec.ofNat 152 (word80 [0x1c00e00e00e008102,0x170830b0c6318c6318c]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [1,0x37050a181ffffff00000])),(BitVec.ofNat 152 (word80 [0x20010010010000000,0x108421084210]))),(0x0,0x0)]
def g183C : List ColumnInfo := [(1,0,182,0,8),(2,0,181,0,7),(4,0,179,0,7),(16,0,167,0,6),(32,0,151,0,6),(6,0,177,0,5),(17,0,166,0,5),(18,0,165,0,5),(20,0,163,0,5),(34,0,149,0,5),(36,0,147,0,5),(128,0,55,0,5),(19,0,164,0,4),(22,0,161,0,4),(38,0,145,0,4),(130,0,53,0,4),(132,0,51,0,4)]
def g183A : List (List Nat) := [[],[33,84]]
def g183D4 := limbs80 #[#[0x32a87993746007154d43,0x81dc16550f1c304c0ae0,0x75c830db92a921e38e0b,0xaa74e39259170185538,0xf624c3021e730b22e03]]
def g183D5 := limbs80 #[#[0x5d9544c7955915354531,0x4c63de0576551318fb80,0xe0576d51318ef825d954,0x507318ef825d2654c63d,0x9e7825d351cc67560e75,0xdc554cc67560f7155331,0xcc63ee017655331cb564,0xe0974997318ef825d954,0xd4d41f155350d515063b,0xa9f8654d43d063be0976,0xdc553d073558f7154f41,0xd07275d163d4f419b584,0xe095458f41a5f8558f53,0x58f41ad9801d563d07a3,0xacd821d563d06b560475,0x9d563d06b5e057558f41,0x54679e0974d4551c5f75,0x54f7150f518ef825d363,0x50f51cd563dc543d4755,0x97585dc543d472d59371,0x5d943d463ee017650f51,0x50f0fd977454d438ef82,0x6046554d43a798019553,0x54d438fb805d95350e9d,0xd97741c55350ef460071,0x1955350f351db7154d43,0x50ed56046554d43b5980,0xe1d6519543c79655c065,0x59543cf1815c06550e1f,0xcf371dc16550f3c1c770,0xdc16550f3c2077059543,0x50f39dc87159543cf381],#[0xdd37359543ce772dc565,0x58a43ec78154d6290f27,0x8ed86dc95490eb360f54,0x5516014fb4e055358053,0x14f35e1d5358453aeb82,0xe055358853ae78255161,0x54c538ef875516214fb1,0xcd776dc55314fa559371,0x5c06154f35e077654c53,0x54f3cd917018553cf164,0xe096418553af38059061,0xd85538f7875906154eb9,0xae7825936154ebce0164,0x5d36154e3ee0174d8553,0x54eb9e0954d85538ef82,0x60c74d8553e375495361,0xd8553cb5741d36154eb5,0xae7825d36154ebce0174,0x5906454e73e0974d4d53,0x94e73e0974d4e538bf87,0xe0576d4e53b4f825d353,0x3c00ae9801c964d4f95,0xfc390cc2d09c2106c15,0x1e0721b06615c5112c45,0x2a0a2270962408a2107e,0x360d2330c6300ba2d0ae,0x4450b414f63c0ea390de,0x5053b4d52f4a52347517,0x5c56b5955f5655353547,0x6859b6558f625835f577,0x7b1e6781da751ce721b9,0x872168420a811fe7e1f2],#[0x2418d22e8a222,0x1020800000000000,0x0,0x90400000000000,0x0,0xe2300400000000000000,0x6182]]
def g183H5 := limbs80 #[#[0x0,0x240000,0x10000000000,0x0,0x0,0x34011f400000,0x1f400]]
set_option maxRecDepth 16000 in
def g183D6 := limbs80 #[#[0x67bb8aca98f555354531,0x1baae7a8e63d554f51cc,0x677b92caa0e7565d473,0x439dee4b26a3a755163d,0x50e7ab88caa1cf970195,0xa439eee2b2a873edc165,0x114f6ca9ac029ecd5358,0x4c53d9aa6b10a7b554d6,0x6154e6fbb2a629e9d645,0x59353cbaeda9ca77c5c0,0xd514c7f2a92a290cef72,0x154d31deac8a8a63f554,0xc9544c76eb22a698fd77,0x7655131d7ac8aa2637bd,0x5c7544c67fbb2a898cfd,0xd76d5131bbae7aa2637d,0xfdd5644c77bb8ac898cf,0xff7459531deee2b2a633,0xf554d41cc67eba4ca98c,0xef56550731f6aa8a0e63,0x3f554f51cc6fb3aa8398,0x8df574d4731faae7a8e6,0x63bd5db51cc77ab2ea39,0x98edd6454f31faee2a9e,0x6637bdc954cc6fbb8aa9,0x998cfd7655331d7ac8aa,0xa663775cf54cc67fbb2a,0xcb98cff75593319faeda,0x32e633fdd165cc77bb8a,0xaa2a0fb543545419fae9,0x8a8a83ddd4d51507baa9,0x9a86a0fb77150d41f6aa],#[0xeaa1a83af59543507cea,0xb8aa6a0dbf7550d41b7a,0xae3a9a833fdd953506fb,0xebb6a6a0dbd74d4d41be,0x5ee4aa283eddc5545067,0x7bb8acaa0dbf7355141f,0x9fee6b2a83bbdc965507,0x7cea9a87a0cfd7399541,0x1b7aeaa1e83af59543d0,0x6fbb8aa7a0dbf7550f4,0x419faeca9e83b758d53d,0xd076eb1ea7a0cff7654f,0xf419faeda9e836f5d353,0x3d067fbaac7a0ebd5458,0x8f41dbaeab1e83b71d56,0x54d076fbaac7a0ede755,0x59741b7ee6aa683ebdc9,0xf515467eb9ccba0cff73,0x4d4551beae7a8aa3dd54,0x8d43547aea9a86a8df57,0x7154d519feeca1aa3b7d,0x5d363547bbb8aa6a8df7,0xf7255151beee2aa2a33f,0xf5cf64546f7b92c8a8de,0x5d5350f51beee2a1ea33,0xaf59143d476eb1a87a8f,0xcff7650f519faeca1ea3,0x3bddc563d47bbb8aa7a8,0x8def72553519fee8b1ea,0xa3bbdc964d46f7b92c9a,0xa1edd53d85439fee6b26,0xa873f5d76150f5eaa6c2],#[0x6a1dbf7454d43beee2a9,0x9a879fd955350f3e32aa,0xa6a1fd47154d439faeca,0xa9a8777dc95350febb8a,0x2a6a1f9e5454d43f3aa8,0xaa9a87e7dd15350fce3a,0xb2a6a1f5f6554d43eb8c,0xeb29a87e79525350f6e3,0xba6a6a1dde7694d43bba,0x2e032a879fd975350ede,0xeb28caa1df57119543bf,0xf6e0b2a873f9d86550f3,0x3fb2acaa1df77159543b,0xde8e2b2a87bedc16550f,0xe7fb8acaa1ef77159543,0x39fee6b2a87b7dcd6550,0xe7eb9ccaa1e7f659954,0x43ddaa8b14873f5c7655,0x90febb8aa721eef5458a,0x243bdee4aa487b7dd953,0x490f3eb2aa921ddf7355,0x5243bbae7aa4879f9955,0x6014f7caa2c029e7d65d,0x58453deaa8b08a7be951,0x16214f76aa2c429ef654,0x454c53faee2a98a7bb95,0xc95414f6fbb2a629edd6,0x64950539feecaa0a77bd,0x5906154e7ebb4a829ebd,0x67618553deec830aa7bd,0xdd8b6154f7ab16c2a9df,0xf763d8553faea7b0aa7b],#[0xbd1936154febb9ec2a9e,0xef664d8553deac9b0aa7,0x73f5d36154f7bb26c2a9,0x9ef772d8553deae5b0aa,0xa7bd5536154f7bb9ec2a,0xa9ef754d8553deca9b0a,0xaa7bd5d36154f7a3a6c2,0x4a9ef774d8553dece9b0,0x9aa73f5d36254efbb8ac,0xa8a9ddf7355153bbae9a,0x2a2a7cfd525454eeeb9c,0x2c8a9ebd6419153d7ec9,0x4b22a77ddc56454efdb8,0x24c8a9df57199153bdee,0xe5b22a73f5c76454f5fb,0xba6a729f5e54d4e539fa,0xce9a9ca7d75d35394eee,0x7b92c9a9ddd7395253eb,0xd8e4b26a73fdc564d4ef,0x7fb92c9a9eef7259353d,0x101d81801280b0078002,0x83c03883703182c02682,0x6685d05785204c847041,0x508187c07887506f86c0,0x89809489108f88a08688,0xaa8a70a38a209e89d099,0xf0bb8ba0b68b30b18b00,0x8d40ce8cd0cb8c80c28b,0xe68e50e18e00de8db0d9,0xf0fb8f80f48f10ed8ea0,0x91210e90d1099081048f,0x2a92712191e11a919115],#[0xd13993813493112d92c1,0x95415094f14b94614293,0x6c96b169966162959155,0x317f97e17897316f96e1,0x99a19699318d98a18698,0xb09a91a59a21a099d19b,0x71c39c01be9bb1b79b61,0x9d81d69d51d19ce1ca9c,0xf29ef1eb9e81e09dd1db,0x9205a04202a011ff9fa1,0xa2221ea1b217a1220ca0,0x30a2d229a28226a25223,0x7243a42240a3d23ba362,0xa5c258a55251a4c248a4,0x74a7126da6a264a6325f,0x9285a84282a7f27ba782,0xaa62a2a9d299a98292a8,0xbcabb2b5ab22aeaad2a9,0x32cface2ccac72c5ac42,0xae42e2add2d9ad82d6ad,0xf6af32efaec2eaae92e5,0x7305b02300afd2fbafa2,0xb1a316b1330fb0c30ab0,0xe00d0f27b24322b1f31d,0x83f8020f07e00f8010b,0xb078020ae00b80107e0,0x7e00b80103802c2100f,0xe0081f80207e0081c182,0x8020f090d0c101f80207,0x82c10b0408042e0041f,0x400200082c1002410341,0x81001c1001c100041030],#[0x4107040001004209040,0x81043d04281041c102,0x10400200080e8820,0x10904241230408101041,0x41034209041410424,0x4100081010410100101,0x504100002043c2420107,0x4104810a0c100041030,0x101000c100101030108,0x4105041046260071,0x41002d0c20b430804100,0x2042d042830410104050,0xc1014104001040003c10,0x1041c100080020342c10,0x21040410207041c10404,0x4003000400004002841,0x8a842c30404841090408,0x20b0424100000004a109,0x2c103048810321081084,0x17802000400100000000,0x1000410000004001e008,0x6101030484144030820,0x588104040c8420000103,0xb048810b058810b0,0xc0828442c1c0101c1,0x14160050c16260080c1,0x89803010c84243050c10,0x2041c100002000800025,0x8410006260090c10006,0x4000101c107041000400,0xc10b0400304021040210,0x400304003042c162040],#[0x2]]
def g183H6 := limbs80 #[#[0x6844008808020007c860,0xce52f263506002615800,0x94075385100000000073,0x7ae000000b45625,0x94da420000000000,0xfb100023b727288eb,0x62363083964400053e,0xaf806000f03c550,0x92fd2b000000b0e00,0x23671674700000050d,0xe04c3f22cfa3a4efb20,0xc1100094be0242461200,0x32862110ba3192ec1a,0xe2d0ad1010008480000,0x582534014a1c00000,0x3304a12091de10013215,0xb1f2299410008,0xa3d605b07000f1b00,0x4f10c4a871e8320a9337,0xa000fa2000000708400c,0x2a83800000000064310,0xa0fa17000000000,0xc000084435b3aa497460,0xa09254222219f18f4]]
set_option maxRecDepth 16000 in
def g183D7 := limbs80 #[#[0xb58a43b798f41b758f41,0x58453be58053e7d0e43b,0x9053af59053bb58853bd,0x521d7d4e53bdd8553af9,0x31bf99521bf59521fd54,0x1bf59131f754d31fd545,0xfd50731bf99531bf5953,0xf59331f754f31fdd4731,0x54541bf99731bf59731b,0x9541ef55141ef50d41fd,0xf41ef50f41bf99541bf5,0x41bf59741ef55341bf58,0x1bfd8951fdd4551bf997,0xbfd8d51dfd4d51df54d5,0xf54f51bf58b51bfd9151,0x59351bf58f51dfd4f51d,0x8543bf99443bf59443bf,0x543f794d43f754d43bfd,0x43bf99543bf59543bf19,0x3bf59243f754e43bfd95,0xf754c53bf99643bf5964,0xd18553bf99453bf59053,0xd8953bfd8553fdd8553f,0x4e53bfd9153f7d4d53bf,0x753bf59653bf59253f7d,0x31bf59353bf58b53bf58,0x1ff55331ffd5131ff551,0xffd4d41ff54d41ffd533,0xf54951ffd4f41ff54f41,0x54d51ff50d51ff58951f,0x9151ff55151ff58d51ff,0xf51ff54f51ff50f51ff5],#[0x43ff59351ff55351ff58,0x3ff54d43ffd8543ff585,0xff59543ff19543ffd4d4,0xf55243ffd9543ff99543,0x95053ff55053ffd5243f,0x8953ffd8553ff58553ff,0x153ffd4d53ffd8953ff5,0x53ffd5153ff95153ff55,0x3ff99153ff59153ff191,0xffd5253ff95253ffd915,0x1b000ff99353ff59353,0x90e70c50a308105f03d,0x1d51b318a16814612b1,0x2a728c27124f22d20b1f,0x8e37335833630d2eb2c9,0xc45343140f3ed3d23b03,0x53a5184f64db4c049e47,0x1a5f85d65b459257755c,0xb7026e76cc69566c63c6,0x8137ea7c879f77d75472,0x18d88b689b88085e83c,0x69db9b299096e9459239,0xa98a7da62a4ea33a119f,0x55b33b1fb0bae9aceab3,0x4bf0bd5bbaba6b92b70b,0xcb4ca7c85c55c3ac18c0,0x94d79d65d3cd13cf1ccf,0x5e21e0ddf2dd0dbcda8d,0xec2ea7e9ae86e6be57e3,0x803890426010241c0283,0xb101c308202600e24411,0xe20b11803882c4600e20],#[0xc8c018809803882c4600,0x1478ec03441623007110,0x6863b00b1a2101e3b00d,0x82c4e01a20bc03431f80,0x64061300d1620f098068,0x83f04110201c1203c02,0x2058a130411020bc0244,0x12343463f00e10241c0,0xc2c41e0f00e105e01c1e,0xbc028389805070c1e01,0x162838380509047e0142,0xe12181c0404070700a,0xd107e01a18fc03431e37,0x80d1018ec03c4083f00,0xd105e00e18bc03431d8,0x1300710583c038416130,0x6162700d10404c01c410,0x588c01c5c42d0830980,0x38032004104078078e1,0x28202101e0148601e182,0x82c208c01c516104600e,0xc4082300716284118038,0x16284162300714588c01,0x1e010789c034408203e0,0xf102601a184c0343c486,0x5880808b07805200f00,0x118038a103e0102080f8,0x26020344098078d10584,0x70c2220e18104105e014,0x85890618444041882c48,0x307042062c3890c1890,0x88407850e0901e18b0e1],#[0x1e20f0e10f0e10407047,0x203170441e8848611141,0x4862d1090c5870858708,0x1080c4068420e2421688,0xd121401018c0c5840c5a,0xb080c31608b44850082,0x802c2161018812122062,0x3842c242830050909141,0x21634220342160d0863c,0x5042030d141080c4820c,0x210444850080c4850458,0x618b0420308584061a11,0xb042221]]
def g183H7 := limbs80 #[#[0x201480c0048091600,0x151702340101880f0355,0x100d11300001103358c,0x227012f0039220d0563,0x520500110929299740,0xf3238d0624430c0304,0x6af9080b0d02040d0e03,0x17c9fa8df6286a002cb5,0x3088cab8f5b36aa7c3da,0x826196795f4546c08002,0x95b9af0005793756f32,0xf0004246ac54ae42eb05,0x77cc039800073258f9d9,0xed2f69c7c919ba79012,0x426d6e246f731d8e39c6,0xe9008ebe3083d268f604,0x1a968040ebd3aba5a953,0xda1bb54015ecfb056a08,0x9f61784937c56baa8f5a,0xc444e067909f495693e0,0x6340e4001a2270b0d308,0x92427add0800593743c8,0xe8d9e839a229ff269997,0xd726bda0d21c00017e8,0x573480000016b43515a7,0x2507c94c0499dc0892b,0x7900000021a824500000,0x91c158a9825e40f902f8,0xc8700033661c2ea0845d,0x88dc9136e7000198f0d5,0x69ee0e80003d6,0x9ab3206945884a80ec00],#[0xbadf75c032cc2ae04c6,0x47d8ac577cd000000008,0x638aed707b0188a48a45,0xa6d28cddc426e7538003,0x2041c6b40402aa454cb0,0xb828351049223185f800,0xfb83f154c5d4d2acdbd0,0xa6074f19d4199a5f5b72,0x21752e2de24f376a502d,0x2510323e71f58000c1d1,0x81da0328c59b8102d163,0x9c07e2df231c9756fbb5,0x7468ea9bfa2ddd80030b,0x4c4c302fa046582000c4,0xc85886dd579600e8a0b4,0x1cb66c5a1614c9ab2183,0xa626376b7a71f43c493d,0x304b63f120533b5918e4,0xa661621bc6c40de20800,0xfff27688a2d246bc5989,0x2d7003655501ad8950a9,0x2ac0016d286e426546ac,0x82ef09288e870661a595,0x34152ec7c370a551b,0x5ce30000002db6f43342,0x1b4dacab26645989ce8e,0x380002450002c64ae812,0x2765085c030182f634,0x26338f3705e462968c70,0x529a]]
def g183D8 := limbs80 #[#[0xf41fea0ffcc7fa63fd21,0x87fd43fe21ffd47faa3f,0x3fea7fe53fea9ff14ffc,0x3a998a8421989c300c00,0x3433a0343cc5eab92c84,0xa10780e0c9060204260,0x3a034504f3a03451c18,0x1c528980d1081201c405,0x4410204b2201c7084220,0x43e03451088071011203,0x40]]
def g183H8 := limbs80 #[#[0x850082c0108001044082,0x508f0a708200f0,0x66d00001108000a00,0x17e3764dfca93a000e1e,0x6e42c02b3b7e896b4532,0xf13000ee693460d93,0xf943625904,0x145111d01542045e0000,0x92800091c35d000c12bb,0x8d4000000b61338a33,0xab9a000156847b6c9de0,0x9279cd00000046,0x30652c6e1661f1000d29,0xf00042c000e680004465,0xb2b6708b09d7c9b53,0x6160005e134aef023c,0xb000000000dcb700e140,0xf4000000014824e00020,0x74d2f53500000034cce7,0x9d0c32e57900000076db,0x70e0006710000002e,0x58b000703165e31101,0xb19f08000eb216362d0,0x944000b49059e2200000,0x1100051f000b09273378,0x200042640aa1a275418a,0xb07d5fd4100000026,0x5c00009029d000372000,0x7d917615b4f70001696,0xb10c6001b1e095455,0x19c04facc15a0df,0x23d000f584210000000],#[0xa23a5500000000020600,0x3944500069e8dc467f57,0x4124000000c050007a02,0x64b000932c2ad6,0x13e17700000026f]]
def g183D9 (j : Nat) := if j=0 then 0x8200ff else 0
def g183H9 := limbs80 #[#[0x61a6a00c50,0xa00467ac0000000011b0,0xa0000001920000003f9b,0x265ed000000000340008,0xf0000e30000001a70033,0x45c135,0x94000000000,0x5c7e7c4550007a]]
def g183L : Nat → Packing
  | 4 => (6,5,5,0,0,5,0,g183D4)
  | 5 => (86,4,5,0,0,10,0,g183D5)
  | 6 => (238,3,5,0,0,12,0,g183D6)
  | 7 => (122,2,5,0,0,12,0,g183D7)
  | 8 => (14,1,5,0,0,9,0,g183D8)
  | 9 => (1,0,5,0,0,0,0,g183D9)
  | _ => emptyPacking
def g183I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 97 0 7 3 0 g183H5
  | 6 => lookupWord 24 149 5 12 7 1 g183H6
  | 7 => lookupWord 74 331 8 13 8 1 g183H7
  | 8 => lookupWord 38 227 6 12 7 1 g183H8
  | 9 => lookupWord 6 67 2 9 4 1 g183H9
  | _ => fun _ => none
def g183 : Forest := ⟨183,9,fun i => g183Y[i]?.getD (0,0),g183C,g183A,g183L,g183I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P4_0 : block g183 4 0 6=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g183B4 : block g183 4 0 6=true := g183P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P5_0 : block g183 5 0 86=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g183B5 : block g183 5 0 86=true := g183P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P6_0 : block g183 6 0 21=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P6_21 : block g183 6 21 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P6_117 : block g183 6 117 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P6_213 : block g183 6 213 25=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g183B6 : block g183 6 0 238=true := (@block_merge g183 6 0 117 121 (@block_merge g183 6 0 21 96 g183P6_0 g183P6_21) (@block_merge g183 6 117 96 25 g183P6_117 g183P6_213))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P7_0 : block g183 7 0 11=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P7_11 : block g183 7 11 63=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P7_74 : block g183 7 74 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g183B7 : block g183 7 0 122=true := (@block_merge g183 7 0 11 111 g183P7_0 (@block_merge g183 7 11 63 48 g183P7_11 g183P7_74))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P8_0 : block g183 8 0 14=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g183B8 : block g183 8 0 14=true := g183P8_0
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
  · exact g183B4
  · exact g183B5
  · exact g183B6
  · exact g183B7
  · exact g183B8
  · exact g183B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183G : graphValid g183 (boundsBefore K123) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low183 : Lower true (varsX 183) (graphGoal 183) 10 := lower_forest (g:=g183) (i:=0) (hints:=1348) (before_sound K123 V123) g183G g183T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K183 := extendKnown K123 10 [(190,[48,33,65,81])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V183 : Known true K183 := extend_ok (m:=183) V123 low183 (by decide +kernel)
def g187Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xff003ffffc3fff0fe6,0x8a0ab8000007c1f07c1f])),(BitVec.ofNat 152 (word80 [0xa0280a008800220c2,0x82023004210842108421]))),((BitVec.ofNat 152 (word80 [0xffffc00fffc3fff055,0xb2d3018000f8000f83e0])),(BitVec.ofNat 152 (word80 [0xc2308c21008840245,0x92130194a5294a5294a5]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffffff00003ffff28,0x72651e001f003e0003ff])),(BitVec.ofNat 152 (word80 [0x50040100a110280028,0x60440a08421084210842]))),((BitVec.ofNat 152 (word80 [0xfffffffffffc000010,0xad8c2f83e000000ffc00])),(BitVec.ofNat 152 (word80 [0x60481204c001304410,0x2d8c0e294a5294a5294a]))),((BitVec.ofNat 152 (word80 [0xe,0x11bac77c00003ff00000])),(BitVec.ofNat 152 (word80 [0x80701c070221c08804,0x11b8c5318c6318c6318c]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xc1,0x4514407fffffc0000000])),(BitVec.ofNat 152 (word80 [0x8020080002000000,0x42108421084210]))),(0x0,0x0)]
def g187C : List ColumnInfo := [(2,0,185,0,8),(16,0,171,0,8),(1,0,186,0,7),(8,0,179,0,7),(18,0,169,0,7),(32,0,155,0,6),(128,0,59,0,6),(3,0,184,0,5),(9,0,178,0,5),(10,0,177,0,5),(17,0,170,0,5),(24,0,163,0,5),(33,0,154,0,5),(34,0,153,0,5),(40,0,147,0,5),(130,0,57,0,5),(144,0,43,0,5),(19,0,168,0,4),(26,0,161,0,4),(41,0,146,0,4),(129,0,58,0,4),(136,0,51,0,4)]
def g187A : List (List Nat) := [[],[48,65]]
def g187D4 := limbs80 #[#[0x902213c3985953248110,0x754c920442b832f32a64,0xa1caac4992a088760e51,0x822174192a153254110b,0x74c950442b8724c3a64a,0x81c6564cb0c057064a8,0x5282000014a094a]]
def g187D5 := limbs80 #[#[0x4c950443705d53248110,0x443f05953248110f4152,0x5955248110fc2654c920,0x48110f626554920443d8,0xbd38359520442f8e0965,0x99520442f860a6548110,0x4436ce1175481109f187,0xe1165d0110bd38359740,0xd0110bb18499740442ec,0xfc1524c9504427c61e65,0x4c950443f05893254110,0x443d46153254110fc172,0x61d3254110f52854c950,0x54110dd2874c95044374,0xb738558950443d858952,0x55150442ece117254110,0x442dce156454110f3164,0xe15704c910dd1755c132,0x4c9109d78759532442f4,0xbc58299532442f460265,0x99552443995956254910,0x4427ce017654910b7180,0xe1176549109d7835d952,0xd49109f180dd9524426d,0x9f3805d95444275e0d76,0x5d95444279e097655110,0x4427c60376551109d783,0x60b73595109d7835db54,0xae51258f048150780275,0xa1329346a1d027231974,0x7ca64714873d9e0d8602,0xbd5d2dd68b154e9b479],#[0x1b9d9eb74fa1c96330d8,0xa1c4610ac100260f3b9,0x1282250400000046,0xe12301010250e1608100,0x80004c080a5400400c10,0xa040004d020,0x100000012820000]]
def g187H5 := limbs80 #[#[0x5b30fd020044fc0000a0,0x85a100ce003600d3]]
def g187D6 := limbs80 #[#[0x3f0a9240887c13248110,0xf62a9a02217c5d52044,0x43e8992a0885f175d011,0x10ee6a4a8221dc549504,0x443b8aa2a0885f372541,0x910fa2e099221dcd5150,0x4442f9b82a8885f170d4,0x9510baee6b2a217c5c35,0x65483b4a92a0905f1709,0x48110e72a8a82812fdd1,0x740443f932a40887f165,0x254110fe4cba0221fc59,0xc950443f8b12a0887f15,0x6454110fe2a8a8221fc5,0x59532443f8ba2a0887f1,0x5764c910facca99221f5,0x958952443f8b82a4887d,0x766554910eeacaa9221f,0x7ddd952442fabb2a4887,0x5f576d4910eeacba9221,0x17ddd5624437ab2ac488,0x87b56455110fe6e0aa22,0x217ddd954442fabb2a88,0x886f56559110beaedaa2,0xa217ddc965442fbbaac8,0xa885f77459510faee6b2,0x82417d5d265442fab94c,0xa0a06bf7459520fd2a4a,0xb2a81eedc154503dcaa2,0x2a8a85bf7458950df6e0,0x26001dedc154542fdb8,0xe2303c8660ae1201a822],#[0x80888fe1de370628b213,0xca9822ee590a89462664,0x9ea3c6750e49ba356680,0x246e8d114a1e41e800fa,0x69d134a5e4ae93122a4,0xb4162ab6556a7148a8e5,0x182afe5eebc174ae25b6,0x4c3442b8713131a626c4,0xf84b841400e113101f84,0x11861c4c307e12e0c501,0x3101f84984c41407e113,0x1310501f844c407e1141,0x310ac291e104c507e126,0x131003844c326e1001,0x507e114123f0308326e1,0x44c4c3c2081b87804c42,0x1c8c20f07612313801b8,0x214081c9420725610f10,0x8942140c080c241c9838,0xc24f2b0830107260d0c9,0x850b82031284110d1c8,0xc10094842003c8c20926,0x50820902088c10f21083,0xc842008c8420d26820c9,0x2210c34082c261260c3,0x2040810f020a3c8420f,0x5030205041810504181,0x6045010]]
def g187H6 := limbs80 #[#[0x4160021249250000,0x17000003090000000000,0xc74002,0x3e88000000000038c,0x28600,0x348001880000,0x80000000152800e26000,0x15300000293,0x29180,0x0,0xc8281d04350ad828000,0x60000000000000000000,0x30000030c2c200052a5,0x626000002157,0xaa800001868000ab,0x0,0xc680078600000000a360,0x380019e000002,0x9480000000000,0x13e0000000,0x20b000208001d03140,0x80049900000000000d14,0x1244c280000048,0x0,0x515001a3c000,0x4e00000000000000,0x7000707c480000000000,0x4210017,0xd1200000000000000,0x9a000000]]
def g187D7 := limbs80 #[#[0xc54110fcd0110fc48110,0x58454be58054f54c910f,0x4910fd54910cfd5254bd,0x110fd55110fd58910fdd,0x10fd59510fd59110fdd5,0xbf59520fe54120fd995,0xbf59540ef55140fe5414,0xf54950bf59740ef55340,0x55150bfd8950dfd4950d,0x8b50bfd9150dfd5150df,0x154bf59350df55350bf5,0x50bf58354bf59654bfd8,0xff55150ff58950ff549,0xffd8154ff58154ff5915,0xc330550880be0d80d800,0x50f21bb3245a4a01171d,0x8baee598aa94425f47a8,0x41a7f0f59d6b8b6d2ce5,0x3a0339a6249b90117a1e,0x5c187c24c3adb566a2d2,0x5c7262c0281c9e1143e1,0x21870c130061c3044301,0xc00e9b093170061c304c,0x25307c24c50f030a6262,0x78185313160074d8498a,0x518fc21c61a983e12628,0xc184988951e10e985809,0x14c24c42a530e026294,0xe14a60c24c4c01b09313,0x98d870421c214c18610,0x26261c01898854a06c38,0x31310a06c18498b87014],#[0xd87013130e0284c4c184,0xc30d8701313006c24c40,0xc04c40d8700e182e1c04,0x215283040908a940c361,0x1065060450604182c228,0xc15]]
def g187H7 := limbs80 #[#[0x28ce07840018c6008002,0x66200263,0x7b6344a2d0f80,0xd1800304000000000,0x3a700011bd96b9f22,0x17d66fd702415200,0x35b2c003d808a00163c0,0x199800000014006,0xcde0b8cc868b874ee2f,0x41ec00000012f2f00097,0x5053a61008400000e502,0x2fbc5000c05,0xa0010ade100000000000,0x1e1e12800001412de6a,0xb0c000000000,0xce0f83b3223b8631473c,0x600032a0000013dc76a4,0x26d2462486c9c2300015,0x354b4c07]]
def g187D8 := limbs80 #[#[0xd50ffa07f503fa41f510,0xa9fe54feaa7f153fea1f,0x4d257210c04212003fe,0x8604c40070a14c5a2482,0xc61a18023851a0853106,0xc1c28214c61540868214,0x3051a18131030863a084,0x218131841a180e]]
def g187H8 := limbs80 #[#[0x3280043a696820018080,0xb2523aecd1f13c300080,0xa003d3dc4001d6bcdda6,0x576b8009010900000031,0x3420020e50f001c,0x6714093d84f45c06900,0xf9180020ecdd6c3b5101,0x141800000001e62e55d,0xb200018471545fa5b990,0x90a1781dca000001,0x17d30000013300074600,0x562600323de4a1185b1,0xa9501e238968d5]]
def g187D9 (j : Nat) := if j=0 then 0x1882013f else 0
def g187H9 := limbs80 #[#[0x2,0x0,0x50c000,0x0,0x0,0x248000000000000000,0x8d10000000000,0x60000000000000,0x0,0x0,0x0,0x750000,0x0,0xd980000000000,0x3120000,0x0,0x9c00000000000,0x0,0x0,0x0,0x82800000,0x0,0x0,0x0,0x0,0xb10022a000059000,0xd00000000,0x28200000]]
def g187L : Nat → Packing
  | 4 => (7,5,5,0,0,6,0,g187D4)
  | 5 => (45,4,5,0,0,9,0,g187D5)
  | 6 => (63,3,5,0,0,11,0,g187D6)
  | 7 => (40,2,5,0,0,11,0,g187D7)
  | 8 => (10,1,5,0,0,9,0,g187D8)
  | 9 => (1,0,5,0,0,0,0,g187D9)
  | _ => emptyPacking
def g187I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 2 17 4 8 3 1 g187H5
  | 6 => lookupWord 14 211 3 11 6 1 g187H6
  | 7 => lookupWord 18 127 5 11 6 1 g187H7
  | 8 => lookupWord 15 83 7 11 6 1 g187H8
  | 9 => lookupWord 3 251 1 9 4 1 g187H9
  | _ => fun _ => none
def g187 : Forest := ⟨187,9,fun i => g187Y[i]?.getD (0,0),g187C,g187A,g187L,g187I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g187P4_0 : block g187 4 0 7=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g187B4 : block g187 4 0 7=true := g187P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g187P5_0 : block g187 5 0 2=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g187P5_2 : block g187 5 2 43=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g187B5 : block g187 5 0 45=true := (@block_merge g187 5 0 2 43 g187P5_0 g187P5_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g187P6_0 : block g187 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g187P6_1 : block g187 6 1 19=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g187P6_20 : block g187 6 20 43=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g187B6 : block g187 6 0 63=true := (@block_merge g187 6 0 1 62 g187P6_0 (@block_merge g187 6 1 19 43 g187P6_1 g187P6_20))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g187P7_0 : block g187 7 0 7=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g187P7_7 : block g187 7 7 27=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g187P7_34 : block g187 7 34 6=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g187B7 : block g187 7 0 40=true := (@block_merge g187 7 0 7 33 g187P7_0 (@block_merge g187 7 7 27 6 g187P7_7 g187P7_34))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g187P8_0 : block g187 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g187P8_1 : block g187 8 1 9=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g187B8 : block g187 8 0 10=true := (@block_merge g187 8 0 1 9 g187P8_0 g187P8_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g187P9_0 : block g187 9 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g187B9 : block g187 9 0 1=true := g187P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g187T : checkedTables g187 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g187 0 0 0 = true)
  · exact (rfl : block g187 1 0 0 = true)
  · exact (rfl : block g187 2 0 0 = true)
  · exact (rfl : block g187 3 0 0 = true)
  · exact g187B4
  · exact g187B5
  · exact g187B6
  · exact g187B7
  · exact g187B8
  · exact g187B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g187G : graphValid g187 (boundsBefore K183) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low187 : Lower true (varsX 187) (graphGoal 187) 10 := lower_forest (g:=g187) (i:=0) (hints:=51) (before_sound K183 V183) g187G g187T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K187 := extendKnown K183 10 [(187,[]),(219,[16,67,101])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V187 : Known true K187 := extend_ok (m:=187) V183 low187 (by decide +kernel)
def g235Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfff0ffffff878942,0xac72f000000fc003f03f])),(BitVec.ofNat 152 (word80 [0x8a10a2108041100940,0xa4427145145145145145]))),((BitVec.ofNat 152 (word80 [0xff0000ffc3fff8358c,0x9c8c500003f03f000fc0])),(BitVec.ofNat 152 (word80 [0xc04c4010812013488,0x8c0450c30c30c30c30c3]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffff0003ffffd83c,0xd1312000fc0000fc0fff])),(BitVec.ofNat 152 (word80 [0x102100221084000034,0x51300208208208208208]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffffffffc0000442b,0x2b87903f000000fff000])),(BitVec.ofNat 152 (word80 [0x20460044011822440b,0xa858492492492492492]))),((BitVec.ofNat 152 (word80 [0x4b84,0x67ec8fc000003f000000])),(BitVec.ofNat 152 (word80 [0xc078087821e0444b04,0x63e8871c71c71c71c71c]))),((BitVec.ofNat 152 (word80 [0x2651,0x42404fffffffc0000000])),(BitVec.ofNat 152 (word80 [0x8000800200000000,0x820820820820820]))),(0x0,0x0)]
def g235C : List ColumnInfo := [(2,0,233,0,8),(8,0,227,0,8),(64,0,171,0,8),(1,0,234,0,7),(32,0,203,0,7),(128,0,107,0,7),(33,0,202,0,5),(129,0,106,0,4),(160,0,75,0,4)]
def g235A : List (List Nat) := [[],[80]]
def g235D6 := limbs80 #[#[0xe5c1243e237595354130,0x5]]
def g235D7 := limbs80 #[#[0xf54d50bf59530fe54130,0x42a00ff58d50bfd8d50d,0xc31187cb0571186ae8a5,0x481c5cb05318c82071b2,0x81c60d4cb0c471]]
def g235H7 (j : Nat) := if j=0 then 0xe else 0
def g235D8 := limbs80 #[#[0xa3942261a403faa1fd30,0x1e851ca111c]]
def g235H8 := limbs80 #[#[0x80000730052000034,0xf081]]
def g235D9 (j : Nat) := if j=0 then 0x5432011bf else 0
def g235H9 (j : Nat) := if j=0 then 0x3b144 else 0
def g235L : Nat → Packing
  | 6 => (1,3,4,0,0,0,0,g235D6)
  | 7 => (5,2,4,0,0,8,0,g235D7)
  | 8 => (2,1,4,0,0,6,0,g235D8)
  | 9 => (1,0,4,0,0,0,0,g235D9)
  | _ => emptyPacking
def g235I : Nat → Nat → Option (Nat × Nat)
  | 7 => lookupWord 1 2 0 4 0 0 g235H7
  | 8 => lookupWord 1 17 0 8 3 1 g235H8
  | 9 => lookupWord 1 5 0 6 1 1 g235H9
  | _ => fun _ => none
def g235 : Forest := ⟨235,9,fun i => g235Y[i]?.getD (0,0),g235C,g235A,g235L,g235I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P6_0 : block g235 6 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g235B6 : block g235 6 0 1=true := g235P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P7_0 : block g235 7 0 4=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P7_4 : block g235 7 4 1=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g235B7 : block g235 7 0 5=true := (@block_merge g235 7 0 4 1 g235P7_0 g235P7_4)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P8_0 : block g235 8 0 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g235B8 : block g235 8 0 2=true := g235P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P9_0 : block g235 9 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g235B9 : block g235 9 0 1=true := g235P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235T : checkedTables g235 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g235 0 0 0 = true)
  · exact (rfl : block g235 1 0 0 = true)
  · exact (rfl : block g235 2 0 0 = true)
  · exact (rfl : block g235 3 0 0 = true)
  · exact (rfl : block g235 4 0 0 = true)
  · exact (rfl : block g235 5 0 0 = true)
  · exact g235B6
  · exact g235B7
  · exact g235B8
  · exact g235B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235G : graphValid g235 (boundsBefore K187) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low235 : Lower true (varsX 235) (graphGoal 235) 10 := lower_forest (g:=g235) (i:=0) (hints:=16777267) (before_sound K187 V187) g235G g235T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K235 := extendKnown K187 10 [(235,[]),(243,[16,67,101]),(249,[48,65,33]),(250,[64,49,32,101])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V235 : Known true K235 := extend_ok (m:=235) V187 low235 (by decide +kernel)
def g238Y : Array (Bits × Bits) := #[(0x0,0x0),((BitVec.ofNat 152 (word80 [0xe003ff87fe1fff9ac2,0x103df000000fc0fc003f])),(BitVec.ofNat 152 (word80 [0x412805100441101ac2,0x1f145145145145145]))),((BitVec.ofNat 152 (word80 [0xfffc0007fffff8390f,0xb482500003f03f000fc0])),(BitVec.ofNat 152 (word80 [0x80301620280021380f,0x940040c30c30c30c30c3]))),((BitVec.ofNat 152 (word80 [0xfffffff8001fffd03d,0x79312000fc000003f03f])),(BitVec.ofNat 152 (word80 [0x4409801308440001d,0x7930028a28a28a28a28a]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffffffe000462a,0x8b87903f00000003ffc0])),(BitVec.ofNat 152 (word80 [0x98120024009824620,0x2879514514514514514]))),((BitVec.ofNat 152 (word80 [0x4984,0x67ec8fc000003ffc0000])),(BitVec.ofNat 152 (word80 [0xe01c043810e044100,0x63ec0618618618618618]))),((BitVec.ofNat 152 (word80 [0x2651,0x42404fffffffc0000000])),(BitVec.ofNat 152 (word80 [0x100200040010000000,0x820820820820820]))),(0x0,0x0)]
def g238C : List ColumnInfo := [(2,0,236,0,7),(4,0,234,0,7),(8,0,230,0,7),(32,0,206,0,7),(64,0,174,0,7),(128,0,110,0,7),(6,0,232,0,5),(10,0,228,0,5),(12,0,226,0,5),(34,0,204,0,5),(36,0,202,0,5),(40,0,198,0,5),(66,0,172,0,5),(68,0,170,0,5),(72,0,166,0,5),(96,0,142,0,5),(42,0,196,0,4),(44,0,194,0,4),(70,0,168,0,4),(74,0,164,0,4),(100,0,138,0,4),(130,0,108,0,4),(132,0,106,0,4),(136,0,102,0,4),(160,0,78,0,4),(192,0,46,0,4)]
def g238A : List (List Nat) := [[],[82,99],[33,83],[33,49,97,81],[49,101],[49,98,81,33],[81,33,50,99],[81,98],[97,50],[97,82,49,50]]
def g238D4 := limbs80 #[#[0x10c8ae1192d915254110,0x4110c8ae1192d5162541,0xc60c68613915c8725]]
set_option maxRecDepth 16000 in
def g238D5 := limbs80 #[#[0x90221c69765495048110,0x71543204421bf26c3aca,0x90aa284a8e4088758549,0x221ba38450951c8110f,0x454720443a62e8aa2a39,0x1c3b02a96408866ce117,0x2215e39760552c8110cf,0x553204425d325c32a990,0xca26490a608843e65f86,0x21ec1654c9214c110be0,0x8530443d86ca99242982,0xaa6490a60887705d5324,0x1f8143509214c110be0c,0x530443e82a6a92429822,0xaa710a60887585d55248,0x1f3985d6214c110da8c2,0x30443c62caaa28298221,0xeb20a60886d461553905,0x5153589514c110ad9ca2,0x443ca2a7b12a298221e,0x6a8a60886d454f825453,0x19220d514c110ba8caca,0x442f232841aa2982217c,0xa8a608874c5d15454530,0x84dd1514c110ba8c9ea8,0x438d2eab12a4982219b3,0x2a60886a621383595304,0x7e09518c110c5c43f08b,0x32e70ea9aa3182211f19,0xc608871a5d56254a3044,0x54d51cc1108f8cbf02a9,0x17b2fc22cb98221d1574],#[0x80885cc6535354540442,0x4d5190110f19c8acaaa2,0x62ebc22a320221d51735,0x884ece5181d4a404433,0x165901109d9ca303a9c8,0xf0bb92c4a82218bb87e1,0x8879858952545504430d,0x5154110db1c12a4a8aa0,0xe8aa2a2a8221e3164551,0x866ce137454550443a66,0x154110f30b12a528aa08,0x4a90e2a8221b618254a5,0x57824973dc5504436c30,0x54110d34c32a4992a088,0xa9464a8221b615260632,0x8ad9152509504434d30c,0x4110d1cc32a8a12a0887,0x9484a8221b6152606425,0xadcd62549504434d30ca,0x110b35c9ac4a92a08871,0x2a4a8221729949895254,0x64c7254950442ec32239,0x10b94ca0e4a92a0885d2,0xa4a822166992d8d52541,0x136454950442cd325b22,0xb35c92c7a92a08868ee,0x4a8221a3984593525411,0xb5458950442d5328392c,0xd1dc26a8b12a08859a64,0xa8221639942156254110,0x721c950442bc722b90e4,0x59b2702a1aa08866a611],#[0x8221669922156354110d,0x1dcd50442bc32540ee6a,0xdb2305aa2a08855c6568,0x2214eb92595700c910d1,0x5c0324429b726b2ae019,0xcc2caba0648852ee5165,0x2186d75e09650c91085f,0x943244307aebc22ca192,0xa30eb28648842f65f845,0x143f94619750c91085fc,0x1324420ff2ac3ac89922,0x30eb2a648852ee4174d9,0xbf9461d658c91085fca,0x4244296f28b2ae321221,0xe2382a4884ab64b84596,0xb1845c47054910ce8c1a,0x24423e730b88e0a92219,0xc382a4886365d9831c15,0xf9461b735491087dcc2e,0x44315ee8c16c8a92210b,0xb22a48852d64774d9152,0x84e01765491086fc9b0f,0x430f70bc02eca92218b8,0xb2a48861de17815d9524,0x4e0d7654910c4fc2106b,0x29d724b1ae1a922189f8,0xea488539e49635c75244,0xe0963d4910c66b9f04b1,0x17f28c3ac7a922126d95,0xc48842fe518759352442,0x11659891083fcc2ea3aa,0x7709c02ecaa2210bd97e],#[0xa8872cdd371dc1654431,0x17259510877cc2e4392c,0xee841ae4b2a218b874e0,0x886271d3835c96544313,0x7259510c4fba706b92ca,0x26c16e8b2a210be981d1,0x852d64482dd1654421bf,0x459510c56c1105ba2ca8,0x6c16e8b2a2149c9360b7,0x6a6e11635c55084293f2,0x54210b65c92e6b1aa108,0xaa2c6a842165b9560563,0x956595354531843c3308,0xc610b2bcb2a6a8a63085,0x6e4a8c214db905d5634,0x56158158d518431b2c6c,0x610a67c930eb1aa30869,0x6e6a8c2149f9461d6354,0x58d80dc55284217f28c3,0x10a6cc86e8b1aa708636,0xa8b1c212d990e0d5458e,0x4587591530825af22c3a,0x87bc8b09bb2a61052de,0x9a98414db905d163d4c2,0x7805d35308297720ba2c,0xd34c32a518aa09061e59,0xa8241a698654a5154120,0x725c55048365708a92e2,0xa5b9aa6a92a09056a650,0x8a4166991d8d5254120e,0x6dcd5148217f28c3acb1,0xbcc2e238aca9042fe518],#[0xc418f371602715952087,0xd4d6188217f28c36e6a8,0xc8b07bb2a91042fe5187,0xa10bf9461f629455087b,0x486154316f0fc22c230a,0xa306312c2a855a641725,0x189f74a0c6258550c4fb,0xd6154217f31ba0c4b0aa,0x704b1ac2a862bdd08258,0xbd98dd26358550c57ba,0x615432d30ac02e530aa1,0xcb94c2a8533e4d865ca,0xd99320172d8550a57ca3,0x25423b726c0ee0a92a14,0x2382a4a84da649811c15,0xb936077054950db0c930,0x54255f28c0ec5292a135,0xba2c3a862b5d38158862,0x20380300300086fc9b05,0xc01682a04e0680b81402,0x430830ce1682904f08e0,0x8aa14e2904e09912c238,0x71883045f0bb1702c056,0xb83646b0d31a0334650c,0x3d8798f01d0394710df1,0x48d11221441c7f8fc1f2,0xe13926c4b89592824047,0x5129c52ca41452844fc9,0x2cc58cb015d2b455caa1,0xc5ecbc1752e45bcb6169,0x4cc818d31461cc21812f,0xd41a534467cce19932c6],#[0x1c737e6dcda1b135c6ac,0x43c2778ed9d83aa748e5,0xf27d8f99f03da7a8f39e,0x83905a0840a808ff9fc3,0x911a2043a8690ba14422,0xda3846a8c917a2c45289,0x5049a92923a444828f91,0x4ca9892fa5c4b295929a,0xa9e93ba744e29b935a68,0x4947a8c512a1941a804f,0x53aa4542a794da9852aa,0xabc572ad959ab055aaa9,0x1000b3965ac858ab095f,0x2b0202000000400,0x20101c40608710412004,0x98204881906144120020,0x104100010410881008,0x10410000,0x9041000000000000,0x81810141000504000,0x141000a001,0x0,0x0,0x40904000000000000000,0x710100090]]
def g238H5 (j : Nat) := if j=0 then 0x1000d80000018000 else 0
set_option maxRecDepth 16000 in
def g238D6 := limbs80 #[#[0x48420443705cd2108110,0x443785d52108110d6175,0x5d15108110dd17354420,0x8110d7175544204436c,0xd71815d4204427ce1d51,0x54530443f04c9214c110,0x4427ce1d518c110f5153,0x5955450110f315454540,0x54110bb384546404438e,0xe6962549504422fe1176,0xd51504438e5915454110,0x4432ed937050910e3b64,0xe1176d49108df835d952,0xd5110cbb645c3544422f,0xe3965551408428f61764,0x549508439a5895254210,0x8439658f5254210e5963,0xd516354210e595458d50,0xd4610e39645515084396,0xcd9635c3528433658d70,0xd51638433658d70d4e10,0x833358f7254c20ad980,0x5977254c20cad64dc953,0x54120e6952d85504831b,0xd6b73549504839ad8d52,0x1c950482da6165254120,0x882da60b5454120ba984,0xe117654620e396455150,0x549508f787584615422f,0xb59831c152542dc60470,0x58862542ce6107054950,0x5423be1d6218950cad74],#[0x5d551081108bf845c762,0x48110df1815d4204437c,0xcf97654120443da54950,0x595204433d5d95148110,0x442afe116548110aef82,0xe0175481108fd8759520,0x481109f7815d5204427e,0xdf171543204423fe1576,0x54320442fce0550c8110,0x4435e5d550c8110f6952,0x54b50c8110bf181d4320,0xc8110be982d4320443da,0x9f587547204435e5d750,0x5c7204427de1d51c8110,0x4433d59571c8110de552,0xe1165c8110aef8259720,0xc81108ff8759720442af,0xfb15450720443f854941,0x507204437c5d541c8110,0x443f850951c8110bf185,0x55151c8110fe15254720,0xc8110f735454720443dc,0xbf384547204437c5d151,0x50b204437c5d551c8110,0x4437a5d542c8110fa954,0x60552c8110be98550b20,0xc8110de97454b20443f8,0xdeb8754b20442fae1152,0x553204436e5d154c8110,0x4427e61d54c8110afb86,0x60b54c8110bf181d5320,0xc81109f987d5320442fa],#[0xbbb8459720442fae0965,0x997204427ee1d65c8110,0x4427e61e65c8110be982,0xe1175c8110df1815d720,0x4c110bf381541304427e,0xbf181d4130442be61950,0x59530443d554d514c110,0x442afe11654c110adf83,0x549214c110fe14248530,0x4c110df17448530443f8,0xef36548530443bc59521,0x885304437c5d5214c110,0x443bc596214c110fd153,0x616214c110df17588530,0x4c110fd13250530442fc,0xfb15450530443f454d41,0x50530443bc595414c110,0x4437cdd5414c110df175,0x54e414c110bf18550530,0x4c110ef16590530443f4,0xdf375905304437c5d641,0x54530442fc616414c110,0x442f6e0d514c110f5953,0xd89514c110ef16254530,0x4c110bf38254530443bc,0xfd25354530443f454d51,0x54530443dcd4d514c110,0x443f4e0d514c110fd083,0xd51514c110f715454530,0x4c110df17454530443dc,0xbf384545304437cdd151,0x545304437c5d5514c110],#[0x4437c5d6514c110df375,0x616514c110df37594530,0x4c110bd983d4530442fc,0xee962509304427e61f51,0x54930443ba589524c110,0x442be619524c110d7975,0x607524c1109fb8754930,0x4c110bd983d4930442fc,0xaf986d49304435e5d752,0x589304427e61f524c110,0x443b6e0d624c110bdb83,0xe15624c110cf97558930,0x4c110cf975d8930442be,0xbdb8359530442be61762,0x59530442eee11654c110,0x442bee05654c110ef381,0x20d654c110afb8259530,0x4c110edb8359530443b6,0xebb8459530443ae21165,0x995304433e21d654c110,0x442be60b654c110bd983,0xe09518c110ef16254630,0x8c110f715354630442fc,0xdf17554630443dcd4d51,0x54a30443ba589528c110,0x442be619528c110d7975,0x607528c1109fb8754a30,0x8c110d7975d4a30442fc,0x9f987d4a30442be61b52,0x58a304433e5d5628c110,0x442fce05538c110afb85,0x607538c110d797554e30],#[0x8c110d7975d4e30442fc,0xafb8259630442be61b53,0x59630443aee11658c110,0x4437c605758c110cfb87,0x5d150cc110df17154330,0xcc110d7975543304436e,0xdb57454730443d554d51,0x547304435d5d551cc110,0x4427de1d51cc1109f587,0x59571cc110dd5535c730,0xcc110d9d7454f304433d,0xadf83597304432f59574,0x59730442afe1165cc110,0x4423fe1d65cc110c7d75,0xe095150110fb14254540,0x50110f715354540442fc,0xfb15454540443dcd4d51,0x509404437c5d55150110,0x4436e5d54250110eb965,0x60752501109fb8754940,0x50110bb984d4940442fc,0x9f987d4940442be61b52,0xd4d40442fce055350110,0x442ee6135350110bf181,0x61f5350110af986d4d40,0x50110fb181551404427e,0xeb96555140442eee0954,0x59540443bce056550110,0x4437ce057550110ebb84,0xe1175501109fb835d540,0x90110bf382546404436e,0xf735354640443dc54d51],#[0x546404437c5cd5190110,0x4437c5d55190110fb384,0xe1d5290110d797554a40,0x90110bf181d4a404427e,0xaf986d4a404435e5d752,0x54e404427e61f5290110,0x443765cd5390110bf381,0x60753901109f98754e40,0x90110af986d4e40442fc,0xcf9655ce404427e61f53,0x59640443aee116590110,0x4427ee0d7590110cfb87,0x58952541109f582dc550,0x54110cef72589504439b,0xa7f8558d504429fe1562,0x5d950442afe116554110,0x4432fe1176541108ff82,0x5895154110f715254550,0x54110ef36254550443bc,0xf715454550442fce0951,0x54550443bc5915154110,0x4437cdd15154110ef364,0x58a5154110f715294550,0x54110bf18294550443bc,0xdf37394550443bc58e51,0x1c550443dc5487154110,0x442eee117154110bf182,0x9cb7154110f7152dc550,0x54110bf182dc5504437c,0xf7154dc5504437c5cf71,0xdc5504437c5d37154110,0x442fc6043254110bf184],#[0x6143254110bb9840c950,0x54110af9860c950442de,0x9fa870c9504427e61c32,0x4c950443da5493254110,0x442fc6063254110af986,0x6163254110f69528c950,0x54110af9868c950442de,0x9f987cc950442be61b32,0x509504427ea1f3254110,0x443ce5514254110f6952,0x6154254110ebb6450950,0x54110af98650950442de,0xf695290950442fc60642,0x90950442de6164254110,0x443ba5895254110af986,0xa055254110f718154950,0x54110f696254950443dc,0xe7b6254950443da98952,0x54950443da1c95254110,0x4439e58d5254110f6b72,0xdcd5254110e7b6354950,0x54110e7964549504435e,0xb7b84549504439ed9152,0x94950442fc6065254110,0x442de6165254110ee962,0x58b5254110af98694950,0x54110e7b62d49504439e,0xe7b63d49504439e58f52,0xd49504435edcf5254110,0x4439ed935254110e7964,0xe156254110b7984d4950,0x54110ee87258950442de],#[0xcfb7358950443badc962,0x58950442bee0d6254110,0x4439ed516254110e7954,0x2156254110afb8458950,0x54110e7b85589504439e,0xb798598950442ee61262,0xd89504433edcf6254110,0x442fc6047254110af983,0x60c7254110de9721c950,0x54110bda831c950442f6,0xbf3815c950442ee61072,0x50d50442fc6067254110,0x443aed914354110bf381,0xa1d4354110dbb7450d50,0x54110af98690d504427e,0x9fa8790d504427e61e43,0x54d50442fce055354110,0x44376dce5354110ddb73,0xe156354110af98694d50,0x54110afb8258d50442de,0xe7b8558d504439e21563,0x98d50442ee6126354110,0x442be60b6354110b7985,0x2097354110bf3815cd50,0x54110beb825cd50442fa,0xbb9849cd50442fc60673,0xdcd50442fc6077354110,0x4437ca077354110df181,0x59154541109f984dcd50,0x54110dbb7455150443ae,0xb7b8255150443dc60554,0xd5150443cedd15454110],#[0x442be60b6454110b7982,0xdd36454110af983d9150,0x54110bf3815d150443ae,0xcfb8758a504427e60f74,0x54e50442fce055394110,0x4433ee1d6394110dd973,0xe0971d4110cf5625c750,0xd4110cf5635c7504427d,0xa7f8558b504433b5c962,0x5c0324429fe1563d4110,0x4433ed95700c910cf965,0xd95740c910cbd655d032,0xc910aef82594324432f,0xc7d7559432442afe1165,0x594324423f61d650c910,0x4431f5d7650c9108ff87,0x601750c9108fd87d9432,0xc910c7d865d4324435e,0x8ff855d8324431fa1975,0x59132443d354d524c910,0x4432f5d3644c9108fd87,0xe01744c9108fd87d9132,0x4c9108ff865d1324427e,0x8fd8759532442afe1165,0xd95324423fe1d654c910,0x4427ee01754c9108fd87,0xe09764c9108ff865d532,0x4c9108ff845d9324433b,0xde5525c6324423fe1576,0x5c6324433d595718c910,0x4433b5d9528c910cf765,0xe11658c910adf8359632],#[0x8c9108fd8759632442af,0x8fd87d96324423fe1d65,0x5da324427ee01758c910,0x4427e60f70509108ff85,0xe1165509109f985dc142,0x909108ff8759542442af,0xcf5655c6424437954971,0x54a42442fae015290910,0x442afe116590910ced76,0xe1d65909108fd8759642,0x909109fb805d6424423f,0xdf1711c1524423fe1576,0x1c152442f660c7054910,0x4433e5d87054910bb984,0x9c77054910df171dc152,0x54910cf976dc1524437c,0x9f581dc1524433e9db70,0xdc1524437c6077054910,0x4433ed8b7054910df281,0x61370549109f983dc152,0x54910cf965dc1524427e,0xcfa86dc1524433ed9770,0x989524427e6037154910,0x4429f6176254910bad84,0xe1d6354910b7980d4d52,0x54910aed82d8d524423f,0x8fd87d8d5244337dcf63,0xdcd524427d6077354910,0x442bb60b64549108fd86,0x61f6454910cbf74d9152,0x549109f581dd1524423f,0xaef82595524423f61b74],#[0xd9552442afe116554910,0x442b7e0d7654910aed82,0xe0d7654910abf845d952,0x549109bf845d95244277,0xcf7815d9524433ee0176,0x5d9524423fe057654910,0x44337e0d7654910cdc83,0xe1576549108ff835d952,0x549108fd80dd9524431f,0x8fd84dd9524423f60f76,0x5c6524433d5957194910,0x442bbe096594910cf765,0x60b6594910abf8459652,0xd4910cfb625c352442bb,0xcfb635c3524433e58d70,0x5c3524427ee0d70d4910,0x4433ed9170d4910cf964,0xd8971d49109fb845c352,0xd4910cf5635c7524433d,0xcf5645c7524433dd8d71,0x5c7524433dd9171d4910,0x4429f61762d49109f784,0x5cd63d4910aef8258f52,0xd49108fd8758f5244337,0x8fd87d8f524423fe1d63,0x593524427de0573d4910,0x4423f61d64d4910cbd74,0xe1176d49108fd87d9352,0xd49108ff835db524426f,0xcbf845db524432f21176,0x58d624423fe1176d4910,0x442bbe096558910aef82],#[0xdd56558910abf8459562,0x58910aed82995624431f,0x8fd84dcd624431fdd665,0x1d5624423f6177358910,0x4431f5d47558910add83,0xe0d7558910af7815d562,0x58910af5819d562442b7,0x8fd83dd5624431fdd675,0x596624432f5957498910,0x442afe116598910aef82,0xe1573d8910c7d7559662,0x551108ff835d7624423f,0x9f980dc9544437c5c570,0xdc9544427d6077255110,0x442afe1165551108fd86,0xe116555110e7b8059554,0x55110cfb805d9544438f,0xcbf845d9544423fe0976,0x5c3544423f60b7655110,0x4427ee0172d51109fb83,0xe1165d5110cbf645cb54,0xd51108ff825db544438f,0x8ff835cb644432fe1176,0x5d7644423fe1572d9110,0x4432fe1175d91108ff82,0xdd37059510df371dc165,0x59510dbb80dd1654436e,0xef371dc1654432fdd370,0xdc165442be60f7059510,0x443aedd37059510eb874,0x5c87259510af984dc165,0x59510cbf741c9654433b],#[0xaf7815c965442bee0172,0x5c965442b720d7259510,0x4432f1d17259510adf83,0xe117259510cbf745c965,0x59510af9809c965442af,0xcef729c965442bd60672,0x9c9654432fdd27259510,0x4432f1d37259510abd84,0x60f7259510cbf74dc965,0x595108fd84dc9654423f,0xebb80dd165442bee0174,0xdd1654423f60b7459510,0x4432fe037459510cbd80,0x60b7459510cbc82dd165,0x59510cbe82dd1654432f,0x8ff835cb654432fe0b74,0xd4d40842ee6135350210,0x8427e61f5350210af986,0xe0d7550210eb96555140,0x54210cfb865d5408427e,0xef16154550843b658d31,0x5c550843b658d5154210,0x842eee117154210ed963,0x58d5254210ee96254950,0x54210e7b7654950843b6,0xed9635c9508439e58752,0x54d50842bee197254210,0x843b65cd6354210ed963,0xd516354210e795458d50,0x54210ed98158d508439e,0xed97458d50843b655163,0x58d50843b66116354210],#[0x842fae097354210ed985,0x6137354210afb865cd50,0x54210eb964551508427e,0xafb865d1508439edd954,0xdd9508427e60f7454210,0x842be60f7654210af982,0x54d514c610af984dd950,0x4c610ed56354531843d5,0xadd8654d318439d59551,0x58d31842b7e19534c610,0x8427ee01754c610cdd75,0x60372546109f983dc151,0x54610cdd63dc9518427e,0x8fd86dc9518431f59772,0x54d518439758d5354610,0x8429fe195354610a7d86,0x61b5354610e5d63d4d51,0x54610cdf7358d518429f,0xe5d8558d51843b560563,0x58d5184397a156354610,0x84337a1d6354610cdd87,0xe0d65546108fd86dcd51,0xd4610cf9625c3518429f,0xced7258b518433e58d70,0x5cb518427ee0172d4610,0x8431f59572d4610cdd63,0x61953d4610e5d6354f51,0xd4610cdd7358f518429f,0xcdd8758f518439761563,0xd4961842be6035258610,0x8423f61f5258610af581,0x5977054a10ee962dc152],#[0x54a10cf976dc1528439e,0xcf986dc1528433e59770,0xdc5528427e6037154a10,0x8433758f7154a10ced62,0x58d71d4a10c7d65dc552,0x54e10c7d655c75284337,0xcdd63dc5538427e60371,0xdd15384337dd16354e10,0x8423f61b7454e109f980,0x6137654e108ff845d953,0xd4e10cf9645c3538423f,0xcdd7458f538433758d71,0x593538432f5d164d4e10,0x842b7e0d5458e108fd87,0x60f5458e10af980d5163,0x58e108fd87d5163842b7,0xadf855c563843375d571,0x55163843a75d15458e10,0x842b7e1d5458e10add87,0x5d57458e10add87d5163,0x58e10adf855d16384337,0xadf845d563842b7e0575,0x9d563842b76067558e10,0x8427e6037355210add84,0xe0d76552108fd86dcd54,0x596108fd83dd9548423f,0x8fd84dcd65842afe1171,0x54d610823f60f7459610,0x82bd6135358420af784,0x5937254c20ecd63dc953,0x54c20e6d65dc953083ab,0xced64dc9530833b5db72],#[0xdc9530833b5977254c20,0x8337dd16354c20ced86,0x60d6454c20cbf7459153,0x54c20cbd8759153083a7,0xc7d65dd1530832fa1d64,0x5d9530823f61b7454c20,0x823f6137654c208ff84,0x5d164d4c20cdd7458f53,0xd4c208fd87593530832f,0x9fb805d3530832f61d64,0x5d1630831f59574d4c20,0x82b7e157458c20cdd75,0xe117558c20ecf825d563,0x59420add849d563082b7,0xe6f825cd650823f61373,0xdcd650829fe117359420,0x483da6015254120a7d84,0x5493154120f6b8054950,0x54120f69528c550483da,0xf395450550482be61a31,0x54550482be61a4154120,0x483da54a5154120f6952,0x5496154120af98694550,0x54120b7b8558550483da,0xb798598550483da54a61,0xd8550483ba54b6154120,0x483da5487154120eeb72,0x1c97154120f69525c550,0x54120beb825c5504837a,0xf69529c550482eee1171,0xdc550482fa60a7154120,0x483da54d5254120f6952],#[0xdcd5254120eeb6354950,0x54120f6973549504837a,0xf698354950483dadcd52,0x54950483dae0d5254120,0x4837a5cf7254120f6887,0x6137254120f6954dc950,0x54120ddb7354d50482fa,0xbeb825cd50482be60763,0x55150483da6095454120,0x482be6076454120f3b74,0xe1d654c520beb825d150,0x8c520cf576546314823f,0x8fd8759631482b7e0d65,0x5da314823fe1d658c520,0x4827b60b70545208ff85,0x6076354520a7d85d8551,0x54520cdf73d8d51482bd,0x8fd86dcd514823f61f63,0xd9551482bde056554520,0x482b7e0d7654520af581,0x60f76545209df835d951,0x94520af781596514823f,0xcfb615c351482bd60765,0x5c3514833ed8d70d4520,0x4835e55170d45209fb83,0x61761d4520cfb645c351,0xd45208fd87d8f514829f,0xc7f75595614823fe0d76,0x596614831fdd66558520,0x4831f5d56598520af781,0x61b7154d209f980dc553,0x54d209f980dd1534823f],#[0xadf83595534823f61b74,0xdd9534823f6077654d20,0x4827be1172d4d208fd84,0xe1176d4d208ff815db53,0xd8d208ff855c7634823f,0xdeb72dc1654823fe0575,0xdc1654833edc77059520,0x482be60f7059520eeb72,0xe017159520cf5711c565,0x59520adf835c565482be,0xcf7719c565482be60271,0x5cd654823f60f7159520,0x482bbe097359520afb80,0x61373595208fd81dcd65,0x54220ef161545508823f,0xe7b52585508839e54961,0x5c5508833edcd6154220,0x8833edd97154220bbb84,0x5895254220afb865c550,0x54220beb8254d50883ba,0xe795458d50883b658d53,0x5cd508839ed516354220,0x882bee197354220beb82,0xdd95454220eb96455150,0x54220afb865d1508839e,0xaf983dd950882be60776,0x58551882be6137654220,0x8839d54d6154620cf772,0x6037254620e775358551,0x54620e5d6354d518827e,0x8fd86dcd5188337dcd63,0x5d951882afe117654620],#[0x8832fe1176546208ff83,0x58970d46208fd83dd951,0xd4620cf9635c3518833e,0xe5d6354f518823f61d62,0x58f51883375cd63d4620,0x8827be0973d46208fd87,0x6035258620afb8054961,0x58620af581d4961882be,0xaf980d4d61882bde0553,0xd4d61882bd6075358620,0x8823f61b7154a208fd87,0x6037154e20deb725c153,0x54e208fd86dc5538827e,0xced76dc953883b358f72,0xdc9538837a6037254e20,0x8833b5937254e209ed81,0x61b7254e20ced65dc953,0x54e20cdf7458d538833b,0x8fd86dd1538827e60374,0x5d9538823fe057654e20,0x8823fe117654e20cef82,0x6137654e208fd81dd953,0xd4e20cf9645c3538823f,0x8fd87593538832f5d164,0xd5163882be6035458e20,0x8823f61f5458e20add83,0xe0d76552208fd86dcd54,0xd52208fd83dd9548823f,0xabf845c5658827be0973,0x5cd658823f60f7159620,0x8823f6077359620aef82,0x60f74596208fd84dcd65],#[0x54550d7952dc1515423f,0x9f983dc1515427e60b70,0xdc1515435e5537054550,0x5438fd9154545509f984,0x5497094550cbf74d9151,0x94550cfb635c2515435e,0xaf582d86515439d54b61,0xd8a51542bd60f6194550,0x5423f61f6294550ced72,0x5c961185508fd87d8e51,0x18550eb784584615433d,0xd6d72548615433de1d61,0x5c8615423fe1d6218550,0x542bbe0963185509f980,0x60173185508ff8758c61,0x58550db874dc1615427e,0xd6f72549615436edd370,0xd49615434fdd15258550,0x5425fa1f5258550d3f74,0xa0c6258550add8318961,0x58550cbf7418961542b7,0x8fe8718961542af61062,0x989615432fdd16258550,0x5432fdd26258550cef72,0x2096358550cbf74d8961,0x58550aef8258d61542bb,0xcbf7498d6154337dce63,0xd8d61542af6126358550,0x5432fdd36358550cbc74,0xdd15458550e3f6455161,0x58550d3f74d51615434f,0xe7552d86615436ee0374],#[0x54a61542bd60b6198550,0x5435e5c35298550d6d72,0x61f5298550d6d72d4a61,0x98550af78158a615425f,0xcef635ca615437a60172,0x5ca615435b6157298550,0x542bee0162d8550ced86,0xe0172d85508fd8794b61,0xd8550cf8805cb61542be,0x8ff835cb615433ee0172,0x5cf615423fe1172d8550,0x5423fe1173d85508ff82,0x61273d8550af9809cf61,0xd8550a7d859cf61542af,0x8ff835d3615423fe0974,0xdc1525427e6077054950,0x5427e61370549509f983,0xa187054950b79811c152,0x54950b7981dc152542de,0xb7983dc152543dad8b70,0x5cd52542de6137054950,0x5433bd897194950b7b80,0x6017118950aed81d8a52,0x18950df1805c4625427e,0xcef8758862542bbe0562,0x5c7625433bd897198950,0x542afe1171d89509bf84,0x21171d89508ff835c762,0xd8950cbf845c7625432f,0x8ff815cf625423fe1171,0x5d3625423fe1173d8950,0xd423fe0d74d89508ff81],#[0x20d7258750abf845c161,0x58750adf835c961d42b7,0xabd849c961d42bd60672,0xdc961d423f60f7258750,0xd42bd60673587508fd84,0x61373587508fd82dcd61,0x587508fd82dd161d423f,0xadf835c562d423f60f74,0x9c562d42be6027158b50,0xd423f60f7158b50aed82,0x6077358b508fd84dc562,0x58b508fd84dcd62d423f,0x8fd81dd162d42bee0174,0x1800023f60f7458b50,0xa80240078018004800c,0x65053412c04500ea0300,0xc07501bc069017a05d01,0x8dc21f084020107c81e,0xbac2ca0ac829109e4258,0x5c33f0cc03210c483030,0x83ea0f243ba0e4036f0d,0x471114044110ec41a100,0xf813a44e313504b31248,0x2153053d14b851f141c4,0x167458e162057915a855,0x74c5cd171c5b816c85a3,0xb4627183c60017e85e21,0x864b191463f18e463318,0x68a1a106751998660196,0xdb1b0c6b41a946961a40,0xa1c5070e1bfc6f01ba86,0x1d2873b1cd472f1ca471],#[0xe9078c1e1876e1d7c759,0x887ef1fa47da1f2c7bc1,0x486d2178858212483120,0x8eb234c8b2228c894221,0x3c24b4915243c90023c4,0xd25f896f258095a252c9,0x273c9c026c4999264c98,0x85ca11282ca0527b49de,0xe8a742970a4d28b0a1d2,0x8ad72b44ab02a60a8929,0xb4c2cf4b2e2c58afe2b9,0x9d2e5cb882e08b732d90,0xe2f7cbd02f04bb22eb0b,0x309cc183024c032fd0be,0x198c573144c4b3114c36,0xcb13264c8a3210c753,0xccf933ccce43354ccf33,0xd4134c8d2c3474d0533f,0x92360cd743594d56351c,0x1372cdbc36d8da73660d,0x3828e0437d4def3780dd,0x96ce4c38f4e2e387ce10,0xb0e9d3a14e76399ce613,0xcee53b58ec73ae0eb23a,0xf2d3c9cf0f3c00ef13ba,0x7e3dbcf603d68f4b3cf0,0xd3edcfb13e88f9c3e34f,0x3fb4fde3f60fd23f30fb,0xb101d405d0083fe4ff3,0xf506e417d05041050324,0x90c843090b3429109541,0x122444d10443d50dd433],#[0x8545d91674585152450d,0xd46f91b846c91a346511,0x48191f747c51e247711c,0x9a525a4909233486d20c,0xe92b44ab929f4a412814,0xd3054bd92e74b612c94a,0x3564d1d3384ca53114c2,0xc24ea93894de936b4d71,0xc50353fe4fe13e94f693,0x510d43d50dd43150ad41,0x25148e51fd4705185452,0x4d4cd52f94b852c94a35,0x550353f54f753a14d953,0x54254cd524545550f542,0x8155c956c557554e5521,0xb57555bd56b95a856415,0x58bd61758215f957a95d,0x995656594164158ed635,0x6d6955a3d68959e966b5,0x16dd5b396bf5ae56aa5a,0x7375ca17195c056f25bb,0x765d9d7585d4974c5cf5,0xc5e997975e4578b5df17,0x5fdd7e85f657ca5eed7a,0xfd83960cd8246079806,0x618c962e98a262058606,0x1935647591764458f063,0x97d65dd9686565953651,0xbc66b59a766619926631,0x267b19e667399c867099,0x6865a1368359fe67e19f,0x961a52690da3d68b9a28],#[0x81a916a09a7c69d9a5e6,0xdaf46b95acd6b1dab86a,0xb4e6d21b306ca9b126c0,0x8d6e1db786dc9b6c6d75,0x56f19bc06ec5bab6e95b,0x6ff1bf66fc1be16f6dbd,0x135c3e70bdc297069c0b,0xdc7d71ddc687189c537,0x9cb372b5c9e723dc8972,0xcfb73d5ce6735dcd1730,0x4c74f5d2e747dd197405,0x47639d7f75c1d617549d,0x7735dbe76e1da97669d9,0x831dfd77b9de87765dd3,0x9e3c78d9e277861e127,0x1e69798de547939e4879,0xeb17aade9c7a35e8779e,0xe77b85ed27b31ec67b01,0xd7c5df117c09efc7bd9e,0x7d7df507ce1f327cb1f1,0xf2dfbc7e6df8c7df5f6e,0x4e00d7fd5fe67f81fd17,0x203a80d202e80a202280,0x8281f206d817a04f810,0xca82ee0b5829a0978246,0xb843210683ba0df83420,0x8576157852213984aa11,0x67218d861e18185ca163,0xb61de87621c986ea1ab8,0x620b88161ff87e61f387,0x24a88ee2238876217884,0xad8a7a2868a022688966],#[0xe8b9a2d78b462c28af22,0x8d2633a8cae3138c362f,0xdfe3708daa3648d7a34f,0xfa3b88eca3ac8e7638e8,0xe4008fc63e28f723cd8e,0x43690c2421906e415903,0x6c919a460916a44b90f2,0x693024a8928a49391ee4,0x94224f993ce4e4937a4c,0x4d6526948251a945250e,0xf656e957e550950653b9,0xe5ad967a598964a58395,0x5e397525ce97225c296c,0x22982a60497fa5f897a6,0x8992664398d262e98a26,0x9a6a68299ce66d997a65,0xb8a6dc9b366c79ae26a9,0x627099c0e6fd9bde6e89,0x673f9ce67339cb671e9c,0x77e9dbe7609d4674b9d1,0xbd9e967969e4278a9e12,0x79ffe7f99faa7e49f7a7,0xa166853a112835a09a81,0x2aa89ba256886a202868,0x7e8fea3768cea3228b9a,0x2961a54a94ca4f692ea4,0x9d6a71e9b8a63a97fa5c,0x39a8aaa09a7ea9eba772,0x5aa36a75a99aa57a922a,0xac2eaeaab6eac3aad2aa,0xddeb71ad8ab53ad12b23,0x22bb9aeceba4ae56b7da],#[0xabf8afcabe3af76bceaf,0xc37b0c6c2bb072c0daff,0x76b1c2c6ab192c55b11a,0xcb29aca0b26ac94b216c,0xb372ccdb31ecc1b2caca,0x46ed0cb41acf7b3a2ce2,0x46d4bb516d3fb4e6d2ab,0xed78b5cad63b576d57b5,0xdb7b6a2da2b64ed8db61,0xf6b79ede1b74adc3b6f6,0xeb89ae20b86ae14b816d,0xb9bae68b966e53b912e3,0xa92e9eba3ee80b9eae74,0x8eeddbb3aebfbac2eaab,0xaf1cbc5af07bbe2ee9bb,0xf5bbd56f4fbd02f31bc8,0x88be0af7cbddaf70bd86,0xbf2afbbbeb2fa6be5ef,0xc026ffabfd2feebf7efd,0xdb027c08701bc05700f,0x8f054c13b048c10b03cc,0x708ac21307ec1bf069c1,0xc9c30f0b4c2bb09fc26,0xedc39f0e1c36f0d5c33f,0xec49b120c44710bc3f30,0xc603171c58b15cc53713,0x7471cbc7171b6c67b18f,0x67213c8131f5c7bf1e0c,0xb264c957246c8df228c8,0x2b5ca9b28ec9ff270c9a,0xfdcb972dfcb672d3cb37,0xcccdb327cc63309cc0f2],#[0xce4338acdcb36ccd5333,0xef73b7cec73abce97396,0x3b3ffcfe73e1cf4b3ccc,0x343ed0bf429d06b414d0,0x462d173456d14344ad11,0x98d22747ad1d346ed1a3,0x2d3b34ddd3174b6d29f4,0xd4d3525d47f510d4074f,0x587552d533546d50353a,0x3b588d5e7573d5b7567d,0x35b5d6bf5a9d66b594d6,0x5f4d7bb5dfd7675d3d71,0x21d86f615d83f600d7eb,0x42090442d8cf62dd89f6,0x84820884820904420904,0x8848208848208848208,0xc0581206100dc4088404,0x60904190b04830b04820,0x482038200c0510083021,0x25040171182064942028,0x84c20184c24104819283,0x987250984100a84c30a,0x10482a130d4a13082415,0x441328210064a084a4a,0xb04c201845801045801,0x13080610042e150804c4,0x24130c0a13082a13080a,0x986100a84c309020054,0xbd8c0e18402a130c2015,0x81c0c10181a082001c10,0x40803080000205040a0,0x41000008022040000201],#[0x2001004600080c080020,0x800000000310041,0x402c1040000808301040,0x8881001008ac10101810,0x60c08000081040020c0,0x308c2005608080208001,0x80000482088c12200c20,0x4048905120803312462,0x20209208408040620323,0x10ae00800c12088816,0x22300040288122020136,0x482088c1014409101208,0x90412082a20484000060,0x20000002320840604460,0x10042918323510043118,0x20c31100422082230405,0x108880308440810922,0x200c2110241044722082,0x1102002010082080412,0x3c100060818183024104,0x41041e09101078200,0x84000400082160482080,0x4122020058103024401,0x440400b0206918400000,0x8a080010302060488080,0x20820000102000904102,0x408080410000782000c1,0xe0402080010410602800,0x20810100000822240840,0x50010041020200081040,0x80410024081810202003,0x20006304020820004240],#[0x81a08200004040000000,0x81810202840400202008,0x100820580040004020,0x28300030404040000008,0xa081a03000c0e081410,0x14151020505000812504,0x410400a8341040010008,0x208890210541002a080,0xc282220084050445810b,0x41028200040000a08401,0x22e9284000010402081,0x40a0800101020814100,0x60a4480082f22080605,0x10b8215040800300040e,0x20504440800000200,0x40010008141000a08041,0x20014002001250,0x20504003020818103020,0x40110542c28215040c28,0x82010682080810004220,0x820000614021004102,0x8000106040a08005040,0x8385070a08185070a,0x20048183021202840604,0x881014a081410000a8,0x82030400081410282080,0x38101880308000800100,0x4401808392e070018000,0x2020408020808030107,0x4000c401808311304201,0xc10082002c1028211080,0x802000410000202002],#[0x404000001880208000,0x80000408001040008200,0x820203810400108020,0x18103020991040004102,0x40620042002006098808,0x40084000410000802230,0x282000000400082000c,0x40608005040808001000,0x80000000010000080000,0x8003041e0800004000,0x404080c4000400001040,0x80412002050400103250,0x5040028241040000a0,0x1000020205040010200,0x200101000000000a080,0x20000100020000100,0xe040000a08000040000,0x80412090020000002000,0x560c1858100020204000,0x84010400902004810b0,0x99410000000024081840,0xc08006040608306040c0,0x80008001001608106060,0x212041c083c1001e0b0,0x20014104240800038100,0x40600203042408001008,0x18100000000000000c10,0x60182a0820504140854,0x70400a8325044405080,0x4a1000c041207080a080,0x14a0800c054a0829,0x40000110215042a08141],#[0x19282010400502830,0x20c04100000020000,0x82010208294a10001000,0x2008810008000805228,0x820000004000000000,0x40000008022040808001,0x2008810000000080010,0x100000020008000000,0x88208000040000200,0x3282000012082650414,0x104001820000000100,0x408081010200000000,0x10006a58104000400000,0x80400100000400004a,0x82000200001000200040,0x2000400080020403220,0x4800c0a0200060004001,0x5040028207040e08140,0x184a071004081c10b02,0x50008141004a0818104,0x41030280042c13030607,0x808048042858504840e1,0xe0a0860201040102821,0x10020a1c160410601680,0x9c2840000c042a090810,0x50400602005410c820,0x141000200040000808,0x10400000002000408080,0x20000104000000000820,0x8081000408041000000,0xe080000000000000406,0x10000080001c100],#[0x205040008010040008,0x82001410018060800000,0x2a0814100000002,0x1908200021040008541,0x810002040400008080,0x800100000000020000,0x4081c1000808001000,0x80000000070400,0x4000000800000100000,0x41000608000,0x10800b02061410b02000,0x82c0040200340042b2,0x10408010a8008041,0x82061410282050010902,0xa0021606800d00102,0x840e068a12081c08381,0x820000e9184000000040,0x20a890202800848190,0x140040010cc50800b5,0x800d0504c00406282000,0x20800004000020,0x810a8207040000000000,0xc02190b8418042a085,0x3820314102820204,0x10200000004040000,0x80000010082000000400,0x100000060,0x408]]
set_option maxRecDepth 16000 in
def g238H6 := limbs80 #[#[0xc1c18204289810000201,0x5000000002140801,0x3800600009044c48018,0x83068800610043330c0,0x50e00612021401f0604,0x68302065418000403,0x66411c0a1844b163028,0x1811008581,0x77094e91a96428000000,0x249e3886ec2b340a841,0x280d240d8000000,0xc485504b8427e022400,0x2c00002563554c40b000,0x2a84d152ec4158855180,0x910160d0ef80c9802084,0xe502bc811f40a2421bc1,0x3782c8024e084b41abd2,0xce4073c26f49f6802b84,0x827244568080815ed0,0x10094000000,0xea817000000002001000,0xae4e4081f088d4006b04,0x2001781e40002c2d301,0x8c6800000000000000,0x3910800014c5a423c00,0x704166cc300000413000,0x3800008205d020812308,0xf800000000000000000e,0x3809c82c0000302,0x301040000000000,0xbb947b4200000181bc00,0x700000000002bb42dc80],#[0x960284000000180001c9,0xaf80e6c1c681410a7c82,0x900000000242480002d1,0x2014c41b100df018402,0xbc41f400008c44000000,0x24f8000204b388,0xd18530a504019cc23000,0x8e00bc810050980001c1,0xea02f44049488f844441,0x9fc1d552a2d1c1486440,0x4dcca0000301a2c152c4,0x9cc10c000000f11a014c,0x8402614288d42964f5c2,0x3c1fd101740,0x1cc6248ac000000,0x204ec00000001928c00,0xe00002c2eac07c000000,0x99640f8062008f82aa42,0x3013882280001c2,0x1400010118087c000000,0x63408b44b40001c27911,0xe1410b417bc22d883a04,0x140000a503c2550065c8,0x36567c5e9111ec2,0x2d293c47800,0x188828c2a500fc000000,0x90c04400000000000350,0x2c16c823404aece8c00,0x1c0000111880fa098800,0xcc2c648680001426882,0xdb0c38803c4468826702,0x38c557d19d80428c5281],#[0xe851ccc1c89c2e422311,0x142b5c1dc11,0x1c0000000000,0xcd047c00028496481000,0xb602e542d94099d00582,0x312e8000241,0x50000380340c7c641000,0x406d41140000000340,0x8ac1240003000b428c00,0x3c25c804c000308,0x5dd134817e8212484c00,0xa7c4840003ca3ad02a4c,0x79100a84900000000180,0x9b927c81ecc110413e00,0xf202ee48a9c2a180b544,0x2d6005442,0xbc00000002cc74000000,0x87028392f241f8000104,0xc800000001c8600000d0,0x1d9e80000000281e3c6,0x446481b800,0x70000090c40000910c00,0x4b8247c0cc00000001cc,0x37c19a593a51c40001d0,0x57c1eb41480001002541,0x1c032087b4439c43cc1,0x2c2394208024000,0x1d405802ad8801d4a800,0xe0000184324874000350,0x48968a00dc0c0000280,0xe1818800000000003bc8,0x3c05c4c54c129818010],#[0xac025a64f08558827400,0x3495242fe4859c0,0xa4000000000003613000,0x1d84881,0x4400000c2c00000c8000,0xa0000391400002d1a741,0x1c0f70252d93d407451,0x38000260280000000000,0x96400000d400010a4098,0xfe01c2c96701cf48cc41,0x5e812c000000028168d0,0x24c3c0003c004000004,0x80ef80c4000000]]
set_option maxRecDepth 16000 in
def g238D7 := limbs80 #[#[0x2ecb9840887e12108110,0xaf2ea102216e5d02044,0x836cb1aa1084bf745951,0x10ddac4a9021da549504,0x427ebb2a40867d65548,0x810cfacba90213fdd952,0x40435eb22a8084fd76d4,0x50109faecaa0219f5955,0x540433eb2ea8084ff765,0x594109fee4b28213f5db,0x420443f8a8840884ff74,0x1c81109faec902217e5d,0x4720443f8a0e40885f57,0x52c8110fd28590221fc5,0x5d720442fcba640887e9,0x2214c110fe242982217e,0xc90530443f8a0a60887f,0xf2514c110fe2a298221f,0xbed89304437cb1260887,0x6fb654c110df2ca98221,0x1be58a30443f8a8c6088,0x86f9658c110bf2e71822,0x217d5c730442fcbac608,0x887f15150110b7ae9982,0x221ee55140443dca1280,0x885f97550110df2caa0,0x2217e5ce40443f8a8c8,0xa0885f97590110df2cb2,0xa82213f5d950442fbb8a,0xaa0887f25154110fe2a2,0x4a8221fcdc550443f838,0x12a08877b5254110ef2a],#[0xc6a8221bed89504437cb,0xb9aa0886fb6354110df2,0x6a8a8221de55150442fd,0xdb22a0886f96454110ef,0xf2c5282217edd1504437,0xfcb9ca0886f96394110d,0xbeae3a82217e5d650442,0x2deba064885f9700c910,0xafcea192215f5d43244,0x427ebb264884fd760c91,0x109faed192217d5c6324,0x442fab8c84885fb70509,0x910bf2e0292213f5da42,0x2442eeb98a4885f57114,0x4910b7ae829221779cc5,0x52442fdb82a4884fd761,0x949109feeca92213f5d9,0xa52443b7a94a4885f571,0x1d4910bf2e1a92213f5d,0xcd624427ebb6a4885f57,0x74989109feeab12213fd,0x5d7624427eb9ec4885bd,0xd6555110d7ac8aa2213f,0xfdd9544427ebb2a88867,0xbf64d5110bf2e1aa2213,0x3f5db544433eb2ea8886,0x4fd75d91109fae5b2221,0x1bedc165442dfba2ca88,0x84ff72595109fee0b2a2,0x21afdd1654435e3a2ca8,0x84fd72d95109fee8b2a,0x4217e5d720843f4a9641],#[0x1086f96550210f72a8a0,0x8421de54950842fcbaa8,0xa1086f96254210ef6a4a,0xa84217edcd508437cb1a,0x2a10877b5454210ef2a8,0xca84217edd1508437cb2,0x82a3086dd634c610df6e,0xc6a8c21b758d51842fdb,0xb86a30867d6554610dbc,0xcc7a8c21b758f51842fc,0xdb82a50867d65d4610db,0xbac6a9421bb58952842f,0x3eb2aa5086de6354a10d,0x9feeca94213f5d952843,0x36eb1ea5085f970d4a10,0xcfacba9421b798f5284,0x436eb1aa7084fd76d4a1,0x109feeca9c213f5d9538,0x8436eb1ea7085f970d4e,0xe10dbae2b1c213f5db53,0x38436faa2c7086dd5458,0x8e10dbaeab1c21b75d16,0x638436eaa4c7086de755,0x55210d7ac8aa421b7d52,0x9548427ebb2a90867d65,0x5d5210bf2e1aa4213fdd,0xc9658427ebb6a90867d6,0x74596109fee6b2c213fd,0x58d510837ab0aa2104ff,0xd6554420dbcc6a8841b7,0xfdd9510827ebb2a21067,0xdd63d4420deac3a88413],#[0x9f597510836f31ea2106,0x6f553584209faeda8841,0x1bd5d5610837ba9ac210,0x6f55398420deceab084,0x417bdc9530837ba9cc21,0x106bd6454c20dbac6a98,0x8419f595530835f322a6,0x6104ff7654c209faeca9,0x9841af593530836eb1ea,0xa61067d65d4c20d7cc9a,0xb1841b75d1630827ebb6,0xaca106de7558c20dbaea,0x2b28413fdcd650827fb8,0x9aca1067f7159420cfae,0xa4a82419fdcd650833eb,0xbb2a0905ef7254120eda,0x2a4a8241bed85504827e,0xda92a0907ea5254120fd,0xd6e4a8241fa1c950483b,0xfdb9aa0906fb6354120f,0xef6a8a8241de55150482,0x2fcbaca0906fb6454120,0x9faed18a417b5cb5048,0x82eeb98a2905f9701452,0x209feeca8a413f5d8514,0x4827ebb4a29077751945,0x5209faeda8a417e5c351,0x34827fbb2a6904fd75d8,0x4d20bdae5a9a417e5c35,0x634827eb8ec6904fd76d,0x59520df6e0b2a413f5d7,0xd654827fb8aca904ff70],#[0x1542209fae3b2a413fdc,0x4950883bca92a1106f96,0x7354220df2c6a8441ded,0xd5150883bcaa2a1105fb,0xb7654220df2c8a8441de,0xf5d9518837ab0aa3106f,0xf970d46209feeca8c413,0x7edc1528827ebb6a3105,0x5f970d4a20cfacaa9441,0x17bdc9538833eb2ea510,0x4fd7654e20dbac6a9c4,0x417e5c3538827fbb2a71,0x106bd64552209faeda9c,0x4413f5d9548833eb2aa9,0x9105f970d52209feecaa,0x2c413f5db548833eb2ea,0xcb104ff73596209fee2b,0xb08a1bd5c9611427fba2,0x2a2a86ed7158850deae6,0x328aa17e5c251542fdb8,0xa2c2a86f56118550deec,0xc330aa16fdd161542de3,0x394c2a85ed7298550dee,0xae7b0aa13f5cb61542f7,0xfaa6c2a867d54d85509f,0xf6e0a92a13f5d3615433,0xbdb82a4a87787054950b,0xddec5292a17e5c252543,0x2beba6a4a857d7594950,0xbece2312a17d5c46254,0x42eeb98c4a86ed621895,0x50b7ae8312a1779cc625],#[0x54377b14c4a85be74189,0x9509fae7b12a13f5c762,0x1d427fb92c3a84fd74d8,0x8b509fee8b0ea13fdcd6,0x62d427fb9ac5a84ff715,0x54810dfacaa90213fdd1,0x9540437eb2aa8086fd76,0x459410dfae4b2821bf5d,0x4520443fca8240886fd7,0x6548110fdaa490221fd5,0x54320442febaa40886fd,0x551c8110ff6a190221fe,0xf59720443f6a9640887f,0xf954c8110bfaeb90221b,0xfe59720443fdaa640887,0x7f9504c110ff4cb90221,0x1fd54530443fda826088,0x87f9514c110dfaca9822,0x21fe5c530443fda8a608,0x887f9524c110ff284982,0x221fe58930443fda9260,0x887fa654c110ff2ca98,0x8221fed4a30443fca946,0x60887fb538c110ff2a71,0x98221fd54730443fca86,0xe60886fd65cc110fbaa7,0x4a0221fe4c940442feba,0x9a80887fb5250110ff2a,0xa520221fed4d40443fca,0xa9c80887fb5290110ff2,0xaa2a8221fed4e40443fc,0xfa92a08877d5254110fe],#[0xfee4a8221bf58950443b,0xffb9aa0886fd6354110b,0xff2e2a8221bf59550442,0x3fc192a0887fb7154110,0xff464a8221fe4c95044,0x43fca12a0887fb325411,0x10ff2a4a8221fe909504,0x443fcb12a0887fa52541,0x110ff0e4a8221fe98950,0x443fd392a0887f97254,0x4110ff286a8221fedc95,0x50443fca9aa0887fa435,0x54110ff2c6a8221fe94d,0xd50443fc39aa0887fa63,0x354110ff4e6a8221fe5c,0xd150443fcaa2a0887fb7,0x5294110ff6e8a8221fe5,0x54b50443fca9ca0887f9,0xd72d4110dfac5a8221df,0xf5cf504437eb1ea0885f,0xff650c910dfaca192217,0x7f5d832442feba864886,0x6fd644c910fdaa499221,0x17f5d1324437fb226488,0x86ff654c910dfaca9922,0x217f5d932442febaa648,0x886fd658c910fdaa5192,0x2217f5d6324437fb2c64,0x4886fd6550910bfaed19,0x1221bf59642443f6a948,0xa4885fd7614910bfaeb2,0xa9221fedc152443fc382],#[0xaa4887f57154910bfee0,0x4a92217fdc552443fb38,0x12a4887ee6254910fdac,0xa6a9221df54d524437fb,0xb1aa4886fd6354910efe,0xac8a92217fdcd524437f,0xfba2a4886ff6454910df,0xfecaa9221bf59552442f,0xfebb2a4886fd7654910d,0xbfeeca9221bf9d952442,0x37eb2ca4887ed6294910,0xbfaeb29221bfd965244,0x42feb86a4885fd769491,0x10dfec5a92217f5c7524,0x4437fb1ea4886fd63d49,0x910dfac9a92217f5cf52,0x2442feba6a4886ff64d4,0x8910dfac6b12217f5db5,0x624437eb2ac4885ff735,0x58910bfeeab1221bf995,0x5624437fb9ac4886fd73,0x558910dfaeab1221bf1d,0x96624437fbaac4886fe7,0x7055110bfaeb31221bf5,0x59554442ffb92a8887f9,0xd72d5110dfaecaa221bf,0xfdc965443fdb82ca885f,0xff7059510f7ee8b2a217,0xbf5c9654437e392ca886,0x6ff7259510dfce4b2a21,0x1bfdd1654437eba2ca88,0x87f95350210bfae532a2],#[0x21fe4c550843fda9a810,0x87f97154210ff2a2a84,0x421fe5c950843fca92a1,0x1087f97354210ff2a6a8,0x8c21fe5d150843fcaa2a,0x63087dd534c610feaa29,0xa8c217f5d5318437eb2a,0xaa3085ff7254610dfac4,0x6a8c21dfd4d51843bea9,0x2aa3085ff7354610dfac,0xe5a8c21bf58b518437eb,0xb1ea30877d53d4610bfa,0xea4b0c217f5cf518437e,0xfb8aa5087fb7054a10df,0xfaeca9421bf59552842f,0xfcb82a7085fd71d4a10d,0xdfac8a9c217fdc553843,0x37eb2aa7085ff7454e10,0xbfae3a9c21bf5d95384,0x42feba6a7086fd64d4e1,0x10dfea8b1c21bf551638,0x842ffb9aa9087f970552,0x210dfaecaa421bf59554,0x58437eb8acb085fd73d5,0x9610dfae6b2c21bf5c96,0x510837eb2aa2106fd745,0x54c20fdee4a9841bf5d9,0x553082ffba2a6106fd64,0x4d4c20dfaeca9841bf59,0xc565082feba6a6106fd6,0x7154120dfae6b2841bf5,0x59550483f6a92a0905ff],#[0xa3154120ff262a8241bf,0xe90550483fca0aa0907f,0xfa5154120ff2a2a8241f,0xfe98550483fcb0aa0907,0x7f97154120ff0e2a8241,0x1fedc550483fd38aa090,0x7fb7254120ff2e4a824,0x41fe5cd50483fca9aa09,0x907f95454120ff6e6a82,0x241fedd150483fcba2a0,0x2905fd71d4120ff2a328,0x8a41fd546314837eb2a6,0xa2905fd758c520dfacb1,0xa8a417fdc151482febb0,0xaa2907f66154520feac2,0x6a8a41df54d514837fb0,0x9aa2906ff6354520efea,0xcaa8a41bf59551482ffb,0xbb2a2906fd7654520dfe,0xeeca8a41bf9d951482fe,0xeb2ca2907f56194520bf,0xfaeb28a41bfd96514837,0xfeb86a2905fd7694520b,0xefaa7a8a41bfd8751482,0x2feb9ea2906ff63d4520,0xdfacab0a417f5db5148,0x82ffbaac2906fe655852,0x20bfaeb30a41bf596614,0x482ffb8aa6907f97054d,0xd20dfacaa9a417fdd153,0x3482feb8ea6906fd7654,0x9520ff6e0b2a417f5d35],#[0x654837fb82ca905ff715,0x59520dfae2b2a41bf1c5,0xd654837fb8aca906fe71,0x199520dfee6b2a41bf5c,0xc550883fca8aa1105fd7,0x7254220ff2a4a8441fe5,0x5cd50883fca9aa1107f9,0x97454220ff2a8a8441fe,0xf54d51882ffb92a3107f,0xfd6354620efea6a8c41d,0xbf59551882ffb9aa3106,0x6fd62d4620dfaeca8c41,0x1df54f51882feb96a310,0x5fd73d4620dfac7a8c4,0x41bfd49618837ea92c31,0x106ff5358620dfaa6b0c,0x441bf59552882ffb8aa5,0x7107f97054e20bfae3a9,0x9c41fbdc953882ffb8aa,0xa7105ff7454e20dfac8a,0xa9c41bf5d9538837eb2a,0x6a7106fd64d4e20bfae3,0x8b1c41bf55163882feba,0x2aa9105ff7355220dfea,0xe7aa441bf5d9548837eb,0xb92cb106fd7159620bfa,0xae8b2c41bf5cd658837e,0xea92a2a85ff7054550df,0xfee4a8aa1bfd8951543b,0x7fb22a2a877d5454550b,0xdfec528aa1df54a51543,0x37fb1ca2a85fd7294550],#[0xefaa430aa17f5ce5154,0x42feb90c2a86fd621855,0x50bfae630aa1bf58c615,0x543bea92c2a87fb70585,0x550df8c4b0aa1dfd4961,0x15437f312c2a86fd6258,0x8550bfee4b0aa1bfd896,0x615437f31ac2a86fd635,0x58550bfee6b0aa1bfd8d,0x161543bfaa2c2a877d54,0x458550dfec8b0aa1bf59,0xd161543dfba2c2a87bc7,0x5298550efaa530aa17fd,0xd8a615437eb14c2a877f,0xf6398550bfae530aa1bf,0xf54b61542feb9cc2a86f,0xfe62d8550dfac5b0aa1d,0x7f5cf61542feb96c2a86,0x6fd64d8550efaa9b0aa1,0x1bf54b61542feba6c2a8,0x86fd72d8550dfca5b0aa,0xa1bf5cf615437f396c2a,0xa86fd54d8550dfce7b0a,0x2a17fdc1525437eba6c2,0x4a877d7054950bfee6a9,0x92a1df5cd52543bfb82a,0xa4a877c7654950efee6a,0xa92a1df58b52542feb8c,0x2c4a85fd7118950efac9,0x6b12a17fdc562543fdb8,0x22c4a86fd6458950bfee,0xe3312a17fdd1625437fb],#[0xb9ec4a85fd71d8950bfa,0xae3b12a17f5d362542fe,0xeb9ec4a86fe71d8950df,0xfae0b0ea1bf5d3625437,0x7f392c3a86fd7258750d,0xdfce6b0ea1bf5cd61d43,0x37eb82c5a86fd7458750,0xdfce2b16a1bf5c562d4,0x37eba2c5a86fd7358b5,0xdc0160021002c002c00,0x13c022c03c006500940,0xf101c4034c06000ad,0x52c09e01290234042c08,0x324061c0bc016502b40,0xe01e903b4071c0dc01a5,0x92c11e02290434081c0f,0x5340a1c13e026904bc0,0xa02e105a40b0c15a02a9,0xcfc198032506340c1c17,0x7140dec1b4035d06a40,0x603f107c40f4c1de03a1,0x19c22a04410864107c20,0x964128c24c048908f41,0x804fd09d4137c26804c1,0x5bc2ae05490a6c148c28,0xb9416dc2d205910b041,0xe06290c2c180c2f805dd,0xa2c33e066d0cc4193c31,0xdec1b6c36206b10d3c1,0xe07510e841ccc3900709,0xe9c3ce07890eec1d9c3a,0x100c1fec3f407d50f741],#[0x40855109c20fc4120811,0x2cc4540899111421dc43,0x120c23cc47208d511842,0x20955128c24dc4940915,0x6dc4d40999130c25dc4b,0x140427cc4f409d9138c2,0x40a55148428cc5120a11,0xaec5560a9d151c29ec53,0x162c2c0c57a0ae1159c2,0x20b7116c42d3c59e0b29,0xf6c5e60bbd17542e5c5c,0x1864307c6080c0117dc2,0xe0c8918f431ac62c0c45,0x39c66c0cc9197432ac64,0x1a7c34ac68c0d0919f43,0xd8d1b0435bc6ae0d4d,0x7fc6f60dd91b8c36cc6d,0x1cac391c71c0e251c243,0xc0ea91d343a2c73c0e65,0xc1c77c0ee91db43b1c75,0x1ed43d5c7a20f2d1e3c3,0xc0fa91f343e4c7c20f79,0x2c7fe0fe91fac3f1c7d,0x20ac411c81c102920344,0x10b12144423c8401065,0x45c88210f921d4436c86,0x22ec458c8a8114122644,0x811c12364467c8ca1185,0x89c90c120523e4477c8e,0x24f449ac92e124924744,0xa12c1256c4a8c9481281,0xc9c98c130525e44b8c96],#[0x27044dbc9ae1349266c4,0xc13cd277c4ebc9d01391,0x7ca06140127ec4f8c9e,0x28ec51aca301449285c5,0x14d1298452cca4e1489,0x4eca96151d2a1453dca7,0x2b24560caba15612a9c5,0x615f92bcc574cae015ad,0x97cb2a16452c64587cb0,0x2d345a3cb4216792cdc5,0x816e52dac5b2cb5c16a9,0xcccb9217152e0c5bdcb7,0x2edc5d8cbac174d2e845,0x417b12f4c5e6cbc61779,0x4cc0417f92fcc5f5cbe,0x30bc614cc22183130446,0x8189d3124621cc3c186d,0x3ccc7418d9319462ecc5,0x325c648cc8a190931fc6,0x4197d32d4656cca6193d,0x76cce419b5334c664ccc,0x3464687cd0819fd33dc6,0x61a8134e4698cd281a41,0xb3cd621ab135446a5cd4,0x36346c2cd801af535c46,0x41b59369c6cfcd981b25,0xedcdd41b9137046dccdb,0x37f46facdf01bd537946,0xa1c2d3844706ce081c05,0x1cce341c5d38a4711ce1,0x3964728ce4c1c8938fc7,0x61cfd39e4737ce681cc1],#[0x4fce9a1d2d3a44744ce8,0x3b1475eceb61d613aa47,0x81dcd3b8476cced21d99,0x86cf081e013be4777cee,0x3cbc793cf201e313c4c7,0x61ea53d2c7a2cf3e1e6d,0xbacf701ed13d8c7adcf5,0x3e647c7cf8c1f093dec7,0xa1f6d3ec47d5cfa61f41,0xebcfd21f953f147e0cfb,0x3fcc7f7cfe81fc53f747,0x4201d4024801d0001ff5,0x1ad02e204d408c80dd01,0x4144825d048208540f48,0x820e141a4831d05c20ad,0x4cd096211d421c83fd07,0x42ec859d0ae214d42848,0x221b9435c867d0c82185,0x81d0fc21e943bc873d0e,0x44a4890d11a2225442c8,0x2295451489dd1362261,0xb8d16822c545748aad15,0x46648c8d18a230545e48,0x237546cc8d6d1a6233d,0xebd1d2239d472c8e2d1c,0x47ec8fad1ec23cd47848,0xa242d4844905d20423fd,0x1cd234246148ac910d21,0x4944925d246248148f49,0x624e549ac931d26024ad,0x4cd29225154a1493ed27,0x4acc955d2a425454a849],#[0x625a54b2c962d2c02575,0x79d2ee25d14b8c96ed2d,0x4c44985d30626014bec9,0xc26514c8c98ed31a262d,0xa2d34226754cdc998d32,0x4d6c9abd35226994d249,0x426fd4ddc9b6d36626c1,0xcfd39827294e349c3d38,0x4f0c9ded3b6275d4e9c9,0xc27c94f749ead3ce278d,0x8d40a28054fec9f9d3e,0x50dca16d4282841506ca,0xc28a9513ca24d4422879,0x3ed47628dd51a4a30d45,0x5284a4cd49229195214a,0xe298d52fca5ad4b22955,0x76d4ea29c1536ca6ad4c,0x543ca84d50229f953d4a,0x62a5d549ca90d51c2a29,0xa8d54e2a8d5504a9dd53,0x55c4ab5d5682ab95564a,0x42b19561cac0d57c2aed,0xd5d5a82b495674acbd59,0x573cae3d5c22b7556cca,0x2bd55794af0d5dc2bad,0x7d6082c0557ecafad5f,0x58c4b15d6242c39585cb,0xa2ca95934b22d63e2c71,0x3bd66e2cd1598cb2ed65,0x5a64b49d68e2d0d59fcb,0xa2d6d5ac4b55d6a62d3d,0x6ed6d62da15b24b60d6b],#[0x1084448212110848442b,0x6131512101296182121,0x513411010080094144c4,0x1541131010544d044040,0x40413254110104d04403,0x4504c30514130c944d04,0x14130c504c21514130c5,0x3138110151094504c325,0x484421611120c4c5054,0x12082040483080512101,0x86112e1058041844411,0x4380862e111200184438,0x4048206c411101200184,0x610244448309a2141210,0x111010244844316a2090,0x21644030610404820644,0x44840316a22312102448,0x22120c540c4831210084,0x486c51410102848403a3,0x8214101312105a898c48,0x12106488483161208644,0x4841512084048216a263,0xc084852315120c542488,0x5010063a206251858540,0x436315120d8c02889448,0x4250522170610198c185,0x83080605071018544094,0x544840a0906051054884,0x49448363228006118c00,0xa5120c144821525120c6,0x4030512100c548848315,0x2488544841210081448],#[0x1314208c4c4162325121,0x3105c208c4c4c5082313,0x101014208c4c4c125231,0x513101020404c3110504,0x81210104314b8484080,0x113251010201448404c5,0xc113251010204c944040,0x4c11325101304948c4c4,0xc222c4011010204c9440,0x10204c4030403170c100,0x51020144c404c1132510,0x188e8800589451501102,0x41410404161503020425,0x4e184040804030706144,0x2080c084830510120c5c,0x86440302120c94482051,0x1a94215222512100c084,0x4940c084861615251211,0xc084841305031210585,0x212161018582a5860994,0x120c585418100c086030,0x483a5030212104810f0e,0xc2040315081310100c08,0x13120c4c4821913120c4,0x31315100c5c544c40415,0x44030cc115101054404c,0x48544c31915121310045,0x6150c88544831215130c,0x2216120e944828404001,0x483a512110c269688484,0x6884a9442212150c5854,0x1130c54482a512110c2],#[0x3a581131010144c40310,0x44c4041513100e944c44,0x4c405440110171310540,0xe944c4438113a5101004,0x811010944c4031325100,0x118101054100440405a4,0xa481a510100454403040,0x40a65121010100454404,0x3091365121025944c48,0x41944656441101194484,0x60c48465138312119104,0x10544c4830513120c4d9,0x50c0c644c48415031312,0x131512104c9448313121,0x401101510044c4054403,0x430512110c0c4c544840,0x48443a54243121294484,0x10e94484431512110c54,0x43a512129448443a5121,0x4441512110c544844342,0x84436480651111959200,0x9602085046512110d944,0x1110462428082651411,0x40111032950044405a44,0x4401110569100444a544,0x40a51110110060444150,0x440a51110310294444a4,0x4430415110e90544434,0x1944446564801111943,0x10c10544431512110d92,0x64801110544844315121,0x4032513100d905444315],#[0x4c31715011310144c54,0x404c4130200102514544,0x544c315102513100014,0xc3100440544c30715080,0x54404c31525130c64944,0x105c40944c41510130c,0x25110c48944430805121,0x4430403160c944844312,0x808549430512110c4894,0x44c4031715040301251,0xc54944030401101810,0xc5c5494100440617251,0x4171308044c403051113,0x15070403011804405c4c,0x4840113100c100440317,0x44031715131010260854,0x1310544020615100c4c5,0x215130c48544c3191512,0x84c205a31210305c5431,0x4830302161210540c084,0xc4c40303021512100854,0xc4c5440317151310105,0x40405a1100e241131510,0x44020401181010541004,0xc144c48304011510105,0x91310540c4c484151312,0x1325120c48544c303121,0x403021215100c4c54484,0x3031315121010044054,0x14484031285100e14484,0x5120b08544831540160e,0x44820fc5121310584821],#[0x100c28231448415120b1,0x5145c541c100c046c512,0x15120854482180402091,0x515c4401710540c08484,0xc30540170c5c1454404c,0x144c4051315100c54404,0x544c419150513105c54,0x105d8c4c3c510120c204,0x310208c544c408101513,0x15130f14484030810151,0x110105854180c10086a3,0x1610540c044c415040,0x21612101008005840403,0x1101710100c005c4030,0x20240150c0c044c5c404,0x708543020440150c541c,0x81c18306070854302150,0x85912000840722060e8,0x18122060894881831701,0x60d12040830280060c,0x8281412e0e0418883178,0x906082418206220818b,0x24183164480031024182,0xe4e11142418209060858,0x2206100c881840314102,0x1821623120c1c8c20184,0x6101e041832281060c8c,0x2512088e041831881230,0x94480c3030608948c483,0x281410c1204402180608,0x185030c81410c184c22,0x4109081c1822241000c3],#[0x9081a00305800824182,0x34215060c20160030680,0x5101840580060c2a0014,0x81121015042151208585,0x5810622101a044032522,0x2581062e10188a058c42,0x88317062225109488483,0x89448307250806101894,0xc5e141d0442215120c8,0x28106088800543852241,0x61018958c31806098c48,0x85256310944820a09250,0x54285120860261504406,0x51208644821925120d04,0x81820918060c5c188831,0x50a0c5c1828005080d0,0x54403120214602418380,0xc2080717061094084832,0x24060c482c2111008201,0x42c182440b09101820b,0x100e0408422044440206,0x3820807085c182020609,0x722060c4808217220a04,0x4008834106220c201c21,0x61040205c31740010d0,0x10807060c5c002170840,0x21104444020622050c18,0xc401832340170612045c,0x17060c18905c31217085,0x110c3060209101808344,0x20300190421724230c19,0x41808325440602101c18],#[0x11508201c21722060c9,0x4144030522060c00582,0x5120c60401830510060e,0x5431906084c1a943130,0x1225220c204021004589,0x8444020807250c14882,0x210050c2014484040810,0x89438308050706101411,0x82190608644821725084,0x821206105c1831204944,0xe0854482a524860c548,0x5409043120e084808241,0x30117220858544831204,0x18305410800282090c08,0x5800c1c11722250c3058,0x28019150c54241c3181,0x2150a08281450a08543,0x8108461400307160a0c0,0x5838116090c150e04343,0xc16041c31640250d0c00,0x28109a50c6011100170,0x170c890020705060c600,0x58315070809005431100,0x808600021815100c4400,0x45420340150c600020c1,0xc24143038300160c2,0x30c65090c64302438319,0x1005431943000c645430,0xc15061060002150c081,0xc54302150908541c216,0x30402c0085418240a115,0x28c5440014180c600824],#[0xc24329431509420c090,0x30215090c54182140019,0x85c541c32580081e0214,0x44c10782081e08207820,0x4208062507101c942160,0x8581a144c40785081c9,0x550831507085418542,0x944c3150460402181008,0x604544c2190c85421064,0x20301080410a041c5821,0x7061058082080608581c,0x48430721050c1c125080,0x43070c1c8c58381050e0,0x110c30725010c1c04216,0x1c201830001624230c1d,0x716081c940430725010c,0x484141c3021508201820,0xc54218070844141c3430,0x806250c148422521085,0x7086040216250894042,0x716084011004601c218,0x150708148420704641c2,0x101040411310010c041,0x1821604845821710084,0x428010545c1c30225083,0x30119250855082431815,0x24381050e04843160008,0xc05005431643000c5818,0x170818141c31544060,0xc08600030605090d0c1,0x809060c1508183174206,0x9438521000c24141831],#[0x1060544032100160c5d0,0xc82180c0b00218024100,0x44020382401510600020,0x190824143030016085,0xc640020c05090c64242,0x30218000c54302044015,0x5082431715070c543018,0x22800c5605003150c085,0x11621070c20890054440,0xd008a0031524400d1048,0x40150818201c32240150,0xe141052280401028242,0x32315082216003012215,0x20c584c2130608585418,0x44c3210e08844c2450e1,0xf088c8421606220c205,0xc4811621230c2900212,0xd4524401514481161512,0x2208584822486084810,0x20c88542220108548824,0x6005430a230840106082,0xc5431722150e00108041,0x120c360020515120c608,0x54280150822005431915,0x4821215080c542150408,0x71008560900315120854,0x2c20517400c545d0031,0x809005c5431705100d0,0x845431913085c541c306,0x85c888431715070c20,0x8085c4c20e15084c1171,0x1815100c589018544210],#[0x885420115130c64544c3,0x21516120c544c2151008,0x31604605821216085c58,0x5c5831517070c645848,0x17130c605c4034017084,0x19]]
set_option maxRecDepth 16000 in
def g238H7 := limbs80 #[#[0x21000c00184810a0c000,0x201801c2418402002030,0x1811414282020438312,0x210123c1810024003002,0xc0000000002830c00,0x2e00200001018020102,0x16000000008a02060c50,0x63d28a021408d0c0401a,0x64284000109c02281130,0x585041408000200101a,0x800044189048820c020,0x88065c00002011821434,0x614001863a201b410000,0xcb0001221c2001c0410,0xa010041014200020c780,0x34211202c08200000000,0x8d80160400000c838202,0x481002cf043610080001,0x40a2828608440810600,0x1164c600100c19136041,0x4000000c0009d000c41,0x41428b3414386d200400,0x83852c04400000c8a30,0x90880a48e810c1c28026,0x10002006863e0c099066,0x8e1640186141418d0c10,0xe040c18e0e1828d24041,0x8407003c3001e8020,0x808481108c1a44418407,0x8428184300010b820,0xcd1a025a902067c7800a,0x483001c1070a00880001],#[0x200880011e3c3040014,0x1046400280384022f0c6,0x18383b812081d2164cc1,0x240003089d080242492e,0x28300061028008186020,0x46822a09416044cf8700,0x80408240a91a005826e0,0x800805c84001112f0430,0x8041c3010674e0314164,0x362838d080058a48d410,0x861668000029906e80d6,0x4400001f03a7c4c6682e,0x16cd60e962439084e0c1,0x36c60f760dc2e2,0x4a32500001801db01f90,0x53a80c00001a0a440000,0x4a8f2b07652030acc4,0x19db03fa700e60000000,0x41416810fa07aa208f00,0xf421ef087b0000000003,0x2f51a98000000000840d,0xbc40000481e60000120a,0xdca48d4e003600000c0,0xe4957c87be8071a07348,0x4000014599491ccf060f,0xada0b100000381f24064,0x580a23dd416f00000c05,0x301e9300f600,0x906c6e002c8070200790,0x9f01b121024421ca10e0,0xc8f0597a0688011c7810,0x1bc000002008c00006a0],#[0x3dfd03f000000c0ca09,0x383b7d1129e8c7400005,0xc790b5007e0862150014,0x5b59891405a8a4a9240a,0x1e9800005084b209e748,0x11d430117609eb8,0x40000780bdc17c600000,0x20cc0d00bc951ebc06d,0xb6c00000120d00000000,0x80,0x3c2137913f000000,0x4000010051239af18286,0xe5e0e5b94cc00000222a,0x51dc0f089030698a1d01,0x669e039761157829632,0x3018e00002d5e94131de,0xbd02ace007141a67a8ed,0x732016860e4008c08809,0x4600845681040000701,0xae3064ae0857418630,0x1e004bb00caec026d,0xef189b3532800f880000,0x3a000007044800001083,0x453fc01000000a21cf10,0x80b67823500000000008,0x2020beb08b624d780981,0x850174c011ce00a20000,0x979811b000000000120d,0xc8c80578000000000e4,0xa09ab00916008743147a,0xaa8cda00f6503fd7440c,0x1600000d104f21f02000],#[0x76c4449a00c080000412,0x81c660d8800002808d17,0x60883c08398150321673,0xa65580000110604c93a,0xd7a01c8c008400001896,0x102,0x68d023640ef3803180,0x700b500000c01aec17f8,0x312a9842d4000000000,0xf2f08fa0000000000000,0x3c0,0x24fe8000099395a24280,0x700a4182b4493a742226,0xcc0000010735434f402a,0x1ba40a3a911d6337e20f,0x9fb00499843670722a2,0x822080085803f8f628ae,0x20000301c9088be00001,0x600000886cf08e6e20f,0x980000000003808f805,0x3002052,0x100a388c4f602770,0x924ee88ca00000,0x15f223600002808f0000,0x3647120840a674071303,0x834f92247a08f7883f00,0x2018ec0867c8b2809a7e,0xe3007af400e000000000,0xa940032f776000001102,0xf5a187be012e0000200,0xc9e91043e4464ea43294,0xc81be99359b00638111c],#[0x2823470098a0cd,0xdd248808000000000000,0x225c8d0f028ae053bc0,0x3c2226815bc01ee6,0xc00000408f80000b065c,0x206b84017783e0430f,0x858000038190b0172000,0x1a049801497890680,0xa052ea017e444b000000,0x14726a00001806780000,0x96d230c0000195a0d02e,0x1365259540627c1dd718,0x23a0000000002817aa9,0x5316100001a066384597,0xb6231a06ce403a,0x9800001055f60f0c000,0x10400000b01720000289,0x416ce021c32244000024,0x40000410d6c030600532,0x2c12700000502af2088,0x13700ffe0067606ca000,0x624c0000000000000044,0x404b2a375000010,0xf240efc10980000b00d8,0x8400000000000000f003,0x368a0b15412680000c41,0x40a80000000000000040,0xd67280000000004a0404,0x924a100f600000182f3,0x1f30005408a6c04c8000,0xc12a5680fd8083e2a,0x300e200],#[0x80000804e80000180e48,0x188a800000e249a4c43,0x477124ed658000000000,0x7019b7044e8c5ab88,0x49490000120bd80,0xa400779097d60ebc0c9c,0x240160c927a580b3c439,0xd784059e0121100fe062,0x4092c0899312c3e8,0x2902980000404b40,0xe0000200238000000000,0x1e00001c128000001465,0x19700c6000001397e305,0x727e40c9000003818b52,0xb01022058d4462e81fdf,0xf393ad205090c4952979,0x174008a24a97408d4188,0x10423200ce591,0xe069c20d68901800,0x210e4c085600000147d8,0xce03a900000000000000,0x2f199f4111160000201e,0x282585073fe019101,0x2060000000000000000,0xc4465e82199114c00003,0xd400004007c42306a62a,0x4ca80eaa21e142115a10,0xab84953d49cd621cfce,0x3902400132000016,0xa0b4ec45880000a0362,0x6340fac50f5e029cc334,0x4548038c9965483abf08],#[0x5e8c02f88139601e940,0x900b4a81265021702bf6,0xfe110a2022a00b5e10ce,0xb1001b4604ba908ce321,0x35b405f52457a0088e03,0x11276140a8d0,0x210936809e20a910c6b0,0x328240e088ba06cb898e,0x14f02d09065fa04c1807,0x17b98270e0711800e580,0x182880000b033f407aa4,0x1660000000003,0x1cf00000803760000,0x64a2847368000,0x30827a8876a114400,0x4825c000000,0x40101891a028108106ba,0x3d887a381e789231d01f,0xd255fcc3880000701,0xa0f276c00003038900,0x636404b1c88e000008,0x4d0773080d240b8cc9d0,0x7d603f28050c00000912,0x242e0431601059106d01,0x82dd000000000100c880,0xb82a9000000000000007,0x5060800000902b,0xe299a250000000000000,0x4c5821e3000000000280,0xc12cd905110120e0e740,0x421bf836d4035800003,0xb8000000000000000000],#[0xd100000000009063fe09,0x2fe0c88c092c93071620,0x20bf8c87c80000207b86,0x9644c8005500000430f8,0xb3e4215002ad022bb43d,0x4a5843898102c1286e02,0x6d5e4972c081f88c840,0x70446e0920a49e282625,0xe2279d8ec3dc1753040d,0x3b0156c0438d195703f,0x3160000060e4c4041b04,0x243408f207ba40fb10,0x180f48483a0000241723,0x600000d078000002c080,0x600d42cf4a80e,0x9cf3a8f4f31b00000000,0xc1fbe81d1b11d10aa000,0x401e5d49386664000002,0x86c13300000830dd821e,0xf84009ab811631156002,0xca20207000002052640,0x880980000510bde10206,0x1c0ceb80ae3818fe23f9,0x60ec364a3ec2480000,0x43f60dcc0c4ab041a000,0x4288059c0000301d920,0xe4027810854415689bfc,0x600e108794000000000,0x3b00000a026800000000,0xce206218101c0000204,0x2e7000002e5ff808bc0,0x8000062172000034833c],#[0xef00db0000040f92c0af,0xfa00000c0088c43a3c0e,0xc4d00000f0190e2f8bc5,0xc1368118ab0224000038,0x240aa59879e0576c265a,0x200043502c80000182a1,0x278000000000204d840f,0xe334c4680000801e6c4,0xc8ddbd026981db000004,0xec660000005926200000,0xc860c4c0000382337026,0x1fe0000280ca90265c02,0x202b808fbc8ed2890f32,0xa3772000010060800003,0x106f512522c06e8127d,0xbe428b401c800003829,0x47c000e610678093c22,0x806ff8082801f8e9,0x3800d0224b406f7cc4a0,0x5a05dc5454000000000,0x3030800000000,0x111b4804d100fe400,0x7eda05500000000000,0xc00006019ee06674422e,0x47407f490fd0000046d8,0x5100144800009071fa26,0x472dc443c20580000192,0x92748401e8000000001a,0x600002d528e90f2606ac,0x1200000000071055c617,0x486000001198f0048300,0x6aa005240000410dfb0],#[0x80696e23ee00d38a1399,0x800000c032fc05818376,0x381c04000,0x374001a1c80180000000,0xc0445e0460000022,0x68040572662497681e38,0x8102cd203e2c41c80000,0x19265f3553e0699c44,0xc1512aa2053ee44d400,0x59282d8f0351024320,0x800000000030547a620e,0x76947bb027de12048053,0x3907500001468,0x438c8c5450999802d400,0x3e581d6d8000a20d14,0xb131c,0x182205818e584110000,0x0,0x43de0000000000000000,0x13bb47,0x1624e5911fbbad9,0x802720000000000000,0x12a021e30077dc93f000,0x3bd600faa8863c17920,0x845ab08d4800bfa,0x280000608496016c0000,0x582ad260d0a10bc48d,0x96468267a93ae0000000,0xc8c2282d2c0886081100,0x60432000014039c,0x8bc939c126a005798227,0x2dd822460369d20c6405],#[0x37081b861095a020560,0x20e6f809df814f5483e0,0xfa0daec20e0000031211,0x61e05fac128e1084710d,0x1abcc139c1c258145005,0x467080f248021e927703,0x81744,0x1a083e8d53c18a6,0x9a0000020808c5417127,0x56e927ae68904198782,0x809840509a0379902f12,0x6033fc31c5a267400167,0x143c8c809e4074,0x881b9b042449e0b25cc4,0x8a000006059fa08b208,0x2a232c02dcc0a218,0x3816d208bfe24ed22a70,0x180000791a8e07700000,0x8490602f0351f8aaf,0x3f04118f10f80000000,0x60b45c8be8000000000a,0x6127fb01261bb6a60390,0xcc50650020b00000405d,0xa233610b690011d76,0x7cd2621bc5500000000,0x107954096c0000000007,0xd0000080fb749a388101,0x590000000000c2053921,0x8f48113140344c1bc703,0x4309033200001400a70,0x8263b0826a0eec00007,0xe5814d0400800001c849],#[0x5430178805c4a00d3111,0x5200000001c044d80,0x690f4b0096000000,0x800002a4189083ca06b4,0x5e088f7a420c03e74203,0x70680768000000000c0f,0x42eec83de903c0000020,0x3cc6b800003017e8,0x1047dd50ad5280b90252,0x5148d13c196800000000,0x2680000104c980000d08,0x6a06003f40af0000037,0x84443644abc89ca003e3,0x6a364204000000000,0x86200fc00003c1068000,0x3057a00001c955e83,0x5c3076800001c51280,0x1eaa13c1f66,0x28842000000000020177,0xc9800000000000001518,0x8ea80000802518241480,0x5cbe890b410422e02528,0x684cf6805d106a6203a8,0x1400334089bf0461c0fd,0x211abb025f742b900f,0xad4400a800000000000,0x8016380bd98212560d5c,0x2406b,0x7208698000039bac0000,0x2db2082c000000000003,0xdc0000100f8590ad20,0xa20e000001409f883a7e],#[0x2e009c000034069103cc,0x60620f000003401e6485,0x1880000020f6f483fd12,0x1119d035e000019cde99,0x69088000000000189199,0x60000021686000000000,0x581ca5056e00002404,0x11f80000910fe0000000,0x180ce04,0x14850b42490000000000,0x380195211e0000,0x200dc5039801202000,0x2c81d000001070600,0x263740000610838928c0,0x1682b000003823900001,0x70401e00000490110000,0x4c9a085e102500000708,0x10f42073c00000000090,0x12484a424081a4800004,0x401ffc107c0000282ce,0x4035740c34c1510000,0x90654000000000000,0x904e0000000000000000,0x2153400001c11de,0xd281fb503a400002c84c,0x8ed837ca04aa0091d484,0x6c229d044c0000380,0x8413f08f1911a4223300,0xb937b012400000,0x680cd2120e0000,0x2c0030000052218000,0xbece4a090b3fe649a00],#[0x6c0dc0000000001350c4,0x326ed140cb3895e243da,0x482078ccc53a297bf050,0x3ae68d6d400c488c0a07,0x24f830949c1e320305a0,0xb2018405bcc0b2f09a53,0x903da00000000002a19,0x8d731b740fa381ea0000,0x2570000128192c180d90,0x34600000a0555883e08,0xa83d6740c22203001ca5,0x6d237900001e00430194,0x10a813de408cea3b2043,0x9576824535452a8543a6,0x404ac827c6550440f3a0,0x10040710b0d24f6a8cd4,0x4030d840b321e06033,0x6c54bd40150e080a000,0x620b8150b203d0279f60,0x23f4c9a531216c51d78,0x1a263601a50000000001,0x412461cc0e3b826f0000,0x1e260c2a81d1282a6346,0x5db40833c20aa831d30,0x705660000204c17b266b,0x148f35c14c00000,0x19052f84031381c6c01c,0x24100001a068fc9a2924,0x40c3c000020,0x5a354506bdd216e80de0,0xc532194087ec0bb0e4fc,0x200c3000da00000407],#[0x1390895f50200000000,0xc1c2e8190c06b96093e8,0x481d7a81d4d20a78abca,0x4d00bbc000a6483600d3,0x3b088357017a031a8e22,0x10aa40e7703667049640,0xe034cd0eff03fc000006,0x52498cc47f1a037b06f6,0x400000000001b3d4059,0xe098400002092ea06,0x46e0c285800004836700,0xf212800efc00002021ab,0xf000a588e72d1eb38954,0x40a216ee231c9022e088,0x2e500000000000000483,0x560000000003959db8,0x307a2803518086f,0x37187a00000000000000,0x4082fc0000040878008,0x6fe831e6213a2629384,0x7827500001802c50,0x1c0422819d6313200000,0xcb405200000107e80000,0x2194037a01e75434680c,0xdd400000000000000e2,0xee6a401d4000009060d2,0x40032b003d80000702f3,0x7582402444f800008002,0x14dc634c0c42618e1d02,0x4834245f9c14de11f350,0x806ef68b400000501f7c,0xcf049324624000070878],#[0xf0b43c5004f300d50836,0x87e4002ec40429915000,0x81440000000000c19350,0x783a540586a80bd91992,0xf6a075d2156e00bc0000,0x380c9624f14e503c85,0x58077164f2a0e8000,0x41801026b7062e000000,0xb4925d830e00000e8782,0x840000080ef511890202,0xb9a60e9e113e51321a49,0xded88c80918a51df00,0x809e051ea290bc740d9a,0x2c4c7880184119631207,0x5500692018cc02dfe01b,0x1046a80070fa116f05,0x52ba0fbb00cbcb9c300,0x3938f608c941a1a004a9,0x100001e106000004000c,0xa7d2113c0583d199f009,0x3e03a7c62940000682,0x175604ec00000000068,0xf01100000140076817c3,0xfd8400d0529600ce8879,0xe8c80c5400ea4056bc04,0x91a1b64b2447403efc9,0x42087821690606000015,0xb4189103aa9055668454,0xb00d556810411329a06f,0x634000000000a7378402,0xe5d09298000000000a0,0xe0758000000000e050d2],#[0x1a4a9800000000040690,0x8f610b60158a01200000,0x74d0061c0000618da405,0x21031a91f4d0,0x22425009a083790,0x1000012879ec06bb0280,0x6dc214c000000000512b,0x43c0000000003486e532,0x1071000000000181b7c0,0x20345f006a0000000005,0x401ef00000204b50489,0xc058354e935268594000,0xee6906e000000000000,0x48d000000f0002c0af80,0x680d0611c40000120883,0x1888bc8000044141849e,0x7e800002a23974087623,0x25540000000004216400,0x125168804a832000000e,0x12852fdc9f70225a0170,0x1223040000000000000,0x552021464fc80000000,0xe2434000041109a0,0x166000000,0x6011c00000c8d680000,0x6160296a0f3400000000,0x1b79028264f4390a8910,0x10d0c05c6a10b8000030,0xea02a00001604cc00002,0x10613c0cf741d1,0xa00000000001207f8000,0x11bc0b3600000e080140],#[0x1176000400001c6241c,0x80000092729055820e87,0xb820a28000040070c8d2,0x274d0b58000000000aa3,0x398b4bc24700000e6,0xa43d55db2802b6811340,0x1a02d80000688a100001,0xcb8c9d9401d880ad0036,0x1408100103482c6821,0x4402f41ab8000000,0xf03862084241e0800000,0x186802051800006a9ba,0x402bbc239000000000,0x1bf11178e0b810c3c000,0x82a50000040910c0c428,0xa1897f02f80000000002,0xa8a3378088c000028075,0xcc982d57238400001c19,0x4c1c9200f04e26264ac1,0xa4ec800002075920ecfc,0x2043a929950000000002,0x4e80cd1001300000a8de,0x1ac00000000000000401,0x49086d726ce8,0xe031ac89a00000000000,0x281ffc83d000000,0x3b80270000010387a02e,0x60c51d19580000404,0x44150105000000000000,0x8228c0177e01a57,0x907ca2095a4472a2005,0x10c117b6092990310000],#[0xb1d075cc03000000792,0x19a1320a4e03b8ddd8a9,0x2002db22b40000000000,0xb832fe846c019b,0x39b82ba0000000000000,0x15400000d067200003c1,0x988e00000631654104b0,0xa00316822fe0874c09a5,0x700000108ad062498828,0xa46e528c,0xae2519a6021bb03f800,0x340b4520c9f73848,0x603e300256,0xeb001534104e04230000,0x674e02744024a2304c03,0x61020a1c889999ad691,0x9736a004c400007802b2,0x7007400000c1a098069,0xa21220000300f00000,0x1cd2038400000409c000,0x883807bd4061a818d20,0x688c303110202808053e,0xa7370000000000,0x2f00000e01eb609ec000,0x20dc0358000014817e80,0x788a06130ac80b80,0x90188b81e12051a00000,0x2a802bd022d723019216,0xac8000049074a021500e,0x200c600000d20aee0,0xe0ad47b6126d562aa0,0x7e4435c12a39b32c31bc],#[0x46886cc0ec001c6904a,0x880085a4d1a1780a5601,0xc103e51ad3206560,0x780250,0xc249a00001c1a17880d,0x0,0x8e7005f3c42e0c0fa000,0xc07d54436f081c6a,0x818d900001a091b0c408,0x13757c0dc48806,0xc48919ba0884c0528000,0x97d08bb008020000005,0x503c4a0ed50,0x381ed09808042b2e23fc,0x38016106620000,0x3a448660000000000000,0xa0,0xc0d80000000000000000,0xf410740000281bad548d,0x6a000000000000002040,0x66b600fe8c6e3018a344,0x2ede47d5809b380d5e1,0x507f78080f802ca81d04,0xa10659e4894c4c7c9259,0x6000000a0e3800006001,0x8f8893ba2008b9828600,0x381c90b284614000008,0x42114e03bd0028f01a92,0x6e0347a119400e56a4e4,0xce302fd0000188599d82,0x44084296053d287a441,0x80f200000711e0ae6afc],#[0xd00ed00000106d1e0686,0x1c1afa0201d0248e0fb,0x1e8000034b7980808000,0x882a0810c502a604,0x46272d18d90119d009e0,0x78065957f7,0x1485300000382dc1045,0x10042203008abc35a000,0x78940a3000005002602,0xd03d1a0fd88091f03e7e,0x8b04fe0233bc1db00000,0xc027c0c8418c4c6840,0x8f35110800415415c800,0x90fec17ea00003419f68,0x70427d0617805a700c96,0x2036e54072c2de80000,0x2d800000000160614000,0x110af31184a0cf360,0x24f9f83e900001202e80,0xc0000000009050a00002,0x99c21a601a9206fd8072,0x2ecc20120042f0585e49,0x301df00000a02c2e0,0x12323627440]]
set_option maxRecDepth 16000 in
def g238D8 := limbs80 #[#[0xd58420b798e10b758e10,0x98c20b758c20bd98420b,0x84509f994209f59420b7,0x850bb58850bd98450bd5,0x10bf58810ded4250bb98,0xfe08110bf59410bf590,0xfe8c110fe4c110fec811,0xe54110fe90110fe50110,0xd8910bf58910fe94110f,0x9510bfd9110bf59110bf,0x210fec8210bfd9510bf5,0x10bf58610fe54210fe50,0xbf59210bf58e10bf58a,0xbf58c20bf58420bf5961,0xe94120fe54120bf59420,0x59520bfd8d20bfd8520f,0x8620fe54220bfd9520bf,0x220bf58e20bf58a20bf5,0x50bf58450bf59620bf59,0xdf54950bfd8550bf588,0xbf58650bfd8950dfd495,0xf58750bf59650bf58a50,0xd4810ff54810bf58b50b,0x8110ffd5010ff55010ff,0x110ff4c110ffc8110ff4,0x10ffd4110ff54110ffcc,0xff8c910ff4c910ff0c9,0xff14910ff90910ff5091,0xfd4910ff94910ff54910,0x55110ff98910ff58910f,0x9510ff59510ffd5110ff,0x610ff54610ff4c610ff9],#[0x10ffd4a10ff54a10ffd4,0xff55210ffd4e10ff54e,0xffd4420ff54420ffd521,0xf54120ffd4c20ff54c20,0x8c520ff4c520ffd4120f,0x4520ff54520ff14520ff,0x520ff58520ffd4520ff9,0x20ffd4d20ff54d20ff98,0xff54620ff99520ff595,0xffd4a20ff54a20ffd462,0xf55220ffd4e20ff54e20,0x94550ff54550ffd5220f,0x8550ff58550ff18550ff,0x950ff54950ffd8550ff9,0x50ff58950ff18950ff94,0x2c044000ffd8950ff989,0x1e07a834c16208f03681,0x8343d61c20cc85c02801,0x2e015f0a544e62581140,0x8f0473036f1a68c90612,0xc486235914085c4051f1,0x1159ca7c51c280936096,0xb863a30c17d8b9a5a42c,0x979c50de46d035019f8c,0x207e73db9e54ef47513,0x47c233d13e87d43120c9,0x13dc9c54d525e92b0921,0xb5722ad1516a54519284,0xed824bcd5d22ded696b1,0x5469933ed96cc9463930,0x9b5c96e146f5b6b5b08d,0xf8d7b5bcede24ed47523],#[0x42b611705b8193fedf96,0x31db8dcc64229712986b,0x94bd2597294935c92643,0x23430a03cf2673335b99,0xf15676adb536a86d33e9,0x24404b54d9e6ca1619a,0x801222213240c0111498,0x848100222010400a080,0x4888a481002220006089,0x5284062648290101000a,0x888a4c0120a405260400,0x202130014910141000a4,0x995024060a5098614981,0xa0401222201244432800,0x85440481210094224880,0x4a485444090688094264,0x812222a24a4090815100,0x84c90815101204852614,0x3049490a14a13242052,0x24190104c30609292102,0x812109852a0091018493,0xa4880614041264051014,0x93005491014289264840,0x4450a3001110292221,0x99010280269480a54902,0xa44813102a1264040c94,0x60294990100a5264040,0x102c2204842614015244,0x49324205244030a18990,0x8402920c9802a4880a14,0x80060829524313241480,0x18a930a4040400293202],#[0x809148120c0010a4ca90,0x42932a00292203068a4c,0xe04b930a4050608b052,0x9c14a4042e1412527048,0xa94a130cc850894a1318,0x48a94812122a5444090,0x4a4878a94812122a5244,0x684884a5242958488009,0xa2c4224074b14412464c,0x243258a1880826325481,0x58a95112202948a94813,0x11414a18812209252640,0x4a3864a4c41014117889,0x44a2081211244441a090,0x21c2468929224ba52048,0x102434709125243990a1,0x5305d1a24a4864689292,0x52a31014911152921440,0x26407868c42524296860,0x80f049a5202170a092c1,0x1c14a40631101a44b04,0x14c85090d1a526488889,0x60a0529222343464d292,0x1a44b00890052922221,0x263c4480e025223180b1,0x1424129314ac14201290,0x5292202454b112112034,0x80950872c9904a4888b1,0x74a4888804b44490d1c2,0x5488e243430a0074a48,0x204164a4880894413244,0x1429480c6220382910a5],#[0x49a5202a14a4c8091124,0x2429686051a5844872c8,0x2829508526408868e125,0x10a520441424d29014b8,0x11241429480c62203829,0x5242990a121a34a4c911,0xc2445a0210014d868c9a,0x1c2001491004ac4490d1,0x840546880122a415468a,0x14222921d1a22b1490a2,0x292151a20048a8c551a2,0x48131c1158284b802640,0x84280205498e550c1001,0x88a4098c84a938a40510,0x840130a40a8c5508]]
set_option maxRecDepth 16000 in
def g238H8 := limbs80 #[#[0x3000100a07070009c00,0xc000026000320200004,0x3816070f800040a10854,0x14c01d010640010000,0x401048700803008000f0,0x230086404390001c280,0x2c490003c0400000540,0x341201230500e000215,0x108100078060600a0302,0xe0006c00090101c0001,0x63a1a03832020600400,0xc00390104c0a0313018,0xd1140004010d80406468,0x10100c0a010501c16003,0x21011034662e00024980,0x40e0300880248a0e0800,0xc00002080c82605200b,0x21802cc707038000a09,0x120300c72170000c5a03,0x32010003126010011c38,0x140c0001014942b04844,0x4084d81c008acda09032,0x50f80000102709c00052,0x612030504625031e0740,0x1c0b3400d58040b0181,0x805f8411613800222781,0x11014003a048300a0b02,0x3cb000d6230080090e10,0x141410010082d00880ca,0xc006002e00516063b810,0x88645e06220007e060e8,0x40306c020f0100400102],#[0x84a040b01a1309824003,0x47011004b6ce01060cc0,0x8a47c093b0485c050d02,0x180040a440686c1e3308,0x50605400090b8742b36,0x8068031e468050202014,0xcc033d060056c0000935,0x899c5a5c0a170fa2f800,0x14b0a500a144a4c04030,0x4810a49066f2dfd25e4a,0x4c20000681400000302c,0xc8070e16f80000000078,0x6bb047c000000000a74e,0x6880000c940982e4e0,0xb0e032e00dfa0a2702ad,0x3260213f860b44ec500,0xa485c7a93f884f5213f6,0xb73852146f400001204,0xa000038359a830c1417e,0xa70c127000000000389d,0x8827e06d6a10400072f0,0xf44891de28661546a212,0x60533130aa01ec038cc2,0x6a805ae1c48206e60891,0x219bc00de81018101d10,0x600000a0ae50434e0d2f,0x6b5ba1d00000110f9a21,0x20000108540000000004,0xe0d0a82b4003e7252,0xd038e434fb839e000000,0xcd493d022235984b643d,0x6801c00002a03d40],#[0xa007e0388210c00000,0x853e08b2921eb816a000,0x2812d472f68061600001,0xd54d0cc1e6be6015c409,0x1a12d3857a00a1e054f2,0x22c00006184908b03085,0xf086bc1198043e000012,0x8f9841c3711a03a06d0,0xaaffb984f84cfb909e49,0xb22933c84e32103a0427,0x1e938c0282eac0d85,0x6a18821399a4c000000,0x3ba0080cc6028e000,0xa212b1811f4063000000,0x12b213732604000043d7,0xd05bba13adc3ae44b220,0x281886b6060ad5605d,0x807469af782ba7039400,0x52a4e3082e200005a490,0x63800001125d4055502,0xa580e408b24804980db9,0x6d70565a1717826b847,0x20538a5217a89ad82,0x84000006021161140000,0x70464e0cb00000c08c20,0xb211cba00c598614a0af,0xa40c98dccca3880000e0,0xa5c84098356409b694dc,0x1c800003859a0000321,0xb4c6145a03caae280,0xa41d1101a043e8918000,0xe80b619d17662a9140ce],#[0x36e005d2a35844f4c83b,0x10417a077d0040000039,0x6400000ccf5800000000,0x6539622bb84fd0c8b061,0x3a0085904b68b7bc804f,0xbfda07fb90600161014,0xa8262a186b086e00005,0x14000000000080a464c,0x9c163d80b40116d85f74,0x49a0000194cf00c35008,0xe00d5602f000010156ca,0x8a00000000039016e15d,0x2cb03ab004ee009501,0x47017700001216db84fe,0x359600c1000000000290,0x4eb9fb20474ab7508b17,0x14f00000000071503417,0xe00000000082b5b227ba,0x80be0000060aca144,0xe00f6018bc85ede82080,0xdd00000000020413c081,0xcb1ce859da14eb84f700,0x18029d004ba21688aef,0x822644eaf1545e188800,0xff85a2e091012f800007,0x9329183e42d100000e06,0x1a08a7828d605100001c,0x1ade178823b400000000,0x39011a120ea0c0000018,0xa5000000000480462513,0x71c3ac8b0e4bc620,0x64c7a8292000030214],#[0xc306d032a80bd000,0xa1a1040480000e0ba0,0xb618012000001026e000,0x1b1c,0x562603f0000000000000,0x5c388000062,0x8f50cc54b30381f20028,0x6044a85c8a4ae2839b86,0x2c2e2a581560000188aa,0x81aa00fda035f009a100,0xc584b2e11ec058284f1d,0x1034033a00005286420a,0x460680000000c0abd196,0x5a4000000000e8e70020,0xe2612e00650556491470,0xd8c030b522f1260c04f8,0x80c4e0dc380f9f955800,0x9800005835142c280000,0x4e07a164a13460000504,0x59ae08ebf1834042d08,0x1fe841a00005029a000,0x4837ba106000004,0x1e719f00e14d290000,0x483862118203e2000000,0x70127c100c817ac04c,0x410b9a104805f801a400,0x1b92e1589e3210cb8022,0xa132c981903d62189faa,0x6f04c600000000000005,0xa3960179c410982e0204,0xc00006849384b2da1f4a,0xb6e30feea4cde0437108],#[0x708e3817631045e030bc,0x3593fac15f5a1c448f3,0xe8344abfd6067c044640,0xd292eb0000140d9e82d6,0x86080000603ef40d2220,0xd000c72b1e000014f182,0x4c880524e9598ac1a004,0xdaa3b011ea6130000014,0x40e000068142000010b1,0x7891640bc80001610071,0xfb102913232e01322045,0x6134682d428e6d03ade0,0xce00aa110562053ba208,0x85e8e14711c5a680b50d,0x192f0681fc92d841137,0xf45e1027c16800000000,0x120de22b040000712f4e,0xd6a20f7c4ba7a112b8df,0x82a48a08d510904180c1,0xf6c99fd214baaa7100dd,0x60d6c03706531882cb40,0x68e0cd901836732d0b55,0x8b50e075021b00179101,0xefc836414880001212e2,0x158423eac06a422b4667,0xbc2180831ea4c7000018,0x40304c9403c832cb2008,0x17d21e0000031,0xf5381c510f5800000000,0xc18ac0473ca37d83f1e0,0xc82191da1ac010f59059,0x704214078a84],#[0xf24b2b009e483c14a458,0x20cd2412611e620e,0xcc065813a68115b88420,0xc18cf088a68d7d05c,0x78a1d615650571642600,0x5c8820284abc846cc070,0x60a9b8599c087e05b041,0x75a12f185882146220ce,0x82ecc87963c87018ed88,0x7980654366a11f2e16b7,0x13a00000a0fa2b99c605,0xf68f1b89dfc0d1c8443a,0x28b64f1513c3e928b04a,0x91001e17568138818f38,0x84801252d0e313186016,0x8e4d1c9ee0a5e851f00,0x486008501fb0884d94a1,0xa2c6000030310603be86,0x6e055f61356008de0f45,0x5cc013fe14aa822c20b,0x264ad201c240d9306434,0x41fc38018869c30a2a45,0x483e540865858c208031,0xe20858088733222fa13b,0xe565a015105025a96f12,0xd8e0161bb71910018397,0x100c8991280000183,0x908b52c86f1004de06d8,0xc6d82d0810e180d7808,0x7c2bc48848e5003851b0,0xfe68e5ca0c720dcd908,0x800012045f827c000040],#[0xa00001c091f94114d28,0x311ec002b8043a40,0xbbe92a203dd215a38052,0x551f38340607811fe93,0x41822b60da58232808e2,0x12961d54811e280f5a10,0x752c9a8527a12ed252f6,0xb8ca4f908553a43d7050,0x8041c6529f84cb480c2c,0xb8a036d453552b0084d6,0x2151a1532c05238360a6,0xd60000003a142bac81ef,0x1842092938534c8adf05,0x8254e23ac0090af1af,0x92a9864100156839dced,0x20000685b88709a9d13c,0xdcac071a8481a07d5045,0x2813d003a91434c074f0,0x5812fe172c22b800a7,0x211730325288c194ca00,0x2baa23400794edaa0056,0x8ae080eb901bce079090,0xcf2bd74439805e1c96ce,0x424a01b264c3a3446200,0x2c219d03f8211a540b16,0x52a4bbc108e885fc21c,0x4c8bee18b40355253349,0x2b82097417bc20cbe18d,0xa0edd3ba40916784f212,0x12c923203b442c6c84c4,0x3320107e0d16609c080,0xfa8597a0aa80000015f9],#[0x10db8adae8d77bc8a818,0xda150b8ae6e2c338470e,0x12262d3c01f9a08f548a,0xb816328afa1342000011,0x7c804cf001d921de2564,0x6040e0171e033100e6c1,0x1c03c881bac0619a054,0x84c00a6183cda07a000,0x6c0344c02da842cce28a,0xf2020e0d6860ae4408,0x6070d200c960af990ee8,0x25ef282186372144728e,0xb00380000105d06002f8,0xc088105e04df81a70881,0x18026201a103a542,0x116404a3e05bc8082,0x260a00006bd1560ce000,0x17061848641c8b462c1e,0x10200000a53eaa315606,0x800007010a20ea303bb2,0xbaec47d882eb401132d9,0x5056b72f568587273ff2,0x86c8545e139312cc2181,0xa09dd159128fa489dc22,0xf0e0ec88b56a6b518563,0xa5f5a868c816c8188785,0x50a10d01093a4b7007c5,0x40455e09d380e8e12,0x74063921dde16ad80fa0,0x45fe02b28087e0e4401f,0x9846fc83263090619288,0xfad2afe64176812da08b],#[0xc07ac00d1c1708000140,0x78000000000c0c85807d,0x828046bd00001447d522,0xc74b80280d5819c21386,0x419089dd2a098285413,0x9e89de985d80ee705780,0x4e0eb726c8b200a7b04f,0x4801a000078441408222,0xb6705dfe09353c93015b,0x30b6038b2024d0894e2,0x932169b204ac07b00017,0x843168613a2d9503,0x583ce20da91389653a0,0xb7f8da3c150582cc000,0x740b0884fa0000412c43,0xd3c20c26227c20df903a,0x981956034a803fec3d80,0x4ac8532c02380001e496,0x6136905e600001a1a7a4,0x6ca183783fe0122f1d45,0x8024a17ee023e4142e08,0x2e019320c070b4b0187e,0x24558503009241382206,0xda746702a2eeca402fb8,0x1582242d064440cbf03f,0xd80a84123e031d223848,0x4329121e0df50514212f,0x64d8f82fd2159b9380c1,0x59eb4f92140293e800b8,0x5bdc1218820db0caa82,0x929a012385c21c7c969a,0x345b4b8fe85f51847809],#[0x1e108a0aec0123190897,0x30f64b3a82a5c4d4a83b,0x3850e4073c0cbd648a60,0x792db0f47792e60372,0xc566e844ee010e844800,0x70e4a9c806ec038aa1c8,0x8539a0ab80d982019908,0xbb08454076b820a00188,0x1b700dd00fee0161c15,0xc92b714f66028ec8bb6,0xba8a01d79d7600005995,0x10474008dfa4dd013bf9,0x3580c2728c4420b88001,0xadfa4a688ee1bb7541,0x95e30ab4e0f00b1e8315,0x8ba8a0024bd6d8a42815,0xe6827380604054b80fd5,0x642909d68af50257e80,0x104281a1988059805af8,0xe0000001a32f20c65011,0xb825c000028251c47baa,0x3418152000038574e2b8,0x4e29fab3e04b70883fc5,0x800000413d7e093b817d,0x827a2018502df813338a,0x928109217d002cf201ad,0x17000000286298119218,0x2e12c205f8c538e13490,0x88e4026b002e00003824,0x484dee94788007a03170,0x1000001898390034e017,0x64c35949e00000816525],#[0xba0000702a0041c93a34,0xa1e94b0a91d692a77402,0x600ee034e00002,0x80000cafe00000c03,0xc00000089aa1243059f8,0xc1c440bd0531c5076021,0x5140400001ac716c0ce1,0xc183800000000,0x683810cebf249c00,0xc009222823a807651064,0xc079c2536c098312,0x70000000001220c00000,0x2c258a7340054849f673,0x1036b523ca000040537a,0x73012aba1af00038000,0xe552e2193a94b40,0xca00001a93510d3aa0e6,0x641bb002b04ebc05b5a4,0x374e7fa8415b2e2c0405,0x10788ed988084618c540,0x5ebb226052fa86980d4e,0x2ef03820000493b6812,0xae078701cc4004681fc8,0x555a048c13b4a0ca61d1,0xe83a2e2c1680ed0a3830,0x639c5ca0bc12007a975,0x40770000081114a0d503,0x3024b5a8489c18750cba,0x8de060c1800000000780,0x818c9da80159035c6b69,0x510d33c3210ab03c5608,0xc44fe00001647c1033c6],#[0x4dfc15373b76a0f0a855,0xba02a00003049ba025d1,0xd76819b212a305956388,0xa8e66846a09318824180,0x80176c85fe0000582ff,0x64bdb88460000285,0x4c8099c1400000000000,0x4d11061000cfb2afd414,0x1c03c63b7b8036e142ea,0x5a440758026724ea0000,0x6ab52f2eca84d220fc99,0xc90000124f6000014128,0x5140a817f60462ee,0xabe7446000060f49815a,0x21d2a6be9852880e1300,0x66b5434350212e9e878e,0x50f1ac184136102f7a06,0x260362085220b481305a,0x3c78617d1c30264871af,0x1a394c0d3282efa32ff8,0x13f80cf4adc000006027,0x28146c4bf41340c4,0xdf815263d7080f839050,0x25162121186018272ca4,0xd800004330e8223c096c,0x42496c162d33b5882,0xe14100001202fb25640,0x2e6c0b03840a60278000,0xa05ce837bc84a7241a08,0x19845811d]]
def g238D9 := limbs80 #[#[0xd20fe107f843fa21fc10,0xa1fe50fea87f143fc41f,0x19508a379506c1e003fe,0x4c5103090054009f96db,0x814900091440c2040487,0x51030520910084c51030,0x4900091440c10804d020,0xc20524050094c5103081,0x24002440c20450064c40,0x10308100519310308115]]
set_option maxRecDepth 16000 in
def g238H9 := limbs80 #[#[0x10032ca0832c54000cd,0x4310800b6060490070,0xc008534058004000c0c,0xc30010000001c85170c7,0x45093085420001068401,0x7100000c7204302cddec,0x4750136216413cb03cb0,0x49c24ff2507379801450,0x58d01e517f700b000032,0x5de0241062a0650000e0,0x2cd046f07f3368505624,0x4e0000000010485941e0,0x6b306f121994500000e0,0x55707e297600009262c2,0x51365b0000387a000040,0x7ca951608210520000e0,0x1ce0210000d13ed46920,0x8e00300000000208721,0x2a204db14921163009b0,0x4bc561a026e187626c10,0x5dc4407214b94ea77850,0x6439c01cb9,0x7081911f0000786100,0x5f03a3070706d705900,0x51b13a0476442c300404,0x830000351a1215434734,0x53c27d05569471000004,0x377100005066000020,0x5ac1172370004a636400,0x6a105c4037e24e812fd0,0x190000847082183245d0,0xcc00a641e54671020b0],#[0x2031894c000000,0xd11300000543000000,0x1dc3781185917e000000,0x690000d0540000e13b20,0x75106400000000e76542,0x75605f00000000c75f52,0x14450000745c506316,0x41c20d917d7465813f00,0x79606e000000000000f2,0x36e0768120b129f13530,0xa074d03f00002005f1,0x7c0000865ae12d416700,0xe02f0000a94021,0x22d42900006464b07200,0x110000a1152002156080,0x5cf04c1083a0400000e0,0x14809,0x8600000000c860718200,0x3e5542b038f35fc25b50,0xb06910280000103d70,0x55512a0000e254000000,0x806c00000000c67d55,0x398770901b601fb21100,0x34e410d57bd05e105b79,0xe00000000b186010ae0,0x44000000000000c24db0,0x53590000306182,0x81840000803200,0x57101091800000000000,0x523764225900000000b0,0x83503670232060f42772,0x170000175e6674f05d19],#[0x52a085000052460000c2,0x626dd073a2749108a9,0x180000b0499213000000,0xb030624ce012201620,0x40000091660000e24800,0x2da078c045d87b501a62,0x203b0000c977000070,0x7d007bc0433263000000,0x7253e075074b345270,0x394f210bd00d00,0x104400002035205000,0x5e0404f07a4779c06800,0x77b042f109f181608443,0x170007d139a4779444c0,0x125ac04f8041842ac0,0xc00ff26a401500,0x6bc51410019039c44f00,0x276466257a851f644120,0x370000f0670000403380,0xe74a000000006029c1,0x83e11ac138802b600610,0x472114f02ec371036591,0x12000000000000000032,0xd2100000d2,0x80000000005251741100,0xf950802510]]
def g238D10 (j : Nat) := if j=0 then 0x3f else 0
def g238H10 := limbs80 #[#[0x9ac00086453c010ae006,0x81a150d45456ca4000b9,0x55c4800164889d140000,0x6810040618a23d942096,0xc11d480dd26d20988a2,0x9dc524c551eda0000001,0x8c000098cb48894ac049,0x288f427492c9bc2151,0xa1d9a9c8a1c1160d604c,0x5d5594d10a4978d39c34,0x1c8455c40004cc4165a,0x1217]]
def g238L : Nat → Packing
  | 4 => (3,6,5,0,0,4,0,g238D4)
  | 5 => (192,5,5,0,0,11,0,g238D5)
  | 6 => (1097,4,5,0,0,14,0,g238D6)
  | 7 => (806,3,5,0,0,15,0,g238D7)
  | 8 => (136,2,5,0,0,13,0,g238D8)
  | 9 => (10,1,5,0,0,9,0,g238D9)
  | 10 => (1,0,5,0,0,0,0,g238D10)
  | _ => emptyPacking
def g238I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 11 0 6 2 0 g238H5
  | 6 => lookupWord 86 509 7 16 8 4 g238H6
  | 7 => lookupWord 480 2617 7 19 11 4 g238H7
  | 8 => lookupWord 361 1657 9 18 10 4 g238H8
  | 9 => lookupWord 76 419 6 16 8 4 g238H9
  | 10 => lookupWord 15 67 6 12 4 4 g238H10
  | _ => fun _ => none
def g238 : Forest := ⟨238,10,fun i => g238Y[i]?.getD (0,0),g238C,g238A,g238L,g238I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P4_0 : block g238 4 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g238B4 : block g238 4 0 3=true := g238P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P5_0 : block g238 5 0 96=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P5_96 : block g238 5 96 96=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g238B5 : block g238 5 0 192=true := (@block_merge g238 5 0 96 96 g238P5_0 g238P5_96)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P6_0 : block g238 6 0 2=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P6_2 : block g238 6 2 50=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P6_52 : block g238 6 52 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P6_148 : block g238 6 148 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P6_244 : block g238 6 244 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P6_340 : block g238 6 340 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P6_436 : block g238 6 436 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P6_532 : block g238 6 532 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P6_628 : block g238 6 628 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P6_724 : block g238 6 724 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P6_820 : block g238 6 820 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P6_916 : block g238 6 916 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P6_1012 : block g238 6 1012 85=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g238B6 : block g238 6 0 1097=true := (@block_merge g238 6 0 436 661 (@block_merge g238 6 0 148 288 (@block_merge g238 6 0 2 146 g238P6_0 (@block_merge g238 6 2 50 96 g238P6_2 g238P6_52)) (@block_merge g238 6 148 96 192 g238P6_148 (@block_merge g238 6 244 96 96 g238P6_244 g238P6_340))) (@block_merge g238 6 436 288 373 (@block_merge g238 6 436 96 192 g238P6_436 (@block_merge g238 6 532 96 96 g238P6_532 g238P6_628)) (@block_merge g238 6 724 192 181 (@block_merge g238 6 724 96 96 g238P6_724 g238P6_820) (@block_merge g238 6 916 96 85 g238P6_916 g238P6_1012))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P7_0 : block g238 7 0 7=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P7_7 : block g238 7 7 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P7_103 : block g238 7 103 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P7_199 : block g238 7 199 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P7_295 : block g238 7 295 44=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P7_339 : block g238 7 339 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P7_435 : block g238 7 435 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P7_531 : block g238 7 531 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P7_627 : block g238 7 627 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P7_723 : block g238 7 723 83=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g238B7 : block g238 7 0 806=true := (@block_merge g238 7 0 339 467 (@block_merge g238 7 0 103 236 (@block_merge g238 7 0 7 96 g238P7_0 g238P7_7) (@block_merge g238 7 103 96 140 g238P7_103 (@block_merge g238 7 199 96 44 g238P7_199 g238P7_295))) (@block_merge g238 7 339 192 275 (@block_merge g238 7 339 96 96 g238P7_339 g238P7_435) (@block_merge g238 7 531 96 179 g238P7_531 (@block_merge g238 7 627 96 83 g238P7_627 g238P7_723))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P8_0 : block g238 8 0 13=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P8_13 : block g238 8 13 51=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P8_64 : block g238 8 64 72=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g238B8 : block g238 8 0 136=true := (@block_merge g238 8 0 13 123 g238P8_0 (@block_merge g238 8 13 51 72 g238P8_13 g238P8_64))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P9_0 : block g238 9 0 10=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g238B9 : block g238 9 0 10=true := g238P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P10_0 : block g238 10 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g238B10 : block g238 10 0 1=true := g238P10_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238T : checkedTables g238 10 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g238 0 0 0 = true)
  · exact (rfl : block g238 1 0 0 = true)
  · exact (rfl : block g238 2 0 0 = true)
  · exact (rfl : block g238 3 0 0 = true)
  · exact g238B4
  · exact g238B5
  · exact g238B6
  · exact g238B7
  · exact g238B8
  · exact g238B9
  · exact g238B10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238G : graphValid g238 (boundsBefore K235) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low238 : Lower true (varsX 238) (graphGoal 238) 11 := lower_forest (g:=g238) (i:=0) (hints:=287315248) (before_sound K235 V235) g238G g238T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K238 := extendKnown K235 11 [(238,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V238 : Known true K238 := extend_ok (m:=238) V235 low238 (by decide +kernel)
def g127Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xff890c8e4944a486d9,0x260000000007f01fc07f])),(BitVec.ofNat 152 (word80 [0xa780080648042406d9,0x4089122448912244891]))),((BitVec.ofNat 152 (word80 [0x4817b16d0145e3934,0xc00000fe00000fe03f80])),(BitVec.ofNat 152 (word80 [0x30816b06c004161914,0x2850a142850a14285]))),((BitVec.ofNat 152 (word80 [0x392d4a70b26091d0e,0x59007f0003f800000000])),(BitVec.ofNat 152 (word80 [0xc182d4a60b26081d0a,0x500183060c183060c183]))),((BitVec.ofNat 152 (word80 [0xf942347575e9f80101,0x30400001fc0000003fff])),(BitVec.ofNat 152 (word80 [0x42147131e1c80000,0x30112244891224489122]))),((BitVec.ofNat 152 (word80 [0x6ec2a231d80b6652,0x42bf800000000fffc000])),(BitVec.ofNat 152 (word80 [0x4e80a03158092002,0x42850a142850a142850a]))),((BitVec.ofNat 152 (word80 [0x8b23482c0b05f086,0x9dc00001fffff0000000])),(BitVec.ofNat 152 (word80 [0x92308040801e004,0x89e64c993264c993264c]))),((BitVec.ofNat 152 (word80 [0x674893982a5804869,0x8cfffffe000000000000])),(BitVec.ofNat 152 (word80 [0x63000190081804061,0x8c7870e1c3870e1c3870]))),(0x0,0x0),(0x0,0x0)]
def g127C : List ColumnInfo := [(1,0,126,0,9),(2,0,125,0,9),(4,0,123,0,9),(8,0,119,0,9),(16,0,111,0,9),(0,32,82,13,7),(0,64,41,22,7),(32,0,95,0,7)]
def g127A : List (List Nat) := [[],[16,67,101],[48,65],[64,49,101]]
def g127D8 := limbs80 #[#[0x81a4033fb2ccb7bdc965,0x18bcdeb381cc5e6f3]]
def g127D9 := limbs80 #[#[0x3c44403fe65ff597fc65,0x52e3b64dc528ecb97530,0xd719]]
def g127H9 (j : Nat) := if j=0 then 0x7c00 else 0
def g127D10 (j : Nat) := if j=0 then 0x8d102ff else 0
def g127H10 (j : Nat) := if j=0 then 0xc80805c60000 else 0
def g127L : Nat → Packing
  | 8 => (2,2,3,0,0,6,0,g127D8)
  | 9 => (3,1,3,0,0,7,0,g127D9)
  | 10 => (1,0,3,0,0,0,0,g127D10)
  | _ => emptyPacking
def g127I : Nat → Nat → Option (Nat × Nat)
  | 9 => lookupWord 1 3 0 5 1 0 g127H9
  | 10 => lookupWord 1 11 0 7 2 1 g127H10
  | _ => fun _ => none
def g127 : Forest := ⟨127,10,fun i => g127Y[i]?.getD (0,0),g127C,g127A,g127L,g127I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_0 : block g127 8 0 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g127B8 : block g127 8 0 2=true := g127P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P9_0 : block g127 9 0 3=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g127B9 : block g127 9 0 3=true := g127P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P10_0 : block g127 10 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g127B10 : block g127 10 0 1=true := g127P10_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127T : checkedTables g127 10 := by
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
  · exact g127B8
  · exact g127B9
  · exact g127B10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127G : graphValid g127 (boundsBefore K238) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low127 : Lower true (varsX 127) (graphGoal 127) 11 := lower_forest (g:=g127) (i:=0) (hints:=16778547) (before_sound K238 V238) g127G g127T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K127 := extendKnown K238 11 [(127,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V127 : Known true K127 := extend_ok (m:=127) V238 low127 (by decide +kernel)
def g191Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xe003ffb53e0448e994,0x1a6000000f801f07c1f])),(BitVec.ofNat 152 (word80 [0x40580a341c00486184,0x1221084210842108421]))),((BitVec.ofNat 152 (word80 [0xfffc0016c8b26c12c9,0x22ba00001f00000f83e0])),(BitVec.ofNat 152 (word80 [0x80901316c802681289,0x2b25294a5294a5294a5]))),((BitVec.ofNat 152 (word80 [0x49df34720322,0xf3220003e0003e000000])),(BitVec.ofNat 152 (word80 [0x5e0bc495f34720302,0xb322318c6318c6318c63]))),((BitVec.ofNat 152 (word80 [0xffffffc2032ccd1c16,0xa748007c0007c00003ff])),(BitVec.ofNat 152 (word80 [0x90120400324840c12,0xa4482108421084210842]))),((BitVec.ofNat 152 (word80 [0x90adb14abe3,0xa4440f800000000ffc00])),(BitVec.ofNat 152 (word80 [0xe01c00902d9148862,0xa444a5294a5294a5294a]))),((BitVec.ofNat 152 (word80 [0x24e54a911068,0xdca5f0000007fff00000])),(BitVec.ofNat 152 (word80 [0x10020000a04a011068,0x4884c6318c6318c6318c]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x58104122440a,0x853fffffff800000000])),0x10842108421084210),(0x0,0x0)]
def g191C : List ColumnInfo := [(1,0,190,0,10)]
def g191A : List (List Nat) := [[],[48,65]]
def g191D10 (j : Nat) := if j=0 then 0xff else 0
def g191L : Nat → Packing
  | 10 => (1,0,1,0,0,0,0,g191D10)
  | _ => emptyPacking
def g191I (_ _ : Nat) : Option (Nat × Nat) := none
def g191 : Forest := ⟨191,10,fun i => g191Y[i]?.getD (0,0),g191C,g191A,g191L,g191I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P10_0 : block g191 10 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g191B10 : block g191 10 0 1=true := g191P10_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191T : checkedTables g191 10 := by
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
  · exact g191B10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191G : graphValid g191 (boundsBefore K127) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low191 : Lower true (varsX 191) (graphGoal 191) 11 := lower_forest (g:=g191) (i:=0) (hints:=1331) (before_sound K127 V127) g191G g191T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K191 := extendKnown K127 11 [(191,[]),(223,[16,67,101])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V191 : Known true K191 := extend_ok (m:=191) V127 low191 (by decide +kernel)
def g239Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x2ab90db4b619041800,0xfe0000001fc07f])),(BitVec.ofNat 152 (word80 [0x2ab805942609041891,0x22448912244891224489]))),((BitVec.ofNat 152 (word80 [0x7d55609302211b5800,0x7f0003f800003f80])),(BitVec.ofNat 152 (word80 [0x7d15209202201a1850,0xa142850a142850a14285]))),((BitVec.ofNat 152 (word80 [0x83ba78c203c29c3000,0x3f8001fc000fe00000])),(BitVec.ofNat 152 (word80 [0x833a48c202829c1030,0x60c183060c183060c183]))),((BitVec.ofNat 152 (word80 [0x8406c9995858ccc000,0x1fc000000007f0003fff])),(BitVec.ofNat 152 (word80 [0x8002c8011850c0c122,0x44891224489122448912]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x1215362ae9a481880f,0xe00000000007ffffc000])),(BitVec.ofNat 152 (word80 [0x10053228c124010244,0x89122448912244891224]))),((BitVec.ofNat 152 (word80 [0x49ca1724506361f7f0,0x1fff800000000])),(BitVec.ofNat 152 (word80 [0xc01724504161e387,0xe1c3870e1c3870e1c38]))),((BitVec.ofNat 152 (word80 [0xb020824406047207ff,0xfffffffe000000000000])),(BitVec.ofNat 152 (word80 [0x408,0x10204081020408102040]))),(0x0,0x0)]
def g239C : List ColumnInfo := [(1,0,238,0,11)]
def g239A : List (List Nat) := [[],[33,83]]
def g239D11 (j : Nat) := if j=0 then 0xff else 0
def g239L : Nat → Packing
  | 11 => (1,0,1,0,0,0,0,g239D11)
  | _ => emptyPacking
def g239I (_ _ : Nat) : Option (Nat × Nat) := none
def g239 : Forest := ⟨239,11,fun i => g239Y[i]?.getD (0,0),g239C,g239A,g239L,g239I⟩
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
  · exact (rfl : block g239 10 0 0 = true)
  · exact g239B11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239G : graphValid g239 (boundsBefore K191) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low239 : Lower true (varsX 239) (graphGoal 239) 12 := lower_forest (g:=g239) (i:=0) (hints:=16778547) (before_sound K191 V191) g239G g239T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K239 := extendKnown K191 12 [(239,[]),(247,[16,67,101]),(253,[48,33,65,80]),(254,[64,33,49,97,81])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V239 : Known true K239 := extend_ok (m:=239) V191 low239 (by decide +kernel)
def g251Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x49437da08500000000,0xff000000ff00ff00ff])),(BitVec.ofNat 152 (word80 [0x9015ca08511111111,0x11111111111111111111]))),((BitVec.ofNat 152 (word80 [0x2bd89a310000000000,0xff0000ff0000ff00ff00])),(BitVec.ofNat 152 (word80 [0x2b4098110005050505,0x5050505050505050505]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x953a21c26c000000ff,0xff000000ffff])),(BitVec.ofNat 152 (word80 [0x141a21406822222222,0x22222222222222222222]))),((BitVec.ofNat 152 (word80 [0x588ec003ba0000ff00,0xff000000ffff0000])),(BitVec.ofNat 152 (word80 [0x508a0002320a0a0a0a,0xa0a0a0a0a0a0a0a0a0a]))),((BitVec.ofNat 152 (word80 [0xa2e58a461300ff0000,0xffff00000000])),(BitVec.ofNat 152 (word80 [0xa2e48206124c4c4c4c,0x4c4c4c4c4c4c4c4c4c4c]))),((BitVec.ofNat 152 (word80 [0x9205626c4eff000000,0xffff000000000000])),(BitVec.ofNat 152 (word80 [0x8005626c4c70707070,0x70707070707070707070]))),((BitVec.ofNat 152 (word80 [0x2400141c70ffffffff,0xffff0000000000000000])),(BitVec.ofNat 152 (word80 [0x80808080,0x80808080808080808080]))),(0x0,0x0)]
def g251C : List ColumnInfo := [(1,0,250,0,10),(2,0,249,0,10),(8,0,243,0,10),(16,0,235,0,10),(32,0,219,0,10),(64,0,187,0,10)]
def g251A : List (List Nat) := [[],[16,67,101],[48,65],[64,49,101]]
def g251D11 (j : Nat) := if j=0 then 0x588b037f else 0
def g251L : Nat → Packing
  | 11 => (1,0,3,0,0,0,0,g251D11)
  | _ => emptyPacking
def g251I (_ _ : Nat) : Option (Nat × Nat) := none
def g251 : Forest := ⟨251,11,fun i => g251Y[i]?.getD (0,0),g251C,g251A,g251L,g251I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P11_0 : block g251 11 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g251B11 : block g251 11 0 1=true := g251P11_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251T : checkedTables g251 11 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g251 0 0 0 = true)
  · exact (rfl : block g251 1 0 0 = true)
  · exact (rfl : block g251 2 0 0 = true)
  · exact (rfl : block g251 3 0 0 = true)
  · exact (rfl : block g251 4 0 0 = true)
  · exact (rfl : block g251 5 0 0 = true)
  · exact (rfl : block g251 6 0 0 = true)
  · exact (rfl : block g251 7 0 0 = true)
  · exact (rfl : block g251 8 0 0 = true)
  · exact (rfl : block g251 9 0 0 = true)
  · exact (rfl : block g251 10 0 0 = true)
  · exact g251B11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251G : graphValid g251 (boundsBefore K239) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low251 : Lower true (varsX 251) (graphGoal 251) 12 := lower_forest (g:=g251) (i:=0) (hints:=16777267) (before_sound K239 V239) g251G g251T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K251 := extendKnown K239 12 [(251,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V251 : Known true K251 := extend_ok (m:=251) V239 low251 (by decide +kernel)
def g255Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x7f0000000,0xff00ff00ff005e017])),(BitVec.ofNat 152 (word80 [0x489122448911111111,0x1111111111111001a003]))),((BitVec.ofNat 152 (word80 [0x3f800000ff0,0xff00ff0000a011b])),(BitVec.ofNat 152 (word80 [0x42850a142850505050,0x50505050505050020013]))),((BitVec.ofNat 152 (word80 [0x1fc00000ff000,0xff00000000000101caf])),(BitVec.ofNat 152 (word80 [0xc183060c1830303030,0x303030303030300004af]))),((BitVec.ofNat 152 (word80 [0xfe00000000000f,0xf00000000ffff020604d])),(BitVec.ofNat 152 (word80 [0x912244891222222222,0x2222222222222000400c]))),((BitVec.ofNat 152 (word80 [0x7f0000000ff00000,0xffff00000400242])),(BitVec.ofNat 152 (word80 [0x850a142850a0a0a0a0,0xa0a0a0a0a0a0a0000040]))),((BitVec.ofNat 152 (word80 [0x3f800000000000000f,0xfffff000000009838b70])),(BitVec.ofNat 152 (word80 [0x264c993264c4c4c4c4,0xc4c4c4c4c4c4c8020b50]))),((BitVec.ofNat 152 (word80 [0xc0000000000ffffff0,0xe03f380])),(BitVec.ofNat 152 (word80 [0x3870e1c38707070707,0x7070707070708017300]))),((BitVec.ofNat 152 (word80 [0xfffffffffff0000000,0xffc0400])),(BitVec.ofNat 152 (word80 [0x8080808,0x80808080808057c0000]))),(0x0,0x0)]
def g255C : List ColumnInfo := [(1,0,254,0,12),(2,0,253,0,12),(4,0,251,0,12),(8,0,247,0,12),(16,0,239,0,12),(32,0,223,0,11),(64,0,191,0,11),(128,0,127,0,11),(0,32,82,141,8),(0,64,41,150,8),(4,32,82,137,7)]
def g255A : List (List Nat) := [[],[16,67,101],[48,65],[64,49,101]]
def g255D10 := limbs80 #[#[0xcff2cbaacb3ef9261d65,0xf7c930eb2f5fe1d75597,0xff0ec3acb77f9561d65b,0xfcab0eb2efbe49875973,0xf2ac32eb7ef9261975db,0x3a86e0057fe5d865d6ef,0x32c4ef8364ba27a7f974,0xe8208af9b2f1e1cfa0f,0x71e7c3a0825345e5c79f,0x357e3cf874104978bcb3,0xebf2e3cf866e820812cb,0xe1d05119b8f3e1cba081,0x1e7c397410457059b8f3,0x8cb5b8f3e1d050f5f37,0xc3a08212d6e3cb9f0e82,0xcb5b8f2e7]]
def g255D11 := limbs80 #[#[0xe1d65bfd87597df5d565,0x597ff61d65bff865d6ff,0xfff865d7ff61975fff87,0x88c352a1cd24e1b06c00,0x1c33cb42055f2c73c349,0x5889b1c33c97d075e697,0x73cb0d08267972c33c74,0x89a5cb1cf0d17265997c,0xd16267956c73cb0d0824,0x8967cb1cf0]]
def g255H11 := limbs80 #[#[0x6a12c07e9e3742dd4d60,0x24a93380000004100000,0x692]]
def g255D12 := limbs80 #[#[0x28ce1422e03febaffd65,0xf62ca338508b98b]]
def g255H12 := limbs80 #[#[0x2d521f437f8002000a3,0xb60000]]
def g255D13 (j : Nat) := if j=0 then 0x1d94840d08ff else 0
def g255H13 (j : Nat) := if j=0 then 0x400003000004c0 else 0
def g255L : Nat → Packing
  | 10 => (11,3,4,0,0,10,0,g255D10)
  | 11 => (8,2,4,0,0,9,0,g255D11)
  | 12 => (2,1,4,0,0,6,0,g255D12)
  | 13 => (1,0,4,0,0,0,0,g255D13)
  | _ => emptyPacking
def g255I : Nat → Nat → Option (Nat × Nat)
  | 11 => lookupWord 3 19 0 9 4 1 g255H11
  | 12 => lookupWord 2 13 0 8 3 1 g255H12
  | 13 => lookupWord 1 11 0 6 1 1 g255H13
  | _ => fun _ => none
def g255 : Forest := ⟨255,13,fun i => g255Y[i]?.getD (0,0),g255C,g255A,g255L,g255I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_0 : block g255 10 0 1=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_1 : block g255 10 1 10=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B10 : block g255 10 0 11=true := (@block_merge g255 10 0 1 10 g255P10_0 g255P10_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P11_0 : block g255 11 0 4=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P11_4 : block g255 11 4 4=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B11 : block g255 11 0 8=true := (@block_merge g255 11 0 4 4 g255P11_0 g255P11_4)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P12_0 : block g255 12 0 2=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B12 : block g255 12 0 2=true := g255P12_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P13_0 : block g255 13 0 1=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B13 : block g255 13 0 1=true := g255P13_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255T : checkedTables g255 13 := by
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
  · exact g255B10
  · exact g255B11
  · exact g255B12
  · exact g255B13
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255G : graphValid g255 (boundsBefore K251) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255R : Impossible true graph 13 sevenInputs.toFinset := by
  rw [show graph = targetOf g255 by decide +kernel]
  exact root_index (g:=g255) (top:=13) (i:=0) (before_sound K251 V251) g255G g255T (by decide) (by decide +kernel)

end PEqualNP.Outside.L_meta_52458

open PEqualNP.Outside.L_meta_52458 in
theorem PEqualNP.Outside.L_meta_52458 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), gates.length ≠ 15 → (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gates o hsize fit _ correct
  exact replaceShort g255R gates o hsize fit correct
