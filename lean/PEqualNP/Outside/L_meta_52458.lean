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
theorem graph_proper : proper graph := by unfold proper; decide +kernel
theorem input_list : List.ofFn (fun j : Fin 9 => inputs.getD j.val zero) = inputs := rfl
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


structure QuotientSpec where
  a : Nat
  b : Nat
  rev : Bool
  z : Nat
  o : Nat
  extra : Nat
  fl : Nat
  sw : List Nat
  single : Nat

def quotSpec : Nat → QuotientSpec
  | 0 => ⟨0,6,false,8,0,0,0,[48, 50],0⟩
  | 1 => ⟨0,6,false,32,0,0,0,[48, 49, 50, 83],0⟩
  | 2 => ⟨0,6,false,40,0,0,0,[48, 49, 50],0⟩
  | 3 => ⟨0,6,false,136,0,0,0,[48, 50],0⟩
  | 4 => ⟨0,6,false,160,0,0,0,[48, 49, 50, 83],0⟩
  | 5 => ⟨0,6,true,6,0,0,0,[113],2⟩
  | 6 => ⟨0,7,true,0,0,0,1,[50, 84, 32, 33, 118],20⟩
  | 7 => ⟨0,7,true,32,0,0,1,[50, 32, 33, 118],4⟩
  | 8 => ⟨0,7,true,10,0,0,1,[81, 50, 97],2⟩
  | 9 => ⟨0,7,true,40,0,0,1,[48, 49, 50, 118],0⟩
  | 10 => ⟨1,3,true,64,0,0,2,[114, 81, 82, 83],4⟩
  | 11 => ⟨1,3,true,68,0,0,2,[113, 49],2⟩
  | 12 => ⟨1,3,true,192,0,0,2,[81, 82, 83],0⟩
  | 13 => ⟨1,5,false,8,0,0,0,[16, 49, 50, 101],0⟩
  | 14 => ⟨1,5,false,64,0,0,0,[49, 50, 83],0⟩
  | 15 => ⟨1,5,false,128,0,0,0,[16, 113, 67, 101],0⟩
  | 16 => ⟨1,5,false,72,0,0,0,[49, 50],0⟩
  | 17 => ⟨1,5,false,136,0,0,0,[16, 49, 50, 101],0⟩
  | 18 => ⟨1,5,false,192,0,0,0,[49, 50, 83],0⟩
  | 19 => ⟨1,7,true,0,0,0,2,[50, 100, 33, 117],20⟩
  | 20 => ⟨1,7,true,1,0,0,2,[49, 98, 16, 32],6⟩
  | 21 => ⟨1,7,true,4,0,0,2,[49, 98],6⟩
  | 22 => ⟨1,7,true,8,0,0,2,[98, 49, 50, 117],4⟩
  | 23 => ⟨1,7,true,64,0,0,2,[50, 33, 117],4⟩
  | 24 => ⟨1,7,true,65,0,0,2,[49, 16, 32],2⟩
  | 25 => ⟨1,7,true,12,0,0,2,[97, 49],2⟩
  | 26 => ⟨1,7,true,72,0,0,2,[49, 50, 117],0⟩
  | 27 => ⟨2,3,false,2,0,0,0,[50, 97],0⟩
  | 28 => ⟨2,3,false,32,0,0,0,[16, 50, 101],0⟩
  | 29 => ⟨2,3,false,64,0,0,0,[50],0⟩
  | 30 => ⟨2,3,false,128,0,0,0,[16, 33, 114, 84, 100],0⟩
  | 31 => ⟨2,3,false,96,0,0,0,[50],0⟩
  | 32 => ⟨2,3,false,160,0,0,0,[16, 50, 101],0⟩
  | 33 => ⟨2,3,false,192,0,0,0,[50],0⟩
  | 34 => ⟨2,5,true,64,0,0,4,[114, 82],4⟩
  | 35 => ⟨2,5,true,66,0,0,4,[113, 50, 83],2⟩
  | 36 => ⟨2,5,true,192,0,0,4,[82],0⟩
  | 37 => ⟨2,7,true,0,0,0,4,[82, 100, 50, 115],20⟩
  | 38 => ⟨2,7,true,2,0,0,4,[81, 98, 50, 49],6⟩
  | 39 => ⟨2,7,true,32,0,0,4,[98, 50, 115],4⟩
  | 40 => ⟨2,7,true,64,0,0,4,[82, 50, 115],4⟩
  | 41 => ⟨2,7,true,34,0,0,4,[97, 50, 83],2⟩
  | 42 => ⟨2,7,true,96,0,0,4,[50, 115],0⟩
  | 43 => ⟨3,6,false,1,0,0,0,[32],0⟩
  | 44 => ⟨3,6,false,128,0,0,0,[33, 115, 117],0⟩
  | 45 => ⟨3,6,false,33,0,0,0,[16, 32],0⟩
  | 46 => ⟨3,6,true,132,0,0,0,[],2⟩
  | 47 => ⟨3,7,true,0,0,0,8,[16, 33, 84, 100],22⟩
  | 48 => ⟨3,7,true,1,0,0,8,[82, 32, 96],6⟩
  | 49 => ⟨3,7,true,2,0,0,8,[16, 82, 33, 97],6⟩
  | 50 => ⟨3,7,true,32,0,0,8,[16, 33, 101],6⟩
  | 51 => ⟨3,7,true,3,0,0,8,[81, 32, 97],2⟩
  | 52 => ⟨3,7,true,34,0,0,8,[16, 33, 101],2⟩
  | 53 => ⟨5,6,false,128,0,0,0,[117],0⟩
  | 54 => ⟨5,6,true,130,0,0,0,[33],2⟩
  | 55 => ⟨5,7,true,0,0,0,32,[16, 67, 84, 100],22⟩
  | 56 => ⟨5,7,true,1,0,0,32,[33, 49, 16, 80, 96],6⟩
  | 57 => ⟨5,7,true,4,0,0,32,[16, 50, 82, 98],6⟩
  | 58 => ⟨5,7,true,8,0,0,32,[16, 83, 99],6⟩
  | 59 => ⟨5,7,true,5,0,0,32,[49, 16, 80, 96],2⟩
  | 60 => ⟨5,7,true,9,0,0,32,[33, 16, 83, 99],2⟩
  | 61 => ⟨5,7,true,12,0,0,32,[16, 83, 99],2⟩
  | 62 => ⟨6,7,true,0,0,0,64,[118],6⟩
  | 63 => ⟨6,7,true,2,0,0,64,[33, 118],2⟩
  | 64 => ⟨6,7,true,4,0,0,64,[118],2⟩
  | 65 => ⟨6,7,true,8,0,0,64,[83, 99],6⟩
  | 66 => ⟨6,7,true,32,0,0,64,[101],6⟩
  | 67 => ⟨6,7,true,6,0,0,64,[118],0⟩
  | 68 => ⟨6,7,true,10,0,0,64,[33, 83, 99],2⟩
  | 69 => ⟨6,7,true,36,0,0,64,[101],2⟩
  | _ => ⟨0,0,false,0,0,0,0,[],0⟩

def quotDom (b : QuotientSpec) : Sig :=
  let d := (inputs.getD b.a zero) ^^^ (inputs.getD b.b zero)
  subcube b.z b.o &&& (if b.rev then d else ~~~d)

def quotSteps (b : QuotientSpec) : List Move :=
  let a := inputs.getD b.a zero
  let dest := inputs.getD b.b zero
  let want := if b.rev then ~~~a else a
  let move : Move := (want &&& ~~~dest, dest &&& ~~~want, Fin.ofNat 512 (1 <<< b.b))
  let flips := (List.range 9).filterMap fun i =>
    let w := inputs.getD i zero
    if b.fl.testBit i then some ((~~~w, w, Fin.ofNat 512 (1 <<< i)) : Move) else none
  b.sw.map swapRows ++ flips ++ fixRows (b.z ||| b.extra) b.o ++ [move]

def phaseFree (roots : List Sig) (w : Sig) := freeWord roots w || roots.contains (neg w)

theorem phaseFree_ok {xs w} (h : phaseFree xs w = true) :
    Available true (xs.map observe) (observe w) := by
  simp only [phaseFree,Bool.or_eq_true,List.contains_eq_mem,decide_eq_true_eq] at h
  rcases h with h | h
  · exact freeWord_ok h
  · refine Or.inr (Or.inr ⟨rfl, ?_⟩)
    rw [← obs_neg]
    exact List.mem_map_of_mem h

def signedMap (ms : List Move) (raw : List Sig) (base : List Sig) :=
  raw.all (fun a => phaseFree base (movedWord ms a))

theorem signedSlice {ms raw T base d L} (h : signedMap ms raw base = true)
    (all : movedWord ms d = one) (pr : proper (movedWord ms T))
    (low : Lower true base (movedWord ms T) L) : Slice true raw T d L := by
  have he : restrictRows (movedRow ms) (observe T) = observe (movedWord ms T) := by
    rw [moved_eq_rename, observe_rename]
  refine ⟨movedRow ms,base,?_,?_,?_,?_⟩
  · intro r
    rw [← bit_moved, all, bit_one]
  · intro a ha
    rw [← observe_rename, ← moved_eq_rename]
    exact phaseFree_ok (List.all_eq_true.mp h a ha)
  · rw [he]
    exact observe_proper pr
  · rw [he]
    exact low

def quotientCheck (u : Bool) (raw : List Sig) (T : Sig) (b : QuotientSpec) (q L P : Nat) : Bool :=
  let ms := quotSteps b
  let G := movedWord ms T
  let bs := varsX (q ||| b.single)
  let xs := supportPairs 0 b.single
  u && signedMap ms raw bs && (movedWord ms (quotDom b) == one) &&
    properB G && properB (graphGoal q) &&
    checkLift (fixRows b.single 0) G bs (varsX q) (graphGoal q) xs &&
    decide (L ≤ P+(xs.map Prod.fst).toFinset.card)

theorem quotientSound {u raw T b q L P}
    (low : Lower u (varsX q) (graphGoal q) P)
    (ok : quotientCheck u raw T b q L P = true) : Slice u raw T (quotDom b) L := by
  simp only [quotientCheck,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨hu,hm⟩,hd⟩,pg⟩,pq⟩,lift⟩,hle⟩ := ok
  subst u
  apply signedSlice hm hd (proper_of _ pg)
  intro p bank reach hit
  exact hle.trans (lift_ok lift (proper_of _ pg) (proper_of _ pq) low p bank reach hit)

def fieldDomain (z o : Nat) : Sig :=
  if o < 512 then subcube z o else quotDom (quotSpec (o-512))

def fieldCheck (u : Bool) (m : Nat) (c : ColumnInfo) (prior : Nat → Nat) : Bool :=
  if c.2.1 < 512 then colCheck m c prior else
    let q := c.2.2.1
    quotientCheck u (varsX (rawMask m c)) (chartGoal m) (quotSpec (c.2.1-512)) q c.2.2.2.2 (prior q)

theorem fieldSound {u m} (c : ColumnInfo) (prior : Nat → Nat)
    (low : ∀ q, Lower u (varsX q) (graphGoal q) (prior q))
    (ok : fieldCheck u m c prior = true) :
    Slice u (varsX (rawMask m c)) (chartGoal m) (fieldDomain c.1 c.2.1) c.2.2.2.2 := by
  by_cases h : c.2.1 < 512
  · simpa only [fieldDomain, h, if_true] using
      col_sound c prior low (by simpa only [fieldCheck, h, if_true] using ok)
  · simpa only [fieldDomain, h, if_false] using
      (quotientSound (low c.2.2.1) (by simpa only [fieldCheck, h, if_false] using ok) :
        Slice u (varsX (rawMask m c)) (chartGoal m) (quotDom (quotSpec (c.2.1-512))) c.2.2.2.2)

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

def closeChild (u : Bool) (pools : List BoundPool) (links : Nat → List Sig → List (List Sig)) (k : Nat)
    (rest : List Sig) (op : Choice) :=
  let ws := choiceVal op::rest
  (links (keySet ws) ws).any (sameWords ws) || pools.any (fun p => scalarPoolCut u p k rest op)

theorem closeChild_sound {u raw T pools links k rest op}
    (pValid : ∀ p ∈ pools, ValidPool u raw T p)
    (lValid : ∀ tag query xs, xs ∈ links tag query → Impossible u T k (List.toFinset xs))
    (nd : (choiceVal op :: rest).Nodup)
    (h : closeChild u pools links k rest op = true) :
    Impossible u T k (choiceVal op :: rest).toFinset := by
  simp only [closeChild,Bool.or_eq_true,List.any_eq_true] at h
  rcases h with ⟨xs,hx,ok⟩ | ⟨p,hp,ok⟩
  · rw [sameWords_sound ok]
    exact lValid _ _ _ hx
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

abbrev NodeContext := Nat × Nat × List Decor × CovPair × List BoundPool × (Nat → List Sig → List (List Sig))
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
    (lv : ∀ tag query xs, xs ∈ links tag query → Impossible u T (cap-1) (List.toFinset xs))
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
    (lv : ∀ tag query xs, xs ∈ links tag query → Impossible u T (cap-1) (List.toFinset xs))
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
    materialize g.mode (varsX (rawMask g.mask ci)) (chosenSteps bank ops paid d) (fieldDomain ci.1 ci.2.1) ci.2.2.2.2

theorem buildRule_sound (g : Forest)
    (cols : ∀ ci ∈ g.cols, Slice g.mode (varsX (rawMask g.mask ci)) (targetOf g) (fieldDomain ci.1 ci.2.1) ci.2.2.2.2)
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

abbrev SixBits := Bool × Bool × Bool × Bool × Bool × Bool
abbrev SixRows := Fin 512 × Fin 512 × Fin 512 × Fin 512 × Fin 512 × Fin 512
def readSix (r : SixRows) (v : Sig) : SixBits := ⟨bit r.1 v,bit r.2.1 v,bit r.2.2.1 v,bit r.2.2.2.1 v,bit r.2.2.2.2.1 v,bit r.2.2.2.2.2 v⟩
def sixCost (x : SixBits) : Nat := (#[0,2,1,1,1,1,2,0,2,2,2,2,2,2,3,2,1,2,1,2,2,1,2,1,1,2,2,1,1,2,2,1,1,2,2,1,1,2,2,1,1,2,1,2,2,1,2,1,2,3,2,2,2,2,2,2,0,2,1,1,1,1,2,0] : Array Nat)[1 * x.1.toNat+2 * x.2.1.toNat+4 * x.2.2.1.toNat+8 * x.2.2.2.1.toNat+16 * x.2.2.2.2.1.toNat+32 * x.2.2.2.2.2.toNat]?.getD 3
def crossOp (d : Nat) (a b : Bool) :=
  if d=0 then a && b else if d=1 then a || b else if d=2 then a && !b else !a && b
def applySix (d : Nat) (a b : SixBits) : SixBits := ⟨crossOp d a.1 b.1,crossOp d a.2.1 b.2.1,crossOp d a.2.2.1 b.2.2.1,crossOp d a.2.2.2.1 b.2.2.2.1,crossOp d a.2.2.2.2.1 b.2.2.2.2.1,crossOp d a.2.2.2.2.2 b.2.2.2.2.2⟩
theorem readSix_bin (r : SixRows) (d) (a b : Sig) :
    readSix r (bin d a b) = applySix d (readSix r a) (readSix r b) := by
  simp only [readSix,applySix,bit_bin,crossOp]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem six_cost_binary : ∀ (d : Fin 4) (a b : SixBits),
    sixCost (applySix d a b) ≤ sixCost a + sixCost b := by decide +kernel

theorem measure_live_tree (w : Sig → Nat) (hb : ∀ {d u} (a b), allowed u d →
    w (bin d a b) ≤ w a + w b) {u T k S} (h : Live u T k S) :
    S.card = k+1 → w T ≤ ∑ s ∈ S, w s := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb' ab fr tail ih =>
    intro saturated
    have zU : bin d a b ∉ U := fun m => fr (by simp [m])
    have bound := live_size tail
    rw [Finset.card_insert_of_notMem zU] at bound
    have bc := Finset.card_insert_le (a:=b) (s:=U)
    have ac := Finset.card_insert_le (a:=a) (s:=insert b U)
    have aU : a ∉ insert b U := by
      intro p
      rw [Finset.insert_eq_of_mem p] at saturated
      omega
    have bU : b ∉ U := by
      intro p
      rw [Finset.insert_eq_of_mem p] at saturated ac
      omega
    rw [Finset.card_insert_of_notMem aU,Finset.card_insert_of_notMem bU] at saturated
    have tp : (insert (bin d a b) U).card = k+1 := by rw [Finset.card_insert_of_notMem zU]; omega
    have step := ih tp
    rw [Finset.sum_insert zU] at step
    rw [Finset.sum_insert aU,Finset.sum_insert bU]
    have price := hb a b hd
    omega

theorem six_cut {u T k S} (r : SixRows) (size : S.card = k+1)
    (cost : (∑ s ∈ S, sixCost (readSix r s)) < sixCost (readSix r T)) :
    ∀ t, t ≤ k → ¬ Live u T t S := by
  intro t ht live
  have wid := live_size live
  have eq : S.card=t+1 := by omega
  apply Nat.not_lt_of_ge (measure_live_tree (fun a => sixCost (readSix r a)) (by
    intro d v a b h
    rw [readSix_bin]
    obtain h|h|⟨_,h⟩|⟨_,h⟩ := allowed_four h
    all_goals subst d
    · exact six_cost_binary 0 _ _
    · exact six_cost_binary 1 _ _
    · exact six_cost_binary 2 _ _
    · exact six_cost_binary 3 _ _) live eq) cost

def cubRows (word : Nat) : SixRows := ⟨Fin.ofNat 512 ((word >>> 0) % 256),Fin.ofNat 512 ((word >>> 8) % 256),Fin.ofNat 512 ((word >>> 16) % 256),Fin.ofNat 512 ((word >>> 24) % 256),Fin.ofNat 512 ((word >>> 32) % 256),Fin.ofNat 512 ((word >>> 40) % 256)⟩

def inlineSix (T : Sig) (k : Nat) (ws : List Sig) (word : Nat) : Bool :=
  let S := ws.toFinset
  let r := cubRows word
  decide (S.card = k+1) && decide ((∑ v ∈ S, sixCost (readSix r v)) < sixCost (readSix r T))

theorem inlineSix_sound {T k ws word} (ok : inlineSix T k ws word=true) (u : Bool) :
    Impossible u T k ws.toFinset := by
  simp only [inlineSix,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact six_cut (cubRows word) ok.1 ok.2

def closeSix (T : Sig) (k : Nat) (marks : List Nat) (ws : List Sig) : List (List Sig) :=
  if marks.any (inlineSix T k ws) then [ws] else []

theorem closeSix_sound {T k marks ws xs} (h : xs ∈ closeSix T k marks ws) (u : Bool) :
    Impossible u T k xs.toFinset := by
  unfold closeSix at h
  split at h
  next e =>
    obtain ⟨word,_,hw⟩ := List.any_eq_true.mp e
    have same : xs=ws := by simpa only [List.mem_singleton] using h
    subst xs
    exact inlineSix_sound hw u
  next => simp at h

private def sixWordsP0 : Array Nat := #[107915918983236,107915919509580,83623214727234,176508124012584,106950071427108,114676835033124,41841672593448,211675315978308,83623216832610,114676835164710,150094074742794,211666725912642,176508128223336,114771727092750,211675316504652,44122735970313,114771726829578,176478058914339,150094075005966,176490943881252,150089779847715,145962322371170,176490944012838,149572370374689,150089779973133,44019254108193,44019254239779,57265134575649,211666728018018,46330382714889,142526344331297,176478058782753,55126475739153,143763297537100,176508124268046,143763299115618,36456219803657,142979495395464,108200427521550,145290256482464,150089779709961,176064131303433,150222925858342,176094196564104,143522775171594,84010770499110,44131359722509,176077049987204,107100919840841,46330382978061,158890169872434,150360368882274,150222925727784,150089779716129,10067539656737,145290222928032,149576665432194,44564723277984,176490944933940,150089779847201,57265134707235,10479862808705,48434547728931,15719787930210]
private def sixWordsP1 : Array Nat := #[143522775171082,80712235483169,44122736233485,80553202288650,143522775434766,44668205140104,150360366776898,143763297009730,153987663995427,143522775179304,143522775434254,15719785824834,153991958921346,42202923797580,15719785824322,48434547597345,145696030197800,83623214710850,143763297010756,178271778078849,114676835033636,145962320265794,178271778048009,107907296020556,143220017234112,38530202476584,114663954145377,145962320792652,178284663177348,107915918966852,107907329574988,176077016432772,220229951324292,178542365147328,246738892390536,114634288139278,142423263543305,211675315961924,220217066332707,220217066332193,150094074757186,142979562504328,149705516417184,84010770367524,154258250956992,41841676804200,42202923270212,211390774280322,108200427258378,143522775179274,145462157902402,154258253029986,44122736001153,145824879214628,158890167767058,14482833145889,83623214792770,11579441545858,211666725896258,145962320265284,150094076708904,178301843308680,220350212243616,46875851884680]
private def sixWordsP2 : Array Nat := #[107933099361806,114642475426342,143625855961128,143625855960100,73016055432718,39642619994216,149576732541058,158885872869923,143557135433746,143087406222349,36322538954792,107100915630089,143763297010242,38663866811405,143357993026628,149572374585441,176748645843522,149572370506275,153987663863841,72860899756108,147394788884616,150222929938536,145427663978688,41841676787752,107915918985284,142996742373512,15582348986472,73393483285122,158885872738337,36971623743617,176508124267534,176748645844036,142979998711944,11554007287944,145462160007778,150360366777412,11579374445186,108200427521038,11033909485665,80712235614755,176478058776585,36456220066829,10067539788323,150222925857828,15994667927688,176490943881764,176094196794894,108715831198338,150222925725736,145824879347238,83623214735426,158890169864210,178336203571344,15994667934338,11033905274913,143492709949473,12245004191784,107907295494212,11579374436482,108183247669324,143357993552972,145824879216680,115209419104416,143505595582540]
private def sixWordsP3 : Array Nat := #[150089783920713,142423267754057,107100915893261,114767431827585,80712239693921,114767431796745,246713122193538,48980016767136,149572370399361,39642653548648,211692496356878,143763297535044,145298846386216,152559390032450,143522779390056,145298850596968,73015654221864,150094074740746,72731010023492,44023549403174,143014392529040,55126476002325,61788204959754,61783909926921,178276073242756,11596621422752,178271778311181,84423093518978,15449198764065,46735686705185,11579374436994,108715831214272,143078782470153,176072755055629,44668205139076,176508124012554,36572739289154,36322555732008,114767431813193,145191570841633,107100923494529,145824879215652,82224070263426,178301809754248,11553503971464,15556478519400,15556478502952,143220050788544,220350212342820,15547855030376,73126155124928,15994667926146,147489279738016,44307017245222,41824496935016,41824492724264,176370148443662,40149463343264,147377609015432,107915919493196,153974779052162,176525303881768,176490944012324,176499533815844]
private def sixWordsP4 : Array Nat := #[15968797459074,147497869672608,57265134576163,178812373565856,57269431730306,55732309332112,143505596100660,158407789281410,143013855658128,20409961414786,55126475767937,158885872997397,161151468044688,73981902716938,176478059039757,44036501217827,150222925857318,84010770498086,83881921380512,81527639916612,107812839768132,211168509837380,81932943900740,39909041635906,11416597693508,44564723270274,176064131566605,142980032266376,142423263806477,46875818330248,176478058783267,211297358856260,44019254132865,36456224014409,83618919710849,106967234781224,36732175663113,36732175646729,81124558635137,176064135514185,141978740213864,246708827393037,44122740181065,178542365115460,143492714154057,176478062993505,142979461841032,44019254108707,219941114577025,219945409593410,176064131334273,153987663888513,150094076862562,114767436007497,246708827129865,115312900966536,114663949934625,114668245123204,40003900542028,143763297537098,143625856092200,15719787921986,211675316101670,143505595047972]
private def sixWordsP5 : Array Nat := #[153991959314568,142979495625742,149593912410242,211795577013284,73393483285634,39642615783464,15582344775720,142979495657608,15994667933856,75333801869504,178163867459624,42340366426272,41824425615400,149705516516388,176508128223272,15582344806560,41841672609832,107924475872782,16132106879136,11321741419106,246738892620298,84423093519492,154103562928288,176516713947176,176490944405548,114676835164196,211683905912900,176525303619620,176508124004392,178542365639748,147394755330184,143220554105024,150094075003918,15968797458568,114633885622824,211399364345988,158898757836836,143625855959076,38698226811153,145824880268340,143557137539634,158885872734225,39672948662819,158407252410498,57265134600321,176490944929828,178336203538576,162818250866817,57247887597601,55126476001297,193587329441825,143557137539122,158885872742449,193587329466497,55216905388297,39733312948233,51133733216289,51404320277572,47006273765954,49205297021506,211305948790852,11821901677636,72989884284961,38655276876813]
private def sixWordsP6 : Array Nat := #[47006273765442,49205297020996,80712235614241,145962320266308,147394721775752,42477805374596,12245004222624,11579374444704,106941481779336,176343308337344,83752063762562,145191570973219,176748646370380,149589617484323,114771726860418,44564723278466,108440953307328,48705134666306,48705134658114,176748645851714,176508124013066,11553470417032,178542365641804,83623214792771,211666725978179,211288768790594,176478062987337,83623214727491,211666725912899,149848322048129,114771726843970,114642341077028,107100919824457,10067539787811,142526348542049,176482355920962,220186867302530,176064131304461,149848322023457,80553202319490,144186399555744,40737849221160,154258250924610,149572374593665,84164388847808,220217066225793,246708827160705,114767431797773,178271782258761,44398691829833,153987668074593,220217066201121,176482353954884,176094196793866,150102664691778,149576732540994,107907329065092,143099823130664,246738892621322,145462158459072,211666726045764,77120500015170,81535797567554,211692495718466]
private def sixWordsP7 : Array Nat := #[211675315847234,73154031257102,75462642647106,11443003066408,11684460758566,11321739313730,145298846548128,176482354209320,150094074740802,176508124267018,145962322362946,75592506541188,39642649337896,40270192182404,178707147268136,145290223059104,82224070263940,42477805379744,211692496355850,145962320792650,83752065828390,11167051317408,41824429826152,41962405650536,73394020156034,143220019331264,15719785857216,108200427290760,145298846417056,176508128206888,246464014483592,41841676804136,41841605484584,41841639039016,145427664502976,11158432008296,15960308189320,153991958888578,42202923303104,114771189958666,114676835024932,149705516516902,40183781662760,75592506540674,84164388864192,83623216816226,44401909173262,154086315950240,15960207524482,42348486591106,44135621199886,143220017728588,73143326883908,72627930808388,83606034858050,114771727092746,150094075005962,211666725912586,143625860155432,108079765266468,42357076526212,48542257646606,211666725914690,176508124013096]
private def sixWordsP8 : Array Nat := #[176508124274732,147394788491394,15685293974114,147935954370690,74826989592674,211391311151234,147497869641768,108733011067012,143503489237636,176482353947172,44040729272358,211675315980356,15556474308648,176490943873060,15968797460616,38564529176594,196269268083235,176688513155090,57269429633154,55139360866436,23313420124449,38698226810897,142457623805969,163350491431312,176077284868228,158420204355713,176072754823297,19310449787009,40270158626948,145290491363488,176478058786865,194070244827169,143557135696918,143013822103696,158885872735253,159017145995424,19954989801508,176077017481348,193656317378689,194070244823057,158402957377665,55216905388554,143151833579664]
private def sixWords : Array (Array Nat) := #[sixWordsP0,sixWordsP1,sixWordsP2,sixWordsP3,sixWordsP4,sixWordsP5,sixWordsP6,sixWordsP7,sixWordsP8]
private def sixMenuStartsP0 : Array Nat := #[0,1,17,35,82,114,145,162,193,210,241,258,289,307,355,401,418,449,466,497,513,530,562,596,660,721,737,754,785,801,817,833,850,882,913,930,962,993,1009,1025,1041,1058,1089,1105,1123,1170,1201,1218,1249,1265,1282,1313,1329,1346,1379,1426,1458,1490,1523,1570,1602,1633,1650,1683]
private def sixMenuStartsP1 : Array Nat := #[1730,1761,1778,1811,1857,1873,1889,1907,1954,1988,2050,2082,2115,2162,2196,2259,2308,2369,2388,2449,2467,2514,2549,2629,2706,2739,2787,2834,2866,2897,2913,2931,2977,2994,3025,3041,3058,3091,3138,3169,3186,3218,3249,3266,3297,3314,3346,3380,3444,3507,3554,3585,3602,3633,3649,3665,3684,3746,3778,3811,3858,3890,3925,4002]
private def sixMenuStartsP2 : Array Nat := #[4034,4066,4098,4130,4161,4177,4194,4226,4258,4290,4324,4387,4433,4450,4484,4546,4577,4594,4626,4658,4690,4725,4802,4834,4866,4898,4930,4962,4994,5027,5075,5127,5233,5251,5298,5333,5410,5442,5474,5506,5539,5586,5622,5715,5764,5825,5842,5875,5921,5939,5987,6036,6099,6146,6177,6197,6274,6307,6355,6402,6434,6467,6515,6563]
private def sixMenuStartsP3 : Array Nat := #[6610,6643,6690,6723,6770,6803,6852,6917,6994,7027,7074,7105,7121,7139,7185,7201,7218,7250,7283,7331,7378,7411,7457,7474,7505,7521,7540,7605,7683,7730,7762,7795,7841,7857,7874,7905,7923,7971,8018,8051,8098,8132,8195,8245,8323,8369,8387,8435,8489,8628,8690,8726,8819,8867,8913,8931,8979,9026,9057,9073,9092,9154,9187,9233]
private def sixMenuStartsP4 : Array Nat := #[9249,9266,9302,9398,9491,9540,9602,9639,9749,9827,9876,9940,10002,10034,10065,10083,10131,10179,10225,10241,10261,10338,10377,10513,10533,10615,10722,10753,10769,10785,10804,10867,10914,10945,10964,11025,11042,11079,11186,11218,11251,11299,11348,11412,11476,11537,11555,11603,11650,11682,11713,11731,11779,11826,11858,11890,11921,11938,11971,12019,12065,12084,12150,12243]
private def sixMenuStartsP5 : Array Nat := #[12292,12356,12422,12516,12579,12627,12674,12710,12805,12883,12930,12962,12996,13058,13089,13107,13154,13187,13235,13284,13347,13396,13458,13490,13522,13554,13586,13617,13634,13668,13730,13763,13811,13857,13875,13924,13987,14036,14100,14163,14210,14243,14290,14324,14389,14467,14515,14564,14626,14659,14706,14739,14787,14835,14884,14948,15012,15075,15123,15174,15267,15313,15329,15347]
private def sixMenuStartsP6 : Array Nat := #[15394,15427,15475,15524,15588,15652,15716,15780,15844,15905,15922,15954,15988,16050,16081,16097,16116,16179,16228,16290,16321,16338,16371,16417,16435,16482,16515,16563,16610,16642,16674,16706,16737,16753,16770,16802,16834,16866,16897,16914,16948,17009,17028,17089,17105,17122,17156,17217,17234,17265,17281,17298,17330,17361,17377,17393,17410,17441,17458,17491,17538,17570,17601,17620]
private def sixMenuStartsP7 : Array Nat := #[17682,17714,17746,17780,17843,17890,17922,17955,18002,18035,18083,18130,18163,18210,18241,18258,18295,18404,18468,18529,18547,18598,18691,18738,18773,18853,18930,18962,18994,19025,19042,19074,19110,19202,19235,19282,19314,19346,19378,19412,19476,19538,19572,19635,19684,19746,19778,19810,19843,19890,19926,20020,20083,20132,20196,20258,20290,20322,20354,20385,20405,20483,20532,20597]
private def sixMenuStartsP8 : Array Nat := #[20674,20706,20737,20753,20772,20836,20898,20931,20979,21027,21073,21090,21123,21171,21219,21265,21285,21364,21427,21476,21540,21602,21638,21733,21812,21874,21907,21956,22019,22068,22130,22162,22194,22229,22307,22358,22452,22518,22613,22690,22724,22787,22834,22868,22931,22978,23010,23044,23108,23171,23218,23250,23283,23331,23379,23427,23476,23539,23589,23666,23702,23797,23876,23940]
private def sixMenuStartsP9 : Array Nat := #[24003,24054,24147,24196,24261,24340,24403,24450,24483,24531,24578,24611,24661,24740,24806,24901,24983,25090,25121,25139,25187,25241,25381,25463,25571,25618,25652,25714,25747,25796,25861,25939,25992,26114,26147,26198,26291,26342,26435,26483,26535,26644,26710,26803,26850,26888,27013,27095,27204,27269,27350,27445,27528,27651,27703,27811,27863,27969,27988,28051,28098,28130,28162,28200]
private def sixMenuStartsP10 : Array Nat := #[28322,28353,28371,28420,28482,28514,28548,28610,28642,28674,28709,28787,28835,28884,28946,28978,29010,29043,29090,29123,29170,29203,29254,29356,29541,29619,29670,29764,29828,29893,29971,30020,30082,30115,30163,30210,30242,30276,30339,30386,30418,30451,30500,30564,30627,30675,30724,30786,30821,30901,30981,31058,31092,31154,31188,31250,31283,31331,31387,31558,31652,31714,31748,31811]
private def sixMenuStartsP11 : Array Nat := #[31859,31909,31986,32022,32117,32199,32306,32338,32372,32436,32502,32598,32689,32708,32771,32821,32900,32965,33044,33105,33122,33155,33203,33250,33285,33366,33459,33508,33572,33636,33698,33730,33762,33796,33864,33985,34001,34019,34072,34194,34225,34242,34273,34289,34305,34321,34337,34353,34370,34402,34434,34465,34481,34497,34514,34546,34578,34609,34626,34658,34689,34706,34737,34755]
private def sixMenuStartsP12 : Array Nat := #[34801,34817,34834,34865,34882,34914,34946,34978,35009,35027,35075,35122,35156,35217,35235,35283,35332,35394,35426,35458,35489,35505,35521,35538,35570,35602,35634,35665,35688,35814,35909,35988,36052,36115,36166,36258,36293,36370,36403,36451,36500,36564,36629,36713,36851,36901,36979,37035,37203,37251,37299,37348,37413,37494,37587,37633,37653,37731,37780,37845,37926,38022,38118,38210]
private def sixMenuStartsP13 : Array Nat := #[38247,38358,38452,38514,38548,38619,38790,38893,39092,39162,39316,39387,39558,39651,39700,39766,39861,39940,40003,40051,40101,40182,40274,40307,40353,40374,40469,40547,40596,40659,40707,40763,40941,41140,41204,41267,41321,41463,41577,41719,41834,41986,42021,42099,42149,42229,42310,42406,42499,42550,42647,42757,42836,42899,42955,43126,43224,43352,43477,43554,43586,43619,43665,43683]
private def sixMenuStartsP14 : Array Nat := #[43733,43811,43858,43890,43922,43956,44017,44036,44102,44194,44226,44259,44307,44357,44435,44482,44516,44580,44644,44706,44738,44770,44803,44851,44898,44929,44946,44979,45026,45058,45090,45121,45138,45170,45202,45235,45281,45298,45331,45379,45427,45474,45506,45537,45554,45586,45621,45698,45732,45794,45828,45891,45938,45971,46019,46068,46132,46195,46242,46275,46323,46370,46405,46482]
private def sixMenuStartsP15 : Array Nat := #[46523,46694,46786,46823,46930,46966,47057,47074,47109,47191,47303,47411,47457,47474,47505,47523,47576,47702,47795,47842,47875,47923,47970,48006,48102,48195,48243,48289,48310,48402,48437,48520,48648,48772,48837,48915,48966,49058,49091,49137,49154,49185,49210,49365,49447,49556,49621,49699,49748,49812,49875,49923,49973,50051,50099,50148,50215,50323,50372,50435,50483,50530,50564,50629]
private def sixMenuStartsP16 : Array Nat := #[50709,50785,50805,50883,50933,51012,51076,51141,51220,51285,51364,51428,51491,51540,51602,51633,51650,51683,51732,51800,51926,52019,52068,52129,52148,52214,52306,52339,52394,52548,52612,52675,52721,52740,52803,52853,52930,52964,53027,53078,53172,53234,53266,53301,53377,53395,53444,53510,53604,53669,53748,53812,53874,53909,53988,54052,54116,54181,54263,54372,54434,54467,54515,54563]
private def sixMenuStartsP17 : Array Nat := #[54611,54659,54707,54756,54818,54850,54882,54914,54947,54994,55027,55074,55106,55138,55173,55250,55282,55314,55347,55394,55426,55460,55522,55554,55586,55620,55685,55765,55845,55922,55954,55990,56082,56116,56179,56229,56306,56339,56387,56435,56484,56550,56643,56691,56740,56804,56867,56916,56979,57026,57058,57090,57125,57202,57234,57268,57330,57362,57403,57573,57655,57764,57830,57922]
private def sixMenuStartsP18 : Array Nat := #[57957,58035,58086,58181,58259,58308,58383,58611,58659,58710,58807,58917,58998,59091,59141,59219,59270,59365,59443,59495,59605,59685,59766,59858,59890,59927,60038,60129,60145,60161,60178,60210,60241,60260,60321,60337,60353,60369,60386,60417,60433,60449,60465,60481,60499,60545,60562,60593,60613,60689,60706,60739,60787,60835,60882,60915,60961,60978,61012,61078,61173,61252,61315,61363]
private def sixMenuStartsP19 : Array Nat := #[61412,61475,61522,61554,61587,61634,61668,61736,61857,61884,62073,62210,62242,62277,62356,62420,62487,62594,62626,62660,62724,62788,62854,62948,63014,63107,63156,63218,63254,63349,63426,63460,63525,63604,63668,63732,63797,63876,63941,64019,64065,64081,64098,64129,64146,64179,64226,64259,64306,64340]
private def sixMenuStarts : Array (Array Nat) := #[sixMenuStartsP0,sixMenuStartsP1,sixMenuStartsP2,sixMenuStartsP3,sixMenuStartsP4,sixMenuStartsP5,sixMenuStartsP6,sixMenuStartsP7,sixMenuStartsP8,sixMenuStartsP9,sixMenuStartsP10,sixMenuStartsP11,sixMenuStartsP12,sixMenuStartsP13,sixMenuStartsP14,sixMenuStartsP15,sixMenuStartsP16,sixMenuStartsP17,sixMenuStartsP18,sixMenuStartsP19]
private def sixMenuWordsP0 : Array Nat := #[80,20,57,69,80,57,80,23,41,70,46,376,378,36,138,23,93,101,380,30,65,119,30,119,382,30,30,383,36,30,65,78,1,1,8,71,78,1,8,111,120,0,2,7,11,11,386,2,139,269,157,137,57,80,137,23,57,41,100,375,24,377,379,81]
private def sixMenuWordsP1 : Array Nat := #[381,110,110,384,385,21,0,1,51,0,390,277,0,184,221,25,4,75,278,0,0,16,0,20,115,0,398,4,191,4,405,0,1,2,2,48,4,78,409,0,8,0,2,48,36,48,4,4,423,36,48,138,33,121,17,3,17,20,21,46,3,21,46,72]
private def sixMenuWordsP2 : Array Nat := #[17,46,20,53,20,47,73,17,20,3,43,69,73,3,43,73,21,46,51,70,24,3,74,85,158,15,21,24,51,15,217,20,21,57,69,181,15,24,72,73,181,47,121,3,17,62,31,46,49,66,82,53,63,31,82,40,62,271,40,26,140,140,26,81]
private def sixMenuWordsP3 : Array Nat := #[122,36,138,141,3,85,74,23,70,46,55,46,142,274,7,7,24,4,183,7,46,72,102,7,51,275,276,7,17,46,24,44,182,4,94,183,51,391,17,19,26,31,1,25,26,221,7,19,49,7,26,17,31,0,1,75,277,278,1,4,184,221,66,112]
private def sixMenuWordsP4 : Array Nat := #[7,66,70,159,142,79,19,95,94,106,4,106,4,222,0,7,70,392,0,7,70,143,7,16,30,54,65,119,100,139,10,7,106,74,222,53,59,59,113,4,113,160,161,185,113,160,4,187,4,87,23,224,4,64,59,161,103,113,20,80,124,114,162,225]
private def sixMenuWordsP5 : Array Nat := #[15,24,44,73,112,115,188,394,7,73,124,73,124,0,24,62,72,137,4,74,0,162,4,114,183,220,7,115,181,44,73,57,69,124,144,163,189,57,124,189,23,41,145,282,397,16,26,20,275,276,53,59,88,227,1,399,400,0,7,61,157,75,279,401]
private def sixMenuWordsP6 : Array Nat := #[7,95,186,7,43,48,57,160,12,144,7,69,161,3,4,57,216,281,20,59,43,57,160,23,41,145,0,72,145,164,283,64,146,158,41,224,30,65,284,3,4,75,144,402,0,36,100,139,12,75,144,165,403,103,227,102,190,404,110,123,166,16,0,53]
private def sixMenuWordsP7 : Array Nat := #[75,2,3,0,2,36,167,0,36,138,4,147,285,23,147,3,4,64,64,23,87,101,44,0,9,63,75,0,7,11,24,66,0,7,114,7,53,0,36,61,407,408,56,28,0,3,86,0,75,114,30,54,65,2,61,2,48,169,2,23,2,36,100,139]
private def sixMenuWordsP8 : Array Nat := #[67,110,123,0,1,2,8,13,0,7,61,170,11,26,89,0,1,287,0,1,2,7,11,20,24,26,66,0,1,2,14,2,11,0,1,2,8,116,288,1,2,11,0,1,5,14,0,2,5,8,116,228,116,143,116,192,1,8,120,229,8,410,36,411]
private def sixMenuWordsP9 : Array Nat := #[412,71,52,11,48,0,2,48,61,169,170,0,2,48,169,170,289,228,290,413,1,8,14,230,11,36,61,157,169,170,193,291,292,1,2,3,8,120,3,111,120,1,3,8,229,8,52,414,415,8,52,36,293,230,11,36,61,2,7,11,2,11,294,95]
private def sixMenuWordsP10 : Array Nat := #[48,0,3,141,167,417,48,193,0,2,3,11,167,193,194,291,418,12,0,48,138,141,167,0,2,11,48,138,167,194,48,294,69,419,420,2,11,36,61,23,78,87,231,421,422,2,23,146,231,295,2,41,2,30,54,65,104,119,296,23,104,4,23,30]
private def sixMenuWordsP11 : Array Nat := #[65,141,57,182,220,30,54,65,284,30,54,65,141,0,3,48,169,146,30,141,194,71,74,165,29,86,71,74,232,2,11,139,30,65,194,196,296,2,28,71,165,298,0,57,71,78,165,2,30,54,61,20,21,43,216,20,21,24,46,72,158,3,20,51]
private def sixMenuWordsP12 : Array Nat := #[20,72,73,74,3,23,53,70,21,24,69,100,158,217,21,41,69,217,3,17,24,20,24,82,66,270,24,49,62,82,86,218,1,33,54,82,86,1,33,53,82,86,53,85,20,24,140,387,20,122,219,54,70,220,85,158,20,86,272,72,81,218,82,272]
private def sixMenuWordsP13 : Array Nat := #[273,388,74,81,389,24,44,46,72,4,182,17,102,51,142,44,102,51,123,19,49,112,16,17,49,72,16,51,16,51,159,16,51,110,273,61,185,186,59,160,223,393,59,64,103,4,59,87,187,59,64,103,113,64,100,161,161,224,80,162,188,80,225,124]
private def sixMenuWordsP14 : Array Nat := #[137,162,271,24,33,124,137,188,20,73,80,20,80,101,20,26,93,225,20,73,4,20,73,20,184,157,279,280,57,226,281,145,163,164,46,137,395,396,51,57,162,164,23,57,70,114,74,85,146,21,115,181,8,21,36,144,146,188,8,21,142,280,185,21]
private def sixMenuWordsP15 : Array Nat := #[216,226,88,223,4,145,164,87,164,187,20,72,163,283,16,51,144,282,16,41,51,159,16,51,102,110,4,59,103,227,69,100,142,159,100,41,69,69,185,54,75,86,191,30,191,59,223,30,187,285,286,23,87,147,54,87,147,182,64,103,103,64,100,20]
private def sixMenuWordsP16 : Array Nat := #[26,107,406,20,26,93,1,2,30,75,191,82,86,163,123,168,30,78,71,110,53,78,8,123,36,289,48,416,292,293,117,119,231,23,145,30,87,147,222,119,2,30,104,232,117,54,30,195,2,23,104,232,195,72,163,297,197,2,195,2,104,49,62,37]
private def sixMenuWordsP17 : Array Nat := #[1,49,76,1,7,37,44,68,17,424,0,25,89,0,25,70,90,0,1,0,26,2,4,0,25,31,90,0,25,44,4,8,7,15,0,1,20,17,198,3,12,43,4,64,302,90,426,0,2,8,2,12,67,11,26,0,1,2,7,11,14,28,7,8]
private def sixMenuWordsP18 : Array Nat := #[11,53,0,2,3,12,228,1,56,120,0,2,7,11,14,61,1,7,67,12,43,0,2,3,11,12,0,11,52,67,149,3,12,4,236,295,432,104,0,67,0,41,2,11,54,65,119,196,4,10,71,78,79,0,298,15,197,17,21,1,3,3,17,25]
private def sixMenuWordsP19 : Array Nat := #[62,3,15,33,49,8,53,1,3,56,76,2,3,52,1,8,14,56,25,125,17,62,3,43,3,25,62,46,49,1,17,44,51,77,96,1,46,77,96,1,17,44,1,7,96,166,17,19,31,89,31,89,19,49,19,70,10,44,77,19,25,26,31,51]
private def sixMenuWordsP20 : Array Nat := #[26,77,299,10,16,26,89,8,10,16,25,44,95,96,7,49,300,90,0,7,19,49,0,1,2,7,10,29,0,7,300,10,55,233,0,10,49,29,10,16,0,10,301,4,10,44,1,4,79,148,0,7,19,49,55,24,44,89,115,24,68,89,0,24]
private def sixMenuWordsP21 : Array Nat := #[62,115,24,62,68,234,89,234,1,3,17,20,77,96,3,15,16,24,72,15,16,17,26,17,26,1,77,96,1,3,17,20,1,14,83,0,1,7,96,4,17,192,197,0,166,0,24,62,72,102,0,17,62,14,15,16,24,40,199,15,16,40,199,0]
private def sixMenuWordsP22 : Array Nat := #[7,8,12,24,199,0,7,8,190,199,3,102,12,14,16,190,12,16,190,3,75,0,2,11,53,2,11,168,2,3,1,11,0,3,4,52,1,2,11,83,0,23,41,4,11,11,52,0,8,53,1,2,168,1,8,14,4,25,235,0,2,23,41,3]
private def sixMenuWordsP23 : Array Nat := #[4,25,3,17,19,25,115,18,68,0,1,6,7,63,75,0,5,7,11,24,7,11,66,270,0,3,52,66,3,24,52,0,7,56,76,111,198,11,28,56,0,7,25,31,0,11,19,24,218,3,4,17,25,4,18,79,4,234,3,10,15,0,11,19]
private def sixMenuWordsP24 : Array Nat := #[3,10,1,12,67,6,9,13,56,95,0,2,8,9,0,1,2,7,8,13,1,8,14,56,83,0,1,2,7,8,13,95,1,14,83,0,1,11,0,5,7,0,7,8,11,20,24,26,53,66,0,8,28,53,116,0,1,2,8,28,116,200,1,8]
private def sixMenuWordsP25 : Array Nat := #[53,8,11,0,5,8,14,14,28,8,11,116,1,3,71,88,0,1,2,8,290,1,3,8,3,4,11,12,26,52,66,67,3,52,1,3,14,1,8,14,26,28,66,1,8,200,3,4,11,12,43,67,1,78,83,1,111,306,0,1,2,3,8,56]
private def sixMenuWordsP26 : Array Nat := #[95,1,3,8,111,1,3,14,28,83,307,1,3,52,11,305,0,1,2,3,7,11,14,61,0,1,2,9,186,0,1,2,7,11,14,52,0,1,2,12,2,3,11,12,43,0,2,3,6,12,106,3,11,12,43,52,0,2,3,11,12,98,126,149]
private def sixMenuWordsP27 : Array Nat := #[11,66,76,1,7,11,26,66,88,150,1,3,11,1,3,8,14,304,429,430,431,4,17,31,127,4,31,127,19,31,4,31,4,308,1,2,4,17,19,104,106,127,4,79,309,28,308,433,8,17,67,192,0,125,0,143,12,18,125,127,4,127,4,28]
private def sixMenuWordsP28 : Array Nat := #[0,12,0,125,127,148,235,4,125,127,0,19,64,0,37,236,302,4,37,2,98,5,98,12,19,98,0,434,0,2,12,8,12,4,12,79,0,2,7,41,67,310,0,2,7,10,11,17,19,24,102,297,310,435,0,2,11,54,196,17,26,303,0,2]
private def sixMenuWordsP29 : Array Nat := #[12,18,117,148,0,2,11,28,0,12,14,149,0,2,5,12,149,0,3,14,4,14,98,311,4,14,2,79,311,4,43,69,2,43,4,7,4,14,43,69,2,43,69,3,25,0,11,12,79,98,1,8,28,79,1,3,4,14,0,2,11,4,8,12]
private def sixMenuWordsP30 : Array Nat := #[1,2,56,61,3,76,10,17,24,49,62,1,3,26,54,125,1,3,23,53,125,10,19,10,16,17,49,16,233,16,159,233,299,10,17,16,29,123,0,16,301,3,16,17,20,21,26,44,51,62,72,115,3,4,17,20,44,102,0,2,4,61,3,11]
private def sixMenuWordsP31 : Array Nat := #[0,2,4,54,4,36,52,41,52,168,0,1,4,61,186,3,97,0,1,4,54,235,303,2,4,36,52,64,3,16,17,24,66,89,425,89,101,3,17,1,14,26,71,1,3,4,67,1,4,14,43,61,67,1,14,43,116,288,304,305,1,43,61,427]
private def sixMenuWordsP32 : Array Nat := #[1,98,428,0,3,4,54,67,0,4,54,67,0,2,3,54,104,2,12,104,196,200,25,26,0,1,7,7,25,90,0,15,1,8,83,200,307,0,1,2,7,11,14,0,25,90,2,25,90,312,0,2,79,90,0,2,14,28,4,25,14,79,0,312]
private def sixMenuWordsP33 : Array Nat := #[21,33,57,80,12,21,34,91,201,274,313,314,437,202,6,439,440,0,5,63,84,94,129,152,237,5,112,93,445,446,449,9,317,132,38,63,0,84,130,451,0,9,453,114,454,316,455,81,456,9,42,13,33,57,34,68,436,34,202,34,13,34,151,438]
private def sixMenuWordsP34 : Array Nat := #[313,34,128,315,45,441,42,45,5,35,1,42,42,112,129,442,9,42,238,203,443,130,204,316,444,131,9,42,93,16,35,91,70,85,171,447,171,448,1,33,13,450,5,112,45,22,45,9,452,9,318,13,34,319,6,18,81,93,101,122,245,494,5,6]
private def sixMenuWordsP35 : Array Nat := #[7,132,210,317,0,5,9,14,22,1,9,10,45,33,42,153,322,172,239,323,133,140,154,239,240,324,108,154,108,140,149,172,241,133,241,133,140,154,21,33,121,33,91,327,457,34,39,150,243,21,34,35,39,243,21,34,35,91,150,201,314,458,459,21]
private def sixMenuWordsP36 : Array Nat := #[34,35,14,21,51,94,97,14,21,94,14,47,68,73,121,201,206,243,327,460,461,47,68,108,3,21,91,21,84,173,21,34,39,47,3,47,84,94,463,3,35,39,84,174,330,55,76,331,151,3,6,105,201,464,92,98,155,6,98,202,466,3,6,47]
private def sixMenuWordsP37 : Array Nat := #[92,121,3,6,12,35,88,155,3,6,21,105,128,467,3,6,35,39,128,315,107,131,1,6,8,10,13,47,134,3,6,33,35,63,77,33,35,63,77,131,333,6,82,107,131,0,1,9,12,33,35,63,107,204,207,333,1,6,33,35,38,63,0,1]
private def sixMenuWordsP38 : Array Nat := #[5,9,63,77,84,94,109,129,130,152,469,1,3,9,94,1,5,33,38,63,109,132,206,339,475,3,38,63,339,33,34,35,39,84,88,94,155,175,249,338,6,9,12,38,248,340,1,38,340,0,3,5,6,3,6,9,38,245,337,3,6,39,128,155]
private def sixMenuWordsP39 : Array Nat := #[1,9,55,77,38,43,63,34,35,39,1,33,35,38,39,8,21,45,85,91,250,68,92,334,478,479,18,5,10,16,97,108,109,33,42,105,134,177,1,10,77,133,165,175,241,12,42,246,12,109,237,3,14,37,43,44,74,84,85,94,133,154,1,8]
private def sixMenuWordsP40 : Array Nat := #[9,10,14,16,18,22,44,56,84,109,129,0,2,13,236,33,105,252,342,1,10,45,1,6,33,35,38,39,63,219,343,6,8,21,45,91,105,253,1,6,8,10,13,47,173,252,253,1,8,28,97,126,487,488,9,10,12,14,22,28,56,97,126,173]
private def sixMenuWordsP41 : Array Nat := #[238,336,1,9,10,14,490,3,13,16,6,18,22,47,134,1,6,8,13,16,5,16,71,88,123,150,1,38,39,175,219,491,6,47,134,8,9,10,45,108,492,6,10,13,14,18,22,28,3,6,81,242,329,3,6,112,121,9,16,177,1,6,9,10]
private def sixMenuWordsP42 : Array Nat := #[14,22,56,94,96,209,344,6,10,18,22,47,134,3,6,47,81,122,134,251,493,6,9,10,13,18,22,81,122,10,22,28,108,495,5,202,5,68,5,35,345,6,1,19,496,0,7,38,132,497,5,38,248,19,38,128,254,0,5,8,13,18,38,498]
private def sixMenuWordsP43 : Array Nat := #[6,14,99,178,6,13,14,18,68,499,255,346,99,210,5,13,500,5,37,74,5,9,19,96,501,7,178,210,5,18,5,10,18,56,7,8,13,99,8,13,18,198,2,16,5,6,6,99,5,6,13,99,132,178,5,99,99,99,132,7,99,178,5,13]
private def sixMenuWordsP44 : Array Nat := #[16,88,0,254,68,13,68,6,13,13,18,502,503,504,247,11,176,11,12,97,12,126,505,11,12,28,28,97,5,9,152,10,18,1,19,0,5,7,9,19,130,208,5,7,19,130,19,63,0,5,84,507,5,6,9,5,109,6,9,16,10,14,22,0]
private def sixMenuWordsP45 : Array Nat := #[1,5,255,0,5,10,18,2,16,22,1,5,5,10,18,8,28,63,8,13,0,5,19,44,74,2,37,0,5,10,13,18,76,148,211,510,511,512,0,5,8,10,13,348,10,342,1,3,6,33,35,38,39,6,513,0,7,9,38,206,514,35,9,19]
private def sixMenuWordsP46 : Array Nat := #[0,3,5,6,256,3,6,8,21,45,91,153,1,6,8,10,13,47,322,2,9,16,350,256,343,515,0,7,176,0,7,8,9,13,178,351,516,0,9,12,13,28,517,5,6,256,9,28,5,13,68,5,6,28,0,111,3,6,9,22,112,177,14,22]
private def sixMenuWordsP47 : Array Nat := #[33,35,38,244,13,107,519,3,6,521,22,3,6,81,93,101,122,211,522,22,28,129,152,523,0,5,10,18,37,56,211,347,0,8,13,18,28,76,99,210,5,6,18,68,0,5,19,74,75,5,75,114,0,5,7,19,75,114,353,524,5,208,354,92]
private def sixMenuWordsP48 : Array Nat := #[3,6,209,1,6,8,10,13,22,47,56,173,253,0,9,13,28,56,5,6,9,11,13,28,209,2,6,16,91,2,6,16,95,525,2,16,355,0,2,13,526,2,5,43,348,0,2,149,1,33,107,37,85,205,320,321,6,45,153,9,42,320,10,37]
private def sixMenuWordsP49 : Array Nat := #[153,321,71,108,133,154,239,240,323,172,240,324,107,242,325,326,37,85,205,38,39,47,34,47,21,34,47,244,14,21,35,43,51,21,35,39,47,328,329,21,35,37,84,171,21,35,173,21,34,35,39,55,21,35,330,462,38,39,151,174,6,8,21,55]
private def sixMenuWordsP50 : Array Nat := #[151,13,34,151,331,13,18,39,55,174,42,98,105,133,12,34,55,465,37,42,105,34,39,55,128,13,19,332,3,334,5,33,175,35,39,63,175,0,12,129,155,207,245,246,468,12,109,152,203,207,246,9,33,42,1,9,33,42,335,1,33,37,336,3]
private def sixMenuWordsP51 : Array Nat := #[130,203,204,208,247,131,208,130,203,204,5,12,128,132,155,248,337,470,471,472,12,109,206,473,35,38,39,82,38,39,338,474,38,151,174,476,82,176,249,38,39,131,174,477,249,332,34,38,39,82,9,42,172,9,10,37,42,205,250,13,34,39,55,5]
private def sixMenuWordsP52 : Array Nat := #[341,108,251,16,76,251,480,481,108,1,42,341,10,37,42,105,129,154,207,237,482,483,37,84,85,171,44,64,84,85,171,9,42,238,484,1,8,35,91,9,91,9,10,37,42,105,13,39,55,328,1,10,76,242,76,335,485,486,10,18,37,153,489,9]
private def sixMenuWordsP53 : Array Nat := #[10,37,42,81,105,172,1,325,326,344,34,345,8,13,18,2,13,18,10,45,96,2,13,34,13,34,346,13,34,254,12,28,126,176,1,506,14,77,10,45,45,508,10,18,45,16,77,18,255,347,45,509,8,349,6,349,9,10,42,153,350,6,189,9]
private def sixMenuWordsP54 : Array Nat := #[176,6,226,9,318,351,22,518,189,352,14,22,107,520,13,38,73,93,22,73,13,38,198,319,1,10,33,252,353,18,131,211,352,354,1,10,33,76,209,5,16,43,150,1,9,55,88,97,126,1,9,2,6,9,13,6,9,13,6,18,22,76,92,18]
private def sixMenuWordsP55 : Array Nat := #[22,5,6,7,5,6,18,3,5,11,1,5,7,22,0,5,10,18,37,56,3,5,7,0,3,5,5,6,18,76,0,5,14,22,0,5,6,0,5,22,56,2,6,16,2,5,37,92,92,257,1,3,6,37,257,9,13,18,37,2,3,76,88,22]
private def sixMenuWordsP56 : Array Nat := #[55,12,22,1,3,8,9,12,14,22,37,43,91,148,1,6,8,9,13,9,37,55,88,97,106,150,6,9,12,13,3,6,18,22,37,55,18,19,6,13,14,19,95,5,14,148,7,12,13,18,19,55,5,6,12,13,18,1,5,92,5,10,16,19]
private def sixMenuWordsP57 : Array Nat := #[7,8,9,10,14,16,18,19,22,45,92,95,96,109,355,10,106,257,0,5,9,1,9,22,45,92,106,0,1,7,16,19,55,126,5,9,10,19,92,3,6,8,14,19,95,0,5,14,0,7,12,19,55,5,12,97,3,6,10,14,19,28,6,10]
private def sixMenuWordsP58 : Array Nat := #[14,28,56,0,5,28,1,3,6,18,19,22,177,6,10,22,28,177,0,3,5,6,18,0,5,7,14,19,22,5,22,6,22,0,1,5,7,10,18,19,0,5,6,7,19,22,356,60,32,32,357,358,532,27,359,360,533,534,58,535,357,527,60,135]
private def sixMenuWordsP59 : Array Nat := #[156,258,528,529,259,260,530,531,362,368,369,358,27,58,136,265,545,268,27,60,27,31,60,60,83,118,27,50,118,27,261,27,31,261,50,27,50,32,60,262,361,58,83,135,212,262,263,32,58,60,212,361,32,58,118,263,17,135,179,17,60,362,32,58]
private def sixMenuWordsP60 : Array Nat := #[60,179,17,32,60,27,32,32,363,27,58,180,32,58,17,60,83,258,27,60,135,156,213,266,267,536,306,50,58,60,118,179,180,212,213,359,360,365,541,17,50,58,83,179,180,267,365,367,50,370,27,58,27,31,136,371,544,27,58,136,264,27,213,267]
private def sixMenuWordsP61 : Array Nat := #[546,27,50,118,213,264,372,549,32,268,50,373,32,50,58,551,32,60,117,118,32,50,117,286,60,118,135,212,261,264,60,135,136,179,17,60,118,262,263,363,58,83,258,27,50,58,265,50,58,50,260,266,364,537,538,180,260,265,539,540,50,366,180,266]
private def sixMenuWordsP62 : Array Nat := #[364,366,32,50,117,369,542,50,368,370,543,50,58,117,136,50,58,136,547,27,50,136,156,548,50,156,371,372,50,259,268,373,550,83,367,552,374,229,374,553,214,214,554,15,29,215,15,29,15,29,40,29,40,15,29,40,215]
private def sixMenuWords : Array (Array Nat) := #[sixMenuWordsP0,sixMenuWordsP1,sixMenuWordsP2,sixMenuWordsP3,sixMenuWordsP4,sixMenuWordsP5,sixMenuWordsP6,sixMenuWordsP7,sixMenuWordsP8,sixMenuWordsP9,sixMenuWordsP10,sixMenuWordsP11,sixMenuWordsP12,sixMenuWordsP13,sixMenuWordsP14,sixMenuWordsP15,sixMenuWordsP16,sixMenuWordsP17,sixMenuWordsP18,sixMenuWordsP19,sixMenuWordsP20,sixMenuWordsP21,sixMenuWordsP22,sixMenuWordsP23,sixMenuWordsP24,sixMenuWordsP25,sixMenuWordsP26,sixMenuWordsP27,sixMenuWordsP28,sixMenuWordsP29,sixMenuWordsP30,sixMenuWordsP31,sixMenuWordsP32,sixMenuWordsP33,sixMenuWordsP34,sixMenuWordsP35,sixMenuWordsP36,sixMenuWordsP37,sixMenuWordsP38,sixMenuWordsP39,sixMenuWordsP40,sixMenuWordsP41,sixMenuWordsP42,sixMenuWordsP43,sixMenuWordsP44,sixMenuWordsP45,sixMenuWordsP46,sixMenuWordsP47,sixMenuWordsP48,sixMenuWordsP49,sixMenuWordsP50,sixMenuWordsP51,sixMenuWordsP52,sixMenuWordsP53,sixMenuWordsP54,sixMenuWordsP55,sixMenuWordsP56,sixMenuWordsP57,sixMenuWordsP58,sixMenuWordsP59,sixMenuWordsP60,sixMenuWordsP61,sixMenuWordsP62]
private def sixMenuAtP0 : Array Nat := #[0,1,2,3,4,5,0,0,0,0,6,0,0,7,0,0,0,0,8,0,0,9,0,0,0,0,0,10,0,0,11,12,0,0,0,13,0,0,0,0,0,0,0,0,0,14,0,0,0,0,0,15,16,10,10,0,0,0,0,0,0,0,10,17]
private def sixMenuAtP1 : Array Nat := #[17,0,0,0,0,0,17,18,0,0,0,19,0,0,20,21,0,0,22,0,23,0,0,24,25,0,0,0,26,0,0,0,0,0,0,0,0,0,27,0,28,0,0,0,29,4,30,31,32,33,0,0,0,34,35,2,0,36,37,38,0,0,0,0]
private def sixMenuAtP2 : Array Nat := #[0,39,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,40,0,41,0,0,0,0,0,19,0,0,42,0,0,15,15,29,15,15,0,43,20,0,0,44,45,46,0,47,48,49,50,51,0,0,52,53,0,17,54,0,0,55]
private def sixMenuAtP3 : Array Nat := #[56,0,0,57,0,58,59,60,0,61,62,0,0,0,0,63,0,0,0,64,0,65,65,66,0,0,0,0,0,67,0,0,68,69,70,71,72,0,73,74,75,76,77,78,79,80,5,0,81,82,0,83,83,0,0,0,84,70,81,85,86,87,0,88]
private def sixMenuAtP4 : Array Nat := #[0,89,90,91,92,0,90,0,0,0,0,0,93,0,94,95,96,0,97,98,99,20,0,100,0,101,99,0,0,0,0,6,0,0,102,103,104,0,93,0,0,0,100,0,0,0,0,0,0,0,0,0,0,0,105,106,0,106,106,0,0,0,0,0]
private def sixMenuAtP5 : Array Nat := #[0,0,107,0,0,0,0,0,108,109,108,81,0,0,110,0,0,0,0,111,112,0,113,6,0,0,0,0,0,0,114,114,0,0,0,0,0,115,116,81,117,65,118,119,81,0,81,0,0,120,121,108,0,52,122,11,123,124,93,125,0,52,0,0]
private def sixMenuAtP6 : Array Nat := #[0,126,127,20,128,0,52,0,129,130,0,0,93,0,0,0,0,0,0,131,0,0,0,0,0,132,133,0,0,0,0,134,0,0,0,0,0,52,52,0,0,0,0,0,0,0,0,0,135,0,106,108,108,0,108,52,0,0,0,0,0,0,0,136]
private def sixMenuAtP7 : Array Nat := #[137,138,0,139,0,52,0,140,141,108,108,10,10,0,108,133,0,142,108,20,0,0,0,0,0,0,0,130,0,0,0,0,0,0,0,0,143,52,0,0,0,0,0,0,0,144,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,52]
private def sixMenuAtP8 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,145,103,146,0,0,0,0,0,0,0,0,0,81,0,147,148,148,149,150,151,0,0,0,152,153,154,0,0,0,0,0,0,0,155,156,156,0,0,157,158,159,11,0]
private def sixMenuAtP9 : Array Nat := #[0,2,160,0,161,162,65,0,0,163,164,0,165,0,0,166,0,167,0,0,168,169,0,52,0,77,170,171,172,0,99,173,0,0,0,132,174,0,0,0,52,52,0,52,0,175,0,2,176,177,0,0,0,52,178,0,179,180,181,182,183,184,185,186]
private def sixMenuAtP10 : Array Nat := #[187,188,0,189,152,0,0,190,0,0,0,0,0,0,191,192,0,0,0,0,0,188,193,194,34,10,0,0,0,99,0,195,0,196,83,0,0,0,0,0,0,197,198,199,200,0,201,202,203,0,0,0,0,0,0,0,52,0,0,0,0,204,0,0]
private def sixMenuAtP11 : Array Nat := #[0,99,0,0,0,205,206,196,0,52,65,207,0,208,209,10,0,0,0,0,0,0,0,58,210,0,211,212,0,152,0,0,213,214,0,214,0,215,0,34,0,0,0,0,0,0,0,0,0,0,0,0,216,11,0,0,0,217,0,0,218,52,108,0]
private def sixMenuAtP12 : Array Nat := #[219,220,108,221,52,0,0,222,0,0,223,224,225,0,52,0,0,65,0,0,0,0,0,226,196,227,0,0,228,0,52,0,0,0,229,0,0,0,0,0,0,0,0,0,52,0,0,0,0,0,0,0,0,0,230,0,206,231,0,0,206,0,10,0]
private def sixMenuAtP13 : Array Nat := #[0,0,0,0,0,0,34,34,232,18,0,0,18,0,0,0,0,0,0,0,0,0,206,233,206,0,234,0,0,0,235,236,0,0,20,237,0,0,0,0,206,206,238,0,0,0,0,0,239,0,239,0,0,0,52,0,240,241,20,242,243,20,244,208]
private def sixMenuAtP14 : Array Nat := #[245,246,247,0,140,248,93,249,250,21,20,20,251,25,22,176,0,20,0,0,0,0,96,252,253,64,254,255,256,251,257,206,258,52,259,0,208,260,261,262,21,0,263,0,23,264,265,266,267,268,0,0,269,270,0,271,272,0,24,273,24,0,274,0]
private def sixMenuAtP15 : Array Nat := #[275,276,25,25,64,277,17,278,279,275,280,64,277,17,281,282,275,0,0,0,283,25,284,0,255,256,0,285,270,286,64,207,265,268,152,287,0,288,0,0,0,0,0,0,0,0,289,10,0,0,290,0,0,0,291,292,206,0,0,0,0,0,0,0]
private def sixMenuAtP16 : Array Nat := #[293,294,0,0,0,295,65,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,296,52,49,229,65,297,298,0,52,0,299,300]
private def sixMenuAtP17 : Array Nat := #[0,196,10,10,18,0,301,302,0,52,303,0,0,0,304,0,0,34,34,208,0,52,305,0,0,0,0,0,0,27,306,307,222,308,17,229,309,310,10,0,311,0,0,0,22,312,313,0,0,0,0,314,0,0,0,0,206,0,0,0,0,0,0,0]
private def sixMenuAtP18 : Array Nat := #[0,0,0,0,0,52,0,0,0,0,0,0,0,0,52,315,52,0,60,316,317,318,319,320,321,322,323,324,325,326,327,68,328,329,133,330,331,332,333,0,0,334,2,104,335,336,337,338,339,340,341,342,343,118,344,345,346,0,106,0,43,0,0,347]
private def sixMenuAtP19 : Array Nat := #[0,348,0,0,0,0,0,0,0,0,349,0,0,343,350,351,352,53,353,0,0,354,355,356,357,358,358,359,360,361,362,363,364,365,366,367,368,2,369,370,110,371,372,373,374,375,376,1,377,378,379,380,381,382,383,384,385,386,387,388,389,390,204,391]
private def sixMenuAtP20 : Array Nat := #[392,393,394,34,0,395,0,0,207,227,396,227,25,0,0,0,0,0,0,0,397,227,0,0,176,0,398,398,0,0,0,398,0,399,400,401,402,398,403,404,405,34,0,0,406,407,408,409,2,370,0,0,410,330,411,0,412,0,413,15,40,393,0,0]
private def sixMenuAtP21 : Array Nat := #[0,0,237,0,414,0,2,0,0,0,415,0,398,0,416,417,279,0,279,418,0,0,0,415,275,419,420,0,0,421,422,423,401,424,10,15,10,10,301,425,0,0,426,427,428,429,15,15,430,431,0,15,432,0,0,214,0,0,207,103,0,404,433,434]
private def sixMenuAtP22 : Array Nat := #[0,0,431,435,436,0,0,0,0,0,0,0,0,43,0,106,0,0,70,0,0,0,437,438,0,0,0,439,440,144,0,0,0,0,144,0,441,0,0,44,203,442,443,217,444,437,0,445,446,93,49,0,0,0,0,0,52,0,108,0,437,0,0,0]
private def sixMenuAtP23 : Array Nat := #[65,0,0,447,448,0,449,93,450,108,0,0,0,204,204,0,0,0,0,0,204,0,0,93,0,0,0,52,0,20,0,0,0,0,0,451,452,437,453,0,0,0,144,144,204,0,0,0,0,0,0,0,0,442,52,0,0,0,454,0,0,0,0,0]
private def sixMenuAtP24 : Array Nat := #[0,52,52,0,455,0,0,456,457,207,0,0,0,0,52,52,65,0,83,83,0,0,0,0,0,0,31,0,0,0,0,0,0,52,0,0,0,438,99,0,0,65,0,0,0,65,0,0,0,0,0,0,0,0,0,0,0,0,0,0,65,0,0,0]
private def sixMenuAtP25 : Array Nat := #[458,127,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,216,0,0,448,65,0,0,445,459,0,0,0,0,0,0,0,0,0,0,0,0,0,52,0,0,460,460,409,461,0,0,65,65,0,0,0,208,0,0,0,462,0,0,0,206,462]
private def sixMenuAtP26 : Array Nat := #[0,0,0,0,0,99,463,0,99,62,464,465,0,0,0,52,206,0,0,0,0,0,0,0,0,0,0,460,466,0,467,0,20,0,0,0,0,468,416,0,0,0,0,0,0,0,0,0,0,469,470,471,472,99,473,0,62,0,474,204,0,127,0,0]
private def sixMenuAtP27 : Array Nat := #[0,0,0,0,475,0,0,0,476,0,93,65,65,477,477,65,65,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,93,0,0,0,0,0,49,0,0,0,0,0,65,0,0,0,0,0,0,0,0,0,225,0,0,0,0,0,0]
private def sixMenuAtP28 : Array Nat := #[0,0,0,0,0,83,0,0,0,0,0,474,0,0,0,478,479,0,0,480,52,481,0,0,0,0,0,0,482,0,0,0,0,0,483,0,0,0,0,0,0,0,0,0,0,0,484,0,0,52,450,485,0,486,487,438,488,0,489,490,491,207,492,493]
private def sixMenuAtP29 : Array Nat := #[49,5,49,494,495,496,0,0,83,0,497,497,0,498,52,499,500,52,20,501,106,347,502,121,503,0,504,0,0,125,20,503,505,506,144,0,0,507,508,509,0,510,93,0,511,506,0,512,0,246,0,0,0,0,52,20,0,20,497,513,0,514,0,65]
private def sixMenuAtP30 : Array Nat := #[49,52,515,516,0,517,127,93,20,0,52,518,0,515,0,0,0,0,519,520,124,0,0,0,521,144,522,523,0,524,0,0,0,0,0,0,0,0,0,0,0,0,0,93,0,0,20,525,217,246,52,52,127,108,0,526,0,0,527,0,65,0,439,347]
private def sixMenuAtP31 : Array Nat := #[528,0,65,0,81,529,530,0,531,532,217,533,70,70,0,534,0,535,536,537,52,52,538,539,52,540,541,0,0,542,543,0,0,0,544,0,203,545,52,0,0,546,546,65,0,0,547,548,549,550,551,552,553,0,537,52,0,83,0,52,0,0,554,196]
private def sixMenuAtP32 : Array Nat := #[65,207,0,555,556,557,558,559,207,560,0,561,0,65,196,0,562,0,52,0,0,563,207,25,0,0,564,565,486,486,559,207,566,0,567,568,49,0,65,569,0,569,0,52,0,0,0,256,207,207,0,206,49,570,0,571,0,52,572,130,573,574,108,20]
private def sixMenuAtP33 : Array Nat := #[52,52,575,576,577,0,578,0,0,579,580,65,581,0,52,515,0,52,65,0,0,52,52,81,0,582,65,583,0,584,585,586,0,0,0,0,206,0,20,20,409,416,0,0,0,208,450,0,52,0,0,208,450,0,52,0,206,206,461,462,587,206,588,589]
private def sixMenuAtP34 : Array Nat := #[590,591,592,204,558,558,593,594,25,99,595,99,0,596,596,206,52,597,598,25,599,600,601,52,602,603,247,604,0,605,606,607,608,609,610,611,612,613,495,20,603,52,58,25,25,614,615,616,617,618,619,207,607,566,558,620,0,621,622,623,624,625,279,626]
private def sixMenuAtP35 : Array Nat := #[627,474,207,628,629,630,631,632,207,207,28,633,634,635,636,637,638,93,639,640,136,0,0,0,641,0,0,0,642,0,0,434,0,643,0,0,0,0,0,0,0,93,0,0,0,416,0,0,0,0,0,0,0,0,83,0,0,93,0,52,644,645,49,646]
private def sixMenuAtP36 : Array Nat := #[647,648,0,52,649,49,52,0,645,49,650,651,208,0,52,0,49,52,652,653,654,196,0,52,49,140,0,279,655,655,0,656,657,52,658,659,65,649,660,52,661,662,663,568,0,208,52,0,208,0,0,0,0,664,665,666,667,562,226,668,207,669,0,52]
private def sixMenuAtP37 : Array Nat := #[670,65,133,0,671,672,673,0,283,674,675,65,676,65,0,677,672,678,569,679,0,52,52,0,52,0,680,0,52,0,0,0,681,0,682,0,0,672,593,0,683,52,206,684,0,0,83,83,0,0,0,0,0,0,0,52,52,206,659,450,685,686,687,688]
private def sixMenuAtP38 : Array Nat := #[689,690,0,691,692,437,693,694,695,696,697,698,699,700,701,562,702,703,704,705,706,154,707,708,704,709,710,711,446,409,712,20,20,713,486,20,20,714,715,716,717,718,719,720,721,722,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP39 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP40 : Array Nat := #[0,0,0,0,0,723,724,0,20,515,725,0,99,0,0,20,726,0,0,0,0,0,52,0,0,0,0,65,0,0,0,0,65,0,0,0,0,0,442,0,445,0,0,727,0,0,0,409,0,0,62,52,0,0,0,58,0,728,20,0,0,729,20,0]
private def sixMenuAtP41 : Array Nat := #[0,0,0,0,0,641,0,0,0,0,0,0,0,0,0,0,0,730,730,731,732,733,684,450,734,65,52,735,246,736,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,737,738,739,740,741]
private def sixMenuAtP42 : Array Nat := #[207,0,742,743,744,745,0,0,0,0,746,747,748,0,749,0,750,0,0,0,0,0,0,0,747,751,752,747,753,754,747,0,0,755,756,757,758,0,759,747,760,0,0,0,0,761,0,762,0,1,0,763,764,0,765,766,0,0,0,767,0,768,769,770]
private def sixMenuAtP43 : Array Nat := #[771,772,773,0,0,0,0,774,775,776,777,0,778,760,0,779,780,0,781,782,0,783,784,785,786,787,0,0,788,747,789,790,791,792,793,794,795,0,0,0,0,796,797,798,0,0,0,0,0,0,0,0,0,0,0,0,0,0,207,207,799,800,801,802]
private def sixMenuAtP44 : Array Nat := #[803,804,805,806,807,808,809,810,811,812,813,814,815,816,817,818,819,820,821,822,823,824,825,826,827,828,829,819,827,830,831,832,833,834,835,836,837,838,839,840,841,842,843,844,845,846,847,848,849,850,851,852,853,854,855,856,0,856,857,858,859,860,861,862]
private def sixMenuAtP45 : Array Nat := #[0,0,0,0,0,0,863,864,865,866,0,867,868,869,870,871,872,873,566,874,875,876,877,878,879,38,880,832,881,882,883,884,885,886,887,888,889,890,0,0,891,892,893,788,894,895,896,774,897,52,898,899,900,901,902,903,0,904,905,906,0,907,908,909]
private def sixMenuAtP46 : Array Nat := #[910,0,911,912,206,894,894,0,894,894,913,914,915,916,917,918,919,920,921,922,923,917,0,0,924,571,761,925,926,927,928,894,929,930,0,0,0,0,0,0,0,0,0,0,0,931,932,0,0,0,0,933,934,935,0,936,936,523,788,788,0,788,788,937]
private def sixMenuAtP47 : Array Nat := #[934,788,0,788,0,0,936,788,938,939,940,941,942,747,20,943,944,945,946,947,448,948,20,747,799,0,0,0,949,0,950,951,952,940,953,954,938,955,956,957,958,959,960,961,962,963,0,964,965,966,788,52,967,968,969,970,971,900,900,972,0,973,974,975]
private def sixMenuAtP48 : Array Nat := #[976,977,953,978,916,938,0,979,925,52,52,52,980,981,982,0,0,0,983,984,985,986,987,988,989,990,0,991,992,993,927,918,994,995,996,20,997,0,894,932,0,998,999,1000,987,0,1001,1002,1003,1004,1005,1006,1007,1008,1009,1010,20,790,747,1011,1012,1013,1014,1015]
private def sixMenuAtP49 : Array Nat := #[1016,1017,1018,1019,1020,819,416,1021,1022,0,1023,1024,1025,1022,1026,1027,1028,1029,1030,1031,1032,1033,0,1034,1035,1036,1037,760,939,1038,1039,1040,1041,786,1042,1043,1044,1045,1046,1047,1048,1049,1050,1011,1051,1052,1053,1054,1055,1056,1057,966,1058,1059,1060,1045,1061,1062,1063,1064,856,1065,1066,1067]
private def sixMenuAtP50 : Array Nat := #[1068,1069,1070,1071,1072,1073,0,1074,1075,1076,1077,1078,1079,1080,1081,1082,1083,1063,1084,750,1085,1086,1087,1088,794,1089,1090,1091,788,20,52,1092,507,1093,507,1094,1095,144,1096,1097,790,1094,1098,1094,1099,1094,1100,1101,1102,1064,1103,1104,1105,1106,1107,1108,1109,1110,1111,1112,1113,1114,1115,1116]
private def sixMenuAtP51 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1117,0,0,1118,0,894,894,1000,0,1119,1120,1121,1122,1123,1124,0,788,1125,894,788,957,761,1126,0,52,1127,1128,0,0,62,1129,144,1130,894,788,62,788,1131,0,0,1132,1133,1134,1135,856,0,1134,1136,1137]
private def sixMenuAtP52 : Array Nat := #[788,0,204,0,1138,987,1139,856,1140,1141,1142,1143,1144,1145,1145,894,1146,1144,1147,1148,987,1149,1141,1150,1141,1151,1152,924,1153,894,1154,918,1155,761,1000,0,936,788,1156,747,1157,144,788,1158,1159,1160,1161,799,1162,938,1163,747,1164,900,1165,894,1166,916,1167,52,1168,1169,1170,1171]
private def sixMenuAtP53 : Array Nat := #[1172,1173,1174,1175,1176,1177,1175,1178,0,0,0,0,0,0,0,0,0,0,0,0,1179,0,1179,1180,0,0,0,0,0,1181,1182,1183,1184,1185,0,93,347,1184,93,1184,1184,1186,1187,427,0,0,1188,0,1189,1190,1191,1190,1192,1193,1194,1195,1191,1184,0,0,0,0,0,1196]
private def sixMenuAtP54 : Array Nat := #[1191,1197,0,1198,0,1199,1181,1181,1181,0,1200,1201,1181,0,0,1202,1203,1204,1205,1181,1206,1184,1207,1208,1209,1181,1210,1211,1212,1213,1184,1214,1215,1216,1217,1184,1218,0,1184,1181,1219,1184,0,1184,0,1220,1221,0,0,1222,1223,1224,1218,1225,1218,1226,93,1208,1227,1181,1218,1181,1181,1228]
private def sixMenuAtP55 : Array Nat := #[1229,1230,1231,1218,1232,1233,1234,1209,1181,1181,1235,1236,1237,1238,1239,1240,1241,1242,1243,1244,1245,1246,1247,1248,1249,1250,1251,1252,1253,1254,0,1184,1184,1181,1181,1218,1218,0,1255,0,1181,1228,1184,1218,0,0,1256,0,0,1257,0,0,0,0,522,0,0,522,0,0,0,0,1258,1259]
private def sixMenuAtP56 : Array Nat := #[0,1260,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,894,0,0,1259,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP57 : Array Nat := #[0,1261,96,0,83,0,0,1262,522,1263,1264,0,1262,1262,522,522,1264,83,522,0,0,522,0,0,0,0,1264,522,0,0,83,83,0,1264,0,1264,0,522,0,83,0,83,0,1259,83,83,83,83,83,83,96,96,522,0,1263,83,96,0,96,0,83,522,1263,0]
private def sixMenuAtP58 : Array Nat := #[0,83,96,83,1195,522,1265,0,0,0,0,0,0,0,83,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1265,0,0,0,0,0,0,1261,0,1263,0,1263,0,522,0,0,0,1263,0]
private def sixMenuAtP59 : Array Nat := #[1263,0,83,0,83,0,83,1262,1263,96,83,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP60 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP61 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP62 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP63 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP64 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP65 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP66 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP67 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,83,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAt : Array (Array Nat) := #[sixMenuAtP0,sixMenuAtP1,sixMenuAtP2,sixMenuAtP3,sixMenuAtP4,sixMenuAtP5,sixMenuAtP6,sixMenuAtP7,sixMenuAtP8,sixMenuAtP9,sixMenuAtP10,sixMenuAtP11,sixMenuAtP12,sixMenuAtP13,sixMenuAtP14,sixMenuAtP15,sixMenuAtP16,sixMenuAtP17,sixMenuAtP18,sixMenuAtP19,sixMenuAtP20,sixMenuAtP21,sixMenuAtP22,sixMenuAtP23,sixMenuAtP24,sixMenuAtP25,sixMenuAtP26,sixMenuAtP27,sixMenuAtP28,sixMenuAtP29,sixMenuAtP30,sixMenuAtP31,sixMenuAtP32,sixMenuAtP33,sixMenuAtP34,sixMenuAtP35,sixMenuAtP36,sixMenuAtP37,sixMenuAtP38,sixMenuAtP39,sixMenuAtP40,sixMenuAtP41,sixMenuAtP42,sixMenuAtP43,sixMenuAtP44,sixMenuAtP45,sixMenuAtP46,sixMenuAtP47,sixMenuAtP48,sixMenuAtP49,sixMenuAtP50,sixMenuAtP51,sixMenuAtP52,sixMenuAtP53,sixMenuAtP54,sixMenuAtP55,sixMenuAtP56,sixMenuAtP57,sixMenuAtP58,sixMenuAtP59,sixMenuAtP60,sixMenuAtP61,sixMenuAtP62,sixMenuAtP63,sixMenuAtP64,sixMenuAtP65,sixMenuAtP66,sixMenuAtP67]
private def atSix (v : Array (Array Nat)) (i : Nat) : Nat := ((v[i/64]?).getD #[])[i%64]?.getD 0
private def sixOffset : Nat → Nat → Nat
  | 239, 6 => 0
  | 239, 7 => 1
  | 239, 8 => 168
  | 239, 9 => 1414
  | 239, 10 => 2478
  | 239, 11 => 2655
  | 239, 12 => 2671
  | 238, 5 => 2672
  | 238, 6 => 2675
  | 238, 7 => 2789
  | 238, 8 => 3264
  | 238, 9 => 3400
  | 238, 10 => 3410
  | 183, 4 => 3411
  | 183, 5 => 3412
  | 183, 6 => 3415
  | 183, 7 => 3457
  | 183, 8 => 3550
  | 183, 9 => 3564
  | 191, 6 => 3565
  | 191, 7 => 3567
  | 191, 8 => 3603
  | 191, 9 => 3719
  | 191, 10 => 3788
  | 191, 11 => 3796
  | 255, 9 => 3797
  | 255, 10 => 3860
  | 255, 11 => 4129
  | 255, 12 => 4308
  | 255, 13 => 4343
  | 255, 14 => 4349
  | _, _ => 0
private def inlineMenu (m k i : Nat) : List Nat :=
  if m == 239 || m == 238 || m == 183 || m == 191 || m == 255 then
    let mnum := atSix sixMenuAt (sixOffset m k+i)
    let offsetCode := atSix sixMenuStarts mnum
    (List.range (offsetCode % 16)).map (fun j => atSix sixWords (atSix sixMenuWords (offsetCode / 16+j)))
  else []

def nodeVerified (g : Forest) (k i : Nat) :=
  let raw := wiresOf g
  let (num,depth,cw,iw,pw,offw,lw,data) := g.levels k
  let (ops,bank,ws) := readNode g k i
  let values := ws.map Prod.fst
  let rules := (forestHints (g.levels k) raw.length i).filterMap (fun (a,b) => buildRule g ops depth bank a b)
  let ls := fun tag query => ((g.index k tag).bind (linkedSet g (k-1))).toList ++ closeSix (targetOf g) (k-1) (inlineMenu g.mask k i) query
  decide values.Nodup && !(values.contains (targetOf g)) &&
    (if k=0 then true else testAll (k,ws.length,ws,preCov g.mode ws,rules,ls) ws)

theorem nodeVerified_sound (g : Forest) (k i : Nat)
    (samples : properPairs (targetOf g) (asRow fun j => (g.samples j).1) (asRow fun j => (g.samples j).2))
    (cols : ∀ ci ∈ g.cols, Slice g.mode (varsX (rawMask g.mask ci)) (targetOf g) (fieldDomain ci.1 ci.2.1) ci.2.2.2.2)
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
  · intro tag query xs hx
    rcases List.mem_append.mp hx with old | extra
    · have e : ((g.index k tag).bind (linkedSet g (k-1)))=some xs := by simpa using old
      obtain ⟨pair,_,h⟩ := Option.bind_eq_some_iff.mp e
      exact linkedSet_sound g _ names (prior (by omega)) h
    · exact closeSix_sound extra g.mode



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
  g.cols.all (fun c => fieldCheck g.mode g.mask c prior) &&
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
      (fun x hx => fieldSound _ prior lower (geometry.1.2 x hx)) geometry.2 (by omega)
    exact block_at (rows 0 hk) i (by omega) (by omega)
  | succ k ih =>
    intro hk i hi
    apply nodeVerified_sound g _ i (chart_pairs geometry.1.1.1 geometry.1.1.2)
      (fun x hx => fieldSound _ prior lower (geometry.1.2 x hx)) geometry.2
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
    (hfl : ∀ tag ys, fl tag=some ys → ∀ query, ∃ xs ∈ c.2.2.2.2.2 tag query, ys=xs.map BitVec.toNat)
    (hi : i<c.2.2.1.length) (hj : j<c.2.2.1.length) (hij : i≠j) (h : linkAt fl (laneOf c) i j op ka kb=true) :
    (c.2.2.2.2.2 (keySet (choiceVal (movedChoice op (contextWire c i) (contextWire c j)) ::
      (delTwo c.2.2.1 (contextWire c i) (contextWire c j) ka kb).map Prod.fst)) (choiceVal (movedChoice op (contextWire c i) (contextWire c j)) ::
      (delTwo c.2.2.1 (contextWire c i) (contextWire c j) ka kb).map Prod.fst)).any (sameWords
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
    obtain ⟨xs,hx,rfl⟩ := hfl t ys hf (choiceVal (movedChoice op a b) :: (delTwo c.2.2.1 a b ka kb).map Prod.fst)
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
    (hfl : ∀ tag ys, fl tag=some ys → ∀ query, ∃ xs ∈ c.2.2.2.2.2 tag query, ys=xs.map BitVec.toNat)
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
    (hfl : ∀ tag ys, fl tag=some ys → ∀ query, ∃ zs ∈ xs[q].2.2.2.2.2 tag query, ys=zs.map BitVec.toNat)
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
    (hfl : ∀ tag ys, fl tag=some ys → ∀ query, ∃ zs ∈ xs[q].2.2.2.2.2 tag query, ys=zs.map BitVec.toNat)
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
    (hfl : ∀ tag ys, fl tag=some ys → ∀ query, ∃ zs ∈ xs[q].2.2.2.2.2 tag query, ys=zs.map BitVec.toNat)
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
  let ls := fun tag query => ((g.index k tag).bind (linkedSet g (k-1))).toList ++ closeSix (targetOf g) (k-1) (inlineMenu g.mask k i) query
  (k,ws.length,ws,preCov g.mode ws,rules,ls)


theorem flOf_ok (g : Forest) (k i tag : Nat) (ys) (h : flOf g k tag=some ys) (query : List Sig) :
    ∃ xs ∈ (contextOf g k i).2.2.2.2.2 tag query, ys=xs.map BitVec.toNat := by
  suffices old : ∃ xs ∈ ((g.index k tag).bind (linkedSet g (k-1))).toList, ys=xs.map BitVec.toNat by
    obtain ⟨xs,mem,eq⟩ := old
    exact ⟨xs,List.mem_append_left _ mem,eq⟩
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
  have hfl : ∀ tag ys, flOf g k tag=some ys → ∀ query, ∃ zs ∈ xs[q].2.2.2.2.2 tag query, ys=zs.map BitVec.toNat := by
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
def K43 := extendKnown K41 5 [(43,[]),(45,[33,83]),(57,[48,65,33]),(141,[33,115,83,101]),(142,[16,32,115,83,101]),(149,[33,115,67,84,101]),(150,[16,32,115,67,84,101]),(163,[115,67,100]),(166,[32,115,67,100]),(178,[16,80,32,115,66,99]),(180,[32,65,115,99]),(184,[48,65,32,114,98]),(195,[16,115,67,101,84]),(197,[32,16,115,67,101,84]),(201,[97,33,115,66,83]),(204,[32,49,113,65,101,84]),(225,[97,33,115,66,67]),(226,[16,80,32,115,66,100,67]),(232,[48,97,32,114,65,66])]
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
def K46 := extendKnown K43 4 [(46,[]),(51,[32,80,67]),(53,[16,32,64,83,48]),(58,[65,82,49,50]),(75,[32,16,97,81]),(78,[33,49,97,81]),(101,[16,98,83,67,66]),(102,[82,99,67]),(106,[81,98,66]),(108,[49,98,81,65,66])]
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
def K139 := extendKnown K46 5 [(139,[]),(147,[67]),(153,[48,65,33]),(154,[48,65,32,33]),(165,[33,83,67]),(170,[16,80,32,66]),(172,[32,49,81,65]),(177,[64,81,33,48,50]),(198,[16,32,99,67,84]),(202,[48,97,32,33,66,84]),(228,[80,97,32,50,65])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V139 : Known true K139 := extend_ok (m:=139) V46 low139 (by decide +kernel)
def g169Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xdf7ec03c3ffe0fbefd,0x80787ffc1f7dfb00f0ff])),(BitVec.ofNat 152 (word80 [0x820404444444210408,0x8888888420810111111]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x1fbf43c3c3fff03f7e,0x878787ffe07efd0f0f0f])),(BitVec.ofNat 152 (word80 [0x40808888888420810,0x11111110841020222222]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xe03fbc03fc3fffc07f,0x7807f87fff80fef00ff0])),(BitVec.ofNat 152 (word80 [0x81011111110841020,0x22222221082040444444]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffc03ffc003fffff80,0x7ff8007fffff00fff000])),(BitVec.ofNat 152 (word80 [0x102022222221082040,0x44444442104080888888]))),(0x0,0x0)]
def g169C : List ColumnInfo := [(1,0,168,0,4),(8,0,161,0,4),(32,0,137,0,4),(128,0,41,0,4)]
def g169A : List (List Nat) := [[],[117],[83],[83,115],[115,83],[115],[48],[48,117],[48,80],[48,80,112],[48,112,80],[48,112],[80,48],[80,48,115],[80],[80,112],[80,115],[80,115,48],[112,48,83],[112,48],[112,80],[112],[112,83,48],[112,83]]
def g169D3 := limbs80 #[#[0x23ea6a1221e12148110,0x8028]]
def g169D4 := limbs80 #[#[0x2fd0910bd42443e48110,0x609085870]]
def g169H4 (j : Nat) := if j=0 then 0xe else 0
def g169D5 (j : Nat) := if j=0 then 0xd1027d10 else 0
def g169H5 := limbs80 #[#[0x10000280c49030031720,0x104]]
def g169D6 (j : Nat) := if j=0 then 0x3904f else 0
def g169H6 := limbs80 #[#[0x280000000000000000,0x80202d0280000]]
def g169L : Nat → Packing
  | 3 => (2,3,2,0,0,5,0,g169D3)
  | 4 => (3,2,2,0,0,5,0,g169D4)
  | 5 => (1,1,2,0,0,0,0,g169D5)
  | 6 => (1,0,2,0,0,0,0,g169D6)
  | _ => emptyPacking
def g169I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupShort 1 2 0 3 1 0 g169H4
  | 5 => lookupShort 2 13 3 7 2 3 g169H5
  | 6 => lookupShort 1 23 0 7 0 5 g169H6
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
def K55 := extendKnown K47 5 [(55,[]),(62,[48,33,65,81]),(79,[16,67,101]),(103,[32,16,84,100])]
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
def g107H6 (j : Nat) := if j=0 then 0x6b8e4800 else 0
def g107L : Nat → Packing
  | 4 => (1,2,3,0,0,0,0,g107D4)
  | 5 => (3,1,3,0,0,5,0,g107D5)
  | 6 => (1,0,3,0,0,0,0,g107D6)
  | _ => emptyPacking
def g107I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupShort 1 2 0 2 0 0 g107H5
  | 6 => lookupShort 1 7 0 5 2 1 g107H6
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
def g110H5 (j : Nat) := if j=0 then 0x2 else 0
def g110D6 (j : Nat) := if j=0 then 0x23440bf else 0
def g110H6 (j : Nat) := if j=0 then 0x1d67023a8bd8079009 else 0
def g110L : Nat → Packing
  | 4 => (1,2,3,0,0,0,0,g110D4)
  | 5 => (2,1,3,0,0,4,0,g110D5)
  | 6 => (1,0,3,0,0,0,0,g110D6)
  | _ => emptyPacking
def g110I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupShort 1 2 0 2 0 0 g110H5
  | 6 => lookupShort 2 13 1 6 1 3 g110H6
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
def K143 := extendKnown K110 6 [(143,[]),(151,[67]),(157,[48,65]),(158,[48,65,16]),(167,[33,83,67]),(199,[16,32,99,67,84])]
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
def K171 := extendKnown K155 8 [(171,[]),(173,[33,83]),(185,[48,65,33])]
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
def K174 := extendKnown K171 7 [(174,[]),(179,[32,80,67]),(181,[16,32,64,83,48]),(186,[65,82,49,50]),(203,[32,16,97,81]),(206,[33,49,97,81]),(229,[16,98,83,67,66]),(230,[82,99,67]),(234,[81,98,66]),(236,[49,98,81,65,66])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V174 : Known true K174 := extend_ok (m:=174) V171 low174 (by decide +kernel)
def g182Y : Array (Bits × Bits) := #[(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffc01ff87fc3fff00,0xffff1ffed2e680007c1f])),(BitVec.ofNat 152 (word80 [0x222894451108808a4a,0xa02444252268a5294a5]))),((BitVec.ofNat 152 (word80 [0xffffe0007ffc3ffff,0xffffe11773400f83e0])),(BitVec.ofNat 152 (word80 [0x40b018162050082c0c,0x2c140089146346318c63]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffff80003ffff,0xff001ffce8f541f0001f])),(BitVec.ofNat 152 (word80 [0x84c120980261113010,0x30588900a8d154a5294a]))),((BitVec.ofNat 152 (word80 [0xf0000000000003ffff,0xffffe0005f98fe0003e0])),(BitVec.ofNat 152 (word80 [0x701c0e0438221c060,0x40600e104b9898c6318c]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffffffffffffc0000,0x3280bbffffc00])),(BitVec.ofNat 152 (word80 [0x80201000400020080,0x80801000000021084210]))),(0x0,0x0)]
def g182C : List ColumnInfo := [(2,0,180,0,5),(4,0,178,0,5),(16,0,166,0,5),(32,0,150,0,5),(18,0,164,0,4),(36,0,146,0,4)]
def g182A : List (List Nat) := [[],[82],[33,84],[33,65,81],[65],[65,82],[81,33,66],[81,66]]
def g182D4 := limbs80 #[#[0x9bd89544426d6215110,0x31825f635474]]
def g182D5 := limbs80 #[#[0x3527f7bbf6f4050110,0x5f405d50654155045435,0x66ad0941001546b525d4,0xc08024050462b13e3bb,0x4040201642000001201]]
def g182H5 := limbs80 #[#[0x240000000000000000,0x80000020000400000000]]
def g182D6 := limbs80 #[#[0x540a0380ff40fd40fd10,0x3140cc503]]
def g182H6 := limbs80 #[#[0xc0170000000000000089,0x21c1020000000000,0x840000000000,0x19c3000000000000,0x130000000000000000,0x0,0x70000000000,0x0,0xc6000000,0x0,0x1109000000000000,0x88,0x1400c5000000000000]]
def g182D7 (j : Nat) := if j=0 then 0x1605f else 0
def g182H7 := limbs80 #[#[0x1894000004,0x400059000800058e8009,0xc20050000000642]]
def g182L : Nat → Packing
  | 4 => (3,3,3,0,0,4,0,g182D4)
  | 5 => (10,2,3,262147,34,7,1030,g182D5)
  | 6 => (3,1,3,0,0,6,0,g182D6)
  | 7 => (1,0,3,0,0,0,0,g182D7)
  | _ => emptyPacking
def g182I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupShort 1 29 0 6 2 2 g182H5
  | 6 => lookupShort 4 137 2 8 4 2 g182H6
  | 7 => lookupShort 3 31 1 7 2 3 g182H7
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
def K182 := extendKnown K174 8 [(182,[]),(205,[16,67,101]),(227,[32,16,84,100])]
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
def K63 := extendKnown K233 7 [(63,[]),(95,[16,67,101])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V63 : Known true K63 := extend_ok (m:=63) V233 low63 (by decide +kernel)
def g111Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xf8001fffffff00ff55,0xa23193a23c000003f03f])),(BitVec.ofNat 152 (word80 [0x510d44251052161455,0x822190a2289249249249]))),((BitVec.ofNat 152 (word80 [0xffffe0007fffff00eb,0x7e8d8016080fc0000fc0])),(BitVec.ofNat 152 (word80 [0x6049813604642426e9,0x76098006005145145145]))),((BitVec.ofNat 152 (word80 [0xffffffff800000001d,0x8e4ae985c3f000fc0000])),(BitVec.ofNat 152 (word80 [0x800e00380178383819,0x8a0a8185c030c30c30c3]))),((BitVec.ofNat 152 (word80 [0xffffffffffffffff20,0x49c585ecf4003f000fff])),(BitVec.ofNat 152 (word80 [0x21008402180000000,0x8c40508d52492492492]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x11,0x75383e5b40003ffff000])),(BitVec.ofNat 152 (word80 [0x46011804600404000,0x75102a50024924924924]))),((BitVec.ofNat 152 (word80 [0xce,0x937660389bffc0000000])),(BitVec.ofNat 152 (word80 [0x7801e007800808006,0x17460381b8e38e38e38]))),(0x0,0x0),(0x0,0x0)]
def g111C : List ColumnInfo := [(1,0,110,0,7),(2,0,109,0,7),(4,0,107,0,7),(0,64,41,6,6),(64,0,47,0,6),(8,0,103,0,5),(32,0,79,0,5)]
def g111A : List (List Nat) := [[],[33,83]]
def g111D5 (j : Nat) := if j=0 then 0x4fb7059243 else 0
def g111D6 := limbs80 #[#[0xed8143bd58443be58043,0x59243fed8143e7d0e43b,0x401413142f3185b400bf,0x1002628]]
def g111H6 (j : Nat) := if j=0 then 0x1 else 0
def g111D7 := limbs80 #[#[0x47888807f90ffa87fc43,0x6a1474365a981d90ea61,0x190e]]
def g111H7 := limbs80 #[#[0x800029493940,0x400040]]
def g111D8 (j : Nat) := if j=0 then 0x468817f else 0
def g111H8 (j : Nat) := if j=0 then 0xf812 else 0
def g111L : Nat → Packing
  | 5 => (1,3,3,0,0,0,0,g111D5)
  | 6 => (6,2,3,0,0,6,0,g111D6)
  | 7 => (3,1,3,0,0,7,0,g111D7)
  | 8 => (1,0,3,0,0,0,0,g111D8)
  | _ => emptyPacking
def g111I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupShort 1 2 0 2 0 0 g111H6
  | 7 => lookupShort 1 19 0 6 3 1 g111H7
  | 8 => lookupShort 1 5 0 5 2 1 g111H8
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
def g159Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xffffff0007ffffff0,0x3ffd03aa334b80071c7])),(BitVec.ofNat 152 (word80 [0x605002a03501280520,0x5814c030823439249249]))),((BitVec.ofNat 152 (word80 [0xf003ffffff8003ffff,0xfc0063a49c4d70038e38])),(BitVec.ofNat 152 (word80 [0x409804c02601b00640,0x902663a0800d31249249]))),((BitVec.ofNat 152 (word80 [0x3fffffffffc0000,0x19364e9f901c0000])),(BitVec.ofNat 152 (word80 [0x86e157053829c15785,0xe17819364e9f936db6db]))),((BitVec.ofNat 152 (word80 [0x3ffffffffffffff,0xffff2c62bd98c8e0003f])),(BitVec.ofNat 152 (word80 [0xb0198064032019809,0x2400c423d80c2492492]))),((BitVec.ofNat 152 (word80 [0xfffc00000000000000,0x125d24e3f7000fc0])),(BitVec.ofNat 152 (word80 [0xc01e007803c01e00e,0x380104d24c2c2492492]))),(0x0,0x0),(0x0,0x0),(0xcdc1428607fff000,(BitVec.ofNat 152 (word80 [0x200080040020000,0x4924924]))),(0x0,0x0)]
def g159C : List ColumnInfo := [(1,0,158,0,6)]
def g159A : List (List Nat) := [[],[67],[16],[16,67],[48,65],[48,65,16],[64,49,16],[64,49]]
def g159D6 (j : Nat) := if j=0 then 0x7f else 0
def g159L : Nat → Packing
  | 6 => (1,0,1,0,0,0,0,g159D6)
  | _ => emptyPacking
def g159I (_ _ : Nat) : Option (Nat × Nat) := none
def g159 : Forest := ⟨159,6,fun i => g159Y[i]?.getD (0,0),g159C,g159A,g159L,g159I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g159P6_0 : block g159 6 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g159B6 : block g159 6 0 1=true := g159P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g159T : checkedTables g159 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g159 0 0 0 = true)
  · exact (rfl : block g159 1 0 0 = true)
  · exact (rfl : block g159 2 0 0 = true)
  · exact (rfl : block g159 3 0 0 = true)
  · exact (rfl : block g159 4 0 0 = true)
  · exact (rfl : block g159 5 0 0 = true)
  · exact g159B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g159G : graphValid g159 (boundsBefore K123) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low159 : Lower true (varsX 159) (graphGoal 159) 7 := lower_forest (g:=g159) (i:=0) (hints:=1843) (before_sound K123 V123) g159G g159T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K159 := extendKnown K123 7 [(159,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V159 : Known true K159 := extend_ok (m:=159) V123 low159 (by decide +kernel)
def g175Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfffffff800fffffe03,0xfecbaa01b20000f00f0f])),(BitVec.ofNat 152 (word80 [0x148a01506a0940a458,0xa6cb0a00321111111111]))),((BitVec.ofNat 152 (word80 [0xffc07fffff001ffffc,0x34e5baa81000f0000f0])),(BitVec.ofNat 152 (word80 [0x191322624c4d88c891,0x334e5a2a815555555555]))),((BitVec.ofNat 152 (word80 [0x7fffffffe00000,0xd372d62500f000f000])),(BitVec.ofNat 152 (word80 [0x5e1c0b80700e02f0e1,0xc0c332d6253333333333]))),((BitVec.ofNat 152 (word80 [0x7fffffffffffff,0xf922299d6b0f000f00ff])),(BitVec.ofNat 152 (word80 [0x60200c008010030000,0x202195082222222222]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffff80000000000000,0x98c67ad8f0000fff00])),(BitVec.ofNat 152 (word80 [0x8000300300600c0102,0x10c428c04444444444]))),(0x0,0x0),(0x665142404fffff00000,(BitVec.ofNat 152 (word80 [0x40040080100000,0x8888888888]))),(0x0,0x0)]
def g175C : List ColumnInfo := [(2,0,173,0,8)]
def g175A : List (List Nat) := [[],[33,83]]
def g175D8 (j : Nat) := if j=0 then 0x7f else 0
def g175L : Nat → Packing
  | 8 => (1,0,1,0,0,0,0,g175D8)
  | _ => emptyPacking
def g175I (_ _ : Nat) : Option (Nat × Nat) := none
def g175 : Forest := ⟨175,8,fun i => g175Y[i]?.getD (0,0),g175C,g175A,g175L,g175I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P8_0 : block g175 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g175B8 : block g175 8 0 1=true := g175P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175T : checkedTables g175 8 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g175 0 0 0 = true)
  · exact (rfl : block g175 1 0 0 = true)
  · exact (rfl : block g175 2 0 0 = true)
  · exact (rfl : block g175 3 0 0 = true)
  · exact (rfl : block g175 4 0 0 = true)
  · exact (rfl : block g175 5 0 0 = true)
  · exact (rfl : block g175 6 0 0 = true)
  · exact (rfl : block g175 7 0 0 = true)
  · exact g175B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175G : graphValid g175 (boundsBefore K159) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low175 : Lower true (varsX 175) (graphGoal 175) 9 := lower_forest (g:=g175) (i:=0) (hints:=1331) (before_sound K159 V159) g175G g175T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K175 := extendKnown K159 9 [(175,[]),(189,[48,33,65,80])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V175 : Known true K175 := extend_ok (m:=175) V159 low175 (by decide +kernel)
def g183Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xffffe001ffffff01fc,0x5eab85c0600001f07c1f])),(BitVec.ofNat 152 (word80 [0x500540d40940522c50,0x5e8300c0610842108421]))),((BitVec.ofNat 152 (word80 [0x3fffffe001ffffe01,0x9993613740003e0003e0])),(BitVec.ofNat 152 (word80 [0x988984984d84644899,0x9993013545294a5294a5]))),((BitVec.ofNat 152 (word80 [0x3ffffffffe0000002,0x54dc3874c007c00f8000])),(BitVec.ofNat 152 (word80 [0xe02e00e00e017870e0,0x548c3874c318c6318c63]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x3fffffffffffffffe,0xa08ef66320f8000003ff])),(BitVec.ofNat 152 (word80 [0x13009009009800002,0x200cf6020a5294a5294a]))),((BitVec.ofNat 152 (word80 [0xfc0000000000000002,0x4970938fdf00000ffc00])),(BitVec.ofNat 152 (word80 [0x1c00e00e00e008102,0x170830b0c6318c6318c]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [1,0x37050a181ffffff00000])),(BitVec.ofNat 152 (word80 [0x20010010010000000,0x108421084210]))),(0x0,0x0)]
def g183C : List ColumnInfo := [(1,0,182,0,8),(2,0,181,0,7),(4,0,179,0,7),(16,0,167,0,6),(32,0,151,0,6),(17,0,166,0,5),(18,0,165,0,5),(20,0,163,0,5),(34,0,149,0,5),(36,0,147,0,5),(128,0,55,0,5),(19,0,164,0,4),(22,0,161,0,4),(38,0,145,0,4),(130,0,53,0,4),(132,0,51,0,4)]
def g183A : List (List Nat) := [[],[33,84]]
def g183D4 (j : Nat) := if j=0 then 0x18e1826057019543 else 0
def g183D5 := limbs80 #[#[0x5c06550ef46007154d43,0x7033cd917018553cf181,0x3182004034]]
def g183H5 (j : Nat) := if j=0 then 0xc else 0
def g183D6 := limbs80 #[#[0x58853584535805354c53,0x59541545415953154531,0x94d435954354d4319543,0x58a431855350d51d4d43,0x5533154f3150731d4e53,0x50f5158f4154f41d4731,0xf9f4f677375935359351,0xf9dcbdfafb7cbbdd6df3,0x7afd5deedf6db5d9ebf4,0xd05b8968a993ebedf3f7,0x583b91d8b2d0cb9d28a9,0x284b8a06b8203b961aaa,0x8a2a985ea9bc5b8a87b8,0x381bb01ab201ea98e0a9,0xc70aa443b9656bb410b8,0x99cb24e4b2492ba526b2,0xdeaa9deaa9b49bb56ca9,0xa7238a4bba25cb25e4b1,0xaef2a2ef2a26eaa273b8,0x27b2394b820aba30eba,0x90551103b0c425064100,0xfcb52ac9a240871fc741,0x6d1342cfb3c8e834cc92,0x3d7b5bd62555464e9294,0x11f6799db72db66a59d6,0x384603101070a0dc20f8,0x1152822c28f13448a10,0x1301201805e80d19264,0x20080a790ae110e10802,0x480100401004ba420080,0x16c20000664401008faa,0x6433419a0c942b21dca1],#[0x35c43da0d90c6c335286,0x6c2c073619142603a284,0x7]]
def g183H6 (j : Nat) := if j=0 then 0x4a2807400 else 0
def g183D7 := limbs80 #[#[0x54d5150d414c52114c43,0xbb7afd4f51d073194e43,0xffdf7efe7dfd7bfbebdb,0x18d0e09628198ec563bf,0x64105904962135845160,0x95652b5449b5393d85c2,0x94d5643a54ced5135994,0xa54eaf51ab5069665355,0x34b5451665a55969564a,0x543b5995156549551254,0x59665b5596e554b558ee,0xd8d9f536754d97626bd4,0xc7d4f1d53c558b176465,0x61559941565055931563,0x5565551956a535a54d57,0x9615648a54e176555995,0x599455641a54c5665855,0x375d89d7617bd85ec617,0x565955926b5395d91eb5,0x2b154355935562d55875,0x50f31436c54ef1534c55,0x5c59570655cd4d71535c,0x547cd5231548cd957265,0x32549cd91f0647c951f1,0xf0700c41281e02402600,0xf51c63385e0ae1342303,0x2da564a293624c450828,0xc7b0ed9ca364684c817e,0x393ba614988dd11a103f,0x82af65c4b41602b0540a,0xb7d6c4d41a1334644c4d,0xc7fcfc1f13cb770e91c5],#[0xfb1ba2bc4486d0a20d40,0x3c670cd398b2de5048c8,0x6ba563aa75129851da0b,0x35efbc7762e0da6b3561,0x9426197b29643c6787b0,0x492249e0906c271830e1,0x10ee11a62c912194738,0x408bc28886020f18223b,0x14091708660214085021,0x33e036e811a7c0a9f02,0x395843700878096c123a,0x80576025d0486e045984,0xbb021e08ed8473a9088e,0x187092e6092e611be408,0x7c0961f091ef20533212,0x848bb021e021f019f01a,0x23e408e011a0374064d,0xc80533e004d6c1218086,0x78094ce118cc21b9dd01,0x294084029808402900a7,0x78065bf0919f02100a40,0x42810ee4129d2123c03,0x33c025b30243c042014c,0x410e88e7215bd125f623,0xf844c2067c22478821d,0x4977e89040d8088dc443,0x2073908e88ce74497f84,0xa04]]
def g183H7 := limbs80 #[#[0x2400205c00111,0x42800000000000,0x10016600000260000000,0x1900000119252c00006,0xc2e3c00000000012000,0x8c47000000,0x34e000000001a80041e4,0x60000000000000000000,0xc5c60001c00,0x9f002200000000440082,0x16700674000000689c0,0x5000008185c0000d4f2c,0x980000cd8030d8190e,0x50000135990f00000000,0x11b10d20002ba]]
def g183D8 := limbs80 #[#[0x7a8aa3a0a8398a6290ff,0x7806a729aa629c86a188,0xe53c9c13a30a79f178f8,0x9ee4a1a72182c86be4d,0xc811b01ad023e01bc035,0x29f0106047700adc02b,0xf6028c088043e103be3]]
def g183H8 := limbs80 #[#[0x347605286208404292e3,0x5c0041c000000b70260,0x18c400c4cce00000,0x5200095f5448d328ddd9,0x82e12435cbce1d1c4400,0xca000000000004e00129,0x14400c405214c0000245,0x97d68170e91b9b00159,0x4fa5a0be2053c1e0005c,0xe7724d30000024900000,0x4c0000000847535003d7,0x2c7072c04012d27c5000,0xcf4a8000000000000,0x10c8f40009a338d000,0x52803d115510b2200000,0x410004293f1581667a1c,0x50c0024000424004b000,0x4ec394ac0056fd08f019,0x8e800728215051a5371b,0x47a2c06c0ba0003b2,0x270000021fcb80085400,0xb5580035026b3600000,0x318c3c00]]
def g183D9 (j : Nat) := if j=0 then 0x2100ff else 0
def g183H9 := limbs80 #[#[0x1b00000000019a80c50,0x800003e3a0066b000000,0xd0000000d00228000024,0xd7000630000027013196,0x1141,0xc79c45401e8000000140,0x1]]
def g183L : Nat → Packing
  | 4 => (1,5,4,0,0,0,0,g183D4)
  | 5 => (3,4,4,0,0,5,0,g183D5)
  | 6 => (42,3,4,1703962,85,10,1048,g183D6)
  | 7 => (93,2,4,851982,68,11,1049,g183D7)
  | 8 => (14,1,4,65537,0,8,1037,g183D8)
  | 9 => (1,0,4,0,0,0,0,g183D9)
  | _ => emptyPacking
def g183I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupShort 1 2 0 2 0 0 g183H5
  | 6 => lookupShort 1 7 0 5 2 1 g183H6
  | 7 => lookupShort 12 127 3 9 6 1 g183H7
  | 8 => lookupShort 28 167 5 10 7 1 g183H8
  | 9 => lookupShort 6 67 2 7 4 1 g183H9
  | _ => fun _ => none
def g183 : Forest := ⟨183,9,fun i => g183Y[i]?.getD (0,0),g183C,g183A,g183L,g183I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P4_0 : block g183 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g183B4 : block g183 4 0 1=true := g183P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P5_0 : block g183 5 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g183B5 : block g183 5 0 3=true := g183P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P6_0 : block g183 6 0 21=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P6_21 : block g183 6 21 21=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g183B6 : block g183 6 0 42=true := (@block_merge g183 6 0 21 21 g183P6_0 g183P6_21)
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
theorem g183P7_74 : block g183 7 74 19=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g183B7 : block g183 7 0 93=true := (@block_merge g183 7 0 11 82 g183P7_0 (@block_merge g183 7 11 63 19 g183P7_11 g183P7_74))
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
theorem g183G : graphValid g183 (boundsBefore K175) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low183 : Lower true (varsX 183) (graphGoal 183) 10 := lower_forest (g:=g183) (i:=0) (hints:=1348) (before_sound K175 V175) g183G g183T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K183 := extendKnown K175 10 [(183,[]),(190,[48,33,65,81]),(207,[16,67,101]),(231,[32,16,84,100])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V183 : Known true K183 := extend_ok (m:=183) V175 low183 (by decide +kernel)
def g187Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xff003ffffc3fff0fe6,0x8a0ab8000007c1f07c1f])),(BitVec.ofNat 152 (word80 [0xa0280a008800220c2,0x82023004210842108421]))),((BitVec.ofNat 152 (word80 [0xffffc00fffc3fff055,0xb2d3018000f8000f83e0])),(BitVec.ofNat 152 (word80 [0xc2308c21008840245,0x92130194a5294a5294a5]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffffff00003ffff28,0x72651e001f003e0003ff])),(BitVec.ofNat 152 (word80 [0x50040100a110280028,0x60440a08421084210842]))),((BitVec.ofNat 152 (word80 [0xfffffffffffc000010,0xad8c2f83e000000ffc00])),(BitVec.ofNat 152 (word80 [0x60481204c001304410,0x2d8c0e294a5294a5294a]))),((BitVec.ofNat 152 (word80 [0xe,0x11bac77c00003ff00000])),(BitVec.ofNat 152 (word80 [0x80701c070221c08804,0x11b8c5318c6318c6318c]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xc1,0x4514407fffffc0000000])),(BitVec.ofNat 152 (word80 [0x8020080002000000,0x42108421084210]))),(0x0,0x0)]
def g187C : List ColumnInfo := [(2,0,185,0,8),(16,0,171,0,8),(1,0,186,0,7),(8,0,179,0,7),(18,0,169,0,7),(32,0,155,0,6),(128,0,59,0,6),(3,0,184,0,5),(9,0,178,0,5),(10,0,177,0,5),(17,0,170,0,5),(24,0,163,0,5),(33,0,154,0,5),(34,0,153,0,5),(40,0,147,0,5),(130,0,57,0,5),(144,0,43,0,5),(19,0,168,0,4),(26,0,161,0,4),(41,0,146,0,4),(129,0,58,0,4),(136,0,51,0,4)]
def g187A : List (List Nat) := [[],[48,65]]
def g187D4 := limbs80 #[#[0x902213c3985953248110,0x754c920442b832f32a64,0xa1caac4992a088760e51,0x822174192a153254110b,0x74c950442b8724c3a64a,0x81c6564cb0c057064a8,0x5282000014a094a]]
def g187D5 := limbs80 #[#[0x48110549204413248110,0x44265481105d52044165,0x99532441704c91059532,0x54110549504413254110,0x44164541105895044154,0x5d95244162549105c950,0x55110dd9524426554910,0x4437359510dd95444176,0x5db5244265d011059740,0xb727c9e6759b576d5110,0xe6774dc36cbe2f4bc6ec,0x9214ba83f0f63d4f43cc,0x2860b286332822b281ca,0x3910c110fc1891c10a13,0x258bc254fc1d53c20c6c,0x9222b1222a9206c3d8ac,0x3a16c3a1f42a1ec2a22b,0x228bc2349c2ae0b12574,0x394fc2996ba989c2b1ab,0x418b2b8cc11cec01c3c,0x441c23c3c1bc7c03c8c,0x1c85c1487c0483c1dc6c,0x2c1503c1e06c04c3c,0x2b1388c3e1b0ac401406,0xb552a5914823d1c8d460,0x3110803e1e0e56eb358a,0x96bb55a6d167b3596c82,0x3eb34997c7e1eff77b6d,0xc04027042b0989846254,0x80190800150252a00608,0xa0200000000c0501590,0xf223845282000000008],#[0x10000521001b4200bc22,0xcb080002f2,0x75840000000101000000]]
def g187H5 := limbs80 #[#[0xd804dbc3d08013c000a0,0x5840380]]
def g187D6 := limbs80 #[#[0x54910541104c91048110,0x59510591105891055110,0xd5110d4910d011099510,0x55140541405952054120,0x6df2f589505515059540,0x76b9dbedeebefd7dbe5d,0xfafd3e1eef6fb3bdddee,0xa2a408a640fe7ebf3f8,0x2926421aea972a891aea,0x25aa821ee425ea425aa4,0xb1ee041ae0a92e015ea8,0xd52a4c1ae0816e671ae0,0x9bcca0baca04aa8e06e8,0x2bac42baa42bcca9baca,0x1bae82bac82baa82bae4,0x3bae039aec19cca19aca,0x322ec364ca362ca3aac4,0x53aca522eca62caa26ec,0x422ec47ac84bee0426ea,0x726ea63aca622ecb26ec,0x822e4826e879ee6726e4,0xf82a8e36e8db2a4c22e8,0x12ee110ee9246e1086e0,0x317c4c0dc24064006ee1,0x3384cd2c4a42608c1fc7,0x260d6f559444ad1c41cf,0xe841fc7b9d9719b46999,0x4a568d9fe6e966428c61,0xbc32f7b92d3b1eb8ab2a,0x6e277ada357d1732c8f1,0xdfcbeaf67cbefbb0e8f9,0x8848c943c98501f844ff],#[0xc34302708b8ad8400180,0x291014220b823d1e121,0x1ea8e1110848453f0f0,0x3b0877c88cf844978090,0x1c22a010010011008009,0xac6fd8097811bf602489,0x44cf588718088c41333,0x922b092432447124838c,0xe322d5f21ed4438d98a,0x6363af31175622d85751,0x391005645b1429cf2183,0xf18a5685a826c8ac8402,0xd1433644005c8aab0c6d,0xa0db22a8588364635a14,0x215303341a606682b415,0x9a0d21005f]]
def g187H6 := limbs80 #[#[0x58021249250000,0x47400170000024000000,0x18c00000000000,0x8600003a200,0x34801880000000,0x24e00000014a0089800,0x24600000000153000,0x0,0x8141352b62800000000,0x95800000000000000032,0x55030000030c20052,0x6800ab00000002600,0x2aa00,0x1a00e180000008d80000,0x38019e00003,0xf8000000000025200000,0x8200341140000000004,0x99000000000450002c0,0x2470a00004880,0x23c00000000000000000,0x11500,0x7120000000000013800,0x210077001,0x44800000000000,0x680]]
def g187D7 := limbs80 #[#[0xd0254551505012044054,0xcf5efdfcfbfbebdd5350,0xd5017d005d201fffefdf,0x84f54605840560064c85,0xd5061541858863521854,0x29540a26518594616418,0x5472594d55439540c965,0xb6244d49115242595d5,0x52096282d91135444551,0x2582496562d814964845,0x5a59129544a58929524,0xc490c42203800ad81696,0x4dc32cba284901fc6d16,0x96a5795151532499103d,0x1e375dca6f5b1691915f,0x65c91a3489e15829fd7c,0x90038629809e1a367f9c,0x855c75c152a384547261,0x16f308dc03442078d12,0xd608b7022d608179c4a5,0xa7014f9a04a9c054e02a,0xe05b96184d7cd0254e02,0x4011008008fc014010ed,0x88047c00d1e0917c81,0xd008804402002201000a,0xdcd9103d234022d40a00,0xd62876915a444e524]]
def g187H7 := limbs80 #[#[0x28ce07840018c6008002,0x3e000000000009880263,0x1b6d122c,0x11b64b9c88034600c10,0x5f66f5c245480001a70,0x35cb003608a0063c000,0x53a2f000026600000140,0x12cbc005c4dc2ecc1a38,0x84084000094243b00000,0xbfc500405413a,0x78aa000af84000000000,0x61c4a0000413,0xca3a1914cf0000000c30,0xca800013d1da4f8383c,0x126496261a9c8c001580,0xd4b70]]
def g187D8 := limbs80 #[#[0xea1543a0540a40443ffd,0x7291d1100ea9952aa454,0x3824c682184756956493,0x28020021981435001cc,0xc0280238807002bc00c4,0x10]]
def g187H8 := limbs80 #[#[0x3280043a696820018080,0xe9b248eecc7d3c300080,0x31a00d3f10015acd,0xe43c01156b8010024,0x404f84d1406400000342,0x7d18000eb76c2d40119d,0x5e640106000000198e57,0x7ca00000c8006131517a,0x33003460000242160,0x6260023f9210161174c0,0xa940622258d41]]
def g187D9 (j : Nat) := if j=0 then 0x1882013f else 0
def g187H9 := limbs80 #[#[0x2,0x4300000000000000,0x0,0x0,0x120000000000,0x8c40,0x0,0x0,0x5400000000000000,0x0,0x1980000000000,0x120,0x27000000000000000000,0x0,0x0,0x28000000000000000,0x0,0x0,0x0,0x2a0006400000000000,0xd00000000031,0x820000]]
def g187L : Nat → Packing
  | 4 => (7,5,5,0,0,6,0,g187D4)
  | 5 => (45,4,5,1179673,85,9,1040,g187D5)
  | 6 => (63,3,5,1572883,85,10,1059,g187D6)
  | 7 => (40,2,5,720906,68,10,1048,g187D7)
  | 8 => (10,1,5,131073,16,8,1035,g187D8)
  | 9 => (1,0,5,0,0,0,0,g187D9)
  | _ => emptyPacking
def g187I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupShort 2 17 4 6 3 1 g187H5
  | 6 => lookupShort 14 211 3 9 6 1 g187H6
  | 7 => lookupShort 18 127 5 9 6 1 g187H7
  | 8 => lookupShort 15 83 7 9 6 1 g187H8
  | 9 => lookupShort 3 251 1 7 4 1 g187H9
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
def g235H7 (j : Nat) := if j=0 then 0x2 else 0
def g235D8 := limbs80 #[#[0xa3942261a403faa1fd30,0x1e851ca111c]]
def g235H8 (j : Nat) := if j=0 then 0xc01008000cc0480034 else 0
def g235D9 (j : Nat) := if j=0 then 0x5432011bf else 0
def g235H9 (j : Nat) := if j=0 then 0xb54 else 0
def g235L : Nat → Packing
  | 6 => (1,3,4,0,0,0,0,g235D6)
  | 7 => (5,2,4,0,0,8,0,g235D7)
  | 8 => (2,1,4,0,0,6,0,g235D8)
  | 9 => (1,0,4,0,0,0,0,g235D9)
  | _ => emptyPacking
def g235I : Nat → Nat → Option (Nat × Nat)
  | 7 => lookupShort 1 2 0 2 0 0 g235H7
  | 8 => lookupShort 1 17 0 6 3 1 g235H8
  | 9 => lookupShort 1 5 0 4 1 1 g235H9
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
def K235 := extendKnown K187 10 [(235,[]),(237,[33,83]),(243,[16,67,101]),(249,[48,65,33]),(250,[64,49,32,101])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V235 : Known true K235 := extend_ok (m:=235) V187 low235 (by decide +kernel)
def g238Y : Array (Bits × Bits) := #[(0x0,0x0),((BitVec.ofNat 152 (word80 [0xe003ff87fe1fff9ac2,0x103df000000fc0fc003f])),(BitVec.ofNat 152 (word80 [0x412805100441101ac2,0x1f145145145145145]))),((BitVec.ofNat 152 (word80 [0xfffc0007fffff8390f,0xb482500003f03f000fc0])),(BitVec.ofNat 152 (word80 [0x80301620280021380f,0x940040c30c30c30c30c3]))),((BitVec.ofNat 152 (word80 [0xfffffff8001fffd03d,0x79312000fc000003f03f])),(BitVec.ofNat 152 (word80 [0x4409801308440001d,0x7930028a28a28a28a28a]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffffffe000462a,0x8b87903f00000003ffc0])),(BitVec.ofNat 152 (word80 [0x98120024009824620,0x2879514514514514514]))),((BitVec.ofNat 152 (word80 [0x4984,0x67ec8fc000003ffc0000])),(BitVec.ofNat 152 (word80 [0xe01c043810e044100,0x63ec0618618618618618]))),((BitVec.ofNat 152 (word80 [0x2651,0x42404fffffffc0000000])),(BitVec.ofNat 152 (word80 [0x100200040010000000,0x820820820820820]))),(0x0,0x0)]
def g238C : List ColumnInfo := [(2,0,236,0,7),(4,0,234,0,7),(8,0,230,0,7),(32,0,206,0,7),(64,0,174,0,7),(128,0,110,0,7),(6,0,232,0,5),(10,0,228,0,5),(12,0,226,0,5),(34,0,204,0,5),(36,0,202,0,5),(40,0,198,0,5),(66,0,172,0,5),(72,0,166,0,5),(96,0,142,0,5),(42,0,196,0,4),(44,0,194,0,4),(70,0,168,0,4),(74,0,164,0,4),(100,0,138,0,4),(130,0,108,0,4),(132,0,106,0,4),(136,0,102,0,4),(160,0,78,0,4),(192,0,46,0,4)]
def g238A : List (List Nat) := [[],[82,99],[33,83],[33,49,97,81],[49,101],[49,98,81,33],[81,33,50,99],[81,98],[97,50],[97,82,49,50]]
def g238D5 := limbs80 #[#[0x982217c1944c9214c110,0x5248530443f0286a1242,0x710412004ccb807d054d,0x8982048819061608]]
set_option maxRecDepth 16000 in
def g238D6 := limbs80 #[#[0x58c20dc9530816454c20,0x44151081104842044174,0x54120441750c9105d420,0x4c11050530441214c110,0x441514c1105413044142,0x54540441524c91059530,0x54110dc1424415450110,0x44132541101c95044032,0x54950441515411050950,0x541105cd504415454110,0x44243541108c95044176,0x98950442525411094550,0x549101c1524435454110,0x441518c110d4d5244176,0x50720441529011054640,0xcc110d532044150c8110,0x44176d49105473044150,0x1c95048364d51105c354,0x54120505504813154120,0x48231541205495048151,0xd5150482525412094550,0x18950584615436154120,0x54363585501c15254162,0x55140841514c6105c762,0x54210551508415254210,0x8435458e10d495084163,0x5c35384170d4a105c351,0x54220585508815454220,0x8bd76546205855188163,0xafab6a3e7e9f23d8ee37,0xbbaecbaadeb72dab5ace,0xccf2fcbb2bc6efcbeaf6],#[0xdb35ed775cd6b58cdf36,0xe779ae5b8edf378dd370,0xf53d3f3bccef3bae9f9e,0x60ff8fd3f0fb3dcf6bd5,0x25cc246ba836d75070ae,0x4289c38475750902e812,0x9c3a4c15319aa6421d60,0x1a3f844b2aca42d55078,0x764412ac8627588b81c2,0x5a0708b01e0d12db2119,0xac5025595f8cc2ae5b64,0xa655214cb1c39963813,0x58e332b1c595648336a9,0xb0b1811d8088cac71d9,0xb1b39d5270a2ca055590,0x739845e5b0ad9cdcd9cf,0x87720709325592416c13,0x44b08eca60dd98c0bb0f,0xa41c0e11e85c3ba55747,0x645d53bebaa8c9525192,0x8462a98c4f81162b0ea,0xd9b288917411baa42375,0x18c937513a2a82764c84,0xad62159ea8333550623c,0x5578aa6ae45c5523c18d,0x9aa697354c7e8a10f797,0x24b3548ee6a9167d754d,0x561c910c3123585249b0,0xa9ac29bc9523792a450,0xac29eca622f92c45ee55,0x9c4184268b064cd614f9,0xd800c6b04812208c8b43],#[0x46830885160d0dea98e7,0x2ea0aa60c062a9be3580,0xcae5518e4a934c95260d,0x552552a949c9526b92a4,0x58058005c747942a72e9,0x3805809a1081b82c0420,0x8e71a632c5e8ae130224,0x22904fc9912523a4287b,0x6a698cc9882f65b0af95,0x861049f83ce770e69c23,0x53e2744ce95d2523945c,0x22d659cb095629f524a1,0x46652c7184b015f2bc57,0x740e51c63846dad95aa3,0x6fd9f73e17a8f1dd83a8,0xba2dc488770aa0ec1080,0x61cb595b2824c48d8f71,0xd21a2740678ce59bb342,0xaaed5a2b0554a914f294,0xc775ae55beb6d6aacf58,0x30501e1009046fd5ebb,0x80040888205004942a07,0xa0141a2646166029600,0x945a4606418301704f13,0xe050309220ad8823b19,0x1202405401099105026,0x3d088880901202404809,0x4e116f908670882f4a89,0x146162bc2234b2400c60,0x281804011a08d040033b,0x11300e7484c033c44503,0x853c426020e06908d06e],#[0x11e88e90df9449688e78,0x281940c0200c033e2268,0x682591004a0e5b8c6503,0x1755176831e988000001,0x118658c02aac51b0ce,0x683b410ed6c600016420,0x12d07683b41cb0806d05,0x29a0db882a71059615aa,0xd612c880168201484b16,0xb610cd8b4508c8401683,0xc2016436426058e20803,0x804a0ca082dc14a0c156,0x39c0eb81005a0ca0ea0]]
def g238H6 := limbs80 #[#[0x40000000000000000000,0xc00000000005cc,0x0,0x141300000000000000,0x9c000000000]]
set_option maxRecDepth 16000 in
def g238D7 := limbs80 #[#[0xd4810594105501054810,0x5842054c2054420d5010,0xd4420984205942058c20,0x81105885058450d4c20,0x4c11048110149100c910,0x5411050910501104c910,0x59510589105511054910,0x90910901108c9108c110,0x99510989109491094110,0xd4910d4110cc110c8110,0xd9510d9110d8910d5110,0x54d20545205412014520,0x94520941208c52059520,0xd4d20d4520d412099520,0x18550d9520d8d20d8520,0x58550549505455018950,0x98550949509455058950,0xd8950d8550d495098950,0x5461054210502104c610,0x58e105521054e1054a10,0xd4610c821098e1059610,0x54220d5210d4e10d4a10,0x5522054e2054a2054620,0xd46205962058e2058620,0x58750d5220d4e20d4a20,0xdadf6eafd7a7f2f58b50,0xbedb5f9fbfdfafb7bbbd,0xfef777b7dadfefb7bbbd,0xffefeff3f7fafc7dfddd,0xea3c45d078cb98f6d211,0x1454969cb1ca03743612,0xd8002bb0031650082c40],#[0x9ab20105760662ca0c1d,0x2840776020aec04c5940,0x774040ee40815d8218b,0x1480aec48a5d47bca88f,0xe28491e54523ca0a4257,0x24ca5d5214ba24715248,0xe9049bca0937a2126f24,0x89a4b1137a5126f2a24d,0xca89c4b652692ca4d2d8,0x9c49653852e6712588e3,0x9512a2ae89495c5294ba,0x2a92ca559550ab2a1157,0x2ca78a5ccf3ca89e2975,0x5c15d8b93b89729753c9,0xdc4bbc38977a512ef2a2,0xba4b1175f522ebaa45de,0xb9974b632e92c65d2d88,0x749642ebea85d7550b95,0x634092c480add0ba5b21,0x4ae298a5d5014b9a049,0xea4035d480aba1029702,0x495c4e82bb140576201c,0xd8f92b89f2b702c0aec7,0x8eb99125712252e04415,0x8180576222ae84479cc8,0x2571420eec6015d8c15b,0x14e52e09c15d90aba921,0xeea681dccd02bb27257,0x86415d5482b9a9157444,0x1dd8c82bb193165326ac,0x9418b2a837645052e0a0,0xbba1b0575540ae4a815d],#[0x1b0772360ee06d2dc0d8,0x572560ee86cddd0d9a3a,0x92caa924a5d6938a9520,0xea529754a514bac94965,0x28adce524b1ca496294b,0xdd2524b24a5f5494baa9,0x595b84b3d639096ed28a,0xb8533165967cc72cf58e,0xc3165a67cc74cf58e994,0x63987ac731058a615b84,0x80eed3015da618b2cc3e,0xcb50f98ea1eb1d42970a,0x415da69eb1cd0576a862,0xdaa9eb1d52970aa0eed3,0x9faa4f3d549e7ae33c15,0xa513e759e7aeb3cf5d27,0x31659c6ac938fd5289ea,0x5ac52e1581dda702bb4e,0xee7401dca802bb56316,0x614f58c2a2b0850774a0,0x1dd8282bb0531650a7cc,0x459f318b3d63168ac22c,0x3a98745530e0aec2cc59,0x8a4553148cea1d15d43a,0x5640c7ac6188dc8323a9,0xc0aec18c59431b32063,0xcc830d59061eb18c0776,0x20f5d0402bb0c3165186,0xdcc483b8893e75107aea,0x498b98933711262e2241,0xbb2d23725aaaa4b4cdcc,0xd72525ae2a4b52d85682],#[0x635ae6e4b5c1c96afa92,0xabea8b57551695b9ad4b,0xecc485c9a94bab24b645,0x815d960eb9ac2970580a,0xc1b02bb335b51660eecb,0x83bb2f0575700aecd8a5,0x8b905766e42e4dca5c1b,0x7706096e0c015d5c82b,0x1ae0ae2e81dcd803b8b0,0x92c75d7d4abaea957496,0x95d7d52baeaa572b73ae,0x15dac22b0d84b76ae92c,0x2c82bb5f2970be0eed60,0x8b2e02970c062cb64adc,0x5a0576b47ac7688dcad1,0x564b60aed84a5c3083bb,0xc40eed6c15dad98b2db3,0xee37815db118b2e22970,0x3515c8683ba5e0773bc0,0x5c2095b83d41711c8ae6,0xf8a3a3f4561768ec304a,0x39432172868ec30c5dd1,0x631548c0ae71815ca311,0x707c56e0f815d2319aa4,0x486c508a5c212fb83e5c,0xe2f095c5e06ba450d758,0x79cde0eb9bc4162784c,0xc63a1b1441674782ae8f,0x83b96305748e0ae71c15,0x9e40771c80ee98c1dcf1,0x7d512502a0481dd3203b,0x14906a092054123aa912],#[0x2a890b5d523aa9247d5,0x4e0995240b2a4835449,0x5449bea89383502702a,0x89c0a91381422706a24e,0xa91c82652702ca4e0d4,0x2583533902a6720d48e4,0xd754ad2a695f5452c0a8,0x3d02a6560548ac099152,0xee45d8548bc0a99e8152,0x5e00c8b97b9974d632e5,0x508bc1991782322f0264,0xbc1291781522f04845e0,0xb91780722f04c45e0588,0x781432f06e45e09c8bc0,0x632f04a65e054cbc1219,0xf02e65e01ccbc1319781,0xa6820549041b99782732,0xb5cd316b92661524d02,0xd0a27b2147552285aea4,0x96ba9d75523a9eca50b5,0x11883703100e061d548f,0x635330c2a661d988c3ab,0x5349aca68b5cd396baa1,0x5ee46cb5c9416baa22f7,0x32204c6540a9c92d7246,0x854e5a6b14b695390faa,0x316b9d62d73a6c2a74d,0xa0ad82315b0262b5359,0xb282515b02a2b609056c,0xd7562faa2c4b5c5ac0a8,0x66c6a6b9854d727b0ae2,0xee2c0b5c5ba7b0b62d75],#[0x718d4ec30a9d82d71685,0x592d16b8e04d53b89aa5,0xeb0a93d4d54ba5ae3853,0xb1bf2d7382c2a5053d89,0x2d71845ae70cbdcdfa7,0x7000e0000b5c6217b8c,0x24072016004c00e002a0,0x40fc03940ce02e40a102,0x17b059414f04f4127044,0xee076c1c606e01a80648,0xd096023e08a420f07f01,0xb682c10ab42940a2426,0xd6c3420cc43150c282ee,0x403b50e783860dd436a0,0x443b1094416100c3ea0f,0x4ad125447f11a8460115,0x3914ac51714004e91330,0x316b059315e456015405,0x185c60517d45e117445c,0xa5867c198864a18d0629,0x707071bd06e01b246ad1,0xc78f1de87661d447371c,0x82420507f81f8c7c71ea,0xaa223c87b219884a20dc,0x247090a23bc8d623088,0x263097c258894e250093,0x8289f627789cb26c89a1,0xa692980a4728bca192,0xcadf2b4cabc2aa4a942a,0xb432cc4b162c28afe2ba,0xb22e64b852dd4b692d74,0xc3048c022fc4bdd2f0cb],#[0x3218c6f3174c4a3100c2,0x3e0ce13334cb93294c99,0xb8d563508d273464d0b3,0xde03720daf366cd8035,0xe7a3978e4238a0e0e37e,0xde3b40ec43aa8e983a30,0x3cf0f2a3c60f043bc0e,0x3ec8f9e3e28f7b3db0f5,0xd101a4000ff13f88fc6,0x110aa425907b418104a4,0x514644b911543e90de43,0x1d947091af465d17b458,0x4d48f922f487120d47cd,0x94ab52984a3127e499d2,0x4c7930c4bdd2e94b492b,0xdd13664d6934c4cd532a,0x713c94ee93ab4e713874,0x543950994104ff53eb4f,0x4ac526548751c545f514,0x2954394fb53a14cf52ed,0x655e9560555554854f15,0x57c95dc57195a9564958,0x96564d590562e5871606,0x316b85ab56955a056685,0x17225c596fc5ba96de5b,0x7965df976c5d617425cc,0x12600d7f95f717c65eb9,0x561f1865612d84160b98,0x63d58d9630d8b962bd89,0x59194b64dd92b647d909,0xa19d366ed9a666419796,0x9a576911a3068619ff67],#[0xad96b19ab26a6da8569b,0x3f6ccdb246c51b006ba9,0x76ea1b946df5b696d51b,0x7039bfd6fa9bd96f21bb,0x229c767191c4f70fdc2f,0x5cf1736dccd72e1c9f7,0x9d697551d3d7491d1374,0xdf17769dc476b9d9275e,0x737981e5078d5e1c7815,0xc7b59ebb7aade9b7a0de,0x7d3df397c9df147c0dee,0xf45fbf7eadf917dddf69,0x2a033807600d7fe5fe37,0x60a5826608581c605881,0x10f840e0ee83660c482d,0x76858615184ee1298476,0xe87321bd86ba19f861a1,0x88d2226884a20087ca1d,0xab62998a162718962246,0xa2f58b8e2d68b162b88,0x23628d423428caa3148c,0x3d68f223b08e7638a8de,0x55910e431906a4038fb6,0x392f24a9925e48291aa4,0x20f141194324f693964d,0x40105160315221025061,0x3804100078102a509080,0xcc5a218630a134017652,0x442a4c186822d6485210,0xd460bc289830ea3c4434,0x22b08ac224584244da10,0xddc126004cc362b08ac],#[0x8877f84497f8448bd111,0x7bee43dd0889ba111178,0xbeb21f6cc5be921efa48,0xc23df490cfe1122fac86,0x24b08afc1193e092c22a,0xcf71937428659ee325a3,0x38444059e448c9ba1432,0x90fb08f79c2887d847b7,0x270845e0d0c880a3c891,0x18ee046809d01ecfa11,0xfe844c80e8c8bf410f3f,0x80c7708ab8316f841110,0x1dec0900240487f42267,0x4543d9028d70e04abe02,0x5830fe243df808687388,0xe91447c031922884821a,0x87806399e0a20e780883,0xf046f807380873084e01,0x2782112f50254047c119,0x883d3910639e4418e791,0xc4438e9241cdc883d7ac,0x8bf68224572064370924,0xf42221f0490f04909f04,0xe0924ff42220f5eb224f,0x22192f23cb420f884643,0x29c9121b84927fa11126,0xcc963a492d0d89b66e2a,0x2d18433e08e3e0232194,0x41f461134610de02984,0x125c34099b8086c1825c,0x8494c8b30d8a746112b2,0x84801acf831da53135cb],#[0x43988867c224d18430e7,0x40c40df882201b014fe0,0x73f40225e44799c0990,0xf6ba089b9486f8068068,0xdf8077d847389c221f80,0x48c02bec239c4e111f00,0x206b990e3f0925c24678,0xfc248784491c24878448,0x33c0a322606981ae6438,0x55464bc88f617110bc89,0x41ee044cbe8221791266,0xc44dc9f1117d0431ee04,0x8fb8d0193b8d0193727,0x34031f58111f404403b9,0x4042f2243c2247d01160,0x322fd064bec233b08df,0xfb08efb08efb08de01bc,0xb79447806f00c8bf4192,0x45ea10d7a843dade5136,0x1929b20a714fa24e29f4,0x990329719256b944ce63,0x71906e651079148996e0,0x1318652e324ad7289929,0x6d6f28812f18ce711a7c,0xde019ce237807b5bca2,0x34c0ebc131d7b04c8f0,0xa1110df824a206bf1051,0xc0440d7a421e921a2093,0xd304441040d5031fac86,0xe46780cf019e0327c123,0x9dd06de48676119e03a1,0xc6491b207b0b8887848c],#[0x924e423c246669197b20,0x90f09197923b22f13470,0x42049031037e2099d401,0xc998498d00d00e7e804,0x7010ee5c24bdc09193d2,0x6206fc410e123bdc093,0xb8885e4494e04838b422,0x1100ee4232f224205b0,0x1f404580d00c7d60447d,0x3c818df4042f224bdc09,0x645f290c3c818c3c818c,0x8b31d0192e1100592f00,0x26ae40c7975c22005dc1,0xb812004015eafc4b645e,0x1ce26867e20a9f424c97,0xc2249fa9221f88288188,0x221f08927ce43ae40c67,0xf9131d720633e1120e69,0x1a21ba242f224b4a6264,0x2605a25cb849308d1270,0x36e618f30c517490ae49,0x88c3199093224f03dc14,0xf862ea26c738287b5143,0x50e6285314298a113220,0x1b5819658d9196628538,0x50e7050d38629f421b58,0x21bc051586342b8a205c,0x3d44de21470c46644bc4,0x18ebac407d43dc9e87b9,0x814359ed0e3c10991b2e,0x443f0648ba8867e30907,0xb4f045e034e210c939c1],#[0xa22e022f0199e1922781,0xac311fd624ad798d7439,0xac0a27610c71c3147062,0x312f2ee895d84323c043,0xc4b98a192647bd21278,0x488ed9922e628766455f,0xa83cd1059f0c519f863a,0xc0fa86bc1439a856645,0x21926472834911908ac5,0xa18cec8846a86bc063ea,0xba3621703350ab11e7e,0x96065260a6342c6075c6,0x9b6c5bab74488d8a2362,0xb4c4341a429b6c49b6c4,0xcd6398d0a2c331a10d06,0xf358e63424d84bd4d8f3,0xf5363961051e98a6342c,0xd0b1ae6287dea18d3612,0xfa879eb16c6851c5d8ea,0xec51eb169f50f72a9134,0x398d62851db127216324,0x37962ed]]
def g238H7 := limbs80 #[#[0x8014a11b0800410c0147,0x30000161052400090061,0x422e40c304220700000,0x42a41105040019107043,0x980012d5ce585dea2c10,0x5483a89fe8d90d980600,0xe1604466f827002af4a4,0x2380000000008,0x933800218b1460000000,0x402f04506e,0x142c80034c6000000000,0xc00184e41bc7234b485,0x43102d069c1f07,0x10d60,0x8095ef4150043a388118,0xa17e5209500006440001,0x5166000600314e00001d,0x24f4010000000000100,0x13b00,0x0,0x102900044ea0500000,0x410b06983d0002520,0xe6b000000104d,0x4a9030140e000000000,0x4b00686f8a7693f03000,0x694b2a17b38200043880,0x1200c30e0ad0afa,0x6300000d4001a300000,0x401003fa060006034000,0x22e0002f470ca01dc26,0x71f40a864c4400e30d,0x7a00043380020a694b00],#[0x656b02a09000000024,0x1730cb82000000000000,0x8c0330173,0x40d402d00049390540c3,0x80000510000000c47258,0xbc0014d4000000000098,0x91ac7260ac00000048,0x229400000064440000,0x8198a18002021115d138,0x411000114262523102a7,0xa140407c16000000e000,0xa54707985d000000311,0x9400000000002d385ac2,0x21c0fc0008e000000010,0x3d81402d800009201a0,0x546000206c0000000001,0xb04893c8050000000000,0x41f100017a600090200b,0x700c402c817c3331831c,0x11e0001217bd000060,0x5c000839000243704c0,0x80c00060c10da0001352,0xccf40014d50000148001,0x1045000000100f055ca7,0x8001427048000033704,0x9f046000000217a8df9f,0x418229808a43869930,0x96000855600444d8500,0x412a06c0670318194424,0x2679c10]]
set_option maxRecDepth 16000 in
def g238D8 := limbs80 #[#[0x88210541204405008010,0xedfdebfbdbbb79fd4250,0x9844d611198d85636fff,0x2099441651198c456313,0x50829888962239848d61,0xdc203459411640458817,0xdd40378c0dd3037c80,0x4d88d16237940dd50379,0x64d94d16534d90d1643,0x162645859d50675019f2,0xc51611459591646458d9,0xd851e504754111651458,0x77541d36544595136344,0x6574591d16374589d161,0x595254d8551622458491,0x96116284586136256d49,0x8d4821520458a5161945,0x38c80e12038d5021540,0x3238d40e15038cc0e13,0x8e24238508e232384c8e,0x588e35238948e1523814,0x38594e35438550e26238,0x5268d45a151684c5a265,0xa15468d4da15368d49a1,0x4c615318d44615118d51,0x88c5213148d41215048d,0x148d4522514854520514,0x16548d4d215348985216,0x9e15278d45e151789952,0xd51e15478d4de15378d4,0x58585606158945615158,0x6258949615258d856261],#[0xe0008d8962625858960,0x8b07806204f0380250,0x10c0f90eb0d60c80ad0a,0xa118917615d14b13a120,0x520e1f71e41d41c31b21,0x2a729028126b25724022,0x3131c3012f12e22c92bc,0x3a138e37b36b35733f3,0x4224154063ed3e03c83b,0xac49548146e45f44942f,0x554052250e4f04d54bb4,0x5e55c95aa59558056b55,0x9f68066865263761b5fe,0x77457277056ec6d56b96,0x7fa7e67c87b079177575,0xbd89c88986d855833819,0xa94393391e9058f08db8,0xa139fa9d99c09a898496,0xcdaaca97a77a5da40a26,0xbb85b63b45b20b08ae6a,0xc35c1ec04befbcebbcb9,0x1a22050005249488fc4f,0x13070c42489141414205,0xc0e28c402e242162a1a1,0x60aa25d624bf544aa020,0xc1896eb125dec4975892,0x6e0c4a202de604262025,0x77d22136e321be604101,0x55f80979b02535890dc4,0x2be011920afc03be3a2,0x25bf94497f28917602b2,0xf490d7810ecf9125d9f2],#[0x4601bf1814fc81204069,0x8fd01446d03280abe124,0x1f9812784110205b0b12,0x2204067e408fc811981,0xabe1244601af10220f8,0xfc605b381898808c0328,0x6ce0443f02370c0c9811,0x413dfd8425b679894203,0x221e1dc088c790487cb8,0x24be0125f0092ec0251e,0x2633fb22533f8244f7c0,0x98c9f209ac0e704e4ec2,0xc14df8012dd804b67c00,0x24b0db8273bf2096b22d,0x9ed27962295f00221fc0,0x4527f2c898f904a4f2c8,0x39739129870e228df600,0x6b90df04e790487cb841,0x3ec225a73cc08a086f82,0x2e4b9894379043f26226,0x63f9029e481c7068c46,0x140e4adc016f80483f7a,0x29398b1c94ef884884e3,0xd7210f8281f00225f801,0x913dfb904b72090cff40,0x14f81c20a09e72258dc3,0x5067fa06b9087c141fc8,0xd3847869f6112d39e604,0x253fb9018a1bfc8d087a,0xc1246831f932389cc8e,0x6c0afbc3039e181dff8f,0x1e1819b7b6066f]]
set_option maxRecDepth 16000 in
def g238H8 := limbs80 #[#[0x200002062d0810a14503,0xc091020c00054084800,0xca010000202264448000,0x28136207010420200002,0x2020450608100031e00,0xa5614c04140ca1240003,0x440015000c60c000098,0x3088804041092e24896,0x14197007000e06048b30,0x8a8c3c00004482810510,0x28b00003860e007810c1,0x51644a8514081000410,0x3a25d84045829104650,0xa18206006c60a080800,0x6107818e3821f1a04581,0xc1860460381025c1894,0x4e0c007801d161448106,0x30a1a001255808809100,0x70a0018e3f196830da0,0x8a1400049b61ca60000c,0x7047498bc08d295c023a,0x3ba2331372000101aa41,0x3101ca573003a017b0,0x2d1d1496000000f50000,0x51c384d90c3411,0x5c4108000010d00,0xb834da3d70b26b244842,0xc0017400009bfb2e1608,0x30af08d7c71f84824,0x7c23ca42731221d60000,0xb0a5abc27e89c40dd616,0x48c2280000029e8b963],#[0x40d4000000021300001,0x4fa300018390000000,0x3bd00d8000000008c00,0x9016c00000000000c094,0xddaa46431d00cb092895,0x24c000656c0000809a0,0x891cc00000e4f37f0001,0xc2a102000023d3440c5b,0xa3ea177c439825b21a90,0x8098028b03a08d2cb68,0xb680f44671a6f22bc000,0x30a6886642f51a400,0xc25d034a0e98001c26a,0xc580650203b6eb49f48a,0x46c4820000c033189e2,0x596e402fd06ecf7d0001,0xb48000175a04de0c5624,0x10ac0782ab7836a09371,0xb000118b800000008368,0x23c018000183ff462c4f,0xd18820fc2,0x100aa3d941540000,0x24065580520000000000,0x4700000368c33200000,0x1bf0c34000605942b4,0x2e61ca81472378000427,0x4180502169c1b702ea0,0xac14b86e505640cc8448,0x214b48f883612aea00,0xa06a029a0de436203500,0xf8ad09f24466615c808d,0xdf01290ec5a67f4d0219],#[0x2427a4514000010a10,0x340bb809f11009bb0128,0xcec95650c6106a06ca0b,0x85ef92f891681b801540,0xe046c00020ea61460001,0x87800010d1497b0e8c0c,0x1212617c81d200030,0xc42c0076800000690000,0xc270000000020e,0x904c000681dc0ae07300,0x3000103cf030537e0001,0x8ce76d0c3f01f4000611,0x804c0002104000123910,0x8000000020c1691706e7,0x3f80364078833400000f,0x6b807dc0a913258bb40,0x18a2c00000000000,0x4f000000000000000000,0xd950d6a793092bce7b0,0x8000129c800000008391,0x3b20003003a0c,0x25aac86412500,0x9cb8704bf4640000c278,0x4a800000014e910cc242,0x82980000000c2b0031f0,0x68ecc3de8468456e06c4,0x6d0000c16b81c0000407,0x3033c0cfd50a06e10,0x7028a02bb019e8618ee0,0xbf806800b10228000212,0x3e5c0002122cb1103190,0x8409d86d8000017d41fc],#[0x1107c24322021802fec4,0x11311460f9086b869d2,0x242de400821b,0xe6a339c1940000000000,0x14d2e00e000000024,0xe8b5f029c0000a760000,0xe163634810a057478638,0x8672224c95590cb00ec4,0x746d8000303f51aa00ac,0x332444000006560e105b,0x11ec0d0888200010c390,0x9035107490c060500001,0xc5295a838a000311600c,0x2a0e9be40720161abba3,0x831eb6e504680001670,0xafe906c31910b23d9800,0x94b400000000000156f0,0x8937b81c711a000008c5,0xb9c27502920530000105,0x85a80004188c12d83dc0,0xf020b205845f0f7b41aa,0xaa2558010b39490c188b,0x83f601d0100824c0de72,0x9d6e200002b7c9ba851d,0xc800c2439c0000297422,0x18a020e9d8486e102f0,0x701490dd00c6c44f8840,0x79619e0ec620aa92b00e,0x57400041d581198f570,0x11349574110,0xa46b0dc04800012e4800,0x8b40000000c01a00020],#[0x1120786cf3d7409b0000,0x438790c308c408,0x3b380000000000000000,0xc07e000300a6f000000,0xcd0841408b8080000000,0x80b40558000000085c45,0x90000000098200000121,0x2c813342a2000000021a,0x838102781630b4e05139,0x3830fa5db46c624ec389,0x6b4250200f015a0c,0x34e0588000cb6588e00,0xc34406ae0a740220222,0x430000c08621a7146000,0x6124df80f6844f96964,0x4c39710640002a70c07d,0xa10170c0f70da80cbc0c,0x416ec258aa2c0,0x592b0000000000230000,0x47c00609f20000012a11,0x30,0x238800000004454,0x630c0000000102a000,0x32bd000042d000000,0x1c2cb80d10a860b7cb7e,0x1468cda73883af04d462,0x2b70b7a05a0866021f0,0xc1c5234c1b3c1434446,0xd3091811a304c405a000,0x52b0602047821600019,0x10750000037a,0x1b8000c2200000000000],#[0x29cc04261cf000080730,0xe00000001728e181d6e6,0x327055c000117,0x80000770000000104500,0xe4218018e1b580000000,0xa044488269822404ca06,0x39420296153cace00031,0x82738424000418b00f9,0x10652311000,0x121b00118bc40,0x40717848400020aa4c4a,0xbda7b70000013508fce5,0x396110c423000011192,0x6c383840c0cda0210105,0x49085c0000000040e224,0x862400000000ba903a00,0x1474847a0001,0x200011660145000,0xbc68000003000008d980,0xd0cf86a90d180000001,0x40645133957b099000,0x81e52be801580eb23240,0xc000182a3248800002eb,0x12e15b4197cd052e5058,0x8df0b90000427d21801,0x40f4000242580000001,0x3240a1013fa3580cb000,0x93ea0398000100413d84,0xd0c401dbf02041c7401f,0x64f7927b9130000006,0x88d4000403141f8bdc40,0x180e004b80004182],#[0x800000001164c0d941c,0x23b80000000433506bf0,0xe00000000016000051e4,0x8a1cd927984ee2b8a10,0x16f4083a700c1e291ce0,0x4034986c00006994402c,0xaac17942c48e2b4e1ca3,0x8923213e012817a24ed0,0xd0000188c057c1bf9f13,0xbb00000100000392be6f,0x1f3c00060614ac600000,0xbbf440c41d08ad6,0x60bec4440558000000,0xbf125ac89db0640,0xc085c8bb8000125dc02e,0xd6840981319570000609,0x46a8000000011,0x49ea00030b300000000,0x41a5818a0000000000,0x80780006415000186800,0x548ef80102d76589c093,0x17000081062550221a57,0x7c0000000028e00020,0xb8886dd0b580000000,0xe00000976b93cc000000,0x9c7a2481398000093e02,0xa8721ce760214765c006,0x414124cb1dbb477e58,0x854b071901b42c201440,0xe74a00024adea320000,0xe340d1824805e12dd800,0x95840000000c11c00033],#[0xa04940000538805b81a1,0x4ee10a86c210f32e880f,0x3e68000602f51e284a90,0xb0000000000580000000,0x3da1c601779634000004,0xd6000094de0e5a6,0x180f7095c091c1da,0x4001bc00018399123800,0x887e070e0bc427a05022,0xac3b082ca0acc2550000,0xe90000000005b008be13,0x81bf0c900b946eb81b22,0x9693412ceff9711,0x28e3c22c96b10eb800,0x0,0xc2ee001400051640000,0xd820d70000a07a1c8800,0x101e03,0x1958906b00004034]]
def g238D9 := limbs80 #[#[0x284409004108220087f,0x42ba39a1189006a1282a,0x8a478a20610204c43bcb,0x801000096003a0012826,0x900180012000900085,0xc0]]
def g238H9 := limbs80 #[#[0x10032ca0832c54000cd,0x4310800b6060490070,0xc008534058004000c0c,0xc30010000001c85170c7,0x45093085420001068401,0x1c40000c7204302cddec,0x51047404e21604f303cc,0xc000c92424fc94337900,0x650002058407917fc02,0x7fcda10569176024418a,0x1048650602c411b0,0xc1bd2195140000813800,0x15707ea5d8000498826b,0x2051d96c000e1e80000,0x946981f2951820905200,0x821e11c808400044f,0x49845b009c0220030000,0x1809a18789b102a81371,0x1103214e53a778412c56,0x2439007395d,0x64000c20511f00038610,0x3004101703ac1c306dc1,0x2150d1f451c4e847610b,0x5651c4000120c000d469,0x10001066000205309f45,0x45e370012a364000377,0x1a905c00de24e04bd05a,0x83019000047008632454,0x3000a907946740,0x54300000000002031253,0x8545f800000011130000,0x415000084ee01d0de11],#[0x4190000000276509a400,0x9d605f00000001d7d275,0xfc0005114000d1710635,0xc90420d45f746504,0x129c4d707981b8000000,0x3f0002005c4da0760483,0x196a12d059c00081d10,0x202f000294085f000,0x894290002464c1c8000,0x2011000211580095600,0x148257304c420e04000,0x860c6080000000000000,0x38cd7c25b42180000000,0x940a000040f703e550b0,0x44a80008950000000306,0x6c000000019f5555,0x6f9391dc101b807f2110,0x810a80d241055ed05e41,0x93700e0000000c61,0x59000306109100000000,0x61000000c800000013,0x40411800000000000000,0x94b76489640000003057,0x7598340db0238183427c,0x8000085c0005d7a674c1,0x27444229528214000491,0x49484c000000226d41ce,0x8932012805a01800030,0x11660002248000303,0xb6078011587b406a240,0x80ec00025dc000c,0xf452c1f407b010f26300],#[0x10b4034000c94e0751d2,0x80d60500000000e53e,0x4c1e877901a000041100,0xc10b109c6060840d7840,0x5c00744e64775110077,0x54000496804f010442a0,0x444f0000000003f26a00,0x51f910606b145100140e,0x670000033009e46695e8,0xa000000080a413700030,0x846813800ae006400274,0x91e114c0b83710d95183,0x121200000000000000c,0x74110000000000121000,0x95000950800000000494,0x3]]
def g238D10 (j : Nat) := if j=0 then 0x3f else 0
def g238H10 := limbs80 #[#[0x9ac00086453c010ae006,0x2061535145729000b9,0xd9482657120019289c50,0xd274898a898101061a88,0x4c547da000000301d603,0xc00028c92294b0199f14,0x4c0088d0949326c2146,0x8d2704a3669ca8711435,0x13341569d565310925,0x2140784571]]
def g238L : Nat → Packing
  | 5 => (3,5,5,0,0,7,0,g238D5)
  | 6 => (114,4,5,3670093,103,11,1071,g238D6)
  | 7 => (475,3,5,2162789,103,14,1083,g238D7)
  | 8 => (136,2,5,589834,68,12,1057,g238D8)
  | 9 => (10,1,5,65537,0,8,1035,g238D9)
  | 10 => (1,0,5,0,0,0,0,g238D10)
  | _ => emptyPacking
def g238I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupShort 1 59 0 7 2 3 g238H6
  | 7 => lookupShort 55 353 6 13 7 4 g238H7
  | 8 => lookupShort 218 1193 7 15 9 4 g238H8
  | 9 => lookupShort 76 419 6 14 8 4 g238H9
  | 10 => lookupShort 15 67 6 10 4 4 g238H10
  | _ => fun _ => none
def g238 : Forest := ⟨238,10,fun i => g238Y[i]?.getD (0,0),g238C,g238A,g238L,g238I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P5_0 : block g238 5 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g238B5 : block g238 5 0 3=true := g238P5_0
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
theorem g238P6_52 : block g238 6 52 62=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g238B6 : block g238 6 0 114=true := (@block_merge g238 6 0 2 112 g238P6_0 (@block_merge g238 6 2 50 62 g238P6_2 g238P6_52))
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
theorem g238P7_435 : block g238 7 435 40=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g238B7 : block g238 7 0 475=true := (@block_merge g238 7 0 199 276 (@block_merge g238 7 0 7 192 g238P7_0 (@block_merge g238 7 7 96 96 g238P7_7 g238P7_103)) (@block_merge g238 7 199 140 136 (@block_merge g238 7 199 96 44 g238P7_199 g238P7_295) (@block_merge g238 7 339 96 40 g238P7_339 g238P7_435)))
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
  · exact (rfl : block g238 4 0 0 = true)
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
def g127H9 (j : Nat) := if j=0 then 0x1c0 else 0
def g127D10 (j : Nat) := if j=0 then 0x8d102ff else 0
def g127H10 (j : Nat) := if j=0 then 0x482076000 else 0
def g127L : Nat → Packing
  | 8 => (2,2,3,0,0,6,0,g127D8)
  | 9 => (3,1,3,0,0,7,0,g127D9)
  | 10 => (1,0,3,0,0,0,0,g127D10)
  | _ => emptyPacking
def g127I : Nat → Nat → Option (Nat × Nat)
  | 9 => lookupShort 1 3 0 3 1 0 g127H9
  | 10 => lookupShort 1 11 0 5 2 1 g127H10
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
def g191C : List ColumnInfo := [(1,0,190,0,10),(4,0,187,0,10),(8,0,183,0,10),(2,0,189,0,9),(16,0,175,0,9),(6,0,185,0,8),(18,0,173,0,8),(32,0,159,0,7),(128,0,63,0,7),(33,0,158,0,6),(34,0,157,0,6),(36,0,155,0,6),(40,0,151,0,6),(48,0,143,0,6),(130,0,61,0,6),(132,0,59,0,6),(144,0,47,0,6),(37,0,154,0,5),(38,0,153,0,5),(42,0,149,0,5),(49,0,142,0,5),(50,0,141,0,5),(52,0,139,0,5),(129,0,62,0,5)]
def g191A : List (List Nat) := [[],[48,65]]
def g191D6 := limbs80 #[#[0x701971e192645801d951,0xe2c203900e5859582605,0x11f88282b]]
def g191D7 := limbs80 #[#[0x5c065e1d651978259465,0x195825c0656057019565,0x60076545655c86559571,0xd9551616765447658551,0x59665dc9656176158587,0x59574d4587d9665e1772,0x9db51a1974d46765d351,0x5b3e66dc7b61e65d8585,0x66ebd579ad753e9dd35a,0xb8de9bcf99eb3c65bc77,0x10464d1d73ad759e97ce,0x8ef644e0e494d6086365,0x9e7e49e665600e492e64,0xa62e4960e4a4665633e4,0x855594965946e60860e4,0x8a8e48b2e4855e4849e4,0xc0be60cce60c0e60d4e4,0x58be482be1c0ce482ce1,0x9c5e49c1e49d0e19b1dd,0x5e0b0010e49d1e49cae4,0x7c5914c4910a360a2238,0xbca5a62891f4769b8691,0xcae6b7cd7b40ca310ba2,0xed35cbd28c630bc14f93,0x1d0f86110770f83c540c,0xf6184c380e170561b401,0xa14c60a6401c13242210,0x8909a4a23a39216304d9,0x1280417908979d025bed,0x43d0246018e34112f866,0x601dc08c023d02400400,0x3e242205fe4c26dac844],#[0x10012fa091ef205bf046,0x285f812a405480ad0100,0x236c780880050bf02500,0x180300640420201f620]]
def g191H7 (j : Nat) := if j=0 then 0x3c else 0
set_option maxRecDepth 16000 in
def g191D8 := limbs80 #[#[0x5c8655c4655c06559465,0x585511d9519c46599465,0x9d951995515d95159551,0x5d56159561d9551d4551,0x5c565d85619d56199561,0x5da65dc965dc56599565,0x597511db51d96659d665,0xd97519db51997515d351,0x997615d76159761ddb51,0x9fe7e9f67b9de6f97e3f,0xcef1fbf6fbbbedfafe9f,0xd7f5ed775bd3f3fcfb3d,0xdf37bdeb79ddb6fdbb6d,0x61fddf6fcfeef9fdfb7d,0x846086198018521c7407,0x595c138224261060d831,0x9a198068e9d9d4e65713,0x984802611a0d8368460,0x7205f9c417d71044e0a2,0x599d01657405b5cc175,0xfa0417d810519d815a75,0xc8245650565941758205,0x256750989d02617409c5,0xe760d49d437172155594,0x7001e1c03d650d459433,0x861d9398764e9d84038,0x594c13825c4609819806,0x489a651e659473586326,0x9782226e048338220de0,0x8224761cd358134a618a,0x2ca614b7b82260e04933,0xa9d9c6976724595c1d85],#[0x19c698671ad95c696571,0xf2986765e09b33826daa,0x585487615e1d8778761d,0x23cd6050338238de04e3,0xcce0a1258644b6111338,0x60417b8288ce0a21d878,0x8079650e059428565061,0x5f87025e0801f8700ce0,0x824dedc934b87023e080,0x5a5d9568e6559edc9533,0x3e1967b765a5e1567b75,0x1967b8559ee05679815a,0x9498764a61d98b6551ee,0x60001ee0971f815e261d,0x2301d81a41340fc0c40,0x4a04343cc38833c2f829,0x486f86886285cc57c508,0xc9b092c8d084c7f87a47,0xc44bd0b9cb14ae0a80a2,0x14ed8e64dfcd74d14cb4,0x91550c5065010fd4f68f,0x4193b53412dd2792151b,0x8562d5c556d5354cd48d,0xd8958297d17696fd6c56,0xafdab9a75a0d9a594d8e,0x75d1dcb9c49be5b85b41,0x5fb1f51ef1eb9e31df1d,0x2561de1a21060a206601,0x5a4ee4623ea36a32e2ca,0x28227ae7426c66565ca5,0xa8aa4ea129d699a91e8a,0xc383718282387838aaf6],#[0xe861a213a3b982629841,0x136991528430e1d99182,0xc504d2096343c3242814,0x7938d1c8711045498458,0x2080a102bfbc018f3009,0xbd00999dc060028ff012,0xd405b8848d006bfd0096,0xbfd0094f980132fd2488,0x251ec088fc40b799d026,0x60447e2059e34445b2e4,0x6ae3a08c7f2053f9028f,0xf0e0986371b08c3d2110,0x230016fc8094f440f67,0x70129fc3009800bbf880,0xa5813d9f012d9f012dfe,0x63f860135dc404e79f,0xc815402dfcc025778032,0x40313fc8b81459f0129f,0xf68067ff0035f80257fb,0xfc012de674098ff004af,0x2df3004c900d799d0263,0x33b80d7cc01333b80c40,0xff4025bde804c802a403,0x4d7a012def4026bd0096,0xa04d7b68135e804b5e80,0xb6015b00ad8052c035ed,0x5b7bd026be60129e6012,0x1b7f30022b3b80d7cc02,0xe770190059f88e011920,0x33d1031f4e095e77019,0x1973911a0245f880990,0x70253f860130f76808c8],#[0xc97026d1e0c046400d77,0x4593b808abc5570118f,0x4e0e0228f9c1c0469c1c,0x27e04d277011764ee023,0x8d784fc0982f4f011a9,0x500a80190032006193b8,0x7eaba0239f98026]]
def g191H8 := limbs80 #[#[0x201a1ce0a50041c1180,0xa70f0380313850400,0x41d57a800004731a0000,0x20000840119000020917,0x189288e581c000025300,0x3360000e7f3186cf003,0x10000152002751582e88,0x155182c01135]]
def g191D9 := limbs80 #[#[0xd9761d46655956154465,0xefefeff3f7fbf5f6f76f,0xc41ae00174bffff7f7f7,0x9ad44aecb077262b9025,0x8bb141d8bcca5d6534b0,0x65aeb2d85d2a6ec52762,0x29376a93b545daa0ed5e,0x24eb9175c9baa41d556c,0x5c854e2117114b88b5c0,0xa86d943cca19650eb289,0x6d32b9dc9a6e2d276093,0x2758db2c7d9622e31f65,0xec736538b2945c7a2ed1,0xae2ed7365b8b2dc9d8e2,0xc9d562eab26558b2ac9d,0xb28c9d762ebb265d8b2e,0x599b2bc995e6e2f17178,0xe0f619c2503002c00336,0xa3d8740d91942f05288,0x600b795e29a4f0959132,0x5029e63aa718dc1a7322,0x1a905009c12f24946a88,0x2361ebf576ad958aacd5,0x750e69c63786cad159ab,0x905a043f77ccf55e23b6,0x723e46d8bd13e2043284,0xc2b0e0c539a6a4c49612,0x10343429b3100e344461,0x2c4068c0092c48aa028,0xd81079c0131f3c410fbc,0x67fe00a580223c090fd3,0xa0031006200c0033fe00],#[0xc03320197de019005300,0x256c02a6019900c98064,0x9806200c402b201af80,0x67e006bf940263ff6641,0x318031d00cf34066b80,0x7e0065a018c0195c0318,0x15fc015e80570058f024,0x960083ee1002870057a0,0x3000c003000c0033f402,0xc00332019900cc806640,0xc4018803000c003000,0x33f0035fb0801410062,0x600c740318033f0]]
def g191H9 := limbs80 #[#[0x490470c1045040003040,0x21000830c81063430020,0x5900004208e0c328207,0xc480071c0057000cb00,0x97941a593706c000000,0x800000d01030001fdb80,0x494009a400d3c000b43,0x3714341af20000000,0x98a55b00305002048800,0xd0284ccfdd8555279451,0x25,0x1ea000000000,0x9118001a800c4c000000,0xa2b0000031e000000015,0xed000248ce0014703f4,0x80af1766c00d40000f80,0x108000005c3302db6,0xd001320064327dd39131,0xb0f52100024000000001,0xcadc000020e0003c044e,0xf8c6285760db46ccbd1,0x648954f856710800d340,0xe880000000002260006,0xf05b3a00000594002800,0x8a2617c85658d57d226,0x30243b525b9d7c0b1ac0,0x2c189425c520014ef652,0x9cf72002530003101e0,0x4d00043000000394a80,0xb0033300114d61181140,0xa728116a36001950004,0x29d000354b80],#[0x3a1003c60000]]
def g191D10 := limbs80 #[#[0x66559465d8561d4551ff,0x1822eb92bc25e80700d9,0x5401440c81cd40e2a61a,0x86080a7e00ac015f00,0x140332019]]
def g191H10 := limbs80 #[#[0x302b55120204c109547,0x4d637650002383d38660,0x4c634220b7a69418850d,0x3060000050c1c47507,0xcd130000007ea54bc00,0x114e300000000cc004,0x3034f910000000022a,0x6cc00ed00048a1100320,0x8253c47ac1000194af3d,0x10e0a30f8d82c00332,0x2a79d0221808f27e099b,0x9b3b6bc3a82fb0e2f15,0xa400000000e72912b82e,0x3f0962dc480009000,0x3c0003010008f03116,0xa272900002ce1b810a40,0x4e61b85e44e05bbef11a,0x42805]]
def g191D11 (j : Nat) := if j=0 then 0x6088027f else 0
def g191H11 := limbs80 #[#[0x7000000024,0x190000235,0xec018000002100223a00,0xd40000000000]]
def g191L : Nat → Packing
  | 6 => (2,5,5,0,0,6,0,g191D6)
  | 7 => (36,4,5,1507348,85,10,1057,g191D7)
  | 8 => (116,3,5,2555940,102,12,1072,g191D8)
  | 9 => (69,2,5,851976,67,11,1050,g191D9)
  | 10 => (8,1,5,65537,0,7,1037,g191D10)
  | 11 => (1,0,5,0,0,0,0,g191D11)
  | _ => emptyPacking
def g191I : Nat → Nat → Option (Nat × Nat)
  | 7 => lookupShort 1 3 0 3 1 0 g191H7
  | 8 => lookupShort 10 61 6 9 6 1 g191H8
  | 9 => lookupShort 36 239 6 10 7 1 g191H9
  | 10 => lookupShort 24 127 5 10 7 1 g191H10
  | 11 => lookupShort 3 47 2 6 3 1 g191H11
  | _ => fun _ => none
def g191 : Forest := ⟨191,11,fun i => g191Y[i]?.getD (0,0),g191C,g191A,g191L,g191I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P6_0 : block g191 6 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g191B6 : block g191 6 0 2=true := g191P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P7_0 : block g191 7 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P7_3 : block g191 7 3 33=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g191B7 : block g191 7 0 36=true := (@block_merge g191 7 0 3 33 g191P7_0 g191P7_3)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P8_0 : block g191 8 0 47=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P8_47 : block g191 8 47 69=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g191B8 : block g191 8 0 116=true := (@block_merge g191 8 0 47 69 g191P8_0 g191P8_47)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P9_0 : block g191 9 0 6=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P9_6 : block g191 9 6 41=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P9_47 : block g191 9 47 22=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g191B9 : block g191 9 0 69=true := (@block_merge g191 9 0 6 63 g191P9_0 (@block_merge g191 9 6 41 22 g191P9_6 g191P9_47))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P10_0 : block g191 10 0 8=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g191B10 : block g191 10 0 8=true := g191P10_0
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
  · exact g191B6
  · exact g191B7
  · exact g191B8
  · exact g191B9
  · exact g191B10
  · exact g191B11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191G : graphValid g191 (boundsBefore K127) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low191 : Lower true (varsX 191) (graphGoal 191) 12 := lower_forest (g:=g191) (i:=0) (hints:=1331) (before_sound K127 V127) g191G g191T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K191 := extendKnown K127 12 [(191,[]),(223,[16,67,101])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V191 : Known true K191 := extend_ok (m:=191) V127 low191 (by decide +kernel)
def g239Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xf8000001f07e00000,0x18061d4003f8e67be7f])),(BitVec.ofNat 152 (word80 [0x508924912128200000,0x802094001406679e7f]))),((BitVec.ofNat 152 (word80 [0xf000fc0000f8100842,0xe4186273cb0f18844d7])),(BitVec.ofNat 152 (word80 [0x12851450a508a00040,0x400800128b090a04487]))),((BitVec.ofNat 152 (word80 [0x7f000fe000000004,0x70021838c0c0fe10078b])),(BitVec.ofNat 152 (word80 [0x31830c306318600004,0x300008088000cc00058b]))),((BitVec.ofNat 152 (word80 [0x3f000ffe0f187,0x807c1fc0ff00ffe288cc])),(BitVec.ofNat 152 (word80 [0xa51249224a51405204,0xa2101f40d00068000000]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x3ffff001f01f8,0x7fe000ffff00031718])),(BitVec.ofNat 152 (word80 [0xa24104484829500d8,0x467c00223ea00800000]))),((BitVec.ofNat 152 (word80 [0x7ffc0000001ffe00,0x7fffff0000001c1831])),(BitVec.ofNat 152 (word80 [0xcc38618708e3166210,0x80fb75b6020c00580030]))),((BitVec.ofNat 152 (word80 [0xff80000000001fffff,0xff8000000000001fe022])),(BitVec.ofNat 152 (word80 [0x4082081004088d23,0x49000000000001000000]))),(0x0,0x0)]
def g239C : List ColumnInfo := [(1,0,238,0,11),(2,0,237,0,10),(4,0,235,0,10),(8,0,231,0,10),(32,0,207,0,10),(64,0,175,0,9),(128,0,111,0,9),(6,0,233,0,8),(12,0,227,0,8),(34,0,205,0,8),(66,0,173,0,8),(68,0,171,0,8),(0,64,41,134,7),(10,0,229,0,7),(36,0,203,0,7),(65,0,174,0,7),(70,0,169,0,7),(129,0,110,0,7),(130,0,109,0,7),(132,0,107,0,7),(2,64,41,132,6),(4,64,41,130,6),(40,0,199,0,6),(72,0,167,0,6),(96,0,143,0,6),(128,64,41,6,6),(192,0,47,0,6),(6,64,41,128,5),(14,0,225,0,5),(38,0,201,0,5),(41,0,198,0,5),(42,0,197,0,5),(44,0,195,0,5),(73,0,166,0,5),(74,0,165,0,5),(76,0,163,0,5),(97,0,142,0,5),(98,0,141,0,5),(100,0,139,0,5),(130,64,41,4,5),(132,64,41,2,5),(136,0,103,0,5),(160,0,79,0,5),(194,0,45,0,5),(196,0,43,0,5),(43,0,196,0,4),(134,0,41,0,4),(134,64,41,0,4),(138,0,101,0,4),(164,0,75,0,4),(0,513,171,0,8),(0,514,139,0,5),(0,515,43,0,5),(0,516,43,0,5),(0,521,139,0,5),(0,522,43,4,6),(0,523,41,2,5),(0,524,43,0,5),(0,525,171,0,8),(0,526,171,0,8),(0,527,182,0,8),(0,528,139,0,5),(0,529,43,0,5),(0,530,43,0,5),(0,531,139,20,7),(0,532,41,6,6),(0,533,41,6,6),(0,534,139,4,6),(0,535,139,4,6),(0,536,41,2,5),(0,537,41,2,5),(0,538,139,0,5),(0,539,171,0,8),(0,540,171,0,8),(0,541,171,0,8),(0,542,182,0,8),(0,544,43,0,5),(0,545,43,0,5),(0,546,43,4,6),(0,547,41,2,5),(0,548,43,0,5),(0,549,139,20,7),(0,550,41,6,6),(0,551,139,4,6),(0,552,139,4,6),(0,553,41,2,5),(0,554,139,0,5),(0,555,171,0,8),(0,556,143,0,6),(0,557,139,0,5),(0,558,41,2,5),(0,559,41,22,7),(0,560,41,6,6),(0,561,41,6,6),(0,562,41,6,6),(0,563,41,2,5),(0,564,41,2,5),(0,565,143,0,6),(0,566,41,2,5),(0,567,41,22,7),(0,568,41,6,6),(0,569,41,6,6),(0,570,41,6,6),(0,571,41,2,5),(0,572,41,2,5),(0,573,41,2,5),(0,574,169,6,9),(0,575,169,2,8),(0,576,169,2,8),(0,577,41,6,6),(0,578,41,6,6),(0,579,169,0,7),(0,580,41,2,5),(0,581,41,2,5)]
def g239A : List (List Nat) := [[],[33,83]]
def g239D6 := limbs80 #[#[0x36e1ee1a650d3250521,0x4]]
set_option maxRecDepth 16000 in
def g239D7 := limbs80 #[#[0x58d325052150d3250521,0x659435052158d4350521,0xe4d62505215cd6250521,0x5cd63505215916350521,0x64b6350521e496450521,0xe456350d215916350d21,0x58f8150d216617650d21,0xe49435852158d4358521,0x58d625852150d6258521,0xd917358d215cd6358521,0x6538158d215938158d21,0x59163505315516350531,0x58f725053164f6250531,0x58d42585315894258531,0x5d163585315916358531,0x65163585315d56358531,0xdd56358531dd16358531,0xd9574585315d56558531,0x58f725853158d8258531,0x5915458d31d977458531,0x6456458d315d16458d31,0x6538158d31dd56458d31,0x65f82591316637659131,0x653815d931663655d131,0x59183d893166174d8931,0xd9163dc93159163dc931,0x58f8154d41659434c941,0xd95435854158d4358541,0x595545854158d5358541,0x5916358541e4d5458541,0x5d56558541e4d6458541,0x5978359141e4d6558541],#[0x65943d454164f825d941,0x60d63d454158d53d4541,0x64d8019543e4d64d4541,0x2156458d431d56458d43,0x6156458d435956458d43,0x5918158d439d56458d43,0x5918258d43e498158d43,0x614855d9435938258d43,0x657805d943617805d943,0xe4f805d943a17805d943,0x5d9809d543e41769d543,0x59163dc54364d809d543,0x5916350d5158d82dc543,0x591435855158d4358551,0xa607658d53e4d6458551,0x2156458d535915458d53,0x5956458d5321d6458d53,0x1d98458d536556458d53,0x59163dc5535958458d53,0x6637550d615956350d61,0xe116354d616478250d61,0x6478454d61e456354d61,0x6538158d616478355161,0x650755916366143dc961,0x5d7805d1636578359163,0xe4f815d563e4f805d163,0x66275dd16361485dd163,0xe456350f515916350f51,0x5d16350f616538158f51,0x58f8154f6158f8250f61,0x653815cf6564f825d361,0xb39a797c8fc87e87d85f],#[0x5aa7a7c9f49bc9b79b59,0xb67b35b27b1daf9aedab,0xb5bb4ba7ba6ba5b8db87,0x5c9dbe9be5be1bb9bb6b,0xd35d1dd17cedce6cb6cb,0xa5d9dd97d95d8dd66d36,0x7dcddb5db1dadda9da7d,0xef1ee1eb1ea7ea5e35e2,0x71f61f31f29f27f25f07,0x9fa5fa1f95f8df87f85f,0x74c30082bb00fe1fb1fa,0x18eb2013bd3003ad300,0xc30260b2057eb20472c3,0x60b2096cc3077ab2076e,0x124ecb8e64b18f80b991,0xc38a6eb20d25d2126dc2,0x24d09307d01505d00c6a,0x166cc3197ab2195cb218,0xca256dc2256fcc176ec3,0x25d11d7aba1c57caa44e,0x1e33d01f2554a024d120,0xd1a624d1a324d22125d2,0x5d0306aba3121d22224,0x2815d02b24d0b36ac232,0xd02c05d02d22d22a23d1,0x9d02f07d02f05d02e05,0xb77bd3b66eb24386b242,0xd1b954b2ba2dd1bb2cd1,0x6eb23521d1bd4cbabe2b,0xe805d06e07d07805d040,0xb2eb1ad0e905d06742b1,0xfd1ed13d06d07d06d40],#[0x7c6cba7b6aba7a40b2ec,0xd04a78bac66ab25805d0,0x2dd0c92353c718d44a2e,0x5405d4d546ca5646ca45,0xcb5353ca5347ca5304d4,0x17d0d104d4d217d0d051,0x617853de25d0e501d4cf,0x4be228d25f4a4be129d2,0x45cb720ad1ef0dd1704a,0x7301d4f403d0f517d0f1,0x530096d30005d07d43cb,0x84bb0196d20196b20197,0x33dd1833fd10377d401,0xb1903ed18893d1061dd4,0x90b20b90b20e39d21194,0x9a91d2971fd1147cbb0a,0xd11f35d11c90b21b94b1,0x3dd1c167caa990d0a735,0xbc90d23848c34468b2c4,0xb25a1dd0bf27d3b462b2,0x5ab2dc8ab2db8cb2da90,0x7688b2f690b27788b2d9,0xd2f934d26a35d0e67cbb,0x7dd2d77cd2d770c2d77c,0xcd71c2cd5fcacb5eb24c,0xd0c85ecace70c2ce5fca,0x59cb6430d26031d14931,0xe330d26334d0e336d063,0x11003e00010d25d1154,0x60ed06182a411a071031,0xe06c833c1840ab04b022,0xa26e13308f043e2000e],#[0xa50cd86182ea1650acc5,0x8343ea1e68ee471e3751,0x25f12648ee46322710d8,0x8b0256029a943c9fe4de,0xb2fd9780ba05c82dd967,0x60d7c6983389968c7061,0x993c11d80e7271937b9b,0x14906a80c3f11f44f547,0x9144782311152889435a,0x27dd3b89b44c82591282,0x8a9d541299d4b0a47512,0x5ac4d5d6ae3569ab1157,0x20be15dd2e896f2b4c59,0x4ab1ed8aec4f61db0cd8,0xa3ed11680b3bd9b2cb56,0x6c7b5b9ab0d4769b34b9,0x9c38e14701b7b9ba0dad,0x47563a79d00e6472638b,0x31e08ef57713b11d78eb,0x9c7c73dc1ebaf427923c,0x71ff0fe57ea3f01f68f,0xad847c1de0d504e8204,0xc51e26312087fc3ae197,0xf8157c0468633317f8b2,0x14809e0800d18600900,0xc128601cd08406b04dc2,0x6b0603000e00b803013e,0x206f4184b742300ec000,0xc16883c2010408041823,0x400b0146820c6086700b,0x82f82180481881848400,0x2e3c01c59c5504e45f81],#[0x801f0172084866828870,0x6c210914300ec0920970,0x4e85680e0682eb08443,0x370300a108785780906e,0x90f910033982645581e4,0x1600903b82cc1e0380c,0x1904d82503029c42501e,0x90b21e681a886c1889dc,0x41184d43124705303c03,0x4d45cc358845e40f88b7,0x785f82284a0510a50520,0xa183782e09489446509,0x2601f019c280c606740e,0x811305048812010807b8,0x424c53818332c2185011,0x480082aa03911981cc5d,0x500a042430c1f01541c0,0xa380cc2702a0a11e1c2,0x14823408158493451463,0x502140b0f8322c03c0ac,0xa06474079fb103253e19,0x819b6bc0441a7a8450f6,0xc097b804b206606fff5a,0x49400cfbd78e16023dc3,0xa08e790484f8041d7fea,0x102357cce48330ff1d4d,0xfe694e823ad8f811579e,0x3fba9061067c2cac6003,0xf140ca3fe5808a71c097,0xd6c1040b7d4d6043565,0xd021a44c845862c53501,0xcfbf89045c3843c60fa0],#[0x507996c0c8005fe9f0c0,0xbeb4194e5091dcc0b6a6,0xbb5dfc08bdfd6840666c,0x63fa6021717073b5ee0c,0x6bd79426b9648980860,0x8055862e40147bf89045,0x9082b2fd900087c1f0e0,0xcb8145cfe00042678141,0x70fc74e042fb27a08085,0xe5a021023f3bb2469ecc,0x6bf9200085ad37406577,0xa0bc123ed440e0d7f42,0xa1c1c0ce1bc1e79b7301,0x694ba3040fca183317c,0xb82084ced7819632cac6,0x811fd3ca0434fc504406,0x63e25640432037e5eb2,0x4bda0061dc30177880a4,0x23be0e6804284638c033,0x4d2025c00f49e1a7ef82,0x2b7760eed0a4f040da16,0xed08003df5d84570bb06,0x18f1fd4c8021402ce86,0x3a36ee0430df9e011b3c,0xb9e00c6037fe8c08505,0x77f82086f7fc8781,0x21001d9608008c0fb752,0x586e484e6cb60e5fe6f0,0xad1880d3a2002fd04a4c,0xf061782008e07981e3a1,0x3ce8c00fa9d0827a5144,0x477a545181f7b1aa41b0],#[0x9b5469ab1004ef07ee34,0x3051c393141cec1611dc,0x475aa5180000006c247a,0xe51c9e5d1005381d4305,0x7551e218227cb90747a4,0xb5415909ac2e146c2c6b,0x201b78925257a62c1e0c,0xc32d1cd075b080f7b555,0xaaba38bab728d16370b2,0x5aa105ea0adcb82a126d,0xb81968dae4a2ac314b04,0x2fed8c0bfb63e]]
def g239H7 (j : Nat) := if j=0 then 0x1c else 0
set_option maxRecDepth 16000 in
def g239D8 := limbs80 #[#[0x505214c941485835c065,0x48563505215894148543,0x5d941485735052159141,0x50d21d8d414858650521,0x4858650d215d94348563,0xe05434868650d2161d43,0x5852150d614878650d21,0x485645852158d6148562,0x60d6148574585215cd61,0x58d21d8d614858458521,0x4857658d215cd6348564,0xd91634858758d2161163,0x5cd21e11634878158d21,0x487845cd21a197348586,0xe0d76485835d921e1973,0xd8d215d363487855d921,0x48584d8d2160b6348581,0x551414c5535053161f63,0x5053158d414c56250531,0x4c57650531595414c564,0xd89414c6765053161941,0x50531dc9414c76550531,0x4c5765093158d424c776,0xdd9424c687509319d942,0x551315d9534c56554d31,0x4c7875513161d544c564,0x551614c5535853150961,0x5853158d614c56258531,0x4c57258531595614c564,0x609614c575585315d161,0x58531d95614c58458531,0x4c77558531dd1614c772],#[0x5d9624c5645893158d62,0x58931a1d624c58758931,0x4c78458931dd9624c774,0x591634c55458d31e1d62,0x58d315d5634c57458d31,0x4c58558d31611634c582,0xdd5634c77458d31d9163,0x591315d1644c78158d31,0x4c58759131605644c576,0xdd9644c77559131a1d64,0x59131e15644c78259131,0x4c784595315d5654c787,0x9d9724c5765c931e1d65,0x5d1315d9744c5755d131,0x4c6765d131619744c585,0xe09744c7655d131a1974,0x5d531e05754c7865d131,0x4c5845d931609764c784,0xe09764c7815d93161576,0x9d931e15764c7845d931,0x4c574d8931593624c587,0x61f624c583d893160762,0xd913160f644c774d8931,0x4c587d953160f654c587,0x61b724c564dc93158f72,0xdd13161b744c764dc931,0x505634c94150d3250765,0x595435056350d415d932,0x50d41615435057650d41,0x5076550d41a194350586,0xe05535056554d4158d53,0x55141595545078754d41],#[0x50543585414c96150783,0x58961505545854154d61,0x58541591615056358541,0x50582585415d56150565,0xd9561507635854160d61,0x58941e0d615078258541,0x50576589415916250563,0x55163507835894160562,0x58d41595635056458d41,0x5058758d416056350576,0xe1d635078558d41e0963,0x591415d5645056559141,0x505855914160d6450582,0xe15645078359141e0964,0x59541e05655057559541,0x507835d541e1d6550783,0x61576505835d94160976,0x5d941e0d76507825d941,0x50553d454150f5150785,0x5975150564d454158f51,0xd454161b5150583d4541,0x50581d894150f6250763,0x61f6250584d894160f62,0xd8d416176350582d8d41,0x50584d954160f6550587,0x5d47550d801954361f65,0x1d9435d87650d761d543,0x50c7658d431d56350d80,0x5956350d6458d4321563,0x58d436056350d7558d43,0x50e7558d436156350d82,0xe096350f8158d43a1563],#[0x595435d56550f8458d43,0x50e755954361d6550d76,0x58d7150f8759543dd565,0x5d5439d97150d765c543,0x50c855d943e0d7550d76,0xa157650d855d94360576,0x5d943e057650f805d943,0x50d769d5435da6550f83,0xdd67550d839d54360275,0xd954360f6550d879d943,0x50d63dc543dd76550d87,0x5db7150d65dc54359371,0xdc5436177150d82dc543,0x50f65dc5439db7150d86,0x58d4354685dd9435db75,0x50d51619435456450d51,0x5457654d5158d5354686,0x58d61545535855150d61,0x58551595615456458551,0x54763585516116154583,0xd91635458758d5159163,0x5915161d645478758d51,0x54f845d951e0d7654783,0x1d96354d811d9535d876,0x58d5321d6354c8558d53,0x54d6558d535916354d54,0x6116354d8258d5360563,0x58d53d916354f5458d53,0x54f8258d53e056354f74,0x5d96454d6559153e1563,0x5915361d6454d8559153,0x54c7659553a1d6454e85],#[0x61a6554f855d953e1165,0xd51536167654e8799553,0x54e87d51539db5454d76,0x58f7154d83d955361f64,0xdc95358f7254d64dc553,0x54d76dd1535977254d64,0x61b7454d82dd15360774,0xdd1539db7454e65dd153,0x5856350d61d977454e86,0x605435856550d6159143,0x50d6161d435858650d61,0x5877550d61d954358687,0xe1d435878650d61e0943,0x55161e11535856354d61,0x5878355161dd55458565,0x59163585635896150d62,0x58d615d1635856558d61,0x5858558d616116358582,0x50d725878359161e0563,0x5c9615cd72585635c961,0x58543dc96160f6558574,0x60b7358584dc96160f72,0xdd56160f7458584dcd61,0x58d751d5636137558583,0x5956458c755916361075,0x591639956458d7559163,0x58f8359563e0d6458e75,0xe097158d745c56359171,0x5c9635d17258d645c963,0x58c755d163dd57258d75,0x5d57458d655d16321574,0x5d1639d57458e655d163],#[0x58f835d163e017458f74,0xe057558f755d563e1574,0x99563e197558f835d563,0x58d869d563dd66558d83,0x9d76458d75d9163dd675,0xdc5635977158d64dc563,0x58d84dc56360b7158d74,0xdd37158f72dc563d9371,0xdc9635937258f75dc563,0x58d81dc9635d77258d74,0x1d77458f74dc96361372,0xdd1635977458c85dd163,0x58d82dd1636077458d75,0xa177458e75dd16361774,0xdcd656137558f75dd163,0xd456350f51e0d7699584,0xa1943d458650f5159143,0x58f515d953d456354f51,0xd478158f515cd63d4564,0x60d64d457459351e1d63,0x59351e0d64d458759351,0xd45655d351e1173d4787,0xe1176d47835db51e0d74,0x5935359564d4d83d9351,0xd4f875975361564d4d74,0x5cd43d856350f61a1974,0x50f6161d43d857450f61,0xd857354f6158d53d8782,0xe1153d878154f615d553,0x553615d154d856555361,0xd855458f61e0d54d8575,0x61563d858458f615d163],#[0x5cf6161573d85845cf61,0xd85855d36160d74d8785,0xe1574d87835d361e0974,0x5d363e1175d87835d761,0xd95855cf6561173d9585,0x7d8bf0ff845cf65e0573,0x9f73de77cdf97f1fe3f4,0x75deb7d5fa7f3fe7f4fd,0x9ecfd9db375febf57daf,0xdfdbeb7b6dedb5b5b5f6,0xde7bbf77aeedd7bab73e,0x9bef7dafadefbdd7b6f5,0xbf8ff1f63dbfd7f6fddf,0xa773fe7ecfb9ef3be6fc,0xf5f6bdd6fad757ea7d3f,0x7eeeddbb9f6feddd9faf,0x1ddfdbf77cef7dedbd77,0xe7fcfb9ef37e6bcbf93f,0xbdbfb6f67ebfd77abf4f,0x57c6f87efbde7bbf76ee,0xd5fa9f4fe97cff9df2fe,0xfc5f7bee7dbfb5f5feb7,0x7fcbf87eefd7fabf3fe6,0x3fe7fb7f5fe3fb7f4fe,0xaaab9826dcb2006f8a18,0xd8b2062ecaa05c03ca85,0xb288caab18a480c3062,0xc2092abba092aaba092d,0xa892abba892aaba89281,0xbe34c98a2a4ba89635c,0x5807c80d834c88caa6ba,0xca4ba964ceb295cd8b19],#[0x2ccaa68d0b1a5ca6bb13,0x3cab1e43c8bb02dc9a62,0xb1bec07c83e2a6ba3dc0,0x21fea6b223878b2bec80,0x1e8a7ba9eca6ba9ec7cb,0xde07c823434c89e836c8,0x1cc1e266bb1e403cc1,0x36c827eccb228407c823,0x5c8aba30ca27e34c8a7e,0xbb27c2ac92a82cc8aa80,0x8b9a07c837801cc27a64,0x302b180203cc32805c,0x6fea18069ec3002c8bb,0x6feb20065dc9806c8b98,0xbebb004fab18049ec300,0x1cb00450cb00492c3004,0xc3008e0b2008c2b98085,0x901215cc00824cb80884,0x1250ca012e0b20125cc,0xc14cc01224cb81284c3,0xa25cb00c72c300cbeb20,0xbebb00a51c980affc900,0xfc9010b9ca80e25c980e,0xc9022c8b9824e8b18249,0x982624cb822e4b18225d,0x26aeba026e8c9026c2b,0x2a73c202aaeba03285c2,0x85dc90285dc902e25ca0,0x5dc903025c982cbeba02,0x4cb01e92b201e98b181e,0xca8166ec3814dab20141,0x881817c801808cc0161d],#[0x1a08cb82009cb81815c,0x40c2b98409ec104009cb,0x14ca0409ec904072c38,0xadb2036acb203672bb04,0x2c90423ac883e21ca036,0xca83c1dca83808cb8421,0xa03c71c903c73c883c1d,0x5672ba0546bca83c09c,0x5808cc0526cc205270ba,0x425c884408cb04813c90,0x22c904624c884623c904,0x8ca04a08cc04620c9846,0xc284c23c904c25c884c0,0x20606ac985008ca04e6b,0x6ee0b206e56c986ee0b,0x7214cc06e24cb86e50ca,0x272c3072beb2072c2b18,0xf2b285cfab205c24cb07,0x8c305cc3bb05cc2bb05c,0xb2062faaa06257cb05c9,0x306257ca862faca062fa,0x5eeeb285e99cc06298c,0x5e92c305ebfbb05ebebb,0x4bebb06451ca86451cb0,0x56c987025cb866bfbb06,0x4cc07024cb87050ca070,0xc906815cc06851ca0681,0x986c73cc068bfca06825,0x6c24cb86c50ca06c56c,0x8a99c986a24c907414cc,0x4e4b1898e4b1890e4b18,0x24ca0a473c20a4c2b18a],#[0x4b209247ca89ee4b189e,0xb2892c3ba092c2ba092e,0xa092e5c9092e4c9092e4,0x92e4c2092e4ba092e4a,0x92e4ba892e5ca092e4ca,0xee5ca892e4ca892e4c28,0x25c909abeba094d4b288,0x4c90a6afb289aaeb289a,0xc98a0afb28a6aeb28a62,0xa0a825ca09cd4ba89657,0x7e09cc078dab207624c,0x7c1eca07c22c907c08cc,0x422c90b4a8ba0ac08cc0,0x23c90ae08cb8b808cc0b,0xacb0b215c88b022c90b6,0xba11a10c98ba14c88ba1,0x211c99c891c73ba11a72,0x1166fba11c6eba11c82b,0x2008cc1186cc2118a8ba,0xe73c891e15c891e08cc1,0x24c88ee25c88ec09ca11,0xcb212ac3c892a20c98ee,0xc212c6ec212aadb212aa,0x893009cc12c08cc12c6c,0x12e08cc13020c993024c,0x8257c888245ca08009ca,0xe5b20d0e4b20d0c3c88,0x99c28d098c28d056ca0d,0xcba0bedab20bc57c88c4,0xc20bedaba0bee4c88beb,0x90c0adba8beacba8bedb,0xc6214c0cc20c90cc21c],#[0xc257c88c257c88c659c8,0x657c88c820ca0ce21ca0,0x14c88e014c888815c888,0xeca0dc1fc90d208cb8e0,0xc88e2094c0dc08cc0dc1,0xa0de1fca0d408cb8e214,0xd827c80d808cc0de1ec,0xd811c98d815c88d817c8,0x809c90d873c88d875c80,0x1acb0da6dca0d86fc98d,0x9c892210c98e414c88e4,0xc912473c892415c89249,0x88f81fca0f225c88f009,0xfe1eca0f820c98f824c,0xfc20c98fc24c88fc08cb,0x625c88f408cc0fc1eca0,0x21c98f625c88f627c80f,0x8c910020c98fa24c88fa,0xcc13420c993424c89340,0xb8e810c98e809c913208,0x8ea1dca0e647c88e608c,0x2899c892608ca0ea14c8,0x209ca12873c892815c89,0x14ca10c08cb10414ca10,0x5c890624ca10c73c110c,0xc810808ca10e1dca9062,0x911021c990825c890827,0x11408ca11225c890a08c,0xb6fab19b609ca11409c9,0x650cb1b692c31b6eeb29,0xeeb21b8f2b19b851cb1b,0x8c19ba47cb1b88cc31b8],#[0xb21c425cb9bae0b21ba9,0xc1c446ca9c450ca1c4e0,0x1c08cb29c092b21c014c,0xbceeb29bc51c99bc15cb,0x615c99c247c99be92c31,0xe0b215ee4b1956faa195,0x4c997092a197047ca968,0xb2958e0b2958fab19581,0x195a51cb15850cb158e1,0x16015cc15ad4b295ae4b,0x60e0aa16025cb960e0b2,0x3bca960aeba960e0ca1,0x51ca16a3aca96cafcb96,0x1c996251c995c14c9172,0xc996e3bc9964e0b29625,0xb136bcbb13625c99663a,0x138dab21384dcb1364cc,0x7ce0b217a09cc13aacbb,0x608cb97c7eb217c14c89,0x92a19c823c9178dfc917,0xecc1c66cc39c690c19c6,0xc99cc09cb9ca7eb21ca0,0x913cfac893c09c99ce0f,0x93ebdcb93cbcbb13c4dc,0x484cc994850c894851c8,0x51c89420ecc1481ecb9,0x51c894453c8144bdc994,0x5c81441fcb9444dc9944,0xcb94491c994493c89449,0xb9464cc994650c89466d,0x14e98b194e0ecc1461ec,0x4adab214a8cb294e92b2],#[0xc47c894c6fc394aacbb1,0x8cb1501dcb94c6bc394,0x4c898a92c2186e0b2186,0xcb98a0eca18a7eb218a1,0x39804dc9980a8bb17e08,0x980a8ba980dbc99806dc,0x8c0eca18c14c898ca9c3,0x8adc998421c998408cb9,0x6cca18e72c898e27c818,0x9c91d415c89d27eb21d0,0xcb1546cbb1548ab29540,0x819651c899441c99520e,0x99251c899051c899653c,0x9e4fc919851c89981fc9,0x40eca1a472bb1a20ec99,0x1dc99a008cb9a46aba9a,0xfc99d809cb9d608c99a6,0xc89aa08cb1a809c99da0,0x81ac08c99b01dca9aa25,0x1b21fca1ac25c89ac27c,0xb423c91ae25c89ae08c9,0xed4b2a5ae4b1a5a08c99,0xafcba5ed4caa5ed4b2a5,0x4b2a66d4b2a60d4b2a64,0xb225617c8252dab224ed,0x8a6c3ac8a6e1dca258d2,0x27623c927208ca27025c,0xacdab23a808c9a7808ca,0xf3c8bb015c8bac17c83,0xc2b9bb81dca3b2d2b23b,0x4ca3b872c3bb88cc2bb8,0xbb3b88ccabb88cb2bb81],#[0xa3b6acb23b672cbbb872,0xbc608ca3baa8ba3b421c,0xc01fc9bbc08cb3c66ab2,0xa15c8bd008c9bc423c93,0x1dc9bc808cb3ca6ab2bc,0xbc2b1008c9bce08ca3cc,0xc23186bc2b146bc2b127,0xa31a73c8b1a08cc3186c,0xaeae4b1ade09c9b1c09c,0xd808cbaea82b1aea14c8,0x8daba2d8e5c8ad8dab22,0x1eca2e838c9ae6dbca2d,0x5c8ae017c82e008cc2e8,0xc9ae227c82e214c8aec1,0x9ae417c82e21fca2e221,0xaf00acb2ee1eca2e420c,0xf214c8af283c22f0e5c8,0xa08cbaf20acb2f27ab2a,0x39c9afe84b2b0a14ca30,0xaca30a3ac930a3bc8b00,0xcab0a85c2b0a84c2b0a3,0x830639c9b023bc8b043a,0x3203bc8b083bc8b063dc,0xf87ab2af814c8af809c9,0x21cc9af62fc9af408cba,0x9ca32485c8b1609c932,0xeb9be482b1be409c9b26,0xca3dc08cbbe46cba3e46,0x83e2bdc9be0bdca3dedb,0x3e21fca3e221c9be227c,0xe26fc9be209c93e275c8,0x6acba3e672ba3ec6dca3],#[0x7ab2bee6fc23e883c23e,0x8cbbee0acb3ee6ababee,0xc9bfaa8ba3f81dca3ea0,0x9bfc3dc83fca9c23faad,0xc0027c84003bc8bfe39c,0xf608ca40425c8c0221c9,0x66ababf67ab2bf66cba3,0x1dc9bf42fc9bf008cbbf,0xfca40627c840608c9c0a,0xc9c0e23c940808c940c1,0x220e08c9c1208ca41008,0x21220c9a1227c8210dab,0x4627c823edab22381eca,0x408cc2461eca24620c9a,0x6cb22406eb1a400fca24,0xc9a4825c8a3cbcb2238,0xc924408cc2481eca2482,0x21fc4dca1f2dab21f209,0x1f491c21f4dab21f4dab,0xec91c21fedab21fe4dca,0xcdbbb1ecdb329ecdab29,0xdb3a9ecdaba9ecda3a9e,0xac29ecda429ecdbba9ec,0xc8a00dbc29ecdb429ecd,0xa1f0b6ba9e6dbbb2004c,0x1f839cb1f0adbb1f04dc,0xf838cb1f84cca1f858c8,0x657c89f6214b9ea10cc1,0x4cca1fa39cb1f64dca1f,0x4cb9dc9ac99dc38cb1fa,0xc820845c9a02754b9dc7,0x820627c820444c9a0848],#[0xa0c11c9a0615c8a0617c,0x3491ca23227c822610c9,0x475c823411c9a3417c82,0x6ac31de6fc9a3409c8a3,0x1c221627c81e06bcc1de,0xc321427c821410cb2169,0xb22a74bb22a9ac9a2a69,0x22c6ebb22c74cba2a75b,0x281ccb22e11cb22c6fbb,0xa68c32281dcaa2827c82,0xb1bb2209bc1a2027c824,0x1c222475bb2209bc9a20,0xbb22410c9224adbb2249,0x1a2075c0a2074c0a206f,0xa207442a20c5c9a20c5c,0x2075c2a207542a2074c2,0x75c8a2074c8a20b1cb2,0x754aa2074caa20744aa2,0x7c821a75cb22075caa20,0xc92221fca21a21c9a1a2,0x2a18bdc222420c922408,0xa1c25c8a1c27c821c6ac,0x1e20c9a1e26c821e21c9,0x75c823017c82306bc2a,0x20c9a4c26c824c09c8a3,0x5c8ac0acb22bec3c8abe,0xca2c623c92c4acb22c22,0xc2846fba29882b22981d,0x290454ba9044cb290444,0x86d332a86d2b2a86454c,0x6dbc228639c8a86204ba,0xd2caa86d3c2a86d242a8],#[0xdcba86ac4ba86d34aa86,0xc929420c8a94394c292a,0xc294b732a94b6b2a9420,0x28e59c828e214c294204,0x9a44ca28045ca28839cb,0x4394c27e38ca27e44ca2,0x44c9ab60dcc2b447c8ab,0x1ca29c0ccb2b80ccc2b6,0x43aa02fcb2a06a43a9c4,0xa29e25c8a9e2ecb2a46a,0x2a225c8aa227c82a21fc,0xa61acb2a61bcb2a223c9,0x209cc2c825c8ac808cb2,0x8cc2d21ccaad220c9ad,0xccb2d06ab2acc6ab2aca,0xc92ce09c8ace08cc2d61,0x8aaa1ccaad420c9ad409,0x2ac0cca2b00dca2ae0cc,0xd40dca2b208ca2ac0cca,0xa6bc3bd66bc3bd2b4b2b,0x8cc3da1ccabda1eca3d,0x7c833c7fc233a1cca3d8,0xc83743ac8b7a24c8b7c2,0x83786cc237e24c8b7e27,0x37624c8b8011c9b7817c,0x7875c837827c837809ca,0xa9ba34025c8b7209c93,0x25c8b4427c83427fc234,0xcc238c27c8384a9ba382,0xca38825c8b8611c9b8a6,0x9336bdba33609c8b8a09,0xb3638c9b3239c9b2e10c],#[0x36dbba33638c933638c8,0x3bc8b3032ca32c38cab,0xacc33432ca33433ca33,0xacc36e0bcc36c3bc8b6c,0xc9b5687c33569bc1b560,0xab5674bab56743ab569b,0x35887cb35675bab56753,0x4e094c3487fc335483c3,0xe1eca38e6bc2b5225c8b,0x8cc39c25c8b946ac2b8,0x9c939615c8b9a1eca3a0,0xc8b9a6ac2b9009c8b980,0xa36410ca3386bc2b9e25,0xb2a10c9b2a1cca36611c,0x5e99c1b5e0dcc3286aba,0x85cb35e99c9b5e85c33,0xaca3627bc335c83c336,0xbca3681cca36a7ac336a,0xc93a209c8ba211c9ba20,0x200023c941408cb3a209,0x3a609c93a409c8ba474c,0x1627c841608ca41a08ca,0x425c8c1808c8c1c21c9c,0xb2009014b00500cb00,0x1cc008cabb00900ca009,0xa182501c980b00c980aa,0x202700b202304b182308,0x26eaca02661ca026eab,0x1461c982861ca02eebca,0x8c6bb014fcb201505c88,0x60c881c5bc981861c881,0xca040eab20405ac981c],#[0xbb0345bc9834a0b20406,0x206076bb0425fc903ab2,0x6504b286304bb05d00b,0x6500b286501c906500c9,0x861c906901ca86500ca8,0x60ca86c60c906c61ca86,0xb208b04b188b08b108a,0xb289461c9094eab20910,0x887a61c8878fcb2076ea,0x7a5ac987a5ec907a60c,0xbe5fc90ace6b20aa54ca,0xee6c90bee6b28be5bc90,0xe7ca8bee6ca8bee7c90b,0x1c28d700c88845bc90c6,0xb21bb014b1b700cb1b6a,0x31baf6b29bb00ca1bb00,0x15701c99bd00c99bca0c,0x5704b195708c115708b1,0x900a196900a195f00b21,0xc295900b2958eab196,0xab296aeac2960eab2961,0xc8938fd4b136fccb136e,0xb938fcca138fcb213904,0x97629cb97500a197ac7c,0x44e3c9976e2c997655c9,0x654c914655ca94455c91,0xfcca14b04c894a54ca94,0x3c9180e2c918061c9186,0xc8982e3ca980e2ca980e,0x919cc0ba99654c999a61,0x99e96b299cc0ba99c54c,0x5b00b225b04b1a5a54c9],#[0xeaca25eeab225ef6b2a,0xf4b2a4efcb224e61c9a6,0xc8a545bc9a52f0b2a50,0xcaa5454ca2545ac9a546,0x2a6a5bc9a6af4ca2564a,0x3a905c8ba88eb2a74d6b,0xaac6bb3a8f4b2ba8fcb2,0xe5bc9bacc0bb3aaf0b2b,0x4acabae54ca3ae5ac9ba,0xca3b8eab23b8f4ca3b0,0xbb3b4d6b2bb45bc9bb46,0x2bc2c0ba3c2c0ba3beb2,0x2fce6b1afa76bb3c28eb,0xd8eab2adee6b1b0e3fca,0xce2b2adae6baad8e6b2a,0x3fc92fee6ca2f061c8ad,0xcabe088b2b0c3fc9306,0xca3e8e6ca3e629cabe2c,0xaa10c0c9bf2b2cabfac6,0xa3c96c2a3a9cc2a3829c,0x3a29caa3e76bb2428ec2,0x25bc91f2c1caa3ac0caa,0x5bca9f49dc29f45bca9f,0xbc89ee5aca9fe9cc29fe,0xc91f6e7bb1ee5bc91ee5,0x3a0a4b4c208ba43a025b,0xa2619caa0663c820477c,0x369ccaa329dbaa324bca,0x4a3caa20a3c2a2076c3a,0xc6ca2c29dc2a249c42a2,0x6b2296e6b228ac7ca2c2,0xc228ce6b228c5aca296e],#[0x22985bca28c9dc228c9c,0xa865aca2989cc2298e6b,0x8e5bc928f07c828ee643,0xee63b28ef532a8ef4b2a,0x5bcb28ee7cb28ee7bb28,0x8b233e9cca2bc5aca282,0xb2b7029c937089c2b3a8,0xa34689c2b40b3bab40b2,0xb2e88c2b82b2bab8228c,0x589c42b583fc93303fc8,0xa89c335089c334c9dc2b,0x29c939289c335a89c334,0x178011e00c000560000,0x31802cc026e021201c4,0x482043203f203b00370,0x64c05ea056e051e04d2,0x812079e075c071a06c8,0x964090e08cc08920852,0xb560ae00a960a3009e2,0xcf80cc20c780c240bd2,0xe620e0e0dd80d8e0d44,0xfc80f900f480efe0eac,0x114410d6108610461008,0x12b81264121a11d2117c,0x147a141013ae135a1310,0x15f415ce158a153014d2,0x1774174a16ec168a1634,0x18c81872183217fa17c2,0x1a361a0819c019521908,0x1b761b3e1af41ab61a74,0x1d1c1cce1c521c261bca,0x1efa1e961e301db61d78],#[0x206a201c1fe61f8e1f4e,0x21c6216a213a20fe20bc,0x2398234a230e22a02252,0x252624de247a24582402,0x267c263025e025982552,0x281027c02752271226da,0x29a0295e28fa28b0285a,0x2b6a2b242abc2a5c2a1e,0x2cc42c7c2c3e2bfc2baa,0x2df02dbe2d802d482d10,0x2f4c2efc2ec62e842e4a,0x30c2309030522fe42f98,0x320e31ce31843148310a,0x334832fe32ca32923246,0x34aa346a343233ca3388,0x364a360635a835543514,0x37c43770370c36ca3688,0x391e38d638a43866381a,0x3a663a1e39fa39b23968,0x3c023bba3b7a3b063ab4,0x3dae3d603d283cbe3c44,0x3f423edc3e943e4e3df2,0x40c2407c40283ff43f8e,0x426c421a41ac4140410e,0x43e6438c434242f642ba,0x456c450444b04458442c,0x46a446744638460a45be,0x47f247b84786473e46d6,0x4980493648d2486a482c,0x4ab44a7a4a324a0049c8,0x4c364bf64ba24b4e4b00,0x4dec4d984d3a4ce84c8e],#[0x4f6e4f264ee04ea04e42,0x50d6507650304ff84fac,0x5254520651be515e5104,0x538c5348530052ca529c,0x54b65482544c53f453c0,0x563a55e65572552654f0,0x57e05786572a56e4569a,0x5930590e58ce58945826,0x5a8e5a425a0659b05968,0x5bb85b865b405af05ab2,0x5ce85ca85c665c1c5bea,0x5e685e1c5dda5d785d28,0x601a5fde5f645f145eaa,0x6150612460e260a06056,0x625e6230620e61d2619c,0x63926348630062ca6294,0x64a8647c645a641a63d6,0x657a6558652264ec64ca,0x66d0668e6648661065c4,0x67e867b86786675c6712,0x691a68dc68ae68686828,0x6a8c6a4269e669b66954,0x6c4a6c086bba6b586afa,0x6dbc6d506d166ce46ca8,0x6f3c6f026eb66e5e6e08,0x70b0706070166fd06f8c,0x724a71f271b27164710e,0x73c8737c733272ec72a2,0x756e751474bc746c741a,0x770276bc7674762075d0,0x78c6787c782477d47788,0x7a5679f07992794878fe],#[0x7bc07b7a7b307acc7a94,0x7d527d027cb87c567c04,0x7ecc7e767e227dde7d9c,0x80a080227fd07f6e7f22,0x8266820681ae814e80f6,0x83fc8396834082e0828c,0x85ca8578852e84c48466,0x8778872486d686968622,0x890c88ca886e882c87d6,0x8a4e89f889d08994894c,0x8bd28b608b028ab48a80,0x8d7c8d3a8ce48c948c26,0x8eca8e948e528e128dc8,0x9076902a8fb08f568f10,0x926491ea91ac915690e2,0x93fa93a69360930a92c2,0x9566951894c6947c943c,0x96c49678962095be9592,0x987e984697ec97869712,0x9a1499c0996c991c98d4,0x9b689b449af09ab69a60,0x9c9a9c549c2a9be69bbc,0x9e109da49d649d2a9ce8,0x9f9c9f609efa9eaa9e64,0xa104a0baa05aa0069fd2,0xa278a23aa1f0a192a150,0xa414a3c8a388a33aa2ec,0xa532a4f6a4baa47ea44a,0xa714a6c6a67aa60ea5ae,0xa8cea884a816a7b2a766,0xaa6aaa0ea9b6a968a91a,0xac06abbcab72ab20aac4],#[0xadaead64ad1aacc8ac62,0xaf36aed4ae8aae40adf8,0xb088b060b012afc8af8e,0xb240b1f2b196b132b0d0,0xb3f6b3b6b35eb2feb27a,0xb5aab558b4e2b48eb440,0xb6f6b694b66cb638b5cc,0xb87ab830b7f2b796b74a,0xba0eb9a0b94ab90cb8ba,0xbb88bb2cbae0ba9eba44,0xbceebc92bc48bbf8bbc2,0xbe82be36bdd2bd88bd38,0xbfeebfb2bf5ebf1abece,0xc120c0d8c090c048c01a,0xc252c212c1f4c1c2c168,0xc3e4c38cc320c2d4c294,0xc54ac4e6c4acc458c416,0xc6b2c66cc626c5dec596,0xc7eec7aec770c738c6fe,0xc970c936c8e6c880c846,0xcae4ca9eca58ca12c9b2,0xcc96cc38cbdccb78cb26,0xcdfccdcacd9acd58cce8,0xcf76cefccedaceb8ce60,0xd0ded0aed06cd028cfe4,0xd2d2d27ad216d1a8d144,0xd492d460d3e0d38ed336,0xd684d5fed5b4d56ad500,0xd882d810d7c6d756d6c4,0xdb08da7cda06d99cd91e,0xdcc6dc7cdc44dc12db6a,0xde54ddf8dd96dd56dd16],#[0xdfdcdf80df40def6de9a,0xe192e132e0d4e078e01c,0xe382e314e2b4e242e1ea,0xe5c0e568e50ce494e406,0xe758e700e69ae662e5fc,0xe8fce8a8e84ce7f8e782,0xead4ea58ea08e9b8e954,0xec76ec1eebceeb7ceb18,0xee34edd2ed70ed0eecb6,0xef88ef54ef0ceebeee78,0xf136f0caf056f00eefd0,0xf2daf28cf212f1baf174,0xf4b4f45cf3faf394f34e,0xf6b4f638f5f0f57cf524,0xf842f80cf7c4f752f70a,0xfa2ef9c4f97cf916f894,0xfbd8fb66fb04fac4fa7e,0xfd62fd04fcaafc6cfc20,0xfed2fe86fe42fe14fdc4,0x890024ffd6ff7eff28,0x27b01f10197014900ef,0x43903e50397032d02dd,0x5b30551051104c10475,0x72906e1069b063d0603,0x8b5085b081b07d3078d,0xa5d0a0509b3095f0909,0xc0d0bd10b670b0b0aa7,0xd5b0d1f0ce30ca70c5b,0xedb0e8b0e3b0de30da3,0x106910130fd90f7b0f2b,0x121711c7117d112110c5,0x13c7136d131d12cb126f],#[0x1571151b14bd146f1417,0x171b16ad1663161115c5,0x18851859182d17bb1765,0x1a4519ed197d193118dd,0x1c131bc51b5d1b111ab9,0x1dcf1d831d111ca51c6f,0x1f571f211ec71e7f1e2b,0x20af207120271fe31f97,0x221121c721a3213d20ef,0x236b231722dd22a9225d,0x24dd248b243323f123ab,0x2679263925f125ab252b,0x282b27d32797275326e1,0x29892943290728df289b,0x2b372adf2a9b2a3f29fd,0x2cc92c712c232bcf2b87,0x2e5f2e152dc52d752d27,0x2ff72f9d2f472ef72ea7,0x316f313930e330a3304b,0x32f332b13267320f31c7,0x348b344333eb33a13359,0x35c935853545351934d3,0x374136fd36ad36573611,0x391138b938533803379f,0x3a613a2339f53999395f,0x3b9b3b533b133acd3a83,0x3cc93c8d3c413c093be9,0x3de93daf3d713d3f3cf9,0x3f1b3ee33ebb3e6f3e1b,0x402b40013fbb3f913f59,0x4153413140eb40af4071,0x422b420941eb41ab418d],#[0x4347430942c54291424b,0x4477443b43f943b9438b,0x458b454f452344e344b3,0x46d746994657461b45c7,0x481547db4795475b471d,0x495b491548e148854859,0x4acf4a754a1b49d9498b,0x4c254bd14b974b514b07,0x4d3b4d114cd54c974c65,0x4ebf4e634e194dc94d7d,0x508150354fc74f774f23,0x51cf518d5137510950cb,0x533752f152b1525551fb,0x5437540953e753ad5373,0x550554e754955467544f,0x560f55e155a55585554b,0x56a9569556735657562b,0x57ab576f574356e956bd,0x58cb58915841580757cd,0x5a0759b15955593358f3,0x5b575b015ab55a8b5a49,0x5cbb5c8d5c255be95b8f,0x5e195dc75d7f5d2f5ce9,0x5f695f1b5ee75e9b5e53,0x60ab6085603d5fff5fa7,0x61cb6197614f611360d7,0x62d562956279623161f9,0x63a163856355632762f7,0x64b56489644d641d63df,0x660d65bd6577653964e1,0x67b76763671766bf6663,0x690d68d56895685367fb],#[0x6a716a3769fd69bb6967,0x6bc36b676b196ae36aa7,0x6cf36cb16c836c2b6bef,0x6e696e216de76da56d4f,0x6f916f596f1d6edd6eaf,0x84d0807f81827f016fc9,0xb06840306830720a40cd,0x88240903001904308704,0x5a4305e30c0681570170,0x8802802e1768801401a0,0xc0d7000834138206f024,0x10a61182e10c70782701,0x25818218050120880e03,0xc40c548b05619bc103e8,0xc0318bd02848238cb41a,0x10bc078c1809d8040d40,0x850062181788c0caa1ac,0x914e05c2e0a0d208fc26,0xb41305c1f5066102f810,0x189e18004a4358191260,0xa10a617a2f850189074,0xa0305ca101c309414425,0x410622d80b8b71442f00,0x1542545b0a126140c1c8,0x40c21015115c402aa85d,0x84b702a0a16d0b50b134,0x610643e2108a20c01502,0x4879614c2d0a80c1102,0x20300d0401d0080861d3,0xe60910280c9705b82c0b,0x102589921c81c04067c0,0x89908897e06c0a0b07e4],#[0x84020a25e0a14ba0e8e8,0xc0901c20a3c81003983,0x140cc48000827c2ec588,0x1602c81ed21e0c428075,0xd444880058368091a11c,0xd42012484e89217c7872,0x2c5203b0758260492431,0xa492e8421522b010800,0x90686d80131014432148,0x2c07e8606c0d18640c40,0x8122390aa1c274170b53,0x450a8a0502a8220ec08,0x827415831d02e0d056c8,0x301c19e16b07ab2e86b0,0x1c77508f0db126490ba8,0x27d8a05a1a1c309106a,0x486209aa2430b57c946f,0x2c4341b95934b91d8224,0x8038084160540300b83a,0xac404280b904ba8c0c81,0x3442efaf0e6e021f5ff9,0x3fa10c8021abd2261a70,0x6fae18a0cc0f80a0042d,0xd349641a129d570c5068,0x3929024b7e1f800cadc6,0xb81a78145e0db6146fc6,0x66cff5450066a7c80084,0x19b36ff000658fd74c00,0x61ff084420225bfc0b38,0x891037f8c4a9804a777,0xf1b6100339bf972edf83,0x1a65e2801092e2c0084e],#[0x67e800840fef4db87080,0x80109d8f90649fa89845,0x2101136ff76c80216c8f,0xfb847d08857629a2fe86,0xacd802141efe9cf1c043,0x82215c5fd19b8ca0440b,0xb0f40086b7f57cb12a81,0xed5435243c24a8010d8d,0x4817ec2825256b4064ab,0x3255f6aa1a922d8e389,0xf4008567cdf8a1216b5a,0xc7e8197de0278d90a8f0,0x1c5f4822b7e7ad032827,0xc8030dcf66051cef9006,0x5e44129fdfb261021457,0x8e1014b3e9208bf74e26,0xffe6065abf6700a49363,0x84dc04333fed37010a9a,0x36700a5a6a053042db5f,0xc043c36ffc86e021aaf0,0xc7d1330808617f2f2009,0xe0e8404347fdfb209067,0x20cb3810d3e414065003,0xa60676fe2088a0cf990d,0x557f11b05010c1ffe656,0xf1e426ce9b4120cd5742,0x80861ff2f04589d7c26a,0xa6c238ff97822e3e1502,0x2359fca4106700a71cf9,0x18f54197b4831a43fe78,0x8149abad82105e64c108,0xd38a019dbda4191ecede],#[0x9d81108feb0d380a5ae5,0x20199dffcd0664088088,0x4223dbd7db810c5fc11,0xd7a7fe3f001301a79c12,0x180a021c5fe230852043,0x6419430c708d067f7fe3,0xac21179b3b60a021ab92,0xff2938085370d3d010b3,0x631ef561142df500cb8,0xc2022d9fc08a0c0860d7,0xf1604066e69e442a2de2,0x6c11a54fe84310604407,0x5506043fb8e8d08855e4,0xb01c1e311780a52767fd,0xb9202901ff88620c0877,0x526f1771846dfa10cef,0x42bbfca900429df724,0x45af0a789bc0d0affa1,0xe022806880f1c0655ec6,0x83343c4af0042e7ff1f,0x405269f102180a52cf7c,0x1952fc26b0400a653f21,0xfe0ffc01990044154384,0x7067408014d8a3d82121,0x8c01086ff15caa4010f7,0xe3c368066b408e08447e,0x148e7ce028d0bd300ca1,0xd832139286c10b7732a0,0x18f147b04255bd83255b,0x90645bf1a02805297f8,0x148afb020ddfef4108de,0x330df1c3a08ef7fa050],#[0x77ff8886c0810f18dbf6,0xe9906523f41358d3f827,0xcd3e69c22cf3538458f8,0x70117b8a58194beadb20,0x41e700452fcbbc019479,0xae022969fd4019475c04,0x648da00695ef5602325f,0x94bfac045dee8045ce18,0x4f6481085c434d003006,0x9f2880033c78e1e000cc,0x327f500646c7d401963f,0xd123c6004691c7002,0x4adf1d39803337c70d30,0x9e31b7ec066abfb30101,0xefa641948fd04d634fe0,0xef97a3032dbc8408214b,0x3a002938b62c3ff29046,0x1c1600cc5f98e80199cf,0x6577fcd3330400223be,0x926084487fe7046ce0b0,0x1a0a9fe5d2504900d46f,0x3356df032273ffc0b120,0xa52f1c64195b99f1c8,0xe0ca47b5502916ff0847,0x6615febc01c809359078,0x9eb95124281a41b9e9e0,0xcbc70e024052ee4808b,0x18111738b240482fd292,0x400d24fc6d049800446f,0xb4e7fb24085afe7d25b0,0x19a93e906407d360010,0xcf1ff4500656f1804],#[0xec0885b7e881963f7e88,0x5df01033afaf7b8a8244,0x500ce47fa46144014d5f,0x7e063afcf2a019ab62db,0x9e484a4fb04a4752851a,0xf1bc1193f9fdd18b81a0,0xa3838a05197f818e71,0x87a80206803e70147f71,0x211acfcc64a200a60fa7,0xa483257eb0c032c1fe26,0x6473db500a48f4831e7,0xbfa042a368a6c10a5ed2,0x499066b5bc14e02195ab,0x912b819cbfdb01923ff4,0x6603327f18d55419cbfc,0x435bf16a0040878ffd5,0x680f967a840ce6ddd35a,0x3297fb603217c8709420,0xe028e75f06e1193fe360,0x55bd832139286c10ae7c,0xa1e9922541a35fd54042,0x218dd3372b410d22e112,0x1f31845019a593fe9320,0x849df59500cd3ee05741,0x34ebe0dc235e79825279,0x3d60220f58088be8ae02,0x44983d08b640f847014a,0x9313e03207d9419263e0,0xfdb0c13000880bf08e02,0x29d0087c76f0b702189f,0xf0a0cba7c8100a4b03a6,0x302122dfc3f010086497],#[0x64021e3f17a0328dff03,0xf2a11836e0c9cffb745b,0x850336df2022b5810dd1,0xe301169f6602a0434658,0x60843708edf61000854b,0x17a03287f8b110336b81,0xf9044df90226fc81123f,0x2281f88118bfae800cbb,0x42042f7fc203213b4104,0x8c37bfad300425303f04,0xc604213e0e2410acbc30,0x810b77461920084a7e7c,0xfff071161081102fe000,0x819675e10459c7881165,0x98c084e7cc604227f0c8,0x884f92a60429f6849cf,0xe4123d80ebf160649e3e,0x7e044d8fc089b1f8112f,0xaf8909833078f8a032ec,0x46efae88197beb66065,0x37b01e1a144f60355de9,0xb01ec7e044d8fc088f60,0x97d068c0cd5cb5560667,0x201977de378232ef4822,0xc7758285eeb0c032d7e9,0x20f68222a9da0cfb0492,0x3603297fb603217fb603,0x648e2a00cb22e1113fe,0xc18c0eeed4c6014d1e18,0xb3206677f95051021830,0x6847fe5d0c48810f5d2,0x2ec0ef082530784ec152],#[0x86f9ec032abd3904085a,0x8887be022cff7fc27104,0x6901e04391e0028f7f20,0x360435be161010bcffd1,0x2149fa85cb02191f5eb,0x658010b6fc8083b7b302,0x9fe8004217f1200ca8f1,0x999f960042a5fb400290,0x9002902193dbf8c22833,0x87d0008427f010010bcf,0xd945ac08647c45aac086,0x27fa001099e989006617,0x293e185410a97ed000a4,0xb227e2c0085913f16004,0xae3c1d6c10caabdd6c10,0xaad9c02998fe32c2014a,0xd7005283f809c042f1f0,0xf0a708db1fba708d67b0,0x34bff7d5833698808903,0xcedf0e8120cdde830483,0x90baf2e80ca5d7870c80,0x520bf3400215bd401,0xc043b75f0a8a0068bbed,0x808bb90b01191fe34f54,0x483377d3e00c140d1b99,0xd44c23165f4c0658d430,0xc002419c3d3971a0ccbc,0xd47066b7c740042b7f97,0xdf20ca1fb4c00668ed0,0xde5241408603f9b211ba,0xc3a82014acff07420216,0x4327d021acfd4100a4eb],#[0x1300894cb0f088337bfa,0x1a38d450437bf73b8b94,0x5702b021ec487e0a0218,0x4a021eccf262b021b86f,0xd81b7010d1f08e9c52cb,0xb4052abfdf858c04353,0x10f5cab4c30b41a12f34,0xf0e12b019d5f87ae2430,0xe11ebc7ea6b0460d21f,0x640a5afe94580332a5ae,0x5d3cded9f880883bea30,0xcdbc56ac611e5e460213,0x1fe7c32c04327fe71420,0x53d6420ca573a37a0296,0x80f626084002fff04029,0x80c887aa20148afc4870,0xdee2490a952ee421c7a6,0xfdc6014839f0224bc820,0x1ac044338e2fca00860b,0x9d2fb08900a5d7cfde7f,0x1fd0010b07cf14c71002,0xfb800848fff95c00cccc,0x2dbf88032d2dfc0010a6,0x80886fb80084bfcbb026,0x9f8ba04267f5d90651eb,0xfa8400447b97d9080219,0x21f386cc106667f212f,0xc38dda008812be6e4d18,0xe00c88f6dc6802181fe4,0xcefc966af37180886f8,0x6cbd0000a406afafd301,0x14b2fa603287ebf20a06],#[0x8c9e3e006557fc2e002,0x7982153fefa20caa37ac,0xd1e10e137b239429bf52,0x4370de49058021fbc063,0xa16f16083313e820300,0xf084094000a707e09001,0x10d67b795600029a4f,0x1366297394c190df82dd,0x828010a872b2014867d5,0x100052b7fae6140cdaff,0xc00052d5e654814997b9,0xfac56042e7d401906fb5,0x849effac560429d847ef,0x708c59c24f7f0d02123d,0x5604213f95b4085d5fb5,0xfdc7e00c9192f06497c,0x13f8c52ebf97b2e9101,0x53fb2c085828f08148e6,0x87803223e8c15930087b,0x60211c7ca844b55c106d,0x66a8eb8a0a80691bfff,0x5032e43c00a0cddf0808,0x403313fe051800866f84,0xe1b5034e7e50064ef840,0x85f71d1a110bdce59fe,0x403323e0a0425bf5394,0x1907e28441ef80891f0a,0xaf860192be4d0642ed8c,0x42219df983faaa400089,0x7ffe30063021ddfe3c36,0xaebc9002165647c00853,0xf491f002170ec956014b],#[0xd5e8021e0ce95c0400a6,0x80217cfa8801480fbb07,0xc0042abf038008506bf0,0x21b0e5701002940cfd,0xc0ff6c280086065f889,0x37f10b0042d367e25001,0x185f4f2010b37ce000a4,0xbfee5000a6360f46a002,0xc4000a437f1326042913,0x31f0b02170f880014897,0x5a78a16042bde5580525,0x5fcb8bcac10d4f179008,0x2f63c01904f811800294,0x2193b3b10085b4d07a04,0xeee880434ebe0dc232cc,0x296de9b2c848087f7fa,0x51837db9406613f8df04,0x8618912f761408a93880,0x279821a1f57b70002199,0xf18302149ec902115413,0xfa8e181985266f5042b3,0x42d382167f0d908880f,0x58384870ef603061db87,0x114dbc087dfa031dbfe1,0x58efc7c8019b673011e4,0x61fec8302195ed88008,0x65ce744a83367e50064,0x300c9dd69ca8067efa60,0xc4c04455e450200a56fc,0xa010c3fd0113d48bc3c,0x724052369ac01975f8e0,0x1a022e3fe9422810c87f],#[0x267d31008334fd4044df,0x45f932f900868bf72405,0x314252fc0336797b5a99,0xcf98141200a6df31c602,0x6df0480085b7c1200214,0x2147f67004697c467021,0xd2112bf1606427a3e0e0,0xa032b7ab0c03348b8449,0xd3a032837d3a032837d3,0xbe48444afbc643034037,0x4933a784e76a20849a84,0x43d95fb4010bced44108,0x1fe47810ccfc98360e84,0x52dbd580210bce0c7ee,0xb301a2ebbd84da7da520,0x419598fb18085c2ff0b6,0x8601953fc104196be590,0x378380858ff0d00cbdc7,0x603267b50320fa0a1159,0xe5ba602199eb32a11bfa,0xe364d66543c7d941925f,0xc7d941921fdba602145f,0xa7fc712180860f5c0832,0x1953fc63032d7cbc6065,0xe0216517f01091fcb98,0xcfdf30f086b03463d3e,0xd37f834c04337e994c3d,0x78808c053a9fc0edc123,0x41ad8440f56b0329dca9,0x33ebaf168f1010e31884,0x110f6037b01b73d21bda,0x1654129dd07a3537e2cc],#[0x5d032c7c9740cbc76edc,0x299b4c18f35cfa0cb1f2,0x7d0a11014c540ff8a220,0x29b5d78b402ca044295,0xb3f508380a5b8afc420e,0x45020296cfca48a080a6,0x3a0044a5bb1a4419ecfd,0x889a3c226b8448fa3f,0x37feb32043bbda3c33c0,0xe9e90149041f480a4533,0xc84b11fa30ee4018228c,0x5b9c148b2540dd9f5860,0x9403f787924e81a7bf04,0x135f01aa044637dbd01,0xff2873b0e96093a06dd7,0x10e01fbd879004e81acb,0xa1f05082241ffb203210,0xf70395510c481144c10f,0x4208d00fde5e9d03393f,0x784457f8ee0305771121,0x9b9ea4e010b37fc08934,0x6116d9b20211bfb22f01,0x33dda5ccab46a9a2d7d,0x86c6c30e0cbdf89e45e,0x22e371eb01989fb35642,0x108efe492b204341fe2c,0x52fbec3418410c6e584,0xf74fe49e350c67f308e0,0x3f8274a5c1ea9f8274a6,0x2504a743c253d00a5abd,0x8869e696010e17d8b381,0xe4018997c155d6c50911],#[0x5c0941022808831ff949,0xfb29d3260110a831ff94,0x1424321f95d49014a047,0xac5090f37c0051c20f37,0xd628487a3040a397f48b,0x413dfa4c30052cbfa45,0x2528bf8171e4d0408807,0x343851fc5090d16c79f4,0x87815b4814b5b7f69e83,0x944903353f55d6c5090e,0x645bad453c9b7bd4287f,0xad343c73af08015128f5,0x7397c0620cc1725553f3,0x3927c6c419c9f9174821,0xa1079b8a121b91748213,0x1fe820430bf4ff541021,0xf5096fef67e2848647e2,0x1ec6b12a93a5cd25bc6d,0x25ba4107505c09749032,0x20213b8758325bf36404,0x8c3f0120a054129ddf9b,0x2f82ea119c16e0a16848,0x63060e8486b3a36b548,0xd090bcffe82e0a168488,0x33f04d270f6946906bc1,0x49f40c7d090f549d2e69,0xc1d090dae6a4b7684878,0xd6fa1008eed09100c60,0x9a4e1ed28d20269c1d09,0x40a82545417025d267e0,0x4d7e4f91010bf7671c01,0x1f32325040886bd9840a],#[0x8507e41070c186010bed,0xc22f9c250913c57fd040,0xca4f83f0941021d1fcb,0x75f9b6781d090e1fe522,0x4781fa481975ec07c021,0x9d1fe2f887490cb799e9,0xcca90d245a1e16899e02,0x6b79001080d84e9042a5,0xfe8000014b0fe2560008,0x8101490fd1412b40875b,0x93ba15b065ce40c767ff,0x35bff1180085cbbdd8a2,0x40fc054021a42f9d2804,0xe1486c00d1207e940216,0xa019d5a32ff808043d76,0x819ea9f9b0033207874c,0x43df08008044d7a04fc2,0x8f1a7f9726006737ffb,0xd047a650201103c76ff0,0xbc2888010c50f1be819a,0x336f7feb008dbf89022c,0x804381fac023775cb940,0x64461f890085441f3844,0x6537f26044d50ccdc30,0x180530d749e02387e474,0xa06518e3a808da799d4c,0xec280a5378d40846fcf5,0xde04321cdec3014aa7c8,0x80a587dbeef02159803d,0xcaafd0d00010d559f61,0x543e2de1820299be3e4c,0xf0875881a30ff526080a],#[0x7f900010a3fa0022943f,0x451fd001178ffc002a45,0xf6620651fd001147f400,0xbbdec280a537ccc084af,0x6df43a085f7ec984085f,0x7e8544085f7e85440853,0x37f822c7f937200067f,0x7f34420434a1f7684086,0x104052c5d2fe21014be8,0x510215bd3b6c0cbc7fd2,0xf021836fb698019fdfa1,0x10b559f2280a5549f2f2,0x17caff4d0810defd9308,0x64657d11021bdf91d102,0xbfb3841014b297d11021,0xb7504052d200f5440860,0xef404052d20cf8810a87,0xab819090f9ff003065ab,0xc0014b27ed300a4d7f82,0x6c781a6e4ce04a793e10,0xe59239090dde031e8f08,0x7e5000524714cbf80cd2,0x9090cd7174a6b41014ee,0x3d992592390911af1612,0x7e00005241eabbbc052e,0xcc40cdca3fa1970810f3,0x820d2fe65cc8aa56f6e,0xa253fa2ddfd1e0410f0f,0xb8d8f800a473c0d383a1,0xf842080a587d0afc6021,0xf8c45e029675f06e11a4,0x2924a838211507041d5],#[0xda819723d3a065c3e270,0x81c790213920704234bf,0xf32ba6c40d0d2e5ac019,0x103307fc5a8196d8242f,0xbe02264794640cd91e9b,0x44ccfd08819d7f2008bb,0xf44255274b9a477e5288,0x72466013ab3c44867228,0x84a806be58890b1f0d2,0x55274b9a401afdd88681,0x5337b7a0325bf364042,0xece5842043f5fccca104,0xccff01933bf2606597ff,0xa28e080a703f742180a5,0x146e10f23f32065fb4be,0x420446fbc6f0461fd001,0x21abe6640ca28bfebed8,0x29733f4606587f2d4e10,0x17b38ed6c199afa87660,0xa42e7afca019b9c7a102,0x2e15f8bcc0437dd2f080,0x77fb8002904ff9d70005,0x67fa000149d3c8000189,0x9acecb08215bcba740ca,0x970afc56021434f3d681,0xb0d7a1640ce27f964a02,0xff06000a58e1397f019a,0x5a9e8280a5abebc0a37b,0x910c8d00b76967f00224,0x170abf55002978f55002,0xca870f196032c05f4b02,0x33270f0e032f15fc9ce4],#[0xa4a7e65360086eaf9140,0x98a4e2a6b46a4d3c0446,0x82f367109bdf21fdf65,0x565269e0223525be5a91,0x1150a57adf081a97073d,0xe852530babca1098f579,0xa57bea52c583a9aea356,0xbab0f3c88e87eb8e043e,0xf89956520d9817907528,0xf7a096a6852abff520e4,0xa4a2f0cae006c3988f45,0xd4a327fca0d09a7a8046,0x9aea8c46b67528a40bea,0xc5e9521d149d1b5d0e69,0x152075a31f1388f4745c,0xee65a561bee0b094e9e8,0xe8342a57dc16155dcb28,0x836af6267826c66166ce,0x4bf1ac189e529a397e35,0x4f7841537db4a65f7841,0xf09932e87651c9ecb24a,0xb8a3ecf0d9e0610a4cc3,0xa3818bf3b8a34703873,0xe131f99d72ca46ba111e,0x951af8cc243e565708df,0xae01561f1c2a260ad3a5,0x1a8e0cac2a3579611427,0x4306ee82842bc6a20391,0x158e142a363850a8f7be,0x4211cfaaca3a41fa310a,0x5fc4059646124e1fb779,0xc348705e1a3345ca1095],#[0x58b0314847e66a3bbe7d,0x41adff8686054b778d16,0x406f663f2f71054908b1,0x86e7ca44c229fa6b46a,0xc4fe14110d4a0f0e3071,0xf74245e41d06919fd3a0,0xbf110dc2ebd4ce0d1f64,0x170dbed6c62b94998728,0x284db55121a3d5474399,0x402c2925fa64d0aeff2c,0x311b865518a1a42b3f42,0x85e7f15b0070a1c5ea6b,0x9e5fb3228a1558bc3162,0x532cd0aa7f4a02d8aaa,0x15cfb18c3438358ad23b,0x815086697caa3a958c5d,0x8fa520d8a8617b208117,0x3c2164245fa1a6b994a,0xe7a37277328ceaa8dad2,0xce651517874533747709,0xbcd04d0b47828a506507,0x5e0a320bd5d909ae051d,0x5c93d141b78547664593,0xa0345e1ed87c9ba2ed8,0xa21be9734035299f5448,0x50546d3c163d4a28ead4,0xabd38f0342a5ea0a8d2f,0x9c0c0c37758293dac51,0x8cd281d7c592774bade1,0xfc8423bd5e9a124fe097,0x52d9cefca10aa6782b53,0x58e97dcb0e0fefe05112],#[0xa1a14d971b55199d694d,0x251e0a2ad4ac717db30a,0x216cb12e6a295997a334,0x851b2cabcd0e169f5833,0x8d236a4cb7c06965eb85,0x1d4f95720c4368b60cef,0x28faf056d85696478506,0x2f750477f443549e6cf1,0x12c6dda32bfe6a8d6dda,0x9c1a28ac43894fa926a9,0x4c09df824d527585951c,0x8b69be8ad3c3dbf65d87,0xe12d4206c22799458782,0x4974626f744872fba8e9,0xcd2aa5f04a97c1099,0x44f40a90c702661d9f94,0xfca5e46cd4cacb3c50b4,0x1b286945dbd9ee1186e2,0xe2b5a51bc9a57693e1bd,0x62e21a593f98a29168ac,0x8f295909966c28a41bbd,0x978f1b48e2b4b1629546,0xb47493c0a84f381a1d2a,0x109e8041a9ecd68d4f66,0xf30d0524632364a714aa,0xc1ec825bfe6e808a95af,0xa2faefb8ac2a5b2af468,0xebba85a539e00561fd85,0x8150807184b216942fe,0x277e4a9c32e78c09901e,0x6b67746562e89d56e97c,0x10d1e5f10d1ad8199466],#[0x2aa9e165f]]
def g239H8 := limbs80 #[#[0xc0b1e010b07000500,0x9110200000501040305,0x8060601001b010d0304,0x153e16022a8508001002,0x519173b0400020a0276,0xf7e00092f496194f3e00,0xd1200000046e0008f751,0x2e0f8000008530800060,0xe5e3ff88c76920cf0655,0x110008bb8a33c683426,0x3a880d810810f6360e00,0x9389e11c0038221fd3d0,0x464c2f16ca4000a7f2b0,0xb4380074851903c00000,0x8a30b6e001dcc0009504,0x298008b99dd22e38cab9,0xd29dde1f800c3fa3e,0x2cfa14882a5100000109,0x13a752c280c6a1c535aa,0x99e1a000c4c000000007,0x5b797841c18daf0004e0,0x4688186d5300000090,0x360000014b1810ec9ec0,0xc3b0c0a0898c040011d2,0x43315e43ee000128499,0x423228e000000ac41500,0x348a56eb273848a10d4e,0x4517931ada1a80b88c,0x40025aafa21b15,0x40c43a706000d671e4a,0x97b226548111ca0361c5,0xdcb000c729f90485fc15],#[0x281c9a16c46800cf9a6,0x61000000000e1b0780,0x15d21748909c001378,0x80cc3d128c4f842b8868,0x5601c1185812843e7301,0x3c80046f9674d18ea02c,0xc9e0cc95d30000e22de6,0xd0ea8520b88ad08a1548,0xed02e24816c5f57e1266,0x6000000e]]
set_option maxRecDepth 16000 in
def g239D9 := limbs80 #[#[0x50d21505215cc655c065,0x5d9215cd2158d2158521,0x54d315093150531d8d21,0x58d31589315853155131,0x5d1315c9315953159131,0xd89319d9315d9315d531,0xdd131dc931d9531d9131,0x50d414c941dd931dd531,0x58941585415514154d41,0x5d541595415914158d41,0xd8d41d8941d45415d941,0x1d9431d54319543d9541,0x5d5435c5435954358d43,0x9d9439d543995435d943,0xdd943dd543dc543d9543,0x58d515855154d5150d51,0xd8d515d9515955159151,0x58d53551531d953d9151,0x5d9535d1535955359153,0xd9153d51539d95399553,0xdd153dc953dc553d9553,0x5516154d6150d61dd953,0x595615916158d6158961,0xd8d615d1615cd615c961,0xdd161dcd61dc961d9561,0x59563591631d563dd561,0x5d5635d1635c9635c563,0xdc563d91639d56399563,0xdcd65dd563dd163dc963,0x54f5150f515da655ce65,0x5cf51597515935158f51,0xd9351d8f515db515d351],#[0x5db535d3535975359353,0x5536154f6150f61d9353,0x5cf615cb615976158f61,0x5d7635d3635d7615d361,0xb7ebf9fe7e9f65f5cf65,0xd7f3fbfefebf6fbbdeef,0xe9f9fe777fdfb7dddf6f,0xf77d7f3fbfef7b7ed7af,0xfeff9fdff5fbfedf9fdf,0x9758c340e141fffffbfd,0x52c2e00d15590c13594f,0x50c0a45880a44c8081e0,0x905d80a05900905cc0a0,0xc11958c1245881096180,0xe101105d01105cc119d8,0x49e0414361c0c9e040c9,0x820960420361c14f5cc1,0xe18183e1018361c20860,0x50dc824de141c3e0c1c3,0x26055026258c26254c2,0x618250dd82505d826059,0x6258c36254c350dc8349,0x4349e10350dd03505d03,0xdd43505d4359d9435959,0x8361c5c760c5c96045d0,0x42c361868361068f58c6,0x5d82dc5942dc5502e2e0,0xe2e043c7e182cfdd82cf,0x3cf5d03d8d903d85903,0xe143cfdd43cf5d43cfdd,0xe5d040361c30ddd4307,0xc60760c60960460361c4],#[0xe184c3e144c3e084c361,0x436186c36146c36086c3,0xc649604643e1c44d5d44,0xe04509e0450361c64760,0x3610703e18503e10510,0x8550e04549e045436187,0x604583e14543e10543e0,0x4360874361c58760c589,0xca6050ca436147436107,0x594a60590a4960ca5d54,0xa050c889e08889618a5d,0x889e0c899d8c89958c8,0xd948995948a05908a055,0x965908df50c7905d4899,0xca86610a96590a89604a,0xe147c66147df58c7c361,0x6e187c66187ce5d87c6,0xc80d5d481b550809e048,0xe1c90c5d8916590903e1,0xc6610ad6590ac9604ac3,0x4846e0c84361cacc5d8a,0xe0c946e1884e5d885b59,0x89e04986e1494e5d4946,0xb09604b03e1c98d5d49,0xe189c3e0c9c361cb0661,0x83e14a03e0ca03e08a03,0x4f99d8cf9958cf9d54cf,0x5d8f5c58cf5de04f5d59,0xc96050c3e1cfc5e18f4d,0x510960510361d0c56150,0xe0d085e0d04361d10561,0xc3e1dd8361dd83e11083],#[0x9dcd5d9dcd5d1ddc58dd,0xe1de0f5cde09e05e05e1,0xc3e11ec361df85615f83,0xde4e5d1e43e19ecd595e,0xe0df0361dfc5615fc3e1,0x45e0de83e19f0d595f03,0xd845e15703e11f43e0df,0x58d59858d54361184360,0x49e05643e1d594595598,0x57c4e1564cdd1659e056,0x61588361188360988461,0xc36098cddd55d45955c3,0xd6c9e056c36158c360d8,0x61190360d90460d804e0,0x4e5d214f5ce15858e143,0xe189e06183e1e14361e1,0x5d619459618f5ce19858,0xc4e1620c5d2203e1e18d,0x61ce5d21c3e162c3e122,0xe0a303e1e1cd5d61d459,0x44e0e243e16303e0e303,0xce43608e43e12343e0e3,0x618e43614e4e590e4f58,0x1fe10c1f590c07e08c03,0x8c181d8c0fdd4c0f5d4c,0x60cb49604b4a600b58dd,0x4d5d4c43a1cb4361cb47,0xcd4d5d4d43e1cc4321cc,0x61ce0760ce03a1cd4361,0xc3a1cb8d5d4b83a1ce03,0xccc3e04ccddd4cc7e0cc,0x60cd8a600d83e18ccfe0],#[0x83604e8361cd8ddd4d87,0x4bc9604bca600bc3618e,0xa1cbcc5d8bc5a14bc561,0xcdd8d07e0cd0ae00d03,0x4d0fe0cd03e04d11e00d,0x61cdccdd8dc760cdc3e1,0x4f58d443614ec3604ec3,0x148f58d48d5954436114,0xe051cd59548361148d55,0xdcd511dc5511c7e091c7,0x51cfdd11d8d911d85911,0xe151dc2151dc9951dc59,0x87e0d198dd91d81d91dc,0x938ddd918d5d919ce0d1,0xa1d38561938ddd938d5d,0xc3e1d203a1d20321d205,0xd3c361d3c56153c760d3,0x6094c36054c5e15283a1,0x436194cd9954cd5954c3,0x125ce0d245e05247e0d2,0x611314dd92541d9245e1,0x760d405a1d305619305,0x914960514a60114cdd94,0xa1d14c5d914661114860,0xc3e112c5e152c9e052c3,0x550cdd9345615343e152,0x5d200361150360950360,0x5616103e1e00361e00e,0x2043e1a08d59608361e1,0x609bc3e120cde1e045e1,0xc591c03605c03611bc3,0x5b98e0d987e0d983611c],#[0xe19a8ae01a84a1db8460,0xc3615c43609c43605c44,0x594ddd5b0760db07e0d9,0xdd5b44e19ac9e05acd5d,0x83609c83605c84619b4d,0x63c3e16383e0a383611c,0x60c003e123c3e0a3c3e0,0xcfe1004f610043e10051,0x1d03611cc3609cc3605c,0xe12403e06403e0dd43e1,0x2650c126d8c0a658c083,0x12659012660c12658c1,0x6180d25d80e358c0e661,0x66e0415261c0cbe180cb,0x15ad9015a5901656081,0x61c1525d814be101525d,0x9261018b6102125d0212,0x825260c1d2a181926181,0x5942665c8266d8826658,0x665d82665d4266d94266,0x83665883665083669d82,0x5903665503666083665c,0x665943666103665d0366,0x82a358c2a66143665d43,0xa1c29261c292dd82925d,0x9a5903a358c3a55c8392,0x392dd03925d039ad903,0x61c392dd83925d838be1,0xcbe1c392a1c38b61c392,0x5d2dd05d25d05da5905,0x5d04a358c48b61c5cb61,0x925906929d84925d8492],#[0x82e35d02e35902d2d906,0x5503e3e083e36083e35d,0xe36103e35d03e35903e3,0x43e35d43e35943e3e103,0x594321590323e143e361,0xbe18312dd83125d831e,0x842660440be1c30b61c3,0xdd44125d44215d040be0,0x12dd84125d840be14412,0xc40b61c41261c41221c4,0x61460b60860be1c412a1,0xd25d84d25d44cb61c60b,0x44d25944d26084d29d84,0xa184d26184d26144d2d9,0x4be10452d946d25946d2,0xc452dd84525d845e5d44,0x5d850b61c64b61064be1,0x4be1054be08566e04552,0x552e0855260854be145,0xe14552614552e1055261,0x4b61458b61058b608592,0x88a64c88a6d8ca6658ca,0x58c8a654c8a66088a658,0xa66148a65948a660c8a6,0xc8e66048d25d87a358c7,0x5d88e15908cbe0c8e150,0xcb60caa150ca9261c8d2,0x47e1d947e15947e16087,0xe04821a187e16187e161,0x1e59482159082358c826,0x892660490be188125d88,0x61092159092155090be0],#[0x125d890be149125d4921,0x4acb608ad2e1c91261c9,0x60c961e0896160894b61,0x61614961594961e0c961,0xcb125d898be0c9a1e149,0x60ca12e08a12608a0b60,0x92e14a12614a12e0ca12,0xfa660cfa658cfa650cf,0x590f2358cf26610fa659,0xb618f125d8f1e594f21,0xfde590f5261cf0be18f,0x594fcbe10fdad90fda59,0xd261cfd25d8fde614fde,0xd00b6110da5910d2e1cf,0x61d0125d901e59500be0,0xa1591da358dd8b60d112,0x9d8b619d925d9d9e595d,0xe05e1e591dd261dd8be1,0x125d1e1ad91e1a591e26,0x9e1e615e1e595e0be11e,0x591f92e1de1261de125d,0x4be0de52591ecb611f9a,0xde5261de525d9e5e595e,0x58d71a58d60b60dfd2e1,0x5250d8525d17125cd71a,0x156358d54be095666055,0xd9555a5955615d156159,0x4be1954b619552dd555a,0xd552a1d54b61d55261d5,0x591666e0564be1158be1,0x5a60965a59564be1165a,0x165a5d165a55165ae096],#[0x61565a5d565ae1165a61,0x4be09766e0575ae1565a,0x575a59574be117525d17,0xe0d68be0968be0d5d25d,0x8be0d78be0979a59568b,0xa15250e2925d579a5957,0x61e1525d615a59614be0,0x1a60a20be121925d2192,0x621ae1221a61221a5522,0x5522d260a2dae1621a61,0xd26162d2e122d26122d2,0xa31260a30be0e1d2e162,0x616312e0e31260e312e0,0xa358cc925c8c92e16312,0x8c925d8c925d4ca1590c,0x5d4e61590e6358ce529d,0x529d8e525d8e4b614e52,0x4c12d94e52594e4b618e,0xe08c23608c23e04c2360,0x231d4c23994c23594c23,0x4c23dd4c239d4c235d4c,0xe14c23a14c23614c2321,0x4be04c4b61cb63dd8c23,0x8c525d8c5e9d4c5e5d4c,0x5d4d4be1cc4b61cc52dd,0x4b618d52dd8d525d8d5e,0x8b8b61ce0b604e0b61cd,0xe0cccbe04ccb618b925d,0x8be18cd2dd8cd25d8ce3,0xcd8b618d92dd8d925d8d,0x614bcb618e925d8e8b61,0x23e0cd0be04d27e00d0b],#[0x4d12604d12dd8d0be14d,0xa14d12614d12214d12e0,0xcb614dcb604dd2e14d12,0x4ed2614ecb614ecb61cd,0x6051d2591492591452a1,0xe3e091e36091e3e051e3,0x11e36111e3dd11e35911,0x9d939e5d93a321d1e3e1,0x1e59520be0920be0521e,0x921ea1521e61521e9952,0x61d21221d212dd92125d,0xde5954d2e1d212a1d212,0x54cb6194d29d94d25d94,0xa194d26194d2d954d259,0x4b61141ee1124be11252,0x600b61134be112cb6111,0x61e0125da01e61601e59,0xd2a1a09261a092e1e012,0x9a125c9a26dc5a126120,0xd91a1a591a0be09a12dc,0xbe11a12dd1a125d1a1a,0x9bcbe15a12dd5a125d5a,0x591bcb609bd2dc9bd25c,0xd2dd1bd25d1bdad91bda,0x5bd2dd5bd25d5bcb611b,0x591bd2e09bd2609bcb61,0xd2595bd2e11bd2611bd2,0x1a4be05a52e15bd2615b,0xdd1a525d1a5ad91a5a59,0x52dd5a525d5a4be11a52,0x1c1a591c0b605c0be15a,0x5d5c0b611c12dd1c125d],#[0xa3e0d98b615c12dd5c12,0x5992dd599a99599a5959,0xdd599a9d599a5d599a1d,0x9a9d5b9a5d5b9a1d5b9a,0x9a8be05aa7e01a9add5b,0x1d5aa1dd1aa3e0da8be0,0x92dd5a929d5a925d5a92,0x5c4be19a9ae19a8be15a,0x5d5c521d5c4b609c4b60,0x4b615c52dd5c529d5c52,0x9c52609c52e05c52605c,0x215c52995c52595c52e0,0xd2e15c52a15c52615c52,0x59cbe119cbe099cbe059,0xdd5b0b611b1edd59de1d,0x5e5d594b61194b61db1e,0x5ae6e05ae6205acba1d9,0xe11ae3e0dacbe09acbe0,0x4be19adae19adedd5acb,0x5c8b619b5edd5b4b611b,0x611c8b611c8b609c8b60,0x92e0a39260a392606392,0x6392a163926163922163,0x611ccb611cd2610052e1,0x1260a412e06412606412,0x80d2616412e124126124,0x610168590168a180e861,0xa89d82a85d82a8e10168,0x84286084286103a85903,0xe14428614428594428e0,0x28618f2859492858c8e8,0xd028610fe8590fe8a18f],#[0xa19da8619da8e0d02860,0x6860de68611e28591e28,0x556850d72850d628e0de,0x594e68594ca85d556859,0x685d8c68dd4c685d4c68,0x8d68e1cc6821cc68dd8c,0x214d28dd4e28dd8d685d,0xa8995aa8595aa8e14d28,0xc00b400028e15aa8215a,0x4044c036802c80220018,0x8075806c40618058c04d,0x80a700a0c096408c0081,0x80de80d040ca80c100b4,0x10f81064100c0f340e6,0x13c0132012a01218119,0x8170c1638157014cc142,0xc1a10197818d81800178,0x81de41d181c7c1bd81af,0x20901ff01f501ef01e7,0x4235022e4224421dc213,0x425d0256424f8246423d,0x293428b427e82734269,0x2b782b382ad42a3c29b,0xc2f442e982ddc2d302c6,0xc311c30e030582fe82fa,0x33e0334032a03210319,0x83670360835903528348,0x4398038d03820376c36d,0x43c8c3bd43b243ab83a2,0x3f783e9c3e083da03d1,0xc42684208417440e0404,0xc45244498442c43c0431],#[0x47dc472446b0465045b,0x4ac84a3449bc490c48a,0x4e684dc84cd84c344b9,0x850f85088502c4fb44ee,0x453e0535452d45230517,0x56c0566055e4552c546,0xc59b4595858a457f0577,0x45c2c5bb45b485ab85a4,0x45f205e685dd05d505cc,0x61e4615860f4604c5fb,0x4641c6388634462e8625,0x866046590653864c4647,0x68806804677066e0667,0x6b086a946a0c698468f,0xc6dd86d606ce86c546bc,0x8708c6ff86f686ef46e6,0x47314729c72147184710,0x87620756c74cc7430739,0xc78d87878781c778876b,0x47b7c7b107acc7a40796,0xc7e0c7d807d247cb07c1,0x8074800c7f847f107e8,0xc8400830c8218817c80e,0x8872c86c88604855c84b,0xc896888c4886887f0877,0x88c308bb88b488aa889e,0x48f088e688db08d1c8ca,0x91c090f490888ff48f6,0xc959494ac93dc92f8928,0x4988897e8975896d4964,0x89ba49b149a7099e4995,0x9e509dc49d389cac9c3],#[0x8a184a0eca0409f909ed,0x8a444a3bca340a2a8a20,0xa714a690a620a594a4b,0xa9c0a940a8c4a804a79,0xace8ac44ab64aab8aa5,0xb064afccaf24ae40ad6,0x4b400b368b2b8b19cb13,0x4b684b5f0b524b4c4b48,0x4b8e0b868b7e8b79cb6f,0x8bc34bbacbac8ba18b97,0x8bf54bec8be3cbd88bcc,0xc220c15cc0ecc040bfc,0x4c54cc4d0c430c394c2d,0x8c870c7f4c728c694c5e,0xccba4cb10ca0cc97cc90,0xced8cdfccd84cd24cc9,0x4d1bcd120d074cfd8cf6,0xcd470d3f4d364d2d8d25,0x8d70cd684d5f0d574d4e,0xd9e0d978d900d878d7d,0x8dc90dc08db64dad0da6,0xdf98df04de7cddbcdd2,0xce2fce248e16ce0b8e03,0xce74ce668e594e4bce3d,0xeae0e9fce920e898e7c,0xcee00ed74ecf0ec60ebb,0xf12cf094efccef2cee9,0xf498f420f38cf2a0f1c,0xf7acf718f684f5ccf53,0x4fb04fa64f970f8d4f84,0x4fdd4fd5cfcdcfc34fba,0xd0109006cffe8ff14fe9],#[0x504c90405038902e901f,0xd084d075906d10601055,0x90bb50afd0a21098508d,0xd0f310e610db90d350c6,0x1124111a9110d10650fc,0x1161d157914a913b5131,0x11931187917ed173d16a,0x11cb91bb91ad51a3d19a,0x920191f5d1eb91e2d1d8,0x524012355228d219920f,0x1279d2701262d258124d,0xd2b252a5129cd2915283,0x92dc52d412cb92c352b9,0x130c930352f892ef92e7,0x133f13359328531d5316,0x136b5362935c1354134a,0x93a29399538dd37f5371,0xd3d7d3cad3bed3b593ab,0x9415940553fb53ef13e1,0x54531448143f1431d424,0x147ed477946f1467145c,0xd4aa14a1949a54901488,0x94d694ce94c514bd14b3,0x150594fa54f1d4e714e0,0x95301527151ed515950e,0x15601555954d9543d53a,0xd58a557fd576956e1566,0x15bd55b355a7559e1592,0x95f315e995de55d195c7,0x9627561b56109605d5fa,0x165c96535647163b9630,0x56989689d67e9671d667],#[0xd6d056c556bbd6b316a6,0x170156f816ed56e2d6d9,0xd739172f97241718d70c,0x576f1763975a17501744,0x57a6579dd7919784577b,0xd7dd57d2d7c897bf57b3,0x1810180597fb97f097e7,0x583b1834982998231818,0x58759869985d98509844,0x18a55899d89598885880,0x18cbd8c3d8bc18b418ac,0x98f298e858e1d8dad8d4,0x59201912d90c590298fa,0xd95b1951d9449938d92d,0x19915987d97b99701967,0xd9c499bc59b099a8599c,0x19f5d9e8d9df59d499cc,0xda249a1c5a129a0a5a02,0x1a55da4c5a411a37da2c,0x1a951a851a761a6ada60,0xdad15ac09ab69aad5aa0,0x9b0c5b025af85aebdade,0x5b495b415b31db211b13,0x1b7c1b705b655b5b1b53,0x9ba8db9ddb981b8f9b86,0x9bdf9bd45bc91bbd5bb2,0x9c189c0e5c05dbf51be8,0x5c4b5c42dc375c2ddc23,0x1c801c765c6c9c621c54,0x5cb19ca9dca1dc935c89,0x5cde1cd69cc95cbf1cb8,0x5d061cfddcf49ceb1ce4],#[0x9d37dd2f1d261d1d9d13,0x5d755d6c5d5ddd50dd43,0x1db3dda55d9a9d8d1d81,0x1def5de19dd85dcbddbf,0xde315e255e145e06ddfb,0xde6cde609e56de4a5e3c,0x1ead5ea39e995e865e7b,0x5f019eeaded6dec61eb9,0x9f491f3cdf309f259f15,0x9f83df799f6ddf631f56,0x9fbe1fb35fa3df985f8c,0x1ffc9ff01fe45fda1fcc,0xe036a028a01ae012e008,0x2071e066e05ae0512042,0xe0ad60a26095a08b207d,0xe0e7e0de20d5e0c8a0bd,0xa11aa10fe1082101a0f4,0xe159a14a613d2132a124,0x6194e186e17a216ce162,0xa1d3a1c6a1b7a1ab61a0,0x220ea20221f5e1e761da,0x623f2234a22ba2226218,0x626e2264e25a62516248,0xe29e2293e28aa2812279,0x62cf22c5e2bca2b262a8,0xa2f962f222e8e2e222d8,0xe32c63236314a30d6300,0xa354634aa343633b6333,0xa38b637a63722366635c,0xe3ba23b1e3a9a3a22394,0xa3ef23e9a3dd23cb63c3,0xe41fa414a40aa40323fb],#[0xa4592451e445a438642a,0xa49524846475246d2465,0xa4cfa4c7a4bbe4b024a1,0x250764fb64f264e6e4da,0x2543a53a252d251fa514,0xe57a256ae5602554254d,0x25ade5a36597258ce584,0xe5e665dc25d1e5ca65c0,0xa6206615660a65fae5f0,0x66536648663ee637262f,0x6695268a267f26746668,0xa6c4a6baa6aea6a6a69e,0xe6fce6ede6e4a6dc26d0,0xa72e67256717a70f6706,0x6764a75be74fa743a738,0x6793278ba77f6776a76d,0xa7cc67c367b8e7ac279b,0xe809a7fd27f0a7e3a7d5,0xe835682e2828281e6812,0x6869a85fa854284b283c,0xe89fa897a88c687ea873,0x28cee8c5e8bc68b2a8a6,0xa900e8f668ec68e4e8d6,0x69326926691b6912690a,0x2961e956294d2944e93b,0x699a298c69812977296e,0x69c929c029b529ace9a2,0x29fb29f269e569dda9d3,0xea2b2a1f2a146a0b6a04,0xa101909f03e02a3f6a36,0x33842181fa0e1044184,0x60c10180300e7040481a],#[0xa0290505e0581703609,0x2402b088060803ce0b10,0xc07834190b80c4b42586,0x834181758522a866088b,0x2160a0dd0d81a0b40c2a,0xa146b62d810710a16c15,0xbe82118660270ae058a,0xf91211c843a82324c25,0x4f05602120c4cb00c04,0x10f0b20c694168b0e281,0x2d01014504128ac263a,0xe8083ad6b0750892c4c,0x28652485318c2ca4306,0x108585a85a6423c4f00e,0x25cbc157022394b11208,0x1845110070c1c8240a04,0x13a6a1b4884e86a80607,0x988f0b9131b08920613,0x1d0e0840112a4a17e16,0x783306e8018a0243099,0x1bc561c54a008678821f,0x172053b149ba9880ee3b,0x80d0afcdc8280861b880,0x6efb84483327ff1efc8d,0x1bcc3cd49985eb236408,0x8890420a8f75de000022,0x496032b3cfaa22410d2f,0x57780cdce580448219bf,0xf3019e3e1f5945419e3d,0xd80ce1ff708906628ed0,0xe8909069b34e12a7a748,0x65ce871cb54c1a2bc94b],#[0x44c0d45e818dbffc280,0x281a37fc4a117bf9c3b8,0x8ec8e41281109f861ea2,0x21690f12810a4d612eb,0xdb0197397280654606f7,0x7e7f6808583b9a0844e5,0x338ffd843d0470a78447,0x2335d0300069af9044e0,0x73d813a7fc663ee801a2,0xf1371fa00689c2f21148,0xa254819b2dfa7241983f,0x2577fff80246820698f,0x7fe48901987cffcd6564,0x3fe28b01257fe540023a,0x5c7801147fc43808d3ce,0x48475ff8a2c04783d044,0xc0671ffc9940471ff022,0x14d80cdbea42267f98a6,0x8cbe2f10469c7a089dff,0x41137fcf0a08db1f8ba0,0xf38a88a0689f8a0893f1,0xe1653057b52a7ab0901f,0x884f5ff0a4b2901a29f3,0xfe4320471fc6408a7a5f,0x9014fe404bbdf11c823c,0x40069effe7b4728801a5,0x50ffd6a400482ff31648,0xfee2d0012173cc055482,0x947d06115a026fc50883,0x2d2677a13b404ce9c981,0x2c047effaa00655f7402,0x940471ff02248475ff8a],#[0x781137fe268d0471ffc9,0x48449fe81102fd08459f,0xc5445033d7fd8801977d,0x880067df885044049eff,0x400cb3e82338049eff8a,0xe4546a093727609b3fe8,0x7c50328ff22a34009387,0x2177f20445e3e8308c1b,0x3ff5a6c00d834326f480,0xd56706687aa4a006821c,0x2aec60cd595763066ce3,0x386dfa4a0819e3bf092b,0x9c131673826af8136603,0x78f9040cd1fc348194b3,0xd0458efc24eeb28a8334,0xde03393fa9913010cbe1,0x9de03327150646fe9f19,0xb7bd80cd19de03297ff1,0x184085cfff7207081a33,0x2881a91fe230810a8ff1,0x47d83b1a121bfc009f6c,0x997f1db89e068d83c611,0x7bb2116630224f9aa08b,0xe6fc249781a254d7a119,0x8fbeab208c2b43936849,0x2a093287d504695bc2a0,0x89f2a85510344ffd2e04,0x7a040868ff82487c3010,0x8801a086aff82064b720,0x3e41105fca921010c2fc,0x1967ef02236d09a60cd,0x467780ca9c541933fcab],#[0x646fc6380cb9edef6033,0x341a13b579a066aff640,0x40cd9fe144065e4e5f07,0x484b9cfd236033e7c21a,0x65998c08ba97dd811ecf,0x194ec093181133ff6640,0x8b5584b71212c7fc910,0x8b3eab045bc10967f25,0x2ff31c065cc701927d56,0x641ff9208a9fb728065,0xf5081094edc040858f22,0x21b3f440c86fd420421b,0xcb0fac04085373736470,0x8e0659f75a115be1f440,0x6fd420424e6b5e211b31,0x8196bcb3c8197bc640c8,0x8e3c11671c7822c7e3c8,0x23bf108109a663ef08d3,0xf220cc9ef220cac1f903,0x602042e74e7e8066ae9e,0x280662ffa2236033cbff,0x19721f8f207081a73c7c,0x23714110fdc1227fda08,0xfd2d8a215034ec791641,0xfbac255d021d86c98292,0x6f0e5a40cc8c0dee042d,0xfce60653fd0493f92845,0x45a64df41449de604277,0x98e0326faa1a08d3eab0,0x332ffc93484724d384d,0xd7e514860101ab3e3e14,0x688fafca290c0203547],#[0x32a1c7ed82447945b084,0xcd3eca3810fae291b604,0xde67a116d2124f681168,0x35c1091be81127e76845,0x435d0425572ca8197457,0x7fe81123b7d8a819b62b,0x901927e77045de67c117,0x21ee60688b1ff582337d,0xb2b2112bb7e89819bbb7,0x1103ff4500ca1ff9580c,0x6762ef9fd3280d106fe,0x1a47f680456aa717ff4,0xf5cd1c83407097970a24,0xce9e1875cade203487c3,0x8d2238e82336df2c7060,0x419abfce8419763a9a0,0x8de27f26a880a1ebfcc8,0xc0488bfa2b08d17f1180,0x400cd17f11808d22fe88,0xdf16004209f86115be66,0x658bfed008d17fda0118,0x86ce1f9e84506748e340,0xcbcd102008667e414000,0x2962ffd008b22feae023,0x459ff3da011acecabe0,0x71c008a50f9a0328f8e0,0x36708c287cb26a2b0a20,0x8b17fe804548fb06483e,0x4028d0c38e00451f1c00,0xe1018469f02c08c6ff92,0x21a7718448bf88c0469,0xa7cd641e685112f34408],#[0x8af984190beb0e820cc0,0x289006906de6b20f3428,0x23479cd3f20ccdf4f25c,0xfaea901480d33fe7b40,0x66cb020a00045af81844,0xa01181fe4c48021b1c13,0x48b00a9f6820659ff3d,0x85b7d194133010e7f8,0xe028010a3eb008b0f014,0xc41169d550210ec125bf,0xeff3053da2cb8066dcf,0x2410223df432410218e4,0x80cd223c68234bfc6803,0x19cbff38f79019eb08fc,0x1963f9f2032f7ed0e848,0x87cd9919bbecc91fcf90,0x3efa0022d7d3eb040662,0x9bd24c086cff6ee9a003,0x6410bd8ffd302006767,0xd4c084c8f8476066f1be,0xa1d10810c9f581003363,0xf9440021d3fb4800cdef,0xeb020066c7c901096fc9,0x3557d39303289fac1153,0x5360660fff1face11000,0x2e3fe0423420001135f1,0x7c620c87f8048c5f0683,0x840195bffc24e930034a,0xe87e2002153d330644fe,0x91f348085f7be280010d,0x91bbc4a0cba7fe02c237,0x1091f0ae80cba6c7c1a],#[0x9fd08032e3e48084c7c9,0xca9f9e20066c7c90108,0x9b1fb629000043a7e640,0x644fe840196baebc801,0x587908084dfc81113d33,0xe008ed6aef00669f8004,0x140066ae3d001976bdf8,0xc080043d79e90019ab6e,0xff7008ccc5f8032fa1d5,0x8bed0065f73f6002172f,0x7a33003493f243200219,0x34e7e89d14019c3b4fd,0xbd3e30034e05b5b797b0,0xd35f7264d382034c04bd,0x2148001a63c8659c6ac0,0xca4143815b8c2377ffd0,0x400696cb9841941e935d,0x2efa5c604467fef488e,0x2086b7e4d50080087079,0x804559bd7e046b03c994,0xf85006607f98010917fe,0xe4b60042c7f043832f17,0xe000cb2fc86dac004393,0x20000880ff93803287e5,0xfa6653b4006a472f989,0x9963ec0458af5a003367,0x431bfa9800850f991401,0x9903b9700cdcfc8027c5,0x6540ee5c03320772e01,0x806a178f12810a5fa72a,0xdbb9700cc5ebaff68364,0x1fa8540cc5d93f220cc9],#[0x2ee14e4230f5ec741091,0x8d92fb524500d1b81e42,0xe3ff86548d80d13d6690,0x1a883e1e60331fbb2309,0xe913034a6597fa278218,0x11778fbc6c11f39ff1bf,0x11bbf597b8940d0b9bc6,0x69ce3f8db40cd37fc4a,0x263ee04c282ffc49e248,0xd70423d3b05e03642502,0x86540cdcdb7fb30332d0,0x33f2d83e1a8940886e7,0xfbfdfb8d00ce5fe49924,0xa3ef00cbefec0e744021,0xe408b0068c76b786021a,0x498334f384bc0478ffc,0x25e023e6b811600ce9f2,0xc95069ae9124c19a79c,0x9638e713d0470fe8fc,0x7a10601a0663ff2ff24f,0xc90425bf96af02143cb8,0xa1c00248ff9380047761,0x3c9541a0bfac0832acf3,0xbe2e840856d3f808e22f,0xd80028c0d40ff022042c,0x397c3877951001abbe9d,0x3fe0066e4dfcc843021f,0x3fbf0217977e0042607f,0x9801a6348f00a3034439,0xaabf8498019bb095bfd0,0xc48043e7e9e9d770a801,0x696dbf24c00cece4e4e],#[0xf197e8c0cc5e3ef4c440,0x949fe034426db9c00862,0x3f832d367a800856fe02,0x939edf8fa426006946c0,0x692f794032858d67d280,0x287d2a0c85fe1aa42600,0x197bf7020ca4f2d5e04,0xae500cf51f78065ce1a6,0xa8d4411f35ca0195be19,0xe7ea208d5ffd71a01997,0x93bcc0845476f6502177,0xd481c2ea096973e16220,0xe79d104ad7d4c802167e,0xf939046efc6403066cb0,0xb04a237de411f6bb844d,0x111cf8c1f04000088b3,0x7fae20024a3fd592c200,0xbfe00019577ff1208c15,0xcfeb1cc119b2fd08819a,0x1e920034cb860a979043,0x100347bddd90042e7c56,0x9ff9f20200674ff4db90,0xbd0a4000d7bff748008e,0xee3c4e7e8881aabf1e27,0x100344383a971c20222b,0x86e7e3200856fd3a7c0,0xce8e1d8c08537d23808,0x60651ef50046efe8a480,0x70590042af91c1143e85,0xfefdf32008687b60084c,0x4a066d8cc1011cc96604,0xb60084c70590042a7cbc],#[0xf39c981967df0ab04787,0x669e6e1127c79d6011,0x8010c1f0c1032f7fe180,0x950643eecd40a19f6610,0x6f84a832efcfd441183e,0xabd182d8067f78f02085,0x11b41e9d0335176e0019,0x8442fd3d98019bde2082,0x603f92065039f9046dd8,0xa9d6dc21033e0929b821,0x56f5fa045833d0612e0c,0xafcde246810d2fe01a08,0xfaca2a0cc1fc022a0cc,0xa5053481a6be010d2067,0x5d41207fd024da092de3,0x319360219743d045d5d4,0x28d021a19bb48c04313f,0x10b4fc156c3010f8d59,0x1a0a9f0dd3019dd97c3,0x4fc6abe560872f7dee83,0x4ffe15301986bb9a908e,0xf248950343be8a714086,0x8a044f7feb40a819da9f,0x45f816841a6decebbd68,0x80a4b7f20996c010ed6e,0x40810c6a7d02042e1e00,0xc103293f450810aefea0,0xd5d0919ffc84103327fe,0x4c40cfce78940851fe8c,0x34743f0113a20694edae,0x79ffb9520488dbd18510,0x3f02ba2068d7c4610216],#[0x504b0660f7d184203474,0x508a819fbaff2a065efc,0x40cc1ec9fe15a0676ffc,0x1fbf0f8413840d15942b,0x16f3bec13bbc38005102,0x5c30810e5f97d7d8c40d,0xe3141209fcc3010a6fda,0xf340cc9ffc2a60336f34,0x14802193e5cd032b7bcf,0xd8819b93e506c1985cfc,0x1224067b7984084ccbf1,0xff0441021acda426caff,0xd050ff82065b3d109bd,0xcdf6c2101a3bf8a43008,0x23021e3ffc8889819e3f,0x8bbc71f06c1239fa784,0x163f4fe0e8880d038f83,0xf9408abff53d50424158,0x469fa420468fba4c27d,0x31e94234fd210230df72,0xe30226f03022ee320450,0xa7e908119bec3dcc0ce3,0x88d5f1c9819a7e90811,0x690afcbb0c110348fc4,0xa6630cc0d05f4720f0a2,0xc1981a7bfc34c33033e7,0x206887f030042c7965d0,0x67cfa21032d7f08175c,0x78e5f89201a383f46f4e,0xad79f220912f98820429,0xe39208d9f861c5480689,0xe39208c5fe5c424819f7],#[0x1997dc6822ee973411b7,0x3453e420810a5ffc1108,0x84baeb03407f957ca210,0xb7e39208dbf1c90462ed,0x210a45ce0cb595ba4819,0x32f7fa2623033f3e210,0xcaaf059f10086eec7fe,0x670ff6894033761d7f0,0xac59fa08a04324bfd581,0x8406b6fdb1da16ea406,0x60709de0864a7f17474f,0x44c0cb9fbfada226069a,0x81981b13ff48981993fe,0xb32f0c20d155fecfa587,0x43f390a1c2d0044557f,0xad0fc7840cc2079780c6,0x81a67ea208a20797c010,0xd54a44206c6ff6148a04,0xf82f18342183557cbe99,0x8f2fb2810b3f49208d55,0xceb3f1a110485f98108b,0x114ff122095de6fc0ea0,0x1f8984085efc64030665,0x9a04359d825be77d609c,0x7021b1f568a0428b5fa0,0x86ca7ab05b00d02f7eb5,0x9fe2210810dafe210840,0x7d61c9001a03fc608197,0x3d57ca3e06315d606c0b,0x19f29f0e4c0cd4fff541,0x2a7e1c88819b393e506c,0x23fcd812010c1ff9d503],#[0xd3b8e29608f6fc8a042,0xe36460086cff2d20c44c,0x7e912010abfce12811e5,0xa7e7a0a048b75d940852,0x1c42357f4091e08480d4,0xc9b8c8117719902328e,0x8480d227e7a0a0488db4,0x72425518e21173f34dd6,0x195dc3e18085dc6408a6,0x40692953d032b47e3e8,0x1834fd8680cd5f96d4bd,0x18465ec7f20465fe5081,0x1a702f642d0043ac69f,0x728107083413704fc8f8,0x10b9f89a07487003547d,0xcf514dbf4c60cfcf5640,0x728117b0694cba3feee0,0xf20d4df22d71019e3dd,0xe9b623a033f4783d4c3,0x20683445364fc263068,0x4481a7dc08f010bdfc1b,0xaf4a26fa40d01ffa91a6,0x7c38ac25378ebca99067,0x7f78b38d0a4c09d17dbd,0xc680cf17f3818cc092bd,0x53d0d620633025a7a279,0x8f10b023c9f33818cc09,0x58044c5f8e80c561247,0xb17f3af7023e3ff114a9,0xcd9ffa261c4ac8060a0d,0xf22f8e3011e3c3ac020,0x3d4710c04ad7da02b001],#[0xfbfc88c040140008a58e,0x278034bcaafe04208037,0x54f006978dfe04208038,0x98e1f88eb2902401b43e,0x24394ba21d420200d8df,0x7e7e30801a2043e35701,0x10c04aecff0c61003470,0x8e8055f5401a77f83e34,0x5f98080342bf68680086,0x8ebac23767fd710198a5,0xa89010d5ff2ec29019e6,0xbd712ebe388602633ece,0xea376804cdfcf0868090,0x6e0faf0a10401a56b463,0xe95c90200d1d9ff5c406,0x10d0127ba4618c20069e,0xc2335beb0a4067df8f4,0x1aa9e6b20a25a1444f08,0xb800e41a2be5bba66b80,0x6658fa1ea3886025e7f7,0x57ec5fd70033a61d6010,0x7ff88602469f7ceba024,0xc0472ff904ce8900699a,0xda3cf51c43012a69ffe4,0xd7082180991fe7c7480c,0x129b6e1d700338fd6b5f,0x60eb00832ef1a538e706,0xfd7e9200034217da4506,0xe76096dfe6888c0043a7,0xada7050a0430fe390453,0xf1c8cd081a73ed0e2819,0x7240690e3f1c901983d3],#[0xf8f75ccbd409905c3d28,0xfd631023d65b79019872,0x87cff62c3f200346d,0xfe17019200349bf82210,0x9e100909f0fd900033d7,0x1a53f85f64000d0bdaf,0x84c8001a23ff2b4b4c08,0xfe6c801a77d0011639ff,0x3d71cffc264000d294dc,0x508800087ef197f81003,0xc9e20479ff278811b9f8,0xf5c101977e727e08da7f,0xb55360665f5eb18811e3,0x5f4aec0cb1fae080cb5,0x94f8f3003369fe7a9009,0x66c7c9010992ff343804,0x23a7f61801993e32200,0x332f6bdf8f0475ef7e38,0x19b6bdf8e008f5b70a00,0xc046d97ff602315bddc0,0x8b845d97ff7008fb2fbf,0x8b3f63045a7f521042c1,0x4cdacea74c401a67c930,0xbe54783ffa0012ee4cf0,0x229327984c579d00148,0x67aec08b3f61208d39f0,0x2160d7c608cef20a2821,0x6ac2e918600d16f20a28,0xe16091f8000d73c5dd04,0xc8801a6caf01410a1fa7,0xc241197ee00452a7dba4,0xbc828a0851c4570230d7],#[0x8625a100011707bcc22b,0x8e3f6e3640006837dafc,0x1161f809d0000870c69,0xbb8a282147b8d0455fb8,0x8c52c19d5bba384021a1,0x1101fe5806d9c034247f,0x4bf022021dd0e4ca9214,0xff82b06067d9be022ab2,0x6a93e498461fea01143f,0xa7f009a9ea90c672f600,0x138d2d80681b8c73371f,0x67aa4319cbc8801a93f,0xbffc158303397ffb3040,0x8ba966dd019e7d6a0118,0xfd1f80246f27578c2012,0xa87e00933fbe8008da0f,0x68dde4f8ae10095173e,0xbc95c7c2012b990b9fb0,0x920666fe8d8eb360689f,0x3e904542e7ad019a3d1a,0xf1b6067022f9b2102a61,0x60f566ed6d810035a794,0x33938c104267ecd97606,0xb15e5ffb00494ef39a00,0x217f20036ccbfff6008e,0x8b7fdf400472f8425449,0x475eb15eb023d7cc20c,0x33e3a51e1010dbff062f,0x80c261a48035a779cf30,0x1cc0d1ae486e8010c9e5,0x5fe034a020001139ac7d,0x5042d784b064efe0c190],#[0xde8f371c1810d8e944,0x921dbe1fa923234a3c8,0x9bdcf3ee09137e743e10,0x7e290067de7c1acc048,0x87d4c008d3c74770476a,0x29e1a1260021f674b011,0xfe83d01021e6d5702612,0xfdf60469c83f3d201259,0x4099100354dfb13011e2,0xb02345e92c6c2447fa16,0x3200022001afc08d17ef,0x5808e388cc008f8e3bb2,0x127df6119102197fb3a,0x7ff702cc819d7fe44752,0x8f1fcf901971c316042e,0x10f17a5f811a6fde900,0xc0469ea341149f27a290,0xffa957c0264400d7347a,0x3690336be4d11080087c,0x5b410a6e63b410adebc,0x21e9f9306ea200222db,0x9248e20021c5fe2f2800,0xf3e11a5a3c32800087e7,0x2010a4cdf658804341b7,0x8abb8a84524ec2537e92,0xab6b52e5b240356fe250,0x675eb02684918e3a0847,0xafe5e64a155e5d504a16,0x787c129a21fb9111150c,0x16111fe0e11150c5edd1,0x717c31343581968e103b,0x229e70b4f7225be14b1c],#[0x96f44a327ad61ba42fb9,0xc9fa32165fb169290f46,0xfc562a8cc148fa1d6cd4,0xb1c3e9991d938e0942a7,0xe9c65cec4cce5af0f0cc,0xcd87952cb95d34fd34cc,0x850706c2422a0f78250b,0x3877d3676446897b8544,0xe6c3ca96547102be8c24,0x703d35b78637e3b33285,0x69b8488e7974a90d0d48,0x3bb0c257fd9e30acc09b,0xbda49656c29c124967c2,0xeabd52cc52c9bea9666d,0xe69ba1290e6f325213b6,0x7ad7548595adea90b6e5,0xce97c2eb08d1cdb1643,0x27f1285c0686ce55854a,0xc5f8203293fb918c0686,0x3a23ec0cb]]
set_option maxRecDepth 16000 in
def g239H9 := limbs80 #[#[0x130080c0080200807,0x2001140000000b0dc13,0x10007050010dc1605c0e,0x250170e40b04c4100820,0x24200240101c0000000,0x11402018010740511007,0x140300419060050180f,0x11c03014000000e0c003,0x140b0280f0341813037,0x50000b01307c381001d,0x206a028341e00f07c9d,0x40c024470300c02400,0xc0f150020001604c00,0x64010d022000010002a,0x8004070200504800,0x8020080000c0000030,0x200b008070286100020,0x1607c0005c0109402,0x8044320f86d0101e,0x4c4c02c1b028140940d,0x3504f0341f0500003c49,0xc4a01045014310280a,0x345d050230009800c49,0x441700c010100209c0a,0x9c350ec0c0900c0403c,0x302f10c011740a0a003,0x242f040040100009807,0x8020200c004000001c,0x3100e0701c0cc0504886,0x58aa014000482d1f880,0x3000032832068010104f,0x1c010482900c4007014],#[0x358000643219c2500565,0x303f0500a00c2e01401,0x1800000090180400005,0x4160bc1c1400500403,0x2541c01e2c0041100413,0x184a008804010380302a,0xf000168570d80302c48,0x741b120260e86140401,0x6b42300003038ec0740c,0xc05e000013240307c25,0x101a005178884020c1c,0x14001f83a140580380a,0x2405004250300d06413,0x2204289040080107838,0x1400b1fc1d518cd42c52,0x2e83a0744c0a80704000,0x2a5c4ad3c10ac2627e32,0xb102181e5b08c10b4124,0x8388000000348545401,0x8db249f407e088c2d000,0x20625c894dc386b8925b,0x361140003ac2316e218c,0x29d70a6d0fb6b84000c2,0x2b94a04076c7791af88a,0x50932e207462fac8451b,0xccc942d04be105c02693,0x1c23ae86b62e14ed49c,0x5741b2c716995453711e,0x440ece1e280697f25d4,0x3bf230de3c851f5848d0,0x80ca8c271a7c035ea82,0xee08644b20c4d32d4c20],#[0xb80240d8a81a19fc0d93,0x8886486c526c740dd29b,0xd850034c174be53401fe,0xfd10200d133d42c32684,0x115aca430528d,0x3e68b5543bc7d30f6000,0x5b090c03b4ebd0178db7,0xd2d800089af07f611a0,0x1a03718595417c98e23,0xe7b0d7d0812334f920f2,0x589ba879ebac0f182828,0xe4c48dbf456ccc53540d,0x94a128c26aab7c41888a,0x2bb0a21c18d28488911f,0xc8e68321424bc478503c,0xc1e73180d4c13544f183,0xea2b18cfa0c5c4cdc292,0x974b1d2f685e10f50da2,0x1c29d2aa436930b2eb28,0xd690dc155a143c24d37,0xfc019422a00031800277,0xf91912d1abd535cc0cc0,0xe20b3e2d228b7ed0f88f,0x56c2e6000148c898b4a0,0x70d987a6184900e4c94,0x80000aa5c0300032e286,0x1eb8b149d08150191912,0x6dd25e078030c000ce57,0xa8e581332aec40805b90,0xc1dc20f49d4000003505,0x9d9109d27229ac085154,0x9f10390671f621f24980],#[0x533b4ec284dc9604b0cb,0x37d094b85da91928c0be,0x34000209e8b65132c628,0x2cd492ee863532bc3934,0x82d74c3011b0f4f1b903,0xfcd83f11c400047e00e5,0x80000d8e03ec2f40008,0x59ff8b923a48d9e43a87,0x10d47eb342ac2107b723,0xdf8e6786b80fc0cb0c69,0xe6ea6b100c5e3558deb2,0x448c3fc475342f425c31,0x26a03886841be807006c,0xde373093737542c40319,0x541c50bac828ef84bfa4,0x23807bb34510b5bf612b,0xc043b536e281f341ad43,0x5c47f801073220aae7b3,0x719b4698df2962c19e23,0xa1fadd40e82dda19c00a,0x5e8624f7a20e850d2b02,0x94874b78a0b31690aca0,0x938833f090c538abd90a,0x86d3160dea10e1370b30,0x860e2a00c3773074f722,0x2eaab3148730f5cba00b,0x5041c60f13012061d298,0x761bbc8231011108901c,0x6162ccff1efebec23401,0x444a0ed493535e453ca4,0x5fad931220cf332fc72e,0x9011f3b7cba734351711],#[0x4f3508e26dc3fb42fbc4,0x2df200ce3027d23f73bf,0x6246bee6917681031680,0x7b1ba16c0d5c73a932cd,0x3cfc012231c6db171efd,0xf647a317d8773404049c,0xe107421bcef2264c3ce3,0xa8c1a17711a119d10721,0x13e2dc06ea31c10a1250,0x7413066420c4f8f422c,0x92f147770ba804495567,0x4b44108000e150000518,0x47b416fc7ca267021e,0xdc769c6ff10c14c8d1c0,0x85d5043107c4c64e5d26,0x956028cd003d14d9b822,0x125782330244ded9cd2,0xc1cf84a40e7000323200,0x2fd4eb705e4f6e49d859,0x9185a919ec7ed254c806,0x58ea00cc2824164c6703,0x92de43343fc0000f821a,0x173240002372ca8110a,0xf3056c5d00002ce72130,0x64e003046c540aa10,0x3d7134990631c523f06b,0xb64a7827c01881a76047,0xe9144aac26e527741b93,0xcec617fabf12396b3a1a,0x12208e4b0574b1007d,0xdf30ca1a0000123744d0,0xb429919d206c2ce9d351],#[0x2834754000ce7086e2b2,0x1e1040b4d83fb211488c,0x6a00a82c7733d0,0x8ae9c450001a7fa14c00,0x8991b3c0962dbee9e4ba,0x6b84163ef4b882162f66,0xe212c1ac4944c52cb348,0xcaa0491005740aacc,0xfcfd61fca0963d2cea8,0xb8c25346054c3d3a6f90,0xc9460e800980f800012f,0x3dd144c91a039427127f,0xbaacb0d252b5efef0a78,0xd3a6b09929d8ac6287cc,0x147501a483c16400011f,0x7247e631d8c6d2e30559,0x96cb025f8c803f411608,0x31c94344000000228,0xa724fc53fc5543259c0,0x5944c071f26600000e08,0xec56c99706463c444607,0x2d711e4089cbe81392b8,0x71a76f1bf425b01dceeb,0x52319b83bac19c46e0,0x1f18c19beb50e119,0x34049600022227356319,0x8cbedc90428b43363988,0xa574701240cacd9b5c1,0x26ed1401820de087d2b9,0xe0444135dc7ff12f808f,0x10c3a4a8526c20d0c451,0xe8138d4ab9082c2f24c],#[0xb922dd1abb68897b16c,0xea3eaf193299684d4cfc,0xc24b4e9d33e49e31f78c,0x12a46490ade587b04f09,0x7383a51dfcbd31118106,0x7c7ce3620000000cfca1,0x32a144a3394000035,0x2421f0444e393ce88000,0x3f4114d943b2c78f1005,0x429f845e21d4ad8000b1,0x888012924230943f7cce,0x2586a9269a7f83fd857b,0x91cc4abd0b241bb0034,0x8b01c9c0e050dc4f1400,0xc8b3ed46e64d111db330,0x20c9d51a105f50c8923a,0xa426c34ac4a49133b346,0x4d98f873a545a74bb8b0,0x784b05cae849307a0c40,0xb842014b44802b24741c,0x82e4000d2a407e4fb004,0x20c39b0bf83eb4b0c16b,0x403380ef54db1356b210,0xbb0946dd26fabd032cc0,0xb651d4196afb22d6cf0,0x4d00024cc05839b1ad08,0x40e3cc4cc19b01b08a40,0xcbca07248123e9c8dc3b,0x2970c78f3824a4826322,0x2c0008244000c2a683ed,0x688b4b60000e12c92152,0x9020020000ecc3390c29],#[0x4b038e2a7443f46fe552,0x60b690c28bf04c77027c,0xc0b738,0x71e255057128d0000161,0x3a460c33a0a3c9c22bf6,0xb1452adb407c4b036884,0x38309fa2a4c06546e0a3,0x61d1538c8c3531f5475f,0xb12f045d0003ade31e50,0x4c2e328ce8f336a84035,0x26c1e28e2a3d541a4055,0x4203512e5106070d1d9c,0x32adc6802932cde2ce48,0xf98720000129a1e4030,0x46194c88894a1a5084,0x60eb21cdce8434b30180,0x1204000000000000012a,0xb9440cec4aa032228000,0x6b82183163511284260c,0x234485f1142effca0253,0x3792903e5434d0ea000,0xbb615f8444da4000d03e,0x6c80944e803a1fda0f72,0x1278c6a2650000f08bca,0x32148fc400cf258000,0x4dca54b509fd00033cc0,0xf29cab8240d8ade04493,0x1634d90884a7b00006df,0x578dfaad9d08c00051e0,0x30da9b29e11cc8a0ab14,0x21cae1fc24e2b6090,0x36e216447610c6bac19d],#[0x2d294455c48e8c0c0004,0x2c4e4745b66e6f637902,0x1a424822a24dae272808,0xf049272e0a6e30abd14b,0xda4c74654fc000000022,0xc2988510627c8500034d,0x2b83888b353fecb4846c,0x57099b0d90c80ee040bc,0xf3c70710215caf3104ca,0x13650160e6830442ba1d,0x3cc95a91fad0e46600ad,0x30fbe1518d6a19506f00,0x8af94acc0bcbfe86302d,0x4ee177465e33400021e1,0x59c2cf1ac430e961a044,0xd40288b0074448400053,0x31204f43dd44483c942e,0x5ac04c00012ce23e827e,0xa00019c300014828d642,0xc0c04aee182205a64e2a,0x4ec000518c0006108000,0xb44c0218eb46a1990272,0xe34faaa6194112147b84,0xe1d1140008473a80882,0x970e2d3238f680f0063c,0x6491c4a2d16b46184e22,0x8ca7492456534c402f0c,0x1131106a1b00000000,0x262b809e93d6074b3330,0xe0948f67b47f14d1342d,0x4afcfe0000516c414823,0x7a08bf18367e98f48e77],#[0x9b0000000011a4ffc1,0xa1124c868c000323c00,0xd2323cd3383770bab0a0,0x6a3a9f01400066fd08a0,0x2107d20032600000fa6c,0x3bc000315,0x8a8bd4007c89f30f06ac,0x3510334e41f083a43af2,0x8f0c000c87f47e2d3a05,0x3315c549ab7c80dc5d,0x52a5604fc00000024d80,0x83d84e08179c85c000e7,0x360824e0a1c61403dc7a,0xa75024000463b31f0002,0x20ad10ecf007499ab5f4,0xcc28000c76dac5a8060a,0x1c0000066a3b98d7c000,0x310af100319300013bbd,0x84434d370df000216d41,0x5891b74ca0bb3273ca5,0xb4222641643c40b2ebc0,0xaa7bb2f30b3ec84449a1,0x80061580213ba6052aab,0x964000517a1b508f4c39,0xc800044ba166d09db178,0x8000c76002c46a7376c5,0x47413379da8cca2c951c,0x70eb6b85569f90a844e8,0x10e3b39fc9e744f6e971,0x27c4316000113e117c43,0x5222e4c034359254000,0xf73ab4b20000ebe70950],#[0x22c6808a41e81cf11806,0xa40a233ca0fe647a44c,0xd8c9f016a5222afc459,0x1c9b88e9c4d44553,0x216517b0002385091400,0x1ec00050900004bb5ab9,0x12744ca800086a2c592,0x3484000247ca00b22600,0x9c2a265b4a0003000000,0xf3079a236000244b0002,0x452d6045413a1ec0003a,0x88910488c0a3890313cb,0x22745586e007549873cb,0x4b8fe09ef0020328449d,0xf3d400031a644951d310,0x40613d0c2fe2f74bf,0xa28b2b335c661bf183f4,0x9d23c06fca170608bbf1,0x4263c181167c7eaa0743,0xbb817e4fe9051625e105,0x64154b2dc48cf7fb456,0x524845e2c1728be01a4c,0x23b61690504e11c026c6,0xbd8aac37071614d4cf9d,0x128fa25400090ff2]]
set_option maxRecDepth 16000 in
def g239D10 := limbs80 #[#[0x58553545435053148465,0xd9763d8753d466559563,0xfdfbfbfbfbfbfdfafb77,0x141105cc0571025c03ff,0x4a141235d84d73185846,0x5d09d632754c8f722858,0x235d88f75235d48f7423,0x543650ce16138d44cf76,0x6161535d8cd7536590d9,0xced553b35d955655554d,0x3dc9cd76b5596cd74b35,0x573dd1cf7374d8dd1637,0x163d35cb4f7574d95d16,0x50d75d45974d74d35cf5,0x5d90f75435d51d6343dc,0x6758d8f7263dc58f7643,0x65655958f7465d519554,0x1565c35d30f76635d996,0x92116483dca0f71835db,0x35cb8d71e3dd60f7484d,0x393dc64d73035d78d74e,0xd73f35c7cd76a35ce8f7,0x8a54229d8c65631950c4,0x590a554295c8a7622958,0x29d94a565295d0a76429,0x62394c8e676295d8a575,0xe7633958ce55339d88e5,0x8d65635950d676539594,0x958ee543b9d91656459d,0x279589e764b9592e763b,0x5737958de5537950de57,0x5e565795d1e56479551e],#[0x5c52554d954f6543d95d,0x49995256549195277149,0x75499d52575491d52765,0xa776499d92576491d927,0x51a772695c9a771695c5,0x9dd1a57469d91a564695,0x6695d9a47669d95a5656,0x57189d932564c9dd9a67,0x2256489dca257289dc62,0x1d62665895962774895d,0x9dce6775899d6257589,0xd811807602e810c04e00,0x6f0a5849c2220fa06f82,0x8483f61e00e4069031c1,0x2dd1588a444ce2491168,0xe006ba34819a8c505fc,0x643320c10087d23d01d1,0x4132496649d24391c48b,0x5612a714eca4050427,0x319908c1c5ed2de967cb,0xe6e71a3789b4cd6e6913,0x4132018fb07af3c21d60,0x51e08d145822410e2849,0xe4d9265d2f0951495a42,0x314e4a4d51928713fe9d,0x885abacad606ad45502a,0x1d58a4c2a6002f6d760b,0xd59697343d9c0cb96513,0x3861c08de36e2368db06,0xceda75bba49cd6e53718,0x1bee9f48f6c7a1bc85df,0xcf0c184c41a60870167f],#[0xcdc5ce2a513588ec4161,0x517264920c87e3f11d48,0x9bc4d6e6653079704ab2,0x287f41e9fc4f76775395,0x5a9653f69a14a5a43519,0x4ac5d5fdae55692afd55,0x51b96dc16da96a7b3bd9,0x1e1301803bed5eb2eff7,0x33589d0910c18410c068,0xe4b8082d201906848d48,0x42e3a04e0a080a144183,0x8f116030d081022202e0,0x858c0728209a15150986,0x1128ac76080a08c9416,0xa490c0bc381506180d8,0xa81e5e2e8a61404498b2,0x63ac8c4089155100e473,0xb3e60260fe92844cc5b7,0x8efce02ef02112efe025,0x59e3fc8c0238c7fc6900,0x283e8094fe803ec7104,0xf48271fb490048a7fd2d,0x80d7f23c005365212967,0xd4223f6c0571ef0107fa,0x8482cfa709879021157b,0x281267bc0a1192ff7100,0xfce02cd710a1192fe714,0xa5f180ce301aff43a04e,0x9024de585c05378485c0,0x9ec4098f6204dbff1202,0xfa4940477a6e810fce02,0x15b940770f81957c065f],#[0x813bfc60115f9c057e70,0x67f46c0e7e6e810766e,0x7e08c33478119ca03394,0xc4ba28412aba6c8285c3,0x886dd482614bf7a0a37f,0xc7a00049bfcb00146afc,0x3f098263327f580a7447,0x1381f3e304120ecfb826,0xef40090775f00283fb00,0x2067deab8840093a07f,0x2367a6a24000d19f418,0x8b8011cfc6ee0144d670,0x16cf9904f4ff320987df,0xbf00cdbb7e020b63f705,0xce53fcc828deab80119b,0x263bbbc04fbaf1c0011,0x978146c7fe3640241fa5,0xb013bf380b67660273b8,0xb7a48135d8790d0a4e5,0x9237f8f95812094ed8,0x485df1840048dfdbe308,0xfdffe81282b1cafe3100,0xff4c0d0541ffb60d0555,0xffe9c00523c28f3047bb,0xffa508142ef8c200245d,0x199eb60317ffd09300a8,0x59efc1fe060911e5f418,0x1227ab58118248ff0304,0x3046dfa530465fbf1208,0x61e434281fe0608a3fe0,0x1fe01608eecec0c6d80d,0x80238fc299b048767606],#[0x525823cff406046dfc85,0x1fe46011a7fa030236ff,0x42148090973c7f918047,0xbffeeab014a3b80f3ffd,0x2040424aff9fc2494049,0x88281a0ff9d02c285fe2,0x6011f7ff40900909f4c5,0x1dcf501cb767e08dffd0,0x9033f823176fd099ea58,0x3e5dda904cd36dde9049,0xeed208f3b7bd208e27e6,0x7da1fa0a2725ff0469cf,0x97a38cf0469c97bd2090,0xda5bfd053be9401b19e0,0xd1e910339cb4a67e82bb,0x211a67e108bb8188452f,0x1ee09a3341c033203fd6,0x6b9f86413c4de4290577,0x142fa7f608c14fca206,0x8c0953fd47500122e278,0x8e35e3e0c0012576013c,0x32f13c1841206bffa800,0x34d75ec440cd5d7b1103,0xf9a8b80126be3d204800,0xbf170023d774c803301f,0x61d50489fdb9662104a5,0xa97fb7b29aa0943fef,0x1236f8c0011e9f213c,0x903f5ae9200491ff4ebc,0x9f93490024cffa71ac00,0x363ff106047]]
set_option maxRecDepth 16000 in
def g239H10 := limbs80 #[#[0x820300042810e48105,0x4282060408400080050,0x40011200481381000616,0x10a2c0000208000060,0x83023000600142050e10,0x200081060020104063c4,0x800782020118c242028,0x40098930001821c4c880,0x701081030900000000,0x38208001000c0858206,0x18c00280810a20600063,0x80005c500001c38a046c,0x30008100020854102009,0x1a100002218601060050,0x6000090430002041c012,0x448d000448152041030,0x41070070001027878204,0x2021c2001a08000801a0,0x800a3420013202800004,0x20000005540080018041,0xa741a30038296160040,0x420006301003804191,0x2808a0a60825101050a3,0x489c022c180000489602,0x28214502840204a82180,0x9140898504013831244,0xe088d189061400146000,0x1a104a72604110020871,0x4740000028e821808007,0x9517cac9c10e0c186124,0xf41824c039f000316c45,0x1ce00033318550000420],#[0x7f4dcc000c05d41b2a15,0xc07000000000010,0x13a400022d2895400,0x854000cf272de08d0000,0x1420000000a,0x400006cc000278e33900,0x3c800000000001013b02,0x78d28000000237080fd,0x6cc9000009ed2e800020,0x32130000113d09409,0x310e80001239aaa8000,0xb4ad901f421c102c291b,0x2152000000089c00afc1,0x45641730001217a9a,0x5a4d7103e8b040000898,0xd64bc000e4552f588241,0x4ac325e000215e000234,0xc0909468373e000981f0,0x600006424000cf480008,0x80000321b38000000062,0x3d8c4e487b000087ac42,0x6c85de260000038705fd,0x408bc3a081ea172e556a,0x43cbb15c7f6b8c879f3c,0x1b0f90080008560b0e,0x456f123c80103d0,0xd426e6bda0c000221800,0x1d8e84400010843ad899,0x8fcac42bece88000421b,0xa00032fd02c607300010,0x445200b0bcc000000114,0x3b000066f1881cee0352],#[0x5f2f2000220ae0221270,0x11f7878304187963450a,0xb77000000043eb308000,0xc700033a9ebfd0b54df9,0x4855907889400009fc1,0xe774161000000000009e,0x201940c69e10002813,0xcc40000cc280000,0xa232c18000000000,0x0,0xd906800000000004ab4,0x6000000067712ce03052,0xcfe18166b110632ff838,0x66b3ee4c502fa8dec000,0x22095679800000031abc,0xf3b22c5c00046f8000c7,0x3042c34000c05633d69f,0x674975888ca49266831c,0x2c6d50848a680d369523,0xc59f3d687bd2ab6d45b5,0x8c8000c6a00004917ac9,0xf51b7625535d8b143840,0xa2614a4310b6eaba3e46,0x37c8933a5f47881dbc51,0x2659f137000084607fb,0xc16f1470f3cb,0x2400c4822f08af400,0x8f63bb8fa3a6b0000000,0xc9aa600029aa82fc0008,0x39d000033085a726249,0x3eb4f31a5e0001412c8b,0x87e00000000049015d],#[0x10ca27a319300000,0xab9a19209ce3b7000000,0x80b252c011,0x3b2da43701d900023070,0x70fb0a8a41dcad027d00,0x36641dc9bf4ccba19078,0xd00002ae0c1a3fe2a75,0x90581514ffd2312e70c,0x8b2400000012e5000000,0xac00000000002223,0x21b0000000006441600,0xe30b00000e0429305500,0x36c8c59a7e8fe8c17b03,0x918b6312b08a00e58d23,0x61f31ec07798af00030,0xcb800006beaa4d4b2c00,0x8791b6bb048000,0x90b819a40400000000,0xc0000000000000000000,0x504000081,0x1900030b3cf900000000,0x89940004d2d3,0xc3fc00000013cacb7000,0xa3b37900010870000000,0x6e15503de9c60c612810,0xcd13010c7e99414e,0x92c0003b556986afc000,0xa64159380a124000ec30,0x502e71178444000cd522,0x11ee0000000000230,0x673394413c1902470000,0xd0000b00d1248145005c],#[0xf1d60e3489c00003570b,0xa00000000aa040006a4,0x40623340d57b280002,0xc0000000cc69aba60f80,0x8e4c000000000081971a,0x3bd1ccaf22b248c000,0x33ec877c0000,0xf126ce239fd00033a100,0xef80004458000cbb,0xc6103804583621cc0000,0xa8c062a0000000008081,0x1a910bb40bae26e1e,0xcd01184c8531c3,0xf73abcda0000a5000000,0x3a52000000060cb050e1,0x2389490,0x8e0c4dabe0bdd9fc6624,0x8886e3a5000204800000,0xaf38000907e19e00022c,0x930000ac19a9643bb14e,0x3c00000000008a658b0a,0xc00028491c500000004c,0x109a824022c3d80008e9,0xc30bb8238c1b80b24689,0x5eea205f8262ab78a0e0,0x800029060c3b31,0x74aa0740752c2000309a,0x3e9daeae4000c63b1760,0xd0640000b,0xdd40000000000000,0x15827241c000000041bc,0x906300d100031b80355c],#[0x108800013e,0x500004ee80000000000,0x8800049501a5effe0db9,0x1900694400048d994210,0xe600013b682b8000000,0x518aa428b00000000001,0x441f9db69393af00019,0x8df400000001970002ae,0x693410c4f83002c1693b,0x84b632c4ab0000c,0xf25f0003b4a815238e00,0xab500480000e3e3360ac,0xbc80c23df811e05d0002,0x8069cba60cdc2df402ba,0x323000000003a925,0xf7412143d00f1000313f,0x9d19882491cf4,0x59870be711b840932900,0xaa100e0746a57882465,0x63123b3e923,0xbc4000d05c0b428840,0x6b7c000859b14b01c11c,0x53c000896c30dc8651ad,0x309700000592,0x0,0x890a0c00000000000,0x862800086640000000,0x8cd7211000226a00000,0x2205503000,0x4b180008604000,0x44000000000000000000,0x11b103783e203400004d],#[0x3d90e8c24f0000000811,0x2440a80008f70000a6d1,0xc45736ee46b18709060,0x8e4398b000127c000000,0x2400000033b1e11f1f3,0x943986ab92dd0a4f2b78,0x1600002890003c0167,0x1e9e26722905b6a98807,0xfccf50000468d3250000,0xca880369000000000012,0xcfb15f4e300670001b5,0x136365342694e143f2,0x1004043539e8cba03a0,0xe14f000335e000137100,0x9ed00021bc0000000e94,0x22270103170002,0x30000000000000089d40,0xad7602400045591d,0x605a06cd7c06acf46343,0x2e80cc6aab004b6c0002,0xf309487eb39c58c2a142,0x1af41a43284faa0bb867,0xa641a33c000000000001,0xc2d8000000000000033,0x194c4fdc000843c00,0x5e4000000000000011bb,0x447c000ee4da4a4,0xc94aa46000000000,0x3e7cfe51682202224000,0x332100022c407d1,0xa02a628d8fc1a4781280,0x6289d20be00003d],#[0x35330c0001bcd0000000,0xed91d8f091b98b30b660,0x4afe89600000c5cf,0x4dcc4400067041eb000,0x4a42f33db109c00004be,0xb04059a20e5400000028,0x2807b000000c6a420,0x3a50ad5c0004478000,0xca033862021200022c30,0x931e0000250caec00086,0x2af83a400081ac0008dc,0x26f40000000276ed4d,0x2817913481f840800000,0x61e40008a1d3e30dea0a,0x4d4000495800082a03ce,0x2c0200021dc27b12d1e,0x22eb496614000008ae00,0x125145a9341000,0xe12031fe92da9288f0,0x5000123e0000000cba40,0xc79902f0001a0,0xf19c080000afb0002282,0x3a8f8d9701f00000000,0xed210600000002a,0x34a4200000000000000,0x22a800000000001,0x34ff0000000135901180,0xc6980008f0c000824f04,0xd6b29bc5e01648fc7237,0x431b000329540531a02,0xb2210003a82065097d8f,0x1da00000004fce20641d],#[0x828ce80004aca08d0002,0x700000000000000cc0f0,0x806c3f50571038000322,0x10a300029560000000,0xa1480e3f400020fc0,0xcbdb099000000000,0x13ac000000089b,0x17b84ec0000000,0x302cc9e628f00000,0x16802300000000f5c00,0xba16b4dfc2330000000,0x7e0ef0000131487728a0,0x2f8d02b33b0002b3e03,0x4cbe0610132406000,0xe20b980000c9c1030710,0x747c908181030000ea19,0x46260e26d59326d08125,0x6593e58ff6208ca91243,0x9c3334e6b2e78d0941ec,0x2d400023bc8ae800003,0xc0b0bff0754881424000,0xb8903413887d811a0000,0xece6400000000008a770,0x461400000021190d3329,0xc1830a6f014000,0x124445c4000000040f0,0x15d8efc00000,0xd9c004000612c149000,0xe1c0681c100010c604c2,0xa03850fe492503c25612,0xce04000000198,0x84011881f21fc0000000],#[0xd41d180b60588a713d0c,0x502947d49d08b1c0006c,0x52887bba305d21a1849,0xab0000ad800010780002,0xf47fc000000000000020,0x75c2646ff222d04310c,0xcb6a55c3c008900020ad,0x318fc0c99ef6040148c,0xa268c0a0894cada1b400,0xc46215362c94f4114c8,0x2a8b89a6d0ae53de0003,0x80000080c5f6b23c26e3,0xdd0079000214c6c0e35,0x93987fc03e06c9057ba7,0xf79b2893733f00022630,0x88300023c50002b342a,0xbfd00000000000000000,0xed4018128c8ef36f892d,0x433a1100dda3,0x90003025a0d6c00,0x77b3380000000cb8d09d,0xc380a84c805c00030722,0x13644190000c32611d29,0x2a387080000a2,0x31b60000,0xc1ec000000321605100,0x7038000c29c000cb0000,0xaa626e00000008034000,0xf12d0c391347cda92d9e,0x9349901424a0ee69200a,0x248b8157624c811858,0x30e24836d414c0008609],#[0xcd851e38919a90066f2,0xc228000cb90000000000,0x188645150f9810b926,0x6620c0002b1000000000,0x72fb0002153861ba2cea,0x1e8cf571bfc9ac3cdc29,0x8383b73e14a32b828ba8,0xa69a91d4ca5883105361,0x23f6012d2ec0fbe23,0x43888e00000f50000000,0x135000000087ef1124,0xe0cb0003966607400000,0x963000000048ff38b8e0,0xb00000000e0cc0000002,0xd08c39707b4000ebf60,0x35c0004f2c000000000,0x89d02b00000000001356,0x433e603e3136c5eb04e6,0x80000000277000000007,0x22d74d3b889ce2,0x6bc838204000025c0000,0xb0b34000000000000003,0xe58384e702aa00dc18,0x98c00000013820001a83,0xeb80006,0x8000438c0b7904c00000,0xc110000000834,0x21804c4939683cc,0xd000000084211cb00000,0x653800044f4000000019,0xa13401c9203460000025,0xf8b6c89e8000a924003c],#[0x3294000318d8cf33d3c9,0x247293cb54cea8000833,0xc9c42b843f70bd0001,0x40000000000000000000,0x3b67000113c64ca10,0x4ad616e48a8000,0xae0da0003360000209e0,0xd3538b5634f000000083,0xc488000c73403b6ab,0xa9e8fe90c883e1056c2c,0x500013c74b5b31c84a8b,0x8b4d17ea9a61d,0x35bad68d413bd0000000,0x6a11c023002106e80004,0x126fc7248174de328608,0x8ed78900000000000,0xa36f1294c8339284b8,0x5c72800000011f100000,0xc7e50c20001b6,0x216f0000000c27c000,0xca9c0000,0xc17589e2100000000000,0x2ca4806285007a9cf4a7,0x6e2a341508a023b00ddf,0xeabc403604b31700a60a,0x901f31da55c89180d42f,0xe46020c3760cd0001085,0xd440909b71ddca940004,0x814363d70710d6913ac8,0x686b13306b]]
def g239D11 := limbs80 #[#[0xf6158751545414c521ff,0x66559465d8d63d4d5350,0x3e9b8ac461c88c1a00d9,0x8092c45ecdd652dd4692,0x581820b010310838406,0xe0056c6b0212090d040a,0x1cc01800b79012bf100,0xc03320191b80e8019fe8,0x1dce20143601c6c03ba,0xaee00c7ff8]]
def g239H11 := limbs80 #[#[0x18606000002098108,0x44b0b023c48802051003,0x425a082c429025048104,0x39000300002008080000,0x7c08c0f88303019200c5,0x56a2d69c002b78f11fd9,0x90100005c00000f3917c,0x8b393400633c7588246,0x60003a08000002080000,0x9e309e6c12c1898c0007,0x905a57cddcba0c000001,0x8740640023bc2635622,0x58001ab000000a0a86f2,0xe9e00051c1654c003501,0x117000315856a073de8b,0x4aba29c2a6a550d00000,0xa6b318435640035c0a71,0xe6b8cba314c06895608f,0x9d29cf0bf97c62e89608,0xfa0034936694ec1350e3,0x25526faac0011fc9b4,0x20ea2827b57867950,0xba726f000300e4700000,0x89ec0000000000d4e8b1,0xd006840f6460ac51801c,0x40000056bd210a02d000,0x1c00051a381514300001,0x25485c4f8c00019b001a,0xd6c0011b5c238502a210,0xa4d3a96986352bf5c314,0xb71311e15b5351ebb2f6,0x81c4389d4333f4910],#[0x80c91bccc0e31d93ea7a,0x6a2e7060021f00695cc0,0x8f41102532442048e620,0xceaa5c94210004d76c0c,0x20033e75075465f1a400,0xb000571aab03c00000cc,0x2400000112e44260aa50,0x69fd26a0c0020509f5d4,0x960c9c1eb1645511090,0x87e200632fa0031125,0xbd0609d4399782c0000,0x9d67646328b2aa12552,0x9e450e00002480046c00,0xc28975472710000013,0x8113ce074fe000000,0xc3aa64000a4]]
def g239D12 (j : Nat) := if j=0 then 0x80c101002ff else 0
def g239H12 := limbs80 #[#[0x69f0005004eb81518020,0x160007a01bc02600d21,0xf282228d8000850034b0,0x720002ab1016c063,0x730]]
def g239L : Nat → Packing
  | 6 => (1,6,7,0,0,0,0,g239D6)
  | 7 => (167,5,7,4980862,119,13,1209,g239D7)
  | 8 => (1246,4,7,8716815,138,16,1362,g239D8)
  | 9 => (1064,3,7,2687121,104,16,1223,g239D9)
  | 10 => (177,2,7,655376,68,13,1108,g239D10)
  | 11 => (16,1,7,65537,0,9,1043,g239D11)
  | 12 => (1,0,7,0,0,0,0,g239D12)
  | _ => emptyPacking
def g239I : Nat → Nat → Option (Nat × Nat)
  | 7 => lookupShort 1 2 0 3 0 1 g239H7
  | 8 => lookupShort 53 263 8 11 8 1 g239H8
  | 9 => lookupShort 388 1693 10 14 11 1 g239H9
  | 10 => lookupShort 338 2011 7 14 11 1 g239H10
  | 11 => lookupShort 61 307 7 11 8 1 g239H11
  | 12 => lookupShort 6 43 5 7 4 1 g239H12
  | _ => fun _ => none
def g239 : Forest := ⟨239,12,fun i => g239Y[i]?.getD (0,0),g239C,g239A,g239L,g239I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P6_0 : block g239 6 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g239B6 : block g239 6 0 1=true := g239P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P7_0 : block g239 7 0 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P7_96 : block g239 7 96 11=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P7_107 : block g239 7 107 60=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g239B7 : block g239 7 0 167=true := (@block_merge g239 7 0 96 71 g239P7_0 (@block_merge g239 7 96 11 60 g239P7_96 g239P7_107))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P8_0 : block g239 8 0 56=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P8_56 : block g239 8 56 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P8_152 : block g239 8 152 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P8_248 : block g239 8 248 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P8_344 : block g239 8 344 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P8_440 : block g239 8 440 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P8_536 : block g239 8 536 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P8_632 : block g239 8 632 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P8_728 : block g239 8 728 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P8_824 : block g239 8 824 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P8_920 : block g239 8 920 83=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P8_1003 : block g239 8 1003 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P8_1099 : block g239 8 1099 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P8_1195 : block g239 8 1195 51=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g239B8 : block g239 8 0 1246=true := (@block_merge g239 8 0 632 614 (@block_merge g239 8 0 248 384 (@block_merge g239 8 0 56 192 g239P8_0 (@block_merge g239 8 56 96 96 g239P8_56 g239P8_152)) (@block_merge g239 8 248 192 192 (@block_merge g239 8 248 96 96 g239P8_248 g239P8_344) (@block_merge g239 8 440 96 96 g239P8_440 g239P8_536))) (@block_merge g239 8 632 288 326 (@block_merge g239 8 632 96 192 g239P8_632 (@block_merge g239 8 728 96 96 g239P8_728 g239P8_824)) (@block_merge g239 8 920 179 147 (@block_merge g239 8 920 83 96 g239P8_920 g239P8_1003) (@block_merge g239 8 1099 96 51 g239P8_1099 g239P8_1195))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P9_0 : block g239 9 0 6=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P9_6 : block g239 9 6 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P9_102 : block g239 9 102 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P9_198 : block g239 9 198 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P9_294 : block g239 9 294 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P9_390 : block g239 9 390 39=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P9_429 : block g239 9 429 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P9_525 : block g239 9 525 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P9_621 : block g239 9 621 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P9_717 : block g239 9 717 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P9_813 : block g239 9 813 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P9_909 : block g239 9 909 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P9_1005 : block g239 9 1005 10=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P9_1015 : block g239 9 1015 49=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g239B9 : block g239 9 0 1064=true := (@block_merge g239 9 0 525 539 (@block_merge g239 9 0 198 327 (@block_merge g239 9 0 6 192 g239P9_0 (@block_merge g239 9 6 96 96 g239P9_6 g239P9_102)) (@block_merge g239 9 198 192 135 (@block_merge g239 9 198 96 96 g239P9_198 g239P9_294) (@block_merge g239 9 390 39 96 g239P9_390 g239P9_429))) (@block_merge g239 9 525 288 251 (@block_merge g239 9 525 96 192 g239P9_525 (@block_merge g239 9 621 96 96 g239P9_621 g239P9_717)) (@block_merge g239 9 813 192 59 (@block_merge g239 9 813 96 96 g239P9_813 g239P9_909) (@block_merge g239 9 1005 10 49 g239P9_1005 g239P9_1015))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P10_0 : block g239 10 0 3=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P10_3 : block g239 10 3 81=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P10_84 : block g239 10 84 93=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g239B10 : block g239 10 0 177=true := (@block_merge g239 10 0 3 174 g239P10_0 (@block_merge g239 10 3 81 93 g239P10_3 g239P10_84))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P11_0 : block g239 11 0 16=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g239B11 : block g239 11 0 16=true := g239P11_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P12_0 : block g239 12 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g239B12 : block g239 12 0 1=true := g239P12_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239T : checkedTables g239 12 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g239 0 0 0 = true)
  · exact (rfl : block g239 1 0 0 = true)
  · exact (rfl : block g239 2 0 0 = true)
  · exact (rfl : block g239 3 0 0 = true)
  · exact (rfl : block g239 4 0 0 = true)
  · exact (rfl : block g239 5 0 0 = true)
  · exact g239B6
  · exact g239B7
  · exact g239B8
  · exact g239B9
  · exact g239B10
  · exact g239B11
  · exact g239B12
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239G : graphValid g239 (boundsBefore K191) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low239 : Lower true (varsX 239) (graphGoal 239) 13 := lower_forest (g:=g239) (i:=0) (hints:=16778547) (before_sound K191 V191) g239G g239T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K239 := extendKnown K191 13 [(239,[]),(247,[16,67,101]),(253,[48,33,65,80]),(254,[64,33,49,97,81])]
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
def g255Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x80ff00fc0600303c01,0xf2ece010decde74346e4])),(BitVec.ofNat 152 (word80 [0x891111040400211400,0x924ca004444442414284]))),((BitVec.ofNat 152 (word80 [0x7f00ff00081820c01e,0x10f1cf1d323811a89d])),(BitVec.ofNat 152 (word80 [0x850505140010204404,0x10208e151608118084]))),((BitVec.ofNat 152 (word80 [0x10603f0020,0x11f022fe1c3c0a937ab])),(BitVec.ofNat 152 (word80 [0x8303030c0000210000,0x14000741c340a81523]))),((BitVec.ofNat 152 (word80 [0xfffc2000c000c0,0xde00c300003ff8e192d])),(BitVec.ofNat 152 (word80 [0x122222082000400040,0xd8004000001b58e1909]))),((BitVec.ofNat 152 (word80 [0x7fff00000083000300,0xe000fc001fc002c1131])),(BitVec.ofNat 152 (word80 [0x20a0a280081000100,0x4000f0000a8002c1131]))),((BitVec.ofNat 152 (word80 [0x80000003c0fc0003ff,0xf0000ffffe00003021c2])),(BitVec.ofNat 152 (word80 [0x244c4c7280b9024bb7,0x20000bd89a2000002000]))),((BitVec.ofNat 152 (word80 [0x3ff000003ff,0xfffff000000000c03e02])),(BitVec.ofNat 152 (word80 [0x387070432e004412f9,0xcbe9c000000006002800]))),((BitVec.ofNat 152 (word80 [0x3fffffffc00,0xffc000])),(BitVec.ofNat 152 (word80 [0x40808080114698a000,0x20000200000000000]))),(0x0,0x0)]
def g255C : List ColumnInfo := [(1,0,254,0,13),(2,0,253,0,13),(4,0,251,0,12),(8,0,247,0,13),(16,0,239,0,13),(32,0,223,0,12),(64,0,191,0,12),(128,0,127,0,11),(36,0,219,0,10),(68,0,187,0,10),(129,0,126,0,9),(132,0,123,0,9),(0,32,82,141,8),(0,64,41,150,8),(1,32,82,140,7),(4,32,82,137,7),(4,64,41,146,7),(96,0,159,0,7),(128,32,82,13,7),(128,64,41,22,7),(160,0,95,0,7),(192,0,63,0,7),(97,0,158,0,6),(100,0,155,0,6),(129,32,82,12,6),(132,32,82,9,6),(132,64,41,18,6),(164,0,91,0,6),(196,0,59,0,6),(101,0,154,0,5)]
def g255A : List (List Nat) := [[],[16,67,101],[48,65],[64,49,101]]
set_option maxRecDepth 16000 in
def g255D9 := limbs80 #[#[0x25d76595526889759552,0xe5f92595525db9259552,0x5d9655c9522a5655c952,0xa9d655c95269d655c952,0x619755c9525d9755c952,0x29d865d552699755c952,0x25f926195265c9761952,0x2898721d65a5f9261952,0xea58721d65e898721d65,0x61d9221d65aa19021d65,0x680875d5656959221d65,0x5db925d565688875d565,0x21f965d565e5b925d565,0xe979261d6521d7560965,0x65c97e096568887e0965,0x25d75e096521d75e0965,0x2617559572e1d75e0965,0x2619259572e897559572,0x2619759572a5d9259572,0xe5b925d57269b925d572,0xe899759772e979261975,0xe9f547ea3dcd6e1f707f,0xdb8dd97acb75daacdd56,0x7b4b795bc9de1eee3d71,0x5f0df46f8b7b1ed8de9,0x65f6c35ba916c548b7ee,0x5b6c3c7b81a7db0d0ea4,0xf4c45d86210d80826e87,0x72557b926a5c929ee089,0x40b1b1060d3876e5c237,0x695b0354d817065c05b6,0x3ba307d91816e8e734e],#[0xfa68a6bb441aea3336b2,0xb599ed34e0aea553610c,0x2794d83ca6c1a775148b,0x754d83ee65dc4b65025b,0x5ad8327ec973b64c03ba,0x6db2d2ae15a36caadb26,0xdaa7561d4236e946b85a,0x49eeee9371749d7b54cd,0xb6eec9171648bba941dd,0x2b01e81200043a7a23d3,0x688a07a86e05c04c83a8,0x1010ec8d98ca8ba8a789,0x6a95714993792591390a,0xa1d99c89b49a098c9791,0x247a3e22a2172099fe1e,0xb6aa0a9527f26aa60a55,0xf32a31b309af42e12cba,0xb9f39337bb6c36034cb3,0xf0c07bfa3e83d7bc03af,0x8099e2f4de37c1f27c7,0x459190782c8405607e10,0x73c180b8960cdcc0968a,0xd285885f0584ecc8491a,0x414ccf15c41502633913,0xc442193c114481305805,0x9280fe14cfa162286311,0x24d4f63745513120405b,0x62a4ea481c440340a030,0x77e79034ff080023c91,0xf7e000473efa004efcf0,0x3afbf000239f7d00271,0x466efc031ffd00267eb8],#[0x275fe040011f7e7000,0xbcfc0011e7bc8046bebf,0xe8031e00c3d697000480,0x1b7e38841180ff380919,0x70008e5ff00947fdd201,0xfaf80008f7e700269fac,0xffc2000479ffc200047d,0x8fdfe0027df83f00047d,0x2cfcfc800238e3c0011,0x878e0000cc7f80098ffc,0xff0095e8034ff7b80023,0xf8d000473e4063ff00a5,0x83ff00abfdfa0000913f,0x7ffa9000479fefd00004,0x78da000cc27ff8c0011d,0x5fa4001967ff3180023d,0x4c1fdf000033afbc008b,0xbf20307f7200066bf800,0x3ffae6000122f3e0013b,0xc0011afa700052efc80c,0xc001197fcfe8000244f9,0x9efe00136fe800023ef9,0x13fc80001]]
set_option maxRecDepth 16000 in
def g255D10 := limbs80 #[#[0x595525d9655489759552,0x54a975955265d6554987,0x5957254b9759552e4965,0x5c9525d972549755c952,0x54b765c9526597254986,0x65975549865d5525d975,0x5d95261d7654b925d552,0x54b985d9526617654995,0xa5d86549976195225d86,0xdd9526598754b9261952,0x5958721d656637654995,0xa60875959221d6564087,0x5d5655d975594875d565,0x597925d565e1d7559592,0x5d5825948760965e5975,0x61d65a1d825958760965,0x5978761d656498759492,0x656875979561d65e4987,0xe0965e1e8759598a1d65,0x59575e096525f8259487,0xa5f8259687e096565f82,0x59572261655cb87e0965,0x5c99259572615655c975,0xa5d655c9985957265d65,0x59572e5d655ca9859572,0x5c9865d5725d9755cb98,0xe59755cb925d57265975,0x5d97565b755cb9261572,0x5d78661975249865d795,0xe5d865d79561975e4986,0xe097565b825d576e0975,0xdc985597725d565dcb86],#[0xe4965dc9985977265d65,0xfb87f65985dc9965d772,0xfabfa7f9fb9df97f8ff8,0xb7bb5fb5eb5bafeafbad,0x7fc7bbfbbdebddbdbb9f,0xfd5bd3fcfecfbcdfcbfc,0xe5fe5bddbdbed9fd7bd5,0x5bf1ff1befbedbe9fe7b,0x3cebb07fdbf9ff9bf7bf,0xd28c2fa6110b0c20b69c,0x31a040daeb5c1e88996,0x760e075271461cf16d12,0xe834e1e969c3d6cb07ad,0x521e02a43a1d387a6a70,0x10e9844ac308a5761107,0xa04d3d308a5a6114b2c2,0x46538a8fa8134b4a249e,0x28b63a914c1522a3e9c5,0x83970b032e16b5d82a1d,0x703412e06461c0a0d385,0x274c0a5e88149d401a39,0xe010688022d08049a001,0xfe981a1d10312a900e32,0x81c1d10323a806e72e0c,0xed30441a208bf500dee9,0x1083a20c23521086a021,0xb961b230c360e58840cb,0x1d114e3a5e88711d40d7,0xf4e48de9c7a1d10f8ba7,0x4c6e9c993d1131fa6226,0xe9c9abd3935fa526c744,0xdc1d11a5da528c344502],#[0xd398629730c12e618e88,0x627a22cab2e54a680a92,0x972e434a5c9688b91d29,0x2474a649e88c84d49757,0x2ef1d65de52babc1ba73,0xa85d9d21d13a609878ed,0x61d51d33aa186754f44e,0x9bd2bd9186771730ea22,0x43d17a27aaf30f55261e,0x35a57ee74af5de89e85d,0x722b450436a5fabcc3f,0x1f4ef88e95f13d13e29a,0xf09868a106d3c221a580,0x569a33abb4609a784ab4,0xa33bcb4675968c6f4b0c,0xdd4453ba28a6f4b10e69,0xd7a575aeef4525de8a38,0x5a7aec3315dd65ebcac2,0xa917314e8e9a9b0d4577,0xf45555e62a9bd2d593a6,0x588e96b2bd45573a5aae,0xe96c1dd1585fa5acc745,0x391d2d927a2b2375160d,0xd02673974f170e9e221d,0x921a552af2ea02aa5314,0x8769110ed10e89a2bcba,0xcab2ec89689914d0328b,0x2ee09689c04d4b621a56,0x245d9a4bd13413a56aab,0x5d994d0338b9769112ed,0x2bcbb721a56ec744d556,0xb247b96487f4c89ee591],#[0x3da24b470e85ee9923cb,0x8406b44828e1d2d043a5,0xfb4c74d68919b54a036a,0xe7a0694f2ac39e66a83a,0x5a60e1bd29c62a83ceb0,0x4e47d11c8ca2381f5271,0x1caaa09a23eaf52722e9,0xad8f875b072ab63e1d54,0xb875cf72cb98e1d6c1d2,0x58bf0eb84689739cbae8,0xd52a98e5d54bcaaa19a2,0xb65e956cbcaad23a5564,0xe59710d12e63a75b1f4e,0x88cd13173875e2744be4,0xd1520ba260c144c156a5,0xfa7a2274b45665a912,0xa295270d282e9e893d15,0xb072b35de5e5c1cacb11,0x2f39de9e6c1d2cd77979,0x6d5d8806d14f6b9798e7,0x8a254c346a9768d37444,0x59c34a4fa2a1330d22ae,0x14a03f00c60200054000,0xbc0a5826808801b405c0,0xc10803d00e503680c382,0x171058a15284e2126045,0xec07621c906c819c861e,0x4090e234089021287f61,0x8a7c28d89e026d098825,0xbe82ec0b6c2c78b002af,0x7834e8d023320c883138,0x3a50e5c38a8df236a0d],#[0x3fd8faa3db0f3c3c00ed,0x64914a44090c4424104a,0xe12ec4ab125a48011c24,0x94304fd93c44e493564c,0x5ec564153e53714a6518,0x2e5bf96d45a6166258c1,0x4613181a5f3179c5d817,0x68519c0662194463c189,0xf61b786d51b066aa1a54,0xd1d2e73e1cb07171c0e6,0x9e9c7951e1a7791daa75,0x107f49f807d19f047b9,0x8084aa0dc826205880d2,0x8bf22b2897a21086fa1,0x935a49490ca3de8eaa35,0xa3a63c97825929552516,0xda7c09e8a76c9c5a6c09,0xa944a4728d2a2228529f,0xb04ab02a74a8829e0a64,0x3cb04abecaeaab7aacca,0xab582d36b432ca8b182c,0xb9fae36b7fadceb6aad8,0xe4af68bcfaf14bb32ea8,0xeb122c323070c062fdab,0xb320cb5b280c8e31dac5,0x4bad1ab420cf833accd9,0x3cd8735fcd72b584d47b,0xadd8370cdbb36bada236,0xe2a3854e0d3814dfd37a,0x7a39c4e67b978e4b390c,0x73b02eb8ba9ae9eba32e,0xbc70f0f3c20efebbaeed],#[0xe24f78bd8ef4fbd1af31,0xb0fda3f20fb2be9cf9b3,0x9047c0f10294057001bf,0xbdc2b5094c1fd06e417,0x2e448911243ef0e64353,0x9c6d30481fe4f078fc31,0xf8488e2c20cf660c8441,0x925178825a274a0ba3c9,0xc2b0a8b09040500e1063,0x2b23d8b0fa20986b12a7,0xcc1612d254d0b73315c4,0x60c4a50105dcf072609c,0x14945948936083815048,0xf0eaa51848a3019440da,0x50542b185a268606dc10,0x38ff59200090c822a345,0xdef00268e7ce00509f80,0xf20050ec01b57df80023,0x5000f9fa8fe40255b7,0x243700676e00f77f9a,0xebf8e3900048dfcf50,0xbf8fa0008e7f70013a7e,0x527ed80139fdc004e,0x9d78f9faac00126e7f6,0x55800245b7800a0f7f80,0xc001227eff9000479ffa,0x138ff8f540009007fea,0xfc0051bf7b400122fdb8,0xf6c00a27e66b000482cf,0x27df60008c7f60005073,0x3bf0010fbf10106ffe00,0x479ffeb40008efc40],#[0x6ffe0027a7cd80144ce3,0xd90032cff1100047000e,0xffcac8000927f9044d5e,0x4effd960127ed4027df,0xd7e4400a2ff8009afe00,0xf80098fff800050ffa00,0x980139ef80133fe401ef,0xec031fa6004edde00e7e,0x81fbac0011eff80013be,0x107befc009f7c75a0004,0x9fa8011aff800139ede0,0xa1df201f7fe8001197,0x1237fd7c8000917e0c,0x8000331fdc8013cfe14c,0xfac01e7f80045000fdfb,0xff200e7b300275fd803b,0x251f90026de700011d,0x92bffd00004755fefa80,0xedf9100328fd7e10000,0x3cff0008b7f80099dd70,0x4eff98066ef0077580,0xd7fc880023bbf0039fa6,0x800246f7c80023bdbc01,0x13d7fa80000cebf9af5,0xc7200090ff7600e79ff0,0xaf1c800245ff480138eb,0xd0000489fc78f0000903,0x1f14f80000d0f0036fd,0x23efdd0000486ff401,0xbe00e7f5f200503ffc40,0x9dffd0039fff800275f,0x45fe0009d7ef803dfe00],#[0x71fd0f40231fd7c801,0x8eeff90089fd000230,0x33a00d7fe0009e7d79e0,0xd32fe005176f20050f00,0x3f9f20001206bc780023,0x8ebe3b8000483bf8004e,0xa163fc8000480bff0000,0xce3ffc4000239f9e7000,0x47b7c00993fc060000,0x44c7faf50001247faf80,0x80027b7f1002839fc001,0xbfae00011eefc8013dff,0xd68800244ff7fa000090,0x8efe400000cf7e80265f,0x1dffd003effed00004,0x22bf2580000685fd6010,0x11c7f900008ebfac0,0x2257e0800243e0038ff2,0x93bf94008dbe304001,0xca7ff2980144e9f020,0xe7f180011d6b80437e44,0x1db8036fea00119bbc01,0x93b9f8d008cf0033d80,0xf60077b003afffd0c000,0x7fd00678019001dec00e,0x60071fa9000473e70026,0x7b003ee7e340233c00cf,0xe7f140011dec00ef6007,0xcfdff100000cf7ccc009,0x3f4f80000cedf0e00000,0xdf00001a1be1c000019c,0x8004fbfe7e6000120bf2],#[0x47cfce00000ce5fff,0xe0000479fc00008fbfe0,0xcb5c5e80cabeb004cf,0x1247f980001233d7e4,0x7bf58a0000691bfaff58,0xb0035e600997fa800234,0xaf3004d3f1810023a003,0x3f82b00024a003de6009,0x38ff180011d7fa40008f,0xffcf000152003b003200,0x143003265fe000000d04,0x3b70066e00c4fff200,0xe7f380011d7fa40008eb,0x121001f7fe800119001,0x285fff3000238fffa000,0xb003800cdc018ffce400,0x56000491f1fc000090ff,0x499f8c6000487401a7f0,0x2399fdc009e7f146000,0x19dbf003bbe8038df980,0x8e3f9a0008e5fd38000,0x488ff700000cfa3be00,0x23cfd5400048c3fd400,0xe00000487f400f3fe800,0xdfff0004f7ef00050bff,0xf8680001a37ffac00023,0xdd2000068b7ef0014553,0xc5720009013f9c00a2bf,0x64e00513f1e37000485f,0x7e39f200090e7e00f7]]
def g255H10 := limbs80 #[#[0x6ca167b8042280109008,0xb0018b80000000004b7a,0x11123c3a8000,0x60a8e00000000000200,0x66e00000000000,0x30840000198e14175120,0x7c000000020c000011,0xeb0000073e0,0xc0758480000000004080,0x832ca080000000000018,0x9089ba03e3b42a000019,0x9d5a888001d94a000004,0x5ace000001e00000000a,0xa0000021896000000009,0x90018461d80000118018,0x400001a880107a681,0x10d45aaa04a94a980,0xa800a1a9000000000000,0x3e8cd10001c,0x154801a3800808000,0xa8000000000280068000,0x3a268c800000001,0x19c00000073a90000,0x96e2000000,0x32ba15000006a0000000,0x980105a8a000000005ea,0x5481,0xdce40000000406000000,0x250a70010,0xeeac00000004420006c0,0x18,0x3e7a0000000000004480],#[0x29600000000011]]
set_option maxRecDepth 16000 in
def g255D11 := limbs80 #[#[0x5d9525d5525c95259552,0x21d65dd95261d5261952,0xa1d6561d65609655d565,0x5d57259572e1d65e0965,0x5d975e1572dd57261572,0xe1975e09756197560975,0x61b75617725d77259772,0xf7feff5fbbbf5fe7fcfb,0xffbdf5feb7bff7dedfcf,0x50fffff7f7fedfbff3fd,0x60c5750c5650839252d7,0x604792025860b7760b57,0x210f9700d970218703d7,0x81859818f96121861479,0x22059830d95311923079,0x5707962a792287972279,0x27939278798709977317,0x2c05969099688b967b79,0x8c0997c2185c3175c139,0x560796d0b96c8798c059,0x643d7640f92405976217,0x2395903b3874308743f9,0x5513925069839d873919,0x2527925249251f8750f9,0x859f8758d955a3955079,0x2a8f9598596b05926859,0x608792d8592b8b97a939,0x7049970489704d960cd7,0x6149961497614b9704a9,0x81a9981a9871c9951cb9,0x722a97229972289722b9,0x574d9272b962a9962ab9],#[0x77199773997749857497,0x8729987289871b9773a9,0x279b9872b9872a987199,0x67b98679b967b9767cf9,0x68298684f9283b967b99,0x8c2998c3997c4f92c1b9,0x6d2996d3b96cb996cab9,0x74a8874c9754cf824ab9,0x561b974ab874aa874a98,0x762a8762987628876497,0x762997628976199762b8,0x744b924499242b9762a9,0x251a983b987399923cb8,0x754b9551b9254f9254c9,0x25ab925299252b8753b8,0x269992699985bb875999,0x6a2986a4f82a2b926a99,0x6b2b86b2986b1b96a2b8,0x59ab96b2996b2976b199,0x5a9b92acf92acc92acb9,0x2b9b97abb97ac386acb9,0x2da992dab92ba992b999,0x40210005176b5176a2b9,0x5834015609503d816008,0x3a17e0ae850c25211107,0x2188c04201ed0e586d83,0x6062e615c8a804fa2681,0x1e28e9871836d1a58ca4,0xc90c46922610bc80c3e9,0xb2b114dca204eb260928,0xd8c8e6303031764b6258,0x333871bc8dac6bb34d99],#[0xfb4f907ac3bf1d8ce867,0x8bc448a1c90a48354071,0xa5ed2a293748aa3f51c6,0xea4250e27ed3ae9b44ca,0x82bad59aab854da9ed4b,0x8abb05c4adb169eb3758,0x4b31c1886c1f6052fc97,0xaf0d4969a34359cecbe6,0x72c38d9c32df06e1b66d,0x1e58eff76e3ae9d38e75,0x67e83ecdf36f7b7b1bd1,0x3a14b088832411603eff,0x8e8b4450625710e875c3,0x99248d2218ffc74a3771,0x2fe96a4ae253b28d93b4,0xcede72d37a9afcd02637,0x147da2d50e28253f49e8,0xf550aa3d502a6f52f295,0x175e3ae256a2b2d570aa,0x83878ed41680b2ad8bac,0x9982c3f171a98486793,0x1c1d1d88462296249c23,0x228a9c33999d1524506e,0xad2d0872171c144c2489,0x2f889498341854a46918,0x139fc9c009c40098076,0xe7793800a53e008bff28,0xfee780050978043e7e00,0x8046ffb40008ef76c020,0x80143ff200effc803ade,0x8bb80135bde0028a7ed,0x7fa00023dff620050e90],#[0x76c0052ec01afd6400a1,0x98ef258014ba4022fe,0xefa00918f8cc00024ddc,0x36f7600149ffdf00050e,0xfc01cd9f8013dbd96005,0x38fae000239f6700277c,0x6010bfeac000487efd80,0x27777d8043bbec021ddf,0xcc00024dd2e005179700,0x7f9000a29ff080053389,0xf5000480efff7800527f,0xa7500155ffcea0050047,0xca002a087fd464024dff,0xffed940054f1c022fff6,0x27fc8004e7cf8400293f,0x7fe60087fe50087f8a01,0xcea0050c00c7cf840029,0x7fe2060004977ca0137,0x80145bfe4c00a1ff9402,0xfe48055fe7e80029a7e4,0x24b7feb0085fc000465,0xe23e64001214fd4480,0xf5e7c80143fe8033ff2,0xfa00f3eb2680024bff20,0x51b1fc00118bcb80143e,0x11e0fe0008c79fd200,0xf77c004f75e00285e6bc,0x9f401eebc00515fbe004,0xa6fce7800517c38013,0x2cf8004eb7c0117f33b0,0x801c4ff2000243fbe802,0x77bd007b2ffd1f80153e],#[0xb580055b9f80008efa00,0xec00293ffee000a0fffe,0xf800537f39870029bf6f,0x51f801efcfb380145e6e,0x2779b000a67e12ca8002,0x7af590000937f59ce005,0x287f6d80441f99000124,0xf580143bb6c024fbd900,0x4f79700283bac00a2ff3,0x2fedf3b600547ba5c00a,0xe7fa00e7ef8009c7f402,0xebc0050f7a00f5fbe004,0xbc36700049bff39000a2,0xa6ffa80139ffa480053,0x380024d9f0009cfedd00,0xbbfea005167c0027de1b,0xbf20014b6a0106fc0027,0xcf0a002cbff39000a0fd,0x7cffb66002a7ae00f7af,0x927ff500149fbf40051,0xb0033c70085401d7fe60,0xf9400a5ff98022fd0013,0xf7cea00524f2c0273e9f,0xfe007bf4004f6f7800a0,0x233efa00effd9b0093f,0xc800047be1c009d7f780,0xdff9c002739fdc009d7f,0xc009df80187f0e080024,0x7ff90071f4f0004739fd,0x90077fea008bff920028,0xe0009cb007dffc80011d,0xfbebf80008f4fa400a2f],#[0x24affa100047de620008,0xa9f7cf40257f26a000,0x1ff9bcd0]]
set_option maxRecDepth 16000 in
def g255H11 := limbs80 #[#[0xa440908081051208900,0x2c280022958a080c6020,0xec84020c1030244a1006,0x5ac0f4078b3238012122,0x8302201811608680146c,0x9001838200681810c041,0x40018f0a50481120840,0x43060325302020e5898f,0x24000040d1800e0c78a2,0x1700000008ec00000015,0xd10fc000635a2138694,0x25c00c21958db8660a8b,0x20b18660498003104000,0x34268eb155800,0x28000000000410d15c00,0x3444400dc0008c843dc4,0x10daef00068890c78,0x15542a048ca8b0000,0xa84000a5193380010d4,0x1269113e2e80000bf04d,0x6613d00ba3a000430800,0x4109dd14409610b084c1,0x488001018003c1c42da1,0x20806400000000010c38,0x3000a1a883a86e,0xe03e00043123c4080841,0x121e36402600097d49e,0x1a2226d18c8b213000,0x39000432409600000000,0x11738f5060a88c001a,0x85002400034d4000c6a0,0x18d311c23bc045],#[0xda8601d23d20e084502a,0xae2c400001c058022911,0x6d847170014811388191,0xce15b41980790741245,0x3e00030f00009,0x93cda901c0077000635c,0xe2168fb03fdab0001028,0xfd6f806c19686b164e93,0x40638ff87bb1de0e388,0xb4000182bc2ee9,0x42202fa1186324321760,0x67700003d99598df0002,0xab9e0460d0939a17c14d,0x902f852c2dd949835517,0x782d3089816d10e09f07,0x7e05b15c3ae0425ad5d0,0xa225a0e821081569390,0x1b580e00009dc0000000,0x27f15a220c0f4b6a,0x61788650000000000000,0x10002ba00018d5000495,0x260ed0e691261864bc01,0x5500043ca12b8f9c7ec0,0x80400004296e0b3704cc,0x37400087e0006,0x61d400109ec7801cd1d0,0xc716321670a6abb000,0x4b60504000000485000,0xb42b7c7500031b800004,0x9000001e00086000004,0xcaa000d3600010200574,0x574ab0000000000048fd],#[0xd40000004088c,0xb401000000186c079c36,0x30db24251d800000120,0xe4d2c019c00000087480,0x21c120000072c9cb048a,0x2400674236106804112c,0xe40f17b829d7d8006614,0x528c03c8003171294c62,0x783e34672c792428b60e,0x3785a000000354f87dd5,0x5028c001902000101f5,0x102103730b000d0944,0x1980000000000000000,0xd139a0200063e91c8000,0x602f42d517ca97c6268d,0x1d41a000000000207d23,0x2728100010dec73cc,0x112e000c59c0ec0000,0x844de0d800004cc378,0x68c85c4a4b82348c15d9,0x887a02aa38f0c1a2e40c,0x940f400081d883233754,0x4f8ee426eab01c5a5084,0x76e4074008fe94cc0b51,0x40c8a2c0d22ae5468af4,0x18cf9848002,0x4000000159a8d201b105,0x5000000361642b000606,0x11c200005480031a501,0x8b000082209480b42880,0x2900018ac05900c91550,0x9900000000008a18806],#[0x307385c0002980000]]
def g255D12 := limbs80 #[#[0xdfeffdd7725d57259552,0x12ea12ca1ae43fffefdf,0x70a8eea8aea830e030c,0x430e52ea4704430b0aeb,0x30d4305470cc704c70e,0x230aa2eaa2caa6ec22ec,0x630e610e6704630462cb,0xe2ece704e304e70e650e,0x148360941200270ce30c,0x440f0368c12b08f1f464,0x795c669d925d55e51d33,0xb26afa3a6d93a35869ff,0x871e0ddb5cd1f22bfee5,0xd1078c98588cd893c5c9,0x29125203091e6cca5851,0xe50075e00c3803941808,0x636b8048e00f7a6004,0x6f70087380399ec009cf,0xfbc004df9900140fc010,0x77740107d8021e0021ff,0xfdef4021740117cc002,0x3b5c02839f00a7ef7a01,0x7cc00503bf0083f8e012,0x28ffaf0016f7d7c00a3,0xa5f780097f7800975e0,0xe8021fef3ec01479e140,0x7774012cdd0052]]
def g255H12 := limbs80 #[#[0x30800020001c10401a6,0x56420801011540420802,0x401d124d20004054238,0xf2815802f91431450c5,0x685088a000c65d590861,0x110824d040000000564a,0xc7648e82e489c74911,0x86c07752ec6b0,0x23000061c54000976cb,0x18408000000870000018,0xd47c9f4a4053843d,0x80449c46a94500,0xb000000000000000000,0x8c0600086d89004f0001,0x507847c3709e00044014,0xa40550ab000000891c66,0xf00005a47389bc9507a9,0x47500087c859098c4842,0x5b007000ca0c0b015000,0xc0a782c00008257c5220,0xc999a106786045,0xc81000000000893,0x9685f02148f0000,0x46300000,0x3f03aca389780100004c,0x49dd21000000c80c7dd,0x8c4aac5e00014e43200,0x4b98f000462869000400,0xe00000009a0008310004,0x4840000af00094dcb203,0x6e4b100090d000438cad,0x9d44000d46000d138640],#[0x81f825034000c0dd0,0x8acc87000000c6846f,0x2db2000d0a0000004880,0x10548600018884681702,0x240e444411000c92c1d,0xa0a8000534000041c789,0x416958413c5883596780,0x72f000c3b0a109454f,0x95b1828d49872ca50190,0xcae88d5284024140794a,0x410c1b00085784e820,0x9c42a2fd120000004050,0xc7bc7102a00084,0xf000c3f000452000000,0x3c00087e8094398,0x5d851000000ca2c2700,0x2f48300042d00094a950,0x12d000000000000c7fd,0x41a036000c2b00001200,0x33c8501e00c939430000,0xd44a08bc4dc2600093a4,0x445c2900000000083,0x300000090881c]]
def g255D13 := limbs80 #[#[0x5ffacbffdcbfeb97fd52,0x37950721b003ffbaffd7,0x8022470a69218e02088a,0x230a180720b1e69648e1,0x52078869218e01489a59,0x9218e01c81e68a486380,0x26885]]
def g255H13 := limbs80 #[#[0x648019420b800023,0xc00000000188,0x9a00000011700000,0x200331d3000018dd2900,0x0,0xe000700001d50043c000,0x193cb0a9140000006848,0x2040000e440000002080,0x218000004a1538c000,0x40000000,0x16,0x3c0003d58000000000,0x444000086003278ac68,0x9100000900000000000,0x26e04968cc743e0]]
def g255D14 (j : Nat) := if j=0 then 0x6288830807ff else 0
def g255H14 := limbs80 #[#[0x2c,0x380,0xd0000000,0x0,0x130000,0x40000002740d4]]
def g255L : Nat → Packing
  | 9 => (63,5,5,1572906,86,12,1098,g255D9)
  | 10 => (269,4,5,3014746,103,14,1116,g255D10)
  | 11 => (179,3,5,1376284,85,13,1081,g255D11)
  | 12 => (35,2,5,327686,51,10,1053,g255D12)
  | 13 => (6,1,5,0,0,9,0,g255D13)
  | 14 => (1,0,5,0,0,0,0,g255D14)
  | _ => emptyPacking
def g255I : Nat → Nat → Option (Nat × Nat)
  | 10 => lookupShort 25 257 3 10 6 2 g255H10
  | 11 => lookupShort 100 547 7 13 9 2 g255H11
  | 12 => lookupShort 56 337 6 12 8 2 g255H12
  | 13 => lookupShort 12 127 3 9 6 1 g255H13
  | 14 => lookupShort 2 79 0 6 3 1 g255H14
  | _ => fun _ => none
def g255 : Forest := ⟨255,14,fun i => g255Y[i]?.getD (0,0),g255C,g255A,g255L,g255I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P9_0 : block g255 9 0 63=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B9 : block g255 9 0 63=true := g255P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_0 : block g255 10 0 11=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_11 : block g255 10 11 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_107 : block g255 10 107 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_203 : block g255 10 203 58=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_261 : block g255 10 261 8=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B10 : block g255 10 0 269=true := (@block_merge g255 10 0 107 162 (@block_merge g255 10 0 11 96 g255P10_0 g255P10_11) (@block_merge g255 10 107 96 66 g255P10_107 (@block_merge g255 10 203 58 8 g255P10_203 g255P10_261)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P11_0 : block g255 11 0 2=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P11_2 : block g255 11 2 66=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P11_68 : block g255 11 68 96=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P11_164 : block g255 11 164 13=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P11_177 : block g255 11 177 2=true := by
  apply cellsBlock (ar:=11) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B11 : block g255 11 0 179=true := (@block_merge g255 11 0 68 111 (@block_merge g255 11 0 2 66 g255P11_0 g255P11_2) (@block_merge g255 11 68 96 15 g255P11_68 (@block_merge g255 11 164 13 2 g255P11_164 g255P11_177)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P12_0 : block g255 12 0 18=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P12_18 : block g255 12 18 17=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B12 : block g255 12 0 35=true := (@block_merge g255 12 0 18 17 g255P12_0 g255P12_18)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P13_0 : block g255 13 0 6=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B13 : block g255 13 0 6=true := g255P13_0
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
  · exact (rfl : block g255 7 0 0 = true)
  · exact (rfl : block g255 8 0 0 = true)
  · exact g255B9
  · exact g255B10
  · exact g255B11
  · exact g255B12
  · exact g255B13
  · exact g255B14
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255G : graphValid g255 (boundsBefore K251) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255R : Impossible true graph 14 sevenInputs.toFinset := by
  rw [show graph = targetOf g255 by decide +kernel]
  exact root_index (g:=g255) (top:=14) (i:=0) (before_sound K251 V251) g255G g255T (by decide) (by decide +kernel)

end PEqualNP.Outside.L_meta_52458

open PEqualNP.Outside.L_meta_52458 in
theorem PEqualNP.Outside.L_meta_52458 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gates o fit _ correct
  exact replaceShort g255R gates o fit correct
