import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9822.PhasePhysical
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 1024
def zero : Sig := 0
def one : Sig := BitVec.allOnes 1024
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
def bit (i : Fin 1024) (a : Sig) : Bool := a.getLsbD i.val
theorem bit_zero (i) : bit i zero = false := by simp [bit,zero]
theorem bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
theorem bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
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
theorem get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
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
theorem extract {u target} (gs : List Gate) (w : List Sig)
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

abbrev Row := Fin 1024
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
def inputs : List Sig := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
def graph : Sig := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0ffffffffffffffffffffffffffffffffffffffffffffffffffffeaeaffffc0c0fffffffffffffffffffffffffffafff0ffffffffffffffffffffffffffeaffc0fffffffffffefcfcfffffffffffaf0f0ffeeeeeeffeeccccffeaeaeaffeac0c0
def sample (r : Row) (j : Fin 10) := bit r (inputs.getD j.val zero)
def edge (x : Fin 10 → Bool) : Bool :=
  (x 1 && x 2) || (x 3 && x 4) || (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 6) || (x 2 && x 7) || (x 3 && x 8) || (x 4 && x 9) || (x 5 && x 7) || (x 7 && x 9) || (x 6 && x 9) || (x 6 && x 8) || (x 5 && x 8)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem edge_table : ∀ r : Row, bit r graph = edge (sample r) := by decide +kernel
theorem graph_proper : proper graph := by unfold proper; decide +kernel
theorem input_list : List.ofFn (fun j : Fin 10 => inputs.getD j.val zero) = inputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = inputs.map (bit r) := by
  rw [←input_list]
  rw [List.map_ofFn]
  rfl
theorem table_eval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates inputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]
  rfl
def neighbor670 (i : Fin 10) : Nat := [4, 2, 1, 4, 3, 0, 1, 2, 3, 4].getD i.val 0
def absentRow670 (i : Fin 10) : Row := Fin.ofNat 1024 (1 <<< neighbor670 i)
def presentRow670 (i : Fin 10) : Row := Fin.ofNat 1024 ((1 <<< i.val) ||| (1 <<< neighbor670 i))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem requiredInputs :
    (∀ i : Fin 10, bit (absentRow670 i) graph ≠ bit (presentRow670 i) graph) ∧
    (∀ i j : Fin 10, i ≠ j →
      bit (absentRow670 i) (inputs.getD j.val zero) =
      bit (presentRow670 i) (inputs.getD j.val zero)) := by decide +kernel
theorem twoRoots (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : PEqualNP.MetaComplexity.circuitFun 10 C = edge) (small : C.size ≤ 17) :
    ∃ (u : Bool) (k : Nat), k ≤ (if u then 16 else 17) ∧ Live u graph k inputs.toFinset := by
  have goalEq : (execute C.gates inputs).getD C.output zero = graph := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    exact (table_eval C legal C.output r).trans ((congrFun computes (sample r)).trans (edge_table r).symm)
  have len : C.gates.length ≤ 17 := small
  have mode : ∃ u : Bool, (u=false → ∀ g ∈ C.gates, isNot g=false) ∧ C.gates.countP (fun g => !isNot g) ≤ (if u then 16 else 17) := by
    by_cases hn : ∀ g ∈ C.gates, isNot g=false
    · refine ⟨false,fun _ => hn,?_⟩
      have := List.countP_le_length (p:=fun g => !isNot g) (l:=C.gates)
      simp only [Bool.false_eq_true,ite_false]
      omega
    · refine ⟨true,by simp,?_⟩
      push Not at hn
      obtain ⟨g,hg,hx⟩ := hn
      have lt : C.gates.countP (fun g => !isNot g) < C.gates.length := by
        rcases Nat.lt_or_ge (C.gates.countP (fun g => !isNot g)) C.gates.length with h | h
        · exact h
        · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg
          simp only [Bool.not_eq_true'] at eq
          exact absurd eq hx
      simp only [ite_true]
      omega
  obtain ⟨u,mono,count⟩ := mode
  have out := get_rep (u:=u) (execute C.gates inputs) C.output
  rw [goalEq] at out
  unfold PEqualNP.Outside.L_meta_9822.PhasePhysical.Repr at out
  have pg : bit 0 graph = false := by decide +kernel
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract C.gates inputs legal mono graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : inputs.all plainWord = true := by decide +kernel
  rw [nrm_map ns] at sub
  have idx (a : Sig) (ha : a ∈ inputs) : ∃ i : Fin 10, inputs.getD i.val zero = a := by
    rw [←input_list] at ha
    exact List.mem_ofFn.mp ha
  have eq : S = inputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨i,rfl⟩ := idx a (List.mem_toFinset.mp ha)
      apply raw_required run inputs (inputs.getD i.val zero) sub (absentRow670 i) (presentRow670 i)
        (requiredInputs.1 i)
      intro v hv hn
      obtain ⟨j,rfl⟩ := idx v hv
      apply requiredInputs.2 i j
      rintro rfl
      exact hn rfl
  exact ⟨u,k,hk.trans count,eq ▸ run⟩
theorem directSplit
    (m : ∀ k, k ≤ 17 → ¬Live false graph k inputs.toFinset)
    (s : ∀ k, k ≤ 16 → ¬Live true graph k inputs.toFinset) :
    ¬ PEqualNP.MetaComplexity.HasCircuitSize 10 edge 17 := by
  rintro ⟨C,legal,small,computes⟩
  obtain ⟨mode,k,hk,run⟩ := twoRoots C legal (funext computes) small
  cases mode
  · exact m k hk run
  · exact s k hk run
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b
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
def observe (a : Sig) : Wire Row := fun r => bit r a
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

end PEqualNP.Outside.L_meta_9822.PhasePhysical
namespace SignedCorner9822

inductive Shape where
  | blank | x (p : Bool) | y (p : Bool) | box (p q : Bool)
  deriving DecidableEq
instance : Fintype Shape where
  elems := {.blank,.x false,.x true,.y false,.y true,
    .box false false,.box false true,.box true false,.box true true}
  complete s := by cases s with
    | blank => decide
    | x p => cases p <;> decide
    | y p => cases p <;> decide
    | box p q => cases p <;> cases q <;> decide
abbrev T := Fin 16
def ix (p q : Bool) : Nat := (if p then 1 else 0) + (if q then 2 else 0)
def eval (t : T) (p q : Bool) := t.val.testBit (ix p q)
def join (o p q : Bool) := if o then p || q else p && q
def op (o : Bool) (u v : T) : T := Fin.ofNat 16 (if o then u.val ||| v.val else u.val &&& v.val)
def neg (u : T) : T := Fin.ofNat 16 (15-u.val)
def fits (s : Shape) (u : T) : Bool :=
  u==0 || u==15 || match s with
    | .blank => false
    | .x p => u == (if p then 10 else 5)
    | .y q => u == (if q then 12 else 3)
    | .box p q =>
      u==10 || u==5 || u==12 || u==3 ||
      u.val == 2^ix p q || u.val == 15-2^ix p q
def left : Shape → Nat | .x _ | .box _ _ => 1 | _ => 0
def right : Shape → Nat | .y _ | .box _ _ => 1 | _ => 0
def invert : Shape → Shape
  | .x p => .x (!p)
  | .y q => .y (!q)
  | s => s
def merge (o : Bool) : Shape → Shape → Shape
  | .blank,s | s,.blank => s
  | .x p,.y q | .y q,.x p => .box (xor o p) (xor o q)
  | _,_ => .blank

theorem negPrice : ∀ a, left (invert a) = left a ∧ right (invert a) = right a := by decide
theorem negFits : ∀ s u, fits s u=true → fits (invert s) (neg u)=true := by decide +kernel
theorem negEval : ∀ u p q, eval (neg u) p q = !eval u p q := by decide +kernel
theorem opEval : ∀ o u v p q, eval (op o u v) p q = join o (eval u p q) (eval v p q) := by decide +kernel
theorem opPrice : ∀ o s t, left s+left t ≤ 1 → right s+right t ≤ 1 →
    left (merge o s t)=left s+left t ∧ right (merge o s t)=right s+right t := by decide +kernel
set_option maxHeartbeats 2500000 in
theorem opFits : ∀ o s t, left s+left t ≤ 1 → right s+right t ≤ 1 →
    ∀ u v, fits s u=true → fits t v=true → fits (merge o s t) (op o u v)=true := by decide +kernel
theorem ex : ∀ p q, eval 10 p q = p := by decide
theorem ey : ∀ p q, eval 12 p q = q := by decide
theorem ez : ∀ p q, eval 0 p q = false := by decide
theorem eo : ∀ p q, eval 15 p q = true := by decide

inductive Branch (W : Type) where
  | fst | snd | raw (w : W) | inv (f : Branch W) | gate (o : Bool) (f g : Branch W)
def counts {W} (j : Bool) : Branch W → Nat
  | .fst => if j then 0 else 1
  | .snd => if j then 1 else 0
  | .raw _ => 0
  | .inv f => counts j f
  | .gate _ f g => counts j f + counts j g
def value {W} (x : W → Bool) (p q : Bool) : Branch W → Bool
  | .fst => p
  | .snd => q
  | .raw w => x w
  | .inv f => !value x p q f
  | .gate o f g => join o (value x p q f) (value x p q g)
theorem shape {W} (f : Branch W) (one : counts false f ≤ 1) (two : counts true f ≤ 1) :
    ∃ s, left s=counts false f ∧ right s=counts true f ∧
      ∀ x : W → Bool, ∃ u, fits s u=true ∧ ∀ p q, value x p q f=eval u p q := by
  induction f with
  | fst => exact ⟨.x true,rfl,rfl,fun _ => ⟨10,rfl,fun p q => (ex p q).symm⟩⟩
  | snd => exact ⟨.y true,rfl,rfl,fun _ => ⟨12,rfl,fun p q => (ey p q).symm⟩⟩
  | raw w =>
    refine ⟨.blank,rfl,rfl,?_⟩
    intro x
    cases h : x w
    · exact ⟨0,rfl,fun p q => h.trans (ez p q).symm⟩
    · exact ⟨15,rfl,fun p q => h.trans (eo p q).symm⟩
  | inv f ih =>
    obtain ⟨s,hl,hr,hs⟩ := ih one two
    refine ⟨invert s,(negPrice s).1.trans hl,(negPrice s).2.trans hr,?_⟩
    intro x
    obtain ⟨u,hu,he⟩ := hs x
    exact ⟨neg u,negFits s u hu,fun p q => by simp only [value,he,negEval]⟩
  | gate o f g ih jh =>
    simp only [counts] at one two ⊢
    obtain ⟨s,hl,hr,hs⟩ := ih (by omega) (by omega)
    obtain ⟨t,ml,mr,ht⟩ := jh (by omega) (by omega)
    have l : left s+left t ≤ 1 := by omega
    have r : right s+right t ≤ 1 := by omega
    obtain ⟨a,b⟩ := opPrice o s t l r
    refine ⟨merge o s t, by omega, by omega, ?_⟩
    intro x
    obtain ⟨u,hu,eu⟩ := hs x
    obtain ⟨v,hv,ev⟩ := ht x
    exact ⟨op o u v,opFits o s t l r u v hu hv,fun p q => by simp only [value,eu,ev,opEval]⟩

def after (a b : Bool) (u : T) : T :=
  if a then (if b then 15 else neg u) else (if b then u else 0)
def allowedPair (u v : T) : Bool :=
  ([0,1,2,3] : List Nat).any fun i =>
    let ok := fun (z : T) => [0,15,10,5,12,3].contains z || z.val == 2^i || z.val == 15-2^i
    ok u && ok v
theorem outerTables : ∀ s u v a b c d, fits s u=true → fits s v=true →
    allowedPair (after a b u) (after c d v)=true := by decide +kernel
theorem afterEval : ∀ a b u p q, eval (after a b u) p q = (if eval u p q then b else a) := by decide +kernel
theorem conflict {W} (f : Branch W) (one : counts false f ≤ 1) (two : counts true f ≤ 1)
    (x y : W → Bool) (h g : Bool → Bool) :
    ∃ u v, allowedPair u v=true ∧
        (∀ p q, h (value x p q f)=eval u p q) ∧ (∀ p q, g (value y p q f)=eval v p q) := by
  obtain ⟨s,_,_,hs⟩ := shape f one two
  obtain ⟨u,hu,eu⟩ := hs x
  obtain ⟨v,hv,ev⟩ := hs y
  refine ⟨after (h false) (h true) u,after (g false) (g true) v,outerTables s u v _ _ _ _ hu hv,?_,?_⟩
  · intro p q
    rw [eu,afterEval]
    cases eval u p q <;> rfl
  · intro p q
    rw [ev,afterEval]
    cases eval v p q <;> rfl
end SignedCorner9822

namespace SignedSlices9822
open SignedCorner9822
variable {V : Type} [DecidableEq V]
inductive Slice (V : Type) where
  | raw (v : V) | port (n : Nat) | inv (s : Slice V) | gate (o : Bool) (s t : Slice V)
def read (x : V → Bool) (past : List Bool) : Slice V → Bool
  | .raw v => x v
  | .port n => past.getD n false
  | .inv s => !read x past s
  | .gate o s t => join o (read x past s) (read x past t)
def uses (v : V) : Slice V → Nat
  | .raw w => if w=v then 1 else 0
  | .port _ => 0
  | .inv s => uses v s
  | .gate _ s t => uses v s + uses v t
def bind (x : V → Bool) (i j : V) (p q : Bool) (v : V) : Bool :=
  if v=i then p else if v=j then q else x v
def env (x : V → Bool) (past : List Bool) : Sum V Nat → Bool
  | .inl v => x v
  | .inr n => past.getD n false
def branch (i j : V) : Slice V → Branch (Sum V Nat)
  | .raw v => if v=i then .fst else if v=j then .snd else .raw (.inl v)
  | .port n => .raw (.inr n)
  | .inv s => .inv (branch i j s)
  | .gate o s t => .gate o (branch i j s) (branch i j t)
theorem countBranch (i j : V) (ne : i≠j) (s : Slice V) :
    counts false (branch i j s)=uses i s ∧ counts true (branch i j s)=uses j s := by
  induction s with
  | raw v =>
    by_cases h : v=i
    · subst v; simp [branch,uses,counts,ne]
    · by_cases u : v=j
      · subst v; simp [branch,uses,counts,h]
      · simp [branch,uses,counts,h,u]
  | port => simp [branch,uses,counts]
  | inv s ih => exact ih
  | gate o s t a b => simp only [branch,counts,uses,a.1,a.2,b.1,b.2,and_self]
theorem readBranch (x : V → Bool) (past : List Bool) (i j : V) (p q : Bool) (s : Slice V) :
    read (bind x i j p q) past s = value (env x past) p q (branch i j s) := by
  induction s with
  | raw v =>
    by_cases h : v=i
    · simp [bind,branch,value,read,h]
    · by_cases u : v=j
      · subst v; simp [bind,branch,value,read,env,h]
      · simp [bind,branch,value,read,env,h,u]
  | port => rfl
  | inv s hs => simp only [branch,value,read,hs]
  | gate o s t a b => simp only [branch,value,read,a,b]
theorem quiet (s : Slice V) (x : V → Bool) (past : List Bool) (i j : V) (p q : Bool)
    (hi : uses i s=0) (hj : uses j s=0) :
    read (bind x i j p q) past s = read x past s := by
  induction s with
  | raw v =>
    have a : v≠i := by intro e; simp [uses,e] at hi
    have b : v≠j := by intro e; simp [uses,e] at hj
    simp [bind,read,a,b]
  | port => rfl
  | inv s hs => simp only [read, hs hi hj]
  | gate o s t a b =>
    simp only [uses] at hi hj
    have e := a (by omega) (by omega)
    have f := b (by omega) (by omega)
    simp only [read,e,f]

def run (x : V → Bool) : List (Slice V) → List Bool → List Bool
  | [],w => w
  | s::ss,w => run x ss (w++[read x w s])
theorem quietRun (ss : List (Slice V)) (x : V → Bool) (i j : V) (p q : Bool)
    (calm : ∀ s∈ss, uses i s=0 ∧ uses j s=0) (past : List Bool) :
    run (bind x i j p q) ss past = run x ss past := by
  induction ss generalizing past with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨a,b⟩ := calm s (by simp)
    simp only [run,quiet s x past i j p q a b]
    exact ih (fun t ht => calm t (List.mem_cons_of_mem _ ht)) _

def result (x : V → Bool) (pre : List (Slice V)) (f : Slice V) (post : List (Slice V)) (out : Nat) :=
  let w := run x pre []
  (run x post (w++[read x w f])).getD out false
theorem oneStage (x : V → Bool) (i j : V) (pre : List (Slice V)) (f : Slice V)
    (post : List (Slice V)) (out : Nat)
    (before : ∀ s∈pre, uses i s=0 ∧ uses j s=0) (later : ∀ s∈post, uses i s=0 ∧ uses j s=0) :
    ∃ h : Bool → Bool, ∀ p q,
      result (bind x i j p q) pre f post out =
      h (value (env x (run x pre [])) p q (branch i j f)) := by
  refine ⟨fun b => (run x post (run x pre [] ++ [b])).getD out false,?_⟩
  intro p q
  unfold result
  simp only [quietRun pre x i j p q before, quietRun post x i j p q later,readBranch]

theorem differentCorners (i j : V) (ne : i≠j) (pre post : List (Slice V))
    (f : Slice V) (out : Nat) (one : uses i f ≤ 1) (two : uses j f ≤ 1)
    (before : ∀ s∈pre, uses i s=0 ∧ uses j s=0) (later : ∀ s∈post, uses i s=0 ∧ uses j s=0)
    (x y : V → Bool) :
    ∃ u v, allowedPair u v=true ∧
       (∀ p q, result (bind x i j p q) pre f post out=eval u p q) ∧
       (∀ p q, result (bind y i j p q) pre f post out=eval v p q) := by
  obtain ⟨h,eh⟩ := oneStage x i j pre f post out before later
  obtain ⟨g,eg⟩ := oneStage y i j pre f post out before later
  have counts := countBranch i j ne f
  obtain ⟨u,v,ok,hu,hv⟩ := conflict (branch i j f) (by omega) (by omega)
    (env x (run x pre [])) (env y (run y pre [])) h g
  exact ⟨u,v,ok,fun p q => (eh p q).trans (hu p q),fun p q => (eg p q).trans (hv p q)⟩
end SignedSlices9822

namespace Tokens9822
open SignedCorner9822 SignedSlices9822
variable {V : Type} [DecidableEq V]
def mass (v : V) : List (Slice V) → Nat
  | [] => 0
  | s::ss => uses v s + mass v ss
theorem massAppend (v : V) (a b : List (Slice V)) :
    mass v (a++b) = mass v a + mass v b := by
  induction a with
  | nil => simp [mass]
  | cons s l ih => simp [mass,ih,Nat.add_assoc]
theorem zeroMass (v : V) (ss : List (Slice V)) (z : mass v ss=0) : ∀ t∈ss, uses v t=0 := by
  induction ss with
  | nil => simp
  | cons s r ih =>
    simp only [mass] at z
    intro t ht
    rcases List.mem_cons.mp ht with e|h
    · subst t; omega
    · exact ih (by omega) t h

/-- A shared value is stored once and issued as two references. Binary gates
consume two available values and return one; inversions preserve the balance. -/
inductive Build (initial : List (Slice V)) : List (Slice V) → List (Slice V) → Nat → Prop
  | start : Build initial [] initial 0
  | perm {ss a b k} : Build initial ss a k → a.Perm b → Build initial ss b k
  | neg {ss a w k} : Build initial ss (a::w) k → Build initial ss (.inv a::w) k
  | gate {ss a b w k} (o : Bool) : Build initial ss (a::b::w) k → Build initial ss (.gate o a b::w) (k+1)
  | copy {ss a w k} : Build initial ss (a::w) k →
      Build initial (ss++[a]) (.port ss.length :: .port ss.length :: w) k

theorem massPerm (v : V) {a b : List (Slice V)} (p : a.Perm b) : mass v a = mass v b := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp [mass,ih]
  | swap x y r => simp [mass,Nat.add_comm,Nat.add_left_comm]
  | trans _ _ a b => exact a.trans b

theorem conservation {init ss w : List (Slice V)} {k : Nat} (h : Build init ss w k) :
    init.length+ss.length = w.length+k ∧ ∀ v, mass v ss + mass v w = mass v init := by
  induction h with
  | start => exact ⟨by simp,fun _ => by simp [mass]⟩
  | perm _ p ih =>
    exact ⟨by rw [←p.length_eq]; exact ih.1, fun v => by rw [←massPerm v p]; exact ih.2 v⟩
  | neg _ ih =>
    refine ⟨ih.1,?_⟩
    intro v; exact ih.2 v
  | gate o _ ih =>
    refine ⟨?_,?_⟩
    · have h := ih.1
      simp only [List.length_cons] at h ⊢
      omega
    · intro v; have h := ih.2 v
      simp only [mass,uses] at h ⊢
      omega
  | copy _ ih =>
    constructor
    · have h := ih.1
      simp only [List.length_append,List.length_cons,List.length_nil] at h ⊢
      omega
    · intro v
      have h := ih.2 v
      simp only [massAppend,mass,uses] at h ⊢
      omega

def owner (v : V) : List (Slice V) → Nat
  | [] => 0
  | s::ss => if uses v s=0 then owner v ss+1 else 0
theorem ownerBound (v : V) (ss : List (Slice V)) (u : mass v ss=1) :
    owner v ss < ss.length := by
  induction ss with
  | nil => simp [mass] at u
  | cons s r ih =>
    simp only [mass] at u
    by_cases z : uses v s=0
    · have h := ih (by omega)
      simp [owner,z,h]
    · simp [owner,z]

theorem ownersMeet (i j : V) (ss : List (Slice V)) (ui : mass i ss=1) (uj : mass j ss=1)
    (eq : owner i ss=owner j ss) :
    ∃ pre f post, ss=pre++f::post ∧ uses i f=1 ∧ uses j f=1 ∧
      (∀ s∈pre, uses i s=0 ∧ uses j s=0) ∧ (∀ s∈post, uses i s=0 ∧ uses j s=0) := by
  induction ss with
  | nil => simp [mass] at ui
  | cons s r ih =>
    simp only [mass] at ui uj
    by_cases a : uses i s=0 <;> by_cases b : uses j s=0
    · have e : owner i r=owner j r := by simpa [owner,a,b] using eq
      obtain ⟨pre,f,post,m,fi,fj,first,last⟩ := ih (by omega) (by omega) e
      refine ⟨s::pre,f,post,by simp [m],fi,fj,?_,last⟩
      intro t ht
      rcases List.mem_cons.mp ht with h|h
      · subst t; exact ⟨a,b⟩
      · exact first _ h
    · simp [owner,a,b] at eq
    · simp [owner,a,b] at eq
    · refine ⟨[],s,r,rfl,by omega,by omega,by simp,?_⟩
      intro t ht
      exact ⟨zeroMass i r (by omega) t ht,zeroMass j r (by omega) t ht⟩

theorem runAppend (x : V → Bool) (a b : List (Slice V)) (past : List Bool) :
    run x (a++b) past = run x b (run x a past) := by
  induction a generalizing past with
  | nil => rfl
  | cons s r ih => exact ih _
def output (ss : List (Slice V)) (out : Nat) (x : V → Bool) :=
  (run x ss []).getD out false
def compatible (F : (V → Bool) → Bool) (i j : V) :=
  ∀ x y, ∃ u v, allowedPair u v=true ∧
      (∀ p q, F (bind x i j p q)=eval u p q) ∧
      (∀ p q, F (bind y i j p q)=eval v p q)
theorem color {init ss : List (Slice V)} {k out : Nat} {f : Slice V}
    (build : Build init ss [f] k) (once : ∀ v, mass v init=1) :
    ∃ c : V → Fin (ss++[f]).length,
      init.length+(ss++[f]).length=k+2 ∧
      ∀ i j, i≠j → c i=c j → compatible (output (ss++[f]) out) i j := by
  obtain ⟨len,m⟩ := conservation build
  have per (v : V) : mass v (ss++[f])=1 := by rw [massAppend, m v, once v]
  refine ⟨fun v => ⟨owner v (ss++[f]),ownerBound _ _ (per v)⟩,?_,?_⟩
  · simp only [List.length_append,List.length_cons,List.length_nil] at len ⊢
    omega
  · intro i j ne eq
    have same : owner i (ss++[f])=owner j (ss++[f]) := congrArg Fin.val eq
    obtain ⟨pre,s,post,e,hi,hj,hp,ht⟩ := ownersMeet i j _ (per i) (per j) same
    intro x y
    have kx := differentCorners i j ne pre post s out (by omega) (by omega) hp ht x y
    simpa only [e,output,runAppend,run,result] using kx
end Tokens9822

namespace Machine9822
open SignedCorner9822 SignedSlices9822 Tokens9822
variable {V A : Type} [DecidableEq V]
/-- A live signed binary computation, with actual function values and exchanges.
Copy and inversion are free in the binary count. -/
inductive Machine (init : List (A → Bool)) : List (A → Bool) → Nat → Prop
  | start : Machine init init 0
  | perm {w v k} : Machine init w k → w.Perm v → Machine init v k
  | copy {a w k} : Machine init (a::w) k → Machine init (a::a::w) k
  | inv {a w k} : Machine init (a::w) k → Machine init ((fun r => !a r)::w) k
  | gate {a b w k} (o : Bool) : Machine init (a::b::w) k →
      Machine init ((fun r => join o (a r) (b r))::w) (k+1)

theorem liftPerm {B C : Type} (f : B → C) {a b : List C} (p : a.Perm b) :
    ∀ w : List B, w.map f=a → ∃ z, w.Perm z ∧ z.map f=b := by
  induction p with
  | nil =>
    intro w h
    exact ⟨w,.refl _,h⟩
  | cons x _ ih =>
    intro w h
    cases w with
    | nil => simp at h
    | cons y ys =>
      obtain ⟨xy,eq⟩ := List.cons.inj h
      obtain ⟨z,hz,m⟩ := ih ys eq
      exact ⟨y::z,.cons _ hz,by simp [xy,m]⟩
  | swap x y r =>
    intro w h
    cases w with
    | nil => simp at h
    | cons b bs =>
      cases bs with
      | nil => simp at h
      | cons c cs =>
        obtain ⟨v,e⟩ := List.cons.inj h
        obtain ⟨u,m⟩ := List.cons.inj e
        exact ⟨c::b::cs,.swap _ _ _,by simp [v,u,m]⟩
  | trans _ _ f g =>
    intro w h
    obtain ⟨a,p,e⟩ := f w h
    obtain ⟨b,q,m⟩ := g a e
    exact ⟨b,p.trans q,m⟩

def Fits (m : Nat) : Slice V → Prop
  | .raw _ => True
  | .port k => k<m
  | .inv s => Fits m s
  | .gate _ s t => Fits m s ∧ Fits m t
theorem grow {m} (s : Slice V) (h : Fits m s) : Fits (m+1) s := by
  induction s with
  | raw => trivial
  | port => exact Nat.lt_succ_of_lt h
  | inv _ ih => exact ih h
  | gate _ _ _ a b => exact ⟨a h.1,b h.2⟩
theorem prefixRead (x : V → Bool) (w : List Bool) (b : Bool) (s : Slice V) (h : Fits w.length s) :
    SignedSlices9822.read x (w++[b]) s = SignedSlices9822.read x w s := by
  induction s with
  | raw => rfl
  | port k =>
    change k < w.length at h
    simp [SignedSlices9822.read,List.getD_eq_getElem?_getD,List.getElem?_append,h]
  | inv _ ih => simp only [SignedSlices9822.read,ih h]
  | gate _ _ _ a c => simp only [SignedSlices9822.read,a h.1,c h.2]
theorem runSize (x : V → Bool) (ss : List (Slice V)) (w : List Bool) :
    (run x ss w).length=w.length+ss.length := by
  induction ss generalizing w with
  | nil => simp [run]
  | cons a l ih =>
    simp only [run,ih,List.length_append,List.length_cons,List.length_nil]
    omega

def signal (r : V → A → Bool) (ss : List (Slice V)) (s : Slice V) (i : A) :=
  let x := fun v => r v i
  SignedSlices9822.read x (run x ss []) s
theorem signalAppend (r : V → A → Bool) (ss : List (Slice V)) (a s : Slice V) (fit : Fits ss.length s) :
    signal r (ss++[a]) s=signal r ss s := by
  funext i
  unfold signal
  dsimp only
  rw [runAppend]
  simp only [run]
  apply prefixRead
  simpa only [runSize,List.length_nil,Nat.zero_add] using fit
theorem newPort (r : V → A → Bool) (ss : List (Slice V)) (a : Slice V) :
    signal r (ss++[a]) (.port ss.length)=signal r ss a := by
  funext i
  let x := fun v => r v i
  let w := run x ss []
  have len : w.length=ss.length := by simp [w,runSize]
  change (run x (ss++[a]) []).getD ss.length false=SignedSlices9822.read x w a
  rw [runAppend]
  change (w++[SignedSlices9822.read x w a]).getD ss.length false=SignedSlices9822.read x w a
  rw [←len]
  simp [List.getD_eq_getElem?_getD,List.getElem?_append]
theorem compile (r : V → A → Bool) (xs : List V) {bank k} (m : Machine (xs.map r) bank k) :
    ∃ ss w, Build (xs.map Slice.raw) ss w k ∧
      (∀ s∈w, Fits ss.length s) ∧ w.map (signal r ss)=bank := by
  induction m with
  | start =>
    refine ⟨[],xs.map Slice.raw,.start,?_,?_⟩
    · intro s h
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
      trivial
    · simp [List.map_map,Function.comp_def,signal,SignedSlices9822.read]
      intro a ha
      rfl
  | perm _ p ih =>
    obtain ⟨ss,w,build,good,eq⟩ := ih
    obtain ⟨v,shuffle,hv⟩ := liftPerm _ p w eq
    exact ⟨ss,v,build.perm shuffle,fun s h => good s (shuffle.mem_iff.mpr h),hv⟩
  | inv _ ih =>
    obtain ⟨ss,w,build,good,eq⟩ := ih
    cases w with
    | nil => simp at eq
    | cons a w =>
      obtain ⟨h1,h2⟩ := List.cons.inj eq
      refine ⟨ss,.inv a::w,build.neg,?_,?_⟩
      · intro s h
        rcases List.mem_cons.mp h with e|t
        · subst s; exact good a (by simp)
        · exact good s (List.mem_cons_of_mem _ t)
      · simp only [List.map_cons,h2,List.cons.injEq,and_true]
        funext i
        exact congrArg Bool.not (congrFun h1 i)
  | gate o _ ih =>
    obtain ⟨ss,w,build,good,eq⟩ := ih
    cases w with
    | nil => simp at eq
    | cons a w =>
      cases w with
      | nil => simp at eq
      | cons b w =>
        obtain ⟨ea,e⟩ := List.cons.inj eq
        obtain ⟨eb,er⟩ := List.cons.inj e
        refine ⟨ss,.gate o a b::w,build.gate o,?_,?_⟩
        · intro s h
          rcases List.mem_cons.mp h with v|v
          · subst s; exact ⟨good a (by simp),good b (by simp)⟩
          · exact good s (by simp [v])
        · simp only [List.map_cons,er,List.cons.injEq,and_true]
          funext i
          change join o (signal r ss a i) (signal r ss b i)=_
          rw [ea,eb]
  | copy _ ih =>
    obtain ⟨ss,w,build,good,eq⟩ := ih
    cases w with
    | nil => simp at eq
    | cons a w =>
      obtain ⟨ea,er⟩ := List.cons.inj eq
      refine ⟨ss++[a],.port ss.length :: .port ss.length :: w,build.copy,?_,?_⟩
      · intro s h
        rcases List.mem_cons.mp h with e|t
        · subst s; change ss.length < (ss++[a]).length; simp
        rcases List.mem_cons.mp t with e|u
        · subst s; change ss.length < (ss++[a]).length; simp
        · simpa using grow s (good s (List.mem_cons_of_mem _ u))
      · have unchanged : w.map (signal r (ss++[a]))=w.map (signal r ss) := by
          apply List.map_congr_left
          intro s h; exact signalAppend _ _ _ _ (good s (List.mem_cons_of_mem _ h))
        simp only [List.map_cons,newPort,unchanged,ea,er]
end Machine9822

namespace PEqualNP.Outside.L_meta_9822.PhasePhysical
open Machine9822
theorem keepFirst {A : Type} {init : List (A → Bool)} {a b r p} (k : Bool)
    (m : Machine init (a::b::r) p) :
    Machine init (a::b::kept k a r) p := by
  cases k with
  | false => exact m
  | true => exact m.copy.perm (.cons _ (.swap _ _ _))
theorem keepSecond {A : Type} {init : List (A → Bool)} {a b r p} (k : Bool)
    (m : Machine init (a::b::r) p) :
    Machine init (a::b::kept k b r) p := by
  have s := keepFirst k (m.perm (List.Perm.swap _ _ _))
  exact s.perm (.swap _ _ _)
theorem pricedOp {A : Type} {init : List (A → Bool)} {u d a b r p}
    (law : allowed u d) (m : Machine init (a::b::r) p) :
    Machine init (comb d a b::r) (p+1) := by
  rcases allowed_four law with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact m.gate false
  · exact m.gate true
  · exact ((m.perm (.swap _ _ _)).inv.perm (.swap _ _ _)).gate false
  · exact m.inv.gate false
theorem closeRun {A : Type} {u goal} {k : Nat} {w : List (A → Bool)}
    (h : Run u goal k w) {init : List (A → Bool)} {p} (m : Machine init w p) :
    Machine init [goal] (p+k) := by
  induction k generalizing w p with
  | zero =>
    change [goal].Perm w at h
    exact m.perm h.symm
  | succ k ih =>
    obtain ⟨d,ka,kb,a,b,rest,law,pr,tail⟩ := h
    have y := keepFirst ka (keepSecond kb (m.perm pr.symm))
    have z := ih tail (pricedOp law y)
    simpa only [Nat.add_assoc,Nat.add_comm 1 k] using z
theorem physicalMachine (C : PEqualNP.CircuitLowerBounds.Circuit)
    (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : PEqualNP.MetaComplexity.circuitFun 10 C=edge) (small : C.size≤17) :
    ∃ (u : Bool) (k : Nat), k≤(if u then 16 else 17) ∧
      Machine (inputs.map observe) [observe graph] k := by
  obtain ⟨u,k,hk,run⟩ := twoRoots C legal correct small
  have lr := list_run run inputs (by decide +kernel) rfl
  exact ⟨u,k,hk,by simpa using closeRun lr Machine.start⟩
end PEqualNP.Outside.L_meta_9822.PhasePhysical
namespace PEqualNP.Outside.L_meta_9822.PhasePhysical
open Machine9822 SignedSlices9822 Tokens9822
abbrev J := Fin 10
def labels : List J := List.ofFn id
def source (i : J) : Row → Bool := observe (inputs.getD i.val zero)
theorem inputSignals : labels.map source = inputs.map observe := by
  calc
    labels.map source = List.ofFn (fun i : J => observe (inputs.getD i.val zero)) := by simp [labels,source,List.map_ofFn,Function.comp_def]
    _ = (List.ofFn (fun i : J => inputs.getD i.val zero)).map observe := by rw [List.map_ofFn]; rfl
    _ = inputs.map observe := by rw [input_list]
theorem physicalOwners (C : PEqualNP.CircuitLowerBounds.Circuit)
    (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : PEqualNP.MetaComplexity.circuitFun 10 C=edge) (small : C.size≤17) :
    ∃ (u : Bool) (k : Nat) (ss : List (Slice J)) (f : Slice J),
      k≤(if u then 16 else 17) ∧ Build (labels.map Slice.raw) ss [f] k ∧
      10+ss.length=1+k ∧ (∀ r : Row, signal source ss f r = edge (sample r)) := by
  obtain ⟨u,k,hk,m⟩ := physicalMachine C legal correct small
  rw [←inputSignals] at m
  obtain ⟨ss,w,bu,hw,eq⟩ := compile source labels m
  cases w with
  | nil => simp at eq
  | cons f w =>
    obtain ⟨result,tail⟩ := List.cons.inj eq
    cases w with
    | cons g w => simp at tail
    | nil =>
      have len := (conservation bu).1
      refine ⟨u,k,ss,f,hk,bu,?_,?_⟩
      · simpa [labels] using len
      · intro r
        exact (congrFun result r).trans (edge_table r)
end PEqualNP.Outside.L_meta_9822.PhasePhysical
