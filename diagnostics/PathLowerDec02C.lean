import PEqualNP.Outside.L_meta_9752
import PEqualNP.Outside.L_meta_971

namespace PEqualNP.Outside.HeawoodPathPrice
open PEqualNP.Outside.L_meta_9752.Engine

theorem run_agrees {R : Type} {u goal n ws} (run : @Run R u goal n ws) {r t : R}
    (agree : ∀ w ∈ ws, w r = w t) : goal r = goal t := by
  induction run using Run.ind with
  | stop => exact agree _ (by simp)
  | perm p _ ih => exact ih (fun w hw => agree w (p.mem_iff.mp hw))
  | @two n a b rest op hd ka kb _ ih =>
    have ha := agree a (by simp)
    have hb := agree b (by simp)
    apply ih
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · unfold comb
      split_ifs <;> simp [combine,inv,ha,hb]
    · rcases mem_kept hw with rfl | hw
      · exact ha
      · rcases mem_kept hw with rfl | hw
        · exact hb
        · exact agree _ (by simp [hw])

theorem required {R : Type} {u goal n ws} (run : @Run R u goal n ws) {w : Wire R}
    {r t : R} (different : goal r ≠ goal t) (others : ∀ a ∈ ws, a ≠ w → a r = a t) : w ∈ ws := by
  by_contra absent
  apply different
  apply run_agrees run
  intro a ha
  exact others a ha (fun e => absent (e ▸ ha))

theorem priced {R S : Type} (rows : S → R) (ws : List (Wire R)) (pinned : Finset (Wire R))
    (inside : ∀ a ∈ pinned, a ∈ ws) (fixed : ∀ a ∈ pinned, Constant (restrictRows rows a)) :
    pinned.card ≤ mass (ws.map (restrictRows rows)) := by
  classical
  induction ws generalizing pinned with
  | nil =>
    have e : pinned = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact List.not_mem_nil (inside a ha)
    simp [e,mass]
  | cons w ws ih =>
    rw [List.map_cons,mass_cons]
    by_cases hw : w ∈ pinned
    · have h := ih (pinned.erase w) (fun a ha => (List.mem_cons.mp (inside a (Finset.mem_erase.mp ha).2)).resolve_left (Finset.mem_erase.mp ha).1) (fun a ha => fixed a (Finset.mem_erase.mp ha).2)
      have hc := Finset.card_erase_add_one hw
      have hwc := fixed w hw
      simp only [cost,if_pos hwc]
      omega
    · have h := ih pinned (fun a ha => (List.mem_cons.mp (inside a ha)).resolve_left (fun e => hw (e ▸ ha))) fixed
      omega

theorem price_after_prefix {R : Type} (rows : Row → R) {goal : Wire R} {n ws}
    (run : Run true goal n ws) (target : restrictRows rows goal = observe graph)
    (free : supply true (inputs.map observe) (ws.map (restrictRows rows)))
    (pinned : Finset (Wire R)) (inside : ∀ a ∈ pinned, a ∈ ws)
    (fixed : ∀ a ∈ pinned, Constant (restrictRows rows a)) : 17 + pinned.card ≤ n := by
  have low : Lower true inputs graph 17 := by
    have g : graphGoal 2047=graph := by decide +kernel
    have i : varsX 2047=inputs := by decide +kernel
    simpa only [Face,g,i] using h4063_17
  have nc : ¬Constant (restrictRows rows goal) := by
    rw [target]
    exact observe_proper graph_proper
  have h := projected_bound rows run nc (p:=0) Reach.start free (L:=17)
    (fun q b h1 h2 => low q b h1 (by rwa [←target]))
  have fee := priced rows ws pinned inside fixed
  omega
end PEqualNP.Outside.HeawoodPathPrice
namespace PEqualNP.Outside.HeawoodPathExtract
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 16384
def zero : Sig := 0
def one : Sig := BitVec.allOnes 16384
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
def bit (i : Fin 16384) (a : Sig) : Bool := a.getLsbD i.val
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


open PEqualNP.Outside.L_meta_9752.Engine (Wire inv combine comb kept Run restrictRows restrict_run Constant)
abbrev Row := Fin 16384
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

abbrev X := Fin 14 → Bool
def ports : List (Wire X) := List.ofFn (fun j x => x j)
noncomputable def enumX : X ≃ Row :=
  let e : X ≃ Row := Fintype.equivFinOfCardEq (by norm_num [X,Fintype.card_fun])
  e.trans (Equiv.swap (e (fun _ => false)) 0)
theorem enum_zero : enumX (fun _ => false) = 0 := by simp [enumX]
theorem enum_zero_inv : enumX.symm 0 = (fun _ => false) := by
  apply enumX.injective
  simp [enum_zero]
noncomputable def encode (w : Wire X) : Sig := table (fun r => w (enumX.symm r))
noncomputable def decode (a : Sig) : Wire X := restrictRows enumX (observe a)
theorem decoded (w : Wire X) : decode (encode w)=w := by
  funext x
  simp only [decode,encode,restrictRows,observe,bit_table,Equiv.symm_apply_apply]
theorem encoded_bit (w : Wire X) (r : Row) : bit r (encode w)=w (enumX.symm r) :=
  bit_table _ _
theorem encoded_ok {w : Wire X} (h : ¬Constant w) : proper (encode w) := by
  constructor
  · intro hz
    apply h
    refine ⟨false,?_⟩
    rw [←decoded w,hz]
    exact funext fun x => bit_zero (enumX x)
  · intro hz
    apply h
    refine ⟨true,?_⟩
    rw [←decoded w,hz]
    exact funext fun x => bit_one (enumX x)


theorem decode_injective : Function.Injective decode := by
  intro a b eq
  apply bit_ext
  intro r
  obtain ⟨x,rfl⟩ := enumX.surjective r
  exact congrFun eq x

theorem physical_free (C : Circuit) (lg : PEqualNP.MetaComplexity.FanInTwo C) (goal : Wire X)
    (properG : ¬Constant goal) (base : goal (fun _ => false)=false)
    (compute : ∀ x, C.eval (List.ofFn x) = goal x) :
    ∃ k ws, k ≤ C.gates.countP (fun g => !isNot g) ∧ Run true goal k ws ∧ ws.Nodup ∧ ∀ w∈ws,w∈ports := by
  classical
  have screen (x : X) : ports.map (fun w => w x)=List.ofFn x := by rw [ports,List.map_ofFn];rfl
  have output : (execute C.gates (ports.map encode)).getD C.output zero = encode goal := by
    apply bit_ext
    intro r
    rw [←b_read,execute_bits _ _ _ (fun g hg => (lg g hg).1),encoded_bit]
    have e : (ports.map encode).map (bit r)=ports.map (fun w => w (enumX.symm r)) := by
      simp only [List.map_map]
      apply List.map_congr_left
      exact fun w _ => encoded_bit w r
    rw [e,screen]
    exact compute (enumX.symm r)
  have norm {w : Wire X} (b : w (fun _ => false)=false) : nrm true (encode w)=encode w := by
    apply nrm_id
    rw [encoded_bit,enum_zero_inv,b]
  have rep := get_rep (u:=true) (execute C.gates (ports.map encode)) C.output
  rw [output] at rep
  change (nrm true (encode goal)) ∈ _ ∨ ¬proper (nrm true (encode goal)) at rep
  rw [norm base] at rep
  obtain ⟨k,S,hk,exec,sub⟩ := extract C.gates (ports.map encode) lg (fun e => Bool.noConfusion e) (encoded_ok properG)
    (rep.resolve_right fun z => z (encoded_ok properG))
  have rr := list_run exec S.toList (Finset.nodup_toList _) (by simp)
  have lifted := restrict_run enumX rr
  change Run true (decode (encode goal)) k _ at lifted
  rw [decoded,List.map_map] at lifted
  change Run true goal k (S.toList.map decode) at lifted
  refine ⟨k,S.toList.map decode,hk,lifted,(Finset.nodup_toList _).map decode_injective,?_⟩
  intro w hw
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (sub a (Finset.mem_toList.mp ha))
  obtain ⟨raw,hraw,rfl⟩ := List.mem_map.mp hy
  have eqb : raw (fun _ => false)=false := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hraw
    rfl
  rwa [norm eqb,decoded]
end PEqualNP.Outside.HeawoodPathExtract
namespace PEqualNP.Outside.HeawoodPathGeometry
open PEqualNP.Outside.L_meta_9752.Engine
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
def full (x : Nat → Bool) : Bool := (x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11)
def projection (p i : Nat) : Nat := (((#[#[0,0,5,2,1,3,4,0,7,8,11,10,9,6],#[0,5,0,4,1,3,2,7,0,9,11,10,8,6],#[0,2,5,0,3,1,4,0,7,10,11,8,6,9],#[0,5,1,4,0,2,3,7,11,9,0,8,10,6],#[0,5,3,4,2,0,1,7,11,6,0,10,8,9],#[0,5,2,4,3,1,0,7,0,6,11,8,10,9],#[0,11,8,7,9,10,6,0,0,1,2,5,4,3],#[0,11,10,7,6,8,9,0,2,3,0,5,4,1],#[0,10,11,9,6,8,7,2,0,4,0,5,3,1],#[5,0,0,4,2,3,1,7,6,11,9,10,8,0],#[2,0,5,0,4,1,3,0,9,11,10,8,6,7],#[5,0,2,4,0,1,3,7,9,11,6,8,10,0],#[5,0,3,4,1,0,2,7,9,0,6,10,8,11],#[5,0,1,4,3,2,0,7,6,0,9,8,10,11],#[11,0,10,7,9,8,6,0,1,0,3,5,4,2],#[11,0,8,7,6,10,9,0,3,2,1,5,4,0],#[10,0,11,9,7,8,6,2,1,0,4,5,3,0],#[5,4,0,0,3,2,1,7,6,10,9,11,0,8],#[5,2,0,3,0,1,4,9,7,10,6,8,11,0],#[5,3,0,2,1,0,4,9,7,8,6,10,0,11],#[2,5,0,3,4,1,0,9,0,6,10,8,11,7],#[11,10,0,6,9,8,7,1,0,4,3,5,0,2],#[11,8,0,9,6,10,7,3,0,4,1,5,2,0],#[10,11,0,6,7,8,9,1,2,3,4,5,0,0],#[5,4,3,0,0,1,2,7,9,10,6,0,11,8],#[5,4,2,0,1,0,3,7,9,8,6,11,0,10],#[5,4,1,0,2,3,0,7,6,8,9,0,11,10],#[11,7,10,0,8,9,6,0,1,5,3,0,2,4],#[11,7,8,0,10,6,9,0,3,5,1,2,0,4],#[10,9,11,0,8,7,6,2,1,5,4,0,0,3],#[2,5,4,3,0,0,1,9,10,6,0,11,8,7],#[5,3,4,2,0,1,0,9,7,11,6,0,10,8],#[11,10,9,6,0,7,8,1,3,4,0,0,5,2],#[11,8,6,9,0,7,10,3,1,4,0,2,5,0],#[10,11,7,6,0,9,8,1,4,3,2,0,5,0],#[5,2,4,3,1,0,0,9,7,0,6,11,8,10],#[11,8,10,9,7,0,6,3,1,0,0,5,2,4],#[10,11,8,6,9,0,7,1,4,0,2,5,0,3],#[11,10,8,6,7,0,9,1,3,2,0,5,0,4],#[11,8,7,9,10,6,0,3,0,0,1,2,5,4],#[11,10,7,6,8,9,0,1,0,2,3,0,5,4],#[10,11,9,6,8,7,0,1,2,0,4,0,5,3]]) : Array (Array Nat)).getD p #[]).getD i 0
theorem path0 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 0 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 0 && x 0) || (x 0 && x 7) || (x 0 && x 11) || (x 0 && x 0) || (x 0 && x 8) || (x 0 && x 6) || (x 5 && x 7) || (x 5 && x 9) || (x 5 && x 6) || (x 2 && x 0) || (x 2 && x 10) || (x 2 && x 9) || (x 1 && x 11) || (x 1 && x 10) || (x 1 && x 6) || (x 3 && x 8) || (x 3 && x 11) || (x 3 && x 9) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path1 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 1 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 0 && x 7) || (x 0 && x 0) || (x 0 && x 11) || (x 5 && x 7) || (x 5 && x 9) || (x 5 && x 6) || (x 0 && x 0) || (x 0 && x 8) || (x 0 && x 6) || (x 4 && x 7) || (x 4 && x 10) || (x 4 && x 8) || (x 1 && x 11) || (x 1 && x 10) || (x 1 && x 6) || (x 3 && x 9) || (x 3 && x 11) || (x 3 && x 8) || (x 2 && x 0) || (x 2 && x 9) || (x 2 && x 10)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path2 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 2 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 0 && x 0) || (x 0 && x 7) || (x 0 && x 11) || (x 2 && x 0) || (x 2 && x 10) || (x 2 && x 9) || (x 5 && x 7) || (x 5 && x 6) || (x 5 && x 9) || (x 0 && x 0) || (x 0 && x 8) || (x 0 && x 6) || (x 3 && x 11) || (x 3 && x 8) || (x 3 && x 9) || (x 1 && x 10) || (x 1 && x 11) || (x 1 && x 6) || (x 4 && x 7) || (x 4 && x 10) || (x 4 && x 8)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path3 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 3 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 0 && x 7) || (x 0 && x 11) || (x 0 && x 0) || (x 5 && x 7) || (x 5 && x 9) || (x 5 && x 6) || (x 1 && x 11) || (x 1 && x 10) || (x 1 && x 6) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 0 && x 0) || (x 0 && x 8) || (x 0 && x 6) || (x 2 && x 9) || (x 2 && x 0) || (x 2 && x 10) || (x 3 && x 11) || (x 3 && x 9) || (x 3 && x 8)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path4 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 4 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 0 && x 7) || (x 0 && x 11) || (x 0 && x 0) || (x 5 && x 7) || (x 5 && x 6) || (x 5 && x 9) || (x 3 && x 11) || (x 3 && x 8) || (x 3 && x 9) || (x 4 && x 7) || (x 4 && x 10) || (x 4 && x 8) || (x 2 && x 0) || (x 2 && x 10) || (x 2 && x 9) || (x 0 && x 6) || (x 0 && x 0) || (x 0 && x 8) || (x 1 && x 11) || (x 1 && x 6) || (x 1 && x 10)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path5 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 5 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 0 && x 7) || (x 0 && x 0) || (x 0 && x 11) || (x 5 && x 7) || (x 5 && x 6) || (x 5 && x 9) || (x 2 && x 0) || (x 2 && x 10) || (x 2 && x 9) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 3 && x 11) || (x 3 && x 8) || (x 3 && x 9) || (x 1 && x 6) || (x 1 && x 11) || (x 1 && x 10) || (x 0 && x 0) || (x 0 && x 6) || (x 0 && x 8)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path6 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 6 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 0 && x 0) || (x 0 && x 0) || (x 0 && x 2) || (x 11 && x 0) || (x 11 && x 1) || (x 11 && x 3) || (x 8 && x 0) || (x 8 && x 4) || (x 8 && x 3) || (x 7 && x 0) || (x 7 && x 5) || (x 7 && x 4) || (x 9 && x 2) || (x 9 && x 5) || (x 9 && x 3) || (x 10 && x 1) || (x 10 && x 2) || (x 10 && x 4) || (x 6 && x 0) || (x 6 && x 1) || (x 6 && x 5)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path7 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 7 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 0 && x 0) || (x 0 && x 2) || (x 0 && x 0) || (x 11 && x 0) || (x 11 && x 3) || (x 11 && x 1) || (x 10 && x 2) || (x 10 && x 4) || (x 10 && x 1) || (x 7 && x 0) || (x 7 && x 5) || (x 7 && x 4) || (x 6 && x 0) || (x 6 && x 5) || (x 6 && x 1) || (x 8 && x 3) || (x 8 && x 0) || (x 8 && x 4) || (x 9 && x 2) || (x 9 && x 3) || (x 9 && x 5)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path8 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 8 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 0 && x 2) || (x 0 && x 0) || (x 0 && x 0) || (x 10 && x 2) || (x 10 && x 4) || (x 10 && x 1) || (x 11 && x 0) || (x 11 && x 3) || (x 11 && x 1) || (x 9 && x 2) || (x 9 && x 5) || (x 9 && x 3) || (x 6 && x 0) || (x 6 && x 5) || (x 6 && x 1) || (x 8 && x 4) || (x 8 && x 0) || (x 8 && x 3) || (x 7 && x 0) || (x 7 && x 4) || (x 7 && x 5)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path9 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 9 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 5 && x 7) || (x 5 && x 6) || (x 5 && x 9) || (x 0 && x 7) || (x 0 && x 11) || (x 0 && x 0) || (x 0 && x 6) || (x 0 && x 8) || (x 0 && x 0) || (x 4 && x 7) || (x 4 && x 10) || (x 4 && x 8) || (x 2 && x 9) || (x 2 && x 10) || (x 2 && x 0) || (x 3 && x 11) || (x 3 && x 9) || (x 3 && x 8) || (x 1 && x 6) || (x 1 && x 11) || (x 1 && x 10)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path10 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 10 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 2 && x 0) || (x 2 && x 9) || (x 2 && x 10) || (x 0 && x 0) || (x 0 && x 11) || (x 0 && x 7) || (x 5 && x 9) || (x 5 && x 6) || (x 5 && x 7) || (x 0 && x 0) || (x 0 && x 8) || (x 0 && x 6) || (x 4 && x 10) || (x 4 && x 8) || (x 4 && x 7) || (x 1 && x 11) || (x 1 && x 10) || (x 1 && x 6) || (x 3 && x 9) || (x 3 && x 11) || (x 3 && x 8)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path11 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 11 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 5 && x 7) || (x 5 && x 9) || (x 5 && x 6) || (x 0 && x 7) || (x 0 && x 11) || (x 0 && x 0) || (x 2 && x 9) || (x 2 && x 10) || (x 2 && x 0) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 0 && x 6) || (x 0 && x 8) || (x 0 && x 0) || (x 1 && x 11) || (x 1 && x 6) || (x 1 && x 10) || (x 3 && x 9) || (x 3 && x 11) || (x 3 && x 8)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path12 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 12 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 5 && x 7) || (x 5 && x 9) || (x 5 && x 6) || (x 0 && x 7) || (x 0 && x 0) || (x 0 && x 11) || (x 3 && x 9) || (x 3 && x 8) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 10) || (x 4 && x 8) || (x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 0 && x 0) || (x 0 && x 6) || (x 0 && x 8) || (x 2 && x 9) || (x 2 && x 0) || (x 2 && x 10)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path13 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 13 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 5 && x 7) || (x 5 && x 6) || (x 5 && x 9) || (x 0 && x 7) || (x 0 && x 0) || (x 0 && x 11) || (x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 3 && x 9) || (x 3 && x 8) || (x 3 && x 11) || (x 2 && x 0) || (x 2 && x 9) || (x 2 && x 10) || (x 0 && x 6) || (x 0 && x 0) || (x 0 && x 8)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path14 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 14 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 11 && x 0) || (x 11 && x 1) || (x 11 && x 3) || (x 0 && x 0) || (x 0 && x 0) || (x 0 && x 2) || (x 10 && x 1) || (x 10 && x 4) || (x 10 && x 2) || (x 7 && x 0) || (x 7 && x 5) || (x 7 && x 4) || (x 9 && x 3) || (x 9 && x 5) || (x 9 && x 2) || (x 8 && x 0) || (x 8 && x 3) || (x 8 && x 4) || (x 6 && x 1) || (x 6 && x 0) || (x 6 && x 5)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path15 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 15 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 11 && x 0) || (x 11 && x 3) || (x 11 && x 1) || (x 0 && x 0) || (x 0 && x 2) || (x 0 && x 0) || (x 8 && x 3) || (x 8 && x 4) || (x 8 && x 0) || (x 7 && x 0) || (x 7 && x 5) || (x 7 && x 4) || (x 6 && x 1) || (x 6 && x 5) || (x 6 && x 0) || (x 10 && x 2) || (x 10 && x 1) || (x 10 && x 4) || (x 9 && x 3) || (x 9 && x 2) || (x 9 && x 5)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path16 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 16 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 10 && x 2) || (x 10 && x 1) || (x 10 && x 4) || (x 0 && x 2) || (x 0 && x 0) || (x 0 && x 0) || (x 11 && x 1) || (x 11 && x 3) || (x 11 && x 0) || (x 9 && x 2) || (x 9 && x 5) || (x 9 && x 3) || (x 7 && x 4) || (x 7 && x 5) || (x 7 && x 0) || (x 8 && x 0) || (x 8 && x 4) || (x 8 && x 3) || (x 6 && x 1) || (x 6 && x 0) || (x 6 && x 5)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path17 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 17 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 5 && x 7) || (x 5 && x 6) || (x 5 && x 9) || (x 4 && x 7) || (x 4 && x 10) || (x 4 && x 8) || (x 0 && x 6) || (x 0 && x 0) || (x 0 && x 8) || (x 0 && x 7) || (x 0 && x 11) || (x 0 && x 0) || (x 3 && x 9) || (x 3 && x 11) || (x 3 && x 8) || (x 2 && x 10) || (x 2 && x 9) || (x 2 && x 0) || (x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path18 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 18 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 5 && x 9) || (x 5 && x 7) || (x 5 && x 6) || (x 2 && x 9) || (x 2 && x 10) || (x 2 && x 0) || (x 0 && x 7) || (x 0 && x 11) || (x 0 && x 0) || (x 3 && x 9) || (x 3 && x 8) || (x 3 && x 11) || (x 0 && x 6) || (x 0 && x 8) || (x 0 && x 0) || (x 1 && x 10) || (x 1 && x 6) || (x 1 && x 11) || (x 4 && x 7) || (x 4 && x 10) || (x 4 && x 8)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path19 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 19 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 5 && x 9) || (x 5 && x 7) || (x 5 && x 6) || (x 3 && x 9) || (x 3 && x 8) || (x 3 && x 11) || (x 0 && x 7) || (x 0 && x 0) || (x 0 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 2 && x 0) || (x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 0 && x 8) || (x 0 && x 6) || (x 0 && x 0) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path20 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 20 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 2 && x 9) || (x 2 && x 0) || (x 2 && x 10) || (x 5 && x 9) || (x 5 && x 6) || (x 5 && x 7) || (x 0 && x 0) || (x 0 && x 11) || (x 0 && x 7) || (x 3 && x 9) || (x 3 && x 8) || (x 3 && x 11) || (x 4 && x 10) || (x 4 && x 8) || (x 4 && x 7) || (x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 0 && x 0) || (x 0 && x 6) || (x 0 && x 8)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path21 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 21 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 11 && x 1) || (x 11 && x 0) || (x 11 && x 3) || (x 10 && x 1) || (x 10 && x 4) || (x 10 && x 2) || (x 0 && x 0) || (x 0 && x 0) || (x 0 && x 2) || (x 6 && x 1) || (x 6 && x 5) || (x 6 && x 0) || (x 9 && x 3) || (x 9 && x 5) || (x 9 && x 2) || (x 8 && x 4) || (x 8 && x 3) || (x 8 && x 0) || (x 7 && x 0) || (x 7 && x 4) || (x 7 && x 5)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path22 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 22 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 11 && x 3) || (x 11 && x 0) || (x 11 && x 1) || (x 8 && x 3) || (x 8 && x 4) || (x 8 && x 0) || (x 0 && x 0) || (x 0 && x 2) || (x 0 && x 0) || (x 9 && x 3) || (x 9 && x 5) || (x 9 && x 2) || (x 6 && x 1) || (x 6 && x 5) || (x 6 && x 0) || (x 10 && x 4) || (x 10 && x 1) || (x 10 && x 2) || (x 7 && x 0) || (x 7 && x 4) || (x 7 && x 5)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path23 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 23 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 10 && x 1) || (x 10 && x 2) || (x 10 && x 4) || (x 11 && x 1) || (x 11 && x 3) || (x 11 && x 0) || (x 0 && x 2) || (x 0 && x 0) || (x 0 && x 0) || (x 6 && x 1) || (x 6 && x 5) || (x 6 && x 0) || (x 7 && x 4) || (x 7 && x 5) || (x 7 && x 0) || (x 8 && x 3) || (x 8 && x 4) || (x 8 && x 0) || (x 9 && x 2) || (x 9 && x 3) || (x 9 && x 5)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path24 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 24 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 5 && x 7) || (x 5 && x 9) || (x 5 && x 6) || (x 4 && x 7) || (x 4 && x 10) || (x 4 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 3 && x 8) || (x 0 && x 7) || (x 0 && x 0) || (x 0 && x 11) || (x 0 && x 6) || (x 0 && x 0) || (x 0 && x 8) || (x 1 && x 10) || (x 1 && x 6) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 2 && x 0)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path25 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 25 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 5 && x 7) || (x 5 && x 9) || (x 5 && x 6) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 2 && x 9) || (x 2 && x 0) || (x 2 && x 10) || (x 0 && x 7) || (x 0 && x 11) || (x 0 && x 0) || (x 1 && x 6) || (x 1 && x 11) || (x 1 && x 10) || (x 0 && x 8) || (x 0 && x 6) || (x 0 && x 0) || (x 3 && x 9) || (x 3 && x 8) || (x 3 && x 11)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path26 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 26 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 5 && x 7) || (x 5 && x 6) || (x 5 && x 9) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 1 && x 6) || (x 1 && x 11) || (x 1 && x 10) || (x 0 && x 7) || (x 0 && x 0) || (x 0 && x 11) || (x 2 && x 9) || (x 2 && x 0) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 0 && x 6) || (x 0 && x 8) || (x 0 && x 0)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path27 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 27 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 11 && x 0) || (x 11 && x 1) || (x 11 && x 3) || (x 7 && x 0) || (x 7 && x 5) || (x 7 && x 4) || (x 10 && x 1) || (x 10 && x 2) || (x 10 && x 4) || (x 0 && x 0) || (x 0 && x 0) || (x 0 && x 2) || (x 8 && x 3) || (x 8 && x 0) || (x 8 && x 4) || (x 9 && x 5) || (x 9 && x 3) || (x 9 && x 2) || (x 6 && x 1) || (x 6 && x 5) || (x 6 && x 0)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path28 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 28 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 11 && x 0) || (x 11 && x 3) || (x 11 && x 1) || (x 7 && x 0) || (x 7 && x 5) || (x 7 && x 4) || (x 8 && x 3) || (x 8 && x 0) || (x 8 && x 4) || (x 0 && x 0) || (x 0 && x 2) || (x 0 && x 0) || (x 10 && x 1) || (x 10 && x 2) || (x 10 && x 4) || (x 6 && x 5) || (x 6 && x 1) || (x 6 && x 0) || (x 9 && x 3) || (x 9 && x 5) || (x 9 && x 2)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path29 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 29 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 10 && x 2) || (x 10 && x 1) || (x 10 && x 4) || (x 9 && x 2) || (x 9 && x 5) || (x 9 && x 3) || (x 11 && x 1) || (x 11 && x 0) || (x 11 && x 3) || (x 0 && x 2) || (x 0 && x 0) || (x 0 && x 0) || (x 8 && x 4) || (x 8 && x 0) || (x 8 && x 3) || (x 7 && x 5) || (x 7 && x 4) || (x 7 && x 0) || (x 6 && x 1) || (x 6 && x 5) || (x 6 && x 0)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path30 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 30 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 2 && x 9) || (x 2 && x 10) || (x 2 && x 0) || (x 5 && x 9) || (x 5 && x 6) || (x 5 && x 7) || (x 4 && x 10) || (x 4 && x 8) || (x 4 && x 7) || (x 3 && x 9) || (x 3 && x 11) || (x 3 && x 8) || (x 0 && x 0) || (x 0 && x 11) || (x 0 && x 7) || (x 0 && x 6) || (x 0 && x 0) || (x 0 && x 8) || (x 1 && x 10) || (x 1 && x 6) || (x 1 && x 11)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path31 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 31 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 5 && x 9) || (x 5 && x 7) || (x 5 && x 6) || (x 3 && x 9) || (x 3 && x 11) || (x 3 && x 8) || (x 4 && x 7) || (x 4 && x 10) || (x 4 && x 8) || (x 2 && x 9) || (x 2 && x 0) || (x 2 && x 10) || (x 0 && x 6) || (x 0 && x 0) || (x 0 && x 8) || (x 1 && x 11) || (x 1 && x 6) || (x 1 && x 10) || (x 0 && x 7) || (x 0 && x 11) || (x 0 && x 0)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path32 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 32 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 11 && x 1) || (x 11 && x 3) || (x 11 && x 0) || (x 10 && x 1) || (x 10 && x 4) || (x 10 && x 2) || (x 9 && x 3) || (x 9 && x 5) || (x 9 && x 2) || (x 6 && x 1) || (x 6 && x 0) || (x 6 && x 5) || (x 0 && x 0) || (x 0 && x 0) || (x 0 && x 2) || (x 7 && x 4) || (x 7 && x 0) || (x 7 && x 5) || (x 8 && x 3) || (x 8 && x 4) || (x 8 && x 0)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path33 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 33 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 11 && x 3) || (x 11 && x 1) || (x 11 && x 0) || (x 8 && x 3) || (x 8 && x 4) || (x 8 && x 0) || (x 6 && x 1) || (x 6 && x 5) || (x 6 && x 0) || (x 9 && x 3) || (x 9 && x 2) || (x 9 && x 5) || (x 0 && x 0) || (x 0 && x 2) || (x 0 && x 0) || (x 7 && x 4) || (x 7 && x 0) || (x 7 && x 5) || (x 10 && x 1) || (x 10 && x 4) || (x 10 && x 2)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path34 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 34 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 10 && x 1) || (x 10 && x 4) || (x 10 && x 2) || (x 11 && x 1) || (x 11 && x 3) || (x 11 && x 0) || (x 7 && x 4) || (x 7 && x 5) || (x 7 && x 0) || (x 6 && x 1) || (x 6 && x 0) || (x 6 && x 5) || (x 0 && x 2) || (x 0 && x 0) || (x 0 && x 0) || (x 9 && x 3) || (x 9 && x 2) || (x 9 && x 5) || (x 8 && x 4) || (x 8 && x 3) || (x 8 && x 0)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path35 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 35 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 5 && x 9) || (x 5 && x 7) || (x 5 && x 6) || (x 2 && x 9) || (x 2 && x 0) || (x 2 && x 10) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 3 && x 9) || (x 3 && x 11) || (x 3 && x 8) || (x 1 && x 6) || (x 1 && x 11) || (x 1 && x 10) || (x 0 && x 0) || (x 0 && x 6) || (x 0 && x 8) || (x 0 && x 7) || (x 0 && x 0) || (x 0 && x 11)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path36 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 36 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 11 && x 3) || (x 11 && x 1) || (x 11 && x 0) || (x 8 && x 3) || (x 8 && x 0) || (x 8 && x 4) || (x 10 && x 1) || (x 10 && x 2) || (x 10 && x 4) || (x 9 && x 3) || (x 9 && x 5) || (x 9 && x 2) || (x 7 && x 0) || (x 7 && x 5) || (x 7 && x 4) || (x 0 && x 0) || (x 0 && x 0) || (x 0 && x 2) || (x 6 && x 1) || (x 6 && x 0) || (x 6 && x 5)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path37 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 37 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 10 && x 1) || (x 10 && x 4) || (x 10 && x 2) || (x 11 && x 1) || (x 11 && x 0) || (x 11 && x 3) || (x 8 && x 4) || (x 8 && x 0) || (x 8 && x 3) || (x 6 && x 1) || (x 6 && x 5) || (x 6 && x 0) || (x 9 && x 2) || (x 9 && x 5) || (x 9 && x 3) || (x 0 && x 0) || (x 0 && x 2) || (x 0 && x 0) || (x 7 && x 4) || (x 7 && x 0) || (x 7 && x 5)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path38 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 38 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 11 && x 1) || (x 11 && x 3) || (x 11 && x 0) || (x 10 && x 1) || (x 10 && x 2) || (x 10 && x 4) || (x 8 && x 3) || (x 8 && x 0) || (x 8 && x 4) || (x 6 && x 1) || (x 6 && x 5) || (x 6 && x 0) || (x 7 && x 0) || (x 7 && x 5) || (x 7 && x 4) || (x 0 && x 2) || (x 0 && x 0) || (x 0 && x 0) || (x 9 && x 3) || (x 9 && x 2) || (x 9 && x 5)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path39 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 39 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 11 && x 3) || (x 11 && x 0) || (x 11 && x 1) || (x 8 && x 3) || (x 8 && x 0) || (x 8 && x 4) || (x 7 && x 0) || (x 7 && x 5) || (x 7 && x 4) || (x 9 && x 3) || (x 9 && x 2) || (x 9 && x 5) || (x 10 && x 1) || (x 10 && x 2) || (x 10 && x 4) || (x 6 && x 0) || (x 6 && x 1) || (x 6 && x 5) || (x 0 && x 0) || (x 0 && x 0) || (x 0 && x 2)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path40 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 40 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 11 && x 1) || (x 11 && x 0) || (x 11 && x 3) || (x 10 && x 1) || (x 10 && x 2) || (x 10 && x 4) || (x 7 && x 0) || (x 7 && x 5) || (x 7 && x 4) || (x 6 && x 1) || (x 6 && x 0) || (x 6 && x 5) || (x 8 && x 3) || (x 8 && x 0) || (x 8 && x 4) || (x 9 && x 2) || (x 9 && x 3) || (x 9 && x 5) || (x 0 && x 0) || (x 0 && x 2) || (x 0 && x 0)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem path41 (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection 41 i)) = edge (fun j => x (j.val+1)) := by
  change ((x 10 && x 1) || (x 10 && x 2) || (x 10 && x 4) || (x 11 && x 1) || (x 11 && x 0) || (x 11 && x 3) || (x 9 && x 2) || (x 9 && x 5) || (x 9 && x 3) || (x 6 && x 1) || (x 6 && x 0) || (x 6 && x 5) || (x 8 && x 4) || (x 8 && x 0) || (x 8 && x 3) || (x 7 && x 0) || (x 7 && x 4) || (x 7 && x 5) || (x 0 && x 2) || (x 0 && x 0) || (x 0 && x 0)) = ((x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9))
  rw [z]
  simp only [Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or] <;> ac_rfl
theorem all_paths (p : Fin 42) (x : Nat → Bool) (z : x 0 = false) : full (fun i => x (projection p.val i)) = edge (fun j => x (j.val+1)) := by
  fin_cases p
  · exact path0 x z
  · exact path1 x z
  · exact path2 x z
  · exact path3 x z
  · exact path4 x z
  · exact path5 x z
  · exact path6 x z
  · exact path7 x z
  · exact path8 x z
  · exact path9 x z
  · exact path10 x z
  · exact path11 x z
  · exact path12 x z
  · exact path13 x z
  · exact path14 x z
  · exact path15 x z
  · exact path16 x z
  · exact path17 x z
  · exact path18 x z
  · exact path19 x z
  · exact path20 x z
  · exact path21 x z
  · exact path22 x z
  · exact path23 x z
  · exact path24 x z
  · exact path25 x z
  · exact path26 x z
  · exact path27 x z
  · exact path28 x z
  · exact path29 x z
  · exact path30 x z
  · exact path31 x z
  · exact path32 x z
  · exact path33 x z
  · exact path34 x z
  · exact path35 x z
  · exact path36 x z
  · exact path37 x z
  · exact path38 x z
  · exact path39 x z
  · exact path40 x z
  · exact path41 x z
def symmetry (k i : Nat) : Nat := (((#[#[0,1,2,3,4,5,6,7,8,9,10,11,12,13],#[0,1,5,3,6,2,4,7,10,13,8,11,12,9],#[0,2,1,6,4,5,3,8,7,12,10,11,9,13],#[0,2,3,6,5,4,1,8,7,13,10,9,11,12],#[0,2,4,6,1,3,5,8,10,12,7,9,11,13],#[0,2,5,6,3,1,4,8,10,13,7,11,9,12],#[0,3,2,1,5,4,6,7,8,11,10,9,13,12],#[1,0,2,3,6,5,4,7,13,10,9,11,12,8],#[1,0,5,3,4,2,6,7,9,8,13,11,12,10],#[1,2,0,4,6,5,3,13,7,12,9,11,10,8],#[1,2,3,4,5,6,0,13,7,8,9,10,11,12],#[1,2,5,4,3,0,6,13,9,8,7,11,10,12],#[1,2,6,4,0,3,5,13,9,12,7,10,11,8],#[1,3,2,0,5,6,4,7,13,11,9,10,8,12],#[1,3,5,0,2,4,6,7,9,11,13,8,10,12],#[1,5,0,6,4,2,3,9,7,12,13,11,8,10],#[1,5,2,6,3,0,4,9,13,10,7,11,8,12],#[1,5,3,6,2,4,0,9,7,10,13,8,11,12],#[1,5,4,6,0,3,2,9,13,12,7,8,11,10],#[2,0,1,6,3,5,4,8,13,10,12,11,9,7],#[2,0,3,6,1,4,5,8,12,10,13,9,11,7],#[2,0,4,6,5,3,1,8,13,7,12,9,11,10],#[2,0,5,6,4,1,3,8,12,7,13,11,9,10],#[2,1,0,4,3,5,6,13,8,9,12,11,10,7],#[2,1,3,4,0,6,5,13,12,9,8,10,11,7],#[2,1,5,4,6,0,3,13,12,7,8,11,10,9],#[2,1,6,4,5,3,0,13,8,7,12,10,11,9],#[2,3,0,5,1,4,6,12,8,11,13,9,10,7],#[2,3,1,5,0,6,4,12,13,11,8,10,9,7],#[2,3,4,5,6,0,1,12,13,7,8,9,10,11],#[2,3,6,5,4,1,0,12,8,7,13,10,9,11],#[2,4,0,1,5,3,6,13,8,11,12,9,7,10],#[2,4,3,1,6,0,5,13,12,10,8,9,7,11],#[2,4,5,1,0,6,3,13,12,11,8,7,9,10],#[2,4,6,1,3,5,0,13,8,10,12,7,9,11],#[2,5,0,3,4,1,6,12,8,9,13,11,7,10],#[2,5,1,3,6,0,4,12,13,10,8,11,7,9],#[2,5,4,3,0,6,1,12,13,9,8,7,11,10],#[2,5,6,3,1,4,0,12,8,10,13,7,11,9],#[2,6,1,0,5,3,4,8,13,11,12,10,7,9],#[2,6,3,0,4,1,5,8,12,9,13,10,7,11],#[2,6,4,0,3,5,1,8,13,9,12,7,10,11],#[2,6,5,0,1,4,3,8,12,11,13,7,10,9],#[3,0,2,1,6,4,5,7,12,10,11,9,13,8],#[3,1,2,0,4,6,5,7,12,9,11,10,8,13],#[3,2,0,5,6,4,1,12,7,13,11,9,10,8],#[3,2,1,5,4,6,0,12,7,8,11,10,9,13],#[3,2,4,5,1,0,6,12,11,8,7,9,10,13],#[3,2,6,5,0,1,4,12,11,13,7,10,9,8],#[7,8,9,10,11,12,13,0,1,2,3,4,5,6],#[7,8,11,10,9,13,12,0,3,2,1,5,4,6],#[7,8,12,10,13,9,11,0,3,6,1,4,5,2],#[7,8,13,10,12,11,9,0,1,6,3,5,4,2],#[7,9,8,13,11,12,10,1,0,5,3,4,2,6],#[7,9,11,13,8,10,12,1,3,5,0,2,4,6],#[7,11,8,12,9,13,10,3,0,4,1,5,2,6],#[7,11,9,12,8,10,13,3,1,4,0,2,5,6],#[7,11,10,12,13,9,8,3,0,6,1,2,5,4],#[7,11,13,12,10,8,9,3,1,6,0,5,2,4],#[7,13,8,9,12,11,10,1,0,4,3,5,6,2],#[7,13,11,9,10,8,12,1,3,2,0,5,6,4],#[8,7,9,10,13,12,11,0,6,3,2,4,5,1],#[8,7,11,10,12,13,9,0,6,1,2,5,4,3],#[8,9,7,11,13,12,10,6,0,5,2,4,3,1],#[8,9,10,11,12,13,7,6,0,1,2,3,4,5],#[8,9,12,11,10,7,13,6,2,1,0,4,3,5],#[8,9,13,11,7,10,12,6,2,5,0,3,4,1],#[8,10,9,7,12,13,11,0,6,4,2,3,1,5],#[8,10,11,7,13,12,9,0,6,5,2,1,3,4],#[8,11,7,9,12,13,10,6,0,4,2,5,1,3],#[8,11,10,9,13,12,7,6,0,3,2,1,5,4],#[8,11,12,9,7,10,13,6,2,4,0,1,5,3],#[8,11,13,9,10,7,12,6,2,3,0,5,1,4],#[9,7,8,13,10,12,11,1,6,3,5,4,2,0],#[9,7,11,13,12,10,8,1,6,0,5,2,4,3],#[9,8,7,11,10,12,13,6,1,2,5,4,3,0],#[9,8,10,11,7,13,12,6,5,2,1,3,4,0],#[9,8,12,11,13,7,10,6,5,0,1,4,3,2],#[9,8,13,11,12,10,7,6,1,0,5,3,4,2],#[9,11,7,8,12,10,13,6,1,4,5,2,0,3],#[9,11,10,8,13,7,12,6,5,3,1,2,0,4],#[9,11,12,8,7,13,10,6,5,4,1,0,2,3],#[9,11,13,8,10,12,7,6,1,3,5,0,2,4],#[9,13,8,7,12,10,11,1,6,4,5,3,0,2],#[9,13,11,7,10,12,8,1,6,2,5,0,3,4],#[11,7,8,12,10,13,9,3,6,1,4,5,2,0],#[11,7,9,12,13,10,8,3,6,0,4,2,5,1],#[11,7,10,12,8,9,13,3,4,1,6,2,5,0],#[11,7,13,12,9,8,10,3,4,0,6,5,2,1],#[11,8,7,9,10,13,12,6,3,2,4,5,1,0],#[11,8,10,9,7,12,13,6,4,2,3,1,5,0],#[11,8,12,9,13,10,7,6,3,0,4,1,5,2],#[11,8,13,9,12,7,10,6,4,0,3,5,1,2],#[11,9,7,8,13,10,12,6,3,5,4,2,0,1],#[11,9,10,8,12,7,13,6,4,1,3,2,0,5],#[11,9,12,8,10,13,7,6,3,1,4,0,2,5],#[11,9,13,8,7,12,10,6,4,5,3,0,2,1],#[11,12,8,7,13,10,9,3,6,5,4,1,0,2],#[11,12,9,7,10,13,8,3,6,2,4,0,1,5],#[11,12,10,7,9,8,13,3,4,2,6,1,0,5],#[11,12,13,7,8,9,10,3,4,5,6,0,1,2]]) : Array (Array Nat)).getD k #[]).getD i 0
def representative (a b : Nat) : Nat := (((#[#[0,0,2,6,4,5,3,0,2,0,4,3,2,1],#[7,0,19,43,20,22,21,7,8,21,7,20,19,19],#[9,23,0,31,27,35,45,15,9,23,9,27,31,23],#[13,44,39,0,42,40,41,13,14,40,13,41,39,39],#[12,24,28,33,0,48,37,18,12,24,12,33,28,24],#[11,25,36,32,47,0,29,16,11,25,11,29,32,25],#[10,26,46,34,38,30,0,17,10,26,10,34,30,26],#[49,61,49,67,50,51,52,0,49,62,50,68,67,61],#[53,53,63,59,55,57,64,53,0,64,55,70,69,63],#[74,74,86,91,88,77,78,74,78,0,77,91,92,86],#[54,54,56,60,66,65,58,54,56,65,0,71,72,66],#[81,95,98,84,81,100,82,84,82,95,81,0,98,96],#[79,93,79,83,99,80,97,83,79,94,80,97,0,93],#[73,73,75,89,76,87,85,73,75,85,76,90,89,0]]) : Array (Array Nat)).getD a #[]).getD b 0
end PEqualNP.Outside.HeawoodPathGeometry
namespace PEqualNP.Outside.HeawoodPathMenus
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
def full (x : Nat → Bool) : Bool := (x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11)
def projection (p i : Nat) : Nat := (((#[#[0,0,5,2,1,3,4,0,7,8,11,10,9,6],#[0,5,0,4,1,3,2,7,0,9,11,10,8,6],#[0,2,5,0,3,1,4,0,7,10,11,8,6,9],#[0,5,1,4,0,2,3,7,11,9,0,8,10,6],#[0,5,3,4,2,0,1,7,11,6,0,10,8,9],#[0,5,2,4,3,1,0,7,0,6,11,8,10,9],#[0,11,8,7,9,10,6,0,0,1,2,5,4,3],#[0,11,10,7,6,8,9,0,2,3,0,5,4,1],#[0,10,11,9,6,8,7,2,0,4,0,5,3,1],#[5,0,0,4,2,3,1,7,6,11,9,10,8,0],#[2,0,5,0,4,1,3,0,9,11,10,8,6,7],#[5,0,2,4,0,1,3,7,9,11,6,8,10,0],#[5,0,3,4,1,0,2,7,9,0,6,10,8,11],#[5,0,1,4,3,2,0,7,6,0,9,8,10,11],#[11,0,10,7,9,8,6,0,1,0,3,5,4,2],#[11,0,8,7,6,10,9,0,3,2,1,5,4,0],#[10,0,11,9,7,8,6,2,1,0,4,5,3,0],#[5,4,0,0,3,2,1,7,6,10,9,11,0,8],#[5,2,0,3,0,1,4,9,7,10,6,8,11,0],#[5,3,0,2,1,0,4,9,7,8,6,10,0,11],#[2,5,0,3,4,1,0,9,0,6,10,8,11,7],#[11,10,0,6,9,8,7,1,0,4,3,5,0,2],#[11,8,0,9,6,10,7,3,0,4,1,5,2,0],#[10,11,0,6,7,8,9,1,2,3,4,5,0,0],#[5,4,3,0,0,1,2,7,9,10,6,0,11,8],#[5,4,2,0,1,0,3,7,9,8,6,11,0,10],#[5,4,1,0,2,3,0,7,6,8,9,0,11,10],#[11,7,10,0,8,9,6,0,1,5,3,0,2,4],#[11,7,8,0,10,6,9,0,3,5,1,2,0,4],#[10,9,11,0,8,7,6,2,1,5,4,0,0,3],#[2,5,4,3,0,0,1,9,10,6,0,11,8,7],#[5,3,4,2,0,1,0,9,7,11,6,0,10,8],#[11,10,9,6,0,7,8,1,3,4,0,0,5,2],#[11,8,6,9,0,7,10,3,1,4,0,2,5,0],#[10,11,7,6,0,9,8,1,4,3,2,0,5,0],#[5,2,4,3,1,0,0,9,7,0,6,11,8,10],#[11,8,10,9,7,0,6,3,1,0,0,5,2,4],#[10,11,8,6,9,0,7,1,4,0,2,5,0,3],#[11,10,8,6,7,0,9,1,3,2,0,5,0,4],#[11,8,7,9,10,6,0,3,0,0,1,2,5,4],#[11,10,7,6,8,9,0,1,0,2,3,0,5,4],#[10,11,9,6,8,7,0,1,2,0,4,0,5,3]]) : Array (Array Nat)).getD p #[]).getD i 0
def op (d : Nat) (a b : Bool) : Bool := if d = 0 then a && b else if d = 1 then a || b else if d = 2 then a && !b else !a && b
-- Symbol 0 represents false; 1 through 11 represent surviving coordinates; 15 represents a nontrivial operation.
def simple (d a b : Nat) : Nat :=
  if a = b then (if d < 2 then a else 0) else
  if a = 0 then (if d = 1 ∨ (d ≠ 0 ∧ d ≠ 2) then b else 0) else
  if b = 0 then (if d = 1 ∨ d = 2 then a else 0) else 15

theorem simple_sound (d a b : Nat) (x : Nat → Bool) (z : x 0 = false) (known : simple d a b ≠ 15) :
    op d (x a) (x b) = x (simple d a b) := by
  by_cases ab : a=b
  · subst b
    by_cases lt : d<2
    · have e : d=0 ∨ d=1 := by omega
      rcases e with rfl|rfl <;> simp [op,simple]
    · have n0 : d≠0 := by omega
      have n1 : d≠1 := by omega
      have ec : simple d a a=0 := by simp only [simple,if_neg lt,if_true] <;> rfl
      rw [ec,z]
      by_cases n2 : d=2 <;> cases hv : x a <;> simp [op,n0,n1,n2,hv]
  · by_cases ha : a=0
    · subst a
      by_cases h0 : d=0 <;> by_cases h1 : d=1 <;> by_cases h2 : d=2 <;> simp_all [op,simple]
    · by_cases hb : b=0
      · subst b
        by_cases h0 : d=0 <;> by_cases h1 : d=1 <;> by_cases h2 : d=2 <;> simp_all [op,simple]
      · exact False.elim (known (by simp [simple,ab,ha,hb]))

end PEqualNP.Outside.HeawoodPathMenus
namespace PEqualNP.Outside.HeawoodPathPrice
open PEqualNP.Outside.L_meta_9752.Engine
abbrev Env := Nat → Bool
def input (i : Nat) : Wire Env := fun x => x i
theorem input_inj : Function.Injective input := by
  intro a b eq
  have val := congrFun eq (fun j => decide (j=a))
  have hb : b=a := by simpa [input] using val.symm
  exact hb.symm

theorem family_price {goal : Wire Env} {n ws} (run : Run true goal n ws)
    (rows : Row → Env) (target : restrictRows rows goal = observe graph)
    (free : supply true (inputs.map observe) (ws.map (restrictRows rows)))
    (f g : Wire Env) (bank : ∀ w ∈ ws, w=f ∨ w=g ∨ ∃ i<14, w=input i)
    (g_live : g ∈ ws) (add : Bool) (g_fixed : add=true → Constant (restrictRows rows g))
    (K : Finset Nat) (fixed : ∀ i∈K, Constant (restrictRows rows (input i)))
    (separate : ∀ i∈K, ∃ r t : Env, goal r ≠ goal t ∧ f r = f t ∧ g r = g t ∧ r i ≠ t i ∧ ∀ j<14,j ≠ i → r j = t j) :
    17 + K.card + (if add then 1 else 0) ≤ n := by
  classical
  let P := K.image input
  have count : P.card=K.card := Finset.card_image_of_injective _ input_inj
  have all_in : ∀ w∈P,w∈ws := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨r,t,ne,af,ag,bitDiff,others⟩ := separate i hi
    apply required run ne
    intro a ha distinct
    rcases bank a ha with rfl | rfl | ⟨j,hj,rfl⟩
    · exact af
    · exact ag
    · exact others j hj (fun e => distinct (congrArg input e))
  have all_zero : ∀ w∈P,Constant (restrictRows rows w) := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
    exact fixed i hi
  cases add with
  | false =>
    have h := price_after_prefix rows run target free P all_in all_zero
    rw [count] at h
    simpa using h
  | true =>
    have new_one : g∉P := by
      intro hg
      obtain ⟨i,hi,e⟩ := Finset.mem_image.mp hg
      obtain ⟨r,t,_,_,ag,bd,_⟩ := separate i hi
      rw [←e] at ag
      exact bd ag
    have big := price_after_prefix rows run target free (insert g P) (by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl|hw
      · exact g_live
      · exact all_in w hw) (by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl|hw
      · exact g_fixed rfl
      · exact all_zero w hw)
    rw [Finset.card_insert_of_notMem new_one,count] at big
    change 17+K.card+1≤n
    omega
end PEqualNP.Outside.HeawoodPathPrice
namespace PEqualNP.Outside.HeawoodPathRows
open PEqualNP.Outside.L_meta_9752.Engine
open PEqualNP.Outside
local notation "G" => HeawoodPathGeometry.full

abbrev Env := Nat → Bool
def cutValue (r : Row) (j : Nat) : Bool := if j=0 then false else bit r (inputs.getD (j-1) zero)
def pathRows (p : Fin 42) (r : Row) (i : Nat) : Bool := cutValue r (HeawoodPathGeometry.projection p.val i)
theorem goal_projected (p : Fin 42) : restrictRows (pathRows p) G = observe graph := by
  funext r
  have h := HeawoodPathGeometry.all_paths p (cutValue r) (by simp [cutValue])
  change G (fun i => cutValue r (HeawoodPathGeometry.projection p.val i)) = bit r graph
  rw [h,edge_table]
  apply congrArg edge
  funext j
  simp [cutValue,sample]

theorem cut_available (j : Nat) : Available true (inputs.map observe) (fun r => cutValue r j) := by
  by_cases z : j=0
  · subst j; exact Or.inr (Or.inl ⟨false,rfl⟩)
  · cases e : inputs[j-1]? with
    | none =>
      refine Or.inr (Or.inl ⟨false,?_⟩)
      funext r
      simp [cutValue,z,List.getD_eq_getElem?_getD,e,bit_zero]
    | some a =>
      apply Or.inl
      have ea : (fun r => cutValue r j) = observe a := by
        funext r
        simp [cutValue,z,List.getD_eq_getElem?_getD,e,observe]
      rw [ea]
      exact List.mem_map.mpr ⟨a,List.mem_of_getElem? e,rfl⟩

end PEqualNP.Outside.HeawoodPathRows
namespace PEqualNP.Outside.HeawoodPathEntry
open PEqualNP.Outside.L_meta_9752.Engine
open PEqualNP.Outside
abbrev Env := Nat → Bool
structure Pair where
  b : Nat
  d : Nat
  second : Bool
  i : Nat
  j : Nat
  e : Nat
  deriving DecidableEq
structure Data where
  p : Nat
  add : Bool
  samples : List (Nat × Nat)
  deriving DecidableEq
local notation "op" => HeawoodPathMenus.op
local notation "simple" => HeawoodPathMenus.simple
local notation "project" => HeawoodPathGeometry.projection
local notation "cutV" => HeawoodPathRows.cutValue
local notation "goal" => HeawoodPathGeometry.full

def first (c : Pair) (x : Env) := op c.d (x 0) (x c.b)
def arg (f : Bool) (x : Env) (i : Nat) := if i=14 then f else x i
def second (c : Pair) (x : Env) := if c.second then op c.e (arg (first c x) x c.i) (arg (first c x) x c.j) else first c x
def firstCut (c : Pair) (p : Nat) := simple c.d (project p 0) (project p c.b)
def sarg (f p i : Nat) := if i=14 then f else project p i
def secondCut (c : Pair) (p : Nat) := if c.second then simple c.e (sarg (firstCut c p) p c.i) (sarg (firstCut c p) p c.j) else firstCut c p

def row (r : Nat) : Env := fun i => r.testBit i
def pairOK (c : Pair) (p : Nat) (v : Nat × Nat) : Bool :=
  let i := v.1
  let r := row v.2
  let t := row (v.2 + 2^i)
  decide (project p i=0 ∧ goal r≠goal t ∧ first c r=first c t ∧ second c r=second c t ∧ r i≠t i) &&
    (List.range 14).all (fun j => decide (j≠i → r j=t j))
def pinned (z : Data) : Finset Nat := (z.samples.map Prod.fst).toFinset
def valid (credit : Nat) (c : Pair) (z : Data) : Bool :=
  decide (z.p<42 ∧ firstCut c z.p<12 ∧ secondCut c z.p<12 ∧ (z.add=true → secondCut c z.p=0) ∧ credit≤(pinned z).card + (if z.add then 1 else 0)) &&
    z.samples.all (pairOK c z.p)

theorem first_meaning (c : Pair) (p : Fin 42) (fc : firstCut c p.val < 12) (r : Row) :
    first c (HeawoodPathRows.pathRows p r)=cutV r (firstCut c p.val) :=
  HeawoodPathMenus.simple_sound _ _ _ (cutV r) (by simp [HeawoodPathRows.cutValue]) (by change firstCut c p.val ≠ 15; omega)

theorem second_meaning (c : Pair) (p : Fin 42) (fc : firstCut c p.val < 12) (gc : secondCut c p.val < 12) (r : Row) :
    second c (HeawoodPathRows.pathRows p r)=cutV r (secondCut c p.val) := by
  have astep (i) : arg (first c (HeawoodPathRows.pathRows p r)) (HeawoodPathRows.pathRows p r) i = cutV r (sarg (firstCut c p.val) p.val i) := by
    by_cases h : i=14
    · simpa [arg,sarg,h] using first_meaning c p fc r
    · simp [arg,sarg,h,HeawoodPathRows.pathRows]
  cases h : c.second with
  | false => simpa [second,secondCut,h] using first_meaning c p fc r
  | true =>
    simp only [second,secondCut,h,if_true,astep]
    apply HeawoodPathMenus.simple_sound
    · simp [HeawoodPathRows.cutValue]
    · have h' : secondCut c p.val ≠ 15 := by omega
      simpa [secondCut,h] using h'

theorem effect (credit : Nat) (c : Pair) (z : Data) (ok : valid credit c z=true)
    {n ws} (run : Run true goal n ws) (g_live : second c ∈ ws)
    (bank : ∀ w∈ws, w=first c ∨ w=second c ∨ ∃ i<14, w=HeawoodPathPrice.input i) : 17+credit≤n := by
  rcases Bool.and_eq_true_iff.mp ok with ⟨facts,checks⟩
  obtain ⟨hp,hf,hg,hadd,hcash⟩ := of_decide_eq_true facts
  let p : Fin 42 := ⟨z.p,hp⟩
  let cut := HeawoodPathRows.pathRows p
  have feq : restrictRows cut (first c) = fun r => cutV r (firstCut c p.val) := funext (first_meaning c p hf)
  have geq : restrictRows cut (second c) = fun r => cutV r (secondCut c p.val) := funext (second_meaning c p hf hg)
  have free : supply true (inputs.map observe) (ws.map (restrictRows cut)) := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    rcases bank v hv with rfl | rfl | ⟨i,hi,rfl⟩
    · rw [feq]; exact HeawoodPathRows.cut_available _
    · rw [geq]; exact HeawoodPathRows.cut_available _
    · exact HeawoodPathRows.cut_available _
  have detail (i) (hi : i∈pinned z) : project z.p i=0 ∧ ∃ r t : Env, goal r≠goal t ∧ first c r=first c t ∧ second c r=second c t ∧ r i≠t i ∧ ∀ j<14,j ≠ i → r j = t j := by
    obtain ⟨v,hv,ev⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    rcases v with ⟨k,s⟩
    change k=i at ev
    subst k
    rcases Bool.and_eq_true_iff.mp (List.all_eq_true.mp checks (i,s) hv) with ⟨a,b⟩
    obtain ⟨zero,dif,f,g,bitdif⟩ := of_decide_eq_true a
    refine ⟨zero,row s,row (s+2^i),dif,f,g,bitdif,?_⟩
    intro j hj ne
    exact (of_decide_eq_true (List.all_eq_true.mp b j (List.mem_range.mpr hj))) ne
  have amount := HeawoodPathPrice.family_price run cut (HeawoodPathRows.goal_projected p) free (first c) (second c) bank g_live z.add (by
    intro h
    rw [geq,hadd h]
    exact ⟨false,rfl⟩) (pinned z) (by
    intro i hi
    refine ⟨false,?_⟩
    funext r
    change cutV r (project z.p i)=false
    rw [(detail i hi).1]
    rfl) (fun i hi => (detail i hi).2)
  omega
end PEqualNP.Outside.HeawoodPathEntry
namespace PEqualNP.Outside.HeawoodPathEntry
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000
def firstIndex (j : Nat) := ([1,7,9] : List Nat).getD j 0
def firstPair (j d : Nat) : Pair := ⟨firstIndex j,d,false,0,0,0⟩
def secondPair (a b e : Nat) : Pair := ⟨9,1,true,a,b,e⟩
def firstData (j d : Nat) : Data := ((#[⟨0,true,[(0,128),(1,128),(7,1)]⟩,⟨0,true,[(0,258),(1,513),(7,1)]⟩,⟨0,true,[(0,258),(1,128),(7,1)]⟩,⟨0,true,[(0,128),(1,513),(7,1)]⟩,⟨0,true,[(0,256),(1,128),(7,2)]⟩,⟨0,true,[(0,128),(1,128),(7,1)]⟩,⟨0,true,[(0,128),(1,128),(7,2)]⟩,⟨0,true,[(0,256),(1,128),(7,1)]⟩,⟨0,true,[(0,128),(1,128),(7,1)]⟩,⟨0,false,[]⟩,⟨0,true,[(0,640),(1,128),(7,1)]⟩,⟨12,true,[(1,128),(5,512),(9,3)]⟩] : Array Data).getD (j*4+d) ⟨0,false,[]⟩)
def secondData (a b e : Nat) : Data := match a with
  | 0 => ((#[⟨0,true,[(1,128),(7,1)]⟩,⟨0,true,[(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,true,[(1,513),(7,1)]⟩,⟨0,true,[(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,513),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,644),(1,128),(7,1)]⟩,⟨0,false,[(0,644),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,776),(1,128),(7,1)]⟩,⟨0,false,[(0,776),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,656),(1,128),(7,1)]⟩,⟨0,false,[(0,656),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨4,true,[(5,513),(10,1)]⟩,⟨0,true,[(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨5,true,[(6,513),(8,1)]⟩,⟨0,true,[(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,768),(1,128),(7,2)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,2)]⟩,⟨0,false,[(0,768),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,768),(1,128),(7,1)]⟩,⟨0,false,[(0,768),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,true,[(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨12,false,[(1,128),(5,512),(9,3)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,1536),(1,128),(7,1)]⟩,⟨0,false,[(0,1536),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,2688),(1,128),(7,1)]⟩,⟨0,false,[(0,2688),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,4736),(1,128),(7,1)]⟩,⟨0,false,[(0,4736),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,8832),(1,128),(7,1)]⟩,⟨0,false,[(0,8832),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,true,[(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨12,false,[(1,128),(5,512),(9,3)]⟩] : Array Data).getD (b*4+e) ⟨0,false,[]⟩)
  | 1 => ((#[⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,true,[(1,513),(7,1)]⟩,⟨0,false,[(0,640),(1,513),(7,1)]⟩,⟨0,true,[(1,128),(7,1)]⟩,⟨0,true,[(0,640),(7,1)]⟩,⟨0,true,[(0,640),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,132),(7,1)]⟩,⟨0,false,[(0,640),(1,132),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,520),(7,1)]⟩,⟨0,false,[(0,640),(1,520),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,144),(7,1)]⟩,⟨0,false,[(0,640),(1,144),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,160),(7,1)]⟩,⟨0,false,[(0,640),(1,160),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,192),(7,1)]⟩,⟨0,false,[(0,640),(1,192),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,512),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,2)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,512),(7,2)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,384),(7,1)]⟩,⟨0,false,[(0,640),(1,384),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,512),(7,1)]⟩,⟨0,false,[(0,640),(1,512),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,1152),(7,1)]⟩,⟨0,false,[(0,640),(1,1152),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,2176),(7,1)]⟩,⟨0,false,[(0,640),(1,2176),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,4224),(7,1)]⟩,⟨0,false,[(0,640),(1,4224),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,8192),(7,1)]⟩,⟨0,false,[(0,640),(1,8192),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,512),(7,1)]⟩,⟨0,false,[(0,640),(1,512),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩] : Array Data).getD (b*4+e) ⟨0,false,[]⟩)
  | 2 => ((#[⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,644),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,644),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,132),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,132),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,264),(8,1)]⟩,⟨1,false,[(0,640),(2,264),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,272),(8,1)]⟩,⟨1,false,[(0,640),(2,272),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,288),(8,1)]⟩,⟨1,false,[(0,640),(2,288),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,4160),(8,1)]⟩,⟨1,false,[(0,640),(2,4160),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,5)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,5)]⟩,⟨1,false,[(0,640),(2,4096),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,4)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,4096),(8,4)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,768),(8,1)]⟩,⟨1,false,[(0,640),(2,768),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,1280),(8,1)]⟩,⟨1,false,[(0,640),(2,1280),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,2304),(8,1)]⟩,⟨1,false,[(0,640),(2,2304),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,4096),(8,1)]⟩,⟨1,false,[(0,640),(2,4096),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,8192),(8,1)]⟩,⟨1,false,[(0,640),(2,8192),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,768),(8,1)]⟩,⟨1,false,[(0,640),(2,768),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩] : Array Data).getD (b*4+e) ⟨0,false,[]⟩)
  | 3 => ((#[⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,776),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,776),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,520),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,520),(7,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,264),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,264),(8,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨2,false,[(0,640),(3,128),(7,1)]⟩,⟨2,false,[(0,640),(3,144),(7,1)]⟩,⟨2,false,[(0,640),(3,144),(7,1)]⟩,⟨2,false,[(0,640),(3,128),(7,1)]⟩,⟨2,false,[(0,640),(3,128),(7,1)]⟩,⟨2,false,[(0,640),(3,160),(7,1)]⟩,⟨2,false,[(0,640),(3,160),(7,1)]⟩,⟨2,false,[(0,640),(3,128),(7,1)]⟩,⟨2,false,[(0,640),(3,128),(7,1)]⟩,⟨2,false,[(0,640),(3,192),(7,1)]⟩,⟨2,false,[(0,640),(3,192),(7,1)]⟩,⟨2,false,[(0,640),(3,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,8)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,8)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,9)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,9)]⟩,⟨2,false,[(0,640),(3,128),(7,1)]⟩,⟨2,false,[(0,640),(3,640),(7,1)]⟩,⟨2,false,[(0,640),(3,640),(7,1)]⟩,⟨2,false,[(0,640),(3,128),(7,1)]⟩,⟨2,false,[(0,640),(3,128),(7,1)]⟩,⟨2,false,[(0,640),(3,1152),(7,1)]⟩,⟨2,false,[(0,640),(3,1152),(7,1)]⟩,⟨2,false,[(0,640),(3,128),(7,1)]⟩,⟨2,false,[(0,640),(3,128),(7,1)]⟩,⟨2,false,[(0,640),(3,2048),(7,1)]⟩,⟨2,false,[(0,640),(3,2048),(7,1)]⟩,⟨2,false,[(0,640),(3,128),(7,1)]⟩,⟨2,false,[(0,640),(3,128),(7,1)]⟩,⟨2,false,[(0,640),(3,4096),(7,1)]⟩,⟨2,false,[(0,640),(3,4096),(7,1)]⟩,⟨2,false,[(0,640),(3,128),(7,1)]⟩,⟨2,false,[(0,640),(3,128),(7,1)]⟩,⟨2,false,[(0,640),(3,8320),(7,1)]⟩,⟨2,false,[(0,640),(3,8320),(7,1)]⟩,⟨2,false,[(0,640),(3,128),(7,1)]⟩,⟨2,false,[(0,640),(3,128),(7,1)]⟩,⟨2,false,[(0,640),(3,640),(7,1)]⟩,⟨2,false,[(0,640),(3,640),(7,1)]⟩,⟨2,false,[(0,640),(3,128),(7,1)]⟩] : Array Data).getD (b*4+e) ⟨0,false,[]⟩)
  | 4 => ((#[⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,656),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,656),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,144),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,144),(7,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,272),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,272),(8,1)]⟩,⟨2,false,[(0,640),(3,128),(7,1)]⟩,⟨2,false,[(0,640),(3,144),(7,1)]⟩,⟨2,false,[(0,640),(3,128),(7,1)]⟩,⟨2,false,[(0,640),(3,144),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,2080),(10,1)]⟩,⟨3,false,[(0,640),(4,2080),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,1088),(10,1)]⟩,⟨3,false,[(0,640),(4,1088),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,17)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,17)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,17)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,17)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,1536),(10,1)]⟩,⟨3,false,[(0,640),(4,1536),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,2048),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,16)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,2048),(10,16)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,2048),(10,1)]⟩,⟨3,false,[(0,640),(4,2048),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,5120),(10,1)]⟩,⟨3,false,[(0,640),(4,5120),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,8192),(10,1)]⟩,⟨3,false,[(0,640),(4,8192),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,1536),(10,1)]⟩,⟨3,false,[(0,640),(4,1536),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩] : Array Data).getD (b*4+e) ⟨0,false,[]⟩)
  | 5 => ((#[⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨4,true,[(5,513),(10,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,true,[(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,160),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,160),(7,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,288),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,288),(8,1)]⟩,⟨2,false,[(0,640),(3,128),(7,1)]⟩,⟨2,false,[(0,640),(3,160),(7,1)]⟩,⟨2,false,[(0,640),(3,128),(7,1)]⟩,⟨2,false,[(0,640),(3,160),(7,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,2080),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,2080),(10,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨4,false,[(0,640),(5,512),(10,1)]⟩,⟨4,false,[(0,640),(5,1088),(10,1)]⟩,⟨4,false,[(0,640),(5,1088),(10,1)]⟩,⟨4,false,[(0,640),(5,512),(10,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,33)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,33)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,33)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,33)]⟩,⟨4,false,[(0,640),(5,1024),(10,1)]⟩,⟨4,false,[(0,640),(5,512),(10,1)]⟩,⟨4,false,[(0,640),(5,512),(10,1)]⟩,⟨4,false,[(0,640),(5,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,32)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,32)]⟩,⟨4,false,[(0,640),(5,512),(10,1)]⟩,⟨4,false,[(0,640),(5,2560),(10,1)]⟩,⟨4,false,[(0,640),(5,2560),(10,1)]⟩,⟨4,false,[(0,640),(5,512),(10,1)]⟩,⟨4,false,[(0,640),(5,512),(10,1)]⟩,⟨4,false,[(0,640),(5,4096),(10,1)]⟩,⟨4,false,[(0,640),(5,4096),(10,1)]⟩,⟨4,false,[(0,640),(5,512),(10,1)]⟩,⟨4,false,[(0,640),(5,512),(10,1)]⟩,⟨4,false,[(0,640),(5,8704),(10,1)]⟩,⟨4,false,[(0,640),(5,8704),(10,1)]⟩,⟨4,false,[(0,640),(5,512),(10,1)]⟩,⟨4,false,[(0,640),(5,1024),(10,1)]⟩,⟨4,false,[(0,640),(5,512),(10,1)]⟩,⟨4,false,[(0,640),(5,512),(10,1)]⟩,⟨4,false,[(0,640),(5,1024),(10,1)]⟩] : Array Data).getD (b*4+e) ⟨0,false,[]⟩)
  | 6 => ((#[⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨5,true,[(6,513),(8,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,true,[(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,192),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,192),(7,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,4160),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,4160),(8,1)]⟩,⟨2,false,[(0,640),(3,128),(7,1)]⟩,⟨2,false,[(0,640),(3,192),(7,1)]⟩,⟨2,false,[(0,640),(3,128),(7,1)]⟩,⟨2,false,[(0,640),(3,192),(7,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,1088),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,1088),(10,1)]⟩,⟨4,false,[(0,640),(5,512),(10,1)]⟩,⟨4,false,[(0,640),(5,1088),(10,1)]⟩,⟨4,false,[(0,640),(5,512),(10,1)]⟩,⟨4,false,[(0,640),(5,1088),(10,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,65)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,65)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,64)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,64)]⟩,⟨5,false,[(0,640),(6,256),(8,1)]⟩,⟨5,false,[(0,640),(6,512),(8,1)]⟩,⟨5,false,[(0,640),(6,512),(8,1)]⟩,⟨5,false,[(0,640),(6,256),(8,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,65)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,65)]⟩,⟨5,false,[(0,640),(6,256),(8,1)]⟩,⟨5,false,[(0,640),(6,2048),(8,1)]⟩,⟨5,false,[(0,640),(6,2048),(8,1)]⟩,⟨5,false,[(0,640),(6,256),(8,1)]⟩,⟨5,false,[(0,640),(6,256),(8,1)]⟩,⟨5,false,[(0,640),(6,4352),(8,1)]⟩,⟨5,false,[(0,640),(6,4352),(8,1)]⟩,⟨5,false,[(0,640),(6,256),(8,1)]⟩,⟨5,false,[(0,640),(6,256),(8,1)]⟩,⟨5,false,[(0,640),(6,8448),(8,1)]⟩,⟨5,false,[(0,640),(6,8448),(8,1)]⟩,⟨5,false,[(0,640),(6,256),(8,1)]⟩,⟨5,false,[(0,640),(6,256),(8,1)]⟩,⟨5,false,[(0,640),(6,512),(8,1)]⟩,⟨5,false,[(0,640),(6,512),(8,1)]⟩,⟨5,false,[(0,640),(6,256),(8,1)]⟩] : Array Data).getD (b*4+e) ⟨0,false,[]⟩)
  | 7 => ((#[⟨0,false,[(0,768),(1,128),(7,2)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,768),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,2)]⟩,⟨0,false,[(0,640),(1,512),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,2)]⟩,⟨0,false,[(0,640),(1,512),(7,2)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,5)]⟩,⟨0,false,[(0,640),(1,128),(7,5)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,8)]⟩,⟨0,false,[(0,640),(1,128),(7,8)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,17)]⟩,⟨0,false,[(0,640),(1,128),(7,17)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,33)]⟩,⟨0,false,[(0,640),(1,128),(7,33)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,65)]⟩,⟨0,false,[(0,640),(1,128),(7,65)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,true,[(0,640),(1,128)]⟩,⟨0,true,[(0,640),(1,128)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,258)]⟩,⟨0,false,[(0,640),(1,128),(7,258)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,513)]⟩,⟨0,false,[(0,640),(1,128),(7,513)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1026)]⟩,⟨0,false,[(0,640),(1,128),(7,1026)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,2049)]⟩,⟨0,false,[(0,640),(1,128),(7,2049)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,4097)]⟩,⟨0,false,[(0,640),(1,128),(7,4097)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,8193)]⟩,⟨0,false,[(0,640),(1,128),(7,8193)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,2)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,2)]⟩] : Array Data).getD (b*4+e) ⟨0,false,[]⟩)
  | 8 => ((#[⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,768),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,768),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,384),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,384),(7,1)]⟩,⟨1,false,[(0,640),(2,4096),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,4)]⟩,⟨1,false,[(0,640),(2,4096),(8,4)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,9)]⟩,⟨1,false,[(0,640),(2,256),(8,9)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,17)]⟩,⟨1,false,[(0,640),(2,256),(8,17)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,33)]⟩,⟨1,false,[(0,640),(2,256),(8,33)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,64)]⟩,⟨1,false,[(0,640),(2,256),(8,64)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,258)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,258)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,513)]⟩,⟨1,false,[(0,640),(2,256),(8,513)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1028)]⟩,⟨1,false,[(0,640),(2,256),(8,1028)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,2049)]⟩,⟨1,false,[(0,640),(2,256),(8,2049)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,4097)]⟩,⟨1,false,[(0,640),(2,256),(8,4097)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,8193)]⟩,⟨1,false,[(0,640),(2,256),(8,8193)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,4)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,4)]⟩] : Array Data).getD (b*4+e) ⟨0,false,[]⟩)
  | 9 => ((#[⟨0,true,[(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨12,false,[(1,128),(5,512),(9,3)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,512),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,512),(7,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,768),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,768),(8,1)]⟩,⟨2,false,[(0,640),(3,128),(7,1)]⟩,⟨2,false,[(0,640),(3,640),(7,1)]⟩,⟨2,false,[(0,640),(3,128),(7,1)]⟩,⟨2,false,[(0,640),(3,640),(7,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,1536),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,1536),(10,1)]⟩,⟨4,false,[(0,640),(5,1024),(10,1)]⟩,⟨4,false,[(0,640),(5,512),(10,1)]⟩,⟨4,false,[(0,640),(5,1024),(10,1)]⟩,⟨4,false,[(0,640),(5,512),(10,1)]⟩,⟨5,false,[(0,640),(6,256),(8,1)]⟩,⟨5,false,[(0,640),(6,512),(8,1)]⟩,⟨5,false,[(0,640),(6,256),(8,1)]⟩,⟨5,false,[(0,640),(6,512),(8,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,513)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,513)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,513)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,513)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,513)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,513)]⟩,⟨12,false,[(1,128),(5,512),(9,3)]⟩,⟨12,false,[(1,128),(5,512),(9,2051)]⟩,⟨12,false,[(1,128),(5,512),(9,2051)]⟩,⟨12,false,[(1,128),(5,512),(9,3)]⟩,⟨12,false,[(1,128),(5,512),(9,3)]⟩,⟨12,false,[(1,128),(5,512),(9,4099)]⟩,⟨12,false,[(1,128),(5,512),(9,4099)]⟩,⟨12,false,[(1,128),(5,512),(9,3)]⟩,⟨12,false,[(1,128),(5,512),(9,3)]⟩,⟨12,false,[(1,128),(5,512),(9,8225)]⟩,⟨12,false,[(1,128),(5,512),(9,8225)]⟩,⟨12,false,[(1,128),(5,512),(9,3)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩] : Array Data).getD (b*4+e) ⟨0,false,[]⟩)
  | 10 => ((#[⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,1536),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,1536),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,1152),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,1152),(7,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,1280),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,1280),(8,1)]⟩,⟨2,false,[(0,640),(3,128),(7,1)]⟩,⟨2,false,[(0,640),(3,1152),(7,1)]⟩,⟨2,false,[(0,640),(3,128),(7,1)]⟩,⟨2,false,[(0,640),(3,1152),(7,1)]⟩,⟨3,false,[(0,640),(4,2048),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,16)]⟩,⟨3,false,[(0,640),(4,2048),(10,16)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,32)]⟩,⟨3,false,[(0,640),(4,1024),(10,32)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,65)]⟩,⟨3,false,[(0,640),(4,1024),(10,65)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1026)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1026)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1028)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1028)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,513)]⟩,⟨3,false,[(0,640),(4,1024),(10,513)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,2049)]⟩,⟨3,false,[(0,640),(4,1024),(10,2049)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,4097)]⟩,⟨3,false,[(0,640),(4,1024),(10,4097)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,8193)]⟩,⟨3,false,[(0,640),(4,1024),(10,8193)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,16)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,16)]⟩] : Array Data).getD (b*4+e) ⟨0,false,[]⟩)
  | 11 => ((#[⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,2688),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,2688),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,2176),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,2176),(7,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,2304),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,2304),(8,1)]⟩,⟨2,false,[(0,640),(3,128),(7,1)]⟩,⟨2,false,[(0,640),(3,2048),(7,1)]⟩,⟨2,false,[(0,640),(3,128),(7,1)]⟩,⟨2,false,[(0,640),(3,2048),(7,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,2048),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,2048),(10,1)]⟩,⟨4,false,[(0,640),(5,512),(10,1)]⟩,⟨4,false,[(0,640),(5,2560),(10,1)]⟩,⟨4,false,[(0,640),(5,512),(10,1)]⟩,⟨4,false,[(0,640),(5,2560),(10,1)]⟩,⟨5,false,[(0,640),(6,256),(8,1)]⟩,⟨5,false,[(0,640),(6,2048),(8,1)]⟩,⟨5,false,[(0,640),(6,256),(8,1)]⟩,⟨5,false,[(0,640),(6,2048),(8,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,2049)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,2049)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,2049)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,2049)]⟩,⟨12,false,[(1,128),(5,512),(9,3)]⟩,⟨12,false,[(1,128),(5,512),(9,2051)]⟩,⟨12,false,[(1,128),(5,512),(9,3)]⟩,⟨12,false,[(1,128),(5,512),(9,2051)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,2049)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,2049)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨37,false,[(5,512),(9,3),(12,4)]⟩,⟨37,false,[(5,512),(9,3),(12,2052)]⟩,⟨37,false,[(5,512),(9,3),(12,4)]⟩,⟨37,false,[(5,512),(9,3),(12,2052)]⟩,⟨16,false,[(1,128),(9,3),(13,2)]⟩,⟨16,false,[(1,128),(9,3),(13,2050)]⟩,⟨16,false,[(1,128),(9,3),(13,2)]⟩,⟨16,false,[(1,128),(9,3),(13,2050)]⟩,⟨41,false,[(6,256),(9,3),(11,8)]⟩,⟨41,false,[(6,256),(9,3),(11,9)]⟩,⟨41,false,[(6,256),(9,3),(11,9)]⟩,⟨41,false,[(6,256),(9,3),(11,8)]⟩] : Array Data).getD (b*4+e) ⟨0,false,[]⟩)
  | 12 => ((#[⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,4736),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,4736),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,4224),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,4224),(7,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,4096),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,4096),(8,1)]⟩,⟨2,false,[(0,640),(3,128),(7,1)]⟩,⟨2,false,[(0,640),(3,4096),(7,1)]⟩,⟨2,false,[(0,640),(3,128),(7,1)]⟩,⟨2,false,[(0,640),(3,4096),(7,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,5120),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,5120),(10,1)]⟩,⟨4,false,[(0,640),(5,512),(10,1)]⟩,⟨4,false,[(0,640),(5,4096),(10,1)]⟩,⟨4,false,[(0,640),(5,512),(10,1)]⟩,⟨4,false,[(0,640),(5,4096),(10,1)]⟩,⟨5,false,[(0,640),(6,256),(8,1)]⟩,⟨5,false,[(0,640),(6,4352),(8,1)]⟩,⟨5,false,[(0,640),(6,256),(8,1)]⟩,⟨5,false,[(0,640),(6,4352),(8,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,4097)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,4097)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,4097)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,4097)]⟩,⟨12,false,[(1,128),(5,512),(9,3)]⟩,⟨12,false,[(1,128),(5,512),(9,4099)]⟩,⟨12,false,[(1,128),(5,512),(9,3)]⟩,⟨12,false,[(1,128),(5,512),(9,4099)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,4097)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,4097)]⟩,⟨37,false,[(5,512),(9,3),(12,4)]⟩,⟨37,false,[(5,512),(9,3),(12,2052)]⟩,⟨37,false,[(5,512),(9,3),(12,2052)]⟩,⟨37,false,[(5,512),(9,3),(12,4)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨16,false,[(1,128),(9,3),(13,2)]⟩,⟨16,false,[(1,128),(9,3),(13,4098)]⟩,⟨16,false,[(1,128),(9,3),(13,2)]⟩,⟨16,false,[(1,128),(9,3),(13,4098)]⟩,⟨37,false,[(5,512),(9,3),(12,4)]⟩,⟨37,false,[(5,512),(9,3),(12,5)]⟩,⟨37,false,[(5,512),(9,3),(12,5)]⟩,⟨37,false,[(5,512),(9,3),(12,4)]⟩] : Array Data).getD (b*4+e) ⟨0,false,[]⟩)
  | 13 => ((#[⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,8832),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,8832),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,8192),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,8192),(7,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,8192),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,8192),(8,1)]⟩,⟨2,false,[(0,640),(3,128),(7,1)]⟩,⟨2,false,[(0,640),(3,8320),(7,1)]⟩,⟨2,false,[(0,640),(3,128),(7,1)]⟩,⟨2,false,[(0,640),(3,8320),(7,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,8192),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,8192),(10,1)]⟩,⟨4,false,[(0,640),(5,512),(10,1)]⟩,⟨4,false,[(0,640),(5,8704),(10,1)]⟩,⟨4,false,[(0,640),(5,512),(10,1)]⟩,⟨4,false,[(0,640),(5,8704),(10,1)]⟩,⟨5,false,[(0,640),(6,256),(8,1)]⟩,⟨5,false,[(0,640),(6,8448),(8,1)]⟩,⟨5,false,[(0,640),(6,256),(8,1)]⟩,⟨5,false,[(0,640),(6,8448),(8,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,8193)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,8193)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,8193)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,8193)]⟩,⟨12,false,[(1,128),(5,512),(9,3)]⟩,⟨12,false,[(1,128),(5,512),(9,8225)]⟩,⟨12,false,[(1,128),(5,512),(9,3)]⟩,⟨12,false,[(1,128),(5,512),(9,8225)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,8193)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,8193)]⟩,⟨16,false,[(1,128),(9,3),(13,2)]⟩,⟨16,false,[(1,128),(9,3),(13,2050)]⟩,⟨16,false,[(1,128),(9,3),(13,2050)]⟩,⟨16,false,[(1,128),(9,3),(13,2)]⟩,⟨16,false,[(1,128),(9,3),(13,2)]⟩,⟨16,false,[(1,128),(9,3),(13,4098)]⟩,⟨16,false,[(1,128),(9,3),(13,4098)]⟩,⟨16,false,[(1,128),(9,3),(13,2)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨16,false,[(1,128),(9,3),(13,2)]⟩,⟨16,false,[(1,128),(9,3),(13,3)]⟩,⟨16,false,[(1,128),(9,3),(13,3)]⟩,⟨16,false,[(1,128),(9,3),(13,2)]⟩] : Array Data).getD (b*4+e) ⟨0,false,[]⟩)
  | 14 => ((#[⟨0,true,[(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨12,false,[(1,128),(5,512),(9,3)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,512),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,512),(7,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,768),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,768),(8,1)]⟩,⟨2,false,[(0,640),(3,128),(7,1)]⟩,⟨2,false,[(0,640),(3,640),(7,1)]⟩,⟨2,false,[(0,640),(3,128),(7,1)]⟩,⟨2,false,[(0,640),(3,640),(7,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,1536),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,1536),(10,1)]⟩,⟨4,false,[(0,640),(5,1024),(10,1)]⟩,⟨4,false,[(0,640),(5,512),(10,1)]⟩,⟨4,false,[(0,640),(5,1024),(10,1)]⟩,⟨4,false,[(0,640),(5,512),(10,1)]⟩,⟨5,false,[(0,640),(6,256),(8,1)]⟩,⟨5,false,[(0,640),(6,512),(8,1)]⟩,⟨5,false,[(0,640),(6,256),(8,1)]⟩,⟨5,false,[(0,640),(6,512),(8,1)]⟩,⟨0,false,[(0,640),(1,128),(7,2)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,2)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨1,false,[(0,640),(2,256),(8,4)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨1,false,[(0,640),(2,256),(8,4)]⟩,⟨1,false,[(0,640),(2,256),(8,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,16)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨3,false,[(0,640),(4,1024),(10,16)]⟩,⟨3,false,[(0,640),(4,1024),(10,1)]⟩,⟨41,false,[(6,256),(9,3),(11,8)]⟩,⟨41,false,[(6,256),(9,3),(11,9)]⟩,⟨41,false,[(6,256),(9,3),(11,8)]⟩,⟨41,false,[(6,256),(9,3),(11,9)]⟩,⟨37,false,[(5,512),(9,3),(12,4)]⟩,⟨37,false,[(5,512),(9,3),(12,5)]⟩,⟨37,false,[(5,512),(9,3),(12,4)]⟩,⟨37,false,[(5,512),(9,3),(12,5)]⟩,⟨16,false,[(1,128),(9,3),(13,2)]⟩,⟨16,false,[(1,128),(9,3),(13,3)]⟩,⟨16,false,[(1,128),(9,3),(13,2)]⟩,⟨16,false,[(1,128),(9,3),(13,3)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩,⟨0,false,[(0,640),(1,128),(7,1)]⟩] : Array Data).getD (b*4+e) ⟨0,false,[]⟩)
  | _ => ⟨0,false,[]⟩
theorem firstGood : (List.range 3).all (fun j => (List.range 4).all (fun d => decide ((j,d)=(2,1)) || valid 4 (firstPair j d) (firstData j d)))=true := by decide +kernel
theorem good0 : (List.range 15).all (fun b => (List.range 4).all (fun e => valid 3 (secondPair 0 b e) (secondData 0 b e)))=true := by decide +kernel
theorem good1 : (List.range 15).all (fun b => (List.range 4).all (fun e => valid 3 (secondPair 1 b e) (secondData 1 b e)))=true := by decide +kernel
theorem good2 : (List.range 15).all (fun b => (List.range 4).all (fun e => valid 3 (secondPair 2 b e) (secondData 2 b e)))=true := by decide +kernel
theorem good3 : (List.range 15).all (fun b => (List.range 4).all (fun e => valid 3 (secondPair 3 b e) (secondData 3 b e)))=true := by decide +kernel
theorem good4 : (List.range 15).all (fun b => (List.range 4).all (fun e => valid 3 (secondPair 4 b e) (secondData 4 b e)))=true := by decide +kernel
theorem good5 : (List.range 15).all (fun b => (List.range 4).all (fun e => valid 3 (secondPair 5 b e) (secondData 5 b e)))=true := by decide +kernel
theorem good6 : (List.range 15).all (fun b => (List.range 4).all (fun e => valid 3 (secondPair 6 b e) (secondData 6 b e)))=true := by decide +kernel
theorem good7 : (List.range 15).all (fun b => (List.range 4).all (fun e => valid 3 (secondPair 7 b e) (secondData 7 b e)))=true := by decide +kernel
theorem good8 : (List.range 15).all (fun b => (List.range 4).all (fun e => valid 3 (secondPair 8 b e) (secondData 8 b e)))=true := by decide +kernel
theorem good9 : (List.range 15).all (fun b => (List.range 4).all (fun e => valid 3 (secondPair 9 b e) (secondData 9 b e)))=true := by decide +kernel
theorem good10 : (List.range 15).all (fun b => (List.range 4).all (fun e => valid 3 (secondPair 10 b e) (secondData 10 b e)))=true := by decide +kernel
theorem good11 : (List.range 15).all (fun b => (List.range 4).all (fun e => valid 3 (secondPair 11 b e) (secondData 11 b e)))=true := by decide +kernel
theorem good12 : (List.range 15).all (fun b => (List.range 4).all (fun e => valid 3 (secondPair 12 b e) (secondData 12 b e)))=true := by decide +kernel
theorem good13 : (List.range 15).all (fun b => (List.range 4).all (fun e => valid 3 (secondPair 13 b e) (secondData 13 b e)))=true := by decide +kernel
theorem good14 : (List.range 15).all (fun b => (List.range 4).all (fun e => valid 3 (secondPair 14 b e) (secondData 14 b e)))=true := by decide +kernel
theorem secondGood (a : Fin 15) : (List.range 15).all (fun b => (List.range 4).all (fun e => valid 3 (secondPair a.val b e) (secondData a.val b e)))=true := by
  fin_cases a
  · exact good0
  · exact good1
  · exact good2
  · exact good3
  · exact good4
  · exact good5
  · exact good6
  · exact good7
  · exact good8
  · exact good9
  · exact good10
  · exact good11
  · exact good12
  · exact good13
  · exact good14
end PEqualNP.Outside.HeawoodPathEntry
namespace PEqualNP.Outside.HeawoodPathEntry
open PEqualNP.Outside.L_meta_9752.Engine
open PEqualNP.Outside
local notation "G" => HeawoodPathGeometry.full
local notation "Inp" => HeawoodPathPrice.input

theorem comb_value {R : Type} (e : Nat) (a b : Wire R) (x : R) : comb e a b x = HeawoodPathMenus.op e (a x) (b x) := by
  simp only [comb,HeawoodPathMenus.op]; split_ifs <;> rfl

abbrev special := first (firstPair 2 1)
def portTag (i : Nat) : Wire Env := fun x => arg (special x) x i

theorem special_case {n ws} (run : Run true G n ws) (keep : special ∈ ws)
    (bank : ∀ w∈ws, w=special ∨ ∃ i<14,w=Inp i) : 21≤n := by
  cases n with
  | zero =>
    have hp : [G].Perm ws := run
    have he : special=G := by simpa using hp.mem_iff.mpr keep
    have contra := congrFun he (fun j => decide (j=0))
    change true=false at contra
    contradiction
  | succ n =>
    obtain ⟨e,ka,kb,a,b,rest,hd,perm,tail⟩ := run
    have ty (w) (h : w ∈ a::b::rest) : w=special ∨ ∃ i<14,w=Inp i := bank w (perm.mem_iff.mp h)
    have tagged (w) (h : w∈a::b::rest) : ∃ t<15,w=portTag t := by
      rcases ty w h with rfl | ⟨i,hi,rfl⟩
      · exact ⟨14,by decide,rfl⟩
      · refine ⟨i,by omega,?_⟩
        funext x
        simp [HeawoodPathPrice.input,portTag,arg,show i≠14 by omega]
    obtain ⟨i,hi,ai⟩ := tagged a (by simp)
    obtain ⟨j,hj,bj⟩ := tagged b (by simp)
    let c := secondPair i j e
    have eq : comb e a b = second c := by
      rw [ai,bj]
      funext x
      exact comb_value _ _ _ _
    rw [eq] at tail
    have he : e<4 := by rcases hd with h|⟨_,h⟩ <;> omega
    have good := List.all_eq_true.mp (List.all_eq_true.mp (secondGood ⟨i,hi⟩) j (List.mem_range.mpr hj)) e (List.mem_range.mpr he)
    have bound := effect 3 c (secondData i j e) good tail (by simp) (by
      intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact Or.inr (Or.inl rfl)
      · have init : w∈a::b::rest := by
          rcases mem_kept hw with rfl|hw
          · simp
          · rcases mem_kept hw with rfl|hw <;> simp [*]
        exact (ty w init).imp id Or.inr)
    omega

theorem first_case (j d : Nat) (hj : j<3) (hd : d<4) {n ws} (run : Run true G n ws)
    (keep : first (firstPair j d) ∈ ws) (bank : ∀ w∈ws, w=first (firstPair j d) ∨ ∃ i<14,w=Inp i) : 21≤n := by
  by_cases exception : (j,d)=(2,1)
  · have j2 := congrArg Prod.fst exception
    have d1 := congrArg Prod.snd exception
    change j=2 at j2; change d=1 at d1
    subst j; subst d
    exact special_case run keep bank
  · have test := List.all_eq_true.mp (List.all_eq_true.mp firstGood j (List.mem_range.mpr hj)) d (List.mem_range.mpr hd)
    have good : valid 4 (firstPair j d) (firstData j d)=true := by simpa [exception] using test
    exact effect 4 _ _ good run keep (fun w hw => (bank w hw).imp id Or.inr)
end PEqualNP.Outside.HeawoodPathEntry
namespace PEqualNP.Outside.HeawoodPathGeometry
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem symGoal0 (x : Nat → Bool) : full (fun i => x (symmetry 0 i)) = full x := by
  change ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal1 (x : Nat → Bool) : full (fun i => x (symmetry 1 i)) = full x := by
  change ((x 0 && x 7) || (x 0 && x 10) || (x 0 && x 8) || (x 1 && x 7) || (x 1 && x 13) || (x 1 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 5 && x 9) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 6 && x 8) || (x 6 && x 11) || (x 6 && x 9) || (x 2 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 4 && x 10) || (x 4 && x 13) || (x 4 && x 11)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal2 (x : Nat → Bool) : full (fun i => x (symmetry 2 i)) = full x := by
  change ((x 0 && x 8) || (x 0 && x 7) || (x 0 && x 10) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 6 && x 8) || (x 6 && x 11) || (x 6 && x 9) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 12) || (x 5 && x 10) || (x 5 && x 9) || (x 3 && x 7) || (x 3 && x 12) || (x 3 && x 11)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal3 (x : Nat → Bool) : full (fun i => x (symmetry 3 i)) = full x := by
  change ((x 0 && x 8) || (x 0 && x 7) || (x 0 && x 10) || (x 2 && x 8) || (x 2 && x 13) || (x 2 && x 12) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || (x 5 && x 10) || (x 5 && x 9) || (x 5 && x 12) || (x 4 && x 13) || (x 4 && x 10) || (x 4 && x 11) || (x 1 && x 7) || (x 1 && x 13) || (x 1 && x 9)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal4 (x : Nat → Bool) : full (fun i => x (symmetry 4 i)) = full x := by
  change ((x 0 && x 8) || (x 0 && x 10) || (x 0 && x 7) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 3 && x 12) || (x 3 && x 7) || (x 3 && x 11) || (x 5 && x 10) || (x 5 && x 12) || (x 5 && x 9)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal5 (x : Nat → Bool) : full (fun i => x (symmetry 5 i)) = full x := by
  change ((x 0 && x 8) || (x 0 && x 10) || (x 0 && x 7) || (x 2 && x 8) || (x 2 && x 13) || (x 2 && x 12) || (x 5 && x 10) || (x 5 && x 9) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 11) || (x 6 && x 9) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 1 && x 13) || (x 1 && x 7) || (x 1 && x 9) || (x 4 && x 10) || (x 4 && x 13) || (x 4 && x 11)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal6 (x : Nat → Bool) : full (fun i => x (symmetry 6 i)) = full x := by
  change ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 2 && x 8) || (x 2 && x 13) || (x 2 && x 12) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 5 && x 10) || (x 5 && x 9) || (x 5 && x 12) || (x 4 && x 11) || (x 4 && x 10) || (x 4 && x 13) || (x 6 && x 8) || (x 6 && x 11) || (x 6 && x 9)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal7 (x : Nat → Bool) : full (fun i => x (symmetry 7 i)) = full x := by
  change ((x 1 && x 7) || (x 1 && x 13) || (x 1 && x 9) || (x 0 && x 7) || (x 0 && x 10) || (x 0 && x 8) || (x 2 && x 13) || (x 2 && x 12) || (x 2 && x 8) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 6 && x 9) || (x 6 && x 11) || (x 6 && x 8) || (x 5 && x 10) || (x 5 && x 9) || (x 5 && x 12) || (x 4 && x 13) || (x 4 && x 10) || (x 4 && x 11)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal8 (x : Nat → Bool) : full (fun i => x (symmetry 8 i)) = full x := by
  change ((x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 5 && x 9) || (x 5 && x 12) || (x 5 && x 10) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 13) || (x 4 && x 11) || (x 4 && x 10) || (x 2 && x 8) || (x 2 && x 13) || (x 2 && x 12) || (x 6 && x 9) || (x 6 && x 8) || (x 6 && x 11)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal9 (x : Nat → Bool) : full (fun i => x (symmetry 9 i)) = full x := by
  change ((x 1 && x 13) || (x 1 && x 7) || (x 1 && x 9) || (x 2 && x 13) || (x 2 && x 12) || (x 2 && x 8) || (x 0 && x 7) || (x 0 && x 10) || (x 0 && x 8) || (x 4 && x 13) || (x 4 && x 11) || (x 4 && x 10) || (x 6 && x 9) || (x 6 && x 11) || (x 6 && x 8) || (x 5 && x 12) || (x 5 && x 9) || (x 5 && x 10) || (x 3 && x 7) || (x 3 && x 12) || (x 3 && x 11)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal10 (x : Nat → Bool) : full (fun i => x (symmetry 10 i)) = full x := by
  change ((x 1 && x 13) || (x 1 && x 7) || (x 1 && x 9) || (x 2 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 13) || (x 4 && x 10) || (x 4 && x 11) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || (x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal11 (x : Nat → Bool) : full (fun i => x (symmetry 11 i)) = full x := by
  change ((x 1 && x 13) || (x 1 && x 9) || (x 1 && x 7) || (x 2 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 4 && x 13) || (x 4 && x 11) || (x 4 && x 10) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 0 && x 8) || (x 0 && x 7) || (x 0 && x 10) || (x 6 && x 9) || (x 6 && x 8) || (x 6 && x 11)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal12 (x : Nat → Bool) : full (fun i => x (symmetry 12 i)) = full x := by
  change ((x 1 && x 13) || (x 1 && x 9) || (x 1 && x 7) || (x 2 && x 13) || (x 2 && x 12) || (x 2 && x 8) || (x 6 && x 9) || (x 6 && x 11) || (x 6 && x 8) || (x 4 && x 13) || (x 4 && x 10) || (x 4 && x 11) || (x 0 && x 7) || (x 0 && x 10) || (x 0 && x 8) || (x 3 && x 12) || (x 3 && x 7) || (x 3 && x 11) || (x 5 && x 9) || (x 5 && x 12) || (x 5 && x 10)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal13 (x : Nat → Bool) : full (fun i => x (symmetry 13 i)) = full x := by
  change ((x 1 && x 7) || (x 1 && x 13) || (x 1 && x 9) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 2 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 0 && x 7) || (x 0 && x 10) || (x 0 && x 8) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 11) || (x 6 && x 9) || (x 6 && x 8) || (x 4 && x 13) || (x 4 && x 11) || (x 4 && x 10)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal14 (x : Nat → Bool) : full (fun i => x (symmetry 14 i)) = full x := by
  change ((x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 2 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 4 && x 11) || (x 4 && x 13) || (x 4 && x 10) || (x 6 && x 9) || (x 6 && x 11) || (x 6 && x 8)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal15 (x : Nat → Bool) : full (fun i => x (symmetry 15 i)) = full x := by
  change ((x 1 && x 9) || (x 1 && x 7) || (x 1 && x 13) || (x 5 && x 9) || (x 5 && x 12) || (x 5 && x 10) || (x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 6 && x 9) || (x 6 && x 11) || (x 6 && x 8) || (x 4 && x 13) || (x 4 && x 11) || (x 4 && x 10) || (x 2 && x 12) || (x 2 && x 13) || (x 2 && x 8) || (x 3 && x 7) || (x 3 && x 12) || (x 3 && x 11)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal16 (x : Nat → Bool) : full (fun i => x (symmetry 16 i)) = full x := by
  change ((x 1 && x 9) || (x 1 && x 13) || (x 1 && x 7) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 2 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 6 && x 9) || (x 6 && x 11) || (x 6 && x 8) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 0 && x 10) || (x 0 && x 7) || (x 0 && x 8) || (x 4 && x 13) || (x 4 && x 10) || (x 4 && x 11)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal17 (x : Nat → Bool) : full (fun i => x (symmetry 17 i)) = full x := by
  change ((x 1 && x 9) || (x 1 && x 7) || (x 1 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 6 && x 9) || (x 6 && x 8) || (x 6 && x 11) || (x 2 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 4 && x 10) || (x 4 && x 13) || (x 4 && x 11) || (x 0 && x 7) || (x 0 && x 10) || (x 0 && x 8)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal18 (x : Nat → Bool) : full (fun i => x (symmetry 18 i)) = full x := by
  change ((x 1 && x 9) || (x 1 && x 13) || (x 1 && x 7) || (x 5 && x 9) || (x 5 && x 12) || (x 5 && x 10) || (x 4 && x 13) || (x 4 && x 11) || (x 4 && x 10) || (x 6 && x 9) || (x 6 && x 8) || (x 6 && x 11) || (x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 3 && x 12) || (x 3 && x 7) || (x 3 && x 11) || (x 2 && x 13) || (x 2 && x 12) || (x 2 && x 8)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal19 (x : Nat → Bool) : full (fun i => x (symmetry 19 i)) = full x := by
  change ((x 2 && x 8) || (x 2 && x 13) || (x 2 && x 12) || (x 0 && x 8) || (x 0 && x 10) || (x 0 && x 7) || (x 1 && x 13) || (x 1 && x 9) || (x 1 && x 7) || (x 6 && x 8) || (x 6 && x 11) || (x 6 && x 9) || (x 3 && x 12) || (x 3 && x 11) || (x 3 && x 7) || (x 5 && x 10) || (x 5 && x 12) || (x 5 && x 9) || (x 4 && x 13) || (x 4 && x 10) || (x 4 && x 11)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal20 (x : Nat → Bool) : full (fun i => x (symmetry 20 i)) = full x := by
  change ((x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 0 && x 8) || (x 0 && x 10) || (x 0 && x 7) || (x 3 && x 12) || (x 3 && x 11) || (x 3 && x 7) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || (x 1 && x 13) || (x 1 && x 9) || (x 1 && x 7) || (x 4 && x 10) || (x 4 && x 13) || (x 4 && x 11) || (x 5 && x 12) || (x 5 && x 10) || (x 5 && x 9)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal21 (x : Nat → Bool) : full (fun i => x (symmetry 21 i)) = full x := by
  change ((x 2 && x 8) || (x 2 && x 13) || (x 2 && x 12) || (x 0 && x 8) || (x 0 && x 7) || (x 0 && x 10) || (x 4 && x 13) || (x 4 && x 11) || (x 4 && x 10) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || (x 5 && x 12) || (x 5 && x 9) || (x 5 && x 10) || (x 3 && x 7) || (x 3 && x 12) || (x 3 && x 11) || (x 1 && x 13) || (x 1 && x 7) || (x 1 && x 9)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal22 (x : Nat → Bool) : full (fun i => x (symmetry 22 i)) = full x := by
  change ((x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 0 && x 8) || (x 0 && x 7) || (x 0 && x 10) || (x 5 && x 12) || (x 5 && x 9) || (x 5 && x 10) || (x 6 && x 8) || (x 6 && x 11) || (x 6 && x 9) || (x 4 && x 13) || (x 4 && x 11) || (x 4 && x 10) || (x 1 && x 7) || (x 1 && x 13) || (x 1 && x 9) || (x 3 && x 12) || (x 3 && x 7) || (x 3 && x 11)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal23 (x : Nat → Bool) : full (fun i => x (symmetry 23 i)) = full x := by
  change ((x 2 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 1 && x 13) || (x 1 && x 9) || (x 1 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 0 && x 7) || (x 4 && x 13) || (x 4 && x 11) || (x 4 && x 10) || (x 3 && x 12) || (x 3 && x 11) || (x 3 && x 7) || (x 5 && x 9) || (x 5 && x 12) || (x 5 && x 10) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal24 (x : Nat → Bool) : full (fun i => x (symmetry 24 i)) = full x := by
  change ((x 2 && x 13) || (x 2 && x 12) || (x 2 && x 8) || (x 1 && x 13) || (x 1 && x 9) || (x 1 && x 7) || (x 3 && x 12) || (x 3 && x 11) || (x 3 && x 7) || (x 4 && x 13) || (x 4 && x 10) || (x 4 && x 11) || (x 0 && x 8) || (x 0 && x 10) || (x 0 && x 7) || (x 6 && x 9) || (x 6 && x 8) || (x 6 && x 11) || (x 5 && x 12) || (x 5 && x 9) || (x 5 && x 10)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal25 (x : Nat → Bool) : full (fun i => x (symmetry 25 i)) = full x := by
  change ((x 2 && x 13) || (x 2 && x 12) || (x 2 && x 8) || (x 1 && x 13) || (x 1 && x 7) || (x 1 && x 9) || (x 5 && x 12) || (x 5 && x 10) || (x 5 && x 9) || (x 4 && x 13) || (x 4 && x 11) || (x 4 && x 10) || (x 6 && x 8) || (x 6 && x 11) || (x 6 && x 9) || (x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 3 && x 12) || (x 3 && x 7) || (x 3 && x 11)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal26 (x : Nat → Bool) : full (fun i => x (symmetry 26 i)) = full x := by
  change ((x 2 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 1 && x 13) || (x 1 && x 7) || (x 1 && x 9) || (x 6 && x 8) || (x 6 && x 11) || (x 6 && x 9) || (x 4 && x 13) || (x 4 && x 10) || (x 4 && x 11) || (x 5 && x 12) || (x 5 && x 10) || (x 5 && x 9) || (x 3 && x 7) || (x 3 && x 12) || (x 3 && x 11) || (x 0 && x 8) || (x 0 && x 7) || (x 0 && x 10)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal27 (x : Nat → Bool) : full (fun i => x (symmetry 27 i)) = full x := by
  change ((x 2 && x 12) || (x 2 && x 8) || (x 2 && x 13) || (x 3 && x 12) || (x 3 && x 11) || (x 3 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 0 && x 7) || (x 5 && x 12) || (x 5 && x 9) || (x 5 && x 10) || (x 1 && x 13) || (x 1 && x 9) || (x 1 && x 7) || (x 4 && x 11) || (x 4 && x 13) || (x 4 && x 10) || (x 6 && x 8) || (x 6 && x 11) || (x 6 && x 9)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal28 (x : Nat → Bool) : full (fun i => x (symmetry 28 i)) = full x := by
  change ((x 2 && x 12) || (x 2 && x 13) || (x 2 && x 8) || (x 3 && x 12) || (x 3 && x 11) || (x 3 && x 7) || (x 1 && x 13) || (x 1 && x 9) || (x 1 && x 7) || (x 5 && x 12) || (x 5 && x 10) || (x 5 && x 9) || (x 0 && x 8) || (x 0 && x 10) || (x 0 && x 7) || (x 6 && x 11) || (x 6 && x 8) || (x 6 && x 9) || (x 4 && x 13) || (x 4 && x 11) || (x 4 && x 10)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal29 (x : Nat → Bool) : full (fun i => x (symmetry 29 i)) = full x := by
  change ((x 2 && x 12) || (x 2 && x 13) || (x 2 && x 8) || (x 3 && x 12) || (x 3 && x 7) || (x 3 && x 11) || (x 4 && x 13) || (x 4 && x 10) || (x 4 && x 11) || (x 5 && x 12) || (x 5 && x 9) || (x 5 && x 10) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || (x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 13) || (x 1 && x 7) || (x 1 && x 9)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal30 (x : Nat → Bool) : full (fun i => x (symmetry 30 i)) = full x := by
  change ((x 2 && x 12) || (x 2 && x 8) || (x 2 && x 13) || (x 3 && x 12) || (x 3 && x 7) || (x 3 && x 11) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || (x 5 && x 12) || (x 5 && x 10) || (x 5 && x 9) || (x 4 && x 13) || (x 4 && x 10) || (x 4 && x 11) || (x 1 && x 7) || (x 1 && x 13) || (x 1 && x 9) || (x 0 && x 8) || (x 0 && x 7) || (x 0 && x 10)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal31 (x : Nat → Bool) : full (fun i => x (symmetry 31 i)) = full x := by
  change ((x 2 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 4 && x 13) || (x 4 && x 11) || (x 4 && x 10) || (x 0 && x 8) || (x 0 && x 7) || (x 0 && x 10) || (x 1 && x 13) || (x 1 && x 9) || (x 1 && x 7) || (x 5 && x 12) || (x 5 && x 9) || (x 5 && x 10) || (x 3 && x 11) || (x 3 && x 12) || (x 3 && x 7) || (x 6 && x 8) || (x 6 && x 11) || (x 6 && x 9)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal32 (x : Nat → Bool) : full (fun i => x (symmetry 32 i)) = full x := by
  change ((x 2 && x 13) || (x 2 && x 12) || (x 2 && x 8) || (x 4 && x 13) || (x 4 && x 10) || (x 4 && x 11) || (x 3 && x 12) || (x 3 && x 7) || (x 3 && x 11) || (x 1 && x 13) || (x 1 && x 9) || (x 1 && x 7) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || (x 0 && x 10) || (x 0 && x 8) || (x 0 && x 7) || (x 5 && x 12) || (x 5 && x 10) || (x 5 && x 9)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal33 (x : Nat → Bool) : full (fun i => x (symmetry 33 i)) = full x := by
  change ((x 2 && x 13) || (x 2 && x 12) || (x 2 && x 8) || (x 4 && x 13) || (x 4 && x 11) || (x 4 && x 10) || (x 5 && x 12) || (x 5 && x 9) || (x 5 && x 10) || (x 1 && x 13) || (x 1 && x 7) || (x 1 && x 9) || (x 0 && x 8) || (x 0 && x 7) || (x 0 && x 10) || (x 6 && x 11) || (x 6 && x 8) || (x 6 && x 9) || (x 3 && x 12) || (x 3 && x 11) || (x 3 && x 7)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal34 (x : Nat → Bool) : full (fun i => x (symmetry 34 i)) = full x := by
  change ((x 2 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 4 && x 13) || (x 4 && x 10) || (x 4 && x 11) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || (x 1 && x 13) || (x 1 && x 7) || (x 1 && x 9) || (x 3 && x 12) || (x 3 && x 7) || (x 3 && x 11) || (x 5 && x 10) || (x 5 && x 12) || (x 5 && x 9) || (x 0 && x 8) || (x 0 && x 10) || (x 0 && x 7)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal35 (x : Nat → Bool) : full (fun i => x (symmetry 35 i)) = full x := by
  change ((x 2 && x 12) || (x 2 && x 8) || (x 2 && x 13) || (x 5 && x 12) || (x 5 && x 9) || (x 5 && x 10) || (x 0 && x 8) || (x 0 && x 7) || (x 0 && x 10) || (x 3 && x 12) || (x 3 && x 11) || (x 3 && x 7) || (x 4 && x 13) || (x 4 && x 11) || (x 4 && x 10) || (x 1 && x 9) || (x 1 && x 13) || (x 1 && x 7) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal36 (x : Nat → Bool) : full (fun i => x (symmetry 36 i)) = full x := by
  change ((x 2 && x 12) || (x 2 && x 13) || (x 2 && x 8) || (x 5 && x 12) || (x 5 && x 10) || (x 5 && x 9) || (x 1 && x 13) || (x 1 && x 7) || (x 1 && x 9) || (x 3 && x 12) || (x 3 && x 11) || (x 3 && x 7) || (x 6 && x 8) || (x 6 && x 11) || (x 6 && x 9) || (x 0 && x 10) || (x 0 && x 8) || (x 0 && x 7) || (x 4 && x 13) || (x 4 && x 10) || (x 4 && x 11)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal37 (x : Nat → Bool) : full (fun i => x (symmetry 37 i)) = full x := by
  change ((x 2 && x 12) || (x 2 && x 13) || (x 2 && x 8) || (x 5 && x 12) || (x 5 && x 9) || (x 5 && x 10) || (x 4 && x 13) || (x 4 && x 11) || (x 4 && x 10) || (x 3 && x 12) || (x 3 && x 7) || (x 3 && x 11) || (x 0 && x 8) || (x 0 && x 7) || (x 0 && x 10) || (x 6 && x 9) || (x 6 && x 8) || (x 6 && x 11) || (x 1 && x 13) || (x 1 && x 9) || (x 1 && x 7)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal38 (x : Nat → Bool) : full (fun i => x (symmetry 38 i)) = full x := by
  change ((x 2 && x 12) || (x 2 && x 8) || (x 2 && x 13) || (x 5 && x 12) || (x 5 && x 10) || (x 5 && x 9) || (x 6 && x 8) || (x 6 && x 11) || (x 6 && x 9) || (x 3 && x 12) || (x 3 && x 7) || (x 3 && x 11) || (x 1 && x 13) || (x 1 && x 7) || (x 1 && x 9) || (x 4 && x 10) || (x 4 && x 13) || (x 4 && x 11) || (x 0 && x 8) || (x 0 && x 10) || (x 0 && x 7)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal39 (x : Nat → Bool) : full (fun i => x (symmetry 39 i)) = full x := by
  change ((x 2 && x 8) || (x 2 && x 13) || (x 2 && x 12) || (x 6 && x 8) || (x 6 && x 11) || (x 6 && x 9) || (x 1 && x 13) || (x 1 && x 7) || (x 1 && x 9) || (x 0 && x 8) || (x 0 && x 10) || (x 0 && x 7) || (x 5 && x 12) || (x 5 && x 10) || (x 5 && x 9) || (x 3 && x 11) || (x 3 && x 12) || (x 3 && x 7) || (x 4 && x 13) || (x 4 && x 11) || (x 4 && x 10)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal40 (x : Nat → Bool) : full (fun i => x (symmetry 40 i)) = full x := by
  change ((x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || (x 3 && x 12) || (x 3 && x 7) || (x 3 && x 11) || (x 0 && x 8) || (x 0 && x 10) || (x 0 && x 7) || (x 4 && x 13) || (x 4 && x 10) || (x 4 && x 11) || (x 1 && x 9) || (x 1 && x 13) || (x 1 && x 7) || (x 5 && x 12) || (x 5 && x 9) || (x 5 && x 10)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal41 (x : Nat → Bool) : full (fun i => x (symmetry 41 i)) = full x := by
  change ((x 2 && x 8) || (x 2 && x 13) || (x 2 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || (x 4 && x 13) || (x 4 && x 10) || (x 4 && x 11) || (x 0 && x 8) || (x 0 && x 7) || (x 0 && x 10) || (x 3 && x 12) || (x 3 && x 7) || (x 3 && x 11) || (x 5 && x 9) || (x 5 && x 12) || (x 5 && x 10) || (x 1 && x 13) || (x 1 && x 9) || (x 1 && x 7)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal42 (x : Nat → Bool) : full (fun i => x (symmetry 42 i)) = full x := by
  change ((x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 6 && x 8) || (x 6 && x 11) || (x 6 && x 9) || (x 5 && x 12) || (x 5 && x 10) || (x 5 && x 9) || (x 0 && x 8) || (x 0 && x 7) || (x 0 && x 10) || (x 1 && x 13) || (x 1 && x 7) || (x 1 && x 9) || (x 4 && x 11) || (x 4 && x 13) || (x 4 && x 10) || (x 3 && x 12) || (x 3 && x 11) || (x 3 && x 7)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal43 (x : Nat → Bool) : full (fun i => x (symmetry 43 i)) = full x := by
  change ((x 3 && x 7) || (x 3 && x 12) || (x 3 && x 11) || (x 0 && x 7) || (x 0 && x 10) || (x 0 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 2 && x 8) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 6 && x 11) || (x 6 && x 9) || (x 6 && x 8) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 12) || (x 5 && x 10) || (x 5 && x 9)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal44 (x : Nat → Bool) : full (fun i => x (symmetry 44 i)) = full x := by
  change ((x 3 && x 7) || (x 3 && x 12) || (x 3 && x 11) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 12) || (x 2 && x 8) || (x 2 && x 13) || (x 0 && x 7) || (x 0 && x 10) || (x 0 && x 8) || (x 4 && x 11) || (x 4 && x 10) || (x 4 && x 13) || (x 6 && x 9) || (x 6 && x 11) || (x 6 && x 8) || (x 5 && x 12) || (x 5 && x 9) || (x 5 && x 10)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal45 (x : Nat → Bool) : full (fun i => x (symmetry 45 i)) = full x := by
  change ((x 3 && x 12) || (x 3 && x 7) || (x 3 && x 11) || (x 2 && x 12) || (x 2 && x 13) || (x 2 && x 8) || (x 0 && x 7) || (x 0 && x 10) || (x 0 && x 8) || (x 5 && x 12) || (x 5 && x 9) || (x 5 && x 10) || (x 6 && x 11) || (x 6 && x 9) || (x 6 && x 8) || (x 4 && x 13) || (x 4 && x 11) || (x 4 && x 10) || (x 1 && x 7) || (x 1 && x 13) || (x 1 && x 9)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal46 (x : Nat → Bool) : full (fun i => x (symmetry 46 i)) = full x := by
  change ((x 3 && x 12) || (x 3 && x 7) || (x 3 && x 11) || (x 2 && x 12) || (x 2 && x 8) || (x 2 && x 13) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 5 && x 12) || (x 5 && x 10) || (x 5 && x 9) || (x 4 && x 11) || (x 4 && x 10) || (x 4 && x 13) || (x 6 && x 8) || (x 6 && x 11) || (x 6 && x 9) || (x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal47 (x : Nat → Bool) : full (fun i => x (symmetry 47 i)) = full x := by
  change ((x 3 && x 12) || (x 3 && x 11) || (x 3 && x 7) || (x 2 && x 12) || (x 2 && x 8) || (x 2 && x 13) || (x 4 && x 11) || (x 4 && x 10) || (x 4 && x 13) || (x 5 && x 12) || (x 5 && x 9) || (x 5 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 0 && x 8) || (x 0 && x 7) || (x 0 && x 10) || (x 6 && x 11) || (x 6 && x 8) || (x 6 && x 9)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal48 (x : Nat → Bool) : full (fun i => x (symmetry 48 i)) = full x := by
  change ((x 3 && x 12) || (x 3 && x 11) || (x 3 && x 7) || (x 2 && x 12) || (x 2 && x 13) || (x 2 && x 8) || (x 6 && x 11) || (x 6 && x 9) || (x 6 && x 8) || (x 5 && x 12) || (x 5 && x 10) || (x 5 && x 9) || (x 0 && x 7) || (x 0 && x 10) || (x 0 && x 8) || (x 1 && x 13) || (x 1 && x 7) || (x 1 && x 9) || (x 4 && x 11) || (x 4 && x 13) || (x 4 && x 10)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal49 (x : Nat → Bool) : full (fun i => x (symmetry 49 i)) = full x := by
  change ((x 7 && x 0) || (x 7 && x 1) || (x 7 && x 3) || (x 8 && x 0) || (x 8 && x 2) || (x 8 && x 6) || (x 9 && x 1) || (x 9 && x 5) || (x 9 && x 6) || (x 10 && x 0) || (x 10 && x 4) || (x 10 && x 5) || (x 11 && x 3) || (x 11 && x 4) || (x 11 && x 6) || (x 12 && x 2) || (x 12 && x 3) || (x 12 && x 5) || (x 13 && x 1) || (x 13 && x 2) || (x 13 && x 4)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal50 (x : Nat → Bool) : full (fun i => x (symmetry 50 i)) = full x := by
  change ((x 7 && x 0) || (x 7 && x 3) || (x 7 && x 1) || (x 8 && x 0) || (x 8 && x 2) || (x 8 && x 6) || (x 11 && x 3) || (x 11 && x 4) || (x 11 && x 6) || (x 10 && x 0) || (x 10 && x 5) || (x 10 && x 4) || (x 9 && x 1) || (x 9 && x 5) || (x 9 && x 6) || (x 13 && x 2) || (x 13 && x 1) || (x 13 && x 4) || (x 12 && x 3) || (x 12 && x 2) || (x 12 && x 5)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal51 (x : Nat → Bool) : full (fun i => x (symmetry 51 i)) = full x := by
  change ((x 7 && x 0) || (x 7 && x 3) || (x 7 && x 1) || (x 8 && x 0) || (x 8 && x 6) || (x 8 && x 2) || (x 12 && x 3) || (x 12 && x 5) || (x 12 && x 2) || (x 10 && x 0) || (x 10 && x 4) || (x 10 && x 5) || (x 13 && x 1) || (x 13 && x 4) || (x 13 && x 2) || (x 9 && x 6) || (x 9 && x 1) || (x 9 && x 5) || (x 11 && x 3) || (x 11 && x 6) || (x 11 && x 4)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal52 (x : Nat → Bool) : full (fun i => x (symmetry 52 i)) = full x := by
  change ((x 7 && x 0) || (x 7 && x 1) || (x 7 && x 3) || (x 8 && x 0) || (x 8 && x 6) || (x 8 && x 2) || (x 13 && x 1) || (x 13 && x 4) || (x 13 && x 2) || (x 10 && x 0) || (x 10 && x 5) || (x 10 && x 4) || (x 12 && x 3) || (x 12 && x 5) || (x 12 && x 2) || (x 11 && x 6) || (x 11 && x 3) || (x 11 && x 4) || (x 9 && x 1) || (x 9 && x 6) || (x 9 && x 5)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal53 (x : Nat → Bool) : full (fun i => x (symmetry 53 i)) = full x := by
  change ((x 7 && x 1) || (x 7 && x 0) || (x 7 && x 3) || (x 9 && x 1) || (x 9 && x 5) || (x 9 && x 6) || (x 8 && x 0) || (x 8 && x 2) || (x 8 && x 6) || (x 13 && x 1) || (x 13 && x 4) || (x 13 && x 2) || (x 11 && x 3) || (x 11 && x 4) || (x 11 && x 6) || (x 12 && x 5) || (x 12 && x 3) || (x 12 && x 2) || (x 10 && x 0) || (x 10 && x 5) || (x 10 && x 4)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal54 (x : Nat → Bool) : full (fun i => x (symmetry 54 i)) = full x := by
  change ((x 7 && x 1) || (x 7 && x 3) || (x 7 && x 0) || (x 9 && x 1) || (x 9 && x 5) || (x 9 && x 6) || (x 11 && x 3) || (x 11 && x 4) || (x 11 && x 6) || (x 13 && x 1) || (x 13 && x 2) || (x 13 && x 4) || (x 8 && x 0) || (x 8 && x 2) || (x 8 && x 6) || (x 10 && x 5) || (x 10 && x 0) || (x 10 && x 4) || (x 12 && x 3) || (x 12 && x 5) || (x 12 && x 2)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal55 (x : Nat → Bool) : full (fun i => x (symmetry 55 i)) = full x := by
  change ((x 7 && x 3) || (x 7 && x 0) || (x 7 && x 1) || (x 11 && x 3) || (x 11 && x 4) || (x 11 && x 6) || (x 8 && x 0) || (x 8 && x 2) || (x 8 && x 6) || (x 12 && x 3) || (x 12 && x 5) || (x 12 && x 2) || (x 9 && x 1) || (x 9 && x 5) || (x 9 && x 6) || (x 13 && x 4) || (x 13 && x 1) || (x 13 && x 2) || (x 10 && x 0) || (x 10 && x 4) || (x 10 && x 5)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal56 (x : Nat → Bool) : full (fun i => x (symmetry 56 i)) = full x := by
  change ((x 7 && x 3) || (x 7 && x 1) || (x 7 && x 0) || (x 11 && x 3) || (x 11 && x 4) || (x 11 && x 6) || (x 9 && x 1) || (x 9 && x 5) || (x 9 && x 6) || (x 12 && x 3) || (x 12 && x 2) || (x 12 && x 5) || (x 8 && x 0) || (x 8 && x 2) || (x 8 && x 6) || (x 10 && x 4) || (x 10 && x 0) || (x 10 && x 5) || (x 13 && x 1) || (x 13 && x 4) || (x 13 && x 2)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal57 (x : Nat → Bool) : full (fun i => x (symmetry 57 i)) = full x := by
  change ((x 7 && x 3) || (x 7 && x 0) || (x 7 && x 1) || (x 11 && x 3) || (x 11 && x 6) || (x 11 && x 4) || (x 10 && x 0) || (x 10 && x 5) || (x 10 && x 4) || (x 12 && x 3) || (x 12 && x 2) || (x 12 && x 5) || (x 13 && x 1) || (x 13 && x 2) || (x 13 && x 4) || (x 9 && x 6) || (x 9 && x 1) || (x 9 && x 5) || (x 8 && x 0) || (x 8 && x 6) || (x 8 && x 2)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal58 (x : Nat → Bool) : full (fun i => x (symmetry 58 i)) = full x := by
  change ((x 7 && x 3) || (x 7 && x 1) || (x 7 && x 0) || (x 11 && x 3) || (x 11 && x 6) || (x 11 && x 4) || (x 13 && x 1) || (x 13 && x 2) || (x 13 && x 4) || (x 12 && x 3) || (x 12 && x 5) || (x 12 && x 2) || (x 10 && x 0) || (x 10 && x 5) || (x 10 && x 4) || (x 8 && x 6) || (x 8 && x 0) || (x 8 && x 2) || (x 9 && x 1) || (x 9 && x 6) || (x 9 && x 5)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal59 (x : Nat → Bool) : full (fun i => x (symmetry 59 i)) = full x := by
  change ((x 7 && x 1) || (x 7 && x 0) || (x 7 && x 3) || (x 13 && x 1) || (x 13 && x 4) || (x 13 && x 2) || (x 8 && x 0) || (x 8 && x 6) || (x 8 && x 2) || (x 9 && x 1) || (x 9 && x 5) || (x 9 && x 6) || (x 12 && x 3) || (x 12 && x 5) || (x 12 && x 2) || (x 11 && x 4) || (x 11 && x 3) || (x 11 && x 6) || (x 10 && x 0) || (x 10 && x 4) || (x 10 && x 5)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal60 (x : Nat → Bool) : full (fun i => x (symmetry 60 i)) = full x := by
  change ((x 7 && x 1) || (x 7 && x 3) || (x 7 && x 0) || (x 13 && x 1) || (x 13 && x 2) || (x 13 && x 4) || (x 11 && x 3) || (x 11 && x 6) || (x 11 && x 4) || (x 9 && x 1) || (x 9 && x 5) || (x 9 && x 6) || (x 10 && x 0) || (x 10 && x 5) || (x 10 && x 4) || (x 8 && x 2) || (x 8 && x 0) || (x 8 && x 6) || (x 12 && x 3) || (x 12 && x 2) || (x 12 && x 5)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal61 (x : Nat → Bool) : full (fun i => x (symmetry 61 i)) = full x := by
  change ((x 8 && x 0) || (x 8 && x 6) || (x 8 && x 2) || (x 7 && x 0) || (x 7 && x 3) || (x 7 && x 1) || (x 9 && x 6) || (x 9 && x 5) || (x 9 && x 1) || (x 10 && x 0) || (x 10 && x 4) || (x 10 && x 5) || (x 13 && x 2) || (x 13 && x 4) || (x 13 && x 1) || (x 12 && x 3) || (x 12 && x 2) || (x 12 && x 5) || (x 11 && x 6) || (x 11 && x 3) || (x 11 && x 4)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal62 (x : Nat → Bool) : full (fun i => x (symmetry 62 i)) = full x := by
  change ((x 8 && x 0) || (x 8 && x 6) || (x 8 && x 2) || (x 7 && x 0) || (x 7 && x 1) || (x 7 && x 3) || (x 11 && x 6) || (x 11 && x 4) || (x 11 && x 3) || (x 10 && x 0) || (x 10 && x 5) || (x 10 && x 4) || (x 12 && x 2) || (x 12 && x 5) || (x 12 && x 3) || (x 13 && x 1) || (x 13 && x 2) || (x 13 && x 4) || (x 9 && x 6) || (x 9 && x 1) || (x 9 && x 5)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal63 (x : Nat → Bool) : full (fun i => x (symmetry 63 i)) = full x := by
  change ((x 8 && x 6) || (x 8 && x 0) || (x 8 && x 2) || (x 9 && x 6) || (x 9 && x 5) || (x 9 && x 1) || (x 7 && x 0) || (x 7 && x 3) || (x 7 && x 1) || (x 11 && x 6) || (x 11 && x 4) || (x 11 && x 3) || (x 13 && x 2) || (x 13 && x 4) || (x 13 && x 1) || (x 12 && x 5) || (x 12 && x 2) || (x 12 && x 3) || (x 10 && x 0) || (x 10 && x 5) || (x 10 && x 4)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal64 (x : Nat → Bool) : full (fun i => x (symmetry 64 i)) = full x := by
  change ((x 8 && x 6) || (x 8 && x 0) || (x 8 && x 2) || (x 9 && x 6) || (x 9 && x 1) || (x 9 && x 5) || (x 10 && x 0) || (x 10 && x 4) || (x 10 && x 5) || (x 11 && x 6) || (x 11 && x 3) || (x 11 && x 4) || (x 12 && x 2) || (x 12 && x 3) || (x 12 && x 5) || (x 13 && x 1) || (x 13 && x 2) || (x 13 && x 4) || (x 7 && x 0) || (x 7 && x 1) || (x 7 && x 3)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal65 (x : Nat → Bool) : full (fun i => x (symmetry 65 i)) = full x := by
  change ((x 8 && x 6) || (x 8 && x 2) || (x 8 && x 0) || (x 9 && x 6) || (x 9 && x 1) || (x 9 && x 5) || (x 12 && x 2) || (x 12 && x 3) || (x 12 && x 5) || (x 11 && x 6) || (x 11 && x 4) || (x 11 && x 3) || (x 10 && x 0) || (x 10 && x 4) || (x 10 && x 5) || (x 7 && x 1) || (x 7 && x 0) || (x 7 && x 3) || (x 13 && x 2) || (x 13 && x 1) || (x 13 && x 4)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal66 (x : Nat → Bool) : full (fun i => x (symmetry 66 i)) = full x := by
  change ((x 8 && x 6) || (x 8 && x 2) || (x 8 && x 0) || (x 9 && x 6) || (x 9 && x 5) || (x 9 && x 1) || (x 13 && x 2) || (x 13 && x 4) || (x 13 && x 1) || (x 11 && x 6) || (x 11 && x 3) || (x 11 && x 4) || (x 7 && x 0) || (x 7 && x 3) || (x 7 && x 1) || (x 10 && x 5) || (x 10 && x 0) || (x 10 && x 4) || (x 12 && x 2) || (x 12 && x 5) || (x 12 && x 3)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal67 (x : Nat → Bool) : full (fun i => x (symmetry 67 i)) = full x := by
  change ((x 8 && x 0) || (x 8 && x 6) || (x 8 && x 2) || (x 10 && x 0) || (x 10 && x 4) || (x 10 && x 5) || (x 9 && x 6) || (x 9 && x 1) || (x 9 && x 5) || (x 7 && x 0) || (x 7 && x 3) || (x 7 && x 1) || (x 12 && x 2) || (x 12 && x 3) || (x 12 && x 5) || (x 13 && x 4) || (x 13 && x 2) || (x 13 && x 1) || (x 11 && x 6) || (x 11 && x 4) || (x 11 && x 3)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal68 (x : Nat → Bool) : full (fun i => x (symmetry 68 i)) = full x := by
  change ((x 8 && x 0) || (x 8 && x 6) || (x 8 && x 2) || (x 10 && x 0) || (x 10 && x 5) || (x 10 && x 4) || (x 11 && x 6) || (x 11 && x 3) || (x 11 && x 4) || (x 7 && x 0) || (x 7 && x 1) || (x 7 && x 3) || (x 13 && x 2) || (x 13 && x 1) || (x 13 && x 4) || (x 12 && x 5) || (x 12 && x 2) || (x 12 && x 3) || (x 9 && x 6) || (x 9 && x 5) || (x 9 && x 1)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal69 (x : Nat → Bool) : full (fun i => x (symmetry 69 i)) = full x := by
  change ((x 8 && x 6) || (x 8 && x 0) || (x 8 && x 2) || (x 11 && x 6) || (x 11 && x 4) || (x 11 && x 3) || (x 7 && x 0) || (x 7 && x 1) || (x 7 && x 3) || (x 9 && x 6) || (x 9 && x 5) || (x 9 && x 1) || (x 12 && x 2) || (x 12 && x 5) || (x 12 && x 3) || (x 13 && x 4) || (x 13 && x 2) || (x 13 && x 1) || (x 10 && x 0) || (x 10 && x 4) || (x 10 && x 5)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal70 (x : Nat → Bool) : full (fun i => x (symmetry 70 i)) = full x := by
  change ((x 8 && x 6) || (x 8 && x 0) || (x 8 && x 2) || (x 11 && x 6) || (x 11 && x 3) || (x 11 && x 4) || (x 10 && x 0) || (x 10 && x 5) || (x 10 && x 4) || (x 9 && x 6) || (x 9 && x 1) || (x 9 && x 5) || (x 13 && x 2) || (x 13 && x 1) || (x 13 && x 4) || (x 12 && x 3) || (x 12 && x 2) || (x 12 && x 5) || (x 7 && x 0) || (x 7 && x 3) || (x 7 && x 1)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal71 (x : Nat → Bool) : full (fun i => x (symmetry 71 i)) = full x := by
  change ((x 8 && x 6) || (x 8 && x 2) || (x 8 && x 0) || (x 11 && x 6) || (x 11 && x 4) || (x 11 && x 3) || (x 12 && x 2) || (x 12 && x 5) || (x 12 && x 3) || (x 9 && x 6) || (x 9 && x 1) || (x 9 && x 5) || (x 7 && x 0) || (x 7 && x 1) || (x 7 && x 3) || (x 10 && x 4) || (x 10 && x 0) || (x 10 && x 5) || (x 13 && x 2) || (x 13 && x 4) || (x 13 && x 1)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal72 (x : Nat → Bool) : full (fun i => x (symmetry 72 i)) = full x := by
  change ((x 8 && x 6) || (x 8 && x 2) || (x 8 && x 0) || (x 11 && x 6) || (x 11 && x 3) || (x 11 && x 4) || (x 13 && x 2) || (x 13 && x 1) || (x 13 && x 4) || (x 9 && x 6) || (x 9 && x 5) || (x 9 && x 1) || (x 10 && x 0) || (x 10 && x 5) || (x 10 && x 4) || (x 7 && x 3) || (x 7 && x 0) || (x 7 && x 1) || (x 12 && x 2) || (x 12 && x 3) || (x 12 && x 5)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal73 (x : Nat → Bool) : full (fun i => x (symmetry 73 i)) = full x := by
  change ((x 9 && x 1) || (x 9 && x 6) || (x 9 && x 5) || (x 7 && x 1) || (x 7 && x 3) || (x 7 && x 0) || (x 8 && x 6) || (x 8 && x 2) || (x 8 && x 0) || (x 13 && x 1) || (x 13 && x 4) || (x 13 && x 2) || (x 10 && x 5) || (x 10 && x 4) || (x 10 && x 0) || (x 12 && x 3) || (x 12 && x 5) || (x 12 && x 2) || (x 11 && x 6) || (x 11 && x 3) || (x 11 && x 4)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal74 (x : Nat → Bool) : full (fun i => x (symmetry 74 i)) = full x := by
  change ((x 9 && x 1) || (x 9 && x 6) || (x 9 && x 5) || (x 7 && x 1) || (x 7 && x 0) || (x 7 && x 3) || (x 11 && x 6) || (x 11 && x 4) || (x 11 && x 3) || (x 13 && x 1) || (x 13 && x 2) || (x 13 && x 4) || (x 12 && x 5) || (x 12 && x 2) || (x 12 && x 3) || (x 10 && x 0) || (x 10 && x 5) || (x 10 && x 4) || (x 8 && x 6) || (x 8 && x 0) || (x 8 && x 2)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal75 (x : Nat → Bool) : full (fun i => x (symmetry 75 i)) = full x := by
  change ((x 9 && x 6) || (x 9 && x 1) || (x 9 && x 5) || (x 8 && x 6) || (x 8 && x 2) || (x 8 && x 0) || (x 7 && x 1) || (x 7 && x 3) || (x 7 && x 0) || (x 11 && x 6) || (x 11 && x 4) || (x 11 && x 3) || (x 10 && x 5) || (x 10 && x 4) || (x 10 && x 0) || (x 12 && x 2) || (x 12 && x 5) || (x 12 && x 3) || (x 13 && x 1) || (x 13 && x 2) || (x 13 && x 4)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal76 (x : Nat → Bool) : full (fun i => x (symmetry 76 i)) = full x := by
  change ((x 9 && x 6) || (x 9 && x 5) || (x 9 && x 1) || (x 8 && x 6) || (x 8 && x 2) || (x 8 && x 0) || (x 10 && x 5) || (x 10 && x 4) || (x 10 && x 0) || (x 11 && x 6) || (x 11 && x 3) || (x 11 && x 4) || (x 7 && x 1) || (x 7 && x 3) || (x 7 && x 0) || (x 13 && x 2) || (x 13 && x 1) || (x 13 && x 4) || (x 12 && x 5) || (x 12 && x 2) || (x 12 && x 3)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal77 (x : Nat → Bool) : full (fun i => x (symmetry 77 i)) = full x := by
  change ((x 9 && x 6) || (x 9 && x 5) || (x 9 && x 1) || (x 8 && x 6) || (x 8 && x 0) || (x 8 && x 2) || (x 12 && x 5) || (x 12 && x 3) || (x 12 && x 2) || (x 11 && x 6) || (x 11 && x 4) || (x 11 && x 3) || (x 13 && x 1) || (x 13 && x 4) || (x 13 && x 2) || (x 7 && x 0) || (x 7 && x 1) || (x 7 && x 3) || (x 10 && x 5) || (x 10 && x 0) || (x 10 && x 4)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal78 (x : Nat → Bool) : full (fun i => x (symmetry 78 i)) = full x := by
  change ((x 9 && x 6) || (x 9 && x 1) || (x 9 && x 5) || (x 8 && x 6) || (x 8 && x 0) || (x 8 && x 2) || (x 13 && x 1) || (x 13 && x 4) || (x 13 && x 2) || (x 11 && x 6) || (x 11 && x 3) || (x 11 && x 4) || (x 12 && x 5) || (x 12 && x 3) || (x 12 && x 2) || (x 10 && x 0) || (x 10 && x 5) || (x 10 && x 4) || (x 7 && x 1) || (x 7 && x 0) || (x 7 && x 3)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal79 (x : Nat → Bool) : full (fun i => x (symmetry 79 i)) = full x := by
  change ((x 9 && x 6) || (x 9 && x 1) || (x 9 && x 5) || (x 11 && x 6) || (x 11 && x 4) || (x 11 && x 3) || (x 7 && x 1) || (x 7 && x 0) || (x 7 && x 3) || (x 8 && x 6) || (x 8 && x 2) || (x 8 && x 0) || (x 12 && x 5) || (x 12 && x 2) || (x 12 && x 3) || (x 10 && x 4) || (x 10 && x 5) || (x 10 && x 0) || (x 13 && x 1) || (x 13 && x 4) || (x 13 && x 2)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal80 (x : Nat → Bool) : full (fun i => x (symmetry 80 i)) = full x := by
  change ((x 9 && x 6) || (x 9 && x 5) || (x 9 && x 1) || (x 11 && x 6) || (x 11 && x 3) || (x 11 && x 4) || (x 10 && x 5) || (x 10 && x 0) || (x 10 && x 4) || (x 8 && x 6) || (x 8 && x 2) || (x 8 && x 0) || (x 13 && x 1) || (x 13 && x 2) || (x 13 && x 4) || (x 7 && x 3) || (x 7 && x 1) || (x 7 && x 0) || (x 12 && x 5) || (x 12 && x 3) || (x 12 && x 2)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal81 (x : Nat → Bool) : full (fun i => x (symmetry 81 i)) = full x := by
  change ((x 9 && x 6) || (x 9 && x 5) || (x 9 && x 1) || (x 11 && x 6) || (x 11 && x 4) || (x 11 && x 3) || (x 12 && x 5) || (x 12 && x 2) || (x 12 && x 3) || (x 8 && x 6) || (x 8 && x 0) || (x 8 && x 2) || (x 7 && x 1) || (x 7 && x 0) || (x 7 && x 3) || (x 13 && x 4) || (x 13 && x 1) || (x 13 && x 2) || (x 10 && x 5) || (x 10 && x 4) || (x 10 && x 0)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal82 (x : Nat → Bool) : full (fun i => x (symmetry 82 i)) = full x := by
  change ((x 9 && x 6) || (x 9 && x 1) || (x 9 && x 5) || (x 11 && x 6) || (x 11 && x 3) || (x 11 && x 4) || (x 13 && x 1) || (x 13 && x 2) || (x 13 && x 4) || (x 8 && x 6) || (x 8 && x 0) || (x 8 && x 2) || (x 10 && x 5) || (x 10 && x 0) || (x 10 && x 4) || (x 12 && x 3) || (x 12 && x 5) || (x 12 && x 2) || (x 7 && x 1) || (x 7 && x 3) || (x 7 && x 0)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal83 (x : Nat → Bool) : full (fun i => x (symmetry 83 i)) = full x := by
  change ((x 9 && x 1) || (x 9 && x 6) || (x 9 && x 5) || (x 13 && x 1) || (x 13 && x 4) || (x 13 && x 2) || (x 8 && x 6) || (x 8 && x 0) || (x 8 && x 2) || (x 7 && x 1) || (x 7 && x 3) || (x 7 && x 0) || (x 12 && x 5) || (x 12 && x 3) || (x 12 && x 2) || (x 10 && x 4) || (x 10 && x 5) || (x 10 && x 0) || (x 11 && x 6) || (x 11 && x 4) || (x 11 && x 3)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal84 (x : Nat → Bool) : full (fun i => x (symmetry 84 i)) = full x := by
  change ((x 9 && x 1) || (x 9 && x 6) || (x 9 && x 5) || (x 13 && x 1) || (x 13 && x 2) || (x 13 && x 4) || (x 11 && x 6) || (x 11 && x 3) || (x 11 && x 4) || (x 7 && x 1) || (x 7 && x 0) || (x 7 && x 3) || (x 10 && x 5) || (x 10 && x 0) || (x 10 && x 4) || (x 12 && x 2) || (x 12 && x 5) || (x 12 && x 3) || (x 8 && x 6) || (x 8 && x 2) || (x 8 && x 0)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal85 (x : Nat → Bool) : full (fun i => x (symmetry 85 i)) = full x := by
  change ((x 11 && x 3) || (x 11 && x 6) || (x 11 && x 4) || (x 7 && x 3) || (x 7 && x 1) || (x 7 && x 0) || (x 8 && x 6) || (x 8 && x 2) || (x 8 && x 0) || (x 12 && x 3) || (x 12 && x 5) || (x 12 && x 2) || (x 10 && x 4) || (x 10 && x 5) || (x 10 && x 0) || (x 13 && x 1) || (x 13 && x 4) || (x 13 && x 2) || (x 9 && x 6) || (x 9 && x 1) || (x 9 && x 5)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal86 (x : Nat → Bool) : full (fun i => x (symmetry 86 i)) = full x := by
  change ((x 11 && x 3) || (x 11 && x 6) || (x 11 && x 4) || (x 7 && x 3) || (x 7 && x 0) || (x 7 && x 1) || (x 9 && x 6) || (x 9 && x 5) || (x 9 && x 1) || (x 12 && x 3) || (x 12 && x 2) || (x 12 && x 5) || (x 13 && x 4) || (x 13 && x 2) || (x 13 && x 1) || (x 10 && x 0) || (x 10 && x 4) || (x 10 && x 5) || (x 8 && x 6) || (x 8 && x 0) || (x 8 && x 2)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal87 (x : Nat → Bool) : full (fun i => x (symmetry 87 i)) = full x := by
  change ((x 11 && x 3) || (x 11 && x 4) || (x 11 && x 6) || (x 7 && x 3) || (x 7 && x 1) || (x 7 && x 0) || (x 10 && x 4) || (x 10 && x 5) || (x 10 && x 0) || (x 12 && x 3) || (x 12 && x 2) || (x 12 && x 5) || (x 8 && x 6) || (x 8 && x 2) || (x 8 && x 0) || (x 9 && x 1) || (x 9 && x 6) || (x 9 && x 5) || (x 13 && x 4) || (x 13 && x 1) || (x 13 && x 2)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal88 (x : Nat → Bool) : full (fun i => x (symmetry 88 i)) = full x := by
  change ((x 11 && x 3) || (x 11 && x 4) || (x 11 && x 6) || (x 7 && x 3) || (x 7 && x 0) || (x 7 && x 1) || (x 13 && x 4) || (x 13 && x 2) || (x 13 && x 1) || (x 12 && x 3) || (x 12 && x 5) || (x 12 && x 2) || (x 9 && x 6) || (x 9 && x 5) || (x 9 && x 1) || (x 8 && x 0) || (x 8 && x 6) || (x 8 && x 2) || (x 10 && x 4) || (x 10 && x 0) || (x 10 && x 5)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal89 (x : Nat → Bool) : full (fun i => x (symmetry 89 i)) = full x := by
  change ((x 11 && x 6) || (x 11 && x 3) || (x 11 && x 4) || (x 8 && x 6) || (x 8 && x 2) || (x 8 && x 0) || (x 7 && x 3) || (x 7 && x 1) || (x 7 && x 0) || (x 9 && x 6) || (x 9 && x 5) || (x 9 && x 1) || (x 10 && x 4) || (x 10 && x 5) || (x 10 && x 0) || (x 13 && x 2) || (x 13 && x 4) || (x 13 && x 1) || (x 12 && x 3) || (x 12 && x 2) || (x 12 && x 5)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal90 (x : Nat → Bool) : full (fun i => x (symmetry 90 i)) = full x := by
  change ((x 11 && x 6) || (x 11 && x 4) || (x 11 && x 3) || (x 8 && x 6) || (x 8 && x 2) || (x 8 && x 0) || (x 10 && x 4) || (x 10 && x 5) || (x 10 && x 0) || (x 9 && x 6) || (x 9 && x 1) || (x 9 && x 5) || (x 7 && x 3) || (x 7 && x 1) || (x 7 && x 0) || (x 12 && x 2) || (x 12 && x 3) || (x 12 && x 5) || (x 13 && x 4) || (x 13 && x 2) || (x 13 && x 1)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal91 (x : Nat → Bool) : full (fun i => x (symmetry 91 i)) = full x := by
  change ((x 11 && x 6) || (x 11 && x 3) || (x 11 && x 4) || (x 8 && x 6) || (x 8 && x 0) || (x 8 && x 2) || (x 12 && x 3) || (x 12 && x 5) || (x 12 && x 2) || (x 9 && x 6) || (x 9 && x 1) || (x 9 && x 5) || (x 13 && x 4) || (x 13 && x 1) || (x 13 && x 2) || (x 10 && x 0) || (x 10 && x 4) || (x 10 && x 5) || (x 7 && x 3) || (x 7 && x 0) || (x 7 && x 1)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal92 (x : Nat → Bool) : full (fun i => x (symmetry 92 i)) = full x := by
  change ((x 11 && x 6) || (x 11 && x 4) || (x 11 && x 3) || (x 8 && x 6) || (x 8 && x 0) || (x 8 && x 2) || (x 13 && x 4) || (x 13 && x 1) || (x 13 && x 2) || (x 9 && x 6) || (x 9 && x 5) || (x 9 && x 1) || (x 12 && x 3) || (x 12 && x 5) || (x 12 && x 2) || (x 7 && x 0) || (x 7 && x 3) || (x 7 && x 1) || (x 10 && x 4) || (x 10 && x 0) || (x 10 && x 5)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal93 (x : Nat → Bool) : full (fun i => x (symmetry 93 i)) = full x := by
  change ((x 11 && x 6) || (x 11 && x 3) || (x 11 && x 4) || (x 9 && x 6) || (x 9 && x 5) || (x 9 && x 1) || (x 7 && x 3) || (x 7 && x 0) || (x 7 && x 1) || (x 8 && x 6) || (x 8 && x 2) || (x 8 && x 0) || (x 13 && x 4) || (x 13 && x 2) || (x 13 && x 1) || (x 10 && x 5) || (x 10 && x 4) || (x 10 && x 0) || (x 12 && x 3) || (x 12 && x 5) || (x 12 && x 2)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal94 (x : Nat → Bool) : full (fun i => x (symmetry 94 i)) = full x := by
  change ((x 11 && x 6) || (x 11 && x 4) || (x 11 && x 3) || (x 9 && x 6) || (x 9 && x 1) || (x 9 && x 5) || (x 10 && x 4) || (x 10 && x 0) || (x 10 && x 5) || (x 8 && x 6) || (x 8 && x 2) || (x 8 && x 0) || (x 12 && x 3) || (x 12 && x 2) || (x 12 && x 5) || (x 7 && x 1) || (x 7 && x 3) || (x 7 && x 0) || (x 13 && x 4) || (x 13 && x 1) || (x 13 && x 2)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal95 (x : Nat → Bool) : full (fun i => x (symmetry 95 i)) = full x := by
  change ((x 11 && x 6) || (x 11 && x 3) || (x 11 && x 4) || (x 9 && x 6) || (x 9 && x 1) || (x 9 && x 5) || (x 12 && x 3) || (x 12 && x 2) || (x 12 && x 5) || (x 8 && x 6) || (x 8 && x 0) || (x 8 && x 2) || (x 10 && x 4) || (x 10 && x 0) || (x 10 && x 5) || (x 13 && x 1) || (x 13 && x 4) || (x 13 && x 2) || (x 7 && x 3) || (x 7 && x 1) || (x 7 && x 0)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal96 (x : Nat → Bool) : full (fun i => x (symmetry 96 i)) = full x := by
  change ((x 11 && x 6) || (x 11 && x 4) || (x 11 && x 3) || (x 9 && x 6) || (x 9 && x 5) || (x 9 && x 1) || (x 13 && x 4) || (x 13 && x 2) || (x 13 && x 1) || (x 8 && x 6) || (x 8 && x 0) || (x 8 && x 2) || (x 7 && x 3) || (x 7 && x 0) || (x 7 && x 1) || (x 12 && x 5) || (x 12 && x 3) || (x 12 && x 2) || (x 10 && x 4) || (x 10 && x 5) || (x 10 && x 0)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal97 (x : Nat → Bool) : full (fun i => x (symmetry 97 i)) = full x := by
  change ((x 11 && x 3) || (x 11 && x 6) || (x 11 && x 4) || (x 12 && x 3) || (x 12 && x 5) || (x 12 && x 2) || (x 8 && x 6) || (x 8 && x 0) || (x 8 && x 2) || (x 7 && x 3) || (x 7 && x 1) || (x 7 && x 0) || (x 13 && x 4) || (x 13 && x 1) || (x 13 && x 2) || (x 10 && x 5) || (x 10 && x 4) || (x 10 && x 0) || (x 9 && x 6) || (x 9 && x 5) || (x 9 && x 1)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal98 (x : Nat → Bool) : full (fun i => x (symmetry 98 i)) = full x := by
  change ((x 11 && x 3) || (x 11 && x 6) || (x 11 && x 4) || (x 12 && x 3) || (x 12 && x 2) || (x 12 && x 5) || (x 9 && x 6) || (x 9 && x 1) || (x 9 && x 5) || (x 7 && x 3) || (x 7 && x 0) || (x 7 && x 1) || (x 10 && x 4) || (x 10 && x 0) || (x 10 && x 5) || (x 13 && x 2) || (x 13 && x 4) || (x 13 && x 1) || (x 8 && x 6) || (x 8 && x 2) || (x 8 && x 0)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal99 (x : Nat → Bool) : full (fun i => x (symmetry 99 i)) = full x := by
  change ((x 11 && x 3) || (x 11 && x 4) || (x 11 && x 6) || (x 12 && x 3) || (x 12 && x 2) || (x 12 && x 5) || (x 10 && x 4) || (x 10 && x 0) || (x 10 && x 5) || (x 7 && x 3) || (x 7 && x 1) || (x 7 && x 0) || (x 9 && x 6) || (x 9 && x 1) || (x 9 && x 5) || (x 8 && x 2) || (x 8 && x 6) || (x 8 && x 0) || (x 13 && x 4) || (x 13 && x 2) || (x 13 && x 1)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem symGoal100 (x : Nat → Bool) : full (fun i => x (symmetry 100 i)) = full x := by
  change ((x 11 && x 3) || (x 11 && x 4) || (x 11 && x 6) || (x 12 && x 3) || (x 12 && x 5) || (x 12 && x 2) || (x 13 && x 4) || (x 13 && x 1) || (x 13 && x 2) || (x 7 && x 3) || (x 7 && x 0) || (x 7 && x 1) || (x 8 && x 6) || (x 8 && x 0) || (x 8 && x 2) || (x 9 && x 5) || (x 9 && x 6) || (x 9 && x 1) || (x 10 && x 4) || (x 10 && x 5) || (x 10 && x 0)) = ((x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11))
  ac_rfl
theorem all_symGoal (k : Fin 101) (x : Nat → Bool) : full (fun i => x (symmetry k.val i))=full x := by
  fin_cases k 
  · exact symGoal0 x
  · exact symGoal1 x
  · exact symGoal2 x
  · exact symGoal3 x
  · exact symGoal4 x
  · exact symGoal5 x
  · exact symGoal6 x
  · exact symGoal7 x
  · exact symGoal8 x
  · exact symGoal9 x
  · exact symGoal10 x
  · exact symGoal11 x
  · exact symGoal12 x
  · exact symGoal13 x
  · exact symGoal14 x
  · exact symGoal15 x
  · exact symGoal16 x
  · exact symGoal17 x
  · exact symGoal18 x
  · exact symGoal19 x
  · exact symGoal20 x
  · exact symGoal21 x
  · exact symGoal22 x
  · exact symGoal23 x
  · exact symGoal24 x
  · exact symGoal25 x
  · exact symGoal26 x
  · exact symGoal27 x
  · exact symGoal28 x
  · exact symGoal29 x
  · exact symGoal30 x
  · exact symGoal31 x
  · exact symGoal32 x
  · exact symGoal33 x
  · exact symGoal34 x
  · exact symGoal35 x
  · exact symGoal36 x
  · exact symGoal37 x
  · exact symGoal38 x
  · exact symGoal39 x
  · exact symGoal40 x
  · exact symGoal41 x
  · exact symGoal42 x
  · exact symGoal43 x
  · exact symGoal44 x
  · exact symGoal45 x
  · exact symGoal46 x
  · exact symGoal47 x
  · exact symGoal48 x
  · exact symGoal49 x
  · exact symGoal50 x
  · exact symGoal51 x
  · exact symGoal52 x
  · exact symGoal53 x
  · exact symGoal54 x
  · exact symGoal55 x
  · exact symGoal56 x
  · exact symGoal57 x
  · exact symGoal58 x
  · exact symGoal59 x
  · exact symGoal60 x
  · exact symGoal61 x
  · exact symGoal62 x
  · exact symGoal63 x
  · exact symGoal64 x
  · exact symGoal65 x
  · exact symGoal66 x
  · exact symGoal67 x
  · exact symGoal68 x
  · exact symGoal69 x
  · exact symGoal70 x
  · exact symGoal71 x
  · exact symGoal72 x
  · exact symGoal73 x
  · exact symGoal74 x
  · exact symGoal75 x
  · exact symGoal76 x
  · exact symGoal77 x
  · exact symGoal78 x
  · exact symGoal79 x
  · exact symGoal80 x
  · exact symGoal81 x
  · exact symGoal82 x
  · exact symGoal83 x
  · exact symGoal84 x
  · exact symGoal85 x
  · exact symGoal86 x
  · exact symGoal87 x
  · exact symGoal88 x
  · exact symGoal89 x
  · exact symGoal90 x
  · exact symGoal91 x
  · exact symGoal92 x
  · exact symGoal93 x
  · exact symGoal94 x
  · exact symGoal95 x
  · exact symGoal96 x
  · exact symGoal97 x
  · exact symGoal98 x
  · exact symGoal99 x
  · exact symGoal100 x
theorem repBound : (List.range 14).all (fun a => (List.range 14).all (fun b => decide (representative a b < 101))) = true := by decide +kernel
end PEqualNP.Outside.HeawoodPathGeometry
namespace PEqualNP.Outside.HeawoodPathTotal
open PEqualNP.Outside.L_meta_9752.Engine
open PEqualNP.Outside
local notation "H" => HeawoodPathGeometry.full
local notation "sym" => HeawoodPathGeometry.symmetry
local notation "rep" => HeawoodPathGeometry.representative
local notation "Inp" => HeawoodPathPrice.input

def ix (v : Nat) := if v=1 then 0 else if v=7 then 1 else 2
def pairData (a b : Nat) : Bool :=
  let k := rep a b
  let j := ix (sym k b)
  decide (a=b) || (decide (k<101 ∧ j<3 ∧ sym k a=0 ∧ sym k b=PEqualNP.Outside.HeawoodPathEntry.firstIndex j) && (List.range 14).all (fun t => decide (sym k t<14)))
theorem checkedPair : (List.range 14).all (fun a => (List.range 14).all (pairData a))=true := by decide +kernel

def concrete (x : Fin 14 → Bool) : Bool := H (fun j => x ⟨j%14,Nat.mod_lt _ (by decide)⟩)
theorem one_false : (List.range 14).all (fun i => !(H (fun j => decide (j=i))))=true := by decide +kernel

theorem lower_free (C : PEqualNP.CircuitLowerBounds.Circuit) (lg : PEqualNP.MetaComplexity.FanInTwo C) (compute : ∀ x, C.eval (List.ofFn x)=concrete x) :
    22 ≤ C.gates.countP (fun g => !HeawoodPathExtract.isNot g) := by
  have nc : ¬Constant concrete := by
    rintro ⟨b,e⟩
    have z := congrFun e (fun _ => false)
    have t := congrFun e (fun _ => true)
    change false=b at z; change true=b at t
    exact Bool.noConfusion (z.trans t.symm)
  obtain ⟨k,ws,hk,run,nd,bank⟩ := HeawoodPathExtract.physical_free C lg concrete nc rfl compute
  have no_source (w) (hm : w∈ws) : w≠concrete := by
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp (bank w hm)
    intro eq
    have singleton : ∀ t : Fin 14, concrete (fun j => decide (j=t))=false := by decide +kernel
    have err := congrFun (hi.trans eq) (fun j => decide (j=i))
    change decide (i=i)=concrete (fun j => decide (j=i)) at err
    rw [singleton] at err
    simp at err
  cases k with
  | zero =>
    have hp : [concrete].Perm ws := run
    exact False.elim (no_source concrete (hp.mem_iff.mp (by simp)) rfl)
  | succ n =>
    obtain ⟨d,ka,kb,a,b,rest,hd,p,rr⟩ := run
    have src (w) (h : w∈a::b::rest) : ∃ i : Fin 14,(fun x : Fin 14 → Bool => x i)=w := List.mem_ofFn.mp (bank w (p.mem_iff.mp h))
    obtain ⟨i,ai⟩ := src a (by simp)
    obtain ⟨j,bj⟩ := src b (by simp)
    have neq : i.val ≠ j.val := by
      intro eq
      have eq' : i=j := Fin.ext eq
      have ab : a=b := by rw [←ai,←bj,eq']
      have hn := List.nodup_cons.mp (p.nodup_iff.mpr nd)
      exact hn.1 (by simp [ab])
    have check := List.all_eq_true.mp (List.all_eq_true.mp checkedPair i.val (List.mem_range.mpr i.isLt)) j.val (List.mem_range.mpr j.isLt)
    let s := rep i.val j.val
    let v := ix (sym s j.val)
    have ok : (decide (s<101 ∧ v<3 ∧ sym s i.val=0 ∧ sym s j.val=PEqualNP.Outside.HeawoodPathEntry.firstIndex v) && (List.range 14).all (fun t => decide (sym s t<14))) = true := by simpa [pairData,neq,s,v] using check
    rcases Bool.and_eq_true_iff.mp ok with ⟨facts,bounds⟩
    obtain ⟨hs,hv,si,sj⟩ := of_decide_eq_true facts
    let ren : (Nat → Bool) → (Fin 14 → Bool) := fun y j => y (sym s j.val)
    have tgt : restrictRows ren concrete=H := by
      funext y
      exact HeawoodPathGeometry.all_symGoal ⟨s,hs⟩ y
    let w := comb d a b
    have step : restrictRows ren w=PEqualNP.Outside.HeawoodPathEntry.first (PEqualNP.Outside.HeawoodPathEntry.firstPair v d) := by
      funext y
      change comb d a b (ren y)=HeawoodPathMenus.op d (y 0) (y (PEqualNP.Outside.HeawoodPathEntry.firstIndex v))
      rw [PEqualNP.Outside.HeawoodPathEntry.comb_value,←ai,←bj]
      simp only [ren,si,sj]
    have mapped := restrict_run ren rr
    rw [tgt] at mapped
    have score := PEqualNP.Outside.HeawoodPathEntry.first_case v d hv (show d<4 by rcases hd with h|⟨_,h⟩ <;> omega) mapped (by
      rw [←step]
      exact List.mem_map.mpr ⟨w,List.mem_cons.mpr (Or.inl rfl),rfl⟩) (by
      intro q hq
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hq
      rcases List.mem_cons.mp hu with eq|hu
      · subst u; exact Or.inl step
      · have init : u∈a::b::rest := by
          rcases mem_kept hu with rfl|hu
          · simp
          · rcases mem_kept hu with rfl|hu <;> simp [*]
        obtain ⟨t,et⟩ := src u init
        refine Or.inr ⟨sym s t.val,of_decide_eq_true (List.all_eq_true.mp bounds t.val (List.mem_range.mpr t.isLt)),?_⟩
        rw [←et]; rfl)
    omega
end PEqualNP.Outside.HeawoodPathTotal
namespace PEqualNP.Outside.HeawoodPathTotal
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside
abbrev Input (n : Nat) := Fin n → Bool
def edgeList : List (Fin 14 × Fin 14) := [(0, 7), (0, 8), (0, 10), (1, 7), (1, 9), (1, 13), (2, 8), (2, 12), (2, 13), (3, 7), (3, 11), (3, 12), (4, 10), (4, 11), (4, 13), (5, 9), (5, 10), (5, 12), (6, 8), (6, 9), (6, 11)]
def goal (x : Input 14) := edgeList.any (fun e => x e.1 && x e.2)
def edgeListN : List (Nat × Nat) := [(0, 7), (0, 8), (0, 10), (1, 7), (1, 9), (1, 13), (2, 8), (2, 12), (2, 13), (3, 7), (3, 11), (3, 12), (4, 10), (4, 11), (4, 13), (5, 9), (5, 10), (5, 12), (6, 8), (6, 9), (6, 11)]
theorem sameEdges : edgeList.map (fun e => (e.1.val,e.2.val))=edgeListN := by decide
theorem meaning (x : Input 14) :
    goal x=true ↔ ∃ u v : Fin 14, (u.val,v.val) ∈ edgeListN ∧ x u=true ∧ x v=true := by
  rw [goal,List.any_eq_true,←sameEdges]
  constructor
  · rintro ⟨⟨u,v⟩,h,hv⟩
    exact ⟨u,v,List.mem_map.mpr ⟨(u,v),h,rfl⟩,(Bool.and_eq_true_iff.mp hv).1,(Bool.and_eq_true_iff.mp hv).2⟩
  · rintro ⟨u,v,hm,hu,hv⟩
    obtain ⟨⟨a,b⟩,hab,z⟩ := List.mem_map.mp hm
    have au : a=u := Fin.ext (congrArg Prod.fst z)
    have bv : b=v := Fin.ext (congrArg Prod.snd z)
    subst a; subst b
    exact ⟨(u,v),hab,Bool.and_eq_true_iff.mpr ⟨hu,hv⟩⟩



theorem concrete_eq (x : Fin 14 → Bool) : concrete x=goal x := by
  simp only [concrete,HeawoodPathGeometry.full,goal,edgeList,List.any_cons,List.any_nil,Bool.or_false]
  ac_rfl

theorem loses_not (gs : List Gate) (present : ∃ g∈gs,HeawoodPathExtract.isNot g=true) :
    gs.countP (fun g => !HeawoodPathExtract.isNot g)<gs.length := by
  obtain ⟨g,hg,yes⟩ := present
  rcases Nat.lt_or_ge (gs.countP (fun g => !HeawoodPathExtract.isNot g)) gs.length with h|h
  · exact h
  · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg
    change (!HeawoodPathExtract.isNot g) = true at eq
    simp [yes] at eq

theorem physical23 (m : Nat) (h : HasCircuitSize 14 concrete m) : 23≤m := by
  obtain ⟨C,lg,size,compute⟩ := h
  by_cases present : ∃g∈C.gates,HeawoodPathExtract.isNot g=true
  · have bin := lower_free C lg compute
    have cut := loses_not C.gates present
    change C.gates.length≤m at size
    omega
  · have mono : Monotone2 C := by
      intro g hg
      obtain ⟨op,len⟩ := lg g hg
      refine ⟨?_,len⟩
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at op ⊢
      rcases op with eq | eq | eq
      · exact Or.inl eq
      · exact Or.inr eq
      · exact False.elim (present ⟨g,hg,by simp [HeawoodPathExtract.isNot,eq]⟩)
    have big := PEqualNP.Outside.L_meta_971 C mono (fun x => (by rw [compute,concrete_eq]; exact meaning x))
    omega
theorem literal_physical23 (m : Nat) (h : HasCircuitSize 14 (fun x => (x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11)) m) : 23≤m := physical23 m h
end PEqualNP.Outside.HeawoodPathTotal
