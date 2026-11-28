import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9737.OneFalseFlag
variable {P L : Type} [DecidableEq P] [DecidableEq L]
abbrev Input (P L : Type) := (P → Bool) × (L → Bool)
def le (x y : Input P L) := (∀ p, x.1 p=true → y.1 p=true) ∧ (∀ l, x.2 l=true → y.2 l=true)
def upward (A : Input P L → Prop) := ∀ ⦃x y⦄, le x y → A x → A y
def one {T : Type} [DecidableEq T] (a v : T) := decide (v=a)
def pair {T : Type} [DecidableEq T] (a b v : T) := decide (v=a ∨ v=b)
def point (a : P) : Input P L := (one a,fun _ => false)
def line (b : L) : Input P L := (fun _ => false,one b)
def flag (a : P) (b : L) : Input P L := (one a,one b)
def graph (E : P → L → Prop) (x : Input P L) := ∃ a b, E a b ∧ x.1 a=true ∧ x.2 b=true
def safe (E : P → L → Prop) (A B : Input P L → Prop) := ∀ x, A x → B x → graph E x
def squareFree (E : P → L → Prop) := ∀ a c b d, E a b → E a d → E c b → E c d → a=c ∨ b=d

theorem towardLine (E : P → L → Prop) (A B : Input P L → Prop)
    (ha : upward A) (hb : upward B) (hs : safe E A B)
    {p q : P} {l : L} (off : ¬E p l) (sig : A (point q)) (on : B (flag p l)) : E q l := by
  let x : Input P L := (pair p q,one l)
  have hp : le (point q) x := by
    constructor <;> simp [le,point,x,one,pair]
  have hf : le (flag p l) x := by
    constructor <;> simp [le,flag,x,one,pair]
  obtain ⟨t,k,edge,ht,hk⟩ := hs x (ha hp sig) (hb hf on)
  have eq : k=l := by simpa [x,one] using hk
  subst k
  rcases (show t=p ∨ t=q by simpa [x,pair] using ht) with e|e
  · exact False.elim (off (e ▸ edge))
  · exact e ▸ edge

theorem towardPoint (E : P → L → Prop) (A B : Input P L → Prop)
    (ha : upward A) (hb : upward B) (hs : safe E A B)
    {p : P} {l m : L} (off : ¬E p l) (sig : A (line m)) (on : B (flag p l)) : E p m := by
  let x : Input P L := (one p,pair l m)
  have hm : le (line m) x := by
    constructor <;> simp [le,line,x,one,pair]
  have hf : le (flag p l) x := by
    constructor <;> simp [le,flag,x,one,pair]
  obtain ⟨t,k,edge,ht,hk⟩ := hs x (ha hm sig) (hb hf on)
  have eq : t=p := by simpa [x,one] using ht
  subst t
  rcases (show k=l ∨ k=m by simpa [x,pair] using hk) with e|e
  · exact False.elim (off (e ▸ edge))
  · exact e ▸ edge

theorem unique_false_flag (E : P → L → Prop) (A B : Input P L → Prop)
    (sq : squareFree E) (ha : upward A) (hb : upward B) (hs : safe E A B)
    {i j : P} {u v : L} (ij : i≠j) (uv : u≠v)
    (ai : A (point i)) (aj : A (point j)) (au : A (line u)) (av : A (line v))
    {p q : P} {l m : L} (ne₁ : ¬E p l) (ne₂ : ¬E q m)
    (f₁ : B (flag p l)) (f₂ : B (flag q m)) : p=q ∧ l=m := by
  have pp := sq p q u v (towardPoint E A B ha hb hs ne₁ au f₁)
    (towardPoint E A B ha hb hs ne₁ av f₁) (towardPoint E A B ha hb hs ne₂ au f₂)
    (towardPoint E A B ha hb hs ne₂ av f₂)
  have ll := sq i j l m (towardLine E A B ha hb hs ne₁ ai f₁)
    (towardLine E A B ha hb hs ne₂ ai f₂) (towardLine E A B ha hb hs ne₁ aj f₁)
    (towardLine E A B ha hb hs ne₂ aj f₂)
  exact ⟨pp.resolve_right uv,ll.resolve_left ij⟩


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def W (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
theorem W_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    W (gs ++ [g]) x = W gs x ++ [g.op.eval (g.inputs.map fun i => (W gs x).getD i false)] := by
  simp [W, List.foldl_append]
theorem W_length (gs : List Gate) (x : List Bool) : (W gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [W]
  | append_singleton gs g ih => rw [W_snoc]; simp [ih]; omega
theorem getD_snoc {α : Type} (l : List α) (a d : α) (t : ℕ) :
    (l ++ [a]).getD t d =
      if t < l.length then l.getD t d else if t = l.length then a else d := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases h1 : t < l.length
  · rw [if_pos h1, List.getElem?_append_left h1]
  · rw [if_neg h1, List.getElem?_append_right (by omega)]
    by_cases h2 : t = l.length
    · subst h2; simp
    · rw [if_neg h2]
      have : t - l.length ≠ 0 := by omega
      simp [List.getElem?_cons, this]
theorem getD_false_lt {l : List Bool} {t : ℕ} (h : l.getD t false = true) : t < l.length := by
  by_contra h'
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h
  simp at h
def Le (x y : List Bool) : Prop := ∀ i, x.getD i false = true → y.getD i false = true
theorem eval_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (w w' : List Bool)
    (h : ∀ i ∈ g.inputs, w.getD i false = true → w'.getD i false = true)
    (he : g.op.eval (g.inputs.map fun i => w.getD i false) = true) :
    g.op.eval (g.inputs.map fun i => w'.getD i false) = true := by
  rcases hg with hg | hg <;> rw [hg] at he ⊢ <;> simp [GateOp.eval] at he ⊢
  · intro i hi; exact h i hi (he i hi)
  · obtain ⟨i, hi, hv⟩ := he; exact ⟨i, hi, h i hi hv⟩
theorem W_mono (gs : List Gate) (hm : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (x y : List Bool) (hl : x.length = y.length) (hxy : Le x y) : Le (W gs x) (W gs y) := by
  induction gs using List.reverseRecOn with
  | nil => simpa [W] using hxy
  | append_singleton gs g ih =>
    have ih := ih (fun g' hg' => hm g' (by simp [hg']))
    intro t ht
    have hlen : (W gs x).length = (W gs y).length := by simp [W_length, hl]
    rw [W_snoc, getD_snoc] at ht ⊢
    rw [← hlen]
    by_cases h1 : t < (W gs x).length
    · rw [if_pos h1] at ht ⊢; exact ih t ht
    · rw [if_neg h1] at ht ⊢
      by_cases h2 : t = (W gs x).length
      · rw [if_pos h2] at ht ⊢
        exact eval_mono g (hm g (by simp)) _ _ (fun i _ => ih i) ht
      · rw [if_neg h2] at ht; simp at ht
theorem dataLe {n : Nat} (x y : Fin n → Bool) (incl : ∀ i, x i=true → y i=true) :
    Le (List.ofFn x) (List.ofFn y) := by
  intro i hi
  by_cases has : i<n
  · simpa [List.getD_eq_getElem?_getD,has] using
      (incl ⟨i,has⟩ (by simpa [List.getD_eq_getElem?_getD,has] using hi))
  · simp [List.getD_eq_getElem?_getD,has] at hi


abbrev Pt := Fin 13
abbrev Ln := Fin 12
def packed (x : Input Pt Ln) (v : Fin 25) : Bool :=
  if h : v.val < 13 then x.1 ⟨v.val,h⟩ else x.2 ⟨v.val-13,by omega⟩
def tap (C : Circuit) (i : Nat) (x : Input Pt Ln) : Prop :=
  (W C.gates (List.ofFn (packed x))).getD i false = true

theorem tap_up (C : Circuit) (hm : Monotone2 C) (i : Nat) : upward (tap C i) := by
  intro x y h
  apply W_mono C.gates (fun g hg => (hm g hg).1) _ _ (by simp) _ i
  apply dataLe
  intro v hv
  by_cases b : v.val < 13
  · simpa [packed,b] using (h.1 ⟨v.val,b⟩ (by simpa [packed,b] using hv))
  · simpa [packed,b] using (h.2 ⟨v.val-13,by omega⟩ (by simpa [packed,b] using hv))

def rows : Array Nat := #[2568,1041,2083,70,141,282,564,1128,2256,416,833,1666,3332]
def edge (p : Pt) (l : Ln) : Prop := (rows.getD p.val 0).testBit l.val = true
instance (p : Pt) (l : Ln) : Decidable (edge p l) := by unfold edge; infer_instance
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem sq0 : ∀ (q : Pt) (l m : Ln), edge 0 l → edge 0 m → edge q l → edge q m → (0 : Pt)=q ∨ l=m := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem sq1 : ∀ (q : Pt) (l m : Ln), edge 1 l → edge 1 m → edge q l → edge q m → (1 : Pt)=q ∨ l=m := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem sq2 : ∀ (q : Pt) (l m : Ln), edge 2 l → edge 2 m → edge q l → edge q m → (2 : Pt)=q ∨ l=m := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem sq3 : ∀ (q : Pt) (l m : Ln), edge 3 l → edge 3 m → edge q l → edge q m → (3 : Pt)=q ∨ l=m := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem sq4 : ∀ (q : Pt) (l m : Ln), edge 4 l → edge 4 m → edge q l → edge q m → (4 : Pt)=q ∨ l=m := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem sq5 : ∀ (q : Pt) (l m : Ln), edge 5 l → edge 5 m → edge q l → edge q m → (5 : Pt)=q ∨ l=m := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem sq6 : ∀ (q : Pt) (l m : Ln), edge 6 l → edge 6 m → edge q l → edge q m → (6 : Pt)=q ∨ l=m := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem sq7 : ∀ (q : Pt) (l m : Ln), edge 7 l → edge 7 m → edge q l → edge q m → (7 : Pt)=q ∨ l=m := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem sq8 : ∀ (q : Pt) (l m : Ln), edge 8 l → edge 8 m → edge q l → edge q m → (8 : Pt)=q ∨ l=m := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem sq9 : ∀ (q : Pt) (l m : Ln), edge 9 l → edge 9 m → edge q l → edge q m → (9 : Pt)=q ∨ l=m := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem sq10 : ∀ (q : Pt) (l m : Ln), edge 10 l → edge 10 m → edge q l → edge q m → (10 : Pt)=q ∨ l=m := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem sq11 : ∀ (q : Pt) (l m : Ln), edge 11 l → edge 11 m → edge q l → edge q m → (11 : Pt)=q ∨ l=m := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem sq12 : ∀ (q : Pt) (l m : Ln), edge 12 l → edge 12 m → edge q l → edge q m → (12 : Pt)=q ∨ l=m := by decide +kernel
theorem sq_board : squareFree edge := by
  intro p
  fin_cases p
  · exact sq0
  · exact sq1
  · exact sq2
  · exact sq3
  · exact sq4
  · exact sq5
  · exact sq6
  · exact sq7
  · exact sq8
  · exact sq9
  · exact sq10
  · exact sq11
  · exact sq12

theorem actual_pair (C : Circuit) (hm : Monotone2 C) (a b : Nat)
    (hs : ∀ x, tap C a x → tap C b x → graph edge x)
    {i j : Pt} {u v : Ln} (ij : i≠j) (uv : u≠v)
    (ai : tap C a (point i)) (aj : tap C a (point j)) (au : tap C a (line u)) (av : tap C a (line v))
    {p q : Pt} {l m : Ln} (ne₁ : ¬edge p l) (ne₂ : ¬edge q m)
    (f₁ : tap C b (flag p l)) (f₂ : tap C b (flag q m)) : p=q ∧ l=m :=
  unique_false_flag edge (tap C a) (tap C b) sq_board (tap_up C hm a) (tap_up C hm b) hs ij uv ai aj au av ne₁ ne₂ f₁ f₂
end PEqualNP.Outside.L_meta_9737.OneFalseFlag
