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
end PEqualNP.Outside.L_meta_9737.OneFalseFlag
