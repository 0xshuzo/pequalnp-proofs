import PEqualNP.Defs
namespace PEqualNP.Outside.L_clb_553_aux.Radix
open PEqualNP.ReadOnceFormula
inductive Expr (n : ℕ) where
  | const (v : Bool)
  | real (f : Formula n)

def ev {n} (e : Expr n) (x : Fin n → Bool) := match e with
  | .const v => v
  | .real f => f.eval x

def price {n} (e : Expr n) := match e with
  | .const _ => 0
  | .real f => f.leaves.length

def both {n} : Expr n → Expr n → Expr n
  | .const false, _ | _, .const false => .const false
  | .const true, b => b
  | a, .const true => a
  | .real a, .real b => .real (.node .and a b)
def either {n} : Expr n → Expr n → Expr n
  | .const true, _ | _, .const true => .const true
  | .const false, b => b
  | a, .const false => a
  | .real a, .real b => .real (.node .or a b)
theorem laws {n} (a b : Expr n) (x : Fin n → Bool) :
    ev (both a b) x = (ev a x && ev b x) ∧ ev (either a b) x = (ev a x || ev b x) := by
  cases a with
  | const v => cases v <;> cases b with
    | const w => cases w <;> exact ⟨rfl,rfl⟩
    | real g => simp [ev,both,either]
  | real f => cases b with
    | const w => cases w <;> simp [ev,both,either]
    | real g => exact ⟨rfl,rfl⟩
theorem prices {n} (a b : Expr n) :
    price (both a b) ≤ price a + price b ∧ price (either a b) ≤ price a + price b := by
  cases a with
  | const v => cases v <;> cases b with
    | const w => cases w <;> simp [price,both,either]
    | real g => simp [price,both,either]
  | real f => cases b with
    | const w => cases w <;> simp [price,both,either]
    | real g => simp [price,both,either,Formula.leaves]

def score {n} (x : Fin n → Bool) : List (Fin n × ℕ) → ℕ
  | [] => 0
  | (i,w)::l => (if x i then w else 0) + score x l

def block {n} : List (Fin n × ℕ) → ℕ → Expr n
  | [], t => .const (decide (t=0))
  | (i,w)::l,t => either (block l t) (both (.real (.leaf i)) (block l (t-w)))
theorem blockCorrect {n} (l : List (Fin n × ℕ)) (x : Fin n → Bool) (t : ℕ) :
    ev (block l t) x = decide (t≤score x l) := by
  induction l generalizing t with
  | nil => simp [ev,block,score]
  | cons iw l ih =>
    obtain ⟨i,w⟩ := iw
    rw [block, (laws _ _ x).2, (laws _ _ x).1, ih, ih]
    cases h : x i with
    | false => simp [ev,Formula.eval,score,h]
    | true =>
      by_cases accepts : t≤w+score x l
      · have tailTest : t-w≤score x l := by omega
        simp [ev,Formula.eval,score,h,accepts,tailTest]
      · have tailTest : ¬t-w≤score x l := by omega
        have baseTest : ¬t≤score x l := by omega
        simp [ev,Formula.eval,score,h,accepts,tailTest,baseTest]
theorem blockCost {n} (l : List (Fin n × ℕ)) (t : ℕ) :
    price (block l t)+1 ≤ 2^l.length := by
  induction l generalizing t with
  | nil => simp [block,price]
  | cons iw l ih =>
    obtain ⟨i,w⟩ := iw
    rw [block]
    have g := (prices (.real (.leaf i)) (block l (t-w))).1
    have z := (prices (block l t) (both (.real (.leaf i)) (block l (t-w)))).2
    change price (both (.real (.leaf i)) (block l (t-w))) ≤ 1+price (block l (t-w)) at g
    have a:=ih t
    have b:=ih (t-w)
    simp only [List.length_cons,pow_succ]
    omega

abbrev Groups (n : ℕ) := List (ℕ × List (Fin n × ℕ))
def total {n} (x : Fin n → Bool) : Groups n → ℕ
  | [] => 0
  | (M,l)::ls => M*score x l + total x ls
def separated {n} : Groups n → Prop
  | [] => True
  | (M,_)::ls => (∀ x, total x ls < M) ∧ separated ls
def build {n} : Groups n → ℕ → Expr n
  | [],t => .const (decide (t=0))
  | (M,l)::ls,t => either (block l (t/M+1)) (both (block l (t/M)) (build ls (t%M)))
theorem carry (M H L t : ℕ) (small : L<M) :
    t≤M*H+L ↔ (t/M+1≤H ∨ t/M≤H ∧ t%M≤L) := by
  have hm : 0<M := by omega
  have norm:=Nat.mod_add_div t M
  have lt:=Nat.mod_lt t hm
  by_cases hH : H<t/M
  · have h:=Nat.mul_le_mul_left M (show H+1≤t/M from hH)
    rw [Nat.mul_add, Nat.mul_one] at h
    omega
  · by_cases eq : H=t/M
    · subst H; omega
    · have h:=Nat.mul_le_mul_left M (show t/M+1≤H by omega)
      rw [Nat.mul_add, Nat.mul_one] at h
      omega
theorem buildCorrect {n} (ls : Groups n) (valid : separated ls) (t : ℕ) (x) :
    ev (build ls t) x = decide (t≤total x ls) := by
  induction ls generalizing t with
  | nil => simp [ev,build,total]
  | cons h ls ih =>
    obtain ⟨M,l⟩:=h
    rw [build,(laws _ _ x).2,(laws _ _ x).1,blockCorrect,blockCorrect,ih valid.2]
    simp [total, carry M (score x l) (total x ls) t (valid.1 x)]

theorem buildCost {n} (ls : Groups n) (t b : ℕ) (width : ∀v∈ls,v.2.length≤b) :
    price (build ls t) ≤ ls.length * (2 * 2^b) := by
  induction ls generalizing t with
  | nil => simp [build,price]
  | cons h ls ih =>
    obtain ⟨M,l⟩:=h
    have ws:=width (M,l) (by simp)
    have exp : 2^l.length≤2^b := Nat.pow_le_pow_right (by decide) ws
    have rest:=ih (t%M) (fun v hv=>width v (by simp [hv]))
    have a:=blockCost l (t/M+1)
    have b':=blockCost l (t/M)
    have g:= (prices (block l (t/M)) (build ls (t%M))).1
    have o:= (prices (block l (t/M+1)) (both (block l (t/M)) (build ls (t%M)))).2
    rw [build]
    calc
      _ ≤ ls.length*(2*2^b) + 2*2^b := by omega
      _ = (ls.length+1)*(2*2^b) := (Nat.add_one_mul ls.length (2*2^b)).symm
theorem physical {n} (ls : Groups n) (valid : separated ls) (t b : ℕ) (width : ∀v∈ls,v.2.length≤b)
    (no : ∃x,total x ls<t) (yes : ∃x,t≤total x ls) :
    ∃ f : Formula n, f.leaves.length ≤ ls.length*(2*2^b) ∧ ∀x, f.eval x=decide (t≤total x ls) := by
  cases h : build ls t with
  | const v =>
    obtain ⟨x,hx⟩:=no
    obtain ⟨y,hy⟩:=yes
    have j:=buildCorrect ls valid t x
    have k:=buildCorrect ls valid t y
    simp [ev,h,hy] at k
    simp [ev,h,Nat.not_le_of_lt hx] at j
    simp_all
  | real f =>
    refine ⟨f,by simpa [price,h] using buildCost ls t b width,?_⟩
    intro x
    simpa [ev,h] using buildCorrect ls valid t x
end PEqualNP.Outside.L_clb_553_aux.Radix
