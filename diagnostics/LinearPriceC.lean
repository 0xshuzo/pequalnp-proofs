import PEqualNP.Defs

namespace MiddleBand.LinearPrice

-- Each signed weight may be the difference of two positive dual-rail coefficients.
inductive Chain where
 | leaf (w : Int)
 | addOr (w : Int) (c : Chain)
 | addAnd (w : Int) (c : Chain)

def Input : Chain → Type
 | .leaf _ => Bool
 | .addOr _ c => Bool × Input c
 | .addAnd _ c => Bool × Input c

def val : (c : Chain) → Input c → Bool
 | .leaf _,x => x
 | .addOr _ c,(b,x) => b || val c x
 | .addAnd _ c,(b,x) => b && val c x

def bitScore (w : Int) (b : Bool) : Int := if b then w else 0

def score : (c : Chain) → Input c → Int
 | .leaf w,x => bitScore w x
 | .addOr w c,(b,x) => (if b then w else 0) + score c x
 | .addAnd w c,(b,x) => (if b then w else 0) + score c x

def total : Chain → Int
 | .leaf w => w
 | .addOr w c => w+total c
 | .addAnd w c => w+total c

def constant : (c : Chain) → Bool → Input c
 | .leaf _,b => b
 | .addOr _ c,b => (b,constant c b)
 | .addAnd _ c,b => (b,constant c b)

theorem const_score (c : Chain) (b : Bool) :
    score c (constant c b) = if b then total c else 0 := by
  induction c with
  | leaf => cases b <;> rfl
  | addOr w c ih => cases b <;> simp [constant,score,total,ih]
  | addAnd w c ih => cases b <;> simp [constant,score,total,ih]

def cost : Chain → Int × Int
 | .leaf _ => (1,1)
 | .addOr _ c => ((cost c).1,(cost c).2+(cost c).1)
 | .addAnd _ c => ((cost c).1+(cost c).2,(cost c).2)

def last : Chain → Int
 | .leaf w | .addOr w _ | .addAnd w _ => w

def need : Chain → Int
 | .leaf _ => 1
 | .addOr _ c => (cost c).1
 | .addAnd _ c => (cost c).2

def agreesMargin (c : Chain) (t g : Int) :=
  ∀ x : Input c, (val c x=true → t≤score c x) ∧ (val c x=false → score c x+g≤t)

theorem lower (c : Chain) (t g : Int) (h : agreesMargin c t g) :
    g*(cost c).1 ≤ t ∧ g*(cost c).2 ≤ total c-t+g ∧ g*need c≤last c := by
  induction c generalizing t with
  | leaf w =>
    have hp := (h true).1 rfl;have hn := (h false).2 rfl
    simp [score,bitScore] at hp hn; simp [cost,need,last,total];omega
  | addOr w c ih =>
    have hb : agreesMargin c t g := by
      intro x
      simpa [val,score] using h (false,x)
    have hw := (h (true,constant c false)).1 (by simp [val])
    simp [score,const_score] at hw
    obtain ⟨hp,hn,_⟩ := ih t hb
    simp [cost,total,need,last,mul_add]; omega
  | addAnd w c ih =>
    have hb : agreesMargin c (t-w) g := by
      intro x
      have ⟨hp,hn⟩ := h (true,x)
      simp [val,score] at hp hn
      constructor
      · intro h;have := hp h;omega
      · intro h;have := hn h;omega
    have hw := (h (false,constant c true)).2 (by simp [val])
    simp [score,const_score] at hw
    obtain ⟨hp,hn,_⟩ := ih (t-w) hb
    simp [cost,total,need,last,mul_add];omega

-- Pair of outer stages in the order OR then AND, repeated inward from the top.
def alternating (a : Nat → Int) : Nat → Chain
 | 0 => .leaf (a 0)
 | k+1 => .addAnd (a (2*k+2)) (.addOr (a (2*k+1)) (alternating a k))

def fibo : Nat → Int
  | 0 => 0
  | 1 => 1
  | k+2 => fibo k + fibo (k+1)

theorem alternating_price (a : Nat → Int) (k : Nat) :
    (cost (alternating a k)).1 = fibo (2*k+2) ∧
    (cost (alternating a k)).2 = fibo (2*k+1) := by
  induction k with
  | zero => constructor <;> rfl
  | succ k ih =>
    have f2 : fibo (2*k+1+2) = fibo (2*k+1)+fibo (2*k+2) := by rw [fibo]
    have f3 : fibo (2*k+2+2) = fibo (2*k+2)+fibo (2*k+1+2) := by rw [fibo]
    simp only [alternating,cost]
    rw [ih.1,ih.2]
    have e1 : 2*(k+1)+2=2*k+2+2 := by omega
    have e2 : 2*(k+1)+1=2*k+1+2 := by omega
    rw [e1,e2]
    omega

end MiddleBand.LinearPrice
