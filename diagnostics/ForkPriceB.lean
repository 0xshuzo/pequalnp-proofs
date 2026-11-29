import PEqualNP.Defs

namespace ForkPrice9743

inductive Shape where
  | free | plus | minus | cutAnd | cutOr
  deriving DecidableEq
instance : Fintype Shape where
  elems := {.free, .plus, .minus, .cutAnd, .cutOr}
  complete x := by cases x <;> decide
inductive Table where
  | zero | one | pos | neg | both | either
  deriving DecidableEq
instance : Fintype Table where
  elems := {.zero, .one, .pos, .neg, .both, .either}
  complete x := by cases x <;> decide
def eval : Table → Bool → Bool → Bool
  | .zero,_,_ => false
  | .one,_,_ => true
  | .pos,p,_ => p
  | .neg,_,n => n
  | .both,p,n => p && n
  | .either,p,n => p || n
def op (o a b : Bool) := if o then a || b else a && b
def allowed : Shape → Table → Bool
  | _,.zero | _,.one => true
  | .plus,.pos | .minus,.neg => true
  | .cutAnd,.pos | .cutAnd,.neg | .cutAnd,.both => true
  | .cutOr,.pos | .cutOr,.neg | .cutOr,.either => true
  | _,_ => false
def merge (o : Bool) : Shape → Shape → Option Shape
  | .free,s | s,.free => some s
  | .plus,.plus => some .plus
  | .minus,.minus => some .minus
  | .plus,.minus | .minus,.plus => some (if o then .cutOr else .cutAnd)
  | _,_ => none
def replacement : Shape → Bool
  | .cutOr => true
  | _ => false
set_option maxHeartbeats 2000000 in
theorem gateTable : ∀ o a b c u v, merge o a b=some c →
    allowed a u=true → allowed b v=true →
    ∃ w, allowed c w=true ∧ ∀ p n, eval w p n=op o (eval u p n) (eval v p n) := by
  decide +kernel

def leftFee : Shape → Nat
  | .free | .minus => 0
  | _ => 1
def rightFee : Shape → Nat
  | .free | .plus => 0
  | _ => 1
theorem joinFee : ∀ (o : Bool) (a b : Shape), leftFee a + leftFee b ≤ 1 →
    rightFee a + rightFee b ≤ 1 → ∃ s, merge o a b = some s ∧
    leftFee s = leftFee a + leftFee b ∧ rightFee s = rightFee a + rightFee b := by decide +kernel

inductive Branch (W : Type) where
  | one | two | other (w : W) | gate (op : Bool) (l r : Branch W)
def occurrences {W} (b : Bool) : Branch W → Nat
  | .one => if b then 0 else 1
  | .two => if b then 1 else 0
  | .other _ => 0
  | .gate _ l r => occurrences b l + occurrences b r
def val {W} (x : W → Bool) (p q : Bool) : Branch W → Bool
  | .one => p
  | .two => q
  | .other w => x w
  | .gate t l r => op t (val x p q l) (val x p q r)
theorem twoReads {W} (f : Branch W) (lone : occurrences false f ≤ 1) (ltwo : occurrences true f ≤ 1) :
    ∃ s, leftFee s = occurrences false f ∧ rightFee s = occurrences true f ∧
      ∀ x : W → Bool, ∃ u, allowed s u = true ∧ ∀ p q, val x p q f = eval u p q := by
  induction f with
  | one => exact ⟨.plus,rfl,rfl,fun _ => ⟨.pos,rfl,fun _ _ => rfl⟩⟩
  | two => exact ⟨.minus,rfl,rfl,fun _ => ⟨.neg,rfl,fun _ _ => rfl⟩⟩
  | other w =>
    refine ⟨.free,rfl,rfl,?_⟩
    intro x
    cases h : x w
    · exact ⟨.zero,rfl,fun _ _ => h⟩
    · exact ⟨.one,rfl,fun _ _ => h⟩
  | gate o l r il ir =>
    simp only [occurrences] at lone ltwo ⊢
    obtain ⟨a,al,ar,au⟩ := il (by omega) (by omega)
    obtain ⟨b,bl,br,bu⟩ := ir (by omega) (by omega)
    obtain ⟨s,hs,lfee,rfee⟩ := joinFee o a b (by omega) (by omega)
    refine ⟨s,by omega,by omega,?_⟩
    intro x
    obtain ⟨u,hu,eu⟩ := au x
    obtain ⟨v,hv,ev⟩ := bu x
    obtain ⟨w,hw,ew⟩ := gateTable o a b s u v hs hu hv
    exact ⟨w,hw,fun p q => by simp only [val,eu,ev,ew]⟩

def cut (h : Bool → Bool) (u : Table) (v : Bool) :=
   h (eval u v v) = v ∧ h (eval u false true) = !v ∧ h (eval u true false) = !v
def unary (a b : Bool) (q : Bool) : Bool := if q then b else a
instance (h : Bool → Bool) (u : Table) (v : Bool) : Decidable (cut h u v) := by unfold cut; infer_instance
set_option maxHeartbeats 1000000 in
theorem noSwitch : ∀ (s : Shape) (u v : Table) (a b c d : Bool),
    (a = true → b = true) → (c = true → d = true) → allowed s u = true → allowed s v = true →
    cut (unary a b) u true → cut (unary c d) v false → False := by decide +kernel
theorem unaryEta (h : Bool → Bool) : unary (h false) (h true) = h := by
  funext q
  cases q <;> rfl
theorem cannotSwitch (s : Shape) (u v : Table) (h g : Bool → Bool)
    (mh : h false = true → h true = true) (mg : g false = true → g true = true)
    (hu : allowed s u = true) (hv : allowed s v = true) : cut h u true → cut g v false → False := by
  simpa only [unaryEta] using noSwitch s u v (h false) (h true) (g false) (g true) mh mg hu hv

theorem separate {W} (f : Branch W) (one : occurrences false f ≤ 1) (two : occurrences true f ≤ 1)
    (x y : W → Bool) (h g : Bool → Bool) (mh : h false = true → h true = true) (mg : g false = true → g true = true)
    (hit : h (val x true true f) = true)
    (miss₁ : h (val x false true f) = false) (miss₂ : h (val x true false f) = false)
    (miss : g (val y false false f) = false)
    (hit₁ : g (val y false true f) = true) (hit₂ : g (val y true false f) = true) : False := by
  obtain ⟨s,_,_,prices⟩ := twoReads f one two
  obtain ⟨u,hu,eu⟩ := prices x
  obtain ⟨v,hv,ev⟩ := prices y
  apply cannotSwitch s u v h g mh mg hu hv
  · exact ⟨by rwa [←eu], by rwa [←eu], by rwa [←eu]⟩
  · exact ⟨by rwa [←ev], by rwa [←ev], by rwa [←ev]⟩
end ForkPrice9743
