import Mathlib
namespace MatchingRectangleFloor.Mismatch
open Finset
variable {V I : Type} [Fintype I] [Fintype V] [DecidableEq V]
def Side (a : V→V) (x : V→Bool) := ∀ v,x (a v)= !(x v)
abbrev Sides (a b : V→V) := {x : V→Bool // Side a x} × {y : V→Bool // Side b y}
def encode {a b : V→V} (c : Sides a b) : V→Bool := fun v => xor (c.1.val v) (c.2.val v)
def support (m : V→Bool) := univ.filter (fun v => m v=true)
def flipOf (e : I×Bool ≃ V) (v : V) : V := e ((e.symm v).1,!(e.symm v).2)
theorem flipOf_twice (e : I×Bool ≃ V) (v : V) : flipOf e (flipOf e v)=v := by simp [flipOf]

def sideBits (e : I×Bool ≃ V) : {x : V→Bool // Side (flipOf e) x} ≃ (I→Bool) where
  toFun x i := x.val (e (i,false))
  invFun f := ⟨fun v => xor (e.symm v).2 (f (e.symm v).1),by
    intro v
    simp only [flipOf,Equiv.symm_apply_apply]
    cases (e.symm v).2 <;> cases f (e.symm v).1 <;> rfl⟩
  left_inv x := by
    apply Subtype.ext
    funext v
    obtain ⟨⟨i,b⟩,rfl⟩ := e.surjective v
    change xor (e.symm (e (i,b))).2 (x.val (e ((e.symm (e (i,b))).1,false)))=x.val (e (i,b))
    rw [Equiv.symm_apply_apply]
    cases b
    · simp
    · have h := x.property (e (i,false))
      simpa [flipOf] using h.symm
  right_inv f := by funext i;simp

end MatchingRectangleFloor.Mismatch
namespace MatchingRectangleFloor.GroundPhase
open Finset Mismatch
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
def bit (a b : Bool) : ℚ := if a && b then -1 else 1
def ch (a b : V→Bool) : ℚ := ∏v,bit (a v) (b v)
def add (a b : V→Bool) := fun v => xor (a v) (b v)
theorem bit_sym (x y : Bool) : bit x y=bit y x := by cases x <;> cases y <;> rfl
theorem bit_mul (x y z : Bool) : bit (xor x y) z=bit x z*bit y z := by
  cases x <;> cases y <;> cases z <;> norm_num [bit]
theorem sw (a b : V→Bool) : ch a b=ch b a := by unfold ch;simp only [bit_sym]
theorem linear (a b c : V→Bool) : ch (add a b) c=ch a c*ch b c := by
  simp only [ch,add,bit_mul,prod_mul_distrib]
theorem linear_right (a b c : V→Bool) : ch a (add b c)=ch a b*ch a c := by
  rw [sw a _,linear,sw b a,sw c a]

def translate (h : I→Bool) : (I→Bool)≃(I→Bool) where
  toFun x := add x h
  invFun x := add x h
  left_inv x := by funext i;change xor (xor (x i) (h i)) (h i)=x i;cases x i <;> cases h i <;> rfl
  right_inv x := by funext i;change xor (xor (x i) (h i)) (h i)=x i;cases x i <;> cases h i <;> rfl

def response (F : (I→Bool)→(I→Bool)→ℚ) (a b : I→Bool) : ℚ :=
  ∑p : (I→Bool)×(I→Bool),ch a p.1*ch b p.2*F p.1 p.2

theorem flipped (F : (I→Bool)→(I→Bool)→ℚ) (a b h k : I→Bool) :
    response (fun x y => F (add x h) (add y k)) a b =
      ch a h*ch b k*response F a b := by
  let E := (translate h).prodCongr (translate k)
  let G := fun p : (I→Bool)×(I→Bool) => ch a p.1*ch b p.2*F (add p.1 h) (add p.2 k)
  have tr (x h : I→Bool) : add (add x h) h=x := (translate h).left_inv x
  have mv : (∑p,G p)=∑p,G (E p) := (Fintype.sum_equiv E _ _ (fun _ => rfl)).symm
  change (∑p,G p)=_
  rw [mv,response,mul_sum]
  apply sum_congr rfl;intro p _
  change ch a (add p.1 h)*ch b (add p.2 k)*F (add (add p.1 h) h) (add (add p.2 k) k)=_
  rw [tr,tr,linear_right,linear_right]
  ring

end MatchingRectangleFloor.GroundPhase
namespace MatchingRectangleFloor.GroundPhase
open Finset Mismatch
open scoped Classical
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
def switches (h : I→Bool) : I×Bool≃I×Bool where
  toFun z := (z.1,xor z.2 (h z.1))
  invFun z := (z.1,xor z.2 (h z.1))
  left_inv := by rintro ⟨i,b⟩;change (i,xor (xor b (h i)) (h i))=(i,b);cases b <;> cases h i <;> rfl
  right_inv := by rintro ⟨i,b⟩;change (i,xor (xor b (h i)) (h i))=(i,b);cases b <;> cases h i <;> rfl
def oriented (q : I×Bool≃V) (h : I→Bool) := (switches h).trans q

theorem same_mates (q : I×Bool≃V) (h : I→Bool) : flipOf (oriented q h)=flipOf q := by
  funext v
  obtain ⟨⟨i,b⟩,rfl⟩ := q.surjective v
  change q ((switches h) (((switches h).symm (q.symm (q (i,b)))).1,!(((switches h).symm (q.symm (q (i,b)))).2))) =
    q ((q.symm (q (i,b))).1,!(q.symm (q (i,b))).2)
  rw [Equiv.symm_apply_apply]
  change q (i,xor (!(xor b (h i))) (h i))=q (i,!b)
  cases b <;> cases h i <;> rfl

theorem side_oriented (q : I×Bool≃V) (h x : I→Bool) :
    ((sideBits (oriented q h)).symm x).val=((sideBits q).symm (add x h)).val := by
  funext v
  obtain ⟨⟨i,b⟩,rfl⟩ := q.surjective v
  change xor (((switches h).symm (q.symm (q (i,b)))).2) (x (((switches h).symm (q.symm (q (i,b)))).1))=
    xor (q.symm (q (i,b))).2 ((add x h) (q.symm (q (i,b))).1)
  rw [Equiv.symm_apply_apply]
  change xor (xor b (h i)) (x i)=xor b (xor (x i) (h i))
  cases b <;> cases x i <;> cases h i <;> rfl

def rawKernel (t : ℕ→ℚ) (q r : I×Bool≃V) (x y : I→Bool) : ℚ :=
  t (support (encode ((sideBits q).symm x,(sideBits r).symm y))).card

theorem physical_flipped (t : ℕ→ℚ) (q r : I×Bool≃V) (a b h k : I→Bool) :
    response (rawKernel t (oriented q h) (oriented r k)) a b =
       ch a h*ch b k*response (rawKernel t q r) a b := by
  rw [←flipped]
  congr 1
  funext x y
  change t (support (fun v => xor (((sideBits (oriented q h)).symm x).val v) (((sideBits (oriented r k)).symm y).val v))).card = _
  rw [side_oriented,side_oriented]
  rfl

theorem relabeled_kernel (t : ℕ→ℚ) (q r : I×Bool≃V) (p : Equiv.Perm V) :
    rawKernel t (q.trans p) (r.trans p) = rawKernel t q r := by
  funext x y
  let m := encode ((sideBits q).symm x,(sideBits r).symm y)
  have fm : encode ((sideBits (q.trans p)).symm x,(sideBits (r.trans p)).symm y) = fun v => m (p.symm v) := rfl
  have masks : support (fun v => m (p.symm v))=(support m).map p.toEmbedding := by ext v;simp [support]
  simp only [rawKernel,fm,masks,card_map] <;> rfl

/-- Every orientation experiment is an honest bijection of physical relabelings. -/
def permuteRows (q r : I×Bool≃V) (h k : I→Bool) : Equiv.Perm (Equiv.Perm V) where
  toFun p := ((q.symm.trans (oriented q h)).trans p).trans (r.symm.trans (oriented r k)).symm
  invFun p := (((q.symm.trans (oriented q h)).symm).trans p).trans (r.symm.trans (oriented r k))
  left_inv p := by ext v;simp
  right_inv p := by ext v;simp

theorem physical_row_action (t : ℕ→ℚ) (q r : I×Bool≃V) (a b h k : I→Bool) (p : Equiv.Perm V) :
    response (rawKernel t (q.trans (permuteRows q r h k p)) r) a b =
      ch a h*ch b k*response (rawKernel t (q.trans p) r) a b := by
  let B := r.symm.trans (oriented r k)
  have left : q.trans (permuteRows q r h k p)=(oriented (q.trans p) h).trans B.symm := by ext v;simp [permuteRows,oriented,B]
  have right : (oriented r k).trans B.symm=r := by ext v;simp [B,oriented]
  calc
    _ = response (rawKernel t ((oriented (q.trans p) h).trans B.symm) ((oriented r k).trans B.symm)) a b := by rw [left,right]
    _ = _ := by rw [relabeled_kernel,physical_flipped]
end MatchingRectangleFloor.GroundPhase
