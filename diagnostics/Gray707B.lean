import PEqualNP.Defs
namespace PEqualNP.Outside.Gray707
open Finset

def expo (a b : Bool) : Int := if a then (if b then 2 else 3) else if b then 1 else 0
def positive (a b c d : Bool) : Bool := decide ((expo c d-expo a b)%4 ≠ 3)
def inc (s a c : Bool) : Int := if a=c then 0 else if s then 1 else -1

theorem coefficients (a b c d : Bool) :
  let h:=positive a b c d
  let r:=expo c d-expo a b
  let p:=inc h a c
  let q:=inc h b d
  r = p+q+((r-p-q)/4)*4 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def signed {G : Type} [Neg G] (b : Bool) (z : G) : G := if b then z else -z

theorem localDelta {G : Type} [AddCommGroup G] (g : G) (tors : (4:Int) • g=0)
    (a b c d : Bool) :
    expo c d • g - expo a b • g =
    (if a=c then 0 else signed (positive a b c d) g) +
    (if b=d then 0 else signed (positive a b c d) g) := by
  rw [sub_eq_add_neg,←sub_zsmul]
  have cf:=coefficients a b c d
  dsimp only at cf
  conv_lhs => rw [cf]
  rw [add_zsmul,add_zsmul,mul_zsmul,tors,zsmul_zero,add_zero]
  by_cases ha : a=c <;> by_cases hb : b=d <;> cases hs : positive a b c d <;>
    simp [inc,signed,ha,hb,hs]

section
variable {F G : Type} [Fintype F] [DecidableEq F] [AddCommGroup G]

def bit (S : Finset (F × Bool)) (e : F × Bool) : Bool := decide (e∈S)
def sign (A B : Finset (F × Bool)) (x : F) :=
  positive (bit A (x,false)) (bit A (x,true)) (bit B (x,false)) (bit B (x,true))
def changed (A B : Finset (F × Bool)) : Finset (F × Bool) :=
  univ.filter (fun e=> bit A e ≠bit B e)
def score (P : F→G) (A : Finset (F × Bool)) : G :=
  ∑ x:F,expo (bit A (x,false)) (bit A (x,true)) • P x

theorem total (P : F→G) (tors : ∀ x,(4:Int) • P x=0) (A B : Finset (F × Bool)) :
    score P B-score P A = ∑ e∈changed A B,signed (sign A B e.1) (P e.1) := by
  let H : F×Bool→G := fun e=>if bit A e=bit B e then 0 else signed (sign A B e.1) (P e.1)
  calc
    _ = ∑ x:F,(H (x,false)+H (x,true)) := by
      rw [score,score,←sum_sub_distrib]
      apply sum_congr rfl
      intro x _
      exact localDelta (P x) (tors x) _ _ _ _
    _ = ∑ e : F×Bool,H e := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro x _
      have both : (univ : Finset Bool)={false,true} := by decide
      simp [both]
    _ = _ := by simp [changed,Finset.sum_filter,H]

theorem changed_eq (A B : Finset (F × Bool)) : changed A B=(A \ B) ∪ (B \ A) := by
  ext x
  by_cases ha : x∈A <;> by_cases hb : x∈B <;> simp [changed,bit,ha,hb]

theorem changed_card (A B : Finset (F × Bool)) : (changed A B).card=(A \ B).card+(B \ A).card := by
  rw [changed_eq,card_union_of_disjoint]
  exact disjoint_left.mpr (fun _ h k=>(mem_sdiff.mp h).2 (mem_sdiff.mp k).1)

def half (z : ZMod 4) : Bool := decide (z=0 ∨ z=1)
theorem halfNe : ∀ a b : ZMod 4, half a=half b → b-a ≠ 2 := by decide

def color (P : F→G) (A : Finset (F × Bool)) : Bool × G :=
  (half (score (fun _=>(1 : ZMod 4)) A),score P A)

theorem separated (P : F→G) (tors : ∀ x,(4:Int) • P x=0)
    (reject : ∀ s : F→Bool, ∀ X : Finset (F×Bool), X.card=2 ∨ X.card=4 →
      (∑ e∈X,signed (s e.1) (P e.1))=0 →
      (∑ e∈X,signed (s e.1) (1:ZMod 4))≠2 → False)
    (A B : Finset (F×Bool)) (par : A.card %2=B.card %2) (ne : A≠B)
    (hc : color P A=color P B) : 6 ≤ (A \ B).card+(B \ A).card := by
  classical
  let I:=A∩B
  have h1 : (A \ B).card+I.card=A.card := by
    have h:=card_sdiff_add_card_eq_card (inter_subset_left : I⊆A)
    have eq : A \ I=A \ B := by ext i; simp [I] <;> tauto
    rwa [eq] at h
  have h2 : (B \ A).card+I.card=B.card := by
    have h:=card_sdiff_add_card_eq_card (inter_subset_right : I⊆B)
    have eq : B \ I=B \ A := by ext i; simp [I] <;> tauto
    rwa [eq] at h
  have nz : (A \ B).card+(B \ A).card ≠0 := by
    intro z
    have za : (A \ B).card=0 := by omega
    have zb : (B \ A).card=0 := by omega
    exact ne (Subset.antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp za))
      (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp zb)))
  by_contra bad
  have sm : (changed A B).card=2 ∨ (changed A B).card=4 := by rw [changed_card];omega
  apply reject (sign A B) (changed A B) sm
  · rw [←total P tors]
    exact sub_eq_zero.mpr (congrArg Prod.snd hc).symm
  · rw [←total (fun _=>(1:ZMod 4)) (fun _=>by decide)]
    exact halfNe _ _ (congrArg Prod.fst hc)

end
end PEqualNP.Outside.Gray707
