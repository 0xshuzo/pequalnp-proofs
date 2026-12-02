import PEqualNP.Defs
namespace Geometry17245
set_option maxRecDepth 20000
set_option maxHeartbeats 0
abbrev V := Fin 26
abbrev R := Fin 26
abbrev L := Fin 13
abbrev K := Fin 39
def adj : Array Nat := #[0x416000,0x220a000,0x3104000,0x1882000,0x2c40000,0x1620000,0xb10000,0x588000,0x2c4000,0x162000,0x20b0000,0x1058000,0x82c000,0x20b,0x1105,0x1882,0xc41,0x1620,0xb10,0x588,0x2c4,0x162,0xb1,0x1058,0x82c,0x416]
def G (u v : V) := ((adj[u.val]?).getD 0).testBit v.val = true
instance (u v : V) : Decidable (G u v) := by unfold G; infer_instance
def members (m : Nat) : Finset V := Finset.univ.filter fun x => m.testBit x.val
end Geometry17245
namespace Mixed17245
open Geometry17245
def nbr (v : V) := Finset.univ.filter fun i => G v i

def Data (Z T U H : Finset V) (A : V → Finset V) : Prop :=
  H ⊆ T ∧ (∀i∈Z,i∉U → (∃a∈T,G i a) ∧ ∀ f∈H,∃a∈A f,G i a) ∧
  ∀ f∈H, (∀ a∈A f,∀ b∈A f,¬G a b) ∧ T.erase f ⊆ A f ∧ ∃ a∈A f,G f a
def every (S : Finset V) (f : V → Bool) : Bool :=
  (List.finRange 26).all fun i => if i∈S then f i else true
def someIn (S : Finset V) (f : V → Bool) : Bool :=
  (List.finRange 26).any fun i => decide (i∈S) && f i
theorem every_true (S : Finset V) (f : V → Bool) :
    every S f=true ↔ ∀i∈S,f i=true := by
  simp [every,List.all_eq_true]
  constructor
  · intro h i hi
    exact (h i).resolve_left (not_not_intro hi)
  · intro h i
    by_cases hi : i∈S
    · exact Or.inr (h i hi)
    · exact Or.inl hi
theorem someIn_true (S : Finset V) (f : V → Bool) :
    someIn S f=true ↔ ∃i∈S,f i=true := by
  simp [someIn,List.any_eq_true]

def verifies (Z T U H : Finset V) (A : V → Finset V) : Bool :=
  every H (fun f => decide (f∈T)) &&
  (every Z (fun i => if i∈U then true else
    someIn T (fun a => decide (G i a)) &&
    every H (fun f => someIn (A f) (fun a => decide (G i a)))) &&
   every H (fun f => every (A f) (fun a => every (A f) (fun b => !(decide (G a b)))) &&
     (every (T.erase f) (fun a => decide (a∈A f)) && someIn (A f) (fun a => decide (G f a)))))

theorem verifies_sound {Z T U H : Finset V} {A : V → Finset V} (h : verifies Z T U H A = true) :
    Data Z T U H A := by
  simp only [verifies,Bool.and_eq_true,every_true,someIn_true] at h
  obtain ⟨sub,cover,expose⟩ := h
  refine ⟨fun i hi => of_decide_eq_true (sub i hi),?_,?_⟩
  · intro i hi hu
    have h0 := cover i hi
    simp only [hu,if_false,Bool.and_eq_true,every_true,someIn_true,decide_eq_true_eq] at h0
    exact h0
  · intro f hf
    have h0 := expose f hf
    simp at h0
    refine ⟨h0.1,?_,h0.2.2⟩
    intro v hv
    obtain ⟨hne,ht⟩ := Finset.mem_erase.mp hv
    exact h0.2.1 v hne ht

end Mixed17245
namespace Exposure17245
open Geometry17245
def lines : Finset V := Finset.univ.filter fun (i : V) => (13 : Nat) ≤ i.val
end Exposure17245
namespace Mirror18948
open Geometry17245
def lines : Finset V := Finset.univ.filter fun (i : V) => i.val < (13 : Nat)
end Mirror18948
namespace Price18948
open Geometry17245 Mixed17245
def CompPrice (I T L : Finset V) (r m : Nat) :=
  ∀ Q∈(I∩L).powerset,Q.card≤r → m≤∑ z∈((I∩L)\Q),((nbr z∩T).card-1)
def GoodPrice (I T : Finset V) (r m : Nat) := (∃ z∈I,m+1≤(nbr z∩T).card) ∨
    CompPrice I T Exposure17245.lines r m ∨ CompPrice I T Mirror18948.lines r m

end Price18948
namespace CellTable18948
open Geometry17245 Mixed17245 Price18948
structure Row where
  im : Nat
  tm : Nat
  um : Nat
  hm : Nat
  am : Array Nat
  r : Nat
  ex : Nat
  m : Nat
def I (v : Row) := members v.im
def T (v : Row) := members v.tm
def U (v : Row) := members v.um
def H (v : Row) := members v.hm
def A (v : Row) (i : V) := members ((v.am[i.val]?).getD 0)
def Valid (v : Row) := Data (I v) (T v) (U v) (H v) (A v) ∧ v.ex≤((I v)\(U v)).card+(H v).card ∧ GoodPrice (I v) (T v) v.r v.m
def Blocks (v : Row) := 48+(I v).card+(T v).card+((T v)\(I v)).card < 51+v.r+v.ex+v.m
lemma emptyAllowed {I T L : Finset V} {m : Nat} (h : m≤∑ z∈(I∩L),((nbr z∩T).card-1)) : CompPrice I T L 0 m := by
  intro Q hQ c
  have eq : Q=∅ := Finset.card_eq_zero.mp (by omega)
  simpa only [eq,Finset.sdiff_empty] using h
lemma noFee {I T : Finset V} (r : Nat) : GoodPrice I T r 0 := Or.inr (Or.inl (fun _ _ _=>Nat.zero_le _))
end CellTable18948
namespace Grant18948.Budget
open Geometry17245 CellTable18948
def hits {α : Type} (R : Finset α) (W : α→Finset V) (T : Finset V) :=
  (R.filter (fun u=>(W u∩T).Nonempty)).card

structure System {α : Type} [DecidableEq α] (R : Finset α) (W : α→Finset V) (Z : Finset V) (k r : Nat) : Prop where
  size : R.card+51+r=k+Z.card
  prices : ∀ v, Valid v → Z=I v → r=v.r →
    v.ex+v.m≤(T v).card+((T v)\Z).card+hits R W (T v) ∧
    ∀ u, v.ex+((W u∩T v).card-1)≤(T v).card+((T v)\Z).card+hits R W (T v)

end Grant18948.Budget
namespace Grant18948.Budget
open Geometry17245 Mixed17245 CellTable18948 Price18948
abbrev Z0 := members 0x2004
abbrev p : V := 2
abbrev l : V := 13
theorem Z0_pair : Z0={p,l} := by decide +kernel
theorem local_disjoint : Disjoint (nbr p) (nbr l) ∧ Disjoint (nbr p) Z0 ∧ Disjoint (nbr l) Z0 := by decide +kernel
def meet (z : V) (T : Finset V) := nbr z ∩ T
def mark (z : V) (T : Finset V) : Nat := if (meet z T).Nonempty then 1 else 0
theorem mark_add (z : V) (T : Finset V) :
    mark z T+((meet z T).card-1)=(meet z T).card := by
  by_cases h : (meet z T).Nonempty
  · have := Finset.card_pos.mpr h
    simp only [mark,h,if_true]
    omega
  · rw [mark,if_neg h,Finset.not_nonempty_iff_eq_empty.mp h]
    rfl
theorem price_union (T : Finset V) : (meet p T).card+(meet l T).card≤(T\Z0).card := by
  have dis := local_disjoint
  have di : Disjoint (meet p T) (meet l T) := dis.1.mono Finset.inter_subset_left Finset.inter_subset_left
  rw [←Finset.card_union_of_disjoint di]
  apply Finset.card_le_card
  intro i hi
  rcases Finset.mem_union.mp hi with a|b
  · obtain ⟨z,t⟩:=Finset.mem_inter.mp a
    exact Finset.mem_sdiff.mpr ⟨t,Finset.disjoint_left.mp dis.2.1 z⟩
  · obtain ⟨z,t⟩:=Finset.mem_inter.mp b
    exact Finset.mem_sdiff.mpr ⟨t,Finset.disjoint_left.mp dis.2.2 z⟩

theorem hits_price {T U H : Finset V} {A : V→Finset V} (data : Data Z0 T U H A) :
    (Z0\U).card≤mark p T+mark l T := by
  have sub : Z0\U⊆Z0.filter (fun z=>(meet z T).Nonempty) := by
    intro z hz
    obtain ⟨hi,hu⟩:=Finset.mem_sdiff.mp hz
    obtain ⟨a,at',edge⟩:=(data.2.1 z hi hu).1
    exact Finset.mem_filter.mpr ⟨hi,a,Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,edge⟩,at'⟩⟩
  have bound:=Finset.card_le_card sub
  rw [Z0_pair,Finset.card_filter,Finset.sum_insert (by decide : p∉({l} : Finset V)),Finset.sum_singleton] at bound
  rw [Z0_pair]
  exact bound

theorem merge_price {T : Finset V} {m : Nat} (data : GoodPrice Z0 T 0 m) :
    m≤((meet p T).card-1)+((meet l T).card-1) := by
  rcases data with ⟨z,hz,cover⟩|front|back
  · rw [Z0_pair] at hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl <;> unfold meet <;> omega
  · have c:=front ∅ (Finset.mem_powerset.mpr (Finset.empty_subset _)) (by simp)
    rw [Finset.sdiff_empty,show Z0∩Exposure17245.lines={l} by decide +kernel,Finset.sum_singleton] at c
    unfold meet
    omega
  · have c:=back ∅ (Finset.mem_powerset.mpr (Finset.empty_subset _)) (by simp)
    rw [Finset.sdiff_empty,show Z0∩Mirror18948.lines={p} by decide +kernel,Finset.sum_singleton] at c
    unfold meet
    omega

/-- All valid cut inequalities simultaneously permit k=49 in the budget relaxation. -/
theorem allCutsAt49 : System (∅ : Finset _root_.Unit) (fun _=>∅) Z0 49 0 := by
  constructor
  · rw [Z0_pair]
    decide +kernel
  · intro v valid z zr
    obtain ⟨data,ex,mer⟩:=valid
    rw [←z] at data ex mer
    rw [←zr] at mer
    have ep:=hits_price data
    have mp:=merge_price mer
    have sz:=price_union (T v)
    have h1:=mark_add p (T v)
    have h2:=mark_add l (T v)
    have ht:=Finset.card_le_card data.1
    have bound : v.ex+v.m≤(T v).card+((T v)\Z0).card := by omega
    simpa [hits] using And.intro bound (fun (_ : _root_.Unit) => (show v.ex≤(T v).card+((T v)\Z0).card by omega))
end Grant18948.Budget
