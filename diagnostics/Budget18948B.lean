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
namespace PEqualNP.Outside.L_meta_18948.SixSupport

abbrev V := Fin 26
structure Row where
  sites : List V
  delta : Nat
  ex : Nat
deriving DecidableEq

def tests : List Row := [⟨[0,1],2,5⟩,
  ⟨[0,12],2,5⟩,
  ⟨[1,12],2,5⟩,
  ⟨[0,1,12],3,6⟩,
  ⟨[21],1,3⟩,
  ⟨[1,21],2,6⟩,
  ⟨[0,12,21],3,8⟩,
  ⟨[22],1,3⟩,
  ⟨[0,22],2,6⟩,
  ⟨[12,21,22],3,8⟩,
  ⟨[23],1,3⟩,
  ⟨[12,23],2,6⟩,
  ⟨[0,21,23],3,8⟩,
  ⟨[1,22,23],3,8⟩]

def one (b : Bool) : Nat := if b then 1 else 0
abbrev hit (a b c : Nat) : Nat := (if 0<a then 1 else 0)+(if 0<b then 1 else 0)+(if 0<c then 1 else 0)
abbrev good (n d e a b c : Nat) : Prop :=
  d ≤ hit a b c ∧ e+(a-1)≤2*n+hit a b c ∧ e+(b-1)≤2*n+hit a b c ∧ e+(c-1)≤2*n+hit a b c

def count (W : Finset V) (xs : List V) : Nat := (W ∩ xs.toFinset).card

end PEqualNP.Outside.L_meta_18948.SixSupport
namespace Grant18948.Budget
open Geometry17245 CellTable18948
open PEqualNP.Outside.L_meta_18948
def hits {α : Type} (R : Finset α) (W : α→Finset V) (T : Finset V) :=
  (R.filter (fun u=>(W u∩T).Nonempty)).card

lemma triple {α : Type} [DecidableEq α] (R : Finset α) (h : R.card=3) :
    ∃ a b c : α,a≠b ∧ a≠c ∧ b≠c ∧ R={a,b,c} := by
  obtain ⟨a,ha⟩:=Finset.card_pos.mp (show 0<R.card by omega)
  have hc : (R.erase a).card=2 := by rw [Finset.card_erase_of_mem ha,h]
  obtain ⟨b,c,hbc,he⟩:=Finset.card_eq_two.mp hc
  have nm : a∉({b,c} : Finset α) := he ▸ Finset.notMem_erase a R
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at nm
  refine ⟨a,b,c,nm.1,nm.2,hbc,?_⟩
  rw [←he,Finset.insert_erase ha]

lemma hits_three {α : Type} [DecidableEq α] (W : α→Finset V) (T : Finset V) {a b c : α}
    (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    hits {a,b,c} W T=SixSupport.hit (W a∩T).card (W b∩T).card (W c∩T).card := by
  unfold hits
  rw [Finset.card_filter]
  have noA : a∉({b,c} : Finset α) := by simp [ab,ac]
  have noB : b∉({c} : Finset α) := by simp [bc]
  rw [Finset.sum_insert noA,Finset.sum_insert noB,Finset.sum_singleton]
  simp only [SixSupport.hit,Finset.card_pos,Nat.add_assoc]

structure System {α : Type} [DecidableEq α] (R : Finset α) (W : α→Finset V) (Z : Finset V) (k r : Nat) : Prop where
  size : R.card+51+r=k+Z.card
  prices : ∀ v, Valid v → Z=I v → r=v.r →
    v.ex+v.m≤(T v).card+((T v)\Z).card+hits R W (T v) ∧
    ∀ u, v.ex+((W u∩T v).card-1)≤(T v).card+((T v)\Z).card+hits R W (T v)

variable {α : Type} [DecidableEq α] {R : Finset α} {W : α→Finset V} {Z : Finset V} {k r : Nat}

theorem standard (S : System R W Z k r) {v : Row}
    (valid : Valid v) (bad : Blocks v) (hi : Z=I v) (zero : r=v.r) : 49≤k := by
  have lower:=(S.prices v valid hi zero).1
  have upper : hits R W (T v)≤R.card := Finset.card_filter_le _ _
  have eq:=S.size
  rw [hi] at lower eq
  rw [zero] at eq
  unfold Blocks at bad
  omega

theorem singleRow (S : System R W Z k r) {a b c : α} (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (er : R={a,b,c}) (v : Row) (s : SixSupport.Row) (valid : Valid v)
    (hi : Z=I v) (zero : r=v.r) (sites : T v=s.sites.toFinset)
    (n : (T v).card=s.sites.length) (n' : ((T v)\I v).card=s.sites.length)
    (ex : v.ex=s.ex) (del : s.delta+2*s.sites.length≤v.ex+v.m) :
    SixSupport.good s.sites.length s.delta s.ex (SixSupport.count (W a) s.sites)
      (SixSupport.count (W b) s.sites) (SixSupport.count (W c) s.sites) := by
  obtain ⟨p,q⟩:=S.prices v valid hi zero
  have qa:=q a
  have qb:=q b
  have qc:=q c
  rw [hi,n,n',er,hits_three W _ ab ac bc] at p qa qb qc
  unfold SixSupport.good SixSupport.count
  rw [←sites,←ex]
  exact ⟨by omega,by omega,by omega,by omega⟩
end Grant18948.Budget
