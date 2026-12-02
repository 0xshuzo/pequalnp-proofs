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
def row0 : Row := ⟨0x0,0x0,0x0,0x0,#[],0,0,0⟩
def row1 : Row := ⟨0x0,0x0,0x0,0x0,#[],1,0,0⟩
def row2 : Row := ⟨0x0,0x0,0x0,0x0,#[],2,0,0⟩
def row3 : Row := ⟨0x1,0x0,0x1,0x0,#[],0,0,0⟩
def row4 : Row := ⟨0x1,0x0,0x1,0x0,#[],1,0,0⟩
def row5 : Row := ⟨0x1,0x0,0x1,0x0,#[],2,0,0⟩
def row6 : Row := ⟨0x3,0x2000,0x0,0x2000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200],0,3,0⟩
def row7 : Row := ⟨0x3,0x2000,0x0,0x2000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200],1,3,0⟩
def row8 : Row := ⟨0x3,0x2000,0x0,0x2000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200],2,3,0⟩
def row9 : Row := ⟨0x7,0x2006000,0x0,0x2006000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1f4e400],0,6,3⟩
def row10 : Row := ⟨0x7,0x6000,0x0,0x6000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100],1,5,1⟩
def row11 : Row := ⟨0x7,0x6000,0x0,0x6000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100],2,5,1⟩
def row12 : Row := ⟨0xb,0x2000,0x0,0x2000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200],0,4,0⟩
def row13 : Row := ⟨0xb,0x2000,0x0,0x2000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200],1,4,0⟩
def row14 : Row := ⟨0xb,0x2000,0x0,0x2000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200],2,4,0⟩
def row15 : Row := ⟨0xf,0x3006000,0x0,0x3006000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2fa6800,0x1f4e400],0,8,5⟩
def row16 : Row := ⟨0xf,0x6000,0x0,0x6000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100],1,6,1⟩
def row17 : Row := ⟨0xf,0x6000,0x0,0x6000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100],2,6,1⟩
def row18 : Row := ⟨0x1d,0x3c06000,0x0,0x3c06000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3a76080,0x34ee040,0x2fa6800,0x1f4e400],0,10,8⟩
def row19 : Row := ⟨0x1d,0x3c06000,0x0,0x3c06000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3a76080,0x34ee040,0x2fa6800,0x1f4e400],1,10,6⟩
def row20 : Row := ⟨0x1d,0x406000,0x0,0x406000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3a76080],2,7,2⟩
def row21 : Row := ⟨0x1f,0x3c06000,0x0,0x3c06000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3a76080,0x34ee040,0x2fa6800,0x1f4e400],0,11,9⟩
def row22 : Row := ⟨0x1f,0x3c06000,0x0,0x3c06000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3a76080,0x34ee040,0x2fa6800,0x1f4e400],1,11,7⟩
def row23 : Row := ⟨0x1f,0x406000,0x0,0x406000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3a76080],2,8,2⟩
def row24 : Row := ⟨0x3f,0x3606000,0x0,0x3606000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x37d3000,0x0,0x0,0x0,0x0,0x0,0x0,0x34ee040,0x3a76080,0x0,0x2fa6800,0x1f4e400],0,12,10⟩
def row25 : Row := ⟨0x3f,0x3606000,0x0,0x3606000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x37d3000,0x0,0x0,0x0,0x0,0x0,0x0,0x34ee040,0x3a76080,0x0,0x2fa6800,0x1f4e400],1,12,8⟩
def row26 : Row := ⟨0x3f,0x3402000,0x0,0x3402000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3a76080,0x0,0x2fa6800,0x1f4e400],2,10,4⟩
def row27 : Row := ⟨0x4f,0x1816000,0x0,0x1816000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x0,0x1f4e400,0x0,0x0,0x0,0x0,0x0,0x0,0x13be010,0x29de020],0,10,6⟩
def row28 : Row := ⟨0x4f,0x16000,0x0,0x16000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x0,0x2fa6800],1,8,2⟩
def row29 : Row := ⟨0x4f,0x16000,0x0,0x16000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x0,0x2fa6800],2,8,2⟩
def row30 : Row := ⟨0x5f,0x3e02000,0x0,0x3e02000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3d3a100,0x3a76080,0x37d3000,0x2fa6800,0x1f4e400],0,12,9⟩
def row31 : Row := ⟨0x5f,0x3e02000,0x0,0x3e02000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3d3a100,0x3a76080,0x37d3000,0x2fa6800,0x1f4e400],1,12,7⟩
def row32 : Row := ⟨0x5f,0x416000,0x0,0x416000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x0,0x2fa6800,0x0,0x0,0x0,0x0,0x0,0x3a76080],2,10,3⟩
def row33 : Row := ⟨0x7f,0x3e02000,0x0,0x3e02000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3d3a100,0x3a76080,0x37d3000,0x2fa6800,0x1f4e400],0,13,11⟩
def row34 : Row := ⟨0x7f,0x3e02000,0x0,0x3e02000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3d3a100,0x3a76080,0x37d3000,0x2fa6800,0x1f4e400],1,13,9⟩
def row35 : Row := ⟨0x7f,0x3e02000,0x0,0x3e02000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3d3a100,0x3a76080,0x37d3000,0x2fa6800,0x1f4e400],2,13,7⟩
def row36 : Row := ⟨0xb1,0x400000,0x0,0x0,#[],0,4,0⟩
def row37 : Row := ⟨0xb1,0x400000,0x0,0x0,#[],1,4,0⟩
def row38 : Row := ⟨0xb1,0x400000,0x0,0x0,#[],2,4,0⟩
def row39 : Row := ⟨0xb3,0x260a000,0x0,0x220a000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x37d3000,0x0,0x0,0x0,0x0,0x0,0x3d3a100,0x0,0x0,0x0,0x1f4e400],0,9,7⟩
def row40 : Row := ⟨0xb3,0x220a000,0x0,0x220a000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x37d3000,0x0,0x0,0x0,0x0,0x0,0x3d3a100,0x0,0x0,0x0,0x1f4e400],1,9,3⟩
def row41 : Row := ⟨0xb3,0x220a000,0x0,0x220a000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x37d3000,0x0,0x0,0x0,0x0,0x0,0x3d3a100,0x0,0x0,0x0,0x1f4e400],2,9,3⟩
def row42 : Row := ⟨0xb7,0x250e000,0x0,0x210e000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x277c008,0x3d3a100,0x2fa6800,0x0,0x0,0x0,0x0,0x34ee040,0x0,0x0,0x0,0x0,0x1f4e400],0,11,9⟩
def row43 : Row := ⟨0xb7,0x250e000,0x0,0x210e000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x277c008,0x3d3a100,0x2fa6800,0x0,0x0,0x0,0x0,0x34ee040,0x0,0x0,0x0,0x0,0x1f4e400],1,11,7⟩
def row44 : Row := ⟨0xb7,0x220a000,0x0,0x220a000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x37d3000,0x0,0x0,0x0,0x0,0x0,0x3d3a100,0x0,0x0,0x0,0x1f4e400],2,10,3⟩
def row45 : Row := ⟨0xbf,0x3606000,0x0,0x3206000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x37d3000,0x0,0x0,0x0,0x0,0x0,0x0,0x34ee040,0x0,0x0,0x2fa6800,0x1f4e400],0,12,10⟩
def row46 : Row := ⟨0xbf,0x3606000,0x0,0x3206000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x37d3000,0x0,0x0,0x0,0x0,0x0,0x0,0x34ee040,0x0,0x0,0x2fa6800,0x1f4e400],1,12,8⟩
def row47 : Row := ⟨0xbf,0x1882000,0x0,0x1882000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x0,0x0,0x0,0x0,0x3d3a100,0x0,0x0,0x0,0x37d3000,0x2fa6800],2,11,3⟩
def row48 : Row := ⟨0xcf,0x61a000,0x4,0x61a000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x37d3000,0x1f4e400,0x0,0x0,0x0,0x0,0x3d3a100,0x13be010],0,10,6⟩
def row49 : Row := ⟨0xcf,0x416000,0x0,0x416000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x0,0x2fa6800,0x0,0x0,0x0,0x0,0x0,0x29de020],1,10,3⟩
def row50 : Row := ⟨0xcf,0x416000,0x0,0x416000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x0,0x2fa6800,0x0,0x0,0x0,0x0,0x0,0x29de020],2,10,3⟩
def row51 : Row := ⟨0xdf,0x2c0e000,0x0,0x240e000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x2fa6800,0x0,0x0,0x0,0x0,0x0,0x0,0x29de020,0x0,0x0,0x1f4e400],0,12,9⟩
def row52 : Row := ⟨0xdf,0x2c0e000,0x0,0x240e000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x2fa6800,0x0,0x0,0x0,0x0,0x0,0x0,0x29de020,0x0,0x0,0x1f4e400],1,12,7⟩
def row53 : Row := ⟨0xdf,0x416000,0x0,0x416000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x0,0x2fa6800,0x0,0x0,0x0,0x0,0x0,0x29de020],2,11,3⟩
def row54 : Row := ⟨0xff,0x3e02000,0x0,0x3a02000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3d3a100,0x0,0x37d3000,0x2fa6800,0x1f4e400],0,13,11⟩
def row55 : Row := ⟨0xff,0x3e02000,0x0,0x3a02000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3d3a100,0x0,0x37d3000,0x2fa6800,0x1f4e400],1,13,9⟩
def row56 : Row := ⟨0xff,0x3e02000,0x0,0x3a02000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3d3a100,0x0,0x37d3000,0x2fa6800,0x1f4e400],2,13,7⟩
def row57 : Row := ⟨0x1df,0x3c6000,0x0,0x2c4000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x37d3000,0x0,0x0,0x0,0x2fa6800,0x1f4e400,0x0,0x29de020],0,12,9⟩
def row58 : Row := ⟨0x1df,0x2c4000,0x0,0x2c4000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x37d3000,0x0,0x0,0x0,0x3e9c200,0x1f4e400,0x0,0x29de020],1,12,3⟩
def row59 : Row := ⟨0x1df,0x2c4000,0x0,0x2c4000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x37d3000,0x0,0x0,0x0,0x3e9c200,0x1f4e400,0x0,0x29de020],2,12,3⟩
def row60 : Row := ⟨0x1f3,0x68e000,0x0,0x8e000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0xefa004,0x2fa6800,0x0,0x0,0x0,0x1f4e400],0,11,9⟩
def row61 : Row := ⟨0x1f3,0x658000,0x0,0x58000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x37d3000,0x1f4e400,0x0,0x3e9c200],1,10,6⟩
def row62 : Row := ⟨0x1f3,0x2c4000,0x0,0xc4000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x37d3000,0x0,0x0,0x0,0x3e9c200,0x277c008],2,10,3⟩
def row63 : Row := ⟨0x1f7,0x2746000,0x0,0x2046000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x277c008,0x37d3000,0x0,0x0,0x0,0x2fa6800,0x0,0x0,0x0,0x0,0x0,0x0,0x1f4e400],0,12,13⟩
def row64 : Row := ⟨0x1f7,0x2746000,0x0,0x2046000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x277c008,0x37d3000,0x0,0x0,0x0,0x2fa6800,0x0,0x0,0x0,0x0,0x0,0x0,0x1f4e400],1,12,11⟩
def row65 : Row := ⟨0x1f7,0x3104000,0x0,0x3104000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x37d3000,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x0,0x0,0x2fa6800,0x1f4e400],2,12,3⟩
def row66 : Row := ⟨0x1ff,0x1686000,0x0,0x1086000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x37d3000,0x0,0x0,0x0,0x0,0x1f4e400,0x0,0x0,0x0,0x0,0x2fa6800],0,13,11⟩
def row67 : Row := ⟨0x1ff,0x1686000,0x0,0x1086000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x37d3000,0x0,0x0,0x0,0x0,0x1f4e400,0x0,0x0,0x0,0x0,0x2fa6800],1,13,9⟩
def row68 : Row := ⟨0x1ff,0x1882000,0x0,0x1882000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x0,0x0,0x0,0x0,0x1f4e400,0x0,0x0,0x0,0x37d3000,0x2fa6800],2,13,3⟩
def row69 : Row := ⟨0x2ff,0x3f02000,0x0,0x3a00000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3d3a100,0x0,0x37d3000,0x2fa6800,0x1f4e400],0,13,15⟩
def row70 : Row := ⟨0x2ff,0x3f02000,0x0,0x3a00000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3d3a100,0x0,0x37d3000,0x2fa6800,0x1f4e400],1,13,13⟩
def row71 : Row := ⟨0x2ff,0x3f02000,0x0,0x3a00000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3d3a100,0x0,0x37d3000,0x2fa6800,0x1f4e400],2,13,11⟩
def row72 : Row := ⟨0x3ff,0x7c6000,0x0,0xc4000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x37d3000,0x0,0x0,0x0,0x2fa6800,0x1f4e400],0,13,15⟩
def row73 : Row := ⟨0x3ff,0xfc2000,0x0,0x8c0000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2fa6800,0x1f4e400,0x0,0x0,0x0,0x37d3000],1,13,13⟩
def row74 : Row := ⟨0x3ff,0xfc2000,0x0,0x8c0000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2fa6800,0x1f4e400,0x0,0x0,0x0,0x37d3000],2,13,11⟩
def row75 : Row := ⟨0x77d,0x3ff6000,0x0,0x0,#[],0,9,27⟩
def row76 : Row := ⟨0x77d,0x3ff6000,0x0,0x0,#[],1,9,24⟩
def row77 : Row := ⟨0x77d,0x162000,0x0,0x162000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1df4002,0x0,0x0,0x0,0x37d3000,0x2fa6800,0x0,0x3a76080],2,13,3⟩
def row78 : Row := ⟨0x77f,0x3ff6000,0x0,0x0,#[],0,10,29⟩
def row79 : Row := ⟨0x77f,0x3ff6000,0x0,0x0,#[],1,10,26⟩
def row80 : Row := ⟨0x77f,0x3ff6000,0x0,0x0,#[],2,10,23⟩
def row81 : Row := ⟨0x7ff,0x3ff6000,0x0,0x0,#[],0,11,31⟩
def row82 : Row := ⟨0x7ff,0x3ff6000,0x0,0x0,#[],1,11,28⟩
def row83 : Row := ⟨0x7ff,0x3ff6000,0x0,0x0,#[],2,11,25⟩
def row84 : Row := ⟨0xfff,0x3ffe000,0x0,0x0,#[],0,12,36⟩
def row85 : Row := ⟨0xfff,0x3ffe000,0x0,0x0,#[],1,12,33⟩
def row86 : Row := ⟨0xfff,0x3ffe000,0x0,0x0,#[],2,12,30⟩
def row87 : Row := ⟨0x1fff,0x3ffe000,0x0,0x0,#[],0,13,39⟩
def row88 : Row := ⟨0x1fff,0x3ffe000,0x0,0x0,#[],1,13,36⟩
def row89 : Row := ⟨0x1fff,0x3ffe000,0x0,0x0,#[],2,13,33⟩
def row90 : Row := ⟨0x2004,0x0,0x2004,0x0,#[],0,0,0⟩
def row91 : Row := ⟨0x2004,0x0,0x2004,0x0,#[],1,0,0⟩
def row92 : Row := ⟨0x2004,0x0,0x2004,0x0,#[],2,0,0⟩
def row93 : Row := ⟨0x2014,0x2000000,0x2000,0x2000000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1f4e400],0,3,0⟩
def row94 : Row := ⟨0x2014,0x2000000,0x2000,0x2000000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1f4e400],1,3,0⟩
def row95 : Row := ⟨0x2014,0x2000000,0x2000,0x2000000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1f4e400],2,3,0⟩
def row96 : Row := ⟨0x2034,0x3400000,0x2000,0x3400000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001,0x0,0x2fa6800,0x1f4e400],0,6,3⟩
def row97 : Row := ⟨0x2034,0x1400000,0x2000,0x1400000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001,0x0,0x2fa6800],1,5,1⟩
def row98 : Row := ⟨0x2034,0x1400000,0x2000,0x1400000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001,0x0,0x2fa6800],2,5,1⟩
def row99 : Row := ⟨0x2074,0x3f00000,0x2000,0x3f00000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x3be8001,0x37d3000,0x2fa6800,0x1f4e400],0,10,8⟩
def row100 : Row := ⟨0x2074,0x3f00000,0x2000,0x3f00000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x3be8001,0x37d3000,0x2fa6800,0x1f4e400],1,10,6⟩
def row101 : Row := ⟨0x2074,0xb00000,0x2000,0xb00000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x0,0x37d3000],2,7,2⟩
def row102 : Row := ⟨0x20b0,0x400000,0x2000,0x400000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001],0,4,0⟩
def row103 : Row := ⟨0x20b0,0x400000,0x2000,0x400000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001],1,4,0⟩
def row104 : Row := ⟨0x20b0,0x400000,0x2000,0x400000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001],2,4,0⟩
def row105 : Row := ⟨0x20b4,0x3500000,0x2000,0x3500000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x3be8001,0x0,0x2fa6800,0x1f4e400],0,8,5⟩
def row106 : Row := ⟨0x20b4,0x500000,0x2000,0x500000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x3be8001],1,6,1⟩
def row107 : Row := ⟨0x20b4,0x500000,0x2000,0x500000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x3be8001],2,6,1⟩
def row108 : Row := ⟨0x20f4,0x3f00000,0x2000,0x3f00000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x3be8001,0x37d3000,0x2fa6800,0x1f4e400],0,11,9⟩
def row109 : Row := ⟨0x20f4,0x3f00000,0x2000,0x3f00000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x3be8001,0x37d3000,0x2fa6800,0x1f4e400],1,11,7⟩
def row110 : Row := ⟨0x20f4,0x500000,0x2000,0x500000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x3be8001],2,7,1⟩
def row111 : Row := ⟨0x2174,0xb44000,0x2000,0xb44000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001,0x0,0x0,0x0,0x2fa6800,0x0,0x3a76080,0x1df4002,0x0,0x277c008],0,10,6⟩
def row112 : Row := ⟨0x2174,0x244000,0x2000,0x244000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001,0x0,0x0,0x0,0x3e9c200,0x0,0x0,0x1df4002],1,8,2⟩
def row113 : Row := ⟨0x2174,0x244000,0x2000,0x244000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001,0x0,0x0,0x0,0x3e9c200,0x0,0x0,0x1df4002],2,8,2⟩
def row114 : Row := ⟨0x21f4,0x1f80000,0x2000,0x1f80000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1f4e400,0x3e9c200,0x1df4002,0x3be8001,0x37d3000,0x2fa6800],0,12,9⟩
def row115 : Row := ⟨0x21f4,0x1f80000,0x2000,0x1f80000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1f4e400,0x3e9c200,0x1df4002,0x3be8001,0x37d3000,0x2fa6800],1,12,7⟩
def row116 : Row := ⟨0x21f4,0x2c4000,0x2000,0x2c4000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001,0x0,0x0,0x0,0x3e9c200,0x277c008,0x0,0x1df4002],2,10,3⟩
def row117 : Row := ⟨0x2574,0x394000,0x2010,0x394000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x37d3000,0x0,0x2fa6800,0x0,0x0,0x277c008,0x3e9c200,0x1df4002],0,10,6⟩
def row118 : Row := ⟨0x2574,0x2c4000,0x2000,0x2c4000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001,0x0,0x0,0x0,0x3e9c200,0x3a76080,0x0,0x1df4002],1,10,3⟩
def row119 : Row := ⟨0x2574,0x2c4000,0x2000,0x2c4000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001,0x0,0x0,0x0,0x3e9c200,0x3a76080,0x0,0x1df4002],2,10,3⟩
def row120 : Row := ⟨0x25f4,0x794000,0x2000,0x394000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x37d3000,0x0,0x2fa6800,0x0,0x0,0x277c008,0x3e9c200,0x1df4002],0,12,9⟩
def row121 : Row := ⟨0x25f4,0x794000,0x2000,0x394000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x37d3000,0x0,0x2fa6800,0x0,0x0,0x277c008,0x3e9c200,0x1df4002],1,12,7⟩
def row122 : Row := ⟨0x25f4,0x2c4000,0x2000,0x2c4000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001,0x0,0x0,0x0,0x3e9c200,0x277c008,0x0,0x1df4002],2,11,3⟩
def row123 : Row := ⟨0x2df4,0x3f0000,0x2000,0x2b0000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001,0x37d3000,0x0,0x277c008,0x0,0x1df4002],0,12,9⟩
def row124 : Row := ⟨0x2df4,0x2c4000,0x2000,0x2c4000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001,0x0,0x0,0x0,0x3e9c200,0x277c008,0x0,0x1df4002],1,12,3⟩
def row125 : Row := ⟨0x2df4,0x2c4000,0x2000,0x2c4000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001,0x0,0x0,0x0,0x3e9c200,0x277c008,0x0,0x1df4002],2,12,3⟩
def row126 : Row := ⟨0x3df4,0x3ffc000,0x2000,0x0,#[],0,9,27⟩
def row127 : Row := ⟨0x3df4,0x3ffc000,0x2000,0x0,#[],1,9,24⟩
def row128 : Row := ⟨0x3df4,0x2c4000,0x2000,0x2c4000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001,0x0,0x0,0x0,0x3e9c200,0x277c008,0x0,0x1df4002],2,13,3⟩
def row129 : Row := ⟨0x6030,0x400001,0x0,0x400001,#[0x3c18300,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001],0,6,0⟩
def row130 : Row := ⟨0x6030,0x400001,0x0,0x400001,#[0x3c18300,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001],1,6,0⟩
def row131 : Row := ⟨0x6030,0x400001,0x0,0x400001,#[0x3c18300,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001],2,6,0⟩
def row132 : Row := ⟨0x6050,0x800001,0x0,0x800001,#[0x3c18300,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x33c1001],0,6,0⟩
def row133 : Row := ⟨0x6050,0x800001,0x0,0x800001,#[0x3c18300,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x33c1001],1,6,0⟩
def row134 : Row := ⟨0x6050,0x800001,0x0,0x800001,#[0x3c18300,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x33c1001],2,6,0⟩
def row135 : Row := ⟨0x6070,0xa00001,0x0,0xa00001,#[0xe98204,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3928101,0x0,0x33c1001],0,8,1⟩
def row136 : Row := ⟨0x6070,0xa00001,0x0,0xa00001,#[0xe98204,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3928101,0x0,0x33c1001],1,8,1⟩
def row137 : Row := ⟨0x6070,0xa00001,0x0,0xa00001,#[0xe98204,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3928101,0x0,0x33c1001],2,8,1⟩
def row138 : Row := ⟨0x60b0,0x400001,0x0,0x400001,#[0x3c18300,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001],0,7,0⟩
def row139 : Row := ⟨0x60b0,0x400001,0x0,0x400001,#[0x3c18300,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001],1,7,0⟩
def row140 : Row := ⟨0x60b0,0x400001,0x0,0x400001,#[0x3c18300,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001],2,7,0⟩
def row141 : Row := ⟨0x60f0,0xf00000,0x6000,0xf00000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x3be8001,0x37d3000],0,8,5⟩
def row142 : Row := ⟨0x60f0,0x300001,0x10,0x300001,#[0x2751008,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3a88201,0x3928101],1,8,1⟩
def row143 : Row := ⟨0x60f0,0x300001,0x10,0x300001,#[0x2751008,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3a88201,0x3928101],2,8,1⟩
def row144 : Row := ⟨0x6470,0x2e30000,0x6000,0x2e30000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2fa6800,0x3e9c200,0x0,0x0,0x0,0x3d3a100,0x3a76080,0x277c008,0x0,0xefa004],0,10,8⟩
def row145 : Row := ⟨0x6470,0x2e30000,0x6000,0x2e30000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2fa6800,0x3e9c200,0x0,0x0,0x0,0x3d3a100,0x3a76080,0x277c008,0x0,0xefa004],1,10,6⟩
def row146 : Row := ⟨0x6470,0x220001,0x10,0x220001,#[0x67800c,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3a88201,0x0,0x0,0x0,0x3928101],2,8,1⟩
def row147 : Row := ⟨0x64f0,0x7a0000,0x6000,0x7a0000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x37d3000,0x0,0x277c008,0xefa004,0x1df4002,0x3be8001],0,10,6⟩
def row148 : Row := ⟨0x64f0,0x580000,0x6000,0x580000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3d3a100,0x3e9c200,0x0,0x3be8001],1,8,2⟩
def row149 : Row := ⟨0x64f0,0x580000,0x6000,0x580000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3d3a100,0x3e9c200,0x0,0x3be8001],2,8,2⟩
def row150 : Row := ⟨0x6cf0,0x3b0000,0x6010,0x3b0000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001,0x37d3000,0x0,0x277c008,0xefa004,0x1df4002],0,10,6⟩
def row151 : Row := ⟨0x6cf0,0x588000,0x6000,0x588000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x37d3000,0x0,0x0,0x0,0x3d3a100,0x3e9c200,0x0,0x3be8001],1,10,3⟩
def row152 : Row := ⟨0x6cf0,0x588000,0x6000,0x588000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x37d3000,0x0,0x0,0x0,0x3d3a100,0x3e9c200,0x0,0x3be8001],2,10,3⟩
def row153 : Row := ⟨0xe070,0x201001,0x10,0x201001,#[0x3691200,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3a60081,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3101101],1,8,1⟩
def row154 : Row := ⟨0xe070,0x201001,0x10,0x201001,#[0x3691200,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3a60081,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3101101],2,8,1⟩
def row155 : Row := ⟨0xe470,0x2e30000,0xe000,0x2e30000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2fa6800,0x3e9c200,0x0,0x0,0x0,0x3d3a100,0x3a76080,0x277c008,0x0,0xefa004],0,10,8⟩
def row156 : Row := ⟨0xe470,0x411002,0x0,0x411002,#[0x0,0x3691200,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1d30102,0x0,0x0,0x0,0x581802,0x0,0x0,0x0,0x0,0x0,0x1051082],1,11,1⟩
def row157 : Row := ⟨0xe470,0x411002,0x0,0x411002,#[0x0,0x3691200,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1d30102,0x0,0x0,0x0,0x581802,0x0,0x0,0x0,0x0,0x0,0x1051082],2,11,1⟩
def row158 : Row := ⟨0x160b0,0x400001,0x0,0x400001,#[0x3481240,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001],0,8,0⟩
def row159 : Row := ⟨0x160b0,0x400001,0x0,0x400001,#[0x3481240,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001],1,8,0⟩
def row160 : Row := ⟨0x160b0,0x400001,0x0,0x400001,#[0x3481240,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001],2,8,0⟩
def row161 : Row := ⟨0xe070,0x3,0x70,0x3,#[0x1d30102,0x3a60081],0,5,1⟩
def row162 : Row := ⟨0xe070,0x1001,0x70,0x1001,#[0x3691200,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3a60081],0,5,1⟩
def row163 : Row := ⟨0xe070,0x1002,0x70,0x1002,#[0x0,0x3691200,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1d30102],0,5,1⟩
def row164 : Row := ⟨0xe070,0x1003,0x70,0x1003,#[0x15d1002,0x33c1001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x19e0003],0,6,3⟩
def row165 : Row := ⟨0xe070,0x200000,0xe010,0x200000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3d3a100],0,3,0⟩
def row166 : Row := ⟨0xe070,0x200002,0x4010,0x200002,#[0x0,0x3a60081,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1df4002],0,6,0⟩
def row167 : Row := ⟨0xe070,0x201001,0x10,0x201001,#[0x3691200,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3a60081,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3101101],0,8,1⟩
def row168 : Row := ⟨0xe070,0x400000,0xe040,0x400000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001],0,3,0⟩
def row169 : Row := ⟨0xe070,0x400001,0x8040,0x400001,#[0x3c18300,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001],0,6,0⟩
def row170 : Row := ⟨0xe070,0x601000,0x2000,0x601000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xea2804,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3513100,0x33c1001],0,8,1⟩
def row171 : Row := ⟨0xe070,0x800000,0xe020,0x800000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x37d3000],0,3,0⟩
def row172 : Row := ⟨0xe070,0x801000,0x2020,0x801000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3a60081,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x37d3000],0,6,0⟩
def row173 : Row := ⟨0xe070,0xa00001,0x8000,0xa00001,#[0xe98204,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3928101,0x0,0x33c1001],0,8,1⟩
def row174 : Row := ⟨0xe070,0xc00002,0x4000,0xc00002,#[0x0,0x2e84a00,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x19e0003,0x15d1002],0,8,1⟩
structure Certified : Prop where
  valid0 : Valid row0
  block0 : Blocks row0
  valid1 : Valid row1
  block1 : Blocks row1
  valid2 : Valid row2
  block2 : Blocks row2
  valid3 : Valid row3
  block3 : Blocks row3
  valid4 : Valid row4
  block4 : Blocks row4
  valid5 : Valid row5
  block5 : Blocks row5
  valid6 : Valid row6
  block6 : Blocks row6
  valid7 : Valid row7
  block7 : Blocks row7
  valid8 : Valid row8
  block8 : Blocks row8
  valid9 : Valid row9
  block9 : Blocks row9
  valid10 : Valid row10
  block10 : Blocks row10
  valid11 : Valid row11
  block11 : Blocks row11
  valid12 : Valid row12
  block12 : Blocks row12
  valid13 : Valid row13
  block13 : Blocks row13
  valid14 : Valid row14
  block14 : Blocks row14
  valid15 : Valid row15
  block15 : Blocks row15
  valid16 : Valid row16
  block16 : Blocks row16
  valid17 : Valid row17
  block17 : Blocks row17
  valid18 : Valid row18
  block18 : Blocks row18
  valid19 : Valid row19
  block19 : Blocks row19
  valid20 : Valid row20
  block20 : Blocks row20
  valid21 : Valid row21
  block21 : Blocks row21
  valid22 : Valid row22
  block22 : Blocks row22
  valid23 : Valid row23
  block23 : Blocks row23
  valid24 : Valid row24
  block24 : Blocks row24
  valid25 : Valid row25
  block25 : Blocks row25
  valid26 : Valid row26
  block26 : Blocks row26
  valid27 : Valid row27
  block27 : Blocks row27
  valid28 : Valid row28
  block28 : Blocks row28
  valid29 : Valid row29
  block29 : Blocks row29
  valid30 : Valid row30
  block30 : Blocks row30
  valid31 : Valid row31
  block31 : Blocks row31
  valid32 : Valid row32
  block32 : Blocks row32
  valid33 : Valid row33
  block33 : Blocks row33
  valid34 : Valid row34
  block34 : Blocks row34
  valid35 : Valid row35
  block35 : Blocks row35
  valid36 : Valid row36
  block36 : Blocks row36
  valid37 : Valid row37
  block37 : Blocks row37
  valid38 : Valid row38
  block38 : Blocks row38
  valid39 : Valid row39
  block39 : Blocks row39
  valid40 : Valid row40
  block40 : Blocks row40
  valid41 : Valid row41
  block41 : Blocks row41
  valid42 : Valid row42
  block42 : Blocks row42
  valid43 : Valid row43
  block43 : Blocks row43
  valid44 : Valid row44
  block44 : Blocks row44
  valid45 : Valid row45
  block45 : Blocks row45
  valid46 : Valid row46
  block46 : Blocks row46
  valid47 : Valid row47
  block47 : Blocks row47
  valid48 : Valid row48
  block48 : Blocks row48
  valid49 : Valid row49
  block49 : Blocks row49
  valid50 : Valid row50
  block50 : Blocks row50
  valid51 : Valid row51
  block51 : Blocks row51
  valid52 : Valid row52
  block52 : Blocks row52
  valid53 : Valid row53
  block53 : Blocks row53
  valid54 : Valid row54
  block54 : Blocks row54
  valid55 : Valid row55
  block55 : Blocks row55
  valid56 : Valid row56
  block56 : Blocks row56
  valid57 : Valid row57
  block57 : Blocks row57
  valid58 : Valid row58
  block58 : Blocks row58
  valid59 : Valid row59
  block59 : Blocks row59
  valid60 : Valid row60
  block60 : Blocks row60
  valid61 : Valid row61
  block61 : Blocks row61
  valid62 : Valid row62
  block62 : Blocks row62
  valid63 : Valid row63
  block63 : Blocks row63
  valid64 : Valid row64
  block64 : Blocks row64
  valid65 : Valid row65
  block65 : Blocks row65
  valid66 : Valid row66
  block66 : Blocks row66
  valid67 : Valid row67
  block67 : Blocks row67
  valid68 : Valid row68
  block68 : Blocks row68
  valid69 : Valid row69
  block69 : Blocks row69
  valid70 : Valid row70
  block70 : Blocks row70
  valid71 : Valid row71
  block71 : Blocks row71
  valid72 : Valid row72
  block72 : Blocks row72
  valid73 : Valid row73
  block73 : Blocks row73
  valid74 : Valid row74
  block74 : Blocks row74
  valid75 : Valid row75
  block75 : Blocks row75
  valid76 : Valid row76
  block76 : Blocks row76
  valid77 : Valid row77
  block77 : Blocks row77
  valid78 : Valid row78
  block78 : Blocks row78
  valid79 : Valid row79
  block79 : Blocks row79
  valid80 : Valid row80
  block80 : Blocks row80
  valid81 : Valid row81
  block81 : Blocks row81
  valid82 : Valid row82
  block82 : Blocks row82
  valid83 : Valid row83
  block83 : Blocks row83
  valid84 : Valid row84
  block84 : Blocks row84
  valid85 : Valid row85
  block85 : Blocks row85
  valid86 : Valid row86
  block86 : Blocks row86
  valid87 : Valid row87
  block87 : Blocks row87
  valid88 : Valid row88
  block88 : Blocks row88
  valid89 : Valid row89
  block89 : Blocks row89
  valid90 : Valid row90
  block90 : Blocks row90
  valid91 : Valid row91
  block91 : Blocks row91
  valid92 : Valid row92
  block92 : Blocks row92
  valid93 : Valid row93
  block93 : Blocks row93
  valid94 : Valid row94
  block94 : Blocks row94
  valid95 : Valid row95
  block95 : Blocks row95
  valid96 : Valid row96
  block96 : Blocks row96
  valid97 : Valid row97
  block97 : Blocks row97
  valid98 : Valid row98
  block98 : Blocks row98
  valid99 : Valid row99
  block99 : Blocks row99
  valid100 : Valid row100
  block100 : Blocks row100
  valid101 : Valid row101
  block101 : Blocks row101
  valid102 : Valid row102
  block102 : Blocks row102
  valid103 : Valid row103
  block103 : Blocks row103
  valid104 : Valid row104
  block104 : Blocks row104
  valid105 : Valid row105
  block105 : Blocks row105
  valid106 : Valid row106
  block106 : Blocks row106
  valid107 : Valid row107
  block107 : Blocks row107
  valid108 : Valid row108
  block108 : Blocks row108
  valid109 : Valid row109
  block109 : Blocks row109
  valid110 : Valid row110
  block110 : Blocks row110
  valid111 : Valid row111
  block111 : Blocks row111
  valid112 : Valid row112
  block112 : Blocks row112
  valid113 : Valid row113
  block113 : Blocks row113
  valid114 : Valid row114
  block114 : Blocks row114
  valid115 : Valid row115
  block115 : Blocks row115
  valid116 : Valid row116
  block116 : Blocks row116
  valid117 : Valid row117
  block117 : Blocks row117
  valid118 : Valid row118
  block118 : Blocks row118
  valid119 : Valid row119
  block119 : Blocks row119
  valid120 : Valid row120
  block120 : Blocks row120
  valid121 : Valid row121
  block121 : Blocks row121
  valid122 : Valid row122
  block122 : Blocks row122
  valid123 : Valid row123
  block123 : Blocks row123
  valid124 : Valid row124
  block124 : Blocks row124
  valid125 : Valid row125
  block125 : Blocks row125
  valid126 : Valid row126
  block126 : Blocks row126
  valid127 : Valid row127
  block127 : Blocks row127
  valid128 : Valid row128
  block128 : Blocks row128
  valid129 : Valid row129
  block129 : Blocks row129
  valid130 : Valid row130
  block130 : Blocks row130
  valid131 : Valid row131
  block131 : Blocks row131
  valid132 : Valid row132
  block132 : Blocks row132
  valid133 : Valid row133
  block133 : Blocks row133
  valid134 : Valid row134
  block134 : Blocks row134
  valid135 : Valid row135
  block135 : Blocks row135
  valid136 : Valid row136
  block136 : Blocks row136
  valid137 : Valid row137
  block137 : Blocks row137
  valid138 : Valid row138
  block138 : Blocks row138
  valid139 : Valid row139
  block139 : Blocks row139
  valid140 : Valid row140
  block140 : Blocks row140
  valid141 : Valid row141
  block141 : Blocks row141
  valid142 : Valid row142
  block142 : Blocks row142
  valid143 : Valid row143
  block143 : Blocks row143
  valid144 : Valid row144
  block144 : Blocks row144
  valid145 : Valid row145
  block145 : Blocks row145
  valid146 : Valid row146
  block146 : Blocks row146
  valid147 : Valid row147
  block147 : Blocks row147
  valid148 : Valid row148
  block148 : Blocks row148
  valid149 : Valid row149
  block149 : Blocks row149
  valid150 : Valid row150
  block150 : Blocks row150
  valid151 : Valid row151
  block151 : Blocks row151
  valid152 : Valid row152
  block152 : Blocks row152
  valid153 : Valid row153
  block153 : Blocks row153
  valid154 : Valid row154
  block154 : Blocks row154
  valid155 : Valid row155
  block155 : Blocks row155
  valid156 : Valid row156
  block156 : Blocks row156
  valid157 : Valid row157
  block157 : Blocks row157
  valid158 : Valid row158
  block158 : Blocks row158
  valid159 : Valid row159
  block159 : Blocks row159
  valid160 : Valid row160
  block160 : Blocks row160
  valid161 : Valid row161
  valid162 : Valid row162
  valid163 : Valid row163
  valid164 : Valid row164
  valid165 : Valid row165
  valid166 : Valid row166
  valid167 : Valid row167
  valid168 : Valid row168
  valid169 : Valid row169
  valid170 : Valid row170
  valid171 : Valid row171
  valid172 : Valid row172
  valid173 : Valid row173
  valid174 : Valid row174
end CellTable18948
namespace Grant18948.Orbit54
open Geometry17245
abbrev R54 := Fin 54
def repWords : Array Nat := #[0x0,0x1,0x3,0x7,0xb,0xf,0x1d,0x1f,0x3f,0x4f,0x5f,0x7f,0xb1,0xb3,0xb7,0xbf,0xcf,0xdf,0xff,0x1df,0x1f3,0x1f7,0x1ff,0x2ff,0x3ff,0x77d,0x77f,0x7ff,0xfff,0x1fff,0x2004,0x2014,0x2034,0x2074,0x20b0,0x20b4,0x20f4,0x2174,0x21f4,0x2574,0x25f4,0x2df4,0x3df4,0x6030,0x6050,0x6070,0x60b0,0x60f0,0x6470,0x64f0,0x6cf0,0xe070,0xe470,0x160b0]
def mask (r : R54) := (repWords[r.val]?).getD 0
def rep (r : R54) := members (mask r)
end Grant18948.Orbit54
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

private theorem count_cons (W : Finset V) (a : V) (xs : List V) (ha : a ∉ xs) :
    count W (a::xs) = one (decide (a ∈ W)) + count W xs := by
  by_cases hw : a ∈ W
  · have eq : W ∩ (a::xs).toFinset = insert a (W ∩ xs.toFinset) := by
      ext k
      simp only [List.toFinset_cons,Finset.mem_inter,Finset.mem_insert]
      constructor
      · rintro ⟨hk,e|hin⟩
        · exact Or.inl e
        · exact Or.inr ⟨hk,hin⟩
      · rintro (rfl|⟨hk,hin⟩)
        · exact ⟨hw,Or.inl rfl⟩
        · exact ⟨hk,Or.inr hin⟩
    have ne : a ∉ W ∩ xs.toFinset := by simp [ha]
    unfold count
    rw [eq,Finset.card_insert_of_notMem ne]
    simp [hw,one,Nat.add_comm]
  · have eq : W ∩ (a::xs).toFinset = W ∩ xs.toFinset := by
      ext k
      simp only [List.toFinset_cons,Finset.mem_inter,Finset.mem_insert]
      constructor
      · rintro ⟨hk,rfl|hin⟩
        · exact (hw hk).elim
        · exact ⟨hk,hin⟩
      · exact fun ⟨hk,hin⟩ => ⟨hk,Or.inr hin⟩
    unfold count
    rw [eq]
    simp [hw,one]

private theorem count_nil (W : Finset V) : count W []=0 := by simp [count]

private theorem core1d1e3 : ∀ p0v0 p1v0 p2v0 : Bool,
    good 1 1 3 (one p0v0) (one p1v0) (one p2v0) →
    ((p0v0 || p1v0 || p2v0)) = true := by decide +kernel

private theorem core2d2e5 : ∀ p0v0 p0v1 p1v0 p1v1 p2v0 p2v1 : Bool,
    good 2 2 5 (one p0v0 + one p0v1) (one p1v0 + one p1v1) (one p2v0 + one p2v1) →
    ((p0v0 || p0v1 || p1v0 || p1v1) && (p0v0 || p0v1 || p2v0 || p2v1) && (p1v0 || p1v1 || p2v0 || p2v1)) = true := by decide +kernel

private theorem core2d2e6 : ∀ p0v0 p0v1 p1v0 p1v1 p2v0 p2v1 : Bool,
    good 2 2 6 (one p0v0 + one p0v1) (one p1v0 + one p1v1) (one p2v0 + one p2v1) →
    ((p0v0 || p0v1 || p1v0 || p1v1) && (p0v0 || p0v1 || p2v0 || p2v1) && (p1v0 || p1v1 || p2v0 || p2v1) && (!p0v0 || !p0v1 || p1v0 || p1v1) && (!p0v0 || !p0v1 || p2v0 || p2v1) && (!p1v0 || !p1v1 || p0v0 || p0v1) && (!p1v0 || !p1v1 || p2v0 || p2v1) && (!p2v0 || !p2v1 || p0v0 || p0v1) && (!p2v0 || !p2v1 || p1v0 || p1v1)) = true := by decide +kernel

private theorem core3d3e6 : ∀ p0v0 p0v1 p0v2 p1v0 p1v1 p1v2 p2v0 p2v1 p2v2 : Bool,
    good 3 3 6 (one p0v0 + one p0v1 + one p0v2) (one p1v0 + one p1v1 + one p1v2) (one p2v0 + one p2v1 + one p2v2) →
    ((p0v0 || p0v1 || p0v2) && (p1v0 || p1v1 || p1v2) && (p2v0 || p2v1 || p2v2)) = true := by decide +kernel

private theorem core3d3e8 : ∀ p0v0 p0v1 p0v2 p1v0 p1v1 p1v2 p2v0 p2v1 p2v2 : Bool,
    good 3 3 8 (one p0v0 + one p0v1 + one p0v2) (one p1v0 + one p1v1 + one p1v2) (one p2v0 + one p2v1 + one p2v2) →
    ((p0v0 || p0v1 || p0v2) && (p1v0 || p1v1 || p1v2) && (p2v0 || p2v1 || p2v2) && (!p0v0 || !p0v1 || !p0v2) && (!p1v0 || !p1v1 || !p1v2) && (!p2v0 || !p2v1 || !p2v2)) = true := by decide +kernel

private theorem splitBoolean (b : Bool) : b=false ∨ b=true := by cases b <;> simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem incompatible (p0v0 p0v1 p0v12 p0v21 p0v22 p0v23 p1v0 p1v1 p1v12 p1v21 p1v22 p1v23 p2v0 p2v1 p2v12 p2v21 p2v22 p2v23 : Bool)
    (h0 : ((p0v0 || p0v1 || p1v0 || p1v1) && (p0v0 || p0v1 || p2v0 || p2v1) && (p1v0 || p1v1 || p2v0 || p2v1)) = true)
    (h1 : ((p0v0 || p0v12 || p1v0 || p1v12) && (p0v0 || p0v12 || p2v0 || p2v12) && (p1v0 || p1v12 || p2v0 || p2v12)) = true)
    (h2 : ((p0v1 || p0v12 || p1v1 || p1v12) && (p0v1 || p0v12 || p2v1 || p2v12) && (p1v1 || p1v12 || p2v1 || p2v12)) = true)
    (h3 : ((p0v0 || p0v1 || p0v12) && (p1v0 || p1v1 || p1v12) && (p2v0 || p2v1 || p2v12)) = true)
    (h4 : ((p0v21 || p1v21 || p2v21)) = true)
    (h5 : ((p0v1 || p0v21 || p1v1 || p1v21) && (p0v1 || p0v21 || p2v1 || p2v21) && (p1v1 || p1v21 || p2v1 || p2v21) && (!p0v1 || !p0v21 || p1v1 || p1v21) && (!p0v1 || !p0v21 || p2v1 || p2v21) && (!p1v1 || !p1v21 || p0v1 || p0v21) && (!p1v1 || !p1v21 || p2v1 || p2v21) && (!p2v1 || !p2v21 || p0v1 || p0v21) && (!p2v1 || !p2v21 || p1v1 || p1v21)) = true)
    (h6 : ((p0v0 || p0v12 || p0v21) && (p1v0 || p1v12 || p1v21) && (p2v0 || p2v12 || p2v21) && (!p0v0 || !p0v12 || !p0v21) && (!p1v0 || !p1v12 || !p1v21) && (!p2v0 || !p2v12 || !p2v21)) = true)
    (h7 : ((p0v22 || p1v22 || p2v22)) = true)
    (h8 : ((p0v0 || p0v22 || p1v0 || p1v22) && (p0v0 || p0v22 || p2v0 || p2v22) && (p1v0 || p1v22 || p2v0 || p2v22) && (!p0v0 || !p0v22 || p1v0 || p1v22) && (!p0v0 || !p0v22 || p2v0 || p2v22) && (!p1v0 || !p1v22 || p0v0 || p0v22) && (!p1v0 || !p1v22 || p2v0 || p2v22) && (!p2v0 || !p2v22 || p0v0 || p0v22) && (!p2v0 || !p2v22 || p1v0 || p1v22)) = true)
    (h9 : ((p0v12 || p0v21 || p0v22) && (p1v12 || p1v21 || p1v22) && (p2v12 || p2v21 || p2v22) && (!p0v12 || !p0v21 || !p0v22) && (!p1v12 || !p1v21 || !p1v22) && (!p2v12 || !p2v21 || !p2v22)) = true)
    (h10 : ((p0v23 || p1v23 || p2v23)) = true)
    (h11 : ((p0v12 || p0v23 || p1v12 || p1v23) && (p0v12 || p0v23 || p2v12 || p2v23) && (p1v12 || p1v23 || p2v12 || p2v23) && (!p0v12 || !p0v23 || p1v12 || p1v23) && (!p0v12 || !p0v23 || p2v12 || p2v23) && (!p1v12 || !p1v23 || p0v12 || p0v23) && (!p1v12 || !p1v23 || p2v12 || p2v23) && (!p2v12 || !p2v23 || p0v12 || p0v23) && (!p2v12 || !p2v23 || p1v12 || p1v23)) = true)
    (h12 : ((p0v0 || p0v21 || p0v23) && (p1v0 || p1v21 || p1v23) && (p2v0 || p2v21 || p2v23) && (!p0v0 || !p0v21 || !p0v23) && (!p1v0 || !p1v21 || !p1v23) && (!p2v0 || !p2v21 || !p2v23)) = true)
    (h13 : ((p0v1 || p0v22 || p0v23) && (p1v1 || p1v22 || p1v23) && (p2v1 || p2v22 || p2v23) && (!p0v1 || !p0v22 || !p0v23) && (!p1v1 || !p1v22 || !p1v23) && (!p2v1 || !p2v22 || !p2v23)) = true)
    : False := by
  have c0 (q1 : p0v0 = false) (q2 : p0v1 = false) (q7 : p1v0 = false) (q8 : p1v1 = false) : False := by
    have bad := h0
    simp [q1, q2, q7, q8] at bad
  have c1 (q1 : p0v0 = false) (q2 : p0v1 = false) (q13 : p2v0 = false) (q14 : p2v1 = false) : False := by
    have bad := h0
    simp [q1, q2, q13, q14] at bad
  have c2 (q7 : p1v0 = false) (q8 : p1v1 = false) (q13 : p2v0 = false) (q14 : p2v1 = false) : False := by
    have bad := h0
    simp [q7, q8, q13, q14] at bad
  have c3 (q1 : p0v0 = false) (q3 : p0v12 = false) (q7 : p1v0 = false) (q9 : p1v12 = false) : False := by
    have bad := h1
    simp [q1, q3, q7, q9] at bad
  have c4 (q1 : p0v0 = false) (q3 : p0v12 = false) (q13 : p2v0 = false) (q15 : p2v12 = false) : False := by
    have bad := h1
    simp [q1, q3, q13, q15] at bad
  have c5 (q7 : p1v0 = false) (q9 : p1v12 = false) (q13 : p2v0 = false) (q15 : p2v12 = false) : False := by
    have bad := h1
    simp [q7, q9, q13, q15] at bad
  have c6 (q2 : p0v1 = false) (q3 : p0v12 = false) (q8 : p1v1 = false) (q9 : p1v12 = false) : False := by
    have bad := h2
    simp [q2, q3, q8, q9] at bad
  have c7 (q2 : p0v1 = false) (q3 : p0v12 = false) (q14 : p2v1 = false) (q15 : p2v12 = false) : False := by
    have bad := h2
    simp [q2, q3, q14, q15] at bad
  have c8 (q8 : p1v1 = false) (q9 : p1v12 = false) (q14 : p2v1 = false) (q15 : p2v12 = false) : False := by
    have bad := h2
    simp [q8, q9, q14, q15] at bad
  have c9 (q1 : p0v0 = false) (q2 : p0v1 = false) (q3 : p0v12 = false) : False := by
    have bad := h3
    simp [q1, q2, q3] at bad
  have c10 (q7 : p1v0 = false) (q8 : p1v1 = false) (q9 : p1v12 = false) : False := by
    have bad := h3
    simp [q7, q8, q9] at bad
  have c11 (q13 : p2v0 = false) (q14 : p2v1 = false) (q15 : p2v12 = false) : False := by
    have bad := h3
    simp [q13, q14, q15] at bad
  have c12 (q4 : p0v21 = false) (q10 : p1v21 = false) (q16 : p2v21 = false) : False := by
    have bad := h4
    simp [q4, q10, q16] at bad
  have c15 (q8 : p1v1 = false) (q10 : p1v21 = false) (q14 : p2v1 = false) (q16 : p2v21 = false) : False := by
    have bad := h5
    simp [q8, q10, q14, q16] at bad
  have c16 (q2 : p0v1 = true) (q4 : p0v21 = true) (q8 : p1v1 = false) (q10 : p1v21 = false) : False := by
    have bad := h5
    simp [q2, q4, q8, q10] at bad
  have c17 (q2 : p0v1 = true) (q4 : p0v21 = true) (q14 : p2v1 = false) (q16 : p2v21 = false) : False := by
    have bad := h5
    simp [q2, q4, q14, q16] at bad
  have c18 (q2 : p0v1 = false) (q4 : p0v21 = false) (q8 : p1v1 = true) (q10 : p1v21 = true) : False := by
    have bad := h5
    simp [q2, q4, q8, q10] at bad
  have c19 (q8 : p1v1 = true) (q10 : p1v21 = true) (q14 : p2v1 = false) (q16 : p2v21 = false) : False := by
    have bad := h5
    simp [q8, q10, q14, q16] at bad
  have c20 (q2 : p0v1 = false) (q4 : p0v21 = false) (q14 : p2v1 = true) (q16 : p2v21 = true) : False := by
    have bad := h5
    simp [q2, q4, q14, q16] at bad
  have c21 (q8 : p1v1 = false) (q10 : p1v21 = false) (q14 : p2v1 = true) (q16 : p2v21 = true) : False := by
    have bad := h5
    simp [q8, q10, q14, q16] at bad
  have c23 (q7 : p1v0 = false) (q9 : p1v12 = false) (q10 : p1v21 = false) : False := by
    have bad := h6
    simp [q7, q9, q10] at bad
  have c24 (q13 : p2v0 = false) (q15 : p2v12 = false) (q16 : p2v21 = false) : False := by
    have bad := h6
    simp [q13, q15, q16] at bad
  have c25 (q1 : p0v0 = true) (q3 : p0v12 = true) (q4 : p0v21 = true) : False := by
    have bad := h6
    simp [q1, q3, q4] at bad
  have c26 (q7 : p1v0 = true) (q9 : p1v12 = true) (q10 : p1v21 = true) : False := by
    have bad := h6
    simp [q7, q9, q10] at bad
  have c27 (q13 : p2v0 = true) (q15 : p2v12 = true) (q16 : p2v21 = true) : False := by
    have bad := h6
    simp [q13, q15, q16] at bad
  have c28 (q5 : p0v22 = false) (q11 : p1v22 = false) (q17 : p2v22 = false) : False := by
    have bad := h7
    simp [q5, q11, q17] at bad
  have c30 (q1 : p0v0 = false) (q5 : p0v22 = false) (q13 : p2v0 = false) (q17 : p2v22 = false) : False := by
    have bad := h8
    simp [q1, q5, q13, q17] at bad
  have c31 (q7 : p1v0 = false) (q11 : p1v22 = false) (q13 : p2v0 = false) (q17 : p2v22 = false) : False := by
    have bad := h8
    simp [q7, q11, q13, q17] at bad
  have c32 (q1 : p0v0 = true) (q5 : p0v22 = true) (q7 : p1v0 = false) (q11 : p1v22 = false) : False := by
    have bad := h8
    simp [q1, q5, q7, q11] at bad
  have c33 (q1 : p0v0 = true) (q5 : p0v22 = true) (q13 : p2v0 = false) (q17 : p2v22 = false) : False := by
    have bad := h8
    simp [q1, q5, q13, q17] at bad
  have c34 (q1 : p0v0 = false) (q5 : p0v22 = false) (q7 : p1v0 = true) (q11 : p1v22 = true) : False := by
    have bad := h8
    simp [q1, q5, q7, q11] at bad
  have c35 (q7 : p1v0 = true) (q11 : p1v22 = true) (q13 : p2v0 = false) (q17 : p2v22 = false) : False := by
    have bad := h8
    simp [q7, q11, q13, q17] at bad
  have c36 (q1 : p0v0 = false) (q5 : p0v22 = false) (q13 : p2v0 = true) (q17 : p2v22 = true) : False := by
    have bad := h8
    simp [q1, q5, q13, q17] at bad
  have c37 (q7 : p1v0 = false) (q11 : p1v22 = false) (q13 : p2v0 = true) (q17 : p2v22 = true) : False := by
    have bad := h8
    simp [q7, q11, q13, q17] at bad
  have c38 (q3 : p0v12 = false) (q4 : p0v21 = false) (q5 : p0v22 = false) : False := by
    have bad := h9
    simp [q3, q4, q5] at bad
  have c39 (q9 : p1v12 = false) (q10 : p1v21 = false) (q11 : p1v22 = false) : False := by
    have bad := h9
    simp [q9, q10, q11] at bad
  have c40 (q15 : p2v12 = false) (q16 : p2v21 = false) (q17 : p2v22 = false) : False := by
    have bad := h9
    simp [q15, q16, q17] at bad
  have c41 (q3 : p0v12 = true) (q4 : p0v21 = true) (q5 : p0v22 = true) : False := by
    have bad := h9
    simp [q3, q4, q5] at bad
  have c42 (q9 : p1v12 = true) (q10 : p1v21 = true) (q11 : p1v22 = true) : False := by
    have bad := h9
    simp [q9, q10, q11] at bad
  have c43 (q15 : p2v12 = true) (q16 : p2v21 = true) (q17 : p2v22 = true) : False := by
    have bad := h9
    simp [q15, q16, q17] at bad
  have c44 (q6 : p0v23 = false) (q12 : p1v23 = false) (q18 : p2v23 = false) : False := by
    have bad := h10
    simp [q6, q12, q18] at bad
  have c45 (q3 : p0v12 = false) (q6 : p0v23 = false) (q9 : p1v12 = false) (q12 : p1v23 = false) : False := by
    have bad := h11
    simp [q3, q6, q9, q12] at bad
  have c46 (q3 : p0v12 = false) (q6 : p0v23 = false) (q15 : p2v12 = false) (q18 : p2v23 = false) : False := by
    have bad := h11
    simp [q3, q6, q15, q18] at bad
  have c47 (q9 : p1v12 = false) (q12 : p1v23 = false) (q15 : p2v12 = false) (q18 : p2v23 = false) : False := by
    have bad := h11
    simp [q9, q12, q15, q18] at bad
  have c48 (q3 : p0v12 = true) (q6 : p0v23 = true) (q9 : p1v12 = false) (q12 : p1v23 = false) : False := by
    have bad := h11
    simp [q3, q6, q9, q12] at bad
  have c49 (q3 : p0v12 = true) (q6 : p0v23 = true) (q15 : p2v12 = false) (q18 : p2v23 = false) : False := by
    have bad := h11
    simp [q3, q6, q15, q18] at bad
  have c50 (q3 : p0v12 = false) (q6 : p0v23 = false) (q9 : p1v12 = true) (q12 : p1v23 = true) : False := by
    have bad := h11
    simp [q3, q6, q9, q12] at bad
  have c51 (q9 : p1v12 = true) (q12 : p1v23 = true) (q15 : p2v12 = false) (q18 : p2v23 = false) : False := by
    have bad := h11
    simp [q9, q12, q15, q18] at bad
  have c52 (q3 : p0v12 = false) (q6 : p0v23 = false) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    have bad := h11
    simp [q3, q6, q15, q18] at bad
  have c53 (q9 : p1v12 = false) (q12 : p1v23 = false) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    have bad := h11
    simp [q9, q12, q15, q18] at bad
  have c54 (q1 : p0v0 = false) (q4 : p0v21 = false) (q6 : p0v23 = false) : False := by
    have bad := h12
    simp [q1, q4, q6] at bad
  have c55 (q7 : p1v0 = false) (q10 : p1v21 = false) (q12 : p1v23 = false) : False := by
    have bad := h12
    simp [q7, q10, q12] at bad
  have c56 (q13 : p2v0 = false) (q16 : p2v21 = false) (q18 : p2v23 = false) : False := by
    have bad := h12
    simp [q13, q16, q18] at bad
  have c57 (q1 : p0v0 = true) (q4 : p0v21 = true) (q6 : p0v23 = true) : False := by
    have bad := h12
    simp [q1, q4, q6] at bad
  have c58 (q7 : p1v0 = true) (q10 : p1v21 = true) (q12 : p1v23 = true) : False := by
    have bad := h12
    simp [q7, q10, q12] at bad
  have c59 (q13 : p2v0 = true) (q16 : p2v21 = true) (q18 : p2v23 = true) : False := by
    have bad := h12
    simp [q13, q16, q18] at bad
  have c61 (q8 : p1v1 = false) (q11 : p1v22 = false) (q12 : p1v23 = false) : False := by
    have bad := h13
    simp [q8, q11, q12] at bad
  have c62 (q14 : p2v1 = false) (q17 : p2v22 = false) (q18 : p2v23 = false) : False := by
    have bad := h13
    simp [q14, q17, q18] at bad
  have c63 (q2 : p0v1 = true) (q5 : p0v22 = true) (q6 : p0v23 = true) : False := by
    have bad := h13
    simp [q2, q5, q6] at bad
  have c64 (q8 : p1v1 = true) (q11 : p1v22 = true) (q12 : p1v23 = true) : False := by
    have bad := h13
    simp [q8, q11, q12] at bad
  have c65 (q14 : p2v1 = true) (q17 : p2v22 = true) (q18 : p2v23 = true) : False := by
    have bad := h13
    simp [q14, q17, q18] at bad
  have c66 (q1 : p0v0 = true) (q3 : p0v12 = false) (q4 : p0v21 = true) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c52 q3 e q15 q18
    · exact c57 q1 q4 e
  have c67 (q1 : p0v0 = true) (q4 : p0v21 = true) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c66 q1 e q4 q15 q18
    · exact c25 q1 e q4
  have c68 (q2 : p0v1 = false) (q4 : p0v21 = true) (q13 : p2v0 = false) (q14 : p2v1 = false) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c1 e q2 q13 q14
    · exact c67 e q4 q15 q18
  have c69 (q4 : p0v21 = true) (q13 : p2v0 = false) (q14 : p2v1 = false) (q15 : p2v12 = true) (q16 : p2v21 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c68 e q4 q13 q14 q15 q18
    · exact c17 e q4 q14 q16
  have c70 (q2 : p0v1 = true) (q3 : p0v12 = false) (q5 : p0v22 = true) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c52 q3 e q15 q18
    · exact c63 q2 q5 e
  have c71 (q1 : p0v0 = false) (q3 : p0v12 = false) (q5 : p0v22 = true) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c9 q1 e q3
    · exact c70 e q3 q5 q15 q18
  have c72 (q1 : p0v0 = false) (q4 : p0v21 = true) (q5 : p0v22 = true) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c71 q1 e q5 q15 q18
    · exact c41 e q4 q5
  have c73 (q1 : p0v0 = false) (q4 : p0v21 = true) (q13 : p2v0 = false) (q15 : p2v12 = true) (q17 : p2v22 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c30 q1 e q13 q17
    · exact c72 q1 q4 e q15 q18
  have c74 (q4 : p0v21 = true) (q13 : p2v0 = false) (q15 : p2v12 = true) (q17 : p2v22 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c73 e q4 q13 q15 q17 q18
    · exact c67 e q4 q15 q18
  have c75 (q4 : p0v21 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c74 q4 q13 q15 e q18
    · exact c65 q14 e q18
  have c76 (q4 : p0v21 = true) (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p2v1 with e | e
    · exact c69 q4 q13 e q15 q16 q18
    · exact c75 q4 q13 e q15 q18
  have c77 (q10 : p1v21 = false) (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p0v21 with e | e
    · exact c12 e q10 q16
    · exact c76 e q13 q15 q16 q18
  have c78 (q7 : p1v0 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c53 q9 e q15 q18
    · exact c58 q7 q10 e
  have c79 (q7 : p1v0 = true) (q10 : p1v21 = true) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c78 q7 e q10 q15 q18
    · exact c26 q7 e q10
  have c80 (q8 : p1v1 = false) (q10 : p1v21 = true) (q13 : p2v0 = false) (q14 : p2v1 = false) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p1v0 with e | e
    · exact c2 e q8 q13 q14
    · exact c79 e q10 q15 q18
  have c81 (q10 : p1v21 = true) (q13 : p2v0 = false) (q14 : p2v1 = false) (q15 : p2v12 = true) (q16 : p2v21 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p1v1 with e | e
    · exact c80 e q10 q13 q14 q15 q18
    · exact c19 e q10 q14 q16
  have c82 (q8 : p1v1 = true) (q9 : p1v12 = false) (q11 : p1v22 = true) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c53 q9 e q15 q18
    · exact c64 q8 q11 e
  have c83 (q7 : p1v0 = false) (q9 : p1v12 = false) (q11 : p1v22 = true) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p1v1 with e | e
    · exact c10 q7 e q9
    · exact c82 e q9 q11 q15 q18
  have c84 (q7 : p1v0 = false) (q10 : p1v21 = true) (q11 : p1v22 = true) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c83 q7 e q11 q15 q18
    · exact c42 e q10 q11
  have c85 (q7 : p1v0 = false) (q10 : p1v21 = true) (q13 : p2v0 = false) (q15 : p2v12 = true) (q17 : p2v22 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p1v22 with e | e
    · exact c31 q7 e q13 q17
    · exact c84 q7 q10 e q15 q18
  have c86 (q10 : p1v21 = true) (q13 : p2v0 = false) (q15 : p2v12 = true) (q17 : p2v22 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p1v0 with e | e
    · exact c85 e q10 q13 q15 q17 q18
    · exact c79 e q10 q15 q18
  have c87 (q10 : p1v21 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c86 q10 q13 q15 e q18
    · exact c65 q14 e q18
  have c88 (q10 : p1v21 = true) (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p2v1 with e | e
    · exact c81 q10 q13 e q15 q16 q18
    · exact c87 q10 q13 e q15 q18
  have c89 (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p1v21 with e | e
    · exact c77 e q13 q15 q16 q18
    · exact c88 e q13 q15 q16 q18
  have c90 (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p2v23 with e | e
    · exact c56 q13 q16 e
    · exact c89 q13 q15 q16 e
  have c91 (q13 : p2v0 = false) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p2v12 with e | e
    · exact c24 q13 e q16
    · exact c90 q13 e q16
  have c92 (q1 : p0v0 = false) (q5 : p0v22 = false) (q11 : p1v22 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c28 q5 q11 e
    · exact c36 q1 q5 q13 e
  have c93 (q1 : p0v0 = false) (q5 : p0v22 = false) (q7 : p1v0 = true) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p1v22 with e | e
    · exact c92 q1 q5 e q13
    · exact c34 q1 q5 q7 e
  have c94 (q1 : p0v0 = false) (q3 : p0v12 = true) (q4 : p0v21 = true) (q7 : p1v0 = true) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c93 q1 e q7 q13
    · exact c41 q3 q4 e
  have c95 (q1 : p0v0 = false) (q2 : p0v1 = false) (q4 : p0v21 = true) (q7 : p1v0 = true) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c9 q1 q2 e
    · exact c94 q1 e q4 q7 q13
  have c96 (q1 : p0v0 = false) (q2 : p0v1 = false) (q4 : p0v21 = true) (q8 : p1v1 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p1v0 with e | e
    · exact c0 q1 q2 e q8
    · exact c95 q1 q2 q4 e q13
  have c97 (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c40 q15 q16 e
    · exact c65 q14 e q18
  have c98 (q3 : p0v12 = false) (q6 : p0v23 = false) (q14 : p2v1 = true) (q16 : p2v21 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p2v12 with e | e
    · exact c97 q14 e q16 q18
    · exact c52 q3 q6 e q18
  have c99 (q3 : p0v12 = false) (q6 : p0v23 = false) (q12 : p1v23 = false) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p2v23 with e | e
    · exact c44 q6 q12 e
    · exact c98 q3 q6 q14 q16 e
  have c100 (q3 : p0v12 = false) (q6 : p0v23 = false) (q9 : p1v12 = true) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c99 q3 q6 e q14 q16
    · exact c50 q3 q6 q9 e
  have c101 (q1 : p0v0 = true) (q3 : p0v12 = false) (q4 : p0v21 = true) (q9 : p1v12 = true) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c100 q3 e q9 q14 q16
    · exact c57 q1 q4 e
  have c102 (q1 : p0v0 = true) (q2 : p0v1 = false) (q3 : p0v12 = false) (q4 : p0v21 = true) (q8 : p1v1 = false) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c6 q2 q3 q8 e
    · exact c101 q1 q3 q4 e q14 q16
  have c103 (q1 : p0v0 = true) (q2 : p0v1 = false) (q4 : p0v21 = true) (q8 : p1v1 = false) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c102 q1 q2 e q4 q8 q14 q16
    · exact c25 q1 e q4
  have c104 (q2 : p0v1 = false) (q4 : p0v21 = true) (q8 : p1v1 = false) (q13 : p2v0 = true) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c96 e q2 q4 q8 q13
    · exact c103 e q2 q4 q8 q14 q16
  have c105 (q4 : p0v21 = true) (q8 : p1v1 = false) (q10 : p1v21 = false) (q13 : p2v0 = true) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c104 e q4 q8 q13 q14 q16
    · exact c16 e q4 q8 q10
  have c106 (q4 : p0v21 = true) (q8 : p1v1 = false) (q10 : p1v21 = false) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p2v1 with e | e
    · exact c15 q8 q10 e q16
    · exact c105 q4 q8 q10 q13 e q16
  have c107 (q2 : p0v1 = true) (q3 : p0v12 = false) (q5 : p0v22 = true) (q9 : p1v12 = false) (q12 : p1v23 = false) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c45 q3 e q9 q12
    · exact c63 q2 q5 e
  have c108 (q1 : p0v0 = false) (q3 : p0v12 = false) (q5 : p0v22 = true) (q9 : p1v12 = false) (q12 : p1v23 = false) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c9 q1 e q3
    · exact c107 e q3 q5 q9 q12
  have c109 (q1 : p0v0 = false) (q4 : p0v21 = true) (q5 : p0v22 = true) (q9 : p1v12 = false) (q12 : p1v23 = false) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c108 q1 e q5 q9 q12
    · exact c41 e q4 q5
  have c110 (q1 : p0v0 = false) (q4 : p0v21 = true) (q7 : p1v0 = true) (q9 : p1v12 = false) (q11 : p1v22 = true) (q12 : p1v23 = false) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c34 q1 e q7 q11
    · exact c109 q1 q4 e q9 q12
  have c111 (q1 : p0v0 = true) (q3 : p0v12 = false) (q4 : p0v21 = true) (q9 : p1v12 = false) (q12 : p1v23 = false) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c45 q3 e q9 q12
    · exact c57 q1 q4 e
  have c112 (q1 : p0v0 = true) (q4 : p0v21 = true) (q9 : p1v12 = false) (q12 : p1v23 = false) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c111 q1 e q4 q9 q12
    · exact c25 q1 e q4
  have c113 (q4 : p0v21 = true) (q7 : p1v0 = true) (q9 : p1v12 = false) (q11 : p1v22 = true) (q12 : p1v23 = false) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c110 e q4 q7 q9 q11 q12
    · exact c112 e q4 q9 q12
  have c114 (q4 : p0v21 = true) (q7 : p1v0 = true) (q8 : p1v1 = true) (q9 : p1v12 = false) (q11 : p1v22 = true) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c113 q4 q7 q9 q11 e
    · exact c64 q8 q11 e
  have c115 (q4 : p0v21 = true) (q7 : p1v0 = true) (q8 : p1v1 = true) (q9 : p1v12 = false) (q10 : p1v21 = false) : False := by
    rcases splitBoolean p1v22 with e | e
    · exact c39 q9 q10 e
    · exact c114 q4 q7 q8 q9 e
  have c116 (q4 : p0v21 = true) (q8 : p1v1 = true) (q9 : p1v12 = false) (q10 : p1v21 = false) : False := by
    rcases splitBoolean p1v0 with e | e
    · exact c23 e q9 q10
    · exact c115 q4 e q8 q9 q10
  have c117 (q7 : p1v0 = false) (q8 : p1v1 = true) (q10 : p1v21 = false) (q11 : p1v22 = true) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c55 q7 q10 e
    · exact c64 q8 q11 e
  have c118 (q1 : p0v0 = false) (q5 : p0v22 = false) (q8 : p1v1 = true) (q10 : p1v21 = false) (q11 : p1v22 = true) : False := by
    rcases splitBoolean p1v0 with e | e
    · exact c117 e q8 q10 q11
    · exact c34 q1 q5 e q11
  have c119 (q1 : p0v0 = false) (q5 : p0v22 = false) (q8 : p1v1 = true) (q10 : p1v21 = false) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p1v22 with e | e
    · exact c28 q5 e q17
    · exact c118 q1 q5 q8 q10 e
  have c120 (q1 : p0v0 = false) (q5 : p0v22 = false) (q8 : p1v1 = true) (q10 : p1v21 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c119 q1 q5 q8 q10 e
    · exact c36 q1 q5 q13 e
  have c121 (q1 : p0v0 = false) (q2 : p0v1 = true) (q6 : p0v23 = true) (q8 : p1v1 = true) (q10 : p1v21 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c120 q1 e q8 q10 q13
    · exact c63 q2 e q6
  have c122 (q1 : p0v0 = false) (q2 : p0v1 = true) (q3 : p0v12 = false) (q8 : p1v1 = true) (q9 : p1v12 = true) (q10 : p1v21 = false) (q13 : p2v0 = true) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c100 q3 e q9 q14 q16
    · exact c121 q1 q2 e q8 q10 q13
  have c123 (q1 : p0v0 = false) (q2 : p0v1 = true) (q3 : p0v12 = false) (q4 : p0v21 = true) (q8 : p1v1 = true) (q9 : p1v12 = true) (q10 : p1v21 = false) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p2v1 with e | e
    · exact c17 q2 q4 e q16
    · exact c122 q1 q2 q3 q8 q9 q10 q13 e q16
  have c124 (q1 : p0v0 = false) (q3 : p0v12 = false) (q4 : p0v21 = true) (q8 : p1v1 = true) (q9 : p1v12 = true) (q10 : p1v21 = false) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c9 q1 e q3
    · exact c123 q1 e q3 q4 q8 q9 q10 q13 q16
  have c125 (q3 : p0v12 = false) (q6 : p0v23 = false) (q9 : p1v12 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c44 q6 e q18
    · exact c50 q3 q6 q9 e
  have c126 (q3 : p0v12 = false) (q6 : p0v23 = false) (q9 : p1v12 = true) (q15 : p2v12 = true) : False := by
    rcases splitBoolean p2v23 with e | e
    · exact c125 q3 q6 q9 e
    · exact c52 q3 q6 q15 e
  have c127 (q2 : p0v1 = false) (q3 : p0v12 = false) (q6 : p0v23 = false) (q9 : p1v12 = true) (q14 : p2v1 = false) : False := by
    rcases splitBoolean p2v12 with e | e
    · exact c7 q2 q3 q14 e
    · exact c126 q3 q6 q9 e
  have c128 (q3 : p0v12 = false) (q4 : p0v21 = true) (q6 : p0v23 = false) (q9 : p1v12 = true) (q14 : p2v1 = false) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c127 e q3 q6 q9 q14
    · exact c17 e q4 q14 q16
  have c129 (q3 : p0v12 = false) (q4 : p0v21 = true) (q6 : p0v23 = false) (q9 : p1v12 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p2v1 with e | e
    · exact c128 q3 q4 q6 q9 e q16
    · exact c100 q3 q6 q9 e q16
  have c130 (q1 : p0v0 = true) (q3 : p0v12 = false) (q4 : p0v21 = true) (q9 : p1v12 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c129 q3 q4 e q9 q16
    · exact c57 q1 q4 e
  have c131 (q3 : p0v12 = false) (q4 : p0v21 = true) (q8 : p1v1 = true) (q9 : p1v12 = true) (q10 : p1v21 = false) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c124 e q3 q4 q8 q9 q10 q13 q16
    · exact c130 e q3 q4 q9 q16
  have c132 (q1 : p0v0 = false) (q3 : p0v12 = true) (q4 : p0v21 = true) (q8 : p1v1 = true) (q10 : p1v21 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c120 q1 e q8 q10 q13
    · exact c41 q3 q4 e
  have c133 (q3 : p0v12 = true) (q4 : p0v21 = true) (q8 : p1v1 = true) (q10 : p1v21 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c132 e q3 q4 q8 q10 q13
    · exact c25 e q3 q4
  have c134 (q4 : p0v21 = true) (q8 : p1v1 = true) (q9 : p1v12 = true) (q10 : p1v21 = false) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c131 e q4 q8 q9 q10 q13 q16
    · exact c133 e q4 q8 q10 q13
  have c135 (q4 : p0v21 = true) (q8 : p1v1 = true) (q10 : p1v21 = false) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c116 q4 q8 e q10
    · exact c134 q4 q8 e q10 q13 q16
  have c136 (q4 : p0v21 = true) (q10 : p1v21 = false) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v1 with e | e
    · exact c106 q4 e q10 q13 q16
    · exact c135 q4 e q10 q13 q16
  have c137 (q10 : p1v21 = false) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v21 with e | e
    · exact c12 e q10 q16
    · exact c136 e q10 q13 q16
  have c138 (q1 : p0v0 = false) (q3 : p0v12 = true) (q5 : p0v22 = true) (q6 : p0v23 = false) : False := by
    rcases splitBoolean p0v21 with e | e
    · exact c54 q1 e q6
    · exact c41 q3 e q5
  have c139 (q1 : p0v0 = false) (q5 : p0v22 = true) (q6 : p0v23 = false) (q9 : p1v12 = true) (q12 : p1v23 = true) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c50 e q6 q9 q12
    · exact c138 q1 e q5 q6
  have c140 (q1 : p0v0 = false) (q2 : p0v1 = true) (q5 : p0v22 = true) (q9 : p1v12 = true) (q12 : p1v23 = true) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c139 q1 q5 e q9 q12
    · exact c63 q2 q5 e
  have c141 (q1 : p0v0 = false) (q2 : p0v1 = true) (q5 : p0v22 = true) (q8 : p1v1 = false) (q9 : p1v12 = true) (q11 : p1v22 = false) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c61 q8 q11 e
    · exact c140 q1 q2 q5 q9 e
  have c142 (q1 : p0v0 = false) (q5 : p0v22 = true) (q7 : p1v0 = false) (q8 : p1v1 = false) (q9 : p1v12 = true) (q11 : p1v22 = false) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c0 q1 e q7 q8
    · exact c141 q1 e q5 q8 q9 q11
  have c143 (q5 : p0v22 = true) (q7 : p1v0 = false) (q8 : p1v1 = false) (q9 : p1v12 = true) (q11 : p1v22 = false) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c142 e q5 q7 q8 q9 q11
    · exact c32 e q5 q7 q11
  have c144 (q7 : p1v0 = false) (q8 : p1v1 = false) (q9 : p1v12 = true) (q11 : p1v22 = false) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c28 e q11 q17
    · exact c143 e q7 q8 q9 q11
  have c145 (q7 : p1v0 = false) (q8 : p1v1 = false) (q9 : p1v12 = true) (q11 : p1v22 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c144 q7 q8 q9 q11 e
    · exact c37 q7 q11 q13 e
  have c146 (q7 : p1v0 = false) (q8 : p1v1 = false) (q9 : p1v12 = true) (q10 : p1v21 = true) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p1v22 with e | e
    · exact c145 q7 q8 q9 e q13
    · exact c42 q9 q10 e
  have c147 (q7 : p1v0 = false) (q8 : p1v1 = false) (q10 : p1v21 = true) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c10 q7 q8 e
    · exact c146 q7 q8 e q10 q13
  have c148 (q1 : p0v0 = false) (q3 : p0v12 = false) (q5 : p0v22 = true) (q6 : p0v23 = true) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c9 q1 e q3
    · exact c63 e q5 q6
  have c149 (q1 : p0v0 = false) (q3 : p0v12 = false) (q5 : p0v22 = true) (q9 : p1v12 = true) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c100 q3 e q9 q14 q16
    · exact c148 q1 q3 q5 e
  have c150 (q1 : p0v0 = false) (q3 : p0v12 = false) (q5 : p0v22 = true) (q7 : p1v0 = false) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c3 q1 q3 q7 e
    · exact c149 q1 q3 q5 e q14 q16
  have c151 (q4 : p0v21 = false) (q5 : p0v22 = true) (q6 : p0v23 = true) (q8 : p1v1 = true) (q10 : p1v21 = true) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c18 e q4 q8 q10
    · exact c63 e q5 q6
  have c152 (q1 : p0v0 = false) (q4 : p0v21 = false) (q5 : p0v22 = true) (q8 : p1v1 = true) (q10 : p1v21 = true) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c54 q1 q4 e
    · exact c151 q4 q5 e q8 q10
  have c153 (q1 : p0v0 = false) (q3 : p0v12 = true) (q5 : p0v22 = true) (q8 : p1v1 = true) (q10 : p1v21 = true) : False := by
    rcases splitBoolean p0v21 with e | e
    · exact c152 q1 e q5 q8 q10
    · exact c41 q3 e q5
  have c154 (q1 : p0v0 = false) (q5 : p0v22 = true) (q7 : p1v0 = false) (q8 : p1v1 = true) (q10 : p1v21 = true) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c150 q1 e q5 q7 q14 q16
    · exact c153 q1 e q5 q8 q10
  have c155 (q5 : p0v22 = true) (q7 : p1v0 = false) (q8 : p1v1 = true) (q10 : p1v21 = true) (q11 : p1v22 = false) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c154 e q5 q7 q8 q10 q14 q16
    · exact c32 e q5 q7 q11
  have c156 (q7 : p1v0 = false) (q8 : p1v1 = true) (q10 : p1v21 = true) (q11 : p1v22 = false) (q14 : p2v1 = true) (q16 : p2v21 = false) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c28 e q11 q17
    · exact c155 e q7 q8 q10 q11 q14 q16
  have c157 (q7 : p1v0 = false) (q8 : p1v1 = true) (q10 : p1v21 = true) (q11 : p1v22 = false) (q13 : p2v0 = true) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c156 q7 q8 q10 q11 q14 q16 e
    · exact c37 q7 q11 q13 e
  have c158 (q3 : p0v12 = false) (q4 : p0v21 = false) (q6 : p0v23 = true) (q8 : p1v1 = true) (q10 : p1v21 = true) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c38 q3 q4 e
    · exact c151 q4 e q6 q8 q10
  have c159 (q1 : p0v0 = true) (q3 : p0v12 = false) (q6 : p0v23 = true) (q8 : p1v1 = true) (q10 : p1v21 = true) : False := by
    rcases splitBoolean p0v21 with e | e
    · exact c158 q3 e q6 q8 q10
    · exact c57 q1 e q6
  have c160 (q3 : p0v12 = false) (q6 : p0v23 = true) (q7 : p1v0 = false) (q8 : p1v1 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c3 e q3 q7 q9
    · exact c159 e q3 q6 q8 q10
  have c161 (q6 : p0v23 = true) (q7 : p1v0 = false) (q8 : p1v1 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q12 : p1v23 = false) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c160 e q6 q7 q8 q9 q10
    · exact c48 e q6 q9 q12
  have c162 (q7 : p1v0 = false) (q8 : p1v1 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q12 : p1v23 = false) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c44 e q12 q18
    · exact c161 e q7 q8 q9 q10 q12
  have c163 (q9 : p1v12 = false) (q12 : p1v23 = false) (q14 : p2v1 = true) (q16 : p2v21 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p2v12 with e | e
    · exact c97 q14 e q16 q18
    · exact c53 q9 q12 e q18
  have c164 (q7 : p1v0 = false) (q8 : p1v1 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q12 : p1v23 = false) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p2v23 with e | e
    · exact c162 q7 q8 q9 q10 q12 e
    · exact c163 q9 q12 q14 q16 e
  have c165 (q7 : p1v0 = false) (q8 : p1v1 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q11 : p1v22 = true) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c164 q7 q8 q9 q10 e q14 q16
    · exact c64 q8 q11 e
  have c166 (q7 : p1v0 = false) (q8 : p1v1 = true) (q10 : p1v21 = true) (q11 : p1v22 = true) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c165 q7 q8 e q10 q11 q14 q16
    · exact c42 e q10 q11
  have c167 (q7 : p1v0 = false) (q8 : p1v1 = true) (q10 : p1v21 = true) (q13 : p2v0 = true) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v22 with e | e
    · exact c157 q7 q8 q10 e q13 q14 q16
    · exact c166 q7 q8 q10 e q14 q16
  have c168 (q7 : p1v0 = false) (q8 : p1v1 = true) (q10 : p1v21 = true) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p2v1 with e | e
    · exact c19 q8 q10 e q16
    · exact c167 q7 q8 q10 q13 e q16
  have c169 (q7 : p1v0 = false) (q10 : p1v21 = true) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v1 with e | e
    · exact c147 q7 e q10 q13
    · exact c168 q7 e q10 q13 q16
  have c170 (q1 : p0v0 = false) (q3 : p0v12 = false) (q7 : p1v0 = true) (q9 : p1v12 = false) (q12 : p1v23 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c93 q1 e q7 q13
    · exact c108 q1 q3 e q9 q12
  have c171 (q2 : p0v1 = true) (q3 : p0v12 = false) (q4 : p0v21 = false) (q6 : p0v23 = true) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c38 q3 q4 e
    · exact c63 q2 e q6
  have c172 (q3 : p0v12 = false) (q4 : p0v21 = false) (q6 : p0v23 = true) (q8 : p1v1 = false) (q9 : p1v12 = false) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c6 e q3 q8 q9
    · exact c171 e q3 q4 q6
  have c173 (q3 : p0v12 = false) (q4 : p0v21 = false) (q6 : p0v23 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) : False := by
    rcases splitBoolean p1v1 with e | e
    · exact c172 q3 q4 q6 e q9
    · exact c158 q3 q4 q6 e q10
  have c174 (q1 : p0v0 = true) (q3 : p0v12 = false) (q6 : p0v23 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) : False := by
    rcases splitBoolean p0v21 with e | e
    · exact c173 q3 e q6 q9 q10
    · exact c57 q1 e q6
  have c175 (q3 : p0v12 = false) (q6 : p0v23 = true) (q7 : p1v0 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q12 : p1v23 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c170 e q3 q7 q9 q12 q13
    · exact c174 e q3 q6 q9 q10
  have c176 (q6 : p0v23 = true) (q7 : p1v0 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q12 : p1v23 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c175 e q6 q7 q9 q10 q12 q13
    · exact c48 e q6 q9 q12
  have c177 (q7 : p1v0 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q12 : p1v23 = false) (q13 : p2v0 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c44 e q12 q18
    · exact c176 e q7 q9 q10 q12 q13
  have c178 (q9 : p1v12 = false) (q10 : p1v21 = true) (q14 : p2v1 = false) (q15 : p2v12 = false) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v1 with e | e
    · exact c8 e q9 q14 q15
    · exact c19 e q10 q14 q16
  have c179 (q9 : p1v12 = false) (q10 : p1v21 = true) (q15 : p2v12 = false) (q16 : p2v21 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p2v1 with e | e
    · exact c178 q9 q10 e q15 q16
    · exact c97 e q15 q16 q18
  have c180 (q9 : p1v12 = false) (q10 : p1v21 = true) (q12 : p1v23 = false) (q16 : p2v21 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p2v12 with e | e
    · exact c179 q9 q10 e q16 q18
    · exact c53 q9 q12 e q18
  have c181 (q7 : p1v0 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q12 : p1v23 = false) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p2v23 with e | e
    · exact c177 q7 q9 q10 q12 q13 e
    · exact c180 q9 q10 q12 q16 e
  have c182 (q7 : p1v0 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c181 q7 q9 q10 e q13 q16
    · exact c58 q7 q10 e
  have c183 (q7 : p1v0 = true) (q10 : p1v21 = true) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c182 q7 e q10 q13 q16
    · exact c26 q7 e q10
  have c184 (q10 : p1v21 = true) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v0 with e | e
    · exact c169 e q10 q13 q16
    · exact c183 e q10 q13 q16
  have c185 (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v21 with e | e
    · exact c137 e q13 q16
    · exact c184 e q13 q16
  have c186 (q16 : p2v21 = false) : False := by
    rcases splitBoolean p2v0 with e | e
    · exact c91 e q16
    · exact c185 e q16
  have c187 (q1 : p0v0 = false) (q5 : p0v22 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c30 q1 q5 q13 e
    · exact c65 q14 e q18
  have c188 (q1 : p0v0 = false) (q2 : p0v1 = true) (q6 : p0v23 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c187 q1 e q13 q14 q18
    · exact c63 q2 e q6
  have c189 (q1 : p0v0 = false) (q2 : p0v1 = true) (q3 : p0v12 = true) (q6 : p0v23 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) : False := by
    rcases splitBoolean p2v23 with e | e
    · exact c49 q3 q6 q15 e
    · exact c188 q1 q2 q6 q13 q14 e
  have c190 (q1 : p0v0 = false) (q2 : p0v1 = true) (q3 : p0v12 = true) (q4 : p0v21 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c54 q1 q4 e
    · exact c189 q1 q2 q3 e q13 q14 q15
  have c191 (q1 : p0v0 = false) (q3 : p0v12 = true) (q4 : p0v21 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c20 e q4 q14 q16
    · exact c190 q1 e q3 q4 q13 q14 q15
  have c192 (q7 : p1v0 = true) (q9 : p1v12 = false) (q11 : p1v22 = false) (q12 : p1v23 = true) : False := by
    rcases splitBoolean p1v21 with e | e
    · exact c39 q9 e q11
    · exact c58 q7 e q12
  have c193 (q1 : p0v0 = false) (q5 : p0v22 = false) (q7 : p1v0 = true) (q9 : p1v12 = false) (q12 : p1v23 = true) : False := by
    rcases splitBoolean p1v22 with e | e
    · exact c192 q7 q9 e q12
    · exact c34 q1 q5 q7 e
  have c194 (q1 : p0v0 = false) (q5 : p0v22 = false) (q9 : p1v12 = false) (q12 : p1v23 = true) (q13 : p2v0 = false) (q15 : p2v12 = false) : False := by
    rcases splitBoolean p1v0 with e | e
    · exact c5 e q9 q13 q15
    · exact c193 q1 q5 e q9 q12
  have c195 (q1 : p0v0 = false) (q5 : p0v22 = false) (q12 : p1v23 = true) (q13 : p2v0 = false) (q15 : p2v12 = false) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c194 q1 q5 e q12 q13 q15
    · exact c51 e q12 q15 q18
  have c196 (q1 : p0v0 = false) (q5 : p0v22 = false) (q6 : p0v23 = false) (q13 : p2v0 = false) (q15 : p2v12 = false) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c44 q6 e q18
    · exact c195 q1 q5 e q13 q15 q18
  have c197 (q1 : p0v0 = false) (q3 : p0v12 = true) (q5 : p0v22 = false) (q13 : p2v0 = false) (q15 : p2v12 = false) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c196 q1 q5 e q13 q15 q18
    · exact c49 q3 e q15 q18
  have c198 (q1 : p0v0 = false) (q3 : p0v12 = true) (q5 : p0v22 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q17 : p2v22 = true) : False := by
    rcases splitBoolean p2v23 with e | e
    · exact c197 q1 q3 q5 q13 q15 e
    · exact c65 q14 q17 e
  have c199 (q1 : p0v0 = false) (q3 : p0v12 = true) (q5 : p0v22 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c30 q1 q5 q13 e
    · exact c198 q1 q3 q5 q13 q14 q15 e
  have c200 (q1 : p0v0 = false) (q3 : p0v12 = true) (q4 : p0v21 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c199 q1 q3 e q13 q14 q15
    · exact c41 q3 q4 e
  have c201 (q1 : p0v0 = false) (q3 : p0v12 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v21 with e | e
    · exact c191 q1 q3 e q13 q14 q15 q16
    · exact c200 q1 q3 e q13 q14 q15
  have c202 (q1 : p0v0 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c4 q1 e q13 q15
    · exact c201 q1 e q13 q14 q15 q16
  have c203 (q7 : p1v0 = false) (q10 : p1v21 = false) (q11 : p1v22 = true) (q14 : p2v1 = true) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p1v1 with e | e
    · exact c21 e q10 q14 q16
    · exact c117 q7 e q10 q11
  have c204 (q7 : p1v0 = false) (q9 : p1v12 = true) (q11 : p1v22 = true) (q14 : p2v1 = true) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p1v21 with e | e
    · exact c203 q7 e q11 q14 q16
    · exact c42 q9 e q11
  have c205 (q7 : p1v0 = false) (q11 : p1v22 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c5 q7 e q13 q15
    · exact c204 q7 e q11 q14 q16
  have c206 (q11 : p1v22 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p1v0 with e | e
    · exact c205 e q11 q13 q14 q15 q16
    · exact c35 e q11 q13 q17
  have c207 (q5 : p0v22 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p1v22 with e | e
    · exact c28 q5 e q17
    · exact c206 e q13 q14 q15 q16 q17
  have c208 (q10 : p1v21 = false) (q11 : p1v22 = true) (q12 : p1v23 = true) (q14 : p2v1 = true) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p1v1 with e | e
    · exact c21 e q10 q14 q16
    · exact c64 e q11 q12
  have c209 (q9 : p1v12 = false) (q10 : p1v21 = false) (q12 : p1v23 = true) (q14 : p2v1 = true) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p1v22 with e | e
    · exact c39 q9 q10 e
    · exact c208 q10 e q12 q14 q16
  have c210 (q7 : p1v0 = true) (q9 : p1v12 = false) (q12 : p1v23 = true) (q14 : p2v1 = true) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p1v21 with e | e
    · exact c209 q9 e q12 q14 q16
    · exact c58 q7 e q12
  have c211 (q9 : p1v12 = false) (q12 : p1v23 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p1v0 with e | e
    · exact c5 e q9 q13 q15
    · exact c210 e q9 q12 q14 q16
  have c212 (q12 : p1v23 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c211 e q12 q13 q14 q15 q16
    · exact c51 e q12 q15 q18
  have c213 (q6 : p0v23 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c44 q6 e q18
    · exact c212 e q13 q14 q15 q16 q18
  have c214 (q3 : p0v12 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c213 e q13 q14 q15 q16 q18
    · exact c49 q3 e q15 q18
  have c215 (q3 : p0v12 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q17 : p2v22 = true) : False := by
    rcases splitBoolean p2v23 with e | e
    · exact c214 q3 q13 q14 q15 q16 e
    · exact c65 q14 q17 e
  have c216 (q3 : p0v12 = true) (q5 : p0v22 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c207 q5 q13 q14 q15 q16 e
    · exact c215 q3 q13 q14 q15 q16 e
  have c217 (q4 : p0v21 = false) (q5 : p0v22 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c38 e q4 q5
    · exact c216 e q5 q13 q14 q15 q16
  have c218 (q6 : p0v23 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q17 : p2v22 = true) : False := by
    rcases splitBoolean p2v23 with e | e
    · exact c213 q6 q13 q14 q15 q16 e
    · exact c65 q14 q17 e
  have c219 (q2 : p0v1 = true) (q5 : p0v22 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q17 : p2v22 = true) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c218 e q13 q14 q15 q16 q17
    · exact c63 q2 q5 e
  have c220 (q1 : p0v0 = true) (q2 : p0v1 = true) (q5 : p0v22 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c33 q1 q5 q13 e
    · exact c219 q2 q5 q13 q14 q15 q16 e
  have c221 (q1 : p0v0 = true) (q2 : p0v1 = true) (q4 : p0v21 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c217 q4 e q13 q14 q15 q16
    · exact c220 q1 q2 e q13 q14 q15 q16
  have c222 (q1 : p0v0 = true) (q4 : p0v21 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c20 e q4 q14 q16
    · exact c221 q1 e q4 q13 q14 q15 q16
  have c223 (q1 : p0v0 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c207 e q13 q14 q15 q16 q17
    · exact c33 q1 e q13 q17
  have c224 (q1 : p0v0 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c223 q1 q13 q14 q15 q16 e
    · exact c65 q14 e q18
  have c225 (q1 : p0v0 = true) (q3 : p0v12 = false) (q6 : p0v23 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p2v23 with e | e
    · exact c46 q3 q6 q15 e
    · exact c224 q1 q13 q14 q15 q16 e
  have c226 (q1 : p0v0 = true) (q3 : p0v12 = false) (q4 : p0v21 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c225 q1 q3 e q13 q14 q15 q16
    · exact c57 q1 q4 e
  have c227 (q1 : p0v0 = true) (q4 : p0v21 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c226 q1 e q4 q13 q14 q15 q16
    · exact c25 q1 e q4
  have c228 (q1 : p0v0 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v21 with e | e
    · exact c222 q1 e q13 q14 q15 q16
    · exact c227 q1 e q13 q14 q15 q16
  have c229 (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c202 e q13 q14 q15 q16
    · exact c228 e q13 q14 q15 q16
  have c230 (q13 : p2v0 = false) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p2v1 with e | e
    · exact c11 q13 e q15
    · exact c229 q13 e q15 q16
  have c231 (q1 : p0v0 = true) (q2 : p0v1 = false) (q6 : p0v23 = true) (q14 : p2v1 = true) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v21 with e | e
    · exact c20 q2 e q14 q16
    · exact c57 q1 e q6
  have c232 (q2 : p0v1 = false) (q3 : p0v12 = false) (q6 : p0v23 = true) (q14 : p2v1 = true) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c9 e q2 q3
    · exact c231 e q2 q6 q14 q16
  have c233 (q2 : p0v1 = false) (q3 : p0v12 = false) (q6 : p0v23 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p2v1 with e | e
    · exact c7 q2 q3 e q15
    · exact c232 q2 q3 q6 e q16
  have c234 (q7 : p1v0 = false) (q9 : p1v12 = true) (q11 : p1v22 = true) (q12 : p1v23 = false) : False := by
    rcases splitBoolean p1v21 with e | e
    · exact c55 q7 e q12
    · exact c42 q9 e q11
  have c235 (q1 : p0v0 = false) (q5 : p0v22 = false) (q9 : p1v12 = true) (q11 : p1v22 = true) (q12 : p1v23 = false) : False := by
    rcases splitBoolean p1v0 with e | e
    · exact c234 e q9 q11 q12
    · exact c34 q1 q5 e q11
  have c236 (q1 : p0v0 = false) (q5 : p0v22 = false) (q9 : p1v12 = true) (q12 : p1v23 = false) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p1v22 with e | e
    · exact c28 q5 e q17
    · exact c235 q1 q5 q9 e q12
  have c237 (q1 : p0v0 = false) (q5 : p0v22 = false) (q9 : p1v12 = true) (q12 : p1v23 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c236 q1 q5 q9 q12 e
    · exact c36 q1 q5 q13 e
  have c238 (q4 : p0v21 = true) (q5 : p0v22 = false) (q6 : p0v23 = true) (q9 : p1v12 = true) (q12 : p1v23 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c237 e q5 q9 q12 q13
    · exact c57 e q4 q6
  have c239 (q3 : p0v12 = false) (q5 : p0v22 = false) (q6 : p0v23 = true) (q9 : p1v12 = true) (q12 : p1v23 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p0v21 with e | e
    · exact c38 q3 e q5
    · exact c238 e q5 q6 q9 q12 q13
  have c240 (q2 : p0v1 = true) (q3 : p0v12 = false) (q6 : p0v23 = true) (q9 : p1v12 = true) (q12 : p1v23 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c239 q3 e q6 q9 q12 q13
    · exact c63 q2 e q6
  have c241 (q3 : p0v12 = false) (q6 : p0v23 = true) (q9 : p1v12 = true) (q12 : p1v23 = false) (q13 : p2v0 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c233 e q3 q6 q15 q16
    · exact c240 e q3 q6 q9 q12 q13
  have c242 (q6 : p0v23 = true) (q9 : p1v12 = true) (q12 : p1v23 = false) (q13 : p2v0 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c241 e q6 q9 q12 q13 q15 q16
    · exact c49 e q6 q15 q18
  have c243 (q6 : p0v23 = true) (q12 : p1v23 = false) (q13 : p2v0 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c47 e q12 q15 q18
    · exact c242 q6 e q12 q13 q15 q16 q18
  have c244 (q12 : p1v23 = false) (q13 : p2v0 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c44 e q12 q18
    · exact c243 e q12 q13 q15 q16 q18
  have c245 (q1 : p0v0 = false) (q5 : p0v22 = true) (q7 : p1v0 = false) (q8 : p1v1 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c3 q1 e q7 q9
    · exact c153 q1 e q5 q8 q10
  have c246 (q5 : p0v22 = true) (q7 : p1v0 = false) (q8 : p1v1 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q11 : p1v22 = false) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c245 e q5 q7 q8 q9 q10
    · exact c32 e q5 q7 q11
  have c247 (q7 : p1v0 = false) (q8 : p1v1 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q11 : p1v22 = false) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c28 e q11 q17
    · exact c246 e q7 q8 q9 q10 q11
  have c248 (q7 : p1v0 = false) (q8 : p1v1 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q11 : p1v22 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c247 q7 q8 q9 q10 q11 e
    · exact c37 q7 q11 q13 e
  have c249 (q7 : p1v0 = false) (q8 : p1v1 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q12 : p1v23 = true) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p1v22 with e | e
    · exact c248 q7 q8 q9 q10 e q13
    · exact c64 q8 e q12
  have c250 (q7 : p1v0 = false) (q8 : p1v1 = true) (q9 : p1v12 = false) (q12 : p1v23 = true) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p1v21 with e | e
    · exact c23 q7 q9 e
    · exact c249 q7 q8 q9 e q12 q13
  have c251 (q7 : p1v0 = false) (q9 : p1v12 = false) (q12 : p1v23 = true) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p1v1 with e | e
    · exact c10 q7 e q9
    · exact c250 q7 e q9 q12 q13
  have c252 (q9 : p1v12 = false) (q11 : p1v22 = true) (q12 : p1v23 = true) (q14 : p2v1 = false) (q15 : p2v12 = false) : False := by
    rcases splitBoolean p1v1 with e | e
    · exact c8 e q9 q14 q15
    · exact c64 e q11 q12
  have c253 (q9 : p1v12 = false) (q10 : p1v21 = false) (q11 : p1v22 = true) (q12 : p1v23 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p2v1 with e | e
    · exact c252 q9 q11 q12 e q15
    · exact c208 q10 q11 q12 e q16
  have c254 (q9 : p1v12 = false) (q10 : p1v21 = false) (q12 : p1v23 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p1v22 with e | e
    · exact c39 q9 q10 e
    · exact c253 q9 q10 e q12 q15 q16
  have c255 (q7 : p1v0 = true) (q9 : p1v12 = false) (q12 : p1v23 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p1v21 with e | e
    · exact c254 q9 e q12 q15 q16
    · exact c58 q7 e q12
  have c256 (q9 : p1v12 = false) (q12 : p1v23 = true) (q13 : p2v0 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p1v0 with e | e
    · exact c251 e q9 q12 q13
    · exact c255 e q9 q12 q15 q16
  have c257 (q12 : p1v23 = true) (q13 : p2v0 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c256 e q12 q13 q15 q16
    · exact c51 e q12 q15 q18
  have c258 (q13 : p2v0 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c244 e q13 q15 q16 q18
    · exact c257 e q13 q15 q16 q18
  have c259 (q13 : p2v0 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p2v23 with e | e
    · exact c258 q13 q15 q16 e
    · exact c59 q13 q16 e
  have c260 (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p2v0 with e | e
    · exact c230 e q15 q16
    · exact c259 e q15 q16
  have c261 (q6 : p0v23 = false) (q7 : p1v0 = true) (q9 : p1v12 = false) (q11 : p1v22 = false) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c44 q6 e q18
    · exact c192 q7 q9 q11 e
  have c262 (q3 : p0v12 = false) (q6 : p0v23 = false) (q7 : p1v0 = true) (q11 : p1v22 = false) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c261 q6 q7 e q11 q18
    · exact c125 q3 q6 e q18
  have c263 (q2 : p0v1 = true) (q3 : p0v12 = false) (q5 : p0v22 = true) (q7 : p1v0 = true) (q11 : p1v22 = false) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c262 q3 e q7 q11 q18
    · exact c63 q2 q5 e
  have c264 (q1 : p0v0 = false) (q3 : p0v12 = false) (q5 : p0v22 = true) (q7 : p1v0 = true) (q11 : p1v22 = false) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c9 q1 e q3
    · exact c263 e q3 q5 q7 q11 q18
  have c265 (q4 : p0v21 = false) (q5 : p0v22 = true) (q6 : p0v23 = true) (q14 : p2v1 = true) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c20 e q4 q14 q16
    · exact c63 e q5 q6
  have c266 (q1 : p0v0 = false) (q4 : p0v21 = false) (q5 : p0v22 = true) (q14 : p2v1 = true) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c54 q1 q4 e
    · exact c265 q4 q5 e q14 q16
  have c267 (q1 : p0v0 = false) (q3 : p0v12 = true) (q5 : p0v22 = true) (q14 : p2v1 = true) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v21 with e | e
    · exact c266 q1 e q5 q14 q16
    · exact c41 q3 e q5
  have c268 (q1 : p0v0 = false) (q5 : p0v22 = true) (q7 : p1v0 = true) (q11 : p1v22 = false) (q14 : p2v1 = true) (q16 : p2v21 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c264 q1 e q5 q7 q11 q18
    · exact c267 q1 e q5 q14 q16
  have c269 (q1 : p0v0 = false) (q5 : p0v22 = true) (q7 : p1v0 = true) (q11 : p1v22 = false) (q16 : p2v21 = true) (q17 : p2v22 = false) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p2v1 with e | e
    · exact c62 e q17 q18
    · exact c268 q1 q5 q7 q11 e q16 q18
  have c270 (q1 : p0v0 = false) (q5 : p0v22 = true) (q6 : p0v23 = true) (q13 : p2v0 = false) (q14 : p2v1 = false) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c1 q1 e q13 q14
    · exact c63 e q5 q6
  have c271 (q1 : p0v0 = false) (q4 : p0v21 = false) (q5 : p0v22 = true) (q6 : p0v23 = true) (q13 : p2v0 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p2v1 with e | e
    · exact c270 q1 q5 q6 q13 e
    · exact c265 q4 q5 q6 e q16
  have c272 (q1 : p0v0 = false) (q4 : p0v21 = false) (q5 : p0v22 = true) (q13 : p2v0 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c54 q1 q4 e
    · exact c271 q1 q4 q5 e q13 q16
  have c273 (q1 : p0v0 = false) (q5 : p0v22 = true) (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p0v21 with e | e
    · exact c272 q1 e q5 q13 q16
    · exact c72 q1 e q5 q15 q18
  have c274 (q1 : p0v0 = false) (q5 : p0v22 = true) (q7 : p1v0 = true) (q11 : p1v22 = false) (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = true) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p2v23 with e | e
    · exact c269 q1 q5 q7 q11 q16 q17 e
    · exact c273 q1 q5 q13 q15 q16 e
  have c275 (q5 : p0v22 = true) (q7 : p1v0 = true) (q11 : p1v22 = false) (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = true) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c274 e q5 q7 q11 q13 q15 q16 q17
    · exact c33 e q5 q13 q17
  have c276 (q5 : p0v22 = true) (q11 : p1v22 = false) (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = true) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p1v0 with e | e
    · exact c31 e q11 q13 q17
    · exact c275 q5 e q11 q13 q15 q16 q17
  have c277 (q11 : p1v22 = false) (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = true) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c28 e q11 q17
    · exact c276 e q11 q13 q15 q16 q17
  have c278 (q7 : p1v0 = false) (q11 : p1v22 = true) (q12 : p1v23 = true) (q13 : p2v0 = false) (q14 : p2v1 = false) : False := by
    rcases splitBoolean p1v1 with e | e
    · exact c2 q7 e q13 q14
    · exact c64 e q11 q12
  have c279 (q7 : p1v0 = false) (q10 : p1v21 = false) (q11 : p1v22 = true) (q12 : p1v23 = true) (q13 : p2v0 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p2v1 with e | e
    · exact c278 q7 q11 q12 q13 e
    · exact c203 q7 q10 q11 e q16
  have c280 (q7 : p1v0 = false) (q10 : p1v21 = false) (q11 : p1v22 = true) (q13 : p2v0 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c55 q7 q10 e
    · exact c279 q7 q10 q11 e q13 q16
  have c281 (q7 : p1v0 = false) (q8 : p1v1 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q11 : p1v22 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c162 q7 q8 q9 q10 e q18
    · exact c64 q8 q11 e
  have c282 (q7 : p1v0 = false) (q9 : p1v12 = false) (q10 : p1v21 = true) (q11 : p1v22 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p1v1 with e | e
    · exact c10 q7 e q9
    · exact c281 q7 e q9 q10 q11 q18
  have c283 (q7 : p1v0 = false) (q10 : p1v21 = true) (q11 : p1v22 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c282 q7 e q10 q11 q18
    · exact c42 e q10 q11
  have c284 (q7 : p1v0 = false) (q10 : p1v21 = true) (q11 : p1v22 = true) (q15 : p2v12 = true) : False := by
    rcases splitBoolean p2v23 with e | e
    · exact c283 q7 q10 q11 e
    · exact c84 q7 q10 q11 q15 e
  have c285 (q7 : p1v0 = false) (q11 : p1v22 = true) (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p1v21 with e | e
    · exact c280 q7 e q11 q13 q16
    · exact c284 q7 e q11 q15
  have c286 (q11 : p1v22 = true) (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = true) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p1v0 with e | e
    · exact c285 e q11 q13 q15 q16
    · exact c35 e q11 q13 q17
  have c287 (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = true) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p1v22 with e | e
    · exact c277 e q13 q15 q16 q17
    · exact c286 e q13 q15 q16 q17
  have c288 (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c287 q13 q15 q16 e
    · exact c43 q15 q16 e
  have c289 (q15 : p2v12 = true) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p2v0 with e | e
    · exact c288 e q15 q16
    · exact c27 e q15 q16
  have c290 (q16 : p2v21 = true) : False := by
    rcases splitBoolean p2v12 with e | e
    · exact c260 e q16
    · exact c289 e q16
  have c291  : False := by
    rcases splitBoolean p2v21 with e | e
    · exact c186 e
    · exact c290 e
  exact c291

/-- The selected fourteen constraints on the three physical supports are contradictory.
Each selected set lies entirely outside the exceptional ineligible mask 0xe070. -/
theorem impossible (A B C : Finset V)
    (bounds : ∀ r ∈ tests, good r.sites.length r.delta r.ex
      (count A r.sites) (count B r.sites) (count C r.sites)) : False := by
  apply incompatible (decide (0 ∈ A)) (decide (1 ∈ A)) (decide (12 ∈ A)) (decide (21 ∈ A)) (decide (22 ∈ A)) (decide (23 ∈ A)) (decide (0 ∈ B)) (decide (1 ∈ B)) (decide (12 ∈ B)) (decide (21 ∈ B)) (decide (22 ∈ B)) (decide (23 ∈ B)) (decide (0 ∈ C)) (decide (1 ∈ C)) (decide (12 ∈ C)) (decide (21 ∈ C)) (decide (22 ∈ C)) (decide (23 ∈ C))
  · apply core2d2e5 (decide (0 ∈ A)) (decide (1 ∈ A)) (decide (0 ∈ B)) (decide (1 ∈ B)) (decide (0 ∈ C)) (decide (1 ∈ C))
    have h := bounds (⟨[0,1],2,5⟩) (by decide)
    change good 2 2 5 (count A [0,1]) (count B [0,1]) (count C [0,1]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
  · apply core2d2e5 (decide (0 ∈ A)) (decide (12 ∈ A)) (decide (0 ∈ B)) (decide (12 ∈ B)) (decide (0 ∈ C)) (decide (12 ∈ C))
    have h := bounds (⟨[0,12],2,5⟩) (by decide)
    change good 2 2 5 (count A [0,12]) (count B [0,12]) (count C [0,12]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
  · apply core2d2e5 (decide (1 ∈ A)) (decide (12 ∈ A)) (decide (1 ∈ B)) (decide (12 ∈ B)) (decide (1 ∈ C)) (decide (12 ∈ C))
    have h := bounds (⟨[1,12],2,5⟩) (by decide)
    change good 2 2 5 (count A [1,12]) (count B [1,12]) (count C [1,12]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
  · apply core3d3e6 (decide (0 ∈ A)) (decide (1 ∈ A)) (decide (12 ∈ A)) (decide (0 ∈ B)) (decide (1 ∈ B)) (decide (12 ∈ B)) (decide (0 ∈ C)) (decide (1 ∈ C)) (decide (12 ∈ C))
    have h := bounds (⟨[0,1,12],3,6⟩) (by decide)
    change good 3 3 6 (count A [0,1,12]) (count B [0,1,12]) (count C [0,1,12]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
  · apply core1d1e3 (decide (21 ∈ A)) (decide (21 ∈ B)) (decide (21 ∈ C))
    have h := bounds (⟨[21],1,3⟩) (by decide)
    change good 1 1 3 (count A [21]) (count B [21]) (count C [21]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
  · apply core2d2e6 (decide (1 ∈ A)) (decide (21 ∈ A)) (decide (1 ∈ B)) (decide (21 ∈ B)) (decide (1 ∈ C)) (decide (21 ∈ C))
    have h := bounds (⟨[1,21],2,6⟩) (by decide)
    change good 2 2 6 (count A [1,21]) (count B [1,21]) (count C [1,21]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
  · apply core3d3e8 (decide (0 ∈ A)) (decide (12 ∈ A)) (decide (21 ∈ A)) (decide (0 ∈ B)) (decide (12 ∈ B)) (decide (21 ∈ B)) (decide (0 ∈ C)) (decide (12 ∈ C)) (decide (21 ∈ C))
    have h := bounds (⟨[0,12,21],3,8⟩) (by decide)
    change good 3 3 8 (count A [0,12,21]) (count B [0,12,21]) (count C [0,12,21]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
  · apply core1d1e3 (decide (22 ∈ A)) (decide (22 ∈ B)) (decide (22 ∈ C))
    have h := bounds (⟨[22],1,3⟩) (by decide)
    change good 1 1 3 (count A [22]) (count B [22]) (count C [22]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
  · apply core2d2e6 (decide (0 ∈ A)) (decide (22 ∈ A)) (decide (0 ∈ B)) (decide (22 ∈ B)) (decide (0 ∈ C)) (decide (22 ∈ C))
    have h := bounds (⟨[0,22],2,6⟩) (by decide)
    change good 2 2 6 (count A [0,22]) (count B [0,22]) (count C [0,22]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
  · apply core3d3e8 (decide (12 ∈ A)) (decide (21 ∈ A)) (decide (22 ∈ A)) (decide (12 ∈ B)) (decide (21 ∈ B)) (decide (22 ∈ B)) (decide (12 ∈ C)) (decide (21 ∈ C)) (decide (22 ∈ C))
    have h := bounds (⟨[12,21,22],3,8⟩) (by decide)
    change good 3 3 8 (count A [12,21,22]) (count B [12,21,22]) (count C [12,21,22]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
  · apply core1d1e3 (decide (23 ∈ A)) (decide (23 ∈ B)) (decide (23 ∈ C))
    have h := bounds (⟨[23],1,3⟩) (by decide)
    change good 1 1 3 (count A [23]) (count B [23]) (count C [23]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
  · apply core2d2e6 (decide (12 ∈ A)) (decide (23 ∈ A)) (decide (12 ∈ B)) (decide (23 ∈ B)) (decide (12 ∈ C)) (decide (23 ∈ C))
    have h := bounds (⟨[12,23],2,6⟩) (by decide)
    change good 2 2 6 (count A [12,23]) (count B [12,23]) (count C [12,23]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
  · apply core3d3e8 (decide (0 ∈ A)) (decide (21 ∈ A)) (decide (23 ∈ A)) (decide (0 ∈ B)) (decide (21 ∈ B)) (decide (23 ∈ B)) (decide (0 ∈ C)) (decide (21 ∈ C)) (decide (23 ∈ C))
    have h := bounds (⟨[0,21,23],3,8⟩) (by decide)
    change good 3 3 8 (count A [0,21,23]) (count B [0,21,23]) (count C [0,21,23]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
  · apply core3d3e8 (decide (1 ∈ A)) (decide (22 ∈ A)) (decide (23 ∈ A)) (decide (1 ∈ B)) (decide (22 ∈ B)) (decide (23 ∈ B)) (decide (1 ∈ C)) (decide (22 ∈ C)) (decide (23 ∈ C))
    have h := bounds (⟨[1,22,23],3,8⟩) (by decide)
    change good 3 3 8 (count A [1,22,23]) (count B [1,22,23]) (count C [1,22,23]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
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
namespace Grant18948.Budget
open Geometry17245 CellTable18948 PEqualNP.Outside.L_meta_18948
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem exception (cert : Certified) {α : Type} [DecidableEq α] {R : Finset α} {W : α→Finset V} {Z : Finset V} {k r : Nat}
    (S : System R W Z k r) (z : Z=members 0xe070) (zr : r=0) : 49≤k := by
  by_contra! less
  have size:=S.size
  rw [z,zr,show (members 0xe070).card=6 by decide +kernel] at size
  have price:=(S.prices row164 cert.valid164 z zr).1
  have cap : hits R W (T row164)≤R.card := Finset.card_filter_le _ _
  rw [z,show row164.ex+row164.m=9 by decide +kernel,
    show (T row164).card+((T row164)\members 0xe070).card=6 by decide +kernel] at price
  obtain ⟨a,b,c,ab,ac,bc,er⟩:=triple R (by omega)
  apply SixSupport.impossible (W a) (W b) (W c)
  intro v hv
  simp only [SixSupport.tests,List.mem_cons,List.mem_nil_iff,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact singleRow S ab ac bc er row161 _ cert.valid161 z zr (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  · exact singleRow S ab ac bc er row162 _ cert.valid162 z zr (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  · exact singleRow S ab ac bc er row163 _ cert.valid163 z zr (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  · exact singleRow S ab ac bc er row164 _ cert.valid164 z zr (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  · exact singleRow S ab ac bc er row165 _ cert.valid165 z zr (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  · exact singleRow S ab ac bc er row166 _ cert.valid166 z zr (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  · exact singleRow S ab ac bc er row167 _ cert.valid167 z zr (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  · exact singleRow S ab ac bc er row168 _ cert.valid168 z zr (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  · exact singleRow S ab ac bc er row169 _ cert.valid169 z zr (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  · exact singleRow S ab ac bc er row170 _ cert.valid170 z zr (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  · exact singleRow S ab ac bc er row171 _ cert.valid171 z zr (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  · exact singleRow S ab ac bc er row172 _ cert.valid172 z zr (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  · exact singleRow S ab ac bc er row173 _ cert.valid173 z zr (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  · exact singleRow S ab ac bc er row174 _ cert.valid174 z zr (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)

theorem catalogMatch (cert : Certified) {α : Type} [DecidableEq α] {R : Finset α} {W : α→Finset V} {Z : Finset V} {k r : Nat} (i : Orbit54.R54) (hi : Z=Orbit54.rep i) (sys : System R W Z k r) (core : 46+r≤k) : 49≤k := by
  by_cases large : 49≤k
  · exact large
  have configs : r=0 ∨ r=1 ∨ r=2 := by omega
  fin_cases i
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid0 cert.block0 hi h0
    · exact standard sys cert.valid1 cert.block1 hi h1
    · exact standard sys cert.valid2 cert.block2 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid3 cert.block3 hi h0
    · exact standard sys cert.valid4 cert.block4 hi h1
    · exact standard sys cert.valid5 cert.block5 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid6 cert.block6 hi h0
    · exact standard sys cert.valid7 cert.block7 hi h1
    · exact standard sys cert.valid8 cert.block8 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid9 cert.block9 hi h0
    · exact standard sys cert.valid10 cert.block10 hi h1
    · exact standard sys cert.valid11 cert.block11 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid12 cert.block12 hi h0
    · exact standard sys cert.valid13 cert.block13 hi h1
    · exact standard sys cert.valid14 cert.block14 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid15 cert.block15 hi h0
    · exact standard sys cert.valid16 cert.block16 hi h1
    · exact standard sys cert.valid17 cert.block17 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid18 cert.block18 hi h0
    · exact standard sys cert.valid19 cert.block19 hi h1
    · exact standard sys cert.valid20 cert.block20 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid21 cert.block21 hi h0
    · exact standard sys cert.valid22 cert.block22 hi h1
    · exact standard sys cert.valid23 cert.block23 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid24 cert.block24 hi h0
    · exact standard sys cert.valid25 cert.block25 hi h1
    · exact standard sys cert.valid26 cert.block26 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid27 cert.block27 hi h0
    · exact standard sys cert.valid28 cert.block28 hi h1
    · exact standard sys cert.valid29 cert.block29 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid30 cert.block30 hi h0
    · exact standard sys cert.valid31 cert.block31 hi h1
    · exact standard sys cert.valid32 cert.block32 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid33 cert.block33 hi h0
    · exact standard sys cert.valid34 cert.block34 hi h1
    · exact standard sys cert.valid35 cert.block35 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid36 cert.block36 hi h0
    · exact standard sys cert.valid37 cert.block37 hi h1
    · exact standard sys cert.valid38 cert.block38 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid39 cert.block39 hi h0
    · exact standard sys cert.valid40 cert.block40 hi h1
    · exact standard sys cert.valid41 cert.block41 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid42 cert.block42 hi h0
    · exact standard sys cert.valid43 cert.block43 hi h1
    · exact standard sys cert.valid44 cert.block44 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid45 cert.block45 hi h0
    · exact standard sys cert.valid46 cert.block46 hi h1
    · exact standard sys cert.valid47 cert.block47 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid48 cert.block48 hi h0
    · exact standard sys cert.valid49 cert.block49 hi h1
    · exact standard sys cert.valid50 cert.block50 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid51 cert.block51 hi h0
    · exact standard sys cert.valid52 cert.block52 hi h1
    · exact standard sys cert.valid53 cert.block53 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid54 cert.block54 hi h0
    · exact standard sys cert.valid55 cert.block55 hi h1
    · exact standard sys cert.valid56 cert.block56 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid57 cert.block57 hi h0
    · exact standard sys cert.valid58 cert.block58 hi h1
    · exact standard sys cert.valid59 cert.block59 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid60 cert.block60 hi h0
    · exact standard sys cert.valid61 cert.block61 hi h1
    · exact standard sys cert.valid62 cert.block62 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid63 cert.block63 hi h0
    · exact standard sys cert.valid64 cert.block64 hi h1
    · exact standard sys cert.valid65 cert.block65 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid66 cert.block66 hi h0
    · exact standard sys cert.valid67 cert.block67 hi h1
    · exact standard sys cert.valid68 cert.block68 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid69 cert.block69 hi h0
    · exact standard sys cert.valid70 cert.block70 hi h1
    · exact standard sys cert.valid71 cert.block71 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid72 cert.block72 hi h0
    · exact standard sys cert.valid73 cert.block73 hi h1
    · exact standard sys cert.valid74 cert.block74 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid75 cert.block75 hi h0
    · exact standard sys cert.valid76 cert.block76 hi h1
    · exact standard sys cert.valid77 cert.block77 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid78 cert.block78 hi h0
    · exact standard sys cert.valid79 cert.block79 hi h1
    · exact standard sys cert.valid80 cert.block80 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid81 cert.block81 hi h0
    · exact standard sys cert.valid82 cert.block82 hi h1
    · exact standard sys cert.valid83 cert.block83 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid84 cert.block84 hi h0
    · exact standard sys cert.valid85 cert.block85 hi h1
    · exact standard sys cert.valid86 cert.block86 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid87 cert.block87 hi h0
    · exact standard sys cert.valid88 cert.block88 hi h1
    · exact standard sys cert.valid89 cert.block89 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid90 cert.block90 hi h0
    · exact standard sys cert.valid91 cert.block91 hi h1
    · exact standard sys cert.valid92 cert.block92 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid93 cert.block93 hi h0
    · exact standard sys cert.valid94 cert.block94 hi h1
    · exact standard sys cert.valid95 cert.block95 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid96 cert.block96 hi h0
    · exact standard sys cert.valid97 cert.block97 hi h1
    · exact standard sys cert.valid98 cert.block98 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid99 cert.block99 hi h0
    · exact standard sys cert.valid100 cert.block100 hi h1
    · exact standard sys cert.valid101 cert.block101 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid102 cert.block102 hi h0
    · exact standard sys cert.valid103 cert.block103 hi h1
    · exact standard sys cert.valid104 cert.block104 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid105 cert.block105 hi h0
    · exact standard sys cert.valid106 cert.block106 hi h1
    · exact standard sys cert.valid107 cert.block107 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid108 cert.block108 hi h0
    · exact standard sys cert.valid109 cert.block109 hi h1
    · exact standard sys cert.valid110 cert.block110 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid111 cert.block111 hi h0
    · exact standard sys cert.valid112 cert.block112 hi h1
    · exact standard sys cert.valid113 cert.block113 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid114 cert.block114 hi h0
    · exact standard sys cert.valid115 cert.block115 hi h1
    · exact standard sys cert.valid116 cert.block116 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid117 cert.block117 hi h0
    · exact standard sys cert.valid118 cert.block118 hi h1
    · exact standard sys cert.valid119 cert.block119 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid120 cert.block120 hi h0
    · exact standard sys cert.valid121 cert.block121 hi h1
    · exact standard sys cert.valid122 cert.block122 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid123 cert.block123 hi h0
    · exact standard sys cert.valid124 cert.block124 hi h1
    · exact standard sys cert.valid125 cert.block125 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid126 cert.block126 hi h0
    · exact standard sys cert.valid127 cert.block127 hi h1
    · exact standard sys cert.valid128 cert.block128 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid129 cert.block129 hi h0
    · exact standard sys cert.valid130 cert.block130 hi h1
    · exact standard sys cert.valid131 cert.block131 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid132 cert.block132 hi h0
    · exact standard sys cert.valid133 cert.block133 hi h1
    · exact standard sys cert.valid134 cert.block134 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid135 cert.block135 hi h0
    · exact standard sys cert.valid136 cert.block136 hi h1
    · exact standard sys cert.valid137 cert.block137 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid138 cert.block138 hi h0
    · exact standard sys cert.valid139 cert.block139 hi h1
    · exact standard sys cert.valid140 cert.block140 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid141 cert.block141 hi h0
    · exact standard sys cert.valid142 cert.block142 hi h1
    · exact standard sys cert.valid143 cert.block143 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid144 cert.block144 hi h0
    · exact standard sys cert.valid145 cert.block145 hi h1
    · exact standard sys cert.valid146 cert.block146 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid147 cert.block147 hi h0
    · exact standard sys cert.valid148 cert.block148 hi h1
    · exact standard sys cert.valid149 cert.block149 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid150 cert.block150 hi h0
    · exact standard sys cert.valid151 cert.block151 hi h1
    · exact standard sys cert.valid152 cert.block152 hi h2
  · rcases configs with h0|h1|h2
    · exact exception cert sys hi h0
    · exact standard sys cert.valid153 cert.block153 hi h1
    · exact standard sys cert.valid154 cert.block154 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid155 cert.block155 hi h0
    · exact standard sys cert.valid156 cert.block156 hi h1
    · exact standard sys cert.valid157 cert.block157 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys cert.valid158 cert.block158 hi h0
    · exact standard sys cert.valid159 cert.block159 hi h1
    · exact standard sys cert.valid160 cert.block160 hi h2

end Grant18948.Budget
