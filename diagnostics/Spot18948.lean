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
set_option maxHeartbeats 0
set_option maxRecDepth 20000
lemma cappedLoss {I T L : Finset V} (r m q : Nat)
    (bound : m+r*q ≤ ∑ z∈(I∩L), min ((nbr z∩T).card-1) q) :
    CompPrice I T L r m := by
  intro Q sub low
  let J := I∩L
  let f := fun z : V => (nbr z∩T).card-1
  let g := fun z : V => min (f z) q
  have sub' : Q⊆J := Finset.mem_powerset.mp sub
  have eq := Finset.sum_sdiff sub' (f:=g)
  have rem : (∑ z∈(J\Q), g z)≤∑ z∈(J\Q),f z := Finset.sum_le_sum (fun z hz=>Nat.min_le_left _ _)
  have cap : (∑ z∈Q,g z)≤∑ _z∈Q,q := Finset.sum_le_sum (fun z hz=>Nat.min_le_right _ _)
  simp only [Finset.sum_const,smul_eq_mul] at cap
  have cost:=Nat.mul_le_mul_right q low
  change m+r*q≤∑ z∈J,g z at bound
  change m≤∑ z∈(J\Q),f z
  omega

def fast (v : Row) : Bool :=
  let all := fun (mem : V→Prop) [DecidablePred mem] (k : V→Bool) =>
    (List.finRange 26).all fun i => if mem i then k i else true
  let any := fun (mem : V→Prop) [DecidablePred mem] (k : V→Bool) =>
    (List.finRange 26).any fun i => decide (mem i) && k i
  let t := fun (i : V) => v.tm.testBit i.val=true
  let u := fun (i : V) => v.um.testBit i.val=true
  let h := fun (i : V) => v.hm.testBit i.val=true
  let z := fun (i : V) => v.im.testBit i.val=true
  let a := fun (f i : V) => ((v.am[f.val]?).getD 0).testBit i.val=true
  (all h fun f=>decide (t f)) &&
    ((all z fun i=>if u i then true else
      (any t fun x=>decide (G i x)) && (all h fun f=>any (a f) fun x=>decide (G i x))) &&
     (all h fun f=>(all (a f) fun x=>all (a f) fun y=> !(decide (G x y))) &&
       ((all (fun x=>x≠f ∧ t x) fun x=>decide (a f x)) && (any (a f) fun x=>decide (G f x)))))

theorem fastData (v : Row) (h : fast v=true) : Data (I v) (T v) (U v) (H v) (A v) := by
  apply verifies_sound
  simpa only [fast,verifies,every,someIn,I,T,U,H,A,members,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_erase] using h
def row0 : Row := ⟨0x0,0x0,0x0,0x0,#[],0,0,0⟩
theorem valid0 : Valid row0 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
theorem block0 : Blocks row0 := by unfold Blocks; decide +kernel
def row19 : Row := ⟨0x1d,0x3c06000,0x0,0x3c06000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3a76080,0x34ee040,0x2fa6800,0x1f4e400],1,10,6⟩
theorem valid19 : Valid row19 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply cappedLoss _ _ 2; decide +kernel
theorem block19 : Blocks row19 := by unfold Blocks; decide +kernel
def row88 : Row := ⟨0x1fff,0x3ffe000,0x0,0x0,#[],1,13,36⟩
theorem valid88 : Valid row88 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply cappedLoss _ _ 3; decide +kernel
theorem block88 : Blocks row88 := by unfold Blocks; decide +kernel
def row89 : Row := ⟨0x1fff,0x3ffe000,0x0,0x0,#[],2,13,33⟩
theorem valid89 : Valid row89 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply cappedLoss _ _ 3; decide +kernel
theorem block89 : Blocks row89 := by unfold Blocks; decide +kernel
def row161 : Row := ⟨0xe070,0x3,0x70,0x3,#[0x1d30102,0x3a60081],0,5,1⟩
theorem valid161 : Valid row161 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨13,by decide +kernel,by decide +kernel⟩
def row174 : Row := ⟨0xe070,0xc00002,0x4000,0xc00002,#[0x0,0x2e84a00,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x19e0003,0x15d1002],0,8,1⟩
theorem valid174 : Valid row174 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨4,by decide +kernel,by decide +kernel⟩
end CellTable18948
