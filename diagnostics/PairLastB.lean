import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_133.PairLast
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
abbrev Board := Fin 1024
abbrev Source := Fin 48
def phase (f w : Board) : Bool :=
  let a := f.val &&& w.val
  let b := a ^^^ (a >>> 8)
  let c := b ^^^ (b >>> 4)
  Nat.testBit 27030 (c % 16)
def parentA : Array Nat := #[28,20,8,29,21,9,30,22,10,16,4,17,5,18,6,0,1,2,3,7,11,19,23,31,37,37,37,38,38,38,33,33,34,34,25,26,36,36,36,32,32,39,24,35,39,27,35,39]
def parentB : Array Nat := #[28,20,8,29,21,9,30,22,10,16,4,17,5,18,6,0,1,2,3,7,11,19,23,31,34,26,14,33,25,13,26,14,25,13,14,13,15,27,35,15,27,32,15,24,24,12,12,12]
def masks : Array Nat := #[15,15,15,15,51,51,51,51,195,195,195,195,771,771,771,771,60,60,60,60,204,204,204,204,780,780,780,780,240,240,240,240,816,816,816,816,960,960,960,960]
def values : Array Nat := #[0,5,10,15,0,17,34,51,0,65,130,195,0,257,514,771,0,20,40,60,0,68,136,204,0,260,520,780,0,80,160,240,0,272,544,816,0,320,640,960]
def rawHit (i w : Nat) : Bool := (w &&& masks[i]!) == values[i]!
def hits (i : Source) (w : Board) : Bool :=
  let a := parentA[i.val]!
  let b := parentB[i.val]!
  (rawHit a w.val && rawHit b (w.val ^^^ 768)) || (rawHit b w.val && rawHit a (w.val ^^^ 768))
structure Sample where
  a : Board
  b : Board
  owner : Source
  deriving Inhabited
def samples : Array Sample := #[⟨6,9,0⟩,⟨6,263,0⟩,⟨6,267,0⟩,⟨6,269,0⟩,⟨6,519,0⟩,⟨18,33,1⟩,⟨18,305,1⟩,⟨66,129,9⟩,⟨66,449,9⟩]
def sample (j : Fin 9) : Sample := samples[j.val]!
def choices : Array Nat := #[0,0,0,1,0,1,2,0,0,1,2,0,3,0,0,1,5,0,0,1,0,1,2,0,0,1,2,0,3,0,0,1,5,0,0,1,0,1,2,0,0,1,2,0,3,0,0,1,6,0,0,1,0,1,2,0,0,1,2,0,3,0,0,1,7,0,0,1,0,1,2,0,0,1,2,0,3,0,0,1,5,0,0,1,0,1,2,0,0,1,2,0,3,0,0,1,5,0,0,1,0,1,2,0,0,1,2,0,3,0,0,1,6,0,0,1,0,1,2,0,0,1,2,0,3,0,0,1,7,0,0,1,0,1,2,0,0,1,2,0,3,0,0,1,5,0,0,1,0,1,2,0,0,1,2,0,3,0,0,1,5,0,0,1,0,1,2,0,0,1,2,0,3,0,0,1,6,0,0,1,0,1,2,0,0,1,2,0,3,0,0,1,8,0,0,1,0,1,2,0,0,1,2,0,3,0,0,1,5,0,0,1,0,1,2,0,0,1,2,0,3,0,0,1,5,0,0,1,0,1,2,0,0,1,2,0,3,0,0,1,6,0,0,1,0,1,2,0,0,1,2,0,3,0,0,1,1,0,0,3,0,2,1,0,0,2,1,0,1,0,0,4,1,0,0,3,0,2,1,0,0,2,1,0,1,0,0,4,1,0,0,3,0,2,1,0,0,2,1,0,1,0,0,4,1,0,0,3,0,2,1,0,0,2,1,0,1,0,0,4,1,0,0,3,0,2,1,0,0,2,1,0,1,0,0,4,1,0,0,3,0,2,1,0,0,2,1,0,1,0,0,4,1,0,0,3,0,2,1,0,0,2,1,0,1,0,0,4,1,0,0,3,0,2,1,0,0,2,1,0,1,0,0,4,1,0,0,3,0,2,1,0,0,2,1,0,1,0,0,4,1,0,0,3,0,2,1,0,0,2,1,0,1,0,0,4,1,0,0,3,0,2,1,0,0,2,1,0,1,0,0,4,1,0,0,3,0,2,1,0,0,2,1,0,1,0,0,4,1,0,0,3,0,2,1,0,0,2,1,0,1,0,0,4,1,0,0,3,0,2,1,0,0,2,1,0,1,0,0,4,1,0,0,3,0,2,1,0,0,2,1,0,1,0,0,4,1,0,0,3,0,2,1,0,0,2,1,0,1,0,0,4,4,0,0,1,0,1,2,0,0,1,2,0,3,0,0,1,4,0,0,1,0,1,2,0,0,1,2,0,3,0,0,1,4,0,0,1,0,1,2,0,0,1,2,0,3,0,0,1,4,0,0,1,0,1,2,0,0,1,2,0,3,0,0,1,4,0,0,1,0,1,2,0,0,1,2,0,3,0,0,1,4,0,0,1,0,1,2,0,0,1,2,0,3,0,0,1,4,0,0,1,0,1,2,0,0,1,2,0,3,0,0,1,4,0,0,1,0,1,2,0,0,1,2,0,3,0,0,1,4,0,0,1,0,1,2,0,0,1,2,0,3,0,0,1,4,0,0,1,0,1,2,0,0,1,2,0,3,0,0,1,4,0,0,1,0,1,2,0,0,1,2,0,3,0,0,1,4,0,0,1,0,1,2,0,0,1,2,0,3,0,0,1,4,0,0,1,0,1,2,0,0,1,2,0,3,0,0,1,4,0,0,1,0,1,2,0,0,1,2,0,3,0,0,1,4,0,0,1,0,1,2,0,0,1,2,0,3,0,0,1,4,0,0,1,0,1,2,0,0,1,2,0,3,0,0,1,1,0,0,3,0,2,1,0,0,2,1,0,1,0,0,6,1,0,0,3,0,2,1,0,0,2,1,0,1,0,0,5,1,0,0,3,0,2,1,0,0,2,1,0,1,0,0,5,1,0,0,3,0,2,1,0,0,2,1,0,1,0,0,8,1,0,0,3,0,2,1,0,0,2,1,0,1,0,0,6,1,0,0,3,0,2,1,0,0,2,1,0,1,0,0,5,1,0,0,3,0,2,1,0,0,2,1,0,1,0,0,5,1,0,0,3,0,2,1,0,0,2,1,0,1,0,0,7,1,0,0,3,0,2,1,0,0,2,1,0,1,0,0,6,1,0,0,3,0,2,1,0,0,2,1,0,1,0,0,5,1,0,0,3,0,2,1,0,0,2,1,0,1,0,0,5,1,0,0,3,0,2,1,0,0,2,1,0,1,0,0,7,1,0,0,3,0,2,1,0,0,2,1,0,1,0,0,6,1,0,0,3,0,2,1,0,0,2,1,0,1,0,0,5,1,0,0,3,0,2,1,0,0,2,1,0,1,0,0,5,1,0,0,3,0,2,1,0,0,2,1,0,1,0,0,0]
def select (f : Board) : Fin 9 := ⟨choices[f.val]! % 9, Nat.mod_lt _ (by decide)⟩
def mates : Array Board := #[6,18,24,0,0,0,0,0,0,66,72,0,0,0,0,96,0,0,111,123,219,126,222,246,0,0,0,0,0,0,0,0,0,0,0,0,27,30,54,75,78,198,99,114,210,108,120,216]
def mate (i : Source) : Board := mates[i.val]!
def point : Board := 1
def far : Board := 1023
theorem sampleOnly : ∀ j : Fin 9, ∀ i : Source,
    (hits i (sample j).a = true ↔ i=(sample j).owner) ∧
    (hits i (sample j).b = true ↔ i=(sample j).owner) := by decide +kernel
theorem separation : ∀ f : Board, f=0 ∨ f=far ∨
    phase f (sample (select f)).a ≠ phase f (sample (select f)).b := by decide +kernel
theorem farOnly : ∀ i : Source, hits i point=true →
    phase far point ≠ phase far (mate i) ∧ ∀j : Source, hits j (mate i)=true → j=i := by decide +kernel
private theorem both {P : Bool → Prop} {a b : Bool} (h : a≠b) (aa : P a) (bb : P b) : P false ∧ P true := by
  cases a <;> cases b <;> simp_all
theorem commonSource (f : Board) (hf : f≠0) (used : Bool → Source → Prop)
    (cover : ∀x : Board, ∃i : Source,hits i x=true ∧ used (phase f x) i) :
    ∃ i : Source, used false i ∧ used true i := by
  by_cases special : f=far
  · subst f
    obtain ⟨i,hit,one⟩ := cover point
    obtain ⟨j,other,two⟩ := cover (mate i)
    obtain ⟨neq,sole⟩ := farOnly i hit
    have e := sole j other
    subst j
    exact ⟨i,both (P := fun t => used t i) neq one two⟩
  · have neq := ((separation f).resolve_left hf).resolve_left special
    let s := sample (select f)
    obtain ⟨i,m,one⟩ := cover s.a
    obtain ⟨j,n,two⟩ := cover s.b
    have ei : i=s.owner := (sampleOnly (select f) i).1.mp m
    have ej : j=s.owner := (sampleOnly (select f) j).2.mp n
    rw [ei] at one
    rw [ej] at two
    exact ⟨s.owner,both (P := fun t => used t s.owner) neq one two⟩
end PEqualNP.Outside.L_pcx_133.PairLast
