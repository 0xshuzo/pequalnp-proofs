import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9838.MaskEar
abbrev V := Fin 40
variable (E : V → V → Bool)
structure Step where
  p : V
  u : Option V
  q : V
  a : V
  b : V

def Step.next (t : Step) (s : Finset V) : Finset V :=
  match t.u with | none => insert t.p s | some u => insert u (insert t.p s)
def Step.cost (t : Step) : Nat := if t.u.isSome then 3 else 1
def Step.good (t : Step) (s : Finset V) : Prop :=
  t.p∉s ∧ t.q∈s ∧ t.a∈s ∧ t.b∈s ∧ E t.a t.b=true ∧
  match t.u with
  | none => E t.p t.q=true
  | some u => u∉s ∧ t.p≠u ∧ (∀ v∈s,E t.p v=false) ∧ E t.p u=true ∧ E u t.q=true
instance (t : Step) (s : Finset V) : Decidable (t.good E s) := by
  unfold Step.good
  cases t.u <;> infer_instance

def applySteps (E : V → V → Bool) (s : Finset V) (k : Nat) : List Step → Option (Finset V × Nat)
  | [] => some (s,k)
  | t::ts => if t.good E s then applySteps E (t.next s) (k+t.cost) ts else none
abbrev Small := Fin 12
def donorEdges : List (Small × Small) := [(0,6),(0,10),(0,11),(1,5),(1,9),(1,10),(2,8),(2,9),(2,11),(3,7),(3,8),(3,10),(4,6),(4,7),(4,9)]
def donorRel (i j : Small) := decide ((i,j)∈donorEdges ∨ (j,i)∈donorEdges)
def donorValue (x : Small → Bool) := donorEdges.any (fun e => x e.1 && x e.2)

def image (e : Small → V) : Finset V := Finset.univ.image e
def neighborBits : V → Nat := ![137607774208,275215548416,550433193984,1355808768,2709520384,5421137920,10842275840,21684551680,43369103360,86738206720,173476413440,346952826880,693905653760,288300728320,576599359488,53690236928,107378376704,214758850560,429517701120,859035402240,40969,163878,327756,655512,262448,524897,1218,2437,4874,9748,19496,38992,77984,155968,311936,623872,199168,398337,796674,544772]
def graph (a b : V) := (neighborBits a).testBit b.val
theorem graphSym : ∀ a b,graph a b = graph b a := by decide +kernel
theorem graphIrr : ∀ a,graph a a=false := by decide +kernel
def vertices (m : Nat) : Finset V := Finset.univ.filter (fun i => m.testBit i.val)
def e0 : Small → V := ![4,11,13,15,19,36,23,35,20,38,31,29]
def steps0 : List Step := [⟨22,some 16,35,4,23⟩,⟨14,some 39,19,4,23⟩,⟨5,some 21,15,4,23⟩,⟨28,some 3,20,4,23⟩,⟨37,some 18,22,3,20⟩,⟨26,some 6,22,3,20⟩,⟨2,none,21,3,20⟩,⟨7,none,23,2,21⟩,⟨8,none,28,2,21⟩,⟨9,none,28,2,21⟩,⟨10,none,26,2,21⟩,⟨12,none,28,2,21⟩,⟨17,none,21,2,21⟩,⟨24,none,4,2,21⟩,⟨25,none,5,2,21⟩,⟨27,none,2,2,21⟩,⟨30,none,3,2,21⟩,⟨32,none,5,2,21⟩,⟨33,none,6,2,21⟩,⟨34,none,7,2,21⟩]
set_option maxRecDepth 65536 in
private theorem info0 :
    (∀ i j, e0 i = e0 j → i=j) ∧ (∀ i j,graph (e0 i) (e0 j) = donorRel i j) ∧
    applySteps graph (image e0) 18 steps0 = some (vertices 1099511627772,50) := by decide +kernel
def e1 : Small → V := ![20,33,30,29,34,17,15,9,10,14,13,3]
def steps1 : List Step := [⟨19,some 25,9,3,20⟩,⟨16,some 36,9,3,20⟩,⟨27,some 2,29,3,20⟩,⟨12,some 37,10,2,27⟩,⟨24,some 8,27,2,27⟩,⟨4,none,24,2,27⟩,⟨5,none,24,2,27⟩,⟨6,none,25,2,27⟩,⟨7,none,27,2,27⟩,⟨11,none,27,2,27⟩,⟨18,none,24,2,27⟩,⟨22,none,2,2,27⟩,⟨23,none,3,2,22⟩,⟨31,none,4,2,22⟩,⟨32,none,5,2,22⟩,⟨35,none,8,2,22⟩,⟨39,none,2,2,22⟩]
set_option maxRecDepth 65536 in
private theorem info1 :
    (∀ i j, e1 i = e1 j → i=j) ∧ (∀ i j,graph (e1 i) (e1 j) = donorRel i j) ∧
    applySteps graph (image e1) 18 steps1 = some (vertices 824296079356,45) := by decide +kernel
def e2 : Small → V := ![1,5,7,17,12,24,28,37,23,32,21,26]
def steps2 : List Step := [⟨11,some 27,7,1,21⟩,⟨35,some 19,23,1,21⟩,⟨20,some 15,21,1,21⟩,⟨29,some 9,28,1,21⟩,⟨14,some 34,7,1,21⟩,⟨22,some 6,26,1,21⟩,⟨3,none,20,1,21⟩,⟨4,none,23,1,21⟩,⟨8,none,24,1,21⟩,⟨10,none,26,1,21⟩,⟨13,none,20,1,21⟩,⟨16,none,22,1,21⟩,⟨18,none,22,1,21⟩,⟨25,none,5,1,21⟩,⟨30,none,3,1,21⟩,⟨31,none,4,1,21⟩,⟨33,none,6,1,21⟩,⟨36,none,9,1,21⟩,⟨38,none,1,1,21⟩,⟨39,none,12,1,21⟩]
set_option maxRecDepth 65536 in
private theorem info2 :
    (∀ i j, e2 i = e2 j → i=j) ∧ (∀ i j,graph (e2 i) (e2 j) = donorRel i j) ∧
    applySteps graph (image e2) 18 steps2 = some (vertices 1099511627770,50) := by decide +kernel
def e3 : Small → V := ![9,1,11,12,18,26,34,37,31,38,28,36]
def steps3 : List Step := [⟨35,some 10,26,1,26⟩,⟨33,some 14,34,1,26⟩,⟨5,some 24,18,1,26⟩,⟨23,some 17,33,1,26⟩,⟨20,some 15,31,1,26⟩,⟨3,none,20,1,26⟩,⟨4,none,23,1,26⟩,⟨6,none,26,1,26⟩,⟨7,none,23,1,26⟩,⟨8,none,24,1,26⟩,⟨13,none,20,1,26⟩,⟨16,none,35,1,26⟩,⟨19,none,23,1,26⟩,⟨25,none,5,1,26⟩,⟨30,none,3,1,26⟩,⟨32,none,5,1,26⟩]
set_option maxRecDepth 65536 in
private theorem info3 :
    (∀ i j, e3 i = e3 j → i=j) ∧ (∀ i j,graph (e3 i) (e3 j) = donorRel i j) ∧
    applySteps graph (image e3) 18 steps3 = some (vertices 549078433786,44) := by decide +kernel
def e4 : Small → V := ![8,17,10,14,18,23,24,34,30,37,33,35]
def steps4 : List Step := [⟨2,some 29,10,8,24⟩,⟨25,some 19,23,2,29⟩,⟨31,some 4,23,2,29⟩,⟨32,some 5,24,2,29⟩,⟨1,some 21,2,2,29⟩,⟨20,some 13,29,1,21⟩,⟨6,none,25,1,21⟩,⟨7,none,23,1,21⟩,⟨9,none,25,1,21⟩,⟨11,none,30,1,21⟩,⟨12,none,31,1,21⟩,⟨15,none,20,1,21⟩,⟨16,none,32,1,21⟩,⟨22,none,2,1,21⟩,⟨26,none,1,1,21⟩,⟨27,none,2,1,21⟩,⟨28,none,1,1,21⟩,⟨36,none,9,1,21⟩,⟨38,none,1,1,21⟩,⟨39,none,2,1,21⟩]
set_option maxRecDepth 65536 in
private theorem info4 :
    (∀ i j, e4 i = e4 j → i=j) ∧ (∀ i j,graph (e4 i) (e4 j) = donorRel i j) ∧
    applySteps graph (image e4) 18 steps4 = some (vertices 1099511627766,50) := by decide +kernel
def e5 : Small → V := ![21,29,26,27,35,4,15,8,7,10,2,1]
def steps5 : List Step := [⟨18,some 24,4,1,21⟩,⟨14,some 33,8,1,21⟩,⟨25,some 19,35,1,21⟩,⟨36,some 16,35,1,21⟩,⟨12,some 32,7,1,21⟩,⟨5,none,21,1,21⟩,⟨6,none,25,1,21⟩,⟨9,none,25,1,21⟩,⟨11,none,27,1,21⟩,⟨13,none,29,1,21⟩,⟨17,none,21,1,21⟩,⟨31,none,4,1,21⟩,⟨34,none,7,1,21⟩,⟨37,none,10,1,21⟩,⟨38,none,1,1,21⟩,⟨39,none,2,1,21⟩]
set_option maxRecDepth 65536 in
private theorem info5 :
    (∀ i j, e5 i = e5 j → i=j) ∧ (∀ i j,graph (e5 i) (e5 j) = donorRel i j) ∧
    applySteps graph (image e5) 18 steps5 = some (vertices 1098155818998,44) := by decide +kernel
def e6 : Small → V := ![5,10,15,14,19,26,25,39,34,35,30,21]
def steps6 : List Step := [⟨4,some 31,15,5,21⟩,⟨22,some 6,25,4,31⟩,⟨13,some 29,4,4,31⟩,⟨28,some 3,22,4,29⟩,⟨36,some 16,22,3,22⟩,⟨27,some 7,26,3,22⟩,⟨1,none,21,3,22⟩,⟨2,none,21,1,21⟩,⟨8,none,27,1,21⟩,⟨9,none,25,1,21⟩,⟨11,none,27,1,21⟩,⟨12,none,28,1,21⟩,⟨17,none,21,1,21⟩,⟨18,none,22,1,21⟩,⟨23,none,3,1,21⟩,⟨24,none,4,1,21⟩,⟨32,none,5,1,21⟩,⟨33,none,6,1,21⟩,⟨37,none,10,1,21⟩,⟨38,none,1,1,21⟩]
set_option maxRecDepth 65536 in
private theorem info6 :
    (∀ i j, e6 i = e6 j → i=j) ∧ (∀ i j,graph (e6 i) (e6 j) = donorRel i j) ∧
    applySteps graph (image e6) 18 steps6 = some (vertices 1099510579198,50) := by decide +kernel
def e7 : Small → V := ![7,14,10,18,11,33,27,38,37,30,34,26]
def steps7 : List Step := [⟨4,some 31,11,7,26⟩,⟨28,some 12,31,4,31⟩,⟨21,some 17,33,4,31⟩,⟨16,some 36,11,4,31⟩,⟨25,some 6,26,4,31⟩,⟨1,none,21,4,31⟩,⟨2,none,21,1,21⟩,⟨5,none,21,1,21⟩,⟨8,none,27,1,21⟩,⟨9,none,25,1,21⟩,⟨19,none,25,1,21⟩,⟨22,none,2,1,21⟩,⟨23,none,4,1,21⟩,⟨24,none,4,1,21⟩,⟨29,none,2,1,21⟩,⟨32,none,5,1,21⟩,⟨35,none,8,1,21⟩,⟨39,none,2,1,21⟩]
set_option maxRecDepth 65536 in
private theorem info7 :
    (∀ i j, e7 i = e7 j → i=j) ∧ (∀ i j,graph (e7 i) (e7 j) = donorRel i j) ∧
    applySteps graph (image e7) 18 steps7 = some (vertices 1099510538230,46) := by decide +kernel
def e8 : Small → V := ![24,23,27,29,32,19,5,13,2,7,4,8]
def steps8 : List Step := [⟨1,some 28,8,2,27⟩,⟨6,some 25,5,1,28⟩,⟨15,some 20,13,1,28⟩,⟨14,some 39,2,1,28⟩,⟨36,some 11,27,1,28⟩,⟨37,some 10,29,1,28⟩,⟨3,none,20,1,28⟩,⟨9,none,25,1,28⟩,⟨12,none,28,1,28⟩,⟨16,none,32,1,28⟩,⟨17,none,23,1,28⟩,⟨18,none,24,1,28⟩,⟨22,none,2,1,28⟩,⟨26,none,1,1,28⟩,⟨30,none,3,1,26⟩,⟨31,none,4,1,26⟩,⟨33,none,6,1,26⟩,⟨34,none,7,1,26⟩,⟨35,none,8,1,26⟩,⟨38,none,1,1,26⟩]
set_option maxRecDepth 65536 in
private theorem info8 :
    (∀ i j, e8 i = e8 j → i=j) ∧ (∀ i j,graph (e8 i) (e8 j) = donorRel i j) ∧
    applySteps graph (image e8) 18 steps8 = some (vertices 1099509530622,50) := by decide +kernel
def e9 : Small → V := ![4,18,11,8,13,37,29,33,27,38,24,31]
def steps9 : List Step := [⟨39,some 12,31,4,24⟩,⟨3,some 30,11,4,24⟩,⟨26,some 7,27,3,30⟩,⟨16,some 32,7,3,30⟩,⟨25,some 19,38,3,30⟩,⟨6,none,25,3,30⟩,⟨9,none,25,3,30⟩,⟨10,none,26,3,30⟩,⟨14,none,30,3,30⟩,⟨20,none,3,3,30⟩,⟨22,none,3,3,20⟩,⟨23,none,3,3,20⟩,⟨28,none,3,3,20⟩,⟨34,none,7,3,20⟩,⟨35,none,8,3,20⟩,⟨36,none,9,3,20⟩]
set_option maxRecDepth 65536 in
private theorem info9 :
    (∀ i j, e9 i = e9 j → i=j) ∧ (∀ i j,graph (e9 i) (e9 j) = donorRel i j) ∧
    applySteps graph (image e9) 18 steps9 = some (vertices 1099509366744,44) := by decide +kernel
def e10 : Small → V := ![6,1,8,7,9,21,25,34,27,28,26,33]
def steps10 : List Step := [⟨16,some 22,6,1,21⟩,⟨20,some 13,33,1,21⟩,⟨30,some 3,20,1,21⟩,⟨4,some 31,6,1,21⟩,⟨39,some 19,25,1,21⟩,⟨37,some 10,26,1,21⟩,⟨2,none,21,1,21⟩,⟨5,none,21,1,21⟩,⟨11,none,27,1,21⟩,⟨12,none,28,1,21⟩,⟨14,none,30,1,21⟩,⟨15,none,20,1,21⟩,⟨17,none,21,1,21⟩,⟨18,none,22,1,21⟩,⟨23,none,3,1,21⟩,⟨29,none,2,1,21⟩,⟨32,none,5,1,21⟩,⟨35,none,8,1,21⟩,⟨36,none,9,1,21⟩,⟨38,none,1,1,21⟩]
set_option maxRecDepth 65536 in
private theorem info10 :
    (∀ i j, e10 i = e10 j → i=j) ∧ (∀ i j,graph (e10 i) (e10 j) = donorRel i j) ∧
    applySteps graph (image e10) 18 steps10 = some (vertices 1099494850558,50) := by decide +kernel
def e11 : Small → V := ![2,14,7,12,9,30,29,28,32,34,39,27]
def steps11 : List Step := [⟨6,some 26,7,2,27⟩,⟨35,some 10,26,2,27⟩,⟨20,some 15,34,2,27⟩,⟨17,some 37,10,2,27⟩,⟨38,some 11,27,2,27⟩,⟨1,none,26,2,27⟩,⟨3,none,20,1,26⟩,⟨13,none,20,1,26⟩,⟨16,none,32,1,26⟩,⟨19,none,35,1,26⟩,⟨21,none,1,1,26⟩,⟨22,none,2,1,21⟩,⟨23,none,3,1,21⟩,⟨25,none,6,1,21⟩,⟨31,none,6,1,21⟩,⟨33,none,6,1,21⟩,⟨36,none,9,1,21⟩]
set_option maxRecDepth 65536 in
private theorem info11 :
    (∀ i j, e11 i = e11 j → i=j) ∧ (∀ i j,graph (e11 i) (e11 j) = donorRel i j) ∧
    applySteps graph (image e11) 18 steps11 = some (vertices 1099494588110,45) := by decide +kernel
def e12 : Small → V := ![22,39,31,29,37,14,18,10,4,12,2,6]
def steps12 : List Step := [⟨8,some 33,6,2,22⟩,⟨36,some 16,22,2,22⟩,⟨20,some 15,31,2,22⟩,⟨5,some 30,10,2,22⟩,⟨7,some 23,4,2,22⟩,⟨1,some 26,6,2,22⟩,⟨3,none,20,1,26⟩,⟨9,none,29,1,26⟩,⟨11,none,30,1,26⟩,⟨13,none,20,1,26⟩,⟨17,none,23,1,26⟩,⟨19,none,23,1,26⟩,⟨21,none,1,1,26⟩,⟨24,none,4,1,21⟩,⟨27,none,2,1,21⟩,⟨28,none,1,1,21⟩,⟨32,none,5,1,21⟩,⟨34,none,7,1,21⟩,⟨35,none,8,1,21⟩,⟨38,none,1,1,21⟩]
set_option maxRecDepth 65536 in
private theorem info12 :
    (∀ i j, e12 i = e12 j → i=j) ∧ (∀ i j,graph (e12 i) (e12 j) = donorRel i j) ∧
    applySteps graph (image e12) 18 steps12 = some (vertices 1099478073342,50) := by decide +kernel
def e13 : Small → V := ![4,11,13,12,18,36,24,37,32,38,31,29]
def steps13 : List Step := [⟨26,some 7,32,4,24⟩,⟨3,some 23,4,4,24⟩,⟨21,some 1,26,3,23⟩,⟨14,some 39,12,1,21⟩,⟨35,some 16,32,1,21⟩,⟨2,none,21,1,21⟩,⟨8,none,24,1,21⟩,⟨10,none,26,1,21⟩,⟨15,none,21,1,21⟩,⟨17,none,21,1,21⟩,⟨20,none,3,1,21⟩,⟨22,none,2,1,21⟩,⟨27,none,2,1,21⟩,⟨28,none,1,1,21⟩,⟨30,none,3,1,21⟩,⟨33,none,8,1,21⟩,⟨34,none,7,1,21⟩]
set_option maxRecDepth 65536 in
private theorem info13 :
    (∀ i j, e13 i = e13 j → i=j) ∧ (∀ i j,graph (e13 i) (e13 j) = donorRel i j) ∧
    applySteps graph (image e13) 18 steps13 = some (vertices 1099477548446,45) := by decide +kernel
def e14 : Small → V := ![21,24,29,32,31,18,15,12,13,4,5,2]
def steps14 : List Step := [⟨3,some 22,2,2,21⟩,⟨36,some 16,22,2,21⟩,⟨26,some 6,22,2,21⟩,⟨14,some 34,15,2,21⟩,⟨19,some 35,15,2,21⟩,⟨7,none,26,2,21⟩,⟨8,none,24,2,21⟩,⟨9,none,29,2,21⟩,⟨10,none,26,2,21⟩,⟨11,none,31,2,21⟩,⟨17,none,21,2,21⟩,⟨23,none,3,2,21⟩,⟨28,none,3,2,21⟩,⟨30,none,3,2,21⟩,⟨33,none,6,2,21⟩,⟨38,none,11,2,21⟩,⟨39,none,2,2,21⟩]
set_option maxRecDepth 65536 in
private theorem info14 :
    (∀ i j, e14 i = e14 j → i=j) ∧ (∀ i j,graph (e14 i) (e14 j) = donorRel i j) ∧
    applySteps graph (image e14) 18 steps14 = some (vertices 961903853564,45) := by decide +kernel
def e15 : Small → V := ![22,31,32,33,39,11,2,14,13,12,6,16]
def steps15 : List Step := [⟨10,some 30,11,2,22⟩,⟨23,some 17,33,2,22⟩,⟨9,some 34,14,2,22⟩,⟨24,some 8,33,2,22⟩,⟨3,none,22,2,22⟩,⟨4,none,23,2,22⟩,⟨5,none,24,2,22⟩,⟨7,none,23,2,22⟩,⟨15,none,31,2,22⟩,⟨18,none,22,2,22⟩,⟨19,none,23,2,22⟩,⟨29,none,2,2,22⟩,⟨35,none,8,2,22⟩,⟨36,none,9,2,22⟩]
set_option maxRecDepth 65536 in
private theorem info15 :
    (∀ i j, e15 i = e15 j → i=j) ∧ (∀ i j,graph (e15 i) (e15 j) = donorRel i j) ∧
    applySteps graph (image e15) 18 steps15 = some (vertices 686688305148,40) := by decide +kernel
def e16 : Small → V := ![11,18,14,19,15,22,31,35,39,34,38,30]
def steps16 : List Step := [⟨17,some 36,11,11,30⟩,⟨32,some 16,22,11,30⟩,⟨28,some 3,22,11,30⟩,⟨26,some 6,22,3,22⟩,⟨29,some 9,28,3,22⟩,⟨1,none,26,3,22⟩,⟨4,none,29,1,26⟩,⟨5,none,30,1,26⟩,⟨7,none,26,1,26⟩,⟨8,none,28,1,26⟩,⟨10,none,26,1,26⟩,⟨12,none,28,1,26⟩,⟨13,none,29,1,26⟩,⟨21,none,1,1,26⟩,⟨23,none,3,1,21⟩,⟨24,none,4,1,21⟩,⟨33,none,6,1,21⟩]
set_option maxRecDepth 65536 in
private theorem info16 :
    (∀ i j, e16 i = e16 j → i=j) ∧ (∀ i j,graph (e16 i) (e16 j) = donorRel i j) ∧
    applySteps graph (image e16) 18 steps16 = some (vertices 961903853562,45) := by decide +kernel
def e17 : Small → V := ![28,35,32,33,36,19,9,17,13,16,8,12]
def steps17 : List Step := [⟨26,some 6,33,8,28⟩,⟨4,some 31,6,6,26⟩,⟨30,some 5,32,4,31⟩,⟨18,some 24,4,4,31⟩,⟨1,none,26,4,24⟩,⟨3,none,28,1,26⟩,⟨7,none,26,1,26⟩,⟨10,none,26,1,26⟩,⟨11,none,30,1,26⟩,⟨14,none,30,1,26⟩,⟨15,none,31,1,26⟩,⟨23,none,3,1,26⟩,⟨34,none,7,1,26⟩,⟨38,none,1,1,26⟩]
set_option maxRecDepth 65536 in
private theorem info17 :
    (∀ i j, e17 i = e17 j → i=j) ∧ (∀ i j,graph (e17 i) (e17 j) = donorRel i j) ∧
    applySteps graph (image e17) 18 steps17 = some (vertices 411604877306,40) := by decide +kernel
def e18 : Small → V := ![26,29,32,30,33,4,6,14,5,13,10,7]
def steps18 : List Step := [⟨18,some 22,6,4,29⟩,⟨28,some 1,26,4,29⟩,⟨15,some 34,7,1,26⟩,⟨36,some 9,28,1,26⟩,⟨19,some 23,4,1,26⟩,⟨2,none,22,1,26⟩,⟨8,none,28,1,26⟩,⟨11,none,30,1,26⟩,⟨12,none,28,1,26⟩,⟨16,none,22,1,26⟩,⟨17,none,23,1,26⟩,⟨21,none,1,1,26⟩,⟨24,none,4,1,21⟩,⟨31,none,4,1,21⟩,⟨35,none,8,1,21⟩,⟨38,none,1,1,21⟩,⟨39,none,2,1,21⟩]
set_option maxRecDepth 65536 in
private theorem info18 :
    (∀ i j, e18 i = e18 j → i=j) ∧ (∀ i j,graph (e18 i) (e18 j) = donorRel i j) ∧
    applySteps graph (image e18) 18 steps18 = some (vertices 961903853558,45) := by decide +kernel
def e19 : Small → V := ![31,21,33,35,36,5,11,16,8,17,15,6]
def steps19 : List Step := [⟨18,some 24,5,5,21⟩,⟨29,some 10,35,5,21⟩,⟨7,some 32,5,5,21⟩,⟨39,some 19,35,5,21⟩,⟨1,none,21,5,21⟩,⟨2,none,21,1,21⟩,⟨4,none,24,1,21⟩,⟨9,none,29,1,21⟩,⟨12,none,31,1,21⟩,⟨13,none,29,1,21⟩,⟨14,none,33,1,21⟩,⟨26,none,1,1,21⟩,⟨34,none,7,1,21⟩,⟨38,none,1,1,21⟩]
set_option maxRecDepth 65536 in
private theorem info19 :
    (∀ i j, e19 i = e19 j → i=j) ∧ (∀ i j,graph (e19 i) (e19 j) = donorRel i j) ∧
    applySteps graph (image e19) 18 steps19 = some (vertices 960549093366,40) := by decide +kernel
def e20 : Small → V := ![3,11,4,5,12,36,28,32,24,31,30,23]
def steps20 : List Step := [⟨2,some 29,4,3,23⟩,⟨33,some 17,23,2,29⟩,⟨35,some 16,32,2,29⟩,⟨26,some 1,28,2,29⟩,⟨34,some 14,30,1,26⟩,⟨6,none,26,1,26⟩,⟨7,none,23,1,26⟩,⟨8,none,24,1,26⟩,⟨9,none,28,1,26⟩,⟨10,none,26,1,26⟩,⟨13,none,29,1,26⟩,⟨15,none,31,1,26⟩,⟨18,none,24,1,26⟩,⟨19,none,23,1,26⟩,⟨22,none,2,1,26⟩,⟨38,none,1,1,26⟩,⟨39,none,2,1,26⟩]
set_option maxRecDepth 65536 in
private theorem info20 :
    (∀ i j, e20 i = e20 j → i=j) ∧ (∀ i j,graph (e20 i) (e20 j) = donorRel i j) ∧
    applySteps graph (image e20) 18 steps20 = some (vertices 961901756414,45) := by decide +kernel
def e21 : Small → V := ![22,30,26,23,35,11,16,19,7,10,3,6]
def steps21 : List Step := [⟨24,some 4,23,3,22⟩,⟨12,some 39,19,3,22⟩,⟨13,some 33,6,3,22⟩,⟨9,some 29,4,3,22⟩,⟨8,none,24,3,22⟩,⟨14,none,30,3,22⟩,⟨18,none,22,3,22⟩,⟨28,none,3,3,22⟩,⟨31,none,4,3,22⟩,⟨32,none,7,3,22⟩,⟨34,none,7,3,22⟩,⟨36,none,9,3,22⟩,⟨38,none,11,3,22⟩]
set_option maxRecDepth 65536 in
private theorem info21 :
    (∀ i j, e21 i = e21 j → i=j) ∧ (∀ i j,graph (e21 i) (e21 j) = donorRel i j) ∧
    applySteps graph (image e21) 18 steps21 = some (vertices 961901592536,39) := by decide +kernel
def e22 : Small → V := ![21,35,22,34,36,19,17,9,18,16,15,2]
def steps22 : List Step := [⟨30,some 11,36,2,21⟩,⟨26,some 6,22,2,21⟩,⟨13,some 38,11,2,21⟩,⟨12,some 32,13,2,21⟩,⟨4,some 29,2,2,21⟩,⟨1,none,21,2,21⟩,⟨3,none,22,1,21⟩,⟨5,none,21,1,21⟩,⟨7,none,26,1,21⟩,⟨8,none,35,1,21⟩,⟨10,none,26,1,21⟩,⟨14,none,30,1,21⟩,⟨23,none,3,1,21⟩,⟨28,none,1,1,21⟩,⟨31,none,4,1,21⟩,⟨33,none,6,1,21⟩,⟨39,none,2,1,21⟩]
set_option maxRecDepth 65536 in
private theorem info22 :
    (∀ i j, e22 i = e22 j → i=j) ∧ (∀ i j,graph (e22 i) (e22 j) = donorRel i j) ∧
    applySteps graph (image e22) 18 steps22 = some (vertices 961887076350,45) := by decide +kernel
def e23 : Small → V := ![1,3,10,9,11,22,38,36,29,30,28,26]
def steps23 : List Step := [⟨15,some 31,11,1,26⟩,⟨32,some 7,26,1,26⟩,⟨33,some 13,29,1,26⟩,⟨39,some 2,22,1,26⟩,⟨6,none,22,1,26⟩,⟨12,none,28,1,26⟩,⟨14,none,30,1,26⟩,⟨16,none,22,1,26⟩,⟨17,none,33,1,26⟩,⟨19,none,38,1,26⟩,⟨21,none,1,1,26⟩,⟨23,none,3,1,21⟩,⟨34,none,7,1,21⟩,⟨35,none,10,1,21⟩]
set_option maxRecDepth 65536 in
private theorem info23 :
    (∀ i j, e23 i = e23 j → i=j) ∧ (∀ i j,graph (e23 i) (e23 j) = donorRel i j) ∧
    applySteps graph (image e23) 18 steps23 = some (vertices 961886813902,40) := by decide +kernel
def e24 : Small → V := ![5,0,13,19,15,37,21,35,38,20,25,32]
def steps24 : List Step := [⟨4,some 31,15,0,20⟩,⟨26,some 7,32,0,20⟩,⟨36,some 11,31,0,20⟩,⟨14,some 30,5,0,20⟩,⟨22,some 6,25,0,20⟩,⟨28,some 1,21,0,20⟩,⟨8,none,28,0,20⟩,⟨9,none,25,0,20⟩,⟨10,none,26,0,20⟩,⟨12,none,28,0,20⟩,⟨16,none,22,0,20⟩,⟨17,none,21,0,20⟩,⟨18,none,22,0,20⟩,⟨23,none,4,0,20⟩,⟨24,none,4,0,20⟩,⟨27,none,0,0,20⟩,⟨29,none,4,0,20⟩,⟨33,none,6,0,20⟩,⟨34,none,7,0,20⟩,⟨39,none,12,0,20⟩]
set_option maxRecDepth 65536 in
private theorem info24 :
    (∀ i j, e24 i = e24 j → i=j) ∧ (∀ i j,graph (e24 i) (e24 j) = donorRel i j) ∧
    applySteps graph (image e24) 18 steps24 = some (vertices 1099511627763,50) := by decide +kernel
def e25 : Small → V := ![27,24,34,35,37,5,0,10,15,18,8,7]
def steps25 : List Step := [⟨6,some 31,15,0,27⟩,⟨13,some 32,5,0,27⟩,⟨36,some 16,32,0,27⟩,⟨1,some 21,5,0,27⟩,⟨39,some 19,35,0,27⟩,⟨4,none,24,0,27⟩,⟨9,none,34,0,27⟩,⟨11,none,27,0,27⟩,⟨12,none,31,0,27⟩,⟨14,none,34,0,27⟩,⟨17,none,21,0,27⟩,⟨25,none,0,0,27⟩,⟨26,none,1,0,25⟩,⟨29,none,4,0,25⟩,⟨33,none,6,0,25⟩,⟨38,none,1,0,25⟩]
set_option maxRecDepth 65536 in
private theorem info25 :
    (∀ i j, e25 i = e25 j → i=j) ∧ (∀ i j,graph (e25 i) (e25 j) = donorRel i j) ∧
    applySteps graph (image e25) 18 steps25 = some (vertices 1098155818995,44) := by decide +kernel
def e26 : Small → V := ![24,38,29,37,33,1,8,17,10,13,18,4]
def steps26 : List Step := [⟨25,some 0,37,1,38⟩,⟨15,some 21,1,0,25⟩,⟨7,some 26,1,0,25⟩,⟨16,some 32,7,0,25⟩,⟨3,some 20,0,0,25⟩,⟨39,some 19,25,0,20⟩,⟨5,none,21,0,20⟩,⟨6,none,25,0,20⟩,⟨9,none,25,0,20⟩,⟨11,none,38,0,20⟩,⟨14,none,33,0,20⟩,⟨22,none,3,0,20⟩,⟨23,none,3,0,20⟩,⟨27,none,0,0,20⟩,⟨28,none,1,0,20⟩,⟨30,none,3,0,20⟩,⟨31,none,4,0,20⟩,⟨34,none,7,0,20⟩,⟨35,none,8,0,20⟩,⟨36,none,9,0,20⟩]
set_option maxRecDepth 65536 in
private theorem info26 :
    (∀ i j, e26 i = e26 j → i=j) ∧ (∀ i j,graph (e26 i) (e26 j) = donorRel i j) ∧
    applySteps graph (image e26) 18 steps26 = some (vertices 1099511623675,50) := by decide +kernel
def e27 : Small → V := ![1,19,10,13,15,25,21,20,29,35,38,26]
def steps27 : List Step := [⟨36,some 17,21,1,21⟩,⟨24,some 4,29,1,21⟩,⟨27,some 8,24,1,21⟩,⟨22,some 16,35,1,21⟩,⟨14,some 30,10,1,21⟩,⟨0,none,20,1,21⟩,⟨3,none,20,0,20⟩,⟨5,none,21,0,20⟩,⟨6,none,22,0,20⟩,⟨7,none,26,0,20⟩,⟨9,none,25,0,20⟩,⟨11,none,27,0,20⟩,⟨18,none,22,0,20⟩,⟨23,none,3,0,20⟩,⟨33,none,6,0,20⟩,⟨34,none,7,0,20⟩]
set_option maxRecDepth 65536 in
private theorem info27 :
    (∀ i j, e27 i = e27 j → i=j) ∧ (∀ i j,graph (e27 i) (e27 j) = donorRel i j) ∧
    applySteps graph (image e27) 18 steps27 = some (vertices 405605969915,44) := by decide +kernel
def e28 : Small → V := ![0,11,3,8,10,38,37,35,28,30,27,20]
def steps28 : List Step := [⟨34,some 18,37,0,20⟩,⟨6,some 26,10,0,20⟩,⟨4,some 31,6,0,20⟩,⟨32,some 16,35,0,20⟩,⟨21,some 17,37,0,20⟩,⟨39,some 19,35,0,20⟩,⟨1,none,21,0,20⟩,⟨5,none,21,0,20⟩,⟨7,none,26,0,20⟩,⟨9,none,28,0,20⟩,⟨12,none,28,0,20⟩,⟨13,none,20,0,20⟩,⟨15,none,20,0,20⟩,⟨22,none,3,0,20⟩,⟨23,none,3,0,20⟩,⟨24,none,4,0,20⟩,⟨25,none,0,0,20⟩,⟨29,none,4,0,20⟩,⟨33,none,6,0,20⟩,⟨36,none,9,0,20⟩]
set_option maxRecDepth 65536 in
private theorem info28 :
    (∀ i j, e28 i = e28 j → i=j) ∧ (∀ i j,graph (e28 i) (e28 j) = donorRel i j) ∧
    applySteps graph (image e28) 18 steps28 = some (vertices 1099511611387,50) := by decide +kernel
def e29 : Small → V := ![0,13,18,3,19,32,25,23,22,38,20,37]
def steps29 : List Step := [⟨21,some 5,25,0,20⟩,⟨31,some 4,23,0,20⟩,⟨36,some 17,21,0,20⟩,⟨8,some 35,19,0,20⟩,⟨26,some 6,22,0,20⟩,⟨1,none,21,0,20⟩,⟨7,none,23,0,20⟩,⟨9,none,25,0,20⟩,⟨10,none,26,0,20⟩,⟨11,none,31,0,20⟩,⟨12,none,31,0,20⟩,⟨15,none,20,0,20⟩,⟨16,none,22,0,20⟩,⟨24,none,4,0,20⟩,⟨27,none,0,0,20⟩,⟨28,none,1,0,20⟩,⟨29,none,4,0,20⟩]
set_option maxRecDepth 65536 in
private theorem info29 :
    (∀ i j, e29 i = e29 j → i=j) ∧ (∀ i j,graph (e29 i) (e29 j) = donorRel i j) ∧
    applySteps graph (image e29) 18 steps29 = some (vertices 522912251899,45) := by decide +kernel
def e30 : Small → V := ![3,4,9,17,10,24,30,37,36,29,23,28]
def steps30 : List Step := [⟨6,some 22,3,3,23⟩,⟨27,some 0,37,3,22⟩,⟨32,some 5,24,0,27⟩,⟨15,some 34,9,0,27⟩,⟨39,some 12,28,0,27⟩,⟨38,some 18,22,0,27⟩,⟨1,none,28,0,27⟩,⟨7,none,23,0,27⟩,⟨8,none,24,0,27⟩,⟨11,none,27,0,27⟩,⟨13,none,29,0,27⟩,⟨14,none,30,0,27⟩,⟨16,none,22,0,27⟩,⟨19,none,23,0,27⟩,⟨21,none,1,0,27⟩,⟨25,none,0,0,27⟩,⟨26,none,1,0,25⟩,⟨31,none,4,0,25⟩,⟨33,none,6,0,25⟩,⟨35,none,8,0,25⟩]
set_option maxRecDepth 65536 in
private theorem info30 :
    (∀ i j, e30 i = e30 j → i=j) ∧ (∀ i j,graph (e30 i) (e30 j) = donorRel i j) ∧
    applySteps graph (image e30) 18 steps30 = some (vertices 1099510579195,50) := by decide +kernel
def e31 : Small → V := ![7,12,17,16,18,39,34,22,36,37,32,23]
def steps31 : List Step := [⟨8,some 27,7,7,23⟩,⟨29,some 4,23,7,23⟩,⟨30,some 11,27,4,23⟩,⟨1,some 26,7,4,23⟩,⟨25,some 5,30,1,26⟩,⟨6,none,22,1,26⟩,⟨9,none,25,1,26⟩,⟨10,none,26,1,26⟩,⟨14,none,30,1,26⟩,⟨19,none,23,1,26⟩,⟨21,none,1,1,26⟩,⟨24,none,4,1,21⟩,⟨28,none,1,1,21⟩,⟨31,none,4,1,21⟩,⟨33,none,6,1,21⟩,⟨35,none,8,1,21⟩,⟨38,none,1,1,21⟩]
set_option maxRecDepth 65536 in
private theorem info31 :
    (∀ i j, e31 i = e31 j → i=j) ∧ (∀ i j,graph (e31 i) (e31 j) = donorRel i j) ∧
    applySteps graph (image e31) 18 steps31 = some (vertices 1099510538226,45) := by decide +kernel
def e32 : Small → V := ![0,17,9,12,11,23,27,31,28,36,37,25]
def steps32 : List Step := [⟨14,some 39,12,0,25⟩,⟨13,some 29,9,0,25⟩,⟨22,some 3,23,0,25⟩,⟨35,some 15,31,0,25⟩,⟨26,some 7,23,0,25⟩,⟨24,some 5,25,0,25⟩,⟨1,none,26,0,25⟩,⟨4,none,23,0,25⟩,⟨6,none,22,0,25⟩,⟨8,none,24,0,25⟩,⟨10,none,26,0,25⟩,⟨16,none,22,0,25⟩,⟨18,none,22,0,25⟩,⟨19,none,23,0,25⟩,⟨20,none,0,0,25⟩,⟨30,none,3,0,20⟩,⟨32,none,5,0,20⟩,⟨33,none,6,0,20⟩,⟨34,none,7,0,20⟩,⟨38,none,1,0,20⟩]
set_option maxRecDepth 65536 in
private theorem info32 :
    (∀ i j, e32 i = e32 j → i=j) ∧ (∀ i j,graph (e32 i) (e32 j) = donorRel i j) ∧
    applySteps graph (image e32) 18 steps32 = some (vertices 1099509530619,50) := by decide +kernel
def e33 : Small → V := ![6,12,14,11,19,28,25,38,30,39,31,33]
def steps33 : List Step := [⟨20,some 0,25,6,25⟩,⟨29,some 10,30,0,20⟩,⟨16,some 35,10,0,20⟩,⟨24,some 4,29,0,20⟩,⟨7,some 32,12,0,20⟩,⟨3,none,20,0,20⟩,⟨8,none,24,0,20⟩,⟨9,none,25,0,20⟩,⟨13,none,20,0,20⟩,⟨18,none,24,0,20⟩,⟨22,none,3,0,20⟩,⟨23,none,3,0,20⟩,⟨26,none,6,0,20⟩,⟨27,none,0,0,20⟩,⟨34,none,7,0,20⟩,⟨36,none,9,0,20⟩,⟨37,none,0,0,20⟩]
set_option maxRecDepth 65536 in
private theorem info33 :
    (∀ i j, e33 i = e33 j → i=j) ∧ (∀ i j,graph (e33 i) (e33 j) = donorRel i j) ∧
    applySteps graph (image e33) 18 steps33 = some (vertices 1099509366745,45) := by decide +kernel
def e34 : Small → V := ![21,26,25,38,31,7,15,11,19,6,1,5]
def steps34 : List Step := [⟨16,some 32,5,1,21⟩,⟨29,some 9,25,1,21⟩,⟨3,some 20,15,1,21⟩,⟨14,some 34,7,1,21⟩,⟨8,some 28,1,1,21⟩,⟨37,some 17,21,1,21⟩,⟨0,none,20,1,21⟩,⟨4,none,29,0,20⟩,⟨10,none,26,0,20⟩,⟨12,none,28,0,20⟩,⟨13,none,20,0,20⟩,⟨18,none,34,0,20⟩,⟨22,none,3,0,20⟩,⟨24,none,4,0,20⟩,⟨27,none,0,0,20⟩,⟨30,none,3,0,20⟩,⟨33,none,6,0,20⟩,⟨35,none,8,0,20⟩,⟨36,none,9,0,20⟩,⟨39,none,12,0,20⟩]
set_option maxRecDepth 65536 in
private theorem info34 :
    (∀ i j, e34 i = e34 j → i=j) ∧ (∀ i j,graph (e34 i) (e34 j) = donorRel i j) ∧
    applySteps graph (image e34) 18 steps34 = some (vertices 1099503239163,50) := by decide +kernel
def e35 : Small → V := ![5,13,9,16,10,33,30,35,36,29,32,25]
def steps35 : List Step := [⟨18,some 37,10,5,25⟩,⟨39,some 14,30,5,25⟩,⟨27,some 0,25,5,25⟩,⟨31,some 11,27,0,25⟩,⟨1,some 38,11,0,25⟩,⟨6,none,25,0,25⟩,⟨8,none,27,0,25⟩,⟨12,none,31,0,25⟩,⟨15,none,31,0,25⟩,⟨20,none,0,0,25⟩,⟨21,none,1,0,20⟩,⟨22,none,6,0,20⟩,⟨24,none,5,0,20⟩,⟨26,none,1,0,20⟩,⟨28,none,1,0,20⟩,⟨34,none,9,0,20⟩]
set_option maxRecDepth 65536 in
private theorem info35 :
    (∀ i j, e35 i = e35 j → i=j) ∧ (∀ i j,graph (e35 i) (e35 j) = donorRel i j) ∧
    applySteps graph (image e35) 18 steps35 = some (vertices 1099502583651,44) := by decide +kernel
def e36 : Small → V := ![25,20,32,27,33,15,6,8,7,13,0,5]
def steps36 : List Step := [⟨1,some 21,5,0,20⟩,⟨18,some 22,6,0,20⟩,⟨10,some 37,0,0,20⟩,⟨4,some 31,6,0,20⟩,⟨39,some 14,33,0,20⟩,⟨36,some 11,27,0,20⟩,⟨3,none,20,0,20⟩,⟨9,none,25,0,20⟩,⟨12,none,31,0,20⟩,⟨16,none,22,0,20⟩,⟨17,none,21,0,20⟩,⟨19,none,25,0,20⟩,⟨23,none,3,0,20⟩,⟨24,none,4,0,20⟩,⟨26,none,1,0,20⟩,⟨28,none,1,0,20⟩,⟨29,none,4,0,20⟩,⟨34,none,7,0,20⟩,⟨35,none,8,0,20⟩,⟨38,none,1,0,20⟩]
set_option maxRecDepth 65536 in
private theorem info36 :
    (∀ i j, e36 i = e36 j → i=j) ∧ (∀ i j,graph (e36 i) (e36 j) = donorRel i j) ∧
    applySteps graph (image e36) 18 steps36 = some (vertices 1098437885947,50) := by decide +kernel
def e37 : Small → V := ![6,17,9,8,16,37,22,35,28,36,33,25]
def steps37 : List Step := [⟨38,some 18,22,6,22⟩,⟨7,some 27,8,6,22⟩,⟨20,some 15,35,6,22⟩,⟨4,some 24,8,6,22⟩,⟨39,some 12,28,4,24⟩,⟨0,none,20,4,24⟩,⟨1,none,28,0,20⟩,⟨13,none,20,0,20⟩,⟨19,none,25,0,20⟩,⟨21,none,1,0,20⟩,⟨23,none,4,0,20⟩,⟨26,none,1,0,20⟩,⟨29,none,4,0,20⟩,⟨31,none,4,0,20⟩,⟨32,none,7,0,20⟩,⟨34,none,7,0,20⟩]
set_option maxRecDepth 65536 in
private theorem info37 :
    (∀ i j, e37 i = e37 j → i=j) ∧ (∀ i j,graph (e37 i) (e37 j) = donorRel i j) ∧
    applySteps graph (image e37) 18 steps37 = some (vertices 1098437866451,44) := by decide +kernel
def e38 : Small → V := ![29,37,33,30,36,12,9,11,14,17,10,13]
def steps38 : List Step := [⟨7,some 32,12,9,29⟩,⟨1,some 28,9,7,32⟩,⟨15,some 20,13,1,28⟩,⟨19,some 25,9,1,28⟩,⟨24,some 5,25,1,28⟩,⟨22,some 18,24,1,28⟩,⟨0,none,20,1,28⟩,⟨3,none,20,0,20⟩,⟨4,none,24,0,20⟩,⟨6,none,22,0,20⟩,⟨8,none,24,0,20⟩,⟨16,none,22,0,20⟩,⟨21,none,1,0,20⟩,⟨23,none,3,0,20⟩,⟨26,none,1,0,20⟩,⟨27,none,0,0,20⟩,⟨31,none,4,0,20⟩,⟨34,none,7,0,20⟩,⟨35,none,8,0,20⟩,⟨38,none,1,0,20⟩]
set_option maxRecDepth 65536 in
private theorem info38 :
    (∀ i j, e38 i = e38 j → i=j) ∧ (∀ i j,graph (e38 i) (e38 j) = donorRel i j) ∧
    applySteps graph (image e38) 18 steps38 = some (vertices 549755813883,50) := by decide +kernel
def e39 : Small → V := ![4,10,6,13,7,35,23,32,33,26,29,31]
def steps39 : List Step := [⟨28,some 3,23,4,23⟩,⟨36,some 16,32,3,23⟩,⟨18,some 34,7,3,23⟩,⟨0,some 27,7,3,23⟩,⟨21,some 1,26,0,27⟩,⟨5,none,21,0,27⟩,⟨8,none,27,0,27⟩,⟨9,none,28,0,27⟩,⟨11,none,27,0,27⟩,⟨15,none,21,0,27⟩,⟨17,none,21,0,27⟩,⟨20,none,0,0,27⟩,⟨22,none,3,0,20⟩,⟨24,none,4,0,20⟩,⟨25,none,0,0,20⟩,⟨30,none,3,0,20⟩,⟨37,none,0,0,20⟩,⟨38,none,1,0,20⟩]
set_option maxRecDepth 65536 in
private theorem info39 :
    (∀ i j, e39 i = e39 j → i=j) ∧ (∀ i j,graph (e39 i) (e39 j) = donorRel i j) ∧
    applySteps graph (image e39) 18 steps39 = some (vertices 549755269115,46) := by decide +kernel
def e40 : Small → V := ![23,35,26,25,37,16,17,0,6,10,19,7]
def steps40 : List Step := [⟨28,some 9,25,0,25⟩,⟨24,some 8,28,0,25⟩,⟨13,some 20,0,0,25⟩,⟨11,some 31,6,0,20⟩,⟨14,some 33,6,0,20⟩,⟨1,none,26,0,20⟩,⟨4,none,23,0,20⟩,⟨5,none,24,0,20⟩,⟨12,none,28,0,20⟩,⟨15,none,20,0,20⟩,⟨18,none,24,0,20⟩,⟨30,none,5,0,20⟩,⟨32,none,5,0,20⟩,⟨34,none,7,0,20⟩,⟨36,none,9,0,20⟩,⟨38,none,1,0,20⟩]
set_option maxRecDepth 65536 in
private theorem info40 :
    (∀ i j, e40 i = e40 j → i=j) ∧ (∀ i j,graph (e40 i) (e40 j) = donorRel i j) ∧
    applySteps graph (image e40) 18 steps40 = some (vertices 549078433779,44) := by decide +kernel
def e41 : Small → V := ![31,26,32,33,34,1,15,14,13,7,6,12]
def steps41 : List Step := [⟨24,some 5,32,1,26⟩,⟨36,some 11,31,1,26⟩,⟨19,some 35,15,1,26⟩,⟨0,some 25,5,1,26⟩,⟨4,none,24,0,25⟩,⟨8,none,24,0,25⟩,⟨9,none,25,0,25⟩,⟨10,none,26,0,25⟩,⟨16,none,32,0,25⟩,⟨17,none,33,0,25⟩,⟨18,none,24,0,25⟩,⟨37,none,0,0,25⟩,⟨38,none,1,0,25⟩]
set_option maxRecDepth 65536 in
private theorem info41 :
    (∀ i j, e41 i = e41 j → i=j) ∧ (∀ i j,graph (e41 i) (e41 j) = donorRel i j) ∧
    applySteps graph (image e41) 18 steps41 = some (vertices 547726819315,39) := by decide +kernel
def e42 : Small → V := ![23,31,30,24,38,15,19,18,5,11,4,3]
def steps42 : List Step := [⟨26,some 1,38,3,23⟩,⟨33,some 13,38,1,26⟩,⟨16,some 35,15,1,26⟩,⟨9,some 36,11,1,26⟩,⟨0,some 20,3,1,26⟩,⟨6,none,26,0,20⟩,⟨7,none,23,0,20⟩,⟨8,none,24,0,20⟩,⟨10,none,26,0,20⟩,⟨14,none,30,0,20⟩,⟨17,none,23,0,20⟩,⟨25,none,0,0,20⟩,⟨28,none,1,0,20⟩,⟨32,none,5,0,20⟩,⟨34,none,7,0,20⟩,⟨37,none,0,0,20⟩]
set_option maxRecDepth 65536 in
private theorem info42 :
    (∀ i j, e42 i = e42 j → i=j) ∧ (∀ i j,graph (e42 i) (e42 j) = donorRel i j) ∧
    applySteps graph (image e42) 18 steps42 = some (vertices 549078429691,44) := by decide +kernel
def e43 : Small → V := ![33,30,36,34,38,5,13,18,9,11,14,17]
def steps43 : List Step := [⟨4,some 24,5,5,30⟩,⟨0,some 20,13,4,24⟩,⟨26,some 1,38,0,20⟩,⟨35,some 16,36,0,20⟩,⟨3,none,20,0,20⟩,⟨6,none,26,0,20⟩,⟨7,none,26,0,20⟩,⟨8,none,24,0,20⟩,⟨10,none,26,0,20⟩,⟨15,none,20,0,20⟩,⟨19,none,35,0,20⟩,⟨23,none,3,0,20⟩,⟨25,none,0,0,20⟩]
set_option maxRecDepth 65536 in
private theorem info43 :
    (∀ i j, e43 i = e43 j → i=j) ∧ (∀ i j,graph (e43 i) (e43 j) = donorRel i j) ∧
    applySteps graph (image e43) 18 steps43 = some (vertices 404928589819,39) := by decide +kernel
def e44 : Small → V := ![24,28,31,33,37,9,18,17,6,12,8,4]
def steps44 : List Step := [⟨16,some 36,9,4,24⟩,⟨19,some 35,8,4,24⟩,⟨7,some 32,12,4,24⟩,⟨20,some 0,37,4,24⟩,⟨30,some 3,20,0,20⟩,⟨1,none,28,0,20⟩,⟨5,none,24,0,20⟩,⟨10,none,30,0,20⟩,⟨11,none,30,0,20⟩,⟨13,none,20,0,20⟩,⟨15,none,20,0,20⟩,⟨23,none,3,0,20⟩,⟨25,none,0,0,20⟩,⟨26,none,1,0,20⟩,⟨34,none,7,0,20⟩,⟨38,none,1,0,20⟩]
set_option maxRecDepth 65536 in
private theorem info44 :
    (∀ i j, e44 i = e44 j → i=j) ∧ (∀ i j,graph (e44 i) (e44 j) = donorRel i j) ∧
    applySteps graph (image e44) 18 steps44 = some (vertices 549078417403,44) := by decide +kernel
def e45 : Small → V := ![20,25,35,37,38,6,13,18,10,19,0,15]
def steps45 : List Step := [⟨28,some 1,38,0,20⟩,⟨36,some 11,38,0,20⟩,⟨7,some 26,1,0,20⟩,⟨4,some 23,7,0,20⟩,⟨3,none,20,0,20⟩,⟨5,none,25,0,20⟩,⟨8,none,28,0,20⟩,⟨9,none,25,0,20⟩,⟨12,none,28,0,20⟩,⟨16,none,35,0,20⟩,⟨17,none,23,0,20⟩,⟨24,none,4,0,20⟩,⟨31,none,4,0,20⟩,⟨32,none,5,0,20⟩]
set_option maxRecDepth 65536 in
private theorem info45 :
    (∀ i j, e45 i = e45 j → i=j) ∧ (∀ i j,graph (e45 i) (e45 j) = donorRel i j) ∧
    applySteps graph (image e45) 18 steps45 = some (vertices 522234871803,40) := by decide +kernel
def e46 : Small → V := ![23,25,34,35,36,0,17,16,15,9,19,7]
def steps46 : List Step := [⟨24,some 4,23,0,25⟩,⟨30,some 3,23,0,25⟩,⟨1,some 26,7,0,25⟩,⟨13,some 33,17,0,25⟩,⟨12,some 32,7,0,25⟩,⟨5,none,24,0,25⟩,⟨6,none,25,0,25⟩,⟨8,none,24,0,25⟩,⟨10,none,26,0,25⟩,⟨11,none,30,0,25⟩,⟨14,none,30,0,25⟩,⟨18,none,24,0,25⟩,⟨28,none,1,0,25⟩,⟨31,none,4,0,25⟩,⟨37,none,0,0,25⟩,⟨38,none,1,0,25⟩]
set_option maxRecDepth 65536 in
private theorem info46 :
    (∀ i j, e46 i = e46 j → i=j) ∧ (∀ i j,graph (e46 i) (e46 j) = donorRel i j) ∧
    applySteps graph (image e46) 18 steps46 = some (vertices 549077385211,44) := by decide +kernel
def e47 : Small → V := ![25,26,30,33,35,1,19,8,14,10,6,5]
def steps47 : List Step := [⟨12,some 28,1,1,26⟩,⟨18,some 37,10,1,26⟩,⟨36,some 9,25,1,26⟩,⟨4,some 24,5,1,26⟩,⟨7,none,26,1,26⟩,⟨11,none,30,1,26⟩,⟨16,none,35,1,26⟩,⟨17,none,33,1,26⟩,⟨23,none,4,1,26⟩,⟨31,none,4,1,26⟩,⟨32,none,5,1,26⟩,⟨34,none,7,1,26⟩,⟨38,none,1,1,26⟩]
set_option maxRecDepth 65536 in
private theorem info47 :
    (∀ i j, e47 i = e47 j → i=j) ∧ (∀ i j,graph (e47 i) (e47 j) = donorRel i j) ∧
    applySteps graph (image e47) 18 steps47 = some (vertices 549077344242,39) := by decide +kernel
def e48 : Small → V := ![20,32,25,38,30,16,3,11,19,5,13,0]
def steps48 : List Step := [⟨34,some 14,30,0,20⟩,⟨8,some 28,3,0,20⟩,⟨4,some 31,11,0,20⟩,⟨26,some 1,28,0,20⟩,⟨17,some 36,11,0,20⟩,⟨6,none,25,0,20⟩,⟨7,none,26,0,20⟩,⟨9,none,25,0,20⟩,⟨10,none,26,0,20⟩,⟨12,none,28,0,20⟩,⟨15,none,20,0,20⟩,⟨18,none,34,0,20⟩,⟨24,none,4,0,20⟩,⟨33,none,6,0,20⟩,⟨35,none,8,0,20⟩,⟨37,none,0,0,20⟩]
set_option maxRecDepth 65536 in
private theorem info48 :
    (∀ i j, e48 i = e48 j → i=j) ∧ (∀ i j,graph (e48 i) (e48 j) = donorRel i j) ∧
    applySteps graph (image e48) 18 steps48 = some (vertices 549070045179,44) := by decide +kernel
def e49 : Small → V := ![6,15,9,11,14,20,33,30,36,34,31,25]
def steps49 : List Step := [⟨32,some 13,20,6,25⟩,⟨1,some 28,9,6,25⟩,⟨37,some 10,30,1,28⟩,⟨24,some 18,34,1,28⟩,⟨0,none,20,1,28⟩,⟨5,none,24,0,20⟩,⟨8,none,24,0,20⟩,⟨12,none,28,0,20⟩,⟨16,none,32,0,20⟩,⟨26,none,1,0,20⟩,⟨35,none,8,0,20⟩,⟨38,none,1,0,20⟩]
set_option maxRecDepth 65536 in
private theorem info49 :
    (∀ i j, e49 i = e49 j → i=j) ∧ (∀ i j,graph (e49 i) (e49 j) = donorRel i j) ∧
    applySteps graph (image e49) 18 steps49 = some (vertices 549069389667,38) := by decide +kernel
def e50 : Small → V := ![0,5,12,6,13,24,20,33,31,32,25,37]
def steps50 : List Step := [⟨36,some 11,31,0,20⟩,⟨34,some 18,24,0,20⟩,⟨35,some 8,24,0,20⟩,⟨1,some 26,6,0,20⟩,⟨23,some 4,24,0,20⟩,⟨3,none,20,0,20⟩,⟨7,none,23,0,20⟩,⟨9,none,25,0,20⟩,⟨10,none,26,0,20⟩,⟨14,none,33,0,20⟩,⟨15,none,20,0,20⟩,⟨16,none,32,0,20⟩,⟨17,none,23,0,20⟩,⟨19,none,23,0,20⟩,⟨28,none,1,0,20⟩,⟨38,none,1,0,20⟩]
set_option maxRecDepth 65536 in
private theorem info50 :
    (∀ i j, e50 i = e50 j → i=j) ∧ (∀ i j,graph (e50 i) (e50 j) = donorRel i j) ∧
    applySteps graph (image e50) 18 steps50 = some (vertices 548004691963,44) := by decide +kernel
def e51 : Small → V := ![25,23,33,35,36,7,9,16,8,17,19,6]
def steps51 : List Step := [⟨12,some 31,6,6,25⟩,⟨1,some 26,6,6,25⟩,⟨18,some 34,7,1,26⟩,⟨20,some 0,25,1,26⟩,⟨4,none,23,0,20⟩,⟨13,none,20,0,20⟩,⟨15,none,20,0,20⟩,⟨24,none,4,0,20⟩,⟨28,none,1,0,20⟩,⟨32,none,7,0,20⟩,⟨37,none,0,0,20⟩,⟨38,none,1,0,20⟩]
set_option maxRecDepth 65536 in
private theorem info51 :
    (∀ i j, e51 i = e51 j → i=j) ∧ (∀ i j,graph (e51 i) (e51 j) = donorRel i j) ∧
    applySteps graph (image e51) 18 steps51 = some (vertices 548004672467,38) := by decide +kernel
end PEqualNP.Outside.L_meta_9838.MaskEar
