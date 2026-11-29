import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9838.MaskEar
abbrev V := Fin 40
variable (E : V → V → Bool)
def near (s : Finset V) (p : V) := (s.erase p).filter (fun q => E p q)
def distant (s : Finset V) (p : V) := s.erase p \ near E s p

def Separate (s : Finset V) := ∀ p∈s, ∀ q∈s, p≠q →
  ∃ r∈s, r≠p ∧ r≠q ∧ E p r=true ∧ E q r=false
def EdgeIn (s : Finset V) := ∃ a∈s, ∃ b∈s,E a b=true

def neighborBits : V → Nat := ![137607774208,275215548416,550433193984,1355808768,2709520384,5421137920,10842275840,21684551680,43369103360,86738206720,173476413440,346952826880,693905653760,288300728320,576599359488,53690236928,107378376704,214758850560,429517701120,859035402240,40969,163878,327756,655512,262448,524897,1218,2437,4874,9748,19496,38992,77984,155968,311936,623872,199168,398337,796674,544772]
def graph (a b : V) := (neighborBits a).testBit b.val
theorem graphSym : ∀ a b,graph a b = graph b a := by decide +kernel
theorem graphIrr : ∀ a,graph a a=false := by decide +kernel
def vertices (m : Nat) : Finset V := Finset.univ.filter (fun i => m.testBit i.val)
instance edgeDec (s : Finset V) : Decidable (EdgeIn graph s) := by unfold EdgeIn; infer_instance
instance sepDec (s : Finset V) : Decidable (Separate graph s) := by unfold Separate; infer_instance
def perm0 : V → V := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39]
set_option maxRecDepth 65536 in
theorem facts0 : (∀ a b,perm0 a = perm0 b → a=b) ∧ (∀ a b,graph (perm0 a) (perm0 b)=graph a b) := by decide +kernel
def perm208 : V → V := ![0,16,2,15,4,18,17,11,8,10,9,7,19,13,14,3,1,6,5,12,20,22,21,31,24,37,36,27,35,29,34,23,38,33,30,28,26,25,32,39]
set_option maxRecDepth 65536 in
theorem facts208 : (∀ a b,perm208 a = perm208 b → a=b) ∧ (∀ a b,graph (perm208 a) (perm208 b)=graph a b) := by decide +kernel
def perm35 : V → V := ![0,4,9,15,1,10,18,5,6,12,8,19,11,3,16,13,14,2,7,17,20,29,34,21,26,37,24,25,31,28,35,38,30,22,32,33,39,27,23,36]
set_option maxRecDepth 65536 in
theorem facts35 : (∀ a b,perm35 a = perm35 b → a=b) ∧ (∀ a b,graph (perm35 a) (perm35 b)=graph a b) := by decide +kernel
def perm7 : V → V := ![4,0,2,18,1,7,3,13,10,17,15,9,12,5,14,8,16,11,6,19,24,27,22,38,26,23,20,29,37,21,34,28,32,30,33,35,36,31,25,39]
set_option maxRecDepth 65536 in
theorem facts7 : (∀ a b,perm7 a = perm7 b → a=b) ∧ (∀ a b,graph (perm7 a) (perm7 b)=graph a b) := by decide +kernel
def perm2 : V → V := ![1,4,2,6,0,13,18,5,15,11,8,17,12,7,14,10,16,9,3,19,26,29,22,25,20,38,24,21,31,27,33,37,32,34,30,35,36,28,23,39]
set_option maxRecDepth 65536 in
theorem facts2 : (∀ a b,perm2 a = perm2 b → a=b) ∧ (∀ a b,graph (perm2 a) (perm2 b)=graph a b) := by decide +kernel
def perm3 : V → V := ![0,14,7,3,16,9,19,2,11,5,12,8,10,13,1,15,4,18,17,6,20,34,23,22,36,25,39,27,30,32,28,35,29,38,21,31,24,37,33,26]
set_option maxRecDepth 65536 in
theorem facts3 : (∀ a b,perm3 a = perm3 b → a=b) ∧ (∀ a b,graph (perm3 a) (perm3 b)=graph a b) := by decide +kernel
def perm555 : V → V := ![1,4,2,7,16,9,8,5,17,3,18,15,19,6,14,10,0,13,11,12,26,29,27,32,36,28,24,21,23,22,34,35,25,33,30,37,20,38,31,39]
set_option maxRecDepth 65536 in
theorem facts555 : (∀ a b,perm555 a = perm555 b → a=b) ∧ (∀ a b,graph (perm555 a) (perm555 b)=graph a b) := by decide +kernel
def perm23 : V → V := ![0,16,5,3,1,7,11,9,6,2,17,19,18,15,4,13,14,12,10,8,20,32,30,28,26,27,36,25,22,21,23,38,34,31,29,33,39,37,35,24]
set_option maxRecDepth 65536 in
theorem facts23 : (∀ a b,perm23 a = perm23 b → a=b) ∧ (∀ a b,graph (perm23 a) (perm23 b)=graph a b) := by decide +kernel
def perm4 : V → V := ![0,4,11,3,1,6,5,8,7,19,18,2,17,13,16,15,14,12,10,9,20,31,30,28,26,25,24,27,23,38,22,21,33,32,35,34,39,37,29,36]
set_option maxRecDepth 65536 in
theorem facts4 : (∀ a b,perm4 a = perm4 b → a=b) ∧ (∀ a b,graph (perm4 a) (perm4 b)=graph a b) := by decide +kernel
def perm11 : V → V := ![0,16,6,15,14,2,11,9,19,8,17,5,10,13,1,3,4,18,12,7,20,22,31,34,39,27,36,25,35,33,21,30,29,38,28,23,24,37,32,26]
set_option maxRecDepth 65536 in
theorem facts11 : (∀ a b,perm11 a = perm11 b → a=b) ∧ (∀ a b,graph (perm11 a) (perm11 b)=graph a b) := by decide +kernel
def perm31 : V → V := ![0,16,8,3,14,19,9,11,2,6,17,7,18,13,4,15,1,10,12,5,20,35,28,30,39,25,36,27,22,33,23,34,38,29,31,21,26,37,32,24]
set_option maxRecDepth 65536 in
theorem facts31 : (∀ a b,perm31 a = perm31 b → a=b) ∧ (∀ a b,graph (perm31 a) (perm31 b)=graph a b) := by decide +kernel
def perm47 : V → V := ![0,14,10,13,16,11,2,12,17,8,19,18,6,15,1,3,4,5,9,7,20,30,29,32,36,27,39,37,33,35,38,22,31,21,28,23,24,25,34,26]
set_option maxRecDepth 65536 in
theorem facts47 : (∀ a b,perm47 a = perm47 b → a=b) ∧ (∀ a b,graph (perm47 a) (perm47 b)=graph a b) := by decide +kernel
def perm74 : V → V := ![0,1,12,13,4,8,7,10,18,11,6,17,19,15,14,3,16,9,5,2,20,28,32,29,24,27,26,37,38,31,33,23,35,34,30,22,36,25,21,39]
set_option maxRecDepth 65536 in
theorem facts74 : (∀ a b,perm74 a = perm74 b → a=b) ∧ (∀ a b,graph (perm74 a) (perm74 b)=graph a b) := by decide +kernel
def perm84 : V → V := ![0,1,19,15,4,18,10,6,5,17,7,9,2,3,14,13,16,11,8,12,20,38,35,31,24,37,26,25,21,23,34,29,22,30,33,32,36,27,28,39]
set_option maxRecDepth 65536 in
theorem facts84 : (∀ a b,perm84 a = perm84 b → a=b) ∧ (∀ a b,graph (perm84 a) (perm84 b)=graph a b) := by decide +kernel
def perm53 : V → V := ![0,1,2,13,16,17,10,7,11,18,6,8,19,3,14,15,4,5,9,12,20,21,29,32,36,37,26,27,38,22,33,35,23,30,34,31,24,25,28,39]
set_option maxRecDepth 65536 in
theorem facts53 : (∀ a b,perm53 a = perm53 b → a=b) ∧ (∀ a b,graph (perm53 a) (perm53 b)=graph a b) := by decide +kernel
def perm378 : V → V := ![4,0,2,5,16,11,15,13,9,6,3,10,19,18,14,8,1,7,17,12,24,27,21,32,36,31,20,29,25,22,30,35,38,34,33,28,26,23,37,39]
set_option maxRecDepth 65536 in
theorem facts378 : (∀ a b,perm378 a = perm378 b → a=b) ∧ (∀ a b,graph (perm378 a) (perm378 b)=graph a b) := by decide +kernel
def perm223 : V → V := ![16,1,2,9,0,15,10,6,3,8,7,18,12,11,14,17,4,5,13,19,36,21,29,25,20,35,26,22,28,27,34,37,31,30,33,23,24,32,38,39]
set_option maxRecDepth 65536 in
theorem facts223 : (∀ a b,perm223 a = perm223 b → a=b) ∧ (∀ a b,graph (perm223 a) (perm223 b)=graph a b) := by decide +kernel
def perm36 : V → V := ![0,4,6,3,14,12,18,5,19,17,8,9,7,13,1,15,16,11,2,10,20,31,22,30,39,37,24,25,23,33,28,34,32,38,21,35,36,27,29,26]
set_option maxRecDepth 65536 in
theorem facts36 : (∀ a b,perm36 a = perm36 b → a=b) ∧ (∀ a b,graph (perm36 a) (perm36 b)=graph a b) := by decide +kernel
def perm39 : V → V := ![0,14,6,15,16,17,12,19,9,18,2,5,7,3,1,13,4,8,11,10,20,33,31,35,36,37,39,25,34,22,21,32,23,28,38,29,24,27,30,26]
set_option maxRecDepth 65536 in
theorem facts39 : (∀ a b,perm39 a = perm39 b → a=b) ∧ (∀ a b,graph (perm39 a) (perm39 b)=graph a b) := by decide +kernel
def perm34 : V → V := ![0,14,8,3,16,17,12,2,11,10,19,7,5,15,4,13,1,6,9,18,20,33,28,22,36,37,39,27,30,35,23,32,21,31,29,38,26,25,34,24]
set_option maxRecDepth 65536 in
theorem facts34 : (∀ a b,perm34 a = perm34 b → a=b) ∧ (∀ a b,graph (perm34 a) (perm34 b)=graph a b) := by decide +kernel
def perm119 : V → V := ![16,0,2,17,4,8,15,3,18,10,13,6,12,9,14,11,1,7,5,19,36,27,21,23,24,35,20,22,37,29,33,31,28,34,30,38,26,32,25,39]
set_option maxRecDepth 65536 in
theorem facts119 : (∀ a b,perm119 a = perm119 b → a=b) ∧ (∀ a b,graph (perm119 a) (perm119 b)=graph a b) := by decide +kernel
def perm44 : V → V := ![16,4,2,11,1,10,8,18,6,15,5,3,12,17,14,9,0,13,7,19,36,29,27,38,26,35,24,22,31,21,30,28,37,33,34,25,20,32,23,39]
set_option maxRecDepth 65536 in
theorem facts44 : (∀ a b,perm44 a = perm44 b → a=b) ∧ (∀ a b,graph (perm44 a) (perm44 b)=graph a b) := by decide +kernel
def perm270 : V → V := ![1,16,2,7,4,18,11,17,5,13,9,15,12,10,14,6,0,3,8,19,26,22,27,23,24,38,36,21,32,29,34,31,37,30,33,25,20,28,35,39]
set_option maxRecDepth 65536 in
theorem facts270 : (∀ a b,perm270 a = perm270 b → a=b) ∧ (∀ a b,graph (perm270 a) (perm270 b)=graph a b) := by decide +kernel
def perm433 : V → V := ![1,16,2,10,0,3,9,17,15,8,11,5,19,7,14,6,4,18,13,12,26,22,29,37,20,28,36,21,35,27,30,25,23,34,33,31,24,38,32,39]
set_option maxRecDepth 65536 in
theorem facts433 : (∀ a b,perm433 a = perm433 b → a=b) ∧ (∀ a b,graph (perm433 a) (perm433 b)=graph a b) := by decide +kernel
def perm10 : V → V := ![14,4,3,2,1,7,18,5,10,9,8,11,13,12,0,19,16,17,6,15,39,23,22,21,26,34,24,30,29,28,27,38,32,37,25,35,36,33,31,20]
set_option maxRecDepth 65536 in
theorem facts10 : (∀ a b,perm10 a = perm10 b → a=b) ∧ (∀ a b,graph (perm10 a) (perm10 b)=graph a b) := by decide +kernel
def perm116 : V → V := ![20,36,28,37,24,29,32,22,23,33,35,30,21,27,26,25,39,34,31,38,0,9,12,18,4,13,16,3,17,8,10,5,2,7,6,19,14,15,11,1]
set_option maxRecDepth 65536 in
theorem facts116 : (∀ a b,perm116 a = perm116 b → a=b) ∧ (∀ a b,graph (perm116 a) (perm116 b)=graph a b) := by decide +kernel
def perm5 : V → V := ![36,39,27,35,26,21,33,30,38,23,34,31,25,32,20,22,24,29,28,37,16,2,8,10,1,17,14,11,19,7,15,6,5,13,3,18,4,9,12,0]
set_option maxRecDepth 65536 in
theorem facts5 : (∀ a b,perm5 a = perm5 b → a=b) ∧ (∀ a b,graph (perm5 a) (perm5 b)=graph a b) := by decide +kernel
def perm259 : V → V := ![36,20,29,22,26,38,27,25,28,30,37,34,23,35,24,32,39,33,21,31,16,13,2,6,1,11,0,9,3,10,18,7,19,8,5,12,14,17,15,4]
set_option maxRecDepth 65536 in
theorem facts259 : (∀ a b,perm259 a = perm259 b → a=b) ∧ (∀ a b,graph (perm259 a) (perm259 b)=graph a b) := by decide +kernel
def perm85 : V → V := ![24,26,32,29,39,34,38,21,30,37,28,25,35,31,36,23,20,27,33,22,4,7,13,2,14,18,1,5,10,12,9,19,15,11,17,3,0,8,6,16]
set_option maxRecDepth 65536 in
theorem facts85 : (∀ a b,perm85 a = perm85 b → a=b) ∧ (∀ a b,graph (perm85 a) (perm85 b)=graph a b) := by decide +kernel
def perm19 : V → V := ![36,24,34,32,20,37,23,29,25,21,31,28,30,35,39,22,26,38,27,33,16,18,7,13,0,17,4,9,5,15,12,3,10,19,2,6,1,11,8,14]
set_option maxRecDepth 65536 in
theorem facts19 : (∀ a b,perm19 a = perm19 b → a=b) ∧ (∀ a b,graph (perm19 a) (perm19 b)=graph a b) := by decide +kernel
def perm75 : V → V := ![14,0,8,19,1,7,15,13,6,9,3,17,5,12,4,2,16,11,10,18,39,27,35,38,26,34,20,33,25,28,23,21,32,31,29,22,36,30,37,24]
set_option maxRecDepth 65536 in
theorem facts75 : (∀ a b,perm75 a = perm75 b → a=b) ∧ (∀ a b,graph (perm75 a) (perm75 b)=graph a b) := by decide +kernel
def perm167 : V → V := ![14,0,6,12,16,9,15,13,17,18,3,8,10,2,1,19,4,5,11,7,39,25,31,32,36,34,20,33,37,22,28,35,29,21,38,23,24,30,27,26]
set_option maxRecDepth 65536 in
theorem facts167 : (∀ a b,perm167 a = perm167 b → a=b) ∧ (∀ a b,graph (perm167 a) (perm167 b)=graph a b) := by decide +kernel
def perm237 : V → V := ![20,24,30,37,36,32,29,23,22,38,31,28,34,27,39,25,26,21,35,33,0,5,10,17,16,13,4,3,18,11,12,9,7,2,19,6,1,15,8,14]
set_option maxRecDepth 65536 in
theorem facts237 : (∀ a b,perm237 a = perm237 b → a=b) ∧ (∀ a b,graph (perm237 a) (perm237 b)=graph a b) := by decide +kernel
def perm239 : V → V := ![20,36,31,37,26,38,32,35,21,33,22,34,23,25,24,27,39,30,28,29,0,11,12,10,1,13,16,15,17,6,18,7,19,5,8,2,14,3,9,4]
set_option maxRecDepth 65536 in
theorem facts239 : (∀ a b,perm239 a = perm239 b → a=b) ∧ (∀ a b,graph (perm239 a) (perm239 b)=graph a b) := by decide +kernel
def perm242 : V → V := ![20,24,34,27,36,22,23,31,35,28,29,21,33,25,39,37,26,38,32,30,0,18,7,11,16,3,4,15,8,9,2,17,6,19,12,10,1,13,5,14]
set_option maxRecDepth 65536 in
theorem facts242 : (∀ a b,perm242 a = perm242 b → a=b) ∧ (∀ a b,graph (perm242 a) (perm242 b)=graph a b) := by decide +kernel
def perm292 : V → V := ![20,39,35,37,24,23,30,34,31,28,33,21,32,27,36,25,26,38,29,22,0,19,10,18,4,3,14,15,12,8,17,5,7,11,9,6,1,13,2,16]
set_option maxRecDepth 65536 in
theorem facts292 : (∀ a b,perm292 a = perm292 b → a=b) ∧ (∀ a b,graph (perm292 a) (perm292 b)=graph a b) := by decide +kernel
def perm301 : V → V := ![20,36,31,25,39,30,22,35,34,28,32,21,29,37,24,27,26,38,33,23,0,11,6,19,14,3,16,15,9,12,5,2,10,18,8,7,1,13,17,4]
set_option maxRecDepth 65536 in
theorem facts301 : (∀ a b,perm301 a = perm301 b → a=b) ∧ (∀ a b,graph (perm301 a) (perm301 b)=graph a b) := by decide +kernel
def perm376 : V → V := ![20,36,29,37,39,34,35,32,33,21,22,38,23,27,24,25,26,28,30,31,0,9,10,12,14,15,16,13,17,2,18,19,7,8,5,6,1,3,11,4]
set_option maxRecDepth 65536 in
theorem facts376 : (∀ a b,perm376 a = perm376 b → a=b) ∧ (∀ a b,graph (perm376 a) (perm376 b)=graph a b) := by decide +kernel
def perm521 : V → V := ![20,39,32,27,24,31,34,33,29,21,30,38,22,25,36,37,26,28,23,35,0,12,7,8,4,15,14,13,2,5,11,18,6,9,17,10,1,3,19,16]
set_option maxRecDepth 65536 in
theorem facts521 : (∀ a b,perm521 a = perm521 b → a=b) ∧ (∀ a b,graph (perm521 a) (perm521 b)=graph a b) := by decide +kernel
def perm146 : V → V := ![39,26,35,33,20,37,28,38,25,31,21,23,22,34,36,30,24,29,27,32,14,10,8,13,0,12,1,19,6,15,17,3,18,9,11,5,4,2,7,16]
set_option maxRecDepth 65536 in
theorem facts146 : (∀ a b,perm146 a = perm146 b → a=b) ∧ (∀ a b,graph (perm146 a) (perm146 b)=graph a b) := by decide +kernel
def perm295 : V → V := ![39,26,29,34,20,37,28,21,27,32,38,22,23,33,24,30,36,35,25,31,14,10,9,15,0,12,1,2,7,13,18,3,17,8,5,11,16,19,6,4]
set_option maxRecDepth 65536 in
theorem facts295 : (∀ a b,perm295 a = perm295 b → a=b) ∧ (∀ a b,graph (perm295 a) (perm295 b)=graph a b) := by decide +kernel
def perm425 : V → V := ![39,36,38,34,20,27,22,35,25,29,32,23,28,33,26,30,24,31,37,21,14,11,18,15,0,2,16,19,9,13,7,3,8,6,10,5,4,12,17,1]
set_option maxRecDepth 65536 in
theorem facts425 : (∀ a b,perm425 a = perm425 b → a=b) ∧ (∀ a b,graph (perm425 a) (perm425 b)=graph a b) := by decide +kernel
def set0 := vertices 549078433787
set_option maxRecDepth 65536 in
theorem condition0 : EdgeIn graph set0 ∧ Separate graph set0 ∧ (∀ p∈set0, EdgeIn graph (set0.erase p)) ∧ (∀ p∈set0, EdgeIn graph (distant graph set0 p)) := by decide +kernel
theorem kept0G0 : set0.image perm0 = set0 := by decide +kernel
theorem kept0G2 : set0.image perm2 = set0 := by decide +kernel
theorem kept0G7 : set0.image perm7 = set0 := by decide +kernel
theorem kept0G44 : set0.image perm44 = set0 := by decide +kernel
theorem kept0G53 : set0.image perm53 = set0 := by decide +kernel
theorem kept0G119 : set0.image perm119 = set0 := by decide +kernel
theorem kept0G208 : set0.image perm208 = set0 := by decide +kernel
theorem kept0G223 : set0.image perm223 = set0 := by decide +kernel
theorem kept0G270 : set0.image perm270 = set0 := by decide +kernel
theorem kept0G378 : set0.image perm378 = set0 := by decide +kernel
theorem kept0G433 : set0.image perm433 = set0 := by decide +kernel
theorem kept0G555 : set0.image perm555 = set0 := by decide +kernel
def set1 := vertices 961903853566
set_option maxRecDepth 65536 in
theorem condition1 : EdgeIn graph set1 ∧ Separate graph set1 ∧ (∀ p∈set1, EdgeIn graph (set1.erase p)) ∧ (∀ p∈set1, EdgeIn graph (distant graph set1 p)) := by decide +kernel
theorem kept1G0 : set1.image perm0 = set1 := by decide +kernel
theorem kept1G3 : set1.image perm3 = set1 := by decide +kernel
theorem kept1G4 : set1.image perm4 = set1 := by decide +kernel
theorem kept1G11 : set1.image perm11 = set1 := by decide +kernel
theorem kept1G23 : set1.image perm23 = set1 := by decide +kernel
theorem kept1G31 : set1.image perm31 = set1 := by decide +kernel
theorem kept1G34 : set1.image perm34 = set1 := by decide +kernel
theorem kept1G35 : set1.image perm35 = set1 := by decide +kernel
theorem kept1G36 : set1.image perm36 = set1 := by decide +kernel
theorem kept1G39 : set1.image perm39 = set1 := by decide +kernel
theorem kept1G47 : set1.image perm47 = set1 := by decide +kernel
theorem kept1G74 : set1.image perm74 = set1 := by decide +kernel
theorem kept1G84 : set1.image perm84 = set1 := by decide +kernel
theorem kept1G208 : set1.image perm208 = set1 := by decide +kernel
def set2 := vertices 1099511627774
set_option maxRecDepth 65536 in
theorem condition2 : EdgeIn graph set2 ∧ Separate graph set2 ∧ (∀ p∈set2, EdgeIn graph (set2.erase p)) ∧ (∀ p∈set2, EdgeIn graph (distant graph set2 p)) := by decide +kernel
theorem kept2G0 : set2.image perm0 = set2 := by decide +kernel
theorem kept2G3 : set2.image perm3 = set2 := by decide +kernel
theorem kept2G4 : set2.image perm4 = set2 := by decide +kernel
theorem kept2G11 : set2.image perm11 = set2 := by decide +kernel
theorem kept2G23 : set2.image perm23 = set2 := by decide +kernel
theorem kept2G31 : set2.image perm31 = set2 := by decide +kernel
theorem kept2G34 : set2.image perm34 = set2 := by decide +kernel
theorem kept2G35 : set2.image perm35 = set2 := by decide +kernel
theorem kept2G36 : set2.image perm36 = set2 := by decide +kernel
theorem kept2G39 : set2.image perm39 = set2 := by decide +kernel
theorem kept2G47 : set2.image perm47 = set2 := by decide +kernel
theorem kept2G74 : set2.image perm74 = set2 := by decide +kernel
theorem kept2G84 : set2.image perm84 = set2 := by decide +kernel
theorem kept2G208 : set2.image perm208 = set2 := by decide +kernel
def set3 := vertices 1099511627771
set_option maxRecDepth 65536 in
theorem condition3 : EdgeIn graph set3 ∧ Separate graph set3 ∧ (∀ p∈set3, EdgeIn graph (set3.erase p)) ∧ (∀ p∈set3, EdgeIn graph (distant graph set3 p)) := by decide +kernel
theorem kept3G0 : set3.image perm0 = set3 := by decide +kernel
theorem kept3G2 : set3.image perm2 = set3 := by decide +kernel
theorem kept3G7 : set3.image perm7 = set3 := by decide +kernel
theorem kept3G44 : set3.image perm44 = set3 := by decide +kernel
theorem kept3G53 : set3.image perm53 = set3 := by decide +kernel
theorem kept3G119 : set3.image perm119 = set3 := by decide +kernel
theorem kept3G208 : set3.image perm208 = set3 := by decide +kernel
theorem kept3G223 : set3.image perm223 = set3 := by decide +kernel
theorem kept3G270 : set3.image perm270 = set3 := by decide +kernel
theorem kept3G378 : set3.image perm378 = set3 := by decide +kernel
theorem kept3G433 : set3.image perm433 = set3 := by decide +kernel
theorem kept3G555 : set3.image perm555 = set3 := by decide +kernel
def set4 := vertices 1099511627775
set_option maxRecDepth 65536 in
theorem condition4 : EdgeIn graph set4 ∧ Separate graph set4 ∧ (∀ p∈set4, EdgeIn graph (set4.erase p)) ∧ (∀ p∈set4, EdgeIn graph (distant graph set4 p)) := by decide +kernel
theorem kept4G0 : set4.image perm0 = set4 := by decide +kernel
theorem kept4G2 : set4.image perm2 = set4 := by decide +kernel
theorem kept4G3 : set4.image perm3 = set4 := by decide +kernel
theorem kept4G4 : set4.image perm4 = set4 := by decide +kernel
theorem kept4G5 : set4.image perm5 = set4 := by decide +kernel
theorem kept4G7 : set4.image perm7 = set4 := by decide +kernel
theorem kept4G10 : set4.image perm10 = set4 := by decide +kernel
theorem kept4G11 : set4.image perm11 = set4 := by decide +kernel
theorem kept4G19 : set4.image perm19 = set4 := by decide +kernel
theorem kept4G23 : set4.image perm23 = set4 := by decide +kernel
theorem kept4G31 : set4.image perm31 = set4 := by decide +kernel
theorem kept4G35 : set4.image perm35 = set4 := by decide +kernel
theorem kept4G36 : set4.image perm36 = set4 := by decide +kernel
theorem kept4G39 : set4.image perm39 = set4 := by decide +kernel
theorem kept4G47 : set4.image perm47 = set4 := by decide +kernel
theorem kept4G74 : set4.image perm74 = set4 := by decide +kernel
theorem kept4G75 : set4.image perm75 = set4 := by decide +kernel
theorem kept4G84 : set4.image perm84 = set4 := by decide +kernel
theorem kept4G85 : set4.image perm85 = set4 := by decide +kernel
theorem kept4G116 : set4.image perm116 = set4 := by decide +kernel
theorem kept4G146 : set4.image perm146 = set4 := by decide +kernel
theorem kept4G167 : set4.image perm167 = set4 := by decide +kernel
theorem kept4G237 : set4.image perm237 = set4 := by decide +kernel
theorem kept4G239 : set4.image perm239 = set4 := by decide +kernel
theorem kept4G242 : set4.image perm242 = set4 := by decide +kernel
theorem kept4G259 : set4.image perm259 = set4 := by decide +kernel
theorem kept4G292 : set4.image perm292 = set4 := by decide +kernel
theorem kept4G295 : set4.image perm295 = set4 := by decide +kernel
theorem kept4G301 : set4.image perm301 = set4 := by decide +kernel
theorem kept4G376 : set4.image perm376 = set4 := by decide +kernel
theorem kept4G425 : set4.image perm425 = set4 := by decide +kernel
theorem kept4G521 : set4.image perm521 = set4 := by decide +kernel
theorem kept4G555 : set4.image perm555 = set4 := by decide +kernel
end PEqualNP.Outside.L_meta_9838.MaskEar
