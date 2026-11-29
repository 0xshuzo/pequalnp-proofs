import PEqualNP.Defs

namespace PEqualNP.Outside.PhpForcedTriples
-- Board bits are consecutive three-hole pigeon rows. Each raw occurrence
-- includes its raw mask and private samples at which only that row is false.
structure Raw where
  pos : Bool
  mask : Nat
  examples : List Nat
def raws : List Raw := [
  ⟨false,7,[672, 784, 1120, 1288, 2128, 2184]⟩,
  ⟨false,56,[644, 770, 1092, 1281, 2114, 2177]⟩,
  ⟨false,448,[532, 546, 1036, 1057, 2058, 2065]⟩,
  ⟨false,3584,[84, 98, 140, 161, 266, 273]⟩,
  ⟨true,9,[1289, 2185]⟩,
  ⟨true,65,[1121, 2129]⟩,
  ⟨true,72,[1100, 2122]⟩,
  ⟨true,513,[673, 785]⟩,
  ⟨true,520,[652, 778]⟩,
  ⟨true,576,[596, 610]⟩,
  ⟨true,18,[786, 2130]⟩,
  ⟨true,130,[674, 2186]⟩,
  ⟨true,144,[660, 2193]⟩,
  ⟨true,1026,[1122, 1290]⟩,
  ⟨true,1040,[1108, 1297]⟩,
  ⟨true,1152,[1164, 1185]⟩,
  ⟨true,36,[676, 1124]⟩,
  ⟨true,260,[788, 1292]⟩,
  ⟨true,288,[802, 1313]⟩,
  ⟨true,2052,[2132, 2188]⟩,
  ⟨true,2080,[2146, 2209]⟩,
  ⟨true,2304,[2314, 2321]⟩]

def hit (x : Nat) (r : Raw) : Bool := (x &&& r.mask) == (if r.pos then r.mask else 0)
def keys : List (Nat × Raw) := (List.range 22).zip raws
def parity (m : Nat) : Nat := ((List.range 12).filter fun i => m.testBit i).length % 2
def eligible (x c : Nat) : Bool := keys.any fun e => hit x e.2 &&
  (parity (x &&& (c/2)) == c % 2) &&
  e.2.examples.all (fun z => parity (z &&& (c/2)) == c % 2)
def opt (g x : Nat) : Bool := keys.any fun e => g.testBit e.1 && hit x e.2
def uniqueGroup (g x : Nat) : Bool := keys.all fun e => !hit x e.2 || g.testBit e.1
def triple (x y z : Nat) : Nat := x ^^^ y ^^^ z
def closed (P : Nat → Prop) := ∀ x y z, P x → P y → P z → P (triple x y z)
def sole (j x : Nat) : Bool := keys.all fun e => hit x e.2 == decide (e.1 = j)
theorem privateSamples : keys.all (fun e => e.2.examples.all (sole e.1)) = true := by decide

structure Candidate (g f a b : Nat) where
  P : Nat → Prop
  A : Nat → Prop
  first : ∀ x, P x → opt g x = true
  mandatory : ∀ x, uniqueGroup g x = true → P x
  cfirst : closed P
  cnext : closed A
  hist : ∀ x, A x → P x ∨ eligible x a = true
  root : ∀ x, P x ∨ eligible x (2*f) = true ∨ eligible x (2*f+1) = true ∨ A x ∨ eligible x b = true

def seed (g f b x : Nat) : Bool :=
  !(opt g x || eligible x (2*f) || eligible x (2*f+1) || eligible x b)

theorem force {g f a b : Nat} (C : Candidate g f a b) {v : Nat}
    (hv : seed g f b v = true) : C.A v := by
  have z : opt g v = false ∧ eligible v (2*f) = false ∧
      eligible v (2*f+1) = false ∧ eligible v b = false := by
    simpa [seed, Bool.or_assoc] using hv
  rcases C.root v with h | h | h | h | h
  · exact False.elim (Bool.false_ne_true (z.1.symm.trans (C.first _ h)))
  · exact False.elim (Bool.false_ne_true (z.2.1.symm.trans h))
  · exact False.elim (Bool.false_ne_true (z.2.2.1.symm.trans h))
  · exact h
  · exact False.elim (Bool.false_ne_true (z.2.2.2.symm.trans h))

theorem impossible {g f a b u v w h k : Nat} (C : Candidate g f a b)
    (seeds : seed g f b u = true ∧ seed g f b v = true ∧ seed g f b w = true)
    (out : eligible (triple u v w) a = false)
    (miss : opt g (triple u v w) = false ∨
      (uniqueGroup g h = true ∧ uniqueGroup g k = true ∧
       opt g (triple h k (triple u v w)) = false)) : False := by
  have flat := C.cnext _ _ _ (force C seeds.1) (force C seeds.2.1) (force C seeds.2.2)
  rcases C.hist _ flat with p | raw
  · rcases miss with no | ⟨hu,hv,no⟩
    · exact Bool.false_ne_true (no.symm.trans (C.first _ p))
    · exact Bool.false_ne_true (no.symm.trans
        (C.first _ (C.cfirst _ _ _ (C.mandatory _ hu) (C.mandatory _ hv) p)))
  · exact Bool.false_ne_true (out.symm.trans raw)

theorem case0 (C : Candidate 1 8 1171 128) : False :=
  impossible (u:=161) (v:=2132) (w:=172) (h:=1120) (k:=1288) C (by decide) (by decide) (by decide)

theorem case1 (C : Candidate 1 8 1180 128) : False :=
  impossible (u:=161) (v:=2132) (w:=172) (h:=1120) (k:=1288) C (by decide) (by decide) (by decide)

theorem case2 (C : Candidate 1 8 1171 143) : False :=
  impossible (u:=161) (v:=2132) (w:=172) (h:=1120) (k:=1288) C (by decide) (by decide) (by decide)

theorem case3 (C : Candidate 1 8 1171 1024) : False :=
  impossible (u:=788) (v:=1057) (w:=1068) (h:=672) (k:=1288) C (by decide) (by decide) (by decide)

theorem case4 (C : Candidate 1 8 1180 1024) : False :=
  impossible (u:=788) (v:=1057) (w:=1068) (h:=672) (k:=1288) C (by decide) (by decide) (by decide)

theorem case5 (C : Candidate 1 8 1171 1039) : False :=
  impossible (u:=788) (v:=1057) (w:=1068) (h:=672) (k:=1288) C (by decide) (by decide) (by decide)

theorem case6 (C : Candidate 177 8 1180 1024) : False :=
  impossible (u:=788) (v:=1057) (w:=1068) (h:=672) (k:=1288) C (by decide) (by decide) (by decide)

theorem case7 (C : Candidate 177 8 1180 128) : False :=
  impossible (u:=161) (v:=2132) (w:=172) (h:=1120) (k:=1288) C (by decide) (by decide) (by decide)

end PEqualNP.Outside.PhpForcedTriples
