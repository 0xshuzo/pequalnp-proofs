import PEqualNP.Defs
namespace RoleCubes9471
abbrev P := Fin 6
abbrev H := Fin 5
abbrev V := P × H
abbrev I := Fin 6
abbrev W := BitVec 6
abbrev X := V → Bool
def absent (x : X) (p : P) : Prop := ∀ h : H,x (p,h) ≠ true
def twin (x : X) (p : P) (h : H) : Prop := ∃ q : P,q ≠ p ∧ x (q,h)=true
instance (x : X) (p : P) : Decidable (absent x p) := by unfold absent; infer_instance
instance (x : X) (p : P) (h : H) : Decidable (twin x p h) := by unfold twin; infer_instance
def sees : List V → X → Prop
  | [],x => ∃ p, absent x p
  | (p,h)::rest,x => absent x p ∨ (x (p,h)=true ∧ (twin x p h ∨ sees rest x))
structure Grid where
  endMask : W
  yes : V → W
  go : V → W
def advance (g : Grid) (v : V) (x : W) := g.yes v ||| (g.go v &&& x)
def trace (g : Grid) : List V → W
  | [] => g.endMask
  | v::t => advance g v (trace g t)
def bound (g : Grid) (ok : W → Bool)
    (lastOK : ok g.endMask = true) (stepOK : ∀ v m,ok m=true → ok (advance g v m)=true) :
    ∀ ch, ok (trace g ch)=true
  | [] => lastOK
  | v::t => stepOK v _ (bound g ok lastOK stepOK t)
def Model (g : Grid) (xs : I → X) : Prop :=
    (∀ i : I, g.endMask.getLsbD i.val = true ↔ ∃ p, absent (xs i) p) ∧
    (∀ (v : V) (i : I),(g.yes v).getLsbD i.val=true ↔
      absent (xs i) v.1 ∨ (xs i v=true ∧ twin (xs i) v.1 v.2)) ∧
    (∀ (v : V) (i : I),(g.go v).getLsbD i.val=true ↔ xs i v=true)
instance (g : Grid) (xs : I → X) : Decidable (Model g xs) := by unfold Model; infer_instance
theorem exactly (g : Grid) (xs : I → X) (cert : Model g xs) (ch : List V) (i : I) :
    (trace g ch).getLsbD i.val=true ↔ sees ch (xs i) := by
  induction ch with
  | nil => exact cert.1 i
  | cons v t ih =>
    rcases v with ⟨p,h⟩
    simp only [trace,advance,BitVec.getLsbD_or,BitVec.getLsbD_and,Bool.or_eq_true,
      Bool.and_eq_true,cert.2.1,cert.2.2,ih,sees]
    tauto
theorem exclude (g : Grid) (xs : I → X) (cert : Model g xs) (ok : W → Bool) (u v : V)
    (z : ok g.endMask = true) (step : ∀ t m,ok m=true → ok (advance g t m)=true)
    (bad : ∀ a b : W,ok a=true → ok b=true → ∃ i : I,
       (advance g u a).getLsbD i.val=false ∧ (advance g v b).getLsbD i.val=false) :
    ¬ ∃ t s : List V,∀ i : I,sees (u::t) (xs i) ∨ sees (v::s) (xs i) := by
  rintro ⟨t,s,cover⟩
  obtain ⟨i,lo,hi⟩ := bad (trace g t) (trace g s) (bound g ok z step t) (bound g ok z step s)
  rcases cover i with h|h
  · have e := (exactly g xs cert (u::t) i).mpr h
    change (advance g u (trace g t)).getLsbD i.val=true at e
    rw [lo] at e
    contradiction
  · have e := (exactly g xs cert (v::s) i).mpr h
    change (advance g v (trace g s)).getLsbD i.val=true at e
    rw [hi] at e
    contradiction
def idx (v : V) := 5*v.1.val+v.2.val
def data (xs : Array Nat) (i : I) : X := fun v => (xs[i.val]?.getD 0).testBit (idx v)
def grid (z : W) (yes go : Array W) : Grid := ⟨z,fun v => yes[idx v]?.getD 0,fun v => go[idx v]?.getD 0⟩
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace R0
def xs := data #[68296976,68296968,68305152,68297216,68297216,68297216]
def g := grid 60 #[60,60,60,62,60,0,0,0,3,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] #[0,0,0,2,1,0,0,0,7,56,0,0,0,59,4,0,0,63,0,0,63,0,0,0,0,0,63,0,0,0]
def ok (a : W) := (9187201950435737599 : Nat).testBit a.toNat
private theorem model : Model g xs := by decide +kernel
private theorem endOK : ok g.endMask=true := by decide +kernel
private theorem stepOK : ∀ v m, ok m=true → ok (advance g v m)=true := by decide +kernel
private theorem bad : ∀ a b : W,ok a=true → ok b=true → ∃ i : I,(advance g ((4,0) : V) a).getLsbD i.val=false ∧ (advance g ((1,0) : V) b).getLsbD i.val=false := by decide +kernel
theorem fixed : ¬∃ t s : List V,∀ i : I,sees (((4,0) : V)::t) (xs i) ∨ sees (((1,0) : V)::s) (xs i) := exclude g xs model ok _ _ endOK stepOK bad
theorem others : ∀ i : I,xs i ((4,0) : V)=true ∧ ∀ w : V,(1005427904 : Nat).testBit (idx w)=true → ¬absent (xs i) w.1 ∧ xs i w=false := by decide +kernel
end R0
namespace R1
def xs := data #[269623554,68305160,68297224,68296976,269631744,269623808]
def g := grid 48 #[48,48,48,54,48,0,0,0,27,0,0,0,0,45,0,0,0,0,0,0,0,0,0,0,0,0,0,0,49,0] #[0,1,0,6,8,0,0,0,27,36,0,0,0,45,18,0,0,63,0,0,63,0,0,0,0,0,14,0,49,0]
def ok (a : W) := (96602503463780223 : Nat).testBit a.toNat
private theorem model : Model g xs := by decide +kernel
private theorem endOK : ok g.endMask=true := by decide +kernel
private theorem stepOK : ∀ v m, ok m=true → ok (advance g v m)=true := by decide +kernel
private theorem bad : ∀ a b : W,ok a=true → ok b=true → ∃ i : I,(advance g ((4,0) : V) a).getLsbD i.val=false ∧ (advance g ((5,1) : V) b).getLsbD i.val=false := by decide +kernel
theorem fixed : ¬∃ t s : List V,∀ i : I,sees (((4,0) : V)::t) (xs i) ∨ sees (((5,1) : V)::s) (xs i) := exclude g xs model ok _ _ endOK stepOK bad
theorem others : ∀ i : I,xs i ((4,0) : V)=true ∧ ∀ w : V,(736992480 : Nat).testBit (idx w)=true → ¬absent (xs i) w.1 ∧ xs i w=false := by decide +kernel
end R1
namespace R2
def xs := data #[538059010,68305160,68297224,68296976,538067200,538059264]
def g := grid 48 #[48,48,48,54,48,0,0,0,11,32,0,0,0,13,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,48] #[0,1,0,6,8,0,0,0,27,36,0,0,0,45,18,0,0,63,0,0,63,0,0,0,0,0,14,0,0,49]
def ok (a : W) := (96602503463780223 : Nat).testBit a.toNat
private theorem model : Model g xs := by decide +kernel
private theorem endOK : ok g.endMask=true := by decide +kernel
private theorem stepOK : ∀ v m, ok m=true → ok (advance g v m)=true := by decide +kernel
private theorem bad : ∀ a b : W,ok a=true → ok b=true → ∃ i : I,(advance g ((4,0) : V) a).getLsbD i.val=false ∧ (advance g ((5,1) : V) b).getLsbD i.val=false := by decide +kernel
theorem fixed : ¬∃ t s : List V,∀ i : I,sees (((4,0) : V)::t) (xs i) ∨ sees (((5,1) : V)::s) (xs i) := exclude g xs model ok _ _ endOK stepOK bad
theorem others : ∀ i : I,xs i ((4,0) : V)=true ∧ ∀ w : V,(468557024 : Nat).testBit (idx w)=true → ¬absent (xs i) w.1 ∧ xs i w=false := by decide +kernel
end R2
namespace R3
def xs := data #[35791120,35791112,35799296,35791360,35791360,35791360]
def g := grid 60 #[60,60,60,62,60,0,0,0,3,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] #[0,0,0,2,1,0,0,0,7,56,0,0,0,59,4,0,0,63,0,0,0,63,0,0,0,63,0,0,0,0]
def ok (a : W) := (9187201950435737599 : Nat).testBit a.toNat
private theorem model : Model g xs := by decide +kernel
private theorem endOK : ok g.endMask=true := by decide +kernel
private theorem stepOK : ∀ v m, ok m=true → ok (advance g v m)=true := by decide +kernel
private theorem bad : ∀ a b : W,ok a=true → ok b=true → ∃ i : I,(advance g ((5,0) : V) a).getLsbD i.val=false ∧ (advance g ((1,0) : V) b).getLsbD i.val=false := by decide +kernel
theorem fixed : ¬∃ t s : List V,∀ i : I,sees (((5,0) : V)::t) (xs i) ∨ sees (((1,0) : V)::s) (xs i) := exclude g xs model ok _ _ endOK stepOK bad
theorem others : ∀ i : I,xs i ((5,0) : V)=true ∧ ∀ w : V,(1037933760 : Nat).testBit (idx w)=true → ¬absent (xs i) w.1 ∧ xs i w=false := by decide +kernel
end R3
end RoleCubes9471
