import PEqualNP.Defs
namespace WordAtlas9829
abbrev V := Fin 24
abbrev I := Fin 26
abbrev W := I × I
def readI (x : V → Bool) (v : I) : Bool := if h : v.val < 24 then x ⟨v.val,h⟩ else decide (v.val = 24)
def joinW (x : V → Bool) (e : W) : Bool := readI x e.1 && readI x e.2
def code (e : W) := min e.1.val e.2.val * 26 + max e.1.val e.2.val
def digits (k : Nat) : W := (Fin.ofNat 26 (k/26), Fin.ofNat 26 (k%26))
theorem splitCode : ∀ a b : I, digits (code (a,b)) = (a,b) ∨ digits (code (a,b)) = (b,a) := by decide +kernel
theorem rebuild (e : W) (x : V → Bool) : joinW x (digits (code e)) = joinW x e := by
  obtain ⟨a,b⟩ := e
  rcases splitCode a b with h|h <;> rw [h] <;> simp [joinW,Bool.and_comm]
def packed : List W → Nat
  | [] => 0
  | t::ts => if t.1.val = 25 ∨ t.2.val = 25 then packed ts else (1 <<< code t) ||| packed ts
theorem occurs (ts : List W) (k : Nat) :
    (packed ts).testBit k = true ↔ ∃ t∈ts, (t.1.val ≠ 25 ∧ t.2.val ≠ 25) ∧ code t=k := by
  induction ts with
  | nil => simp [packed]
  | cons a ts ih =>
    by_cases dead : a.1.val = 25 ∨ a.2.val = 25
    · rw [packed,if_pos dead,ih]
      constructor
      · rintro ⟨t,ht,h,e⟩; exact ⟨t,List.mem_cons_of_mem _ ht,h,e⟩
      · rintro ⟨t,ht,h,e⟩
        rcases List.mem_cons.mp ht with rfl|ht
        · exact False.elim (dead.elim h.1 h.2)
        · exact ⟨t,ht,h,e⟩
    · simp only [packed,if_neg dead,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih]
      constructor
      · rintro (eq|⟨t,ht,h,e⟩)
        · exact ⟨a,by simp,not_or.mp dead,eq⟩
        · exact ⟨t,List.mem_cons_of_mem _ ht,h,e⟩
      · rintro ⟨t,ht,h,e⟩
        rcases List.mem_cons.mp ht with rfl|ht
        · exact Or.inl e
        · exact Or.inr ⟨t,ht,h,e⟩
def poly (ws : List W) (x : V → Bool) := ws.any (joinW x)
theorem liveOf (x : V → Bool) (t : W) (h : joinW x t = true) : t.1.val ≠ 25 ∧ t.2.val ≠ 25 := by
  have bad (i : I) (e : i.val = 25) : readI x i = false := by simp [readI,e]
  constructor
  · intro e; simp [joinW,bad _ e] at h
  · intro e; simp [joinW,bad _ e] at h
theorem oneDir {ws vs : List W} (h : packed ws = packed vs) (x : V → Bool) :
    poly ws x = true → poly vs x = true := by
  intro p
  obtain ⟨t,mem,ht⟩ := List.any_eq_true.mp p
  have present := (occurs ws (code t)).mpr ⟨t,mem,liveOf x t ht,rfl⟩
  rw [h] at present
  obtain ⟨s,ins,_,eqn⟩ := (occurs vs (code t)).mp present
  apply List.any_eq_true.mpr
  refine ⟨s,ins,?_⟩
  rw [← rebuild s x, eqn, rebuild t x, ht]
theorem equalPoly {ws vs : List W} (h : packed ws = packed vs) (x : V → Bool) : poly ws x = poly vs x :=
  Bool.eq_iff_iff.mpr ⟨oneDir h x,oneDir h.symm x⟩
end WordAtlas9829
namespace WordAtlas9829
def promote (i : V) : I := ⟨i.val,by omega⟩
def fetch (x : V → Bool) (i : V) : readI x (promote i) = x i := by simp [readI,promote,i.isLt]
def constant (b : Bool) : I := if b then 24 else 25
theorem getConst (x : V → Bool) (b : Bool) : readI x (constant b) = b := by cases b <;> rfl
def plug (p : V) (b : Bool) (i : I) : I := if i.val = p.val then constant b else i
theorem plugRead (x : V → Bool) (p : V) (b : Bool) (i : I) :
    readI x (plug p b i) = readI (Function.update x p b) i := by
  by_cases h : i.val = p.val
  · have small : i.val < 24 := h ▸ p.isLt
    have idn : (⟨i.val,small⟩ : V) = p := Fin.ext h
    rw [plug,if_pos h,getConst]
    simp [readI,small,idn]
  · rw [plug,if_neg h]
    unfold readI
    split
    · rename_i sm
      have hne : (⟨i.val,sm⟩ : V) ≠ p := fun e => h (congrArg Fin.val e)
      rw [Function.update_of_ne hne]
    · rfl
def perm (s : V → V) (i : I) : I := if h : i.val < 24 then promote (s ⟨i.val,h⟩) else i
theorem permRead (x : V → Bool) (s : V → V) (i : I) :
    readI x (perm s i) = readI (x ∘ s) i := by
  by_cases h : i.val < 24
  · rw [perm,dif_pos h,fetch]; simp [readI,h]
  · simp [readI,perm,h]
def mapped (s : I → I) (ws : List W) := ws.map (fun e => (s e.1,s e.2))
theorem mappedEval (ws : List W) (s : I → I) (x y : V → Bool)
    (h : ∀ i, readI x (s i) = readI y i) : poly (mapped s ws) x = poly ws y := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change (readI x (s a.1) && readI x (s a.2) || poly (mapped s ws) x) =
      (readI y a.1 && readI y a.2 || poly ws y)
    rw [h,h,ih]
def fromEdges (es : List (V × V)) : List W := es.map fun e => (promote e.1,promote e.2)
theorem fromEval (es : List (V × V)) (x : V → Bool) :
    poly (fromEdges es) x = es.any (fun e => x e.1 && x e.2) := by
  induction es with
  | nil => rfl
  | cons a ws ih =>
    change (readI x (promote a.1) && readI x (promote a.2) || poly (fromEdges ws) x) = _
    rw [fetch,fetch,ih]; rfl
end WordAtlas9829
namespace PEqualNP.MetaComplexity.Helpers
theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp


end PEqualNP.MetaComplexity.Helpers
namespace PEqualNP.MetaComplexity.Helpers.PermInputs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity


def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m


def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩


def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩


def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]


def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]


theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this


end PEqualNP.MetaComplexity.Helpers.PermInputs
namespace PEqualNP.Outside.FormReplay9829
abbrev V := Fin 24
abbrev X := V → Bool
abbrev F := Finset (Finset V)
def holds (f : F) (x : X) : Prop :=
  ∃ a ∈ f, ∀ i ∈ a, x i = true
instance (f : F) (x : X) : Decidable (holds f x) := by unfold holds; infer_instance
def ev (f : F) (x : X) := decide (holds f x)

def pin (f : F) (p : V) (b : Bool) : F :=
  (f.filter (fun a => b = true ∨ p ∉ a)).image (fun a => a.erase p)

theorem pinEval (f : F) (p : V) (b : Bool) (x : X) :
    ev (pin f p b) x = ev f (Function.update x p b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [ev, decide_eq_true_eq]
  constructor
  · rintro ⟨a,ha,vals⟩
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨mem,active⟩ := Finset.mem_filter.mp hs
    refine ⟨s,mem,?_⟩
    intro i hi
    by_cases e : i=p
    · subst i
      simpa using active.resolve_right (fun h => h hi)
    · simpa [Function.update_of_ne e] using vals i (Finset.mem_erase.mpr ⟨e,hi⟩)
  · rintro ⟨s,hs,vals⟩
    refine ⟨s.erase p,Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr ⟨hs,?_⟩,rfl⟩,?_⟩
    · by_cases h : p∈s
      · exact Or.inl (by simpa using vals p h)
      · exact Or.inr h
    · intro i hi
      obtain ⟨ne,isin⟩ := Finset.mem_erase.mp hi
      simpa [Function.update_of_ne ne] using vals i isin

def raw (f : F) := f.biUnion id
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers.PermInputs
def Bound (f : F) (n : Nat) := ∀ k, HasCircuitSize 24 (ev f) k → n ≤ k
def atom (v : Nat) (i : V) := v.testBit i.val
def flipWitness (f : F) (p : V) (v : Nat) := ev f (Function.update (atom v) p (!(atom v p))) != ev f (atom v)
def liveWitness (f : F) (p : V) (b : Bool) (v : Nat) :=
  ev f (Function.update (atom v) p b) != ev f (Function.update (atom 0) p b)
def form (es : List (V × V)) : F :=
  (es.map (fun e => ({e.1,e.2} : Finset V))).toFinset
theorem formEval (es : List (V × V)) (x : X) :
    ev (form es) x = es.any (fun e => x e.1 && x e.2) := by
  apply Bool.eq_iff_iff.mpr
  simp only [ev,decide_eq_true_eq,holds,form,List.mem_toFinset,List.any_eq_true]
  constructor
  · rintro ⟨s,mem,h⟩
    obtain ⟨e,he,eqn⟩ := List.mem_map.mp mem
    subst s
    exact ⟨e,he,by simp [h e.1 (by simp),h e.2 (by simp)]⟩
  · rintro ⟨e,mem,h⟩
    refine ⟨{e.1,e.2},List.mem_map.mpr ⟨e,mem,rfl⟩,?_⟩
    have hv : x e.1 = true ∧ x e.2 = true := by simpa only [Bool.and_eq_true] using h
    intro i hi
    rcases Finset.mem_insert.mp hi with eq|eq
    · simpa [eq] using hv.1
    · simpa [Finset.mem_singleton.mp eq] using hv.2
end PEqualNP.Outside.FormReplay9829
namespace MaskFaces9829
abbrev V := Fin 24
def boardEdges : List (V × V) := [(0,15),(0,21),(0,23),(1,16),(1,22),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(8,23),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21),(11,22),(12,14),(12,20),(12,22),(12,23)]
end MaskFaces9829
namespace PEqualNP.Outside.FormReplay9829
open MaskFaces9829
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers.PermInputs
def masked (m : Nat) := form (boardEdges.filter (fun e => m.testBit e.1.val && m.testBit e.2.val))
def pins : F → List V → F
  | f, [] => f
  | f, p :: ps => pins (pin f p false) ps
def checks : F → List V → Nat → Bool
  | _, [], _ => true
  | f, p :: ps, z => (flipWitness f p 0 && liveWitness f p false z) && checks (pin f p false) ps z
open WordAtlas9829 in
def ws (m : Nat) : List W := fromEdges (MaskFaces9829.boardEdges.filter
  (fun e => m.testBit e.1.val && m.testBit e.2.val))
open WordAtlas9829 in
def Enc (f : F) (s : List W) : Prop := ∀ x, ev f x = poly s x
open WordAtlas9829 in
theorem em (m : Nat) : Enc (masked m) (ws m) := by
  intro x; unfold masked ws; rw [formEval,fromEval]
open WordAtlas9829 in
theorem ep {f : F} {s : List W} (h : Enc f s) (p : V) (b : Bool) :
    Enc (pin f p b) (mapped (plug p b) s) := by
  intro x
  rw [pinEval,h]
  exact (mappedEval s (plug p b) x _ (plugRead x p b)).symm
open WordAtlas9829 in
def wordPins : List W → List V → List W
  | s, [] => s
  | s, p :: ps => wordPins (mapped (plug p false) s) ps
open WordAtlas9829 in
theorem eps {f : F} {s : List W} (h : Enc f s) (ps : List V) : Enc (pins f ps) (wordPins s ps) := by
  induction ps generalizing f s with
  | nil => exact h
  | cons p ps ih => exact ih (ep h p false)
open WordAtlas9829 in
theorem wordRel {f g : F} {s t : List W} {n : Nat} (hf : Enc f s) (hg : Enc g t)
    (σ : V → V) (hp : packed (mapped (perm σ) s) = packed t) (hb : Bound g n) : Bound f n := by
  intro k h
  have c := relabel_size σ (ev f) k h
  have eqn : (fun x => ev f (x ∘ σ)) = ev g := by
    funext x
    rw [hf,hg,← mappedEval s (perm σ) x (x ∘ σ) (permRead x σ)]
    exact equalPoly hp x
  rw [eqn] at c
  exact hb k c
open WordAtlas9829 in
theorem wl (m d : Nat) (p : V) (σ : V → V) {n : Nat}
    (hb : Bound (masked d) n) (ok : packed (mapped (perm σ) (mapped (plug p false) (ws m))) = packed (ws d)) :
    Bound (pin (masked m) p false) n := wordRel (ep (em m) p false) (em d) σ ok hb
open WordAtlas9829 in
def wflip (s : List W) (p : V) (v : Nat) :=
  poly s (Function.update (atom v) p (!(atom v p))) != poly s (atom v)
open WordAtlas9829 in
def wlive (s : List W) (p : V) (b : Bool) (w : Nat) :=
  poly s (Function.update (atom w) p b) != poly s (Function.update (atom 0) p b)
open WordAtlas9829 in
theorem flips {f : F} {s : List W} (h : Enc f s) (p : V) (v : Nat) :
    flipWitness f p v = wflip s p v := by unfold flipWitness wflip; rw [h,h]
open WordAtlas9829 in
theorem lives {f : F} {s : List W} (h : Enc f s) (p : V) (b : Bool) (w : Nat) :
    liveWitness f p b w = wlive s p b w := by unfold liveWitness wlive; rw [h,h]
open WordAtlas9829 in
def wcheck : List W → List V → Nat → Bool
  | _, [], _ => true
  | s, p :: ps,z => (wflip s p 0 && wlive s p false z) && wcheck (mapped (plug p false) s) ps z
open WordAtlas9829 in
theorem checksW {f : F} {s : List W} (h : Enc f s) (ps : List V) (z : Nat) :
    checks f ps z = wcheck s ps z := by
  induction ps generalizing f s with
  | nil => rfl
  | cons p ps ih =>
    rw [checks,wcheck,flips h,lives h,ih (ep h p false)]
def map5 (table : Nat) (p : V) : V := Fin.ofNat 24 ((table >>> (5*p.val)) % 32)
theorem absent {m : Nat} {p : V} (bit : m.testBit p.val = false) : p ∉ raw (masked m) := by
  intro mem
  obtain ⟨s,hs,hp⟩ := Finset.mem_biUnion.mp mem
  change s ∈ ((MaskFaces9829.boardEdges.filter _).map (fun e => ({e.1,e.2} : Finset V))).toFinset at hs
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
  have both := Bool.and_eq_true_iff.mp (List.mem_filter.mp he).2
  rcases Finset.mem_insert.mp hp with h|h
  · rw [h,both.1] at bit; contradiction
  · rw [Finset.mem_singleton.mp h,both.2] at bit; contradiction
theorem wf (m : Nat) (p : V) (v : Nat) (h : wflip (ws m) p v = true) :
    flipWitness (masked m) p v = true := (flips (em m) p v).trans h
theorem wv (m : Nat) (p : V) (b : Bool) (z : Nat) (h : wlive (ws m) p b z = true) :
    liveWitness (masked m) p b z = true := (lives (em m) p b z).trans h

open WordAtlas9829
example : packed (mapped (perm (map5 22207970306204046402337566097408)) (wordPins (mapped (plug 13 true) (ws 2089940)) [2])) = packed (ws 1040760) := by decide +kernel
end PEqualNP.Outside.FormReplay9829
namespace PriceArcs9829
open PEqualNP.Outside.FormReplay9829 WordAtlas9829
def baseMask (w : Nat) := w % 16777216
def childMask (w : Nat) := (w >>> 24) % 16777216
def coordinate (w : Nat) : Fin 24 := Fin.ofNat 24 ((w >>> 48) % 32)
def mode (w : Nat) := (w >>> 53) % 4
def relation (w : Nat) := map5 (w >>> 55)
def neighbors (m : Nat) (p : Fin 24) : List (Fin 24) :=
  MaskFaces9829.boardEdges.filterMap fun e =>
    if m.testBit e.1.val && m.testBit e.2.val then
      if e.1 = p then some e.2 else if e.2 = p then some e.1 else none
    else none
def picked (w : Nat) : List W :=
  let m := baseMask w
  let p := coordinate w
  match mode w with
  | 0 => ws m
  | 1 => mapped (plug p false) (ws m)
  | _ => wordPins (mapped (plug p true) (ws m)) (neighbors m p)
def physical (w : Nat) : F :=
  let m := baseMask w
  let p := coordinate w
  match mode w with
  | 0 => masked m
  | 1 => pin (masked m) p false
  | _ => pins (pin (masked m) p true) (neighbors m p)
theorem represents (w : Nat) : Enc (physical w) (picked w) := by
  unfold physical picked
  split
  · exact em _
  · exact ep (em _) _ false
  · exact eps (ep (em _) _ true) _
def audit (w : Nat) := packed (mapped (perm (relation w)) (picked w)) == packed (ws (childMask w))
theorem transfer {w : Nat} (ok : audit w = true) {k : Nat} (h : Bound (masked (childMask w)) k) :
    Bound (physical w) k :=
  wordRel (represents w) (em _) (relation w) (by simpa [audit] using ok) h

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
private def p0 : List Nat := [0x1ae000000000010c0002200600c00601c,0x1cd000000000200c0002200600c00602c,0x106200000000007340002000601c00e019,0x380d00000000030144002e00602c00e02c,0x1ae000000000010c0004000600c00e019,0x380d00000000030004004e00600c00e02c,0xc82000000000d7000002300601c00e038,0x1043000000000e0340002400601c00e038,0x106200000000007340002500601c00e038,0x39a000000000041880002d00601c00e038,0x380d00000000032080002e00601c00e038,0x1ae000000000410c0002f00601c00e038,0x35cf00000000001900002000e01900e01d,0x3dae000000004028c0002000e02c00e059,0x3dcd000000000020c0002000e01900e099,0x835cf00000000051800002301e02801e038]
private theorem a0 : p0.all audit = true := by decide +kernel
def deck : List Nat := p0
theorem allTransfers (w : Nat) (member : w ∈ deck) (k : Nat) : Bound (masked (childMask w)) k → Bound (physical w) k := transfer (List.all_eq_true.mp a0 w member)
end PriceArcs9829
