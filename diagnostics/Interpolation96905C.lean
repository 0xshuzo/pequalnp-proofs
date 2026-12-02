import PEqualNP.Defs
namespace Interpolation96905
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
deriving instance DecidableEq for GateOp
def W (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
def signal (s : List Bool) (k : Nat) := s.getD k false
def atGate (g : Gate) (s : List Bool) := g.op.eval (g.inputs.map (signal s))
def Rel (s t : List Bool) := ∀ i,signal s i=true → signal t i=true
def Mono (g : Gate) := (g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2
theorem snoc_signal (s : List Bool) (v : Bool) (i : Nat) :
    signal (s++[v]) i = if i=s.length then v else signal s i := by
  unfold signal
  rcases lt_trichotomy i s.length with h|h|h
  · rw [ite_eq_right (by omega)]
    simp [List.getD_eq_getElem?_getD,List.getElem?_append_left h]
  · subst i
    simp [List.getD_eq_getElem?_getD]
  · rw [ite_eq_right (by omega)]
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]

theorem snoc {s t : List Bool} {x y : Bool} (len : s.length=t.length) (h : Rel s t)
    (v : x=true → y=true) : Rel (s++[x]) (t++[y]) := by
  intro i
  rw [snoc_signal,snoc_signal,←len]
  split <;> first | exact v | exact h i
lemma step {g : Gate} {s t : List Bool} (h : Rel s t) (mono : Mono g) :
    atGate g s=true → atGate g t=true := by
  rcases mono.1 with o|o
  · simp only [atGate,o,GateOp.eval,List.all_eq_true,List.mem_map,id_eq]
    intro all v hv
    obtain ⟨k,hk,rfl⟩ := hv
    exact h k (all _ ⟨k,hk,rfl⟩)
  · simp only [atGate,o,GateOp.eval,List.any_eq_true,List.mem_map,id_eq]
    rintro ⟨v,⟨k,hk,rfl⟩,on⟩
    exact ⟨_,⟨k,hk,rfl⟩,h k on⟩
theorem flow (gs : List Gate) (s t : List Bool) (good : ∀ g∈gs,Mono g)
    (len : s.length=t.length) (h : Rel s t) : Rel (W gs s) (W gs t) := by
  induction gs generalizing s t with
  | nil => exact h
  | cons g gs ih =>
    change Rel (W gs (s++[atGate g s])) (W gs (t++[atGate g t]))
    exact ih _ _ (fun g hg => good g (by simp [hg])) (by simp [len]) (snoc len h (step h (good g (by simp))))
lemma splitEval (pre post : List Gate) (q : Gate) (out : Nat) (x : List Bool) :
    (Circuit.mk (pre++q::post) out).eval x=signal (W post (W pre x++[atGate q (W pre x)])) out := by
  change signal (W (pre++q::post) x) out=_
  simp only [W,List.foldl_append,List.foldl_cons]
  rfl
def Condition {n : Nat} (f : (Fin n→Bool)→Bool) (pre : List Gate) (q h : Gate) :=
  ∀ x : Fin n→Bool, let w := W pre (List.ofFn x)
    (f x=true → atGate q w=true → atGate h w=true) ∧ (f x=false → atGate h w=true → atGate q w=true)
theorem replace {n : Nat} (f : (Fin n→Bool)→Bool) (pre post : List Gate) (q h : Gate) (out : Nat)
    (src : ∀ x : Fin n→Bool,(Circuit.mk (pre++q::post) out).eval (List.ofFn x)=f x)
    (before : ∀ g∈pre,Mono g) (after : ∀ g∈post,Mono g) (mh : Mono h)
    (inter : Condition f pre q h) :
    let D := Circuit.mk (pre++h::post) out
    Monotone2 D ∧ D.size=(Circuit.mk (pre++q::post) out).size ∧
       ∀ x : Fin n→Bool,D.eval (List.ofFn x)=f x := by
  refine ⟨?_,?_,?_⟩
  · intro g hg
    have mem : g∈pre++h::post := hg
    have mono : Mono g := by
      rcases List.mem_append.mp mem with left|right
      · exact before g left
      rcases List.mem_cons.mp right with rfl|later
      · exact mh
      · exact after g later
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using (show (g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2 from mono)
  · simp [Circuit.size]
  · intro x
    rw [splitEval]
    have orig:=src x
    rw [splitEval] at orig
    let w:=W pre (List.ofFn x)
    have refl : Rel w w := fun _ h => h
    cases truth : f x with
    | true =>
      have rel := snoc (s:=w) (t:=w) rfl refl ((inter x).1 truth)
      have next := flow post _ _ after (by simp) rel
      exact next out (orig.trans truth)
    | false =>
      have rel := snoc (s:=w) (t:=w) rfl refl ((inter x).2 truth)
      have next := flow post _ _ after (by simp) rel
      apply Bool.eq_false_iff.mpr
      intro yes
      have actual:=next out yes
      rw [orig,truth] at actual
      contradiction

def address (x : Fin 6 → Bool) := ∑ i : Fin 6, if x i then 2^(i:Nat) else 0
def target (x : Fin 6 → Bool) := Nat.testBit (4276808928 * 2^32 + 4008241280) (address x)
abbrev Control := Nat × Gate
def certifies (e : Control) : Prop := Mono e.2 ∧ (∀ j∈e.2.inputs,j<6) ∧ ∀ x : Fin 6→Bool,
  (target x=true → Nat.testBit e.1 (address x)=false → atGate e.2 (List.ofFn x)=true) ∧
  (target x=false → atGate e.2 (List.ofFn x)=true → Nat.testBit e.1 (address x)=false)
def controls0 : List Control := [(0xeeeeeeeeeeeeeeee,⟨.and,[2,3]⟩),(0xa0a0a0a0a0a0a0a0,⟨.or,[1,4]⟩),(0xfafafafafafafafa,⟨.and,[1,3]⟩),(0xffaaffaaffaaffaa,⟨.and,[1,2]⟩)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem controls0Check (e : Control) (h : e∈controls0) : certifies e := by
  simp only [controls0,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> unfold certifies Mono <;> decide +kernel
def controls4 : List Control := [(0xaaaa0000aaaa0000,⟨.or,[1,2]⟩),(0xc0c0c0c0c0c0c0c0,⟨.or,[0,3]⟩),(0xfcfcfcfcfcfcfcfc,⟨.and,[0,4]⟩),(0xcc00cc00cc00cc00,⟨.or,[0,2]⟩)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem controls4Check (e : Control) (h : e∈controls4) : certifies e := by
  simp only [controls4,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> unfold certifies Mono <;> decide +kernel
def controls8 : List Control := [(0xffffccccffffcccc,⟨.and,[0,2]⟩),(0xf000f000f000f000,⟨.or,[0,1]⟩),(0xfff0fff0fff0fff0,⟨.and,[0,4]⟩),(0xf0f00000f0f00000,⟨.or,[0,1]⟩)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem controls8Check (e : Control) (h : e∈controls8) : certifies e := by
  simp only [controls8,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> unfold certifies Mono <;> decide +kernel
def controls12 : List Control := [(0xfffff0f0fffff0f0,⟨.and,[1,3]⟩),(0xf0f0f0f000000000,⟨.or,[0,1]⟩),(0xff000000ff000000,⟨.or,[0,1]⟩),(0x8080808080808080,⟨.and,[]⟩)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem controls12Check (e : Control) (h : e∈controls12) : certifies e := by
  simp only [controls12,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> unfold certifies Mono <;> decide +kernel
def controls16 : List Control := [(0xe0e0e0e0e0e0e0e0,⟨.or,[3,4]⟩),(0xe8e8e8e8e8e8e8e8,⟨.or,[3,4]⟩),(0xfefefefefefefefe,⟨.or,[]⟩),(0x8800880088008800,⟨.and,[]⟩)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem controls16Check (e : Control) (h : e∈controls16) : certifies e := by
  simp only [controls16,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> unfold certifies Mono <;> decide +kernel
def controls20 : List Control := [(0xcc88cc88cc88cc88,⟨.or,[2,4]⟩),(0xee00ee00ee00ee00,⟨.or,[2,4]⟩),(0xee88ee88ee88ee88,⟨.or,[2,4]⟩),(0xffeeffeeffeeffee,⟨.or,[]⟩)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem controls20Check (e : Control) (h : e∈controls20) : certifies e := by
  simp only [controls20,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> unfold certifies Mono <;> decide +kernel
def controls24 : List Control := [(0x8888000088880000,⟨.and,[]⟩),(0xaaaa8888aaaa8888,⟨.or,[2,3]⟩),(0xeeee0000eeee0000,⟨.or,[2,3]⟩),(0xeeee8888eeee8888,⟨.or,[2,3]⟩)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem controls24Check (e : Control) (h : e∈controls24) : certifies e := by
  simp only [controls24,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> unfold certifies Mono <;> decide +kernel
def controls28 : List Control := [(0xffffeeeeffffeeee,⟨.or,[]⟩),(0xffffffffeeeeeeee,⟨.or,[]⟩),(0xa000a000a000a000,⟨.and,[]⟩),(0xaaa0aaa0aaa0aaa0,⟨.or,[1,4]⟩)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem controls28Check (e : Control) (h : e∈controls28) : certifies e := by
  simp only [controls28,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> unfold certifies Mono <;> decide +kernel
def controls32 : List Control := [(0xfffafffafffafffa,⟨.or,[]⟩),(0xa0a00000a0a00000,⟨.and,[]⟩),(0xaaaaa0a0aaaaa0a0,⟨.or,[1,3]⟩),(0xfafaa0a0fafaa0a0,⟨.and,[1]⟩)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem controls32Check (e : Control) (h : e∈controls32) : certifies e := by
  simp only [controls32,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> unfold certifies Mono <;> decide +kernel
def controls36 : List Control := [(0xfafaf0f0fafaf0f0,⟨.and,[1,3]⟩),(0xfffffafafffffafa,⟨.and,[1,3]⟩),(0xa0a0a0a000000000,⟨.and,[]⟩),(0xfffffffffafafafa,⟨.and,[1,3]⟩)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem controls36Check (e : Control) (h : e∈controls36) : certifies e := by
  simp only [controls36,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> unfold certifies Mono <;> decide +kernel
def controls40 : List Control := [(0xaa000000aa000000,⟨.and,[]⟩),(0xaaaaaa00aaaaaa00,⟨.or,[1,2]⟩),(0xffffffaaffffffaa,⟨.and,[1,2]⟩),(0xffffffffffaaffaa,⟨.and,[1,2]⟩)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem controls40Check (e : Control) (h : e∈controls40) : certifies e := by
  simp only [controls40,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> unfold certifies Mono <;> decide +kernel
def controls44 : List Control := [(0xaaaa000000000000,⟨.and,[]⟩),(0xffffffffffffaaaa,⟨.and,[1,2]⟩),(0xc000c000c000c000,⟨.and,[]⟩),(0xccc0ccc0ccc0ccc0,⟨.or,[0,4]⟩)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem controls44Check (e : Control) (h : e∈controls44) : certifies e := by
  simp only [controls44,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> unfold certifies Mono <;> decide +kernel
def controls48 : List Control := [(0xfcc0fcc0fcc0fcc0,⟨.and,[0]⟩),(0xfcf0fcf0fcf0fcf0,⟨.and,[0,4]⟩),(0xfffcfffcfffcfffc,⟨.and,[0,4]⟩),(0xc0c00000c0c00000,⟨.and,[]⟩)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem controls48Check (e : Control) (h : e∈controls48) : certifies e := by
  simp only [controls48,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> unfold certifies Mono <;> decide +kernel
def controls52 : List Control := [(0xccccc0c0ccccc0c0,⟨.or,[0,3]⟩),(0xfffffcfcfffffcfc,⟨.or,[]⟩),(0xc0c0c0c000000000,⟨.and,[]⟩),(0xfffffffffcfcfcfc,⟨.and,[0,4]⟩)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem controls52Check (e : Control) (h : e∈controls52) : certifies e := by
  simp only [controls52,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> unfold certifies Mono <;> decide +kernel
def controls56 : List Control := [(0xcc000000cc000000,⟨.and,[]⟩),(0xcccccc00cccccc00,⟨.or,[0,2]⟩),(0xffffffccffffffcc,⟨.and,[0,2]⟩),(0xcc00cc0000000000,⟨.and,[]⟩)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem controls56Check (e : Control) (h : e∈controls56) : certifies e := by
  simp only [controls56,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> unfold certifies Mono <;> decide +kernel
def controls60 : List Control := [(0xffffffffffccffcc,⟨.and,[0,2]⟩),(0xffffffffffffcccc,⟨.and,[0,2]⟩),(0xf0000000f0000000,⟨.or,[0,1]⟩),(0xf0f0f000f0f0f000,⟨.or,[0,1]⟩)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem controls60Check (e : Control) (h : e∈controls60) : certifies e := by
  simp only [controls60,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> unfold certifies Mono <;> decide +kernel
def controls64 : List Control := [(0xff00f000ff00f000,⟨.or,[0,1]⟩),(0xfff00000fff00000,⟨.or,[0,1]⟩),(0xfff0f000fff0f000,⟨.or,[0,1]⟩),(0xfffffff0fffffff0,⟨.or,[]⟩)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem controls64Check (e : Control) (h : e∈controls64) : certifies e := by
  simp only [controls64,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> unfold certifies Mono <;> decide +kernel
def controls68 : List Control := [(0xf000f00000000000,⟨.or,[0,1]⟩),(0xf0f0f0f0f000f000,⟨.or,[0,1]⟩),(0xfffffffffff0fff0,⟨.and,[0,4]⟩),(0xf0f0000000000000,⟨.or,[0,1]⟩)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem controls68Check (e : Control) (h : e∈controls68) : certifies e := by
  simp only [controls68,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> unfold certifies Mono <;> decide +kernel
def controls72 : List Control := [(0xf0f0f0f0f0f00000,⟨.or,[0,1]⟩),(0xfffffffffffff0f0,⟨.and,[1,3]⟩),(0xff00000000000000,⟨.or,[0,1]⟩),(0xffffffffffffff00,⟨.and,[0,2]⟩)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem controls72Check (e : Control) (h : e∈controls72) : certifies e := by
  simp only [controls72,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> unfold certifies Mono <;> decide +kernel
private theorem joinGood {s t : List Control}
    (hs : ∀ e∈s,certifies e) (ht : ∀ e∈t,certifies e) : ∀ e∈s++t,certifies e := by
  intro e h
  rcases List.mem_append.mp h with h | h
  · exact hs e h
  · exact ht e h
def controls : List Control := (controls0 ++ (controls4 ++ (controls8 ++ (controls12 ++ (controls16 ++ (controls20 ++ (controls24 ++ (controls28 ++ (controls32 ++ (controls36 ++ (controls40 ++ (controls44 ++ (controls48 ++ (controls52 ++ (controls56 ++ (controls60 ++ (controls64 ++ (controls68 ++ controls72))))))))))))))))))
theorem controlsChecked : ∀ e∈controls,certifies e := (joinGood controls0Check (joinGood controls4Check (joinGood controls8Check (joinGood controls12Check (joinGood controls16Check (joinGood controls20Check (joinGood controls24Check (joinGood controls28Check (joinGood controls32Check (joinGood controls36Check (joinGood controls40Check (joinGood controls44Check (joinGood controls48Check (joinGood controls52Check (joinGood controls56Check (joinGood controls60Check (joinGood controls64Check (joinGood controls68Check controls72Check))))))))))))))))))
lemma initialSignal (gs : List Gate) (w : List Bool) (i : Nat) (h : i<w.length) :
    signal (W gs w) i=signal w i := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change signal (W gs (w++[atGate g w])) i=signal w i
    rw [ih _ (by simp; omega),snoc_signal,if_neg (by omega)]
lemma rawEval (g : Gate) (pre : List Gate) (x : Fin 6→Bool) (raw : ∀j∈g.inputs,j<6) :
    atGate g (W pre (List.ofFn x))=atGate g (List.ofFn x) := by
  unfold atGate
  congr 1
  apply List.map_congr_left
  intro i hi
  exact initialSignal pre _ i (by simpa using raw i hi)
theorem replaceListed (e : Control) (mem : e∈controls) (pre post : List Gate) (idx out : Nat)
    (wire : ∀ x : Fin 6→Bool, signal (W pre (List.ofFn x)) idx=Nat.testBit e.1 (address x))
    (before : ∀ g∈pre,Mono g) (after : ∀ g∈post,Mono g)
    (src : ∀ x : Fin 6→Bool,(Circuit.mk (pre++⟨.not,[idx]⟩::post) out).eval (List.ofFn x)=target x) :
    let D:=Circuit.mk (pre++e.2::post) out
    Monotone2 D ∧ D.size=(Circuit.mk (pre++⟨.not,[idx]⟩::post) out).size ∧
      ∀ x : Fin 6→Bool,D.eval (List.ofFn x)=target x := by
  obtain ⟨mono,raw,check⟩:=controlsChecked e mem
  apply replace target pre post ⟨.not,[idx]⟩ e.2 out src before after mono
  intro x
  have inv : atGate ⟨.not,[idx]⟩ (W pre (List.ofFn x)) = !(Nat.testBit e.1 (address x)) := by
    change Bool.not (signal (W pre (List.ofFn x)) idx) = Bool.not (Nat.testBit e.1 (address x))
    rw [wire]
  dsimp only
  rw [inv,rawEval _ _ _ raw]
  simpa only [Bool.not_eq_true'] using check x
end Interpolation96905
