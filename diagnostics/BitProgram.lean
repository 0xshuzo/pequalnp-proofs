import PEqualNP.Defs

namespace PEqualNP.Outside.SignedPin139240
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
abbrev Wire (R : Type) := R → Bool

def inv {R} (a : Wire R) : Wire R := fun r => !(a r)

def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b

def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b

noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0

noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum

def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)

def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a

def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)

def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs

def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))

theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]

theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]

theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩

theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,if_pos h,if_pos (this.mpr h)]
  · simp only [cost,if_neg h,if_neg (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩

theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)

theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))

theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy

theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]

theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega

def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)

theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]

theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih

theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega


end PEqualNP.Outside.SignedPin139240
namespace PEqualNP.Outside.AigFour139240
abbrev W := BitVec 16
abbrev Ix := BitVec 5
def mux : List W → BitVec 4 → W
  | [],_ => 0
  | a::rest,i => if i=0 then a else mux rest (i-1)
def sel (w : List W) (i : Ix) : W :=
  let a := mux w (i.truncate 4)
  if i.getLsbD 4 then ~~~a else a
def push (w : List W) (a b : Ix) : List W := (sel w a &&& sel w b) :: w
def raw : List W := [0xaaaa,0xcccc,0xf0f0,0xff00,0]
def hit (t : W) (w : List W) : Bool := w.any fun v => v == t || ~~~v == t
def seven (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : Ix) := (push (push (push (push (push (push (push raw a0 b0) a1 b1) a2 b2) a3 b3) a4 b4) a5 b5) a6 b6)
open PEqualNP.Outside.SignedPin139240
abbrev R := Fin 16
def obs (v : W) : Wire R := fun r => v.getLsbD r.val
def tab (f : Wire R) : W :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn
theorem readTab (f : Wire R) (r : R) : (tab f).getLsbD r.val = f r := by
  simp only [tab,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [r.isLt]
theorem tabObs (v : W) : tab (obs v)=v :=
  BitVec.eq_of_getLsbD_eq (fun j hj => readTab _ ⟨j,hj⟩)
theorem tinv (f : Wire R) : tab (inv f) = ~~~(tab f) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [readTab (inv f) ⟨j,hj⟩,BitVec.getLsbD_not,readTab f ⟨j,hj⟩]
  simp [inv,hj]
theorem tand (a b : Wire R) : tab (combine false a b) = tab a &&& tab b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [readTab _ ⟨j,hj⟩,BitVec.getLsbD_and,readTab a ⟨j,hj⟩,readTab b ⟨j,hj⟩]
  rfl
theorem tor (a b : Wire R) : ~~~(tab (combine true a b)) = (~~~(tab a)) &&& (~~~(tab b)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_not,BitVec.getLsbD_and,hj,decide_true,Bool.true_and]
  rw [readTab _ ⟨j,hj⟩,readTab a ⟨j,hj⟩,readTab b ⟨j,hj⟩]
  cases h:a ⟨j,hj⟩ <;> cases h':b ⟨j,hj⟩ <;> simp [combine,h,h']
def Oriented (w : List W) (v : W) := v ∈ w ∨ ~~~v ∈ w
theorem revFull {w : List W} {v : W} (hv : Oriented w v) : Oriented w (~~~v) := by
  simpa [Oriented,or_comm] using hv
def eval : List (Ix × Ix) → List W
  | [] => raw
  | (a,b)::cs => push (eval cs) a b
theorem len (cs : List (Ix × Ix)) : (eval cs).length = 5 + cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => obtain ⟨a,b⟩ := c; simp [eval,push,ih]; omega
theorem zeroIn (cs : List (Ix × Ix)) : (0:W) ∈ eval cs := by
  induction cs with
  | nil => decide
  | cons c cs ih => obtain ⟨a,b⟩ := c; exact List.mem_cons_of_mem _ ih

theorem muxIndex (w : List W) (i : Fin 16) : mux w (BitVec.ofNat 4 i.val) = w.getD i.val 0 := by
  induction w generalizing i with
  | nil => simp [mux]
  | cons a w ih =>
    fin_cases i
    · rfl
    · exact ih 0
    · exact ih 1
    · exact ih 2
    · exact ih 3
    · exact ih 4
    · exact ih 5
    · exact ih 6
    · exact ih 7
    · exact ih 8
    · exact ih 9
    · exact ih 10
    · exact ih 11
    · exact ih 12
    · exact ih 13
    · exact ih 14

theorem selIndex (w : List W) (i : Fin 16) :
    sel w (BitVec.ofNat 5 i.val) = w.getD i.val 0 ∧
    sel w (BitVec.ofNat 5 (16+i.val)) = ~~~(w.getD i.val 0) := by
  fin_cases i
  · exact ⟨muxIndex w 0, congrArg (fun z : W => ~~~z) (muxIndex w 0)⟩
  · exact ⟨muxIndex w 1, congrArg (fun z : W => ~~~z) (muxIndex w 1)⟩
  · exact ⟨muxIndex w 2, congrArg (fun z : W => ~~~z) (muxIndex w 2)⟩
  · exact ⟨muxIndex w 3, congrArg (fun z : W => ~~~z) (muxIndex w 3)⟩
  · exact ⟨muxIndex w 4, congrArg (fun z : W => ~~~z) (muxIndex w 4)⟩
  · exact ⟨muxIndex w 5, congrArg (fun z : W => ~~~z) (muxIndex w 5)⟩
  · exact ⟨muxIndex w 6, congrArg (fun z : W => ~~~z) (muxIndex w 6)⟩
  · exact ⟨muxIndex w 7, congrArg (fun z : W => ~~~z) (muxIndex w 7)⟩
  · exact ⟨muxIndex w 8, congrArg (fun z : W => ~~~z) (muxIndex w 8)⟩
  · exact ⟨muxIndex w 9, congrArg (fun z : W => ~~~z) (muxIndex w 9)⟩
  · exact ⟨muxIndex w 10, congrArg (fun z : W => ~~~z) (muxIndex w 10)⟩
  · exact ⟨muxIndex w 11, congrArg (fun z : W => ~~~z) (muxIndex w 11)⟩
  · exact ⟨muxIndex w 12, congrArg (fun z : W => ~~~z) (muxIndex w 12)⟩
  · exact ⟨muxIndex w 13, congrArg (fun z : W => ~~~z) (muxIndex w 13)⟩
  · exact ⟨muxIndex w 14, congrArg (fun z : W => ~~~z) (muxIndex w 14)⟩
  · exact ⟨muxIndex w 15, congrArg (fun z : W => ~~~z) (muxIndex w 15)⟩
theorem chooseWire {v : W} {w : List W} (h : Oriented w v) (b : w.length ≤ 16) :
    ∃ i : Ix, sel w i = v := by
  rcases h with hv | hv
  · obtain ⟨i,hi⟩ := List.mem_iff_get.mp hv
    let j : Fin 16 := ⟨i.val,lt_of_lt_of_le i.isLt b⟩
    exact ⟨_,(selIndex w j).1.trans (by simpa [j,List.getD_eq_getElem _ _ i.isLt] using hi)⟩
  · obtain ⟨i,hi⟩ := List.mem_iff_get.mp hv
    let j : Fin 16 := ⟨i.val,lt_of_lt_of_le i.isLt b⟩
    refine ⟨_,(selIndex w j).2.trans ?_⟩
    have hi' : w.getD j.val 0 = ~~~v := by simpa [j,List.getD_eq_getElem _ _ i.isLt] using hi
    rw [hi']; simp

theorem fromAvail {bank : List (Wire R)} {cs : List (Ix × Ix)} {a : Wire R}
    (h : Available true bank a) (supply : ∀ v ∈ bank, Oriented (eval cs) (tab v)) :
    Oriented (eval cs) (tab a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨_,hm⟩
  · exact supply _ hm
  · cases b
    · have e : tab (fun _ : R => false) = (0:W) := by decide +kernel
      rw [e]; exact Or.inl (zeroIn cs)
    · have e : ~~~(tab (fun _ : R => true)) = (0:W) := by decide +kernel
      exact Or.inr (e.symm ▸ zeroIn cs)
  · have hh := revFull (supply _ hm)
    rwa [tinv,BitVec.not_not] at hh

def roots : List (Wire R) := raw.map obs
theorem toProgram {p : Nat} {bank : List (Wire R)} (h : Reach true roots p bank) (cap : p ≤ 7) :
    ∃ cs : List (Ix × Ix), cs.length=p ∧ ∀ v ∈ bank, Oriented (eval cs) (tab v) := by
  induction h using Reach.ind with
  | start =>
    refine ⟨[],rfl,?_⟩
    intro v hv
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
    rw [tabObs]
    exact Or.inl hz
  | @two p bank a b d prior ha hb ih =>
    obtain ⟨cs,ln,all⟩ := ih (by omega)
    have lx : (eval cs).length≤16 := by rw [len,ln]; omega
    have x := fromAvail ha all
    have y := fromAvail hb all
    have extend (i j : Ix) (z : W) (hz : Oriented (push (eval cs) i j) z)
        (eq : z=tab (combine d a b)) :
        ∃ cs' : List (Ix × Ix), cs'.length=p+1 ∧
          ∀ v ∈ combine d a b :: bank, Oriented (eval cs') (tab v) := by
      refine ⟨(i,j)::cs,by simp [ln],?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hm
      · exact eq ▸ hz
      · exact (all _ hm).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    cases d
    · obtain ⟨i,hi⟩ := chooseWire x lx
      obtain ⟨j,hj⟩ := chooseWire y lx
      apply extend i j _ _ rfl
      exact Or.inl (by simp [push,tand,hi,hj])
    · obtain ⟨i,hi⟩ := chooseWire (revFull x) lx
      obtain ⟨j,hj⟩ := chooseWire (revFull y) lx
      apply extend i j _ _ rfl
      exact Or.inr (by simp [push,tor,hi,hj])

theorem padMember {cs : List (Ix × Ix)} {v : W} (h : Oriented (eval cs) v) (n : Nat) :
    Oriented (eval (List.replicate n (0,0) ++ cs)) v := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    exact ih.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

def NoSeven := ∀ a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : Ix,
  hit 0x1c20 (seven a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6) = false ∧ hit 0x1e20 (seven a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6) = false

theorem fourNeg (no : NoSeven) (cs : List (Ix × Ix)) (hc : cs.length=7) :
    hit 0x1c20 (eval cs)=false ∧ hit 0x1e20 (eval cs)=false := by
  cases cs with
  | nil => simp at hc
  | cons c cs =>
    obtain ⟨a6,b6⟩ := c
    cases cs with
    | nil => simp at hc
    | cons c cs =>
      obtain ⟨a5,b5⟩ := c
      cases cs with
      | nil => simp at hc
      | cons c cs =>
        obtain ⟨a4,b4⟩ := c
        cases cs with
        | nil => simp at hc
        | cons c cs =>
          obtain ⟨a3,b3⟩ := c
          cases cs with
          | nil => simp at hc
          | cons c cs =>
            obtain ⟨a2,b2⟩ := c
            cases cs with
            | nil => simp at hc
            | cons c cs =>
              obtain ⟨a1,b1⟩ := c
              cases cs with
              | nil => simp at hc
              | cons c cs =>
                obtain ⟨a0,b0⟩ := c
                have he : cs=[] := List.length_eq_zero_iff.mp (by simp at hc; omega)
                subst cs
                exact no a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6

theorem depthEight (no : NoSeven) (t : W) (which : t=0x1c20 ∨ t=0x1e20)
    {n : Nat} {bs : List (Wire R)} (hr : Reach true roots n bs) (hitT : Available true bs (obs t)) : 8 ≤ n := by
  by_contra! few
  obtain ⟨cs,ln,supply⟩ := toProgram hr (by omega)
  have hv := fromAvail hitT supply
  rw [tabObs] at hv
  let padded := List.replicate (7-n) ((0,0) : Ix × Ix) ++ cs
  have hl : padded.length=7 := by simp [padded,ln]; omega
  have invalid := fourNeg no padded hl
  have member := padMember hv (7-n)
  have yes : hit t (eval padded)=true := by
    apply List.any_eq_true.mpr
    rcases member with h | h
    · exact ⟨_,h,by simp⟩
    · exact ⟨_,h,by simp⟩
  rcases which with rfl | rfl
  · exact Bool.noConfusion (invalid.1.symm.trans yes)
  · exact Bool.noConfusion (invalid.2.symm.trans yes)

end PEqualNP.Outside.AigFour139240
