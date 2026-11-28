import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9752.Engine
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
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

end PEqualNP.Outside.L_meta_9752.Engine
namespace PEqualNP.Outside.L_meta_9815.Binary
def targetFn (x : Fin 14 → Bool) : Bool := (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11)
end PEqualNP.Outside.L_meta_9815.Binary

namespace PEqualNP.Outside.L_meta_9815.ForkProjection
open PEqualNP.Outside.L_meta_9752.Engine
abbrev X := Fin 14 → Bool
abbrev goal := PEqualNP.Outside.L_meta_9815.Binary.targetFn
def raw (i : Fin 14) : Wire X := fun x => x i
def ports : List (Wire X) := List.ofFn raw
def pin (i : Fin 14) (x : X) : X := fun j => if j=i then false else x j
def trial (i j t : Fin 14) (c b : Bool) : X :=
  fun v => if v=i then b else if v=j then c else decide (v=t)
def gate (d : Fin 4) (i j : Fin 14) : Wire X := comb d.val (raw i) (raw j)
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem rows : ∀ i j : Fin 14, ∀ d : Fin 4, i≠j →
    ∃ c : Bool, ∃ t : Fin 14,
      goal (trial i j t c false) ≠ goal (trial i j t c true) ∧
      gate d i j (trial i j t c false) = gate d i j (trial i j t c true) := by decide +kernel

theorem runs_agree {R : Type} {u : Bool} {p n : R} {v : Wire R} {k ws}
    (h : Run u v k ws) (ok : ∀ w∈ws, w p=w n) : v p=v n := by
  induction h using Run.ind with
  | stop => exact ok v (by simp)
  | perm perm h ih => exact ih (fun w m => ok w (perm.mem_iff.mp m))
  | @two k a b rest d hd ka kb h ih =>
    apply ih
    have aa := ok a (by simp)
    have bb := ok b (by simp)
    intro w hw
    rcases List.mem_cons.mp hw with rfl | z
    · rcases allowed_four hd with rfl|rfl|⟨_,rfl⟩|⟨_,rfl⟩ <;>
        simp [comb,combine,inv,aa,bb]
    · rcases mem_kept z with rfl|z
      · exact aa
      · rcases mem_kept z with rfl|z
        · exact bb
        · exact ok _ (by simp [z])

theorem operand_live (i j : Fin 14) (d : Fin 4) (ne : i≠j) {k ws}
    (h : Run true goal k ws) (sub : ∀ w∈ws, w∈gate d i j::ports) : raw i∈ws := by
  classical
  by_contra gone
  obtain ⟨c,t,hh,gg⟩ := rows i j d ne
  apply hh
  apply runs_agree h
  intro w hw
  rcases List.mem_cons.mp (sub w hw) with rfl|hr
  · exact gg
  · obtain ⟨v,rfl⟩ := List.mem_ofFn.mp hr
    have vn : v≠i := by rintro rfl;exact gone hw
    simp [raw,trial,vn]

theorem cost_positive {R : Type} {xs : List (Wire R)} {w : Wire R}
    (hm : w∈xs) (hc : Constant w) : 1 ≤ mass xs := by
  classical
  induction xs with
  | nil => simp at hm
  | cons a xs ih =>
    rw [mass_cons]
    rcases List.mem_cons.mp hm with rfl|hi
    · simp [cost,hc]
    · have := ih hi
      omega

theorem projected_gate (i j : Fin 14) (d : Fin 4) (ne : i≠j) :
    Available true ports (restrictRows (pin i) (gate d i j)) := by
  have jr : raw j∈ports := List.mem_ofFn.mpr ⟨j,rfl⟩
  fin_cases d
  · exact Or.inr (Or.inl ⟨false,by funext x;simp [restrictRows,gate,comb,combine,raw,pin]⟩)
  · have eq : restrictRows (pin i) (gate 1 i j) = raw j := by
      funext x
      simp [restrictRows,gate,comb,combine,raw,pin,inv,Ne.symm ne]
    change Available true ports (restrictRows (pin i) (gate 1 i j))
    rw [eq]
    exact Or.inl jr
  · exact Or.inr (Or.inl ⟨false,by funext x;simp [restrictRows,gate,comb,combine,raw,pin]⟩)
  · have eq : restrictRows (pin i) (gate 3 i j) = raw j := by
      funext x
      simp [restrictRows,gate,comb,combine,raw,pin,inv,Ne.symm ne]
    change Available true ports (restrictRows (pin i) (gate 3 i j))
    rw [eq]
    exact Or.inl jr

theorem first_fork {i j : Fin 14} (ne : i≠j) (d : Fin 4) {k L ws}
    (h : Run true goal k ws) (sub : ∀ w ∈ ws, w∈gate d i j::ports)
    (nc : ¬ Constant (restrictRows (pin i) goal))
    (floor : ∀ q bs, Reach true ports q bs → Available true bs (restrictRows (pin i) goal) → L≤q) :
    L+2≤k+1 := by
  have live := operand_live i j d ne h sub
  have supply' : supply true ports (ws.map (restrictRows (pin i))) := by
    intro v hm
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
    rcases List.mem_cons.mp (sub w hw) with rfl|hr
    · exact projected_gate i j d ne
    · obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hr
      by_cases ai : a=i
      · subst a
        exact Or.inr (Or.inl ⟨false,by funext x;simp [restrictRows,raw,pin]⟩)
      · have eq : restrictRows (pin i) (raw a)=raw a := by funext x;simp [restrictRows,raw,pin,ai]
        rw [eq]
        exact Or.inl (List.mem_ofFn.mpr ⟨a,rfl⟩)
  have bound := projected_bound (pin i) h nc (p:=0) Reach.start supply' floor
  have hc : Constant (restrictRows (pin i) (raw i)) := ⟨false,by funext x;simp [restrictRows,raw,pin]⟩
  have mass_pos := cost_positive (List.mem_map_of_mem (f:=restrictRows (pin i)) live) hc
  omega

end PEqualNP.Outside.L_meta_9815.ForkProjection

namespace PEqualNP.Outside.L_meta_9815.Clamp
open PEqualNP.Outside.L_meta_9752.Engine

def Build {R : Type} (roots ws : List (Wire R)) (p : Nat) :=
  ∃ bank, Reach true roots p bank ∧ supply true bank ws

theorem rest_mem {R : Type} {a b w : Wire R} {ka kb : Bool} {rest}
    (m : w∈kept ka a (kept kb b rest)) : w∈a::b::rest := by
  rcases mem_kept m with rfl|m
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept m))

theorem next_build {R S : Type} (f : S → R) {ws : List (Wire R)}
    {base : List (Wire S)} {a b d ka kb p} {rest : List (Wire R)}
    (order : (a::b::rest).Perm ws) (hd : allowed true d)
    (before : Build base (ws.map (restrictRows f)) p) :
    Build base ((comb d a b::kept ka a (kept kb b rest)).map (restrictRows f)) (p+1) := by
  obtain ⟨bank,hr,hs⟩ := before
  have incoming (v : Wire R) (hv : v∈a::b::rest) : Available true bank (restrictRows f v) :=
    hs _ (List.mem_map_of_mem (f:=restrictRows f) (order.mem_iff.mp hv))
  obtain ⟨op,x,y,e,hx,hy,_,_⟩ := comb_prime hd (incoming a (by simp)) (incoming b (by simp))
  refine ⟨_,Reach.two op hr hx hy,?_⟩
  intro v hv
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
  rcases List.mem_cons.mp hw with rfl|zz
  · rw [restrict_comb,e]
    exact Or.inl (List.mem_cons_self ..)
  · exact available_cons _ (incoming w (rest_mem zz))

def Stable {R S : Type} (f : Bool → S → R) (w : Wire R) :=
  ∀ x, w (f false x)=w (f true x)

theorem stable_comb {R S : Type} {f : Bool → S → R} {a b d}
    (hd : allowed true d) (ha : Stable f a) (hb : Stable f b) :
    Stable f (comb d a b) := by
  intro x
  rcases allowed_four hd with rfl|rfl|⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [comb,combine,inv,ha x,hb x]

theorem forced {R S : Type} {f : Bool → S → R} {key a b : Wire R} {d}
    (hd : allowed true d) (key_at : ∀ t x, key (f t x)=t) (uses : a=key ∨ b=key) :
    ∃ t : Bool, Constant (restrictRows (f t) (comb d a b)) := by
  rcases uses with rfl|rfl
  · rcases allowed_four hd with rfl|rfl|⟨_,rfl⟩|⟨_,rfl⟩
    · exact ⟨false,false,by funext x;simp [restrictRows,comb,combine,key_at]⟩
    · exact ⟨true,true,by funext x;simp [restrictRows,comb,combine,key_at]⟩
    · exact ⟨false,false,by funext x;simp [restrictRows,comb,combine,key_at]⟩
    · exact ⟨true,false,by funext x;simp [restrictRows,comb,combine,inv,key_at]⟩
  · rcases allowed_four hd with rfl|rfl|⟨_,rfl⟩|⟨_,rfl⟩
    · exact ⟨false,false,by funext x;simp [restrictRows,comb,combine,key_at]⟩
    · exact ⟨true,true,by funext x;simp [restrictRows,comb,combine,key_at]⟩
    · exact ⟨true,false,by funext x;simp [restrictRows,comb,combine,inv,key_at]⟩
    · exact ⟨false,false,by funext x;simp [restrictRows,comb,combine,key_at]⟩

theorem clamp_bound {R S : Type} (f : Bool → S → R) (key goal : Wire R)
    (roots : Bool → List (Wire S)) (L : Nat)
    (key_at : ∀ t x, key (f t x)=t)
    (sensitive : ¬ Stable f goal)
    (nc : ∀ t, ¬Constant (restrictRows (f t) goal))
    (floor : ∀ t p bs, Reach true (roots t) p bs → Available true bs (restrictRows (f t) goal) → L≤p)
    {k ws p} (run : Run true goal k ws)
    (clean : ∀ w∈ws, w=key ∨ Stable f w)
    (prepared : ∀ t, Build (roots t) (ws.map (restrictRows (f t))) p) : L+2 ≤ k+p := by
  induction k generalizing ws p with
  | zero =>
    have mem : goal ∈ ws := run.mem_iff.mp (by simp)
    rcases clean _ mem with eq|alt
    · exact False.elim (nc false ⟨false,by funext x;simpa [restrictRows,eq] using key_at false x⟩)
    · exact False.elim (sensitive alt)
  | succ k ih =>
    obtain ⟨d,ka,kb,a,b,rest,hd,order,tail⟩ := run
    let out := comb d a b
    let keep := kept ka a (kept kb b rest)
    have left := clean a (order.mem_iff.mp (by simp))
    have right := clean b (order.mem_iff.mp (by simp))
    by_cases trigger : a=key ∨ b=key
    · obtain ⟨t,project⟩ := forced hd key_at trigger
      obtain ⟨bank,exec,sup⟩ := prepared t
      have supply' : supply true bank ((out::keep).map (restrictRows (f t))) := by
        intro v hv
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
        rcases List.mem_cons.mp hw with rfl|h
        · exact Or.inr (Or.inl project)
        · exact sup _ (List.mem_map_of_mem (f:=restrictRows (f t)) (order.mem_iff.mp (rest_mem h)))
      have bound := projected_bound (f t) tail (nc t) exec supply' (floor t)
      have one : cost (restrictRows (f t) out)=1 := by simp [cost,out,project]
      change L + mass ((out::keep).map (restrictRows (f t))) ≤ p+k at bound
      simp only [List.map_cons,mass_cons,one] at bound
      omega
    · have sa : Stable f a := left.resolve_left (fun e => trigger (Or.inl e))
      have sb : Stable f b := right.resolve_left (fun e => trigger (Or.inr e))
      have cleaned : ∀ w∈out::keep, w=key ∨ Stable f w := by
        intro w hw
        rcases List.mem_cons.mp hw with rfl|h
        · exact Or.inr (stable_comb hd sa sb)
        · exact clean w (order.mem_iff.mp (rest_mem h))
      have born (t : Bool) : Build (roots t) ((out::keep).map (restrictRows (f t))) (p+1) :=
        next_build (f t) order hd (prepared t)
      have low := ih tail cleaned born
      omega
end PEqualNP.Outside.L_meta_9815.Clamp
