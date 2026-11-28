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
namespace Moves9815
open PEqualNP.Outside.L_meta_9752.Engine
abbrev V := Fin 14
abbrev X := V → Bool
def raw (i : V) : Wire X := fun x => x i
def ports := List.ofFn raw
def atBit (i : V) (b : Bool) (x : X) : X := Function.update x i b
def atom (v : Nat) : X := fun i => v.testBit i.val
def P (f : Wire X) (n : Nat) := ∀ k bank, Reach true ports k bank → Available true bank f → n ≤ k
abbrev Origin (f : Wire X) := f (fun _ => false)=false
def flip (f : Wire X) (p : V) (z : Nat) : Bool :=
  f (atBit p false (atom z)) != f (atBit p true (atom z))
end Moves9815
namespace PEqualNP.Outside.L_meta_9815.SeedDeck
open PEqualNP.Outside.L_meta_9752.Engine
abbrev X := Fin 14 → Bool
def raw (v : Fin 14) : Wire X := fun x => x v
def roots := List.ofFn raw
def edges : List (Fin 14 × Fin 14) := [(0,8),(0,10),(1,7),(1,9),(1,13),(2,8),(2,13),(3,7),(3,11),(3,12),(4,10),(4,11),(4,13),(5,9),(5,10),(5,12),(6,8),(6,9),(6,11)]
def goal (m : Nat) (x : X) :=
  edges.any (fun e => m.testBit e.1.val && m.testBit e.2.val && x e.1 && x e.2)
def Bound (mask k : Nat) := ∀ p bank, Reach true roots p bank → Available true bank (goal mask) → k≤p

end PEqualNP.Outside.L_meta_9815.SeedDeck
namespace Init9815
open PEqualNP.Outside.L_meta_9752.Engine
open Moves9815
abbrev Goal := PEqualNP.Outside.L_meta_9815.SeedDeck.goal
def e0 (x : X) : Bool := (x 1 && x 7) || (x 1 && x 9) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 5 && x 9) || (x 5 && x 12) || (x 6 && x 9) || (x 6 && x 11) || false
def e1 (x : X) : Bool := (x 1 && x 7) || (x 1 && x 9) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 9) || (x 6 && x 11) || false
def e2 (x : X) : Bool := (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 5 && x 9) || (x 5 && x 12) || (x 6 && x 9) || (x 6 && x 11) || false
def e3 (x : X) : Bool := (x 0 && x 8) || (x 0 && x 10) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || false
def e4 (x : X) : Bool := (x 0 && x 8) || (x 0 && x 10) || (x 2 && x 8) || (x 2 && x 13) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || false
def e5 (x : X) : Bool := (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 5 && x 9) || (x 5 && x 12) || (x 6 && x 9) || (x 6 && x 11) || false
def e6 (x : X) : Bool := (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 5 && x 9) || (x 5 && x 12) || (x 6 && x 9) || (x 6 && x 11) || false
def e7 (x : X) : Bool := (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || false
def e8 (x : X) : Bool := (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 9) || (x 6 && x 11) || false
def e9 (x : X) : Bool := (x 0 && x 8) || (x 0 && x 10) || (x 2 && x 8) || (x 2 && x 13) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || false
def e10 (x : X) : Bool := (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 13) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || false
def e11 (x : X) : Bool := (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || false
def e12 (x : X) : Bool := (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 9) || (x 6 && x 11) || false
def e13 (x : X) : Bool := (x 0 && x 8) || (x 0 && x 10) || (x 2 && x 8) || (x 2 && x 13) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || false
def e14 (x : X) : Bool := (x 0 && x 8) || (x 0 && x 10) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || false
def e15 (x : X) : Bool := (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || false
def e16 (x : X) : Bool := (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 9) || (x 6 && x 11) || false
def e17 (x : X) : Bool := (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 8) || (x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || false
def e18 (x : X) : Bool := (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || false
def e19 (x : X) : Bool := (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || false
def e20 (x : X) : Bool := (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || false
def e21 (x : X) : Bool := (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || false
def e22 (x : X) : Bool := (x 0 && x 8) || (x 0 && x 10) || (x 2 && x 8) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || false
def e23 (x : X) : Bool := (x 0 && x 8) || (x 0 && x 10) || (x 2 && x 8) || (x 2 && x 13) || (x 3) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || false
def e24 (x : X) : Bool := (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 13) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || false
def e25 (x : X) : Bool := (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 13) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || false
def e26 (x : X) : Bool := (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || false
def e27 (x : X) : Bool := (x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 9) || (x 6 && x 11) || false
def e28 (x : X) : Bool := (x 8) || (x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || false
def e29 (x : X) : Bool := (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || false
def e30 (x : X) : Bool := (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || false
def e31 (x : X) : Bool := (x 0) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || false
structure Rules : Prop where
  one : ∀ (f : Wire X) (p : V) (b : Bool) (n z hi lo zt : Nat)
    (orig : Origin f) (hit : f (atom hi)=true) (sens : flip f p z=true)
    (off : f (atBit p b (atom lo))=false) (onv : f (atBit p b (atom zt))=true)
    (minor : P (restrictRows (atBit p b) f) n), P f (n+1)
  two : ∀ (f : Wire X) (p : V) (n z hi lo zt : Nat)
    (orig : Origin f) (hit : f (atom hi)=true) (sens : flip f p z=true)
    (off : ∀ b, f (atBit p b (atom lo))=false) (onv : ∀ b, f (atBit p b (atom zt))=true)
    (minor : ∀ b, P (restrictRows (atBit p b) f) n), P f (n+2)
  s6890 : P (Goal 6890) 12
  s7914 : P (Goal 7914) 13
  s15082 : P (Goal 15082) 13
  s8057 : P (Goal 8057) 15
  s12149 : P (Goal 12149) 15
  s16058 : P (Goal 16058) 15
  s16122 : P (Goal 16122) 17
  s12151 : P (Goal 12151) 17

private theorem p6890 (norm : Rules) : P e0 12 := by
  have e : e0 = Goal 6890 := by
    funext x
    simp [Goal,PEqualNP.Outside.L_meta_9815.SeedDeck.goal,PEqualNP.Outside.L_meta_9815.SeedDeck.edges,e0,List.any, Nat.testBit,Bool.or_assoc]
  rw [e]
  exact norm.s6890
private theorem p7914 (norm : Rules) : P e1 13 := by
  have e : e1 = Goal 7914 := by
    funext x
    simp [Goal,PEqualNP.Outside.L_meta_9815.SeedDeck.goal,PEqualNP.Outside.L_meta_9815.SeedDeck.edges,e1,List.any, Nat.testBit,Bool.or_assoc]
  rw [e]
  exact norm.s7914
private theorem p15082 (norm : Rules) : P e2 13 := by
  have e : e2 = Goal 15082 := by
    funext x
    simp [Goal,PEqualNP.Outside.L_meta_9815.SeedDeck.goal,PEqualNP.Outside.L_meta_9815.SeedDeck.edges,e2,List.any, Nat.testBit,Bool.or_assoc]
  rw [e]
  exact norm.s15082
private theorem p8057 (norm : Rules) : P e3 15 := by
  have e : e3 = Goal 8057 := by
    funext x
    simp [Goal,PEqualNP.Outside.L_meta_9815.SeedDeck.goal,PEqualNP.Outside.L_meta_9815.SeedDeck.edges,e3,List.any, Nat.testBit,Bool.or_assoc]
  rw [e]
  exact norm.s8057
private theorem p12149 (norm : Rules) : P e4 15 := by
  have e : e4 = Goal 12149 := by
    funext x
    simp [Goal,PEqualNP.Outside.L_meta_9815.SeedDeck.goal,PEqualNP.Outside.L_meta_9815.SeedDeck.edges,e4,List.any, Nat.testBit,Bool.or_assoc]
  rw [e]
  exact norm.s12149
private theorem b0 (norm : Rules) : P e6 13 := by
  apply norm.one e6 13 false 12 0 130 0 130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 13 false) e6 = e0 := (by funext x; simp [restrictRows,atBit,e6,e0,Function.update] <;> ac_rfl)
  rw [e]
  exact p6890 norm
private theorem p15086 (norm : Rules) : P e5 15 := by
  apply norm.two e5 2 13 8192 130 0 130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by intro b; cases b <;> decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · have e : restrictRows (atBit 2 false) e5 = e2 := (by funext x; simp [restrictRows,atBit,e5,e2,Function.update] <;> ac_rfl)
    rw [e]
    exact p15082 norm
  · have e : restrictRows (atBit 2 true) e5 = e6 := (by funext x; simp [restrictRows,atBit,e5,e6,Function.update] <;> ac_rfl)
    rw [e]
    exact b0 norm
private theorem p16058 (norm : Rules) : P e7 15 := by
  have e : e7 = Goal 16058 := by
    funext x
    simp [Goal,PEqualNP.Outside.L_meta_9815.SeedDeck.goal,PEqualNP.Outside.L_meta_9815.SeedDeck.edges,e7,List.any, Nat.testBit,Bool.or_assoc]
  rw [e]
  exact norm.s16058
private theorem p16122 (norm : Rules) : P e8 17 := by
  have e : e8 = Goal 16122 := by
    funext x
    simp [Goal,PEqualNP.Outside.L_meta_9815.SeedDeck.goal,PEqualNP.Outside.L_meta_9815.SeedDeck.edges,e8,List.any, Nat.testBit,Bool.or_assoc]
  rw [e]
  exact norm.s16122
private theorem b1 (norm : Rules) : P e9 16 := by
  apply norm.one e9 12 false 15 32 257 0 257 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 12 false) e9 = e4 := (by funext x; simp [restrictRows,atBit,e9,e4,Function.update] <;> ac_rfl)
  rw [e]
  exact p12149 norm
private theorem p16245 (norm : Rules) : P e9 16 := b1 norm
private theorem p12151 (norm : Rules) : P e10 17 := by
  have e : e10 = Goal 12151 := by
    funext x
    simp [Goal,PEqualNP.Outside.L_meta_9815.SeedDeck.goal,PEqualNP.Outside.L_meta_9815.SeedDeck.edges,e10,List.any, Nat.testBit,Bool.or_assoc]
  rw [e]
  exact norm.s12151
private theorem b2 (norm : Rules) : P e2 13 := by
  apply norm.one e2 13 false 12 2 130 0 130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 13 false) e2 = e0 := (by funext x; simp [restrictRows,atBit,e2,e0,Function.update] <;> ac_rfl)
  rw [e]
  exact p6890 norm
private theorem b3 (norm : Rules) : P e12 14 := by
  apply norm.one e12 10 false 13 32 130 0 130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 10 false) e12 = e2 := (by funext x; simp [restrictRows,atBit,e12,e2,Function.update] <;> ac_rfl)
  rw [e]
  exact b2 norm
private theorem b4 (norm : Rules) : P e11 15 := by
  apply norm.one e11 8 false 14 64 130 0 130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 8 false) e11 = e12 := (by funext x; simp [restrictRows,atBit,e11,e12,Function.update] <;> ac_rfl)
  rw [e]
  exact b3 norm
private theorem p16362 (norm : Rules) : P e11 15 := b4 norm
private theorem b5 (norm : Rules) : P e14 16 := by
  apply norm.one e14 13 false 15 16 257 0 257 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 13 false) e14 = e3 := (by funext x; simp [restrictRows,atBit,e14,e3,Function.update] <;> ac_rfl)
  rw [e]
  exact p8057 norm
private theorem b6 (norm : Rules) : P e13 17 := by
  apply norm.one e13 2 false 16 256 257 0 257 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 2 false) e13 = e14 := (by funext x; simp [restrictRows,atBit,e13,e14,Function.update] <;> ac_rfl)
  rw [e]
  exact b5 norm
private theorem p16253 (norm : Rules) : P e13 17 := b6 norm
private theorem b7 (norm : Rules) : P e16 14 := by
  apply norm.one e16 13 false 13 0 130 0 130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 13 false) e16 = e1 := (by funext x; simp [restrictRows,atBit,e16,e1,Function.update] <;> ac_rfl)
  rw [e]
  exact p7914 norm
private theorem b8 (norm : Rules) : P e17 15 := by
  apply norm.one e17 8 false 14 0 130 0 8192 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 8 false) e17 = e16 := (by funext x; simp [restrictRows,atBit,e17,e16,Function.update] <;> ac_rfl)
  rw [e]
  exact b7 norm
private theorem p16366 (norm : Rules) : P e15 17 := by
  apply norm.two e15 2 15 256 130 0 130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by intro b; cases b <;> decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · have e : restrictRows (atBit 2 false) e15 = e11 := (by funext x; simp [restrictRows,atBit,e15,e11,Function.update] <;> ac_rfl)
    rw [e]
    exact p16362 norm
  · have e : restrictRows (atBit 2 true) e15 = e17 := (by funext x; simp [restrictRows,atBit,e15,e17,Function.update] <;> ac_rfl)
    rw [e]
    exact b8 norm
private theorem b9 (norm : Rules) : P e19 16 := by
  apply norm.one e19 2 false 15 8192 130 0 130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 2 false) e19 = e7 := (by funext x; simp [restrictRows,atBit,e19,e7,Function.update] <;> ac_rfl)
  rw [e]
  exact p16058 norm
private theorem b10 (norm : Rules) : P e18 17 := by
  apply norm.one e18 0 false 16 1024 1025 0 130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 0 false) e18 = e19 := (by funext x; simp [restrictRows,atBit,e18,e19,Function.update] <;> ac_rfl)
  rw [e]
  exact b9 norm
private theorem p16063 (norm : Rules) : P e18 17 := b10 norm
private theorem b11 (norm : Rules) : P e21 18 := by
  apply norm.one e21 8 false 17 64 130 0 130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 8 false) e21 = e8 := (by funext x; simp [restrictRows,atBit,e21,e8,Function.update] <;> ac_rfl)
  rw [e]
  exact p16122 norm
private theorem b12 (norm : Rules) : P e20 19 := by
  apply norm.one e20 2 false 18 256 130 0 130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 2 false) e20 = e21 := (by funext x; simp [restrictRows,atBit,e20,e21,Function.update] <;> ac_rfl)
  rw [e]
  exact b11 norm
private theorem p16382 (norm : Rules) : P e20 19 := b12 norm
private theorem b13 (norm : Rules) : P e23 17 := by
  apply norm.one e23 3 false 16 0 257 0 257 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 3 false) e23 = e9 := (by funext x; simp [restrictRows,atBit,e23,e9,Function.update] <;> ac_rfl)
  rw [e]
  exact p16245 norm
private theorem p16381 (norm : Rules) : P e22 19 := by
  apply norm.two e22 7 17 8 257 0 257 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by intro b; cases b <;> decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · have e : restrictRows (atBit 7 false) e22 = e13 := (by funext x; simp [restrictRows,atBit,e22,e13,Function.update] <;> ac_rfl)
    rw [e]
    exact p16253 norm
  · have e : restrictRows (atBit 7 true) e22 = e23 := (by funext x; simp [restrictRows,atBit,e22,e23,Function.update] <;> ac_rfl)
    rw [e]
    exact b13 norm
private theorem b14 (norm : Rules) : P e25 18 := by
  apply norm.one e25 12 false 17 32 257 0 257 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 12 false) e25 = e10 := (by funext x; simp [restrictRows,atBit,e25,e10,Function.update] <;> ac_rfl)
  rw [e]
  exact p12151 norm
private theorem b15 (norm : Rules) : P e24 19 := by
  apply norm.one e24 7 false 18 2 257 0 257 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 7 false) e24 = e25 := (by funext x; simp [restrictRows,atBit,e24,e25,Function.update] <;> ac_rfl)
  rw [e]
  exact b14 norm
private theorem p16375 (norm : Rules) : P e24 19 := b15 norm
private theorem b16 (norm : Rules) : P e27 16 := by
  apply norm.one e27 10 false 15 0 1024 0 130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 10 false) e27 = e5 := (by funext x; simp [restrictRows,atBit,e27,e5,Function.update] <;> ac_rfl)
  rw [e]
  exact p15086 norm
private theorem b17 (norm : Rules) : P e28 17 := by
  apply norm.one e28 8 false 16 0 256 0 1024 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 8 false) e28 = e27 := (by funext x; simp [restrictRows,atBit,e28,e27,Function.update] <;> ac_rfl)
  rw [e]
  exact b16 norm
private theorem p16367 (norm : Rules) : P e26 19 := by
  apply norm.two e26 0 17 256 257 0 130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by intro b; cases b <;> decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · have e : restrictRows (atBit 0 false) e26 = e15 := (by funext x; simp [restrictRows,atBit,e26,e15,Function.update] <;> ac_rfl)
    rw [e]
    exact p16366 norm
  · have e : restrictRows (atBit 0 true) e26 = e28 := (by funext x; simp [restrictRows,atBit,e26,e28,Function.update] <;> ac_rfl)
    rw [e]
    exact b17 norm
private theorem b18 (norm : Rules) : P e30 16 := by
  apply norm.one e30 2 false 15 0 130 0 130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 2 false) e30 = e7 := (by funext x; simp [restrictRows,atBit,e30,e7,Function.update] <;> ac_rfl)
  rw [e]
  exact p16058 norm
private theorem b19 (norm : Rules) : P e31 17 := by
  apply norm.one e31 0 false 16 0 1 0 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 0 false) e31 = e30 := (by funext x; simp [restrictRows,atBit,e31,e30,Function.update] <;> ac_rfl)
  rw [e]
  exact b18 norm
private theorem p16319 (norm : Rules) : P e29 19 := by
  apply norm.two e29 8 17 1 257 0 1025 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by intro b; cases b <;> decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · have e : restrictRows (atBit 8 false) e29 = e18 := (by funext x; simp [restrictRows,atBit,e29,e18,Function.update] <;> ac_rfl)
    rw [e]
    exact p16063 norm
  · have e : restrictRows (atBit 8 true) e29 = e31 := (by funext x; simp [restrictRows,atBit,e29,e31,Function.update] <;> ac_rfl)
    rw [e]
    exact b19 norm
theorem rep0 (norm : Rules) : P e20 19 := p16382 norm
theorem rep1 (norm : Rules) : P e22 19 := p16381 norm
theorem rep3 (norm : Rules) : P e24 19 := p16375 norm
theorem rep4 (norm : Rules) : P e26 19 := p16367 norm
theorem rep6 (norm : Rules) : P e29 19 := p16319 norm
end Init9815
