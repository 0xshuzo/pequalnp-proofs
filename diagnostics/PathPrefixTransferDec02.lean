import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9752.Engine
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b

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

theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]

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

end PEqualNP.Outside.L_meta_9752.Engine
namespace PEqualNP.Outside.HeawoodPathGeometry
def full (x : Nat → Bool) : Bool := (x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11)
def symmetry (k i : Nat) : Nat := (((#[#[0,1,2,3,4,5,6,7,8,9,10,11,12,13],#[0,1,5,3,6,2,4,7,10,13,8,11,12,9],#[0,2,1,6,4,5,3,8,7,12,10,11,9,13],#[0,2,3,6,5,4,1,8,7,13,10,9,11,12],#[0,2,4,6,1,3,5,8,10,12,7,9,11,13],#[0,2,5,6,3,1,4,8,10,13,7,11,9,12],#[0,3,2,1,5,4,6,7,8,11,10,9,13,12],#[1,0,2,3,6,5,4,7,13,10,9,11,12,8],#[1,0,5,3,4,2,6,7,9,8,13,11,12,10],#[1,2,0,4,6,5,3,13,7,12,9,11,10,8],#[1,2,3,4,5,6,0,13,7,8,9,10,11,12],#[1,2,5,4,3,0,6,13,9,8,7,11,10,12],#[1,2,6,4,0,3,5,13,9,12,7,10,11,8],#[1,3,2,0,5,6,4,7,13,11,9,10,8,12],#[1,3,5,0,2,4,6,7,9,11,13,8,10,12],#[1,5,0,6,4,2,3,9,7,12,13,11,8,10],#[1,5,2,6,3,0,4,9,13,10,7,11,8,12],#[1,5,3,6,2,4,0,9,7,10,13,8,11,12],#[1,5,4,6,0,3,2,9,13,12,7,8,11,10],#[2,0,1,6,3,5,4,8,13,10,12,11,9,7],#[2,0,3,6,1,4,5,8,12,10,13,9,11,7],#[2,0,4,6,5,3,1,8,13,7,12,9,11,10],#[2,0,5,6,4,1,3,8,12,7,13,11,9,10],#[2,1,0,4,3,5,6,13,8,9,12,11,10,7],#[2,1,3,4,0,6,5,13,12,9,8,10,11,7],#[2,1,5,4,6,0,3,13,12,7,8,11,10,9],#[2,1,6,4,5,3,0,13,8,7,12,10,11,9],#[2,3,0,5,1,4,6,12,8,11,13,9,10,7],#[2,3,1,5,0,6,4,12,13,11,8,10,9,7],#[2,3,4,5,6,0,1,12,13,7,8,9,10,11],#[2,3,6,5,4,1,0,12,8,7,13,10,9,11],#[2,4,0,1,5,3,6,13,8,11,12,9,7,10],#[2,4,3,1,6,0,5,13,12,10,8,9,7,11],#[2,4,5,1,0,6,3,13,12,11,8,7,9,10],#[2,4,6,1,3,5,0,13,8,10,12,7,9,11],#[2,5,0,3,4,1,6,12,8,9,13,11,7,10],#[2,5,1,3,6,0,4,12,13,10,8,11,7,9],#[2,5,4,3,0,6,1,12,13,9,8,7,11,10],#[2,5,6,3,1,4,0,12,8,10,13,7,11,9],#[2,6,1,0,5,3,4,8,13,11,12,10,7,9],#[2,6,3,0,4,1,5,8,12,9,13,10,7,11],#[2,6,4,0,3,5,1,8,13,9,12,7,10,11],#[2,6,5,0,1,4,3,8,12,11,13,7,10,9],#[3,0,2,1,6,4,5,7,12,10,11,9,13,8],#[3,1,2,0,4,6,5,7,12,9,11,10,8,13],#[3,2,0,5,6,4,1,12,7,13,11,9,10,8],#[3,2,1,5,4,6,0,12,7,8,11,10,9,13],#[3,2,4,5,1,0,6,12,11,8,7,9,10,13],#[3,2,6,5,0,1,4,12,11,13,7,10,9,8],#[7,8,9,10,11,12,13,0,1,2,3,4,5,6],#[7,8,11,10,9,13,12,0,3,2,1,5,4,6],#[7,8,12,10,13,9,11,0,3,6,1,4,5,2],#[7,8,13,10,12,11,9,0,1,6,3,5,4,2],#[7,9,8,13,11,12,10,1,0,5,3,4,2,6],#[7,9,11,13,8,10,12,1,3,5,0,2,4,6],#[7,11,8,12,9,13,10,3,0,4,1,5,2,6],#[7,11,9,12,8,10,13,3,1,4,0,2,5,6],#[7,11,10,12,13,9,8,3,0,6,1,2,5,4],#[7,11,13,12,10,8,9,3,1,6,0,5,2,4],#[7,13,8,9,12,11,10,1,0,4,3,5,6,2],#[7,13,11,9,10,8,12,1,3,2,0,5,6,4],#[8,7,9,10,13,12,11,0,6,3,2,4,5,1],#[8,7,11,10,12,13,9,0,6,1,2,5,4,3],#[8,9,7,11,13,12,10,6,0,5,2,4,3,1],#[8,9,10,11,12,13,7,6,0,1,2,3,4,5],#[8,9,12,11,10,7,13,6,2,1,0,4,3,5],#[8,9,13,11,7,10,12,6,2,5,0,3,4,1],#[8,10,9,7,12,13,11,0,6,4,2,3,1,5],#[8,10,11,7,13,12,9,0,6,5,2,1,3,4],#[8,11,7,9,12,13,10,6,0,4,2,5,1,3],#[8,11,10,9,13,12,7,6,0,3,2,1,5,4],#[8,11,12,9,7,10,13,6,2,4,0,1,5,3],#[8,11,13,9,10,7,12,6,2,3,0,5,1,4],#[9,7,8,13,10,12,11,1,6,3,5,4,2,0],#[9,7,11,13,12,10,8,1,6,0,5,2,4,3],#[9,8,7,11,10,12,13,6,1,2,5,4,3,0],#[9,8,10,11,7,13,12,6,5,2,1,3,4,0],#[9,8,12,11,13,7,10,6,5,0,1,4,3,2],#[9,8,13,11,12,10,7,6,1,0,5,3,4,2],#[9,11,7,8,12,10,13,6,1,4,5,2,0,3],#[9,11,10,8,13,7,12,6,5,3,1,2,0,4],#[9,11,12,8,7,13,10,6,5,4,1,0,2,3],#[9,11,13,8,10,12,7,6,1,3,5,0,2,4],#[9,13,8,7,12,10,11,1,6,4,5,3,0,2],#[9,13,11,7,10,12,8,1,6,2,5,0,3,4],#[11,7,8,12,10,13,9,3,6,1,4,5,2,0],#[11,7,9,12,13,10,8,3,6,0,4,2,5,1],#[11,7,10,12,8,9,13,3,4,1,6,2,5,0],#[11,7,13,12,9,8,10,3,4,0,6,5,2,1],#[11,8,7,9,10,13,12,6,3,2,4,5,1,0],#[11,8,10,9,7,12,13,6,4,2,3,1,5,0],#[11,8,12,9,13,10,7,6,3,0,4,1,5,2],#[11,8,13,9,12,7,10,6,4,0,3,5,1,2],#[11,9,7,8,13,10,12,6,3,5,4,2,0,1],#[11,9,10,8,12,7,13,6,4,1,3,2,0,5],#[11,9,12,8,10,13,7,6,3,1,4,0,2,5],#[11,9,13,8,7,12,10,6,4,5,3,0,2,1],#[11,12,8,7,13,10,9,3,6,5,4,1,0,2],#[11,12,9,7,10,13,8,3,6,2,4,0,1,5],#[11,12,10,7,9,8,13,3,4,2,6,1,0,5],#[11,12,13,7,8,9,10,3,4,5,6,0,1,2]]) : Array (Array Nat)).getD k #[]).getD i 0
def representative (a b : Nat) : Nat := (((#[#[0,0,2,6,4,5,3,0,2,0,4,3,2,1],#[7,0,19,43,20,22,21,7,8,21,7,20,19,19],#[9,23,0,31,27,35,45,15,9,23,9,27,31,23],#[13,44,39,0,42,40,41,13,14,40,13,41,39,39],#[12,24,28,33,0,48,37,18,12,24,12,33,28,24],#[11,25,36,32,47,0,29,16,11,25,11,29,32,25],#[10,26,46,34,38,30,0,17,10,26,10,34,30,26],#[49,61,49,67,50,51,52,0,49,62,50,68,67,61],#[53,53,63,59,55,57,64,53,0,64,55,70,69,63],#[74,74,86,91,88,77,78,74,78,0,77,91,92,86],#[54,54,56,60,66,65,58,54,56,65,0,71,72,66],#[81,95,98,84,81,100,82,84,82,95,81,0,98,96],#[79,93,79,83,99,80,97,83,79,94,80,97,0,93],#[73,73,75,89,76,87,85,73,75,85,76,90,89,0]]) : Array (Array Nat)).getD a #[]).getD b 0
end PEqualNP.Outside.HeawoodPathGeometry
namespace PEqualNP.Outside.HeawoodPathMenus
def op (d : Nat) (a b : Bool) : Bool := if d = 0 then a && b else if d = 1 then a || b else if d = 2 then a && !b else !a && b
end PEqualNP.Outside.HeawoodPathMenus
namespace PEqualNP.Outside.HeawoodPathPrice
def input (i : Nat) (x : Nat → Bool) := x i
end PEqualNP.Outside.HeawoodPathPrice
namespace PEqualNP.Outside.HeawoodPathExtract
open PEqualNP.CircuitLowerBounds
def ports : List ((Fin 14 → Bool) → Bool) := List.ofFn (fun j x => x j)
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false

end PEqualNP.Outside.HeawoodPathExtract
namespace PEqualNP.Outside.HeawoodPathEntry
open PEqualNP.Outside.L_meta_9752.Engine
open PEqualNP.Outside
abbrev Env := Nat → Bool
structure Pair where
 b : Nat
 d : Nat
 second : Bool
 i : Nat
 j : Nat
 e : Nat
def firstIndex (j : Nat) := ([1,7,9] : List Nat).getD j 0
def firstPair (j d : Nat) : Pair := ⟨firstIndex j,d,false,0,0,0⟩
def first (c : Pair) (x : Env) := HeawoodPathMenus.op c.d (x 0) (x c.b)
theorem comb_value {R : Type} (e : Nat) (a b : Wire R) (x : R) : comb e a b x = HeawoodPathMenus.op e (a x) (b x) := by
  simp only [comb,HeawoodPathMenus.op]; split_ifs <;> rfl


end PEqualNP.Outside.HeawoodPathEntry
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000
namespace PEqualNP.Outside.HeawoodPathTotal
open PEqualNP.Outside.L_meta_9752.Engine
open PEqualNP.Outside
open HeawoodPathEntry (first firstPair firstIndex comb_value)
local notation "H" => HeawoodPathGeometry.full
local notation "sym" => HeawoodPathGeometry.symmetry
local notation "rep" => HeawoodPathGeometry.representative
local notation "Inp" => HeawoodPathPrice.input

def ix (v : Nat) := if v=1 then 0 else if v=7 then 1 else 2
def pairData (a b : Nat) : Bool :=
  let k := rep a b
  let j := ix (sym k b)
  decide (a=b) || (decide (k<101 ∧ j<3 ∧ sym k a=0 ∧ sym k b=firstIndex j) && (List.range 14).all (fun t => decide (sym k t<14)))
theorem checkedPair : (List.range 14).all (fun a => (List.range 14).all (pairData a))=true := by decide +kernel

def concrete (x : Fin 14 → Bool) : Bool := H (fun j => x ⟨j%14,Nat.mod_lt _ (by decide)⟩)
theorem one_false : (List.range 14).all (fun i => !(H (fun j => decide (j=i))))=true := by decide +kernel

theorem lower_free (C : PEqualNP.CircuitLowerBounds.Circuit) (lg : PEqualNP.MetaComplexity.FanInTwo C) (compute : ∀ x, C.eval (List.ofFn x)=concrete x)
    (rootRun : ¬Constant concrete → ∃ k ws, k ≤ C.gates.countP (fun g => !HeawoodPathExtract.isNot g) ∧ Run true concrete k ws ∧ ws.Nodup ∧ ∀ w∈ws,w∈HeawoodPathExtract.ports)
    (allSym : ∀ (k : Fin 101) (x : Nat → Bool), H (fun i => x (sym k.val i))=H x)
    (priceFirst : ∀ (j d : Nat), j<3 → d<4 → ∀ {n ws}, Run true H n ws → first (firstPair j d) ∈ ws → (∀ w∈ws, w=first (firstPair j d) ∨ ∃ i<14,w=Inp i) → 21≤n) :
    22 ≤ C.gates.countP (fun g => !HeawoodPathExtract.isNot g) := by
  have nc : ¬Constant concrete := by
    rintro ⟨b,e⟩
    have z := congrFun e (fun _ => false)
    have t := congrFun e (fun _ => true)
    change false=b at z; change true=b at t
    exact Bool.noConfusion (z.trans t.symm)
  obtain ⟨k,ws,hk,run,nd,bank⟩ := rootRun nc
  have no_source (w) (hm : w∈ws) : w≠concrete := by
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp (bank w hm)
    intro eq
    have singleton : ∀ t : Fin 14, concrete (fun j => decide (j=t))=false := by decide +kernel
    have err := congrFun (hi.trans eq) (fun j => decide (j=i))
    change decide (i=i)=concrete (fun j => decide (j=i)) at err
    rw [singleton] at err
    simp at err
  cases k with
  | zero =>
    have hp : [concrete].Perm ws := run
    exact False.elim (no_source concrete (hp.mem_iff.mp (by simp)) rfl)
  | succ n =>
    obtain ⟨d,ka,kb,a,b,rest,hd,p,rr⟩ := run
    have src (w) (h : w∈a::b::rest) : ∃ i : Fin 14,(fun x : Fin 14 → Bool => x i)=w := List.mem_ofFn.mp (bank w (p.mem_iff.mp h))
    obtain ⟨i,ai⟩ := src a (by simp)
    obtain ⟨j,bj⟩ := src b (by simp)
    have neq : i.val ≠ j.val := by
      intro eq
      have eq' : i=j := Fin.ext eq
      have ab : a=b := by rw [←ai,←bj,eq']
      have hn := List.nodup_cons.mp (p.nodup_iff.mpr nd)
      exact hn.1 (by simp [ab])
    have check := List.all_eq_true.mp (List.all_eq_true.mp checkedPair i.val (List.mem_range.mpr i.isLt)) j.val (List.mem_range.mpr j.isLt)
    let s := rep i.val j.val
    let v := ix (sym s j.val)
    have ok : (decide (s<101 ∧ v<3 ∧ sym s i.val=0 ∧ sym s j.val=firstIndex v) && (List.range 14).all (fun t => decide (sym s t<14))) = true := by simpa [pairData,neq,s,v] using check
    rcases Bool.and_eq_true_iff.mp ok with ⟨facts,bounds⟩
    obtain ⟨hs,hv,si,sj⟩ := of_decide_eq_true facts
    let ren : (Nat → Bool) → (Fin 14 → Bool) := fun y j => y (sym s j.val)
    have tgt : restrictRows ren concrete=H := by
      funext y
      exact allSym ⟨s,hs⟩ y
    let w := comb d a b
    have step : restrictRows ren w=first (firstPair v d) := by
      funext y
      change comb d a b (ren y)=HeawoodPathMenus.op d (y 0) (y (firstIndex v))
      rw [comb_value,←ai,←bj]
      simp only [ren,si,sj]
    have mapped := restrict_run ren rr
    rw [tgt] at mapped
    have score := priceFirst v d hv (show d<4 by rcases hd with h|⟨_,h⟩ <;> omega) mapped (by
      rw [←step]
      exact List.mem_map.mpr ⟨w,by simp,rfl⟩) (by
      intro q hq
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hq
      rcases List.mem_cons.mp hu with eq|hu
      · subst u; exact Or.inl step
      · have init : u∈a::b::rest := by
          rcases mem_kept hu with rfl|hu
          · simp
          · rcases mem_kept hu with rfl|hu <;> simp [*]
        obtain ⟨t,et⟩ := src u init
        refine Or.inr ⟨sym s t.val,of_decide_eq_true (List.all_eq_true.mp bounds t.val (List.mem_range.mpr t.isLt)),?_⟩
        rw [←et]; rfl)
    omega
end PEqualNP.Outside.HeawoodPathTotal

