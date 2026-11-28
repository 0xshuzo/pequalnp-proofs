import PEqualNP.Outside.L_meta_9752
namespace Normalize9815
open PEqualNP.Outside.L_meta_9752.Engine
abbrev X := Fin 14 → Bool
def origin : X := fun _ => false
abbrev Normalizer := ∀ {ps : List (Wire X)} {f : Wire X} {k : Nat} {bank : List (Wire X)}
    (initial : ∀ v∈ps, v origin=false) (start : f origin=false) (somewhere : ∃ x, f x=true)
    (h : Reach true ps k bank) (out : Available true bank f),
    ∃ j ws, j≤k ∧ Run true f j ws ∧ ws.Nodup ∧ ∀ w∈ws, w∈ps
end Normalize9815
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
namespace PEqualNP.Outside.L_meta_9815.ForkProjection
open PEqualNP.Outside.L_meta_9752.Engine
theorem cleanStart
    (floor : ∀ i : Fin 14, ∀ q bs, Reach true ports q bs →
      Available true bs (restrictRows (pin i) goal) → 19≤q)
    {k : Nat} {ws : List (Wire X)} (run : Run true goal k ws) (nd : ws.Nodup)
    (sub : ∀ w∈ws,w∈ports) : 21 ≤ k := by
  cases k with
  | zero =>
    have mem := sub goal (run.mem_iff.mp (by simp))
    obtain ⟨i,eqn⟩ := List.mem_ofFn.mp mem
    have neq : raw i ≠ goal := by
      intro h
      have wrong := congrFun h (fun j => decide (j=i))
      have check : ∀ z : Fin 14, goal (fun j => decide (j=z))=false := by decide +kernel
      simp [raw,check] at wrong
    exact (neq eqn).elim
  | succ k =>
    obtain ⟨d,ka,kb,a,b,rest,hd,perm,tail⟩ := run
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (sub a (perm.mem_iff.mp (by simp)))
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (sub b (perm.mem_iff.mp (by simp)))
    have valid := perm.nodup_iff.mpr nd
    have sep : i≠j := by
      rintro rfl
      exact (List.nodup_cons.mp valid).1 (by simp)
    let op : Fin 4 := ⟨d,by rcases hd with lt|⟨_,lt⟩ <;> omega⟩
    have good w (hw : w ∈ comb d (raw i) (raw j)::kept ka (raw i) (kept kb (raw j) rest)) :
        w ∈ gate op i j :: ports := by
      rcases List.mem_cons.mp hw with rfl|h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (sub w (perm.mem_iff.mp (PEqualNP.Outside.L_meta_9815.Clamp.rest_mem h)))
    have nc : ¬Constant (restrictRows (pin i) goal) := by
      rintro ⟨v,h⟩
      have z := congrFun h (fun _ => false)
      have o := congrFun h (fun _ => true)
      have tests : ∀ p : Fin 14, goal (pin p (fun _ => false)) = false ∧
          goal (pin p (fun _ => true))=true := by decide +kernel
      change goal (pin i _) = v at z o
      rw [(tests i).1] at z
      rw [(tests i).2] at o
      cases z.symm.trans o
    exact first_fork sep op tail good nc (floor i)
end PEqualNP.Outside.L_meta_9815.ForkProjection
