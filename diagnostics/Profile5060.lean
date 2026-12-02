import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_5060.Profile
structure Score where
  loss : Nat
  sp : Nat
  sl : Nat
  pp : Nat
  pl : Nat
  births : Nat
  bp : Nat
  bl : Nat
deriving DecidableEq,Repr
def plus (u v : Score) : Score := ⟨u.loss+v.loss,u.sp+v.sp,u.sl+v.sl,u.pp+v.pp,u.pl+v.pl,u.births+v.births,u.bp+v.bp,u.bl+v.bl⟩
def finish (s : Score) (c d : Nat) := plus s ⟨0,c+2*d,c+2*d,c,c,c+2*d,0,0⟩
def zero : Score := ⟨0,0,0,0,0,0,0,0⟩
def viable (s : Score) := decide (21≤s.sp ∧ 21≤s.sl ∧ 21≤s.pp ∧ 21≤s.pl ∧ 105≤s.births ∧
  (2≤s.sp-21+s.bp ∨ 2≤s.sl-21+s.bl))
abbrev Choices := List (Bool × Score)
def dirtyOpts : Choices := [(false,⟨2,0,0,0,21,0,0,1⟩),(false,⟨2,0,0,21,0,0,1,0⟩),(false,⟨2,0,0,0,0,0,1,1⟩),(false,⟨1,0,1,5,1,5,1,0⟩),(false,⟨1,1,0,1,5,5,0,1⟩),(true,⟨2,0,2,0,2,0,0,0⟩),(true,⟨2,1,1,1,1,1,0,0⟩),(true,⟨1,1,2,0,1,1,0,0⟩),(true,⟨3,0,1,21,1,5,1,0⟩),(true,⟨2,0,2,0,1,5,1,0⟩),(true,⟨3,1,0,1,21,5,0,1⟩),(true,⟨2,1,1,0,21,5,0,1⟩),(true,⟨3,1,0,0,21,5,0,2⟩),(true,⟨4,0,0,21,21,105,1,1⟩),(true,⟨3,0,1,0,21,105,1,1⟩),(true,⟨4,0,0,0,21,105,1,2⟩),(true,⟨2,2,0,2,0,0,0,0⟩),(true,⟨1,2,1,1,0,1,0,0⟩),(true,⟨2,2,0,1,0,5,0,1⟩),(true,⟨1,2,1,0,0,6,0,1⟩),(true,⟨2,1,1,21,0,5,1,0⟩),(true,⟨1,1,2,0,0,6,1,0⟩),(true,⟨2,2,0,0,0,10,0,2⟩),(true,⟨3,1,0,21,0,105,1,1⟩),(true,⟨2,1,1,0,0,105,1,1⟩),(true,⟨3,1,0,0,0,105,1,2⟩),(true,⟨3,0,1,21,0,5,2,0⟩),(true,⟨4,0,0,21,0,105,2,1⟩),(true,⟨2,0,2,0,0,10,2,0⟩),(true,⟨3,0,1,0,0,105,2,1⟩),(true,⟨4,0,0,0,0,105,2,2⟩)]
def clashOpts : Choices := [(false,⟨1,0,1,21,1,5,1,0⟩),(false,⟨1,1,0,1,21,5,0,1⟩),(false,⟨2,0,0,21,21,105,1,1⟩),(true,⟨2,0,2,0,2,0,0,0⟩),(true,⟨1,1,2,0,1,1,0,0⟩),(true,⟨2,0,2,0,1,5,1,0⟩),(true,⟨2,1,1,0,21,5,0,1⟩),(true,⟨3,1,0,0,21,5,0,2⟩),(true,⟨3,0,1,0,21,105,1,1⟩),(true,⟨4,0,0,0,21,105,1,2⟩),(true,⟨2,2,0,2,0,0,0,0⟩),(true,⟨1,2,1,1,0,1,0,0⟩),(true,⟨2,2,0,1,0,5,0,1⟩),(true,⟨1,2,1,0,0,6,0,1⟩),(true,⟨2,1,1,21,0,5,1,0⟩),(true,⟨1,1,2,0,0,6,1,0⟩),(true,⟨2,2,0,0,0,10,0,2⟩),(true,⟨3,1,0,21,0,105,1,1⟩),(true,⟨2,1,1,0,0,105,1,1⟩),(true,⟨3,1,0,0,0,105,1,2⟩),(true,⟨3,0,1,21,0,5,2,0⟩),(true,⟨4,0,0,21,0,105,2,1⟩),(true,⟨2,0,2,0,0,10,2,0⟩),(true,⟨3,0,1,0,0,105,2,1⟩),(true,⟨4,0,0,0,0,105,2,2⟩)]
def can (t : Bool × Score) (c d z : Nat) := 0<t.2.loss ∧ t.2.loss≤z ∧ (if t.1 then 0<d else 0<c)
instance (t : Bool × Score) (c d z : Nat) : Decidable (can t c d z) := by
  unfold can; split <;> infer_instance
def nc (t : Bool × Score) (c : Nat) := if t.1 then c else c-1
def nd (t : Bool × Score) (d : Nat) := if t.1 then d-1 else d
def walk (opts : Choices) : Nat → Nat → Nat → Nat → Score → Bool
  | 0,c,d,_,s => !viable (finish s c d)
  | n+1,c,d,z,s => !viable (finish s c d) && opts.all (fun t =>
    if can t c d z then walk opts n (nc t c) (nd t d) (z-t.2.loss) (plus s t.2) else true)
inductive Reach (opts : Choices) : Nat → Nat → Nat → Nat → Score → Score → Prop
  | stop {n c d z s} : Reach opts n c d z s (finish s c d)
  | use {n c d z s u t} (opt : t∈opts) (yes : can t c d z)
        (next : Reach opts n (nc t c) (nd t d) (z-t.2.loss) (plus s t.2) u) : Reach opts (n+1) c d z s u

theorem walk_sound {opts : Choices} {n c d z : Nat} {s u : Score}
    (path : Reach opts n c d z s u) (ok : walk opts n c d z s=true) : viable u=false := by
  induction path with
  | @stop n c d z s =>
    cases n with
    | zero => simpa [walk] using ok
    | succ n => simpa using (Bool.and_eq_true_iff.mp ok).1
  | @use n c d z s u t opt yes _ ih =>
    apply ih
    simpa [yes] using List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 t opt

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem dirty_checked : ∀ k : Fin 5,walk dirtyOpts (2*k.val-4) (19-k.val) k.val (2*k.val-4) zero=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem clash_checked : ∀ k : Fin 4,walk clashOpts (2*k.val-4) (19-k.val) k.val (2*k.val-4) zero=true := by decide +kernel
end PEqualNP.Outside.L_meta_5060.Profile
