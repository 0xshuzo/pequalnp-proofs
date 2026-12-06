import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171437_aux.Forks

/-- If a dominating gate is canalized by b, no variable e distinct from b
can preserve its influence across that fixed value of b. -/
def Stable (n : ℕ) (f : (Fin n→Bool)→Bool) :=
  ∀e b : Fin n,e≠b → ∀v : Bool,∃x y : Fin n→Bool,
    x b=v ∧ y b=v ∧ (∀i,i≠e → x i=y i) ∧ f x≠f y

theorem no_canal (n : ℕ) {f : (Fin n→Bool)→Bool} (robust : Stable n f)
    (e b : Fin n) (distinct : e≠b) (v : Bool) :
    ¬(∀ x y : Fin n→Bool,x b=v → y b=v → (∀i,i≠e → x i=y i) → f x=f y) := by
  intro cut
  obtain ⟨x,y,xb,yb,same,out⟩:=robust e b distinct v
  exact out (cut x y xb yb same)

/-- The r multiply-read input wires and f branching singleton readers account
for distinct excess uses. No unbranched singleton reader can feed another.
All incoming slots of the non-singleton-reader gates are counted once. -/
theorem price {n s r f gates : ℕ}
    (kinds : s+r=n) (excess : n+r+f≤gates+1)
    (slots : 2*r+(s-f)≤2*(gates-s)) (subset : f≤s) (paid : s≤gates) :
    4*n≤3*gates+1 := by omega

/-- The cyclomatic number of the simplified core is bounded by that of
the original connected binary output cone. -/
theorem prune {n R orig core origCycle coreCycle : ℕ}
    (capacity : n+R+origCycle≤orig+1)
    (binary : n+coreCycle=core+1)
    (minor : coreCycle≤origCycle) : core+R≤orig := by omega

theorem restrictWitness {n c P H R core orig : ℕ}
    (core_floor : 4*n≤3*core+1) (net : core+R≤orig) (padding : P+1≤R+H)
    (desired : orig<2*(P-c)) (nontrivial : 0<orig) :
    8*n+6*c+7≤3*orig+6*H := by omega
end PEqualNP.Outside.L_meta_171437_aux.Forks
