import PEqualNP.Outside.L_meta_9752
namespace PEqualNP.Outside.L_meta_9750_aux.RunCompile
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_9752.Engine

def Good (g : Gate) := g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length≤2

def tap {R : Type} (inp : R → List Bool) (pre : List Gate) (i : Nat) : Wire R :=
  fun r => (⟨pre,i⟩ : Circuit).eval (inp r)

def KnownAt {R : Type} (inp : R → List Bool) (n : Nat) (pre : List Gate) (a : Wire R) :=
  ∃ i < n+pre.length,tap inp pre i = a

def wiresLen (gs : List Gate) (w : List Bool) :
    ((⟨gs,0⟩ : Circuit).wires w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [Circuit.wires]
  | cons g gs ih =>
    change ((⟨gs,0⟩ : Circuit).wires (w++[_])).length = _
    rw [ih]
    simp [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]

def physicalGate (op i j : Nat) : Gate := ⟨if op=0 then .and else .or,[i,j]⟩

theorem keepTap {R : Type} (inp : R → List Bool) (n : Nat) (lengths : ∀ r,(inp r).length=n)
    (pre : List Gate) (g : Gate) (i : Nat) (before : i < n+pre.length) :
    tap inp (pre++[g]) i = tap inp pre i := by
  funext r
  let w := (⟨pre,0⟩ : Circuit).wires (inp r)
  have le : i<w.length := by simpa [w,wiresLen,lengths r] using before
  simp only [tap,Circuit.eval,Circuit.wires,List.foldl_append,List.foldl_cons,List.foldl_nil]
  change (w++[_]).getD i false = w.getD i false
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_left le]

theorem newTap {R : Type} (inp : R → List Bool) (n : Nat) (lengths : ∀ r,(inp r).length=n)
    (pre : List Gate) (op i j : Nat) (h : allowed false op) :
    tap inp (pre++[physicalGate op i j]) (n+pre.length)=comb op (tap inp pre i) (tap inp pre j) := by
  have two : op=0 ∨ op=1 := by
    rcases h with h | h
    · omega
    · exact Bool.noConfusion h.1
  funext r
  let w := (⟨pre,0⟩ : Circuit).wires (inp r)
  have wl : w.length=n+pre.length := by simp [w,wiresLen,lengths r]
  have atEnd (b : Bool) : (w++[b]).getD (n+pre.length) false=b := by
    rw [←wl]
    simp [List.getD_eq_getElem?_getD]
  rcases two with rfl | rfl <;>
    simp only [tap,physicalGate,Circuit.eval,Circuit.wires,List.foldl_append,List.foldl_cons,List.foldl_nil] <;>
    change (w++[_]).getD (n+pre.length) false = _ <;>
    rw [atEnd] <;> simp [comb,combine,GateOp.eval,w,Circuit.eval,Circuit.wires]

/-- Compile a positive live-set run with arbitrary sharing onto existing physical wires. -/
theorem compile {R : Type} {T : Wire R} {s ws} (run : Run false T s ws)
    (inp : R → List Bool) (n : Nat) (lengths : ∀ r,(inp r).length=n)
    (pre : List Gate) (good : ∀ g∈pre,Good g) (sup : ∀ a∈ws,KnownAt inp n pre a) :
    ∃ C : Circuit, Monotone2 C ∧ C.size=pre.length+s ∧ ∀ r,C.eval (inp r)=T r := by
  induction run using Run.ind generalizing pre with
  | stop =>
    obtain ⟨i,_,v⟩ := sup T (by simp)
    exact ⟨⟨pre,i⟩,good,by simp [Circuit.size],fun r => congrFun v r⟩
  | perm p _ ih => exact ih pre good (fun a ha => sup a (p.mem_iff.mp ha))
  | @two s a b rest op allow ka kb _ ih =>
    obtain ⟨i,hi,ai⟩ := sup a (by simp)
    obtain ⟨j,hj,bj⟩ := sup b (by simp)
    let g := physicalGate op i j
    have ggood : Good g := by by_cases h : op=0 <;> simp [g,Good,physicalGate,h]
    have good' : ∀ z ∈ pre++[g], Good z := by
      intro z hz
      rcases List.mem_append.mp hz with h | h
      · exact good z h
      · obtain rfl := List.mem_singleton.mp h
        exact ggood
    have more : ∀ v∈comb op a b :: kept ka a (kept kb b rest),KnownAt inp n (pre++[g]) v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | h
      · exact ⟨n+pre.length,by simp,by simpa [g,ai,bj] using newTap inp n lengths pre op i j allow⟩
      · have member : v∈a::b::rest := by
          rcases mem_kept h with rfl|h
          · simp
          · rcases mem_kept h with rfl|h <;> simp_all
        obtain ⟨l,hl,e⟩ := sup v member
        exact ⟨l,by simp <;> omega,(keepTap inp n lengths pre g l hl).trans e⟩
    obtain ⟨C,cok,count,fit⟩ := ih (pre++[g]) good' more
    exact ⟨C,cok,by rw [count]; simp <;> omega,fit⟩
end PEqualNP.Outside.L_meta_9750_aux.RunCompile
