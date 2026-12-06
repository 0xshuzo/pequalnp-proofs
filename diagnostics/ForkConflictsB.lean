import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_554_aux.ForkConflicts
variable {V : Type} [DecidableEq V] [Fintype V]

inductive Expr (V : Type)
| zero | one | pos (i : V) | neg (i : V)
| join (a b : Expr V) | meet (a b : Expr V)

inductive Trace : Expr V → Finset V → Finset V → Prop
| one : Trace .one ∅ ∅
| pos (i : V) : Trace (.pos i) {i} ∅
| neg (i : V) : Trace (.neg i) ∅ {i}
| left {a b p q} : Trace a p q → Trace (.join a b) p q
| right {a b p q} : Trace b p q → Trace (.join a b) p q
| both {a b p q r s} : Trace a p q → Trace b r s → Trace (.meet a b) (p∪r) (q∪s)

def raw (pos : Bool) : Expr V → Finset V
| .zero | .one => ∅
| .pos i => if pos then {i} else ∅
| .neg i => if pos then ∅ else {i}
| .join a b | .meet a b => raw pos a ∪ raw pos b

def bad : Expr V → Finset V
| .zero | .one | .pos _ | .neg _ => ∅
| .join a b => bad a ∪ bad b
| .meet a b => (bad a∪bad b)∪((raw true a∩raw false b)∪(raw true b∩raw false a))

theorem tracks {e : Expr V} {p q : Finset V} (w : Trace e p q) (i : V) :
    (i∈p → i∈raw true e) ∧ (i∈q → i∈raw false e) ∧ (i∈p → i∈q → i∈bad e) := by
  induction w with
  | one => simp [raw,bad]
  | pos j => simp [raw,bad]
  | neg j => simp [raw,bad]
  | left w ih => simp only [raw,bad,Finset.mem_union]; tauto
  | right w ih => simp only [raw,bad,Finset.mem_union]; tauto
  | both a b h j =>
    simp only [raw,bad,Finset.mem_union,Finset.mem_inter]
    refine ⟨(fun m=>m.imp h.1 j.1),(fun m=>m.imp h.2.1 j.2.1),?_⟩
    rintro (p|r) (q|s)
    · exact Or.inl (Or.inl (h.2.2 p q))
    · exact Or.inr (Or.inl ⟨h.1 p,j.2.1 s⟩)
    · exact Or.inr (Or.inr ⟨j.1 r,h.2.1 q⟩)
    · exact Or.inl (Or.inr (j.2.2 r s))

def value (x z : Finset V) : Expr V → Bool
| .zero => false
| .one => true
| .pos i => decide (i∈x)
| .neg i => decide (i∈z)
| .join a b => value x z a || value x z b
| .meet a b => value x z a && value x z b

theorem realize {e : Expr V} {p q x z : Finset V} (t : Trace e p q) (hp : p⊆x) (hq : q⊆z) :
    value x z e=true := by
  induction t with
  | one => rfl
  | pos i => exact decide_eq_true (hp (Finset.mem_singleton_self i))
  | neg i => exact decide_eq_true (hq (Finset.mem_singleton_self i))
  | left t ih => simp [value,ih hp hq]
  | right t ih => simp [value,ih hp hq]
  | both a b ia ib =>
    have one:=ia (Finset.subset_union_left.trans hp) (Finset.subset_union_left.trans hq)
    have two:=ib (Finset.subset_union_right.trans hp) (Finset.subset_union_right.trans hq)
    simp [value,one,two]

theorem witness {e : Expr V} {x z : Finset V} (yes : value x z e=true) :
    ∃p q,Trace e p q ∧ p⊆x ∧ q⊆z := by
  induction e with
  | zero => simp [value] at yes
  | one => exact ⟨∅,∅,.one,Finset.empty_subset _,Finset.empty_subset _⟩
  | pos i => exact ⟨{i},∅,.pos i,Finset.singleton_subset_iff.mpr (of_decide_eq_true yes),Finset.empty_subset _⟩
  | neg i => exact ⟨∅,{i},.neg i,Finset.empty_subset _,Finset.singleton_subset_iff.mpr (of_decide_eq_true yes)⟩
  | join a b ia ib =>
    change (value x z a || value x z b)=true at yes
    have either : value x z a=true ∨ value x z b=true := by simpa using yes
    rcases either with ha|hb
    · obtain ⟨p,q,t,y,v⟩:=ia ha
      exact ⟨p,q,.left t,y,v⟩
    · obtain ⟨p,q,t,y,v⟩:=ib hb
      exact ⟨p,q,.right t,y,v⟩
  | meet a b ia ib =>
    change (value x z a && value x z b)=true at yes
    have both : value x z a=true ∧ value x z b=true := by simpa using yes
    obtain ⟨p,q,t,y,u⟩:=ia both.1
    obtain ⟨r,s,v,h,j⟩:=ib both.2
    exact ⟨p∪r,q∪s,.both t v,Finset.union_subset y h,Finset.union_subset u j⟩

def cofactor (e : Expr V) (B : Finset V) (x : Finset V) :=
  decide (∃ J ∈ B.powerset, J⊆x ∧ value ((x\B)∪J) Jᶜ e=true)

theorem unate_repair (e : Expr V) (B : Finset V) (cover : bad e⊆B)
    (f : Finset V→Bool) (diag : ∀x,value x xᶜ e=f x)
    (mono : ∀{x y},x⊆y → f x=true → f y=true) (x : Finset V) :
    cofactor e B x=f x := by
  cases fx : f x with
  | false =>
    apply decide_eq_false
    rintro ⟨J,_,jx,yes⟩
    obtain ⟨p,q,t,pr,qr⟩:=witness yes
    have px : p⊆x := pr.trans (Finset.union_subset Finset.sdiff_subset jx)
    have cq : q⊆pᶜ := by
      intro i iq
      apply Finset.mem_compl.mpr
      intro ip
      have ib:=cover ((tracks t i).2.2 ip iq)
      rcases Finset.mem_union.mp (pr ip) with out|j
      · exact (Finset.mem_sdiff.mp out).2 ib
      · exact (Finset.mem_compl.mp (qr iq)) j
    have acc:=realize t (show p⊆p from fun _ m=>m) cq
    rw [diag] at acc
    have contradicts:=mono px acc
    rw [fx] at contradicts
    contradiction
  | true =>
    apply decide_eq_true
    let J := x∩B
    refine ⟨J,Finset.mem_powerset.mpr Finset.inter_subset_right,Finset.inter_subset_left,?_⟩
    have eq : (x\B)∪J=x := by ext i; simp [J]
    rw [eq]
    obtain ⟨p,q,t,hp,hq⟩:=witness ((diag x).trans fx)
    apply realize t hp
    intro i hi
    exact Finset.mem_compl.mpr (fun m=>(Finset.mem_compl.mp (hq hi)) (Finset.mem_inter.mp m).1)

end PEqualNP.Outside.L_clb_554_aux.ForkConflicts
