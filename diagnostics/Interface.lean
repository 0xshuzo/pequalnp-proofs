import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9750_aux.Ferrers
abbrev Row := Fin 23
abbrev Bit := Fin 5
abbrev Col := Fin 6
def profile (r : Row) : Nat := ![0,11,22,24,27,30,31,34,43,44,46,47,49,51,54,55,57,58,59,60,61,62,63] r
def sub (i j : Row) := profile i &&& profile j == profile i
def chain (i : Fin 5) : Row := ![0,7,17,21,22] i
inductive Atom
  | p (i : Row) (t : Bit)
  | h (i : Row) (q : Col)
  | d (i j : Row)
  | s (i j : Row) (t : Bit)
  deriving DecidableEq
def idx : Atom → Nat
  | .p i t => 1+i.val*5+t.val
  | .h i q => 116+i.val*6+q.val
  | .d i j => 254+i.val*23+j.val
  | .s i j t => 783+(i.val*23+j.val)*5+t.val
abbrev Lit := Bool × Atom
def enc (l : Lit) : Nat := 2*idx l.2+(if l.1 then 0 else 1)
inductive Rule
  | pm (i j : Row) (t : Bit)
  | hm (i j : Row) (q : Col)
  | yes (i j : Row) (t : Bit)
  | no (i j : Row) (t : Bit)
  | lo (i j : Row) (q : Col)
  | hi (i j : Row) (q : Col)
  | forward (i j : Row) (q : Col)
  | backward (i j : Row) (q : Col)
  | pin (s : Fin 5) (t : Fin 4)
  deriving DecidableEq
def choices (i j : Row) : List Lit :=
  (List.finRange 5).map (fun t => (true, Atom.s i j t))
def lits : Rule → List Lit
  | .pm i j t => [(false,.p i t),(true,.p j t)]
  | .hm i j q => [(false,.h i q),(true,.h j q)]
  | .yes i j t => [(false,.s i j t),(true,.p i t)]
  | .no i j t => [(false,.s i j t),(false,.p j t)]
  | .lo i j q => choices i j ++ [(false,.h i q)]
  | .hi i j q => choices i j ++ [(true,.h j q)]
  | .forward i j q => [(false,.d i j),(false,.h i q),(true,.h j q)]
  | .backward i j q => [(true,.d i j),(false,.h j q),(true,.h i q)]
  | .pin s t => [(decide (t.val<s.val),.p (chain s) t.castSucc)]
def valid : Rule → Bool
  | .pm i j _ | .hm i j _ => sub i j
  | .lo i j q | .hi i j q => (profile i).testBit q.val && !(profile j).testBit q.val
  | _ => true
def formula (rs : List Rule) := rs.map (fun r => (lits r).map enc)
def Ordered (h : Row → Col → Bool) (i j : Row) := ∀ q, h i q=true → h j q=true
instance (h : Row → Col → Bool) (i j : Row) : Decidable (Ordered h i j) :=
  inferInstanceAs (Decidable (∀ q : Col, h i q = true → h j q = true))
structure Data where
  p : Row → Bit → Bool
  h : Row → Col → Bool
  pm : ∀ i j, sub i j=true → ∀ t, p i t=true → p j t=true
  hm : ∀ i j, sub i j=true → ∀ q, h i q=true → h j q=true
  nested : ∀ i j, Ordered h i j ∨ Ordered h j i
  force : ∀ i j q, (profile i).testBit q.val=true → (profile j).testBit q.val=false →
    (∀ t, p i t=true → p j t=true) → h i q=false ∧ h j q=true
  anchor : ∀ s (t : Fin 4), p (chain s) t.castSucc=decide (t.val<s.val)
abbrev Raw := Fin 64
def leRaw (a b : Raw) : Prop := a.val &&& b.val = a.val
instance (a b : Raw) : Decidable (leRaw a b) := inferInstanceAs (Decidable (_ = _))
def repr (i : Row) : Raw := ![0,32,16,4,36,20,52,1,33,8,9,41,2,3,17,19,6,5,39,12,14,29,63] i
def assignment (x : Raw) (q : Col) (i : Fin 12) := if i.val<6 then x.val.testBit i.val else decide (i.val=6+q.val)
def target (x : Fin 12 → Bool) := (x 0 && x 7) || (x 0 && x 11) || (x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9)
theorem repsOkay : (∀ i j, sub i j=true → leRaw (repr i) (repr j)) ∧
  ∀ i q, target (assignment (repr i) q) = (profile i).testBit q.val := by decide +kernel
def probe (j : Fin 4) : Col := ![1,3,2,0] j
theorem stepsOkay : (∀ i j : Fin 5, i ≤ j → sub (chain i) (chain j)=true) ∧
  ∀ t : Fin 4, (profile (chain t.succ)).testBit (probe t).val=true ∧
    (profile (chain t.castSucc)).testBit (probe t).val=false := by decide +kernel
theorem fill : ∀ f : Fin 4 → Fin 5, Function.Injective f → ∃ z, ∀ t : Fin 5, t=z ∨ ∃ j,f j=t := by decide +kernel

/-- This interface grants all right-singleton-specific monotone decoders and arbitrary increasing source features. -/
structure Interface where
  pos : Raw → Bit → Bool
  rail : Raw → Col → Bool
  read : (Bit → Bool) → Bool → Col → Bool
  pm : ∀ x z,leRaw x z → ∀ t,pos x t=true → pos z t=true
  hm : ∀ x z,leRaw x z → ∀ q,rail x q=true → rail z q=true
  nested : ∀ x z, (∀ q,rail x q=true → rail z q=true) ∨ (∀ q,rail z q=true → rail x q=true)
  mono : ∀ a b s t q, (∀ v,a v=true → b v=true) → (s=true → t=true) →
    read a s q=true → read b t q=true
  fit : ∀ x q,read (pos x) (!(rail x q)) q=target (assignment x q)

theorem toData (v : Interface) : Nonempty Data := by
  let p (i : Row) := v.pos (repr i)
  let h (i : Row) := v.rail (repr i)
  have pm (i j : Row) (s : sub i j=true) := v.pm _ _ (repsOkay.1 i j s)
  have hm (i j : Row) (s : sub i j=true) := v.hm _ _ (repsOkay.1 i j s)
  have fit (i : Row) (q : Col) : v.read (p i) (!(h i q)) q=(profile i).testBit q.val :=
    (v.fit _ q).trans (repsOkay.2 i q)
  have forced (i j : Row) (q : Col) (one : (profile i).testBit q.val=true)
      (zero : (profile j).testBit q.val=false) (le : ∀ t,p i t=true → p j t=true) :
      h i q=false ∧ h j q=true := by
    have deny (a : (!(h i q))=true → (!(h j q))=true) : False := by
      have clash := v.mono _ _ _ _ q le a ((fit i q).trans one)
      rw [fit,zero] at clash;contradiction
    cases a : h i q <;> cases b : h j q <;> simp_all
  have grow (t : Fin 4) : ∃ a,p (chain t.succ) a=true ∧ p (chain t.castSucc) a=false := by
    by_contra ng
    have ord (a : Bit) (ha : p (chain t.succ) a=true) : p (chain t.castSucc) a=true := by
      cases eq : p (chain t.castSucc) a with
      | true => rfl
      | false => exact False.elim (ng ⟨a,ha,eq⟩)
    have step := stepsOkay.2 t
    have bad := forced _ _ (probe t) step.1 step.2 ord
    have rev := hm _ _ (stepsOkay.1 t.castSucc t.succ (le_of_lt (Fin.castSucc_lt_succ t))) (probe t) bad.2
    change h (chain t.succ) (probe t)=true at rev
    rw [bad.1] at rev;contradiction
  choose f one zero using grow
  have levels (s : Fin 5) (t : Fin 4) : p (chain s) (f t)=decide (t.val<s.val) := by
    by_cases test : t.val<s.val
    · simp only [test,decide_true]
      exact pm _ _ (stepsOkay.1 t.succ s (show t.val+1 ≤ s.val by omega)) _ (one t)
    · simp only [test,decide_false]
      cases eq : p (chain s) (f t) with
      | false => rfl
      | true =>
        have c := pm _ _ (stepsOkay.1 s t.castSucc (show s.val ≤ t.val by omega)) _ eq
        change p (chain t.castSucc) (f t)=true at c
        rw [zero t] at c;contradiction
  have inj : Function.Injective f := by
    intro a b eq
    apply Fin.ext
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · have c := levels b.castSucc a;rw [eq,zero b] at c;simpa [lt] using c
    · have c := levels a.castSucc b;rw [←eq,zero a] at c;simpa [gt] using c
  obtain ⟨sp,full⟩ := fill f inj
  let perm : Bit → Bit := ![f 0,f 1,f 2,f 3,sp]
  have first (j : Fin 4) : perm j.castSucc=f j := by fin_cases j <;> rfl
  have sur (i : Bit) : ∃ j,perm j=i := by
    rcases full i with eq|⟨j,eq⟩
    · exact ⟨4,eq.symm⟩
    · exact ⟨j.castSucc,(first j).trans eq⟩
  refine ⟨⟨fun i j=>p i (perm j),h,fun i j s t=>pm i j s (perm t),hm,fun i j=>v.nested _ _,?_,?_⟩⟩
  · intro i j q one zero order
    apply forced i j q one zero
    intro t; obtain ⟨a,rfl⟩ := sur t; exact order a
  · intro s t;rw [first];exact levels s t
end PEqualNP.Outside.L_meta_9750_aux.Ferrers
