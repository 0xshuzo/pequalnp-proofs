import PEqualNP.Defs
import PEqualNP.Library.LRAT.Checker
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
open PEqualNP.Library.LRAT
def unidx (v : Nat) : Atom :=
  if v<116 then .p (Fin.ofNat 23 ((v-1)/5)) (Fin.ofNat 5 (v-1))
  else if v<254 then .h (Fin.ofNat 23 ((v-116)/6)) (Fin.ofNat 6 (v-116))
  else if v<783 then .d (Fin.ofNat 23 ((v-254)/23)) (Fin.ofNat 23 (v-254))
  else .s (Fin.ofNat 23 (((v-783)/5)/23)) (Fin.ofNat 23 ((v-783)/5)) (Fin.ofNat 5 (v-783))
set_option maxHeartbeats 8000000 in
theorem decodeIdx (a : Atom) : unidx (idx a) = a := by
  cases a with
  | p i t => exact (by decide +kernel : ∀ i t, unidx (idx (.p i t)) = .p i t) i t
  | h i q => exact (by decide +kernel : ∀ i q, unidx (idx (.h i q)) = .h i q) i q
  | d i j => exact (by decide +kernel : ∀ i j, unidx (idx (.d i j)) = .d i j) i j
  | s i j t => exact (by decide +kernel : ∀ i j t, unidx (idx (.s i j t)) = .s i j t) i j t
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
def atom (m : Data) : Atom → Bool
  | .p i t => m.p i t
  | .h i q => m.h i q
  | .d i j => decide (Ordered m.h i j)
  | .s i j t => m.p i t && !(m.p j t)
theorem lit_mean (m : Data) (l : Lit) :
    litVal (fun n => atom m (unidx n)) (enc l) = true ↔ atom m l.2 = l.1 := by
  rcases l with ⟨s,a⟩
  have half : (2 * idx a + 1) / 2 = idx a := by omega
  cases s <;> simp [enc, litVal, half, decodeIdx]
def Holds (m : Data) (r : Rule) := ∃ l∈lits r, atom m l.2=l.1

theorem charge (m : Data) (i j : Row) (q : Col)
    (fr : (profile i).testBit q.val && !(profile j).testBit q.val = true) :
    (∃ t, m.p i t=true ∧ m.p j t=false) ∨ (m.h i q=false ∧ m.h j q=true) := by
  classical
  by_cases pos : ∃ t, m.p i t=true ∧ m.p j t=false
  · exact Or.inl pos
  · right
    have facts : (profile i).testBit q.val=true ∧ (profile j).testBit q.val=false := by
      simpa using fr
    apply m.force i j q facts.1 facts.2
    intro t ht
    cases e : m.p j t with
    | true => rfl
    | false => exact False.elim (pos ⟨t,ht,e⟩)

theorem choice_sat (m : Data) {i j : Row} (t : Bit) (ht : m.p i t=true) (hz : m.p j t=false) :
    ∃ l∈choices i j, atom m l.2=l.1 := by
  refine ⟨(true,.s i j t), ?_, ?_⟩
  · exact List.mem_map.mpr ⟨t,List.mem_finRange t,rfl⟩
  · simp [atom,ht,hz]

theorem rule_sat (m : Data) (r : Rule) (ok : valid r = true) : Holds m r := by
  cases r with
  | pm i j t =>
    cases a : m.p i t with
    | false => exact ⟨(false,.p i t),by simp [lits],a⟩
    | true => exact ⟨(true,.p j t),by simp [lits],m.pm i j ok t a⟩
  | hm i j q =>
    cases a : m.h i q with
    | false => exact ⟨(false,.h i q),by simp [lits],a⟩
    | true => exact ⟨(true,.h j q),by simp [lits],m.hm i j ok q a⟩
  | yes i j t =>
    cases a : m.p i t with
    | false => exact ⟨(false,.s i j t),by simp [lits],by simp [atom,a]⟩
    | true => exact ⟨(true,.p i t),by simp [lits],a⟩
  | no i j t =>
    cases a : m.p j t with
    | true => exact ⟨(false,.s i j t),by simp [lits],by simp [atom,a]⟩
    | false => exact ⟨(false,.p j t),by simp [lits],a⟩
  | lo i j q =>
    rcases charge m i j q ok with ⟨t,a,b⟩|⟨a,_⟩
    · obtain ⟨l,h,v⟩ := choice_sat m t a b
      exact ⟨l,List.mem_append_left _ h,v⟩
    · exact ⟨(false,.h i q),by simp [lits],a⟩
  | hi i j q =>
    rcases charge m i j q ok with ⟨t,a,b⟩|⟨_,b⟩
    · obtain ⟨l,h,v⟩ := choice_sat m t a b
      exact ⟨l,List.mem_append_left _ h,v⟩
    · exact ⟨(true,.h j q),by simp [lits],b⟩
  | forward i j q =>
    by_cases f : Ordered m.h i j
    · cases a : m.h i q with
      | false => exact ⟨(false,.h i q),by simp [lits],a⟩
      | true => exact ⟨(true,.h j q),by simp [lits],f q a⟩
    · exact ⟨(false,.d i j),by simp [lits],by simp [atom,f]⟩
  | backward i j q =>
    by_cases f : Ordered m.h i j
    · exact ⟨(true,.d i j),by simp [lits],by simp [atom,f]⟩
    · have b := (m.nested i j).resolve_left f
      cases a : m.h j q with
      | false => exact ⟨(false,.h j q),by simp [lits],a⟩
      | true => exact ⟨(true,.h i q),by simp [lits],b q a⟩
  | pin s t =>
    exact ⟨(decide (t.val<s.val),.p (chain s) t.castSucc),by simp [lits],m.anchor s t⟩

theorem realize (m : Data) (rs : List Rule) (ok : rs.all valid = true) : FormulaSat (formula rs) := by
  refine ⟨fun n => atom m (unidx n),?_⟩
  intro clause mem
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp mem
  obtain ⟨l,hl,e⟩ := rule_sat m r ((List.all_eq_true.mp ok) r hr)
  exact ⟨enc l,List.mem_map.mpr ⟨l,hl,rfl⟩,(lit_mean m l).2 e⟩
end PEqualNP.Outside.L_meta_9750_aux.Ferrers
