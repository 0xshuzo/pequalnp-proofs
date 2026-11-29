import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_33659

def appendBit (a : Nat) (b : Bool) : Nat := 2*a+(if b then 1 else 0)
def lexvalue (xs : List Bool) : Nat := xs.foldl appendBit 0

theorem read_equal (xs ys : List Bool) (a b : Nat) (len : xs.length = ys.length)
    (eq : xs.foldl appendBit a = ys.foldl appendBit b) : a=b ∧ xs=ys := by
  induction xs generalizing ys a b with
  | nil =>
    cases ys with
    | nil => exact ⟨eq,rfl⟩
    | cons => simp at len
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      obtain ⟨headEq,rest⟩ := ih ys (appendBit a x) (appendBit b y) (by simpa using len) eq
      subst ys
      cases x <;> cases y <;> simp [appendBit] at headEq ⊢ <;> omega

theorem agree_on {α β : Type} (xs : List α) (f g : α → β) (same : xs.map f=xs.map g) :
    ∀ a ∈ xs, f a=g a := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨head,tail⟩ := List.cons.inj same
    intro b hb
    rcases List.mem_cons.mp hb with rfl|inTail
    · exact head
    · exact ih tail _ inTail

theorem mask_key_injective {α : Type} [DecidableEq α] (xs : List α) (A B : Finset α)
    (ha : A ⊆ xs.toFinset) (hb : B ⊆ xs.toFinset)
    (same : lexvalue (xs.map (fun i => decide (i∈A))) = lexvalue (xs.map (fun i => decide (i∈B)))) :
    A=B := by
  classical
  have codes := (read_equal _ _ 0 0 (by simp) same).2
  have bits := agree_on xs _ _ codes
  ext i
  by_cases h : i ∈ xs
  · have id := bits i h
    simpa using id
  · constructor
    · intro ia
      exact (h (List.mem_toFinset.mp (ha ia))).elim
    · intro ib
      exact (h (List.mem_toFinset.mp (hb ib))).elim

namespace Code
def header (n : Nat) := List.replicate n true ++ [false]

theorem header_split (a b : Nat) (xs ys : List Bool) (h : header a ++ xs = header b ++ ys) :
    a = b ∧ xs = ys := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa [header] using h
    | succ b => simp [header, List.replicate_succ] at h
  | succ a ih =>
    cases b with
    | zero => simp [header, List.replicate_succ] at h
    | succ b =>
      have e : header a ++ xs = header b ++ ys := by
        simpa [header, List.replicate_succ] using h
      obtain ⟨rfl,rfl⟩ := ih b e
      exact ⟨rfl,rfl⟩

theorem cut {α : Type} (a b u v : List α) (hl : a.length = b.length)
    (h : a ++ u = b ++ v) : a = b ∧ u = v := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons a as ih =>
    cases b with
    | nil => simp at hl
    | cons b bs =>
      obtain ⟨e, er⟩ := List.cons.inj h
      obtain ⟨e',e''⟩ := ih bs (by simpa using hl) er
      exact ⟨by rw [e,e'], e''⟩

theorem banks_split {α β : Type} (f : α → List β) (sz : Nat) (hl : ∀ a, (f a).length = sz)
    (inj : Function.Injective f) (xs ys : List α) (u v : List β) (hn : xs.length = ys.length)
    (h : xs.flatMap f ++ u = ys.flatMap f ++ v) : xs = ys ∧ u = v := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at hn
    | cons y ys =>
      simp only [List.flatMap_cons, List.append_assoc] at h
      obtain ⟨ef,er⟩ := cut _ _ _ _ ((hl x).trans (hl y).symm) h
      obtain ⟨ex,ev⟩ := ih ys (by simpa using hn) er
      exact ⟨by rw [inj ef,ex], ev⟩


def nr (k : Nat) (c : Bool) := if c then k+2 else k
def nc (k : Nat) (c : Bool) := if c then k+1 else k
abbrev Sample (k : Nat) (c : Bool) := (Fin (nr k c) → Bool) × (Fin (nc k c) → Bool)
def bank {k c} (r : Sample k c) := List.ofFn r.1 ++ List.ofFn r.2
def label {k c} (r : Sample k c × Bool) := bank r.1 ++ [r.2]
structure Request where
  w : Nat
  c : Bool
  k : Nat
  hard : List (Sample k c)
  soft : List (Sample k c × Bool)

def encode (s : Request) := header s.w ++ ([s.c] ++ header s.k ++ header s.hard.length ++
  s.hard.flatMap bank ++ header s.soft.length ++ s.soft.flatMap label)
theorem bank_inj (k c) : Function.Injective (@bank k c) := by
  intro x y h
  obtain ⟨l,r⟩ := cut _ _ _ _ (by simp) h
  exact Prod.ext (List.ofFn_inj.mp l) (List.ofFn_inj.mp r)
theorem label_inj (k c) : Function.Injective (@label k c) := by
  intro x y h
  obtain ⟨l,r⟩ := cut (bank x.1) (bank y.1) [x.2] [y.2] (by simp [bank]) h
  exact Prod.ext (bank_inj _ _ l) (List.cons.inj r).1

theorem separate (s t : Request) (u v : List Bool) (h : encode s ++ u = encode t ++ v) :
    s=t ∧ u=v := by
  rcases s with ⟨w,c,k,H,S⟩
  rcases t with ⟨q,d,l,J,F⟩
  simp only [encode,List.append_assoc] at h
  obtain ⟨ew,b⟩ := header_split w q _ _ h
  subst q
  simp only [List.cons_append,List.nil_append,List.cons.injEq] at b
  obtain ⟨ec,b0⟩ := b
  subst d
  obtain ⟨ek,b1⟩ := header_split k l _ _ b0
  subst l
  obtain ⟨lenH,b2⟩ := header_split H.length J.length _ _ b1
  obtain ⟨eqH,b3⟩ := banks_split (@bank k c) (nr k c+nc k c)
    (fun z => by simp [bank]) (bank_inj k c) H J _ _ lenH b2
  subst J
  obtain ⟨lenS,b4⟩ := header_split S.length F.length _ _ b3
  obtain ⟨eqS,uv⟩ := banks_split (@label k c) (nr k c+nc k c+1)
    (fun z => by simp [label,bank,Nat.add_assoc]) (label_inj k c) S F _ _ lenS b4
  subst F
  exact ⟨rfl,uv⟩

def bits (w n : Nat) := (List.range w).map fun h => n.testBit h

theorem bits_inj {w a b : Nat} (ha : a<2^w) (hb : b<2^w) (same : bits w a=bits w b) : a=b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<w
  · exact agree_on (List.range w) _ _ same i (List.mem_range.mpr hi)
  · have pow : 2^w ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha pow),Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb pow)]

noncomputable def unified (width : Nat → Nat) (out : Request → Nat → List Bool) (input : List Bool) : List Bool :=
  open Classical in
  if h : ∃ p : Request × Nat, p.2 < 2^(width p.1.k) ∧ encode p.1 ++ bits (width p.1.k) p.2 = input then
    out h.choose.1 h.choose.2
  else []

theorem unified_on (width : Nat → Nat) (out : Request → Nat → List Bool) (s : Request) (r : Nat)
    (bound : r < 2^(width s.k)) : unified width out (encode s ++ bits (width s.k) r) = out s r := by
  classical
  let input := encode s ++ bits (width s.k) r
  have h : ∃ p : Request × Nat, p.2 < 2^(width p.1.k) ∧ encode p.1 ++ bits (width p.1.k) p.2 = input :=
    ⟨(s,r),bound,rfl⟩
  have sep := separate h.choose.1 s _ _ h.choose_spec.2
  have sr := sep.1
  have sr' : h.choose.2 = r := by
    have valid := h.choose_spec.1
    have same := sep.2
    rw [sr] at valid same
    exact bits_inj valid bound same
  change unified width out input = out s r
  simp [unified,h,sr,sr']

end Code
end PEqualNP.Outside.L_meta_33659
