import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_3410.Writer
abbrev Word := List Bool
def un (n:ℕ):List Bool:=List.replicate n true
def pairB (a b:List Bool):List Bool:=un a.length++false :: (a++b)
def unpairB (s:List Bool):List Bool × List Bool :=
  (((s.dropWhile id).tail).take (s.takeWhile id).length,
   ((s.dropWhile id).tail).drop (s.takeWhile id).length)
theorem unpairB_pairB (a b:List Bool):unpairB (pairB a b)=(a,b):=by
  have h1:(pairB a b).takeWhile id=un a.length:=by
    simp [pairB,un]
  have h2:(pairB a b).dropWhile id=false :: (a++b):=by
    simp [pairB,un]
  simp [unpairB,h1,h2,un]
end Lib.Universal
end
section
namespace Lib.Universal
@[simp] theorem un_zero:un 0=[]:=rfl
@[simp] theorem un_length (n:ℕ):(un n).length=n:=List.length_replicate
def sel (f a b:List Bool):List Bool:=if f=[] then a else b

namespace Prefix

def ask (O : Word → Word) (x h p : Word) : Word := O (pairB (pairB x h) p)
def inc (O : Word → Word) (x h : Word) : Word :=
  sel (ask O x (true::h) []) h (true::h)
def putBit (O : Word → Word) (e p : Word) : Word :=
  sel (O (pairB e (p++[false])))
    (sel (O (pairB e (p++[true]))) p (p++[true])) (p++[false])
def pushState (f : Word → Word → Word) (s : Word) := pairB (unpairB s).1 (f (unpairB s).1 (unpairB s).2)
def runPrefix (f : Word → Word → Word) (env : Word) (k : ℕ) :=
  (unpairB ((pushState f)^[k] (pairB env []))).2
def score (O : Word → Word) (x : Word) := runPrefix (inc O) x x.length
def mask (O : Word → Word) (x : Word) := runPrefix (putBit O) (pairB x (score O x)) x.length
def result (O : Word → Word) (x : Word) :=
  sel (ask O x [] []) [false] ([true] ++ mask O x ++ score O x ++ [false])

theorem repeat_eq (f : Word → Word → Word) (env : Word) (k : ℕ) :
    runPrefix f env k = (f env)^[k] [] := by
  have I (n : ℕ) : (pushState f)^[n] (pairB env []) = pairB env ((f env)^[n] []) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply',ih,pushState,unpairB_pairB]
  simp only [runPrefix,I,unpairB_pairB]

def works {E : Type} (legal : E → Prop) (value : E → ℕ) (bits : E → Word) (k : ℕ) (p : Word) :=
  ∃ e, legal e ∧ k ≤ value e ∧ ∃ q, bits e = p++q

theorem score_eq {E : Type} {legal : E → Prop} {value : E → ℕ} {bits : E → Word}
    {O : Word → Word} {x : Word} {e : E} (live : legal e)
    (best : ∀ z, legal z → value z ≤ value e) (bound : value e ≤ x.length)
    (oracle : ∀ k p, ask O x (un k) p ≠ [] ↔ works legal value bits k p) :
    score O x = un (value e) := by
  have act (k : ℕ) : inc O x (un k) = if k < value e then un (k+1) else un k := by
    change sel (ask O x (un (k+1)) []) (un k) (un (k+1)) = _
    by_cases hr : k < value e
    · have yes := (oracle (k+1) []).mpr ⟨e,live,hr,bits e,rfl⟩
      simp only [sel,if_neg yes,if_pos hr]
    · have no : ask O x (un (k+1)) [] = [] := by
        by_contra hn
        obtain ⟨z,hz,sz,_⟩ := (oracle _ _).mp hn
        have := best z hz
        omega
      simp only [sel,if_pos no,if_neg hr]
  have loop (j : ℕ) : (inc O x)^[j] [] = un (min j (value e)) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',ih,act]
      split <;> congr 1 <;> omega
  simp only [score,repeat_eq,loop,Nat.min_eq_right bound]

theorem singleExtension {E : Type} {legal : E → Prop} {value : E → ℕ} {bits : E → Word}
    {k m : ℕ} (width : ∀ z, legal z → (bits z).length = m) {p : Word}
    (good : works legal value bits k p) (short : p.length<m) :
    works legal value bits k (p++[false]) ∨ works legal value bits k (p++[true]) := by
  obtain ⟨z,hz,sz,q,eq⟩ := good
  have len := width z hz
  rw [eq,List.length_append] at len
  cases q with
  | nil => simp only [List.length_nil,Nat.add_zero] at len; omega
  | cons b q =>
    cases b
    · exact Or.inl ⟨z,hz,sz,q,by simpa only [List.append_assoc,List.singleton_append] using eq⟩
    · exact Or.inr ⟨z,hz,sz,q,by simpa only [List.append_assoc,List.singleton_append] using eq⟩

theorem recoverBits {E : Type} {legal : E → Prop} {value : E → ℕ} {bits : E → Word}
    {O : Word → Word} {x : Word} {k m : ℕ} (width : ∀ z, legal z → (bits z).length=m)
    (limit : m ≤ x.length) (start : works legal value bits k [])
    (oracle : ∀ p, ask O x (un k) p ≠ [] ↔ works legal value bits k p) :
    ∃ z, legal z ∧ k ≤ value z ∧ runPrefix (putBit O) (pairB x (un k)) x.length = bits z := by
  classical
  let G := works legal value bits k
  let env := pairB x (un k)
  have oldlen {p : Word} (ok : G p) : p.length ≤ m := by
    obtain ⟨z,hz,_,q,eq⟩ := ok
    have := width z hz
    rw [eq,List.length_append] at this
    omega
  have step {p : Word} (ok : G p) : G (putBit O env p) ∧ (putBit O env p).length = min (p.length+1) m := by
    change G (sel (ask O x (un k) (p++[false])) (sel (ask O x (un k) (p++[true])) p (p++[true])) (p++[false])) ∧ _
    by_cases a : ask O x (un k) (p++[false]) = []
    · by_cases b : ask O x (un k) (p++[true]) = []
      · have ns : ¬p.length<m := by
          intro sm
          rcases singleExtension width ok sm with f | t
          · exact (oracle _).mpr f a
          · exact (oracle _).mpr t b
        have atmost := oldlen ok
        have eq : putBit O env p = p := by simp [putBit,env,ask,sel] at a b ⊢; simp_all
        change G (putBit O env p) ∧ _
        rw [eq]
        exact ⟨ok,by omega⟩
      · have hp := (oracle _).mp b
        have le := oldlen hp
        simp only [List.length_append,List.length_cons,List.length_nil] at le
        have eq : putBit O env p = p++[true] := by
          change sel (ask O x (un k) (p++[false])) (sel (ask O x (un k) (p++[true])) p (p++[true])) _ = _
          simp only [sel,if_pos a,if_neg b]
        change G (putBit O env p) ∧ _
        rw [eq]
        exact ⟨hp,by simp only [List.length_append,List.length_cons,List.length_nil]; omega⟩
    · have hp := (oracle _).mp a
      have le := oldlen hp
      simp only [List.length_append,List.length_cons,List.length_nil] at le
      have eq : putBit O env p = p++[false] := by
        change sel (ask O x (un k) (p++[false])) _ (p++[false]) = _
        simp only [sel,if_neg a]
      change G (putBit O env p) ∧ _
      rw [eq]
      exact ⟨hp,by simp only [List.length_append,List.length_cons,List.length_nil]; omega⟩
  have loop (j : ℕ) : G ((putBit O env)^[j] []) ∧ ((putBit O env)^[j] []).length = min j m := by
    induction j with
    | zero => exact ⟨start,by simp⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨good,ln⟩ := step ih.1
      refine ⟨good,?_⟩
      rw [ln,ih.2]
      omega
  obtain ⟨g,ln⟩ := loop x.length
  obtain ⟨z,hz,sz,q,eq⟩ := g
  have le := width z hz
  rw [eq,List.length_append,ln,Nat.min_eq_right limit] at le
  have nq : q=[] := List.length_eq_zero_iff.mp (by omega)
  subst q
  exact ⟨z,hz,sz,by simpa only [repeat_eq,List.append_nil,env] using eq.symm⟩

end Prefix
end PEqualNP.Outside.L_lib_3410.Writer
