import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card

namespace PEqualNP.Outside.L_lib_28526_aux

abbrev Lit := ℕ × Bool
abbrev Clause := List Lit
abbrev Step := ℕ × ℕ × ℕ

def Close (R : Finset Lit → Prop) : Prop :=
  ∀ (a b : Finset Lit) (x : ℕ), R a → R b → (x,true) ∈ a → (x,false) ∈ b →
    (¬ ∃ y : ℕ, (y,true) ∈ a.erase (x,true) ∪ b.erase (x,false) ∧
        (y,false) ∈ a.erase (x,true) ∪ b.erase (x,false)) →
    (a.erase (x,true) ∪ b.erase (x,false)).card ≤ 5 →
    R (a.erase (x,true) ∪ b.erase (x,false))

def cut (a b : Clause) (x : ℕ) : Clause :=
  ((a.filter (· != (x,true))) ++ (b.filter (· != (x,false)))).dedup

theorem cut_set (a b : Clause) (x : ℕ) :
    (cut a b x).toFinset = a.toFinset.erase (x,true) ∪ b.toFinset.erase (x,false) := by
  ext p
  simp [cut, and_comm]

def valid (a b c : Clause) (x : ℕ) : Prop :=
  (x,true) ∈ a ∧ (x,false) ∈ b ∧ c.length ≤ 5 ∧ ∀ p ∈ c, (p.1,!p.2) ∉ c

instance (a b c : Clause) (x : ℕ) : Decidable (valid a b c x) := by
  unfold valid
  infer_instance

def verify (bank : ℕ → Clause) (n : ℕ) : List Step → Bool
  | [] => true
  | (i,j,x) :: rest =>
    let a := bank i
    let b := bank j
    let d := bank n
    decide (i < n ∧ j < n ∧ valid a b d x ∧ cut a b x = d) &&
      verify bank (n+1) rest

theorem resolve (R : Finset Lit → Prop) (hr : Close R) (a b d : Clause) (x : ℕ)
    (ha : R a.toFinset) (hb : R b.toFinset)
    (ok : valid a b d x ∧ cut a b x = d) : R d.toFinset := by
  obtain ⟨⟨hp,hn,hw,ht⟩,rfl⟩ := ok
  rw [cut_set]
  apply hr _ _ x ha hb (by simpa using hp) (by simpa using hn)
  · rw [← cut_set]
    rintro ⟨y,h1,h2⟩
    exact ht (y,true) (by simpa using h1) (by simpa using h2)
  · rw [← cut_set]
    exact (List.toFinset_card_le _).trans hw

def Known (R : Finset Lit → Prop) (bank : ℕ → Clause) (n : ℕ) :=
  ∀ i < n, R (bank i).toFinset

theorem advance (R : Finset Lit → Prop) (hr : Close R) (bank : ℕ → Clause)
    (steps : List Step) (n : ℕ) (known : Known R bank n)
    (ok : verify bank n steps = true) : Known R bank (n + steps.length) := by
  induction steps generalizing n with
  | nil => exact known
  | cons step rest ih =>
    obtain ⟨i,j,x⟩ := step
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨hi,hj,hv⟩,ht⟩ := ok
    have next : Known R bank (n+1) := by
      intro k hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk | rfl
      · exact known k hk
      · exact resolve R hr _ _ _ x (known i hi) (known j hj) hv
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (n+1) next ht

def graph : List (List ℕ) :=
  (List.range (6 * 16)).map (fun v =>
    ((v / 16) * 16 + (v % 16 + 1) % 16) ::
      ((if (v % 16) % 2 = 0 ∧ v / 16 + 1 < 6 then [v + 16] else []) ++
       (if (v % 16) % 2 = 1 ∧ 1 ≤ v / 16 then [v - 16] else [])))

def row (v : ℕ) (s : Bool) : Clause := (v,!s) :: (graph.getD v []).map (fun y => (y,s))
def inputs : List Clause := [[(0,true)],[(1,false)]] ++
  (List.range graph.length).map (fun v => row v true) ++
  (List.range graph.length).map (fun v => row v false)

def table0 : Array Clause := #[
[(2,false)],
[(15,true)],
[(1,true),(16,true)],
[(16,true)],
[(3,false),(18,false)],
[(14,true),(30,false)],
[(30,false),(13,true)],
[(17,true),(32,true)],
[(17,false),(18,true)],
[(19,false),(34,false),(3,false)],
[(4,false),(19,true),(20,false)],
[(19,false),(20,true),(4,true)],
[(4,false),(5,true),(21,true),(36,true)],
[(6,false),(21,true),(22,false)],
[(21,false),(22,true),(6,true)],
[(6,false),(7,true),(23,true),(38,true)],
[(8,false),(23,true),(24,false)],
[(23,false),(24,true),(8,true)],
[(25,false),(40,false),(8,true),(9,false)],
[(10,false),(25,true),(26,false)],
[(25,false),(26,true),(10,true)],
[(27,false),(42,false),(10,true),(11,false)],
[(12,false),(27,true),(28,false)],
[(29,true),(30,false)]]
def table1 : Array Clause := #[
[(29,false),(13,true)],
[(29,false),(12,true),(28,false)],
[(28,false),(44,true),(13,true)],
[(31,true),(16,false)],
[(31,true)],
[(30,true),(46,false)],
[(46,false),(13,true)],
[(46,false),(29,true)],
[(17,true),(33,true),(48,true)],
[(33,false),(34,true),(18,true)],
[(18,false),(19,true),(35,true),(50,true)],
[(35,false),(36,true),(20,true),(3,true)],
[(20,false),(21,true),(37,true),(52,true)],
[(37,false),(38,true),(22,true),(5,true)],
[(22,false),(23,true),(39,true),(54,true)],
[(39,false),(40,true),(24,true),(7,true)],
[(24,false),(25,true),(41,true),(56,true)],
[(41,false),(42,true),(26,true),(9,true)],
[(26,false),(27,true),(43,true),(58,true)],
[(45,true),(46,false)],
[(45,false),(29,true)],
[(45,false),(13,true)],
[(45,false),(28,true),(44,false)],
[(44,false),(60,true),(29,true)]]
def table2 : Array Clause := #[
[(45,false),(12,true),(28,false)],
[(44,false),(60,true),(13,true)],
[(47,true),(32,false)],
[(49,false),(64,false),(32,true),(33,false)],
[(34,false),(17,false),(49,true),(50,false)],
[(51,false),(66,false),(34,true),(35,false)],
[(34,false),(35,true),(51,true),(66,true)],
[(36,false),(19,false),(51,true),(52,false)],
[(51,false),(52,true),(36,true),(19,true)],
[(53,false),(68,false),(36,true),(37,false)],
[(36,false),(37,true),(53,true),(68,true)],
[(38,false),(21,false),(53,true),(54,false)],
[(53,false),(54,true),(38,true),(21,true)],
[(55,false),(70,false),(38,true),(39,false)],
[(38,false),(39,true),(55,true),(70,true)],
[(40,false),(23,false),(55,true),(56,false)],
[(55,false),(56,true),(40,true),(23,true)],
[(57,false),(72,false),(40,true),(41,false)],
[(40,false),(41,true),(57,true),(72,true)],
[(42,false),(25,false),(57,true),(58,false)],
[(57,false),(58,true),(42,true),(25,true)],
[(59,false),(74,false),(42,true),(43,false)],
[(42,false),(43,true),(59,true),(74,true)],
[(61,false),(76,false),(44,true),(45,false)]]
def table3 : Array Clause := #[
[(46,false),(61,true),(62,false)],
[(61,false),(62,true),(29,true)],
[(61,false),(62,true),(13,true)],
[(63,false),(78,false),(46,true),(47,false)],
[(32,false),(63,true),(48,false)],
[(81,false),(64,true),(65,false)],
[(64,false),(65,true),(81,true)],
[(65,false),(66,true),(50,true),(33,true)],
[(83,false),(66,true),(67,false)],
[(66,false),(67,true),(83,true)],
[(67,false),(68,true),(52,true),(35,true)],
[(69,false),(84,false),(52,true),(53,false)],
[(85,false),(68,true),(69,false)],
[(68,false),(69,true),(85,true)],
[(69,false),(70,true),(54,true),(37,true)],
[(87,false),(70,true),(71,false)],
[(70,false),(71,true),(87,true)],
[(71,false),(72,true),(56,true),(39,true)],
[(89,false),(72,true),(73,false)],
[(56,false),(57,true),(73,true),(88,true)],
[(72,false),(73,true),(89,true)],
[(58,false),(41,false),(73,true),(74,false)],
[(73,false),(74,true),(58,true),(41,true)],
[(91,false),(74,true),(75,false)]]
def table4 : Array Clause := #[
[(74,false),(75,true),(91,true)],
[(75,false),(76,true),(60,true),(43,true)],
[(93,false),(76,true),(77,false)],
[(76,false),(77,true),(93,true)],
[(77,false),(78,true),(62,true),(45,true)],
[(95,false),(78,true),(79,false)],
[(78,false),(79,true),(95,true)],
[(79,false),(64,true),(48,true),(47,true)],
[(85,false),(86,true),(70,true),(53,true)],
[(87,false),(88,true),(72,true),(55,true)],
[(89,false),(90,true),(74,true),(57,true)],
[(91,false),(92,true),(76,true),(59,true)],
[(93,false),(94,true),(78,true),(61,true)],
[(64,false),(63,false),(95,true),(80,false)],
[(35,false),(50,false),(19,false),(3,false)],
[(4,false),(20,false),(35,true),(36,false)],
[(35,false),(36,true),(20,true),(4,true)],
[(6,false),(22,false),(37,true),(38,false)],
[(37,false),(38,true),(22,true),(6,true)],
[(39,false),(40,true),(24,true),(8,true)],
[(41,false),(42,true),(26,true),(10,true)],
[(44,false),(29,false),(12,true)],
[(44,true),(12,true),(28,false)],
[(17,true),(33,true),(49,true),(64,true)]]
def table5 : Array Clause := #[
[(49,false),(50,true),(34,true),(18,true)],
[(60,false),(45,false),(28,true)],
[(60,true),(28,true),(44,false)],
[(28,false),(60,true),(29,true)],
[(44,false),(29,true),(61,true),(76,true)],
[(28,false),(60,true),(13,true)],
[(77,false),(78,true),(62,true),(29,true)],
[(77,false),(78,true),(62,true),(13,true)],
[(50,false),(51,true),(67,true),(83,true)],
[(52,false),(53,true),(69,true),(85,true)],
[(54,false),(55,true),(71,true),(87,true)],
[(56,false),(57,true),(73,true),(89,true)],
[(58,false),(59,true),(75,true),(91,true)],
[(60,false),(61,true),(77,true),(93,true)],
[(62,false),(63,true),(79,true),(95,true)],
[(60,true),(44,false),(12,true)],
[(44,true),(28,false),(11,true)],
[(60,false),(45,false),(12,true)],
[(61,false),(76,false),(45,false),(28,true)],
[(60,true),(12,true),(28,false)],
[(28,false),(13,true),(61,true),(76,true)],
[(60,true),(44,false),(11,true)],
[(27,false),(44,true),(11,true)],
[(61,false),(76,false),(45,false),(12,true)]]
def table6 : Array Clause := #[
[(60,true),(27,true),(28,false)],
[(43,false),(44,true),(11,true)],
[(11,true),(43,true),(27,false)],
[(44,false),(60,true),(27,true)],
[(43,false),(60,true),(11,true)],
[(43,true),(27,false),(10,true),(26,false)],
[(26,false),(42,true),(11,true),(43,true)],
[(11,true),(27,false),(42,true),(58,false)],
[(43,false),(60,true),(27,true)],
[(59,false),(60,true),(11,true)],
[(11,true),(59,true),(43,false)],
[(59,false),(60,true),(27,true)],
[(27,true),(59,true),(43,false)],
[(75,false),(76,true),(60,true),(11,true)],
[(27,false),(11,true),(59,true)],
[(11,true),(43,false),(58,true),(74,false)],
[(11,true),(43,false),(75,true),(76,false)],
[(75,false),(76,true),(60,true),(27,true)],
[(59,true),(43,false),(26,true),(42,false)],
[(42,false),(58,true),(27,true),(59,true)],
[(27,true),(43,false),(58,true),(74,false)],
[(27,true),(43,false),(75,true),(76,false)],
[(26,false),(42,true),(11,true),(59,true)],
[(27,false),(11,true),(58,true),(74,false)]]
def table7 : Array Clause := #[
[(27,false),(11,true),(75,true),(76,false)],
[(4,false),(5,true),(21,true),(37,true),(52,true)],
[(59,true),(27,false),(42,false),(10,true)],
[(26,false),(58,true),(11,true),(43,true)],
[(51,false),(66,false),(35,false),(19,false),(3,false)],
[(4,false),(20,false),(36,false),(51,true),(52,false)],
[(6,false),(22,false),(38,false),(53,true),(54,false)],
[(11,true),(74,false),(42,true),(43,false)],
[(42,false),(74,true),(11,true),(59,true)],
[(42,false),(74,true),(27,true),(59,true)],
[(65,false),(66,true),(50,true),(34,true),(18,true)],
[(93,false),(94,true),(78,true),(62,true),(45,true)],
[(93,false),(94,true),(78,true),(62,true),(29,true)],
[(93,false),(94,true),(78,true),(62,true),(13,true)],
[(17,true),(33,true),(49,true),(65,true),(81,true)],
[(42,true),(43,true),(10,true),(26,false)],
[(58,true),(59,true),(26,true),(42,false)],
[(74,false),(11,true),(27,false),(42,true)],
[(58,true),(59,true),(42,false),(10,true)],
[(26,false),(11,true),(58,true),(74,false)],
[(26,false),(11,true),(74,false),(42,true)],
[(26,false),(74,true),(11,true),(59,true)],
[(10,true),(26,false),(42,true),(58,false)],
[(26,true),(42,false),(58,true),(74,false)]]
def table8 : Array Clause := #[
[(42,false),(10,true),(58,true),(74,false)],
[(58,true),(74,false),(10,true),(26,false)],
[(74,false),(42,true),(10,true),(26,false)],
[(26,false),(42,true),(58,false),(9,true)],
[(42,false),(58,true),(74,false),(9,true)],
[(58,true),(74,false),(26,false),(9,true)],
[(58,true),(74,false),(25,true),(26,false)],
[(74,false),(42,true),(26,false),(9,true)],
[(25,false),(42,true),(58,false),(9,true)],
[(25,false),(58,true),(74,false),(9,true)],
[(42,false),(58,true),(74,false),(25,true)],
[(25,false),(74,false),(42,true),(9,true)],
[(41,false),(74,false),(42,true),(9,true)],
[(58,false),(9,true),(41,true),(25,false)],
[(9,true),(25,false),(57,true),(58,false)],
[(41,false),(58,true),(74,false),(25,true)],
[(74,false),(9,true),(41,true),(25,false)],
[(41,false),(58,true),(74,false),(9,true)],
[(57,false),(9,true),(41,true),(25,false)],
[(74,false),(9,true),(25,false),(57,true)],
[(74,false),(25,true),(57,true),(41,false)],
[(25,true),(41,false),(73,true),(74,false)],
[(74,false),(9,true),(57,true),(41,false)],
[(57,false),(41,true),(25,false),(8,true),(24,false)]]
def table9 : Array Clause := #[
[(57,false),(9,true),(25,false),(40,true),(56,false)],
[(9,true),(25,false),(57,false),(72,false),(40,true)],
[(9,true),(25,false),(73,true),(74,false)],
[(73,false),(9,true),(25,false),(57,true)],
[(73,false),(25,true),(57,true),(41,false)],
[(73,false),(25,false),(57,true),(8,true),(24,false)],
[(73,false),(57,true),(25,false),(40,false),(8,true)],
[(72,false),(88,true),(9,true),(25,false),(57,true)],
[(56,false),(88,true),(9,true),(25,false),(57,true)],
[(73,false),(57,true),(41,false),(24,true),(40,false)],
[(40,false),(56,true),(73,false),(25,true),(57,true)],
[(24,false),(56,true),(73,false),(25,true),(57,true)],
[(33,true),(49,true),(65,true),(81,true),(18,true)],
[(40,true),(57,false),(41,true),(8,true),(24,false)],
[(88,true),(9,true),(25,false),(72,false),(40,true)],
[(88,true),(9,true),(25,false),(40,true),(56,false)],
[(56,true),(73,false),(57,true),(24,true),(40,false)],
[(56,true),(73,false),(57,true),(40,false),(8,true)],
[(56,true),(73,false),(57,true),(8,true),(24,false)],
[(49,true),(65,true),(81,true),(34,true),(18,true)],
[(57,false),(8,true),(24,false),(40,true),(56,false)],
[(24,false),(88,true),(9,true),(72,false),(40,true)],
[(24,false),(88,true),(9,true),(40,true),(56,false)],
[(73,false),(24,true),(40,false),(56,true),(72,false)]]
def table10 : Array Clause := #[
[(73,false),(40,false),(8,true),(56,true),(72,false)],
[(73,false),(8,true),(24,false),(56,true),(72,false)],
[(65,true),(81,true),(50,true),(34,true),(18,true)],
[(72,true),(8,true),(24,false),(40,true),(56,false)],
[(88,true),(72,false),(40,true),(8,true),(24,false)],
[(88,true),(40,true),(56,false),(8,true),(24,false)],
[(88,true),(24,true),(40,false),(56,true),(72,false)],
[(88,true),(40,false),(8,true),(56,true),(72,false)],
[(88,true),(8,true),(24,false),(56,true),(72,false)],
[(50,true),(34,true),(18,true),(82,true),(65,true)],
[(72,true),(24,false),(40,true),(56,false),(7,true)],
[(88,true),(72,false),(40,true),(24,false),(7,true)],
[(88,true),(40,true),(56,false),(24,false),(7,true)],
[(88,true),(40,false),(56,true),(72,false),(7,true)],
[(88,true),(24,false),(56,true),(72,false),(7,true)],
[(88,true),(56,true),(72,false),(23,true),(24,false)],
[(82,true),(66,true),(50,true),(34,true),(18,true)],
[(23,false),(72,true),(40,true),(56,false),(7,true)],
[(23,false),(88,true),(72,false),(40,true),(7,true)],
[(39,false),(88,true),(72,false),(40,true),(7,true)],
[(23,false),(88,true),(40,true),(56,false),(7,true)],
[(23,false),(88,true),(56,true),(72,false),(7,true)],
[(40,false),(88,true),(56,true),(72,false),(23,true)],
[(82,true),(66,true),(50,true),(34,true),(3,false)]]
def table11 : Array Clause := #[
[(82,true),(66,true),(50,true),(19,true),(34,true)],
[(72,true),(56,false),(7,true),(39,true),(23,false)],
[(88,true),(72,false),(7,true),(39,true),(23,false)],
[(39,false),(88,true),(56,true),(72,false),(7,true)],
[(88,true),(7,true),(23,false),(55,true),(56,false)],
[(39,false),(88,true),(56,true),(72,false),(23,true)],
[(82,true),(66,true),(50,true),(19,false),(3,false)],
[(82,true),(66,true),(3,false),(35,true),(50,true)],
[(82,true),(66,true),(19,true),(35,true),(50,true)],
[(55,false),(72,true),(7,true),(39,true),(23,false)],
[(71,false),(72,true),(7,true),(39,true),(23,false)],
[(88,true),(72,false),(7,true),(55,true),(39,false)],
[(72,false),(88,true),(7,true),(23,false),(55,true)],
[(88,true),(72,false),(23,true),(55,true),(39,false)],
[(82,true),(19,false),(3,false),(51,true),(66,true)],
[(82,true),(66,true),(35,false),(19,false),(3,false)],
[(82,true),(3,false),(35,true),(51,true),(66,true)],
[(82,true),(19,true),(35,true),(51,true),(66,true)],
[(7,true),(39,true),(23,false),(71,true),(55,false)],
[(71,false),(88,true),(7,true),(39,true),(23,false)],
[(71,false),(88,true),(7,true),(55,true),(39,false)],
[(71,false),(88,true),(7,true),(23,false),(55,true)],
[(71,false),(88,true),(23,true),(55,true),(39,false)],
[(19,false),(3,false),(51,true),(67,true),(82,true)]]
def table12 : Array Clause := #[
[(35,false),(19,false),(3,false),(67,true),(82,true)],
[(35,false),(19,false),(3,false),(66,true),(67,false)],
[(3,false),(35,true),(51,true),(67,true),(82,true)],
[(19,true),(35,true),(51,true),(67,true),(82,true)],
[(7,true),(39,true),(23,false),(87,true),(71,false)],
[(7,true),(55,true),(39,false),(87,true),(71,false)],
[(7,true),(23,false),(55,true),(87,true),(71,false)],
[(23,true),(55,true),(39,false),(87,true),(71,false)],
[(19,false),(3,false),(51,true),(67,true),(83,true)],
[(35,false),(19,false),(3,false),(67,true),(83,true)],
[(67,false),(51,false),(35,false),(19,false),(3,false)],
[(3,false),(35,true),(51,true),(67,true),(83,true)],
[(19,true),(35,true),(51,true),(67,true),(83,true)],
[(70,false),(7,true),(39,true),(23,false),(87,true)],
[(55,false),(7,true),(39,true),(23,false),(87,true)],
[(7,true),(39,true),(23,false),(70,true),(71,false)],
[(70,false),(7,true),(55,true),(39,false),(87,true)],
[(70,false),(7,true),(23,false),(55,true),(87,true)],
[(54,false),(7,true),(23,false),(55,true),(87,true)],
[(70,false),(23,true),(55,true),(39,false),(87,true)],
[(20,true),(19,false),(51,true),(67,true),(83,true)],
[(4,false),(35,false),(19,false),(67,true),(83,true)],
[(20,true),(35,false),(19,false),(67,true),(83,true)],
[(4,false),(67,false),(51,false),(35,false),(19,false)]]
def table13 : Array Clause := #[
[(20,true),(67,false),(51,false),(35,false),(19,false)],
[(4,false),(35,true),(51,true),(67,true),(83,true)],
[(55,false),(7,true),(39,true),(23,false),(70,true)],
[(7,true),(39,false),(87,true),(54,true),(70,false)],
[(7,true),(87,true),(70,false),(38,true),(39,false)],
[(7,true),(23,false),(87,true),(54,true),(70,false)],
[(54,false),(7,true),(39,true),(23,false),(87,true)],
[(23,true),(39,false),(87,true),(54,true),(70,false)],
[(35,true),(20,true),(51,true),(67,true),(83,true)],
[(20,false),(4,false),(35,false),(67,true),(83,true)],
[(36,true),(20,true),(35,false),(67,true),(83,true)],
[(20,false),(4,false),(67,false),(51,false),(35,false)],
[(36,true),(20,true),(67,false),(51,false),(35,false)],
[(4,false),(67,true),(83,true),(52,true),(35,true)],
[(54,false),(7,true),(39,true),(23,false),(70,true)],
[(38,false),(7,true),(87,true),(54,true),(70,false)],
[(23,false),(7,true),(87,true),(70,false),(38,true)],
[(7,true),(23,false),(87,true),(38,true),(54,false)],
[(38,false),(23,true),(87,true),(54,true),(70,false)],
[(22,false),(23,true),(87,true),(54,true),(70,false)],
[(20,true),(67,true),(83,true),(52,true),(35,true)],
[(36,false),(20,false),(4,false),(67,true),(83,true)],
[(52,true),(20,false),(4,false),(67,false),(51,false)],
[(36,false),(20,false),(4,false),(67,false),(51,false)]]
def table14 : Array Clause := #[
[(52,true),(36,true),(20,true),(67,false),(51,false)],
[(52,true),(20,false),(4,false),(67,true),(83,true)],
[(7,true),(23,false),(70,true),(38,true),(54,false)],
[(22,false),(7,true),(87,true),(70,false),(38,true)],
[(6,false),(7,true),(87,true),(70,false),(38,true)],
[(22,false),(7,true),(87,true),(38,true),(54,false)],
[(6,false),(7,true),(87,true),(38,true),(54,false)],
[(87,true),(54,true),(70,false),(22,true),(38,false)],
[(22,false),(7,true),(87,true),(54,true),(70,false)],
[(52,true),(36,true),(20,true),(67,true),(83,true)],
[(36,false),(20,false),(4,false),(84,true),(67,true)],
[(68,true),(52,true),(20,false),(4,false),(67,false)],
[(68,true),(36,false),(20,false),(4,false),(67,false)],
[(52,false),(36,false),(20,false),(4,false),(67,false)],
[(68,false),(36,false),(20,false),(4,false),(51,false)],
[(68,true),(52,true),(36,true),(20,true),(67,false)],
[(52,true),(20,false),(4,false),(84,true),(67,true)],
[(22,false),(7,true),(70,true),(38,true),(54,false)],
[(87,true),(70,false),(38,true),(6,true),(22,false)],
[(6,false),(7,true),(87,true),(54,true),(70,false)],
[(87,true),(38,true),(54,false),(6,true),(22,false)],
[(6,false),(7,true),(38,true),(54,false),(86,true)],
[(54,true),(70,false),(22,true),(38,false),(86,true)],
[(87,true),(54,true),(70,false),(6,true),(22,false)]]
def table15 : Array Clause := #[
[(52,true),(36,true),(20,true),(84,true),(67,true)],
[(84,true),(68,true),(36,false),(20,false),(4,false)],
[(84,true),(52,false),(36,false),(20,false),(4,false)],
[(52,false),(68,false),(36,false),(20,false),(4,false)],
[(84,true),(68,true),(52,true),(20,false),(4,false)],
[(70,true),(38,true),(54,false),(6,true),(22,false)],
[(70,false),(38,true),(6,true),(22,false),(86,true)],
[(6,false),(7,true),(54,true),(70,false),(86,true)],
[(38,true),(54,false),(6,true),(22,false),(86,true)],
[(38,false),(87,true),(54,true),(70,false),(6,true)],
[(54,true),(70,false),(6,true),(22,false),(86,true)],
[(84,true),(68,true),(52,true),(36,true),(20,true)],
[(5,false),(84,true),(68,true),(36,false),(20,false)],
[(5,false),(84,true),(52,false),(36,false),(20,false)],
[(5,true),(84,true),(52,false),(36,false),(4,false)],
[(5,false),(52,false),(68,false),(36,false),(20,false)],
[(5,false),(84,true),(68,true),(52,true),(20,false)],
[(5,true),(84,true),(68,true),(52,true),(4,false)],
[(70,true),(38,true),(54,false),(22,false),(5,true)],
[(70,false),(38,true),(22,false),(86,true),(5,true)],
[(38,true),(54,false),(22,false),(86,true),(5,true)],
[(38,false),(54,true),(70,false),(6,true),(86,true)],
[(54,true),(70,false),(22,false),(86,true),(5,true)],
[(54,true),(70,false),(86,true),(21,true),(22,false)]]
def table16 : Array Clause := #[
[(84,true),(68,true),(52,true),(20,true),(21,false)],
[(84,true),(68,true),(20,true),(37,true),(52,true)],
[(21,false),(5,false),(84,true),(68,true),(36,false)],
[(21,false),(5,false),(84,true),(52,false),(36,false)],
[(37,false),(5,true),(84,true),(52,false),(4,false)],
[(21,true),(5,true),(84,true),(52,false),(4,false)],
[(21,false),(5,false),(52,false),(68,false),(36,false)],
[(5,true),(84,true),(4,false),(53,true),(68,true)],
[(5,true),(84,true),(4,false),(52,true),(53,false)],
[(5,true),(52,true),(4,false),(69,true),(84,true)],
[(21,false),(70,true),(38,true),(54,false),(5,true)],
[(21,false),(70,false),(38,true),(86,true),(5,true)],
[(37,false),(70,false),(38,true),(86,true),(5,true)],
[(21,false),(38,true),(54,false),(86,true),(5,true)],
[(38,false),(54,true),(70,false),(86,true),(5,true)],
[(21,false),(54,true),(70,false),(86,true),(5,true)],
[(38,false),(54,true),(70,false),(86,true),(21,true)],
[(21,false),(5,false),(84,true),(68,true),(52,true)],
[(37,true),(5,false),(84,true),(68,true),(52,true)],
[(21,false),(5,false),(36,false),(68,true),(69,false)],
[(37,false),(21,false),(5,false),(84,true),(52,false)],
[(37,true),(21,true),(5,true),(84,true),(4,false)],
[(5,true),(4,false),(53,true),(69,true),(84,true)],
[(53,false),(37,false),(5,true),(84,true),(4,false)]]
def table17 : Array Clause := #[
[(69,true),(37,false),(5,true),(84,true),(4,false)],
[(70,true),(54,false),(5,true),(37,true),(21,false)],
[(70,false),(86,true),(5,true),(37,true),(21,false)],
[(86,true),(5,true),(21,false),(53,true),(54,false)],
[(37,false),(54,true),(70,false),(86,true),(5,true)],
[(37,false),(54,true),(70,false),(86,true),(21,true)],
[(21,false),(5,false),(84,true),(52,true),(53,false)],
[(21,false),(5,false),(52,true),(69,true),(84,true)],
[(37,true),(5,false),(84,true),(53,true),(68,true)],
[(69,false),(21,false),(5,false),(52,false),(36,false)],
[(37,true),(21,true),(5,true),(4,false),(85,true)],
[(5,true),(4,false),(53,true),(69,true),(85,true)],
[(53,false),(37,false),(5,true),(4,false),(85,true)],
[(69,true),(37,false),(5,true),(4,false),(85,true)],
[(53,false),(70,true),(5,true),(37,true),(21,false)],
[(69,false),(70,true),(5,true),(37,true),(21,false)],
[(70,false),(86,true),(5,true),(21,false),(53,true)],
[(70,false),(86,true),(5,true),(53,true),(37,false)],
[(70,false),(86,true),(21,true),(53,true),(37,false)],
[(21,false),(5,false),(69,false),(52,true),(53,false)],
[(69,true),(37,false),(21,false),(5,false),(84,true)],
[(37,true),(5,false),(53,true),(69,true),(84,true)],
[(37,false),(69,false),(21,false),(5,false),(52,false)],
[(5,true),(37,true),(21,false),(69,true),(53,false)]]
def table18 : Array Clause := #[
[(69,false),(86,true),(5,true),(37,true),(21,false)],
[(69,false),(86,true),(5,true),(21,false),(53,true)],
[(69,false),(86,true),(5,true),(53,true),(37,false)],
[(69,false),(86,true),(21,true),(53,true),(37,false)],
[(69,true),(37,false),(21,false),(5,false),(85,true)],
[(37,true),(5,false),(53,true),(69,true),(85,true)],
[(53,false),(37,false),(69,false),(21,false),(5,false)],
[(5,true),(37,true),(21,false),(85,true),(69,false)],
[(5,true),(21,false),(53,true),(85,true),(69,false)],
[(5,true),(53,true),(37,false),(85,true),(69,false)],
[(21,true),(53,true),(37,false),(85,true),(69,false)],
[(6,false),(69,true),(37,false),(21,false),(85,true)],
[(6,false),(37,true),(53,true),(69,true),(85,true)],
[(6,false),(53,false),(37,false),(69,false),(21,false)],
[(4,false),(5,true),(37,true),(85,true),(69,false)],
[(68,false),(5,true),(37,true),(21,false),(85,true)],
[(53,false),(5,true),(37,true),(21,false),(85,true)],
[(5,true),(37,true),(21,false),(68,true),(69,false)],
[(68,false),(5,true),(21,false),(53,true),(85,true)],
[(52,false),(5,true),(21,false),(53,true),(85,true)],
[(69,false),(37,false),(5,true),(4,false),(85,true)],
[(68,false),(5,true),(53,true),(37,false),(85,true)],
[(68,false),(21,true),(53,true),(37,false),(85,true)],
[(22,false),(6,false),(69,true),(37,false),(85,true)]]
def table19 : Array Clause := #[
[(6,false),(69,true),(85,true),(54,true),(37,true)],
[(22,false),(6,false),(53,false),(37,false),(69,false)],
[(4,false),(53,false),(5,true),(37,true),(85,true)],
[(53,false),(5,true),(37,true),(21,false),(68,true)],
[(5,true),(21,false),(85,true),(52,true),(68,false)],
[(52,false),(5,true),(37,true),(21,false),(85,true)],
[(69,false),(5,true),(4,false),(85,true)],
[(53,true),(5,true),(4,false),(85,true)],
[(37,false),(5,true),(4,false),(85,true)],
[(5,true),(85,true),(68,false),(36,true),(37,false)],
[(21,true),(37,false),(85,true),(52,true),(68,false)],
[(38,false),(22,false),(6,false),(69,true),(85,true)],
[(54,true),(22,false),(6,false),(69,true),(85,true)],
[(54,true),(22,false),(6,false),(53,false),(69,false)],
[(38,false),(22,false),(6,false),(53,false),(69,false)],
[(53,false),(5,true),(4,false),(85,true)],
[(5,true),(4,false),(85,true)],
[(5,true),(4,false),(84,true)],
[(52,false),(5,true),(37,true),(21,false),(68,true)],
[(5,true),(21,false),(85,true),(36,true),(52,false)],
[(21,false),(5,true),(85,true),(68,false),(36,true)],
[(36,false),(21,true),(85,true),(52,true),(68,false)],
[(20,false),(21,true),(85,true),(52,true),(68,false)],
[(38,false),(22,false),(6,false),(86,true),(69,true)]]
def table20 : Array Clause := #[
[(54,true),(22,false),(6,false),(86,true),(69,true)],
[(70,true),(54,true),(22,false),(6,false),(69,false)],
[(54,false),(38,false),(22,false),(6,false),(69,false)],
[(5,true),(21,false),(68,true),(36,true),(52,false)],
[(20,false),(5,true),(85,true),(36,true),(52,false)],
[(20,false),(5,true),(85,true),(68,false),(36,true)],
[(85,true),(52,true),(68,false),(20,true),(36,false)],
[(20,false),(5,true),(85,true),(52,true),(68,false)],
[(86,true),(70,true),(54,true),(22,false),(6,false)],
[(86,true),(54,false),(38,false),(22,false),(6,false)],
[(20,false),(5,true),(68,true),(36,true),(52,false)],
[(85,true),(36,true),(52,false),(4,true),(20,false)],
[(85,true),(68,false),(36,true),(4,true),(20,false)],
[(52,true),(68,false),(20,true),(36,false),(84,true)],
[(85,true),(52,true),(68,false),(4,true),(20,false)],
[(7,true),(86,true),(70,true),(54,true),(6,false)],
[(7,true),(86,true),(54,false),(38,false),(6,false)],
[(68,true),(36,true),(52,false),(4,true),(20,false)],
[(36,true),(52,false),(4,true),(20,false),(84,true)],
[(68,false),(36,true),(4,true),(20,false),(84,true)],
[(36,false),(85,true),(52,true),(68,false),(4,true)],
[(52,true),(68,false),(4,true),(20,false),(84,true)],
[(6,false),(7,true),(54,true),(86,true)],
[(6,false),(7,true),(38,true),(86,true)]]
def table21 : Array Clause := #[
[(7,true),(86,true),(54,false),(6,false)],
[(7,true),(86,true),(6,false)],
[(68,true),(36,true),(52,false),(20,false),(3,true)],
[(36,true),(52,false),(20,false),(84,true),(3,true)],
[(68,false),(36,true),(20,false),(84,true),(3,true)],
[(36,false),(52,true),(68,false),(4,true),(84,true)],
[(52,true),(68,false),(20,false),(84,true),(3,true)],
[(52,true),(68,false),(84,true),(19,true),(20,false)],
[(19,false),(68,true),(36,true),(52,false),(3,true)],
[(19,false),(36,true),(52,false),(84,true),(3,true)],
[(19,false),(68,false),(36,true),(84,true),(3,true)],
[(35,false),(68,false),(36,true),(84,true),(3,true)],
[(36,false),(52,true),(68,false),(84,true),(3,true)],
[(19,false),(52,true),(68,false),(84,true),(3,true)],
[(36,false),(52,true),(68,false),(84,true),(19,true)],
[(68,true),(52,false),(3,true),(35,true),(19,false)],
[(84,true),(3,true),(19,false),(51,true),(52,false)],
[(68,false),(84,true),(3,true),(35,true),(19,false)],
[(35,false),(52,true),(68,false),(84,true),(3,true)],
[(35,false),(52,true),(68,false),(84,true),(19,true)],
[(51,false),(68,true),(3,true),(35,true),(19,false)],
[(67,false),(68,true),(3,true),(35,true),(19,false)],
[(68,false),(84,true),(3,true),(19,false),(51,true)],
[(68,false),(84,true),(3,true),(51,true),(35,false)]]
def table22 : Array Clause := #[
[(68,false),(84,true),(19,true),(51,true),(35,false)],
[(3,true),(35,true),(19,false),(67,true),(51,false)],
[(67,false),(84,true),(3,true),(35,true),(19,false)],
[(67,false),(84,true),(3,true),(19,false),(51,true)],
[(67,false),(84,true),(3,true),(51,true),(35,false)],
[(67,false),(84,true),(19,true),(51,true),(35,false)],
[(35,true),(19,false),(67,true),(51,false),(18,false)],
[(3,true),(35,true),(19,false),(83,true),(67,false)],
[(3,true),(19,false),(51,true),(83,true),(67,false)],
[(3,true),(51,true),(35,false),(83,true),(67,false)],
[(19,true),(51,true),(35,false),(83,true),(67,false)],
[(34,true),(35,true),(67,true),(51,false),(18,false)],
[(35,true),(19,false),(83,true),(67,false),(18,false)],
[(51,true),(83,true),(67,false),(19,false),(34,false)],
[(51,true),(35,false),(83,true),(67,false),(18,false)],
[(66,false),(19,true),(51,true),(35,false),(83,true)],
[(67,true),(51,false),(18,false),(34,true),(50,false)],
[(34,true),(35,true),(83,true),(67,false),(18,false)],
[(50,true),(35,true),(83,true),(67,false),(18,false)],
[(66,false),(51,true),(83,true),(19,false),(34,false)],
[(66,false),(51,true),(35,false),(83,true),(18,false)],
[(19,true),(35,false),(83,true),(50,true),(66,false)],
[(66,true),(67,true),(18,false),(34,true),(50,false)],
[(83,true),(67,true),(18,false),(34,true),(50,false)]]
def table23 : Array Clause := #[
[(83,true),(67,false),(18,false),(34,true),(50,false)],
[(66,false),(50,true),(35,true),(83,true),(18,false)],
[(83,true),(19,false),(34,false),(50,true),(66,false)],
[(35,false),(83,true),(18,false),(50,true),(66,false)],
[(34,false),(19,true),(83,true),(50,true),(66,false)],
[(18,false),(34,true),(50,false),(66,true),(82,false)],
[(83,true),(18,false),(34,true),(50,false)],
[(18,false),(34,true),(50,false),(82,true)],
[(17,false),(34,true),(50,false),(82,true)],
[(50,false),(82,true),(33,true),(17,false)],
[(82,true),(17,false),(49,true),(50,false)],
[(49,false),(82,true),(33,true),(17,false)],
[(83,true),(18,false),(50,true),(66,false)],
[(66,false),(83,true),(18,false),(34,true)],
[(18,false),(50,true),(66,false),(82,true)],
[(66,false),(18,false),(34,true),(82,true)],
[(17,false),(50,true),(66,false),(82,true)],
[(33,false),(66,false),(34,true),(82,true)],
[(66,false),(82,true),(17,false),(49,true)],
[(65,false),(82,true),(17,false),(49,true)],
[(65,false),(82,true),(33,true),(17,false)],
[(17,false),(49,true),(81,true),(65,false)],
[(33,true),(17,false),(81,true),(65,false)],
[(32,true),(49,true),(81,true),(65,false)]]
def table24 : Array Clause := #[
[(32,true),(33,true),(81,true),(65,false)],
[(48,true),(33,true),(81,true),(65,false)],
[(64,false),(32,true),(49,true),(81,true)],
[(81,true),(65,false),(32,true),(48,false)],
[(64,false),(32,true),(33,true),(81,true)],
[(81,true),(64,false),(32,true),(33,false)],
[(32,true),(48,false),(64,true),(65,false)],
[(81,true),(64,false),(32,true)],
[(64,false),(32,true),(80,true)],
[(64,false),(80,true),(47,true)],
[(64,false),(80,true),(63,true),(48,false)],
[(64,false),(47,true),(95,true),(79,false)],
[(47,true),(64,false),(63,false),(95,true)],
[(83,true),(34,false),(50,true),(66,false)],
[(34,false),(50,true),(66,false),(82,true)],
[(33,false),(50,true),(66,false),(82,true)],
[(66,false),(82,true),(49,true),(33,false)],
[(65,false),(82,true),(49,true),(33,false)],
[(49,true),(33,false),(81,true),(65,false)],
[(48,true),(49,true),(81,true),(65,false)],
[(81,true),(65,false),(48,true),(64,false)],
[(81,true),(48,true),(64,false)],
[(48,true),(64,false),(80,true)],
[(64,false),(80,true),(63,true)]]
def table25 : Array Clause := #[
[(79,false),(80,true),(63,true)],
[(63,true),(95,true),(79,false)],
[(78,false),(63,true),(95,true)],
[(62,false),(63,true),(95,true)],
[(95,true),(62,true),(78,false)],
[(95,true),(78,false),(46,true),(47,false)],
[(62,true),(78,false),(94,true)],
[(78,false),(94,true),(61,true),(45,false)],
[(78,false),(94,true),(46,false),(61,true)],
[(77,false),(45,true),(62,true),(94,true)],
[(77,false),(29,true),(62,true),(94,true)],
[(77,false),(13,true),(62,true),(94,true)],
[(93,false),(45,true),(62,true),(94,true)],
[(93,false),(29,true),(62,true),(94,true)],
[(93,false),(13,true),(62,true),(94,true)],
[(77,false),(94,true),(61,true),(45,false)],
[(61,true),(45,false),(93,true),(77,false)],
[(76,false),(61,true),(45,false),(93,true)],
[(93,true),(76,false),(44,true),(45,false)],
[(93,true),(76,false),(45,false),(28,true)],
[(93,true),(76,false),(45,false),(12,true)],
[(18,false),(34,true),(50,false),(66,true)],
[(17,false),(34,true),(50,false),(66,true)],
[(50,false),(66,true),(33,true),(17,false)]]
def table26 : Array Clause := #[
[(49,false),(66,true),(33,true),(17,false)],
[(33,true),(17,false),(65,true),(49,false)],
[(32,true),(33,true),(65,true),(49,false)],
[(65,true),(49,false),(32,true),(48,false)],
[(64,true),(65,true),(32,true),(48,false)],
[(32,true),(48,false),(64,true)],
[(48,false),(64,true),(47,true)],
[(63,false),(64,true),(47,true)],
[(79,false),(64,true),(47,true)],
[(47,true),(79,true),(63,false)],
[(47,true),(63,false),(95,true)],
[(47,true),(95,true),(79,false)],
[(78,false),(47,true),(95,true)],
[(62,false),(47,true),(95,true)],
[(47,true),(78,true),(79,false)],
[(95,true),(78,false),(46,true)],
[(95,true),(46,true),(62,false)],
[(63,false),(47,true),(78,true)],
[(78,false),(46,true),(94,true)],
[(46,true),(62,false),(94,true)],
[(62,false),(47,true),(78,true)],
[(78,false),(94,true),(61,true)],
[(62,false),(94,true),(13,true)],
[(62,false),(94,true),(29,true)]]
def table27 : Array Clause := #[
[(62,false),(94,true),(45,true)],
[(78,true),(46,true),(62,false)],
[(77,false),(94,true),(61,true)],
[(93,false),(94,true),(61,true)],
[(77,false),(94,true),(13,true)],
[(93,false),(94,true),(13,true)],
[(77,false),(94,true),(29,true)],
[(93,false),(94,true),(29,true)],
[(77,false),(94,true),(45,true)],
[(93,false),(94,true),(45,true)],
[(78,true),(62,false),(13,true)],
[(78,true),(62,false),(29,true)],
[(78,true),(62,false),(45,true)],
[(61,true),(93,true),(77,false)],
[(13,true),(93,true),(77,false)],
[(29,true),(93,true),(77,false)],
[(45,true),(93,true),(77,false)],
[(61,false),(78,true),(13,true)],
[(61,false),(78,true),(29,true)],
[(61,false),(78,true),(45,true)],
[(76,false),(61,true),(93,true)],
[(60,false),(61,true),(93,true)],
[(13,true),(77,false),(92,true)],
[(13,true),(76,true),(77,false)]]
def table28 : Array Clause := #[
[(29,true),(77,false),(92,true)],
[(29,true),(76,true),(77,false)],
[(76,false),(45,true),(93,true)],
[(45,true),(77,false),(92,true)],
[(45,true),(76,true),(77,false)],
[(13,true),(77,true),(61,false)],
[(29,true),(77,true),(61,false)],
[(45,true),(77,true),(61,false)],
[(93,true),(60,true),(76,false)],
[(60,false),(61,true),(92,true)],
[(93,true),(76,false),(44,true)],
[(93,true),(76,false),(28,true)],
[(93,true),(76,false),(12,true)],
[(61,false),(13,true),(93,true)],
[(61,false),(13,true),(92,true)],
[(61,false),(13,true),(76,true)],
[(61,false),(29,true),(93,true)],
[(61,false),(29,true),(92,true)],
[(61,false),(29,true),(76,true)],
[(61,false),(45,true),(93,true)],
[(61,false),(45,true),(92,true)],
[(61,false),(45,true),(76,true)],
[(60,true),(76,false),(92,true)],
[(76,false),(44,true),(92,true)]]
def table29 : Array Clause := #[
[(76,false),(28,true),(92,true)],
[(76,false),(12,true),(92,true)],
[(60,false),(13,true),(93,true)],
[(60,false),(13,true),(92,true)],
[(28,false),(13,true),(76,true)],
[(60,false),(29,true),(93,true)],
[(60,false),(29,true),(92,true)],
[(44,false),(29,true),(76,true)],
[(60,false),(45,true),(93,true)],
[(60,false),(45,true),(92,true)],
[(60,false),(45,true),(76,true)],
[(76,false),(92,true),(11,true)],
[(28,false),(13,true),(93,true)],
[(28,false),(13,true),(92,true)],
[(76,true),(12,true),(28,false)],
[(44,false),(29,true),(93,true)],
[(44,false),(29,true),(92,true)],
[(76,true),(28,true),(44,false)],
[(76,true),(44,false),(12,true)],
[(92,true),(44,true),(60,false)],
[(76,true),(44,true),(60,false)],
[(76,true),(60,false),(28,true)],
[(76,true),(60,false),(12,true)],
[(92,true),(12,true),(28,false)]]
def table30 : Array Clause := #[
[(76,true),(28,false),(11,true)],
[(76,true),(27,true),(28,false)],
[(92,true),(28,true),(44,false)],
[(76,true),(44,false),(11,true)],
[(76,true),(60,false),(11,true)],
[(92,true),(27,true),(28,false)],
[(27,false),(76,true),(11,true)],
[(44,false),(76,true),(27,true)],
[(60,false),(76,true),(27,true)],
[(43,false),(76,true),(11,true)],
[(59,false),(76,true),(11,true)],
[(75,false),(76,true),(11,true)],
[(76,false),(92,true),(27,true)],
[(44,false),(92,true),(27,true)],
[(27,false),(11,true),(75,true)],
[(76,true),(43,true),(44,false)],
[(43,false),(76,true),(27,true)],
[(59,false),(76,true),(27,true)],
[(75,false),(76,true),(27,true)],
[(11,true),(43,false),(75,true)],
[(11,true),(75,true),(59,false)],
[(75,false),(92,true),(11,true)],
[(92,true),(43,true),(44,false)],
[(60,false),(76,true),(43,true)]]
def table31 : Array Clause := #[
[(27,true),(43,false),(75,true)],
[(27,true),(75,true),(59,false)],
[(75,false),(92,true),(27,true)],
[(91,false),(92,true),(11,true)],
[(11,true),(91,true),(75,false)],
[(76,false),(92,true),(43,true)],
[(60,false),(92,true),(43,true)],
[(59,false),(76,true),(43,true)],
[(75,false),(76,true),(43,true)],
[(91,false),(92,true),(27,true)],
[(27,true),(91,true),(75,false)],
[(74,false),(11,true),(91,true)],
[(11,true),(74,true),(75,false)],
[(92,true),(59,true),(60,false)],
[(43,true),(75,true),(59,false)],
[(75,false),(92,true),(43,true)],
[(74,false),(27,true),(91,true)],
[(27,true),(74,true),(75,false)],
[(74,false),(11,true),(90,true)],
[(27,false),(11,true),(74,true)],
[(43,false),(11,true),(74,true)],
[(59,false),(11,true),(74,true)],
[(76,false),(92,true),(59,true)],
[(91,false),(92,true),(43,true)]]
def table32 : Array Clause := #[
[(43,true),(91,true),(75,false)],
[(74,false),(27,true),(90,true)],
[(43,false),(27,true),(74,true)],
[(59,false),(27,true),(74,true)],
[(11,true),(27,false),(42,true)],
[(11,true),(43,false),(58,true)],
[(26,false),(11,true),(74,true)],
[(75,false),(92,true),(59,true)],
[(91,false),(92,true),(59,true)],
[(74,false),(43,true),(91,true)],
[(59,false),(43,true),(91,true)],
[(43,true),(74,true),(75,false)],
[(27,true),(43,false),(58,true)],
[(42,false),(27,true),(74,true)],
[(26,false),(11,true),(42,true)],
[(26,false),(11,true),(58,true)],
[(74,true),(10,true),(26,false)],
[(26,false),(11,true),(91,true)],
[(26,false),(11,true),(90,true)],
[(59,true),(91,true),(75,false)],
[(74,false),(43,true),(90,true)],
[(59,false),(43,true),(74,true)],
[(42,false),(27,true),(58,true)],
[(74,true),(26,true),(42,false)]]
def table33 : Array Clause := #[
[(42,false),(27,true),(91,true)],
[(42,false),(27,true),(90,true)],
[(42,true),(10,true),(26,false)],
[(58,true),(10,true),(26,false)],
[(74,true),(26,false),(9,true)],
[(74,true),(25,true),(26,false)],
[(90,true),(10,true),(26,false)],
[(74,false),(59,true),(91,true)],
[(58,false),(59,true),(91,true)],
[(58,false),(43,true),(74,true)],
[(58,true),(26,true),(42,false)],
[(42,false),(74,true),(10,true)],
[(90,true),(26,true),(42,false)],
[(42,true),(26,false),(9,true)],
[(41,false),(42,true),(10,true)],
[(58,true),(26,false),(9,true)],
[(58,true),(25,true),(26,false)],
[(25,false),(74,true),(9,true)],
[(42,false),(74,true),(9,true)],
[(42,false),(74,true),(25,true)],
[(90,true),(26,false),(9,true)],
[(90,true),(25,true),(26,false)],
[(91,true),(58,true),(74,false)],
[(58,false),(43,true),(91,true)]]
def table34 : Array Clause := #[
[(74,true),(42,true),(58,false)],
[(58,false),(43,true),(90,true)],
[(42,false),(90,true),(10,true)],
[(41,false),(42,true),(9,true)],
[(41,false),(74,true),(10,true)],
[(42,false),(58,true),(9,true)],
[(42,false),(58,true),(25,true)],
[(9,true),(41,true),(25,false)],
[(9,true),(25,false),(57,true)],
[(9,true),(25,false),(73,true)],
[(74,true),(41,true),(42,false)],
[(41,false),(74,true),(25,true)],
[(42,false),(90,true),(9,true)],
[(42,false),(90,true),(25,true)],
[(58,true),(74,false),(90,true)],
[(58,false),(74,true),(9,true)],
[(58,false),(74,true),(25,true)],
[(90,true),(42,true),(58,false)],
[(41,false),(74,true),(9,true)],
[(41,false),(58,true),(9,true)],
[(57,false),(58,true),(25,true)],
[(58,false),(74,true),(41,true)],
[(25,true),(57,true),(41,false)],
[(25,true),(41,false),(73,true)]]
def table35 : Array Clause := #[
[(90,true),(41,true),(42,false)],
[(58,false),(90,true),(10,true)],
[(58,false),(90,true),(9,true)],
[(58,false),(90,true),(25,true)],
[(74,false),(90,true),(42,true)],
[(9,true),(57,true),(41,false)],
[(57,false),(58,true),(9,true)],
[(57,false),(74,true),(25,true)],
[(57,false),(74,true),(41,true)],
[(73,false),(74,true),(41,true)],
[(58,false),(90,true),(41,true)],
[(74,false),(90,true),(10,true)],
[(74,false),(90,true),(9,true)],
[(74,false),(90,true),(25,true)],
[(74,false),(90,true),(41,true)],
[(57,false),(74,true),(9,true)],
[(73,false),(74,true),(25,true)],
[(25,true),(73,true),(57,false)],
[(41,true),(73,true),(57,false)],
[(73,false),(74,true),(10,true)],
[(73,false),(74,true),(9,true)],
[(90,true),(57,true),(58,false)],
[(73,false),(90,true),(41,true)],
[(9,true),(73,true),(57,false)]]
def table36 : Array Clause := #[
[(73,false),(90,true),(25,true)],
[(73,false),(90,true),(10,true)],
[(73,false),(90,true),(9,true)],
[(74,false),(90,true),(57,true)],
[(89,false),(90,true),(41,true)],
[(41,true),(89,true),(73,false)],
[(89,false),(90,true),(25,true)],
[(25,true),(89,true),(73,false)],
[(89,false),(90,true),(10,true)],
[(9,true),(89,true),(73,false)],
[(73,false),(90,true),(57,true)],
[(89,false),(90,true),(57,true)],
[(72,false),(41,true),(89,true)],
[(57,false),(41,true),(89,true)],
[(41,true),(72,true),(73,false)],
[(72,false),(25,true),(89,true)],
[(25,true),(72,true),(73,false)],
[(72,false),(9,true),(89,true)],
[(9,true),(72,true),(73,false)],
[(57,true),(89,true),(73,false)],
[(72,false),(41,true),(88,true)],
[(57,false),(41,true),(72,true)],
[(72,false),(25,true),(88,true)],
[(41,false),(25,true),(72,true)]]
def table37 : Array Clause := #[
[(57,false),(25,true),(72,true)],
[(72,false),(9,true),(88,true)],
[(25,false),(9,true),(72,true)],
[(57,false),(9,true),(72,true)],
[(72,false),(57,true),(89,true)],
[(56,false),(57,true),(89,true)],
[(56,false),(41,true),(72,true)],
[(40,false),(41,true),(72,true)],
[(25,true),(56,true),(57,false)],
[(9,true),(56,true),(57,false)],
[(89,true),(56,true),(72,false)],
[(56,false),(41,true),(89,true)],
[(72,true),(40,true),(56,false)],
[(56,false),(41,true),(88,true)],
[(40,false),(25,true),(72,true)],
[(41,false),(25,true),(56,true)],
[(25,false),(9,true),(56,true)],
[(41,false),(9,true),(56,true)],
[(56,true),(72,false),(88,true)],
[(88,true),(40,true),(56,false)],
[(72,true),(24,true),(40,false)],
[(24,false),(25,true),(72,true)],
[(40,false),(25,true),(89,true)],
[(40,false),(25,true),(88,true)]]
def table38 : Array Clause := #[
[(40,false),(25,true),(56,true)],
[(24,false),(25,true),(56,true)],
[(9,true),(40,true),(41,false)],
[(72,false),(88,true),(40,true)],
[(56,false),(72,true),(24,true)],
[(24,false),(9,true),(72,true)],
[(88,true),(24,true),(40,false)],
[(56,true),(24,true),(40,false)],
[(24,false),(9,true),(56,true)],
[(25,false),(9,true),(40,true)],
[(72,true),(8,true),(24,false)],
[(8,false),(9,true),(72,true)],
[(24,false),(9,true),(88,true)],
[(72,false),(88,true),(24,true)],
[(56,true),(8,true),(24,false)],
[(24,false),(9,true),(40,true)],
[(72,true),(24,false),(7,true)],
[(72,true),(23,true),(24,false)],
[(40,false),(72,true),(8,true)],
[(8,false),(9,true),(88,true)],
[(88,true),(8,true),(24,false)],
[(56,true),(24,false),(7,true)],
[(56,true),(23,true),(24,false)],
[(40,true),(8,true),(24,false)]]
def table39 : Array Clause := #[
[(23,false),(72,true),(7,true)],
[(56,false),(72,true),(7,true)],
[(40,false),(72,true),(23,true)],
[(56,false),(72,true),(23,true)],
[(88,true),(24,false),(7,true)],
[(88,true),(23,true),(24,false)],
[(72,false),(88,true),(8,true)],
[(23,false),(56,true),(7,true)],
[(40,false),(56,true),(23,true)],
[(40,true),(24,false),(7,true)],
[(39,false),(40,true),(8,true)],
[(72,true),(39,true),(40,false)],
[(39,false),(72,true),(23,true)],
[(72,false),(88,true),(7,true)],
[(40,false),(88,true),(23,true)],
[(72,false),(88,true),(23,true)],
[(39,false),(56,true),(23,true)],
[(55,false),(56,true),(23,true)],
[(23,false),(40,true),(7,true)],
[(39,false),(72,true),(8,true)],
[(56,false),(72,true),(39,true)],
[(39,false),(72,true),(7,true)],
[(88,true),(39,true),(40,false)],
[(39,false),(56,true),(7,true)]]
def table40 : Array Clause := #[
[(23,true),(55,true),(39,false)],
[(55,false),(56,true),(7,true)],
[(55,false),(72,true),(23,true)],
[(7,true),(39,true),(23,false)],
[(55,false),(72,true),(39,true)],
[(71,false),(72,true),(39,true)],
[(56,false),(88,true),(39,true)],
[(72,false),(88,true),(39,true)],
[(7,true),(55,true),(39,false)],
[(55,false),(72,true),(7,true)],
[(71,false),(72,true),(23,true)],
[(23,true),(71,true),(55,false)],
[(39,true),(71,true),(55,false)],
[(71,false),(72,true),(8,true)],
[(71,false),(72,true),(7,true)],
[(88,true),(55,true),(56,false)],
[(71,false),(88,true),(39,true)],
[(23,false),(7,true),(55,true)],
[(7,true),(71,true),(55,false)],
[(71,false),(88,true),(23,true)],
[(39,false),(23,true),(71,true)],
[(71,false),(88,true),(8,true)],
[(71,false),(88,true),(7,true)],
[(72,false),(88,true),(55,true)]]
def table41 : Array Clause := #[
[(87,false),(88,true),(39,true)],
[(39,true),(87,true),(71,false)],
[(23,false),(7,true),(71,true)],
[(87,false),(88,true),(23,true)],
[(23,true),(87,true),(71,false)],
[(87,false),(88,true),(8,true)],
[(7,true),(87,true),(71,false)],
[(71,false),(88,true),(55,true)],
[(87,false),(88,true),(55,true)],
[(70,false),(39,true),(87,true)],
[(55,false),(39,true),(87,true)],
[(39,true),(70,true),(71,false)],
[(70,false),(23,true),(87,true)],
[(23,true),(70,true),(71,false)],
[(70,false),(7,true),(87,true)],
[(7,true),(70,true),(71,false)],
[(55,true),(87,true),(71,false)],
[(70,false),(39,true),(86,true)],
[(55,false),(39,true),(70,true)],
[(70,false),(23,true),(86,true)],
[(55,false),(23,true),(70,true)],
[(39,false),(23,true),(70,true)],
[(70,false),(7,true),(86,true)],
[(55,false),(7,true),(70,true)]]
def table42 : Array Clause := #[
[(23,false),(7,true),(70,true)],
[(70,false),(55,true),(87,true)],
[(54,false),(55,true),(87,true)],
[(54,false),(39,true),(70,true)],
[(38,false),(39,true),(70,true)],
[(23,true),(54,true),(55,false)],
[(7,true),(54,true),(55,false)],
[(87,true),(54,true),(70,false)],
[(54,false),(39,true),(87,true)],
[(70,true),(38,true),(54,false)],
[(54,false),(39,true),(86,true)],
[(38,false),(23,true),(70,true)],
[(39,false),(23,true),(54,true)],
[(39,false),(7,true),(54,true)],
[(23,false),(7,true),(54,true)],
[(54,true),(70,false),(86,true)],
[(86,true),(38,true),(54,false)],
[(70,true),(22,true),(38,false)],
[(22,false),(23,true),(70,true)],
[(38,false),(23,true),(87,true)],
[(38,false),(23,true),(86,true)],
[(38,false),(23,true),(54,true)],
[(22,false),(23,true),(54,true)],
[(7,true),(38,true),(39,false)]]
def table43 : Array Clause := #[
[(70,false),(86,true),(38,true)],
[(54,false),(70,true),(22,true)],
[(22,false),(7,true),(70,true)],
[(86,true),(22,true),(38,false)],
[(54,true),(22,true),(38,false)],
[(22,false),(7,true),(54,true)],
[(23,false),(7,true),(38,true)],
[(70,true),(6,true),(22,false)],
[(22,false),(7,true),(86,true)],
[(70,false),(86,true),(22,true)],
[(54,true),(6,true),(22,false)],
[(22,false),(7,true),(38,true)],
[(70,true),(22,false),(5,true)],
[(70,true),(21,true),(22,false)],
[(38,false),(70,true),(6,true)],
[(86,true),(6,true),(22,false)],
[(54,true),(22,false),(5,true)],
[(54,true),(21,true),(22,false)],
[(38,true),(6,true),(22,false)],
[(21,false),(70,true),(5,true)],
[(54,false),(70,true),(5,true)],
[(38,false),(70,true),(21,true)],
[(54,false),(70,true),(21,true)],
[(86,true),(22,false),(5,true)]]
def table44 : Array Clause := #[
[(86,true),(21,true),(22,false)],
[(70,false),(86,true),(6,true)],
[(21,false),(54,true),(5,true)],
[(38,false),(54,true),(21,true)],
[(38,true),(22,false),(5,true)],
[(37,false),(38,true),(6,true)],
[(70,true),(37,true),(38,false)],
[(37,false),(70,true),(21,true)],
[(70,false),(86,true),(5,true)],
[(38,false),(86,true),(21,true)],
[(70,false),(86,true),(21,true)],
[(37,false),(54,true),(21,true)],
[(53,false),(54,true),(21,true)],
[(21,false),(38,true),(5,true)],
[(37,false),(70,true),(6,true)],
[(54,false),(70,true),(37,true)],
[(37,false),(70,true),(5,true)],
[(86,true),(37,true),(38,false)],
[(37,false),(54,true),(5,true)],
[(21,true),(53,true),(37,false)],
[(53,false),(54,true),(5,true)],
[(53,false),(70,true),(21,true)],
[(5,true),(37,true),(21,false)],
[(53,false),(70,true),(37,true)]]
def table45 : Array Clause := #[
[(69,false),(70,true),(37,true)],
[(54,false),(86,true),(37,true)],
[(70,false),(86,true),(37,true)],
[(5,true),(53,true),(37,false)],
[(53,false),(70,true),(5,true)],
[(69,false),(70,true),(21,true)],
[(21,true),(69,true),(53,false)],
[(37,true),(69,true),(53,false)],
[(69,false),(70,true),(6,true)],
[(69,false),(70,true),(5,true)],
[(86,true),(53,true),(54,false)],
[(69,false),(86,true),(37,true)],
[(21,false),(5,true),(53,true)],
[(5,true),(69,true),(53,false)],
[(69,false),(86,true),(21,true)],
[(37,false),(21,true),(69,true)],
[(69,false),(86,true),(6,true)],
[(69,false),(86,true),(5,true)],
[(70,false),(86,true),(53,true)],
[(85,false),(86,true),(37,true)],
[(37,true),(85,true),(69,false)],
[(21,false),(5,true),(69,true)],
[(85,false),(86,true),(21,true)],
[(21,true),(85,true),(69,false)]]
def table46 : Array Clause := #[
[(85,false),(86,true),(6,true)],
[(5,true),(85,true),(69,false)],
[(69,false),(86,true),(53,true)],
[(85,false),(86,true),(53,true)],
[(68,false),(37,true),(85,true)],
[(53,false),(37,true),(85,true)],
[(37,true),(68,true),(69,false)],
[(68,false),(21,true),(85,true)],
[(21,true),(68,true),(69,false)],
[(68,false),(5,true),(85,true)],
[(5,true),(68,true),(69,false)],
[(53,true),(85,true),(69,false)],
[(68,false),(37,true),(84,true)],
[(53,false),(37,true),(68,true)],
[(68,false),(21,true),(84,true)],
[(53,false),(21,true),(68,true)],
[(37,false),(21,true),(68,true)],
[(68,false),(5,true),(84,true)],
[(53,false),(5,true),(68,true)],
[(21,false),(5,true),(68,true)],
[(68,false),(53,true),(85,true)],
[(52,false),(53,true),(85,true)],
[(52,false),(37,true),(68,true)],
[(36,false),(37,true),(68,true)]]
def table47 : Array Clause := #[
[(21,true),(52,true),(53,false)],
[(5,true),(52,true),(53,false)],
[(85,true),(52,true),(68,false)],
[(52,false),(37,true),(85,true)],
[(68,true),(36,true),(52,false)],
[(52,false),(37,true),(84,true)],
[(36,false),(21,true),(68,true)],
[(37,false),(21,true),(52,true)],
[(37,false),(5,true),(52,true)],
[(21,false),(5,true),(52,true)],
[(52,true),(68,false),(84,true)],
[(84,true),(36,true),(52,false)],
[(68,true),(20,true),(36,false)],
[(20,false),(21,true),(68,true)],
[(36,false),(21,true),(85,true)],
[(36,false),(21,true),(84,true)],
[(36,false),(21,true),(52,true)],
[(20,false),(21,true),(52,true)],
[(5,true),(36,true),(37,false)],
[(68,false),(84,true),(36,true)],
[(52,false),(68,true),(20,true)],
[(20,false),(5,true),(68,true)],
[(84,true),(20,true),(36,false)],
[(52,true),(20,true),(36,false)]]
def table48 : Array Clause := #[
[(20,false),(5,true),(52,true)],
[(21,false),(5,true),(36,true)],
[(68,true),(4,true),(20,false)],
[(20,false),(5,true),(84,true)],
[(68,false),(84,true),(20,true)],
[(52,true),(4,true),(20,false)],
[(20,false),(5,true),(36,true)],
[(68,true),(20,false),(3,true)],
[(68,true),(19,true),(20,false)],
[(36,false),(68,true),(4,true)],
[(84,true),(4,true),(20,false)],
[(52,true),(20,false),(3,true)],
[(52,true),(19,true),(20,false)],
[(36,true),(4,true),(20,false)],
[(19,false),(68,true),(3,true)],
[(52,false),(68,true),(3,true)],
[(36,false),(68,true),(19,true)],
[(52,false),(68,true),(19,true)],
[(84,true),(20,false),(3,true)],
[(84,true),(19,true),(20,false)],
[(68,false),(84,true),(4,true)],
[(19,false),(52,true),(3,true)],
[(36,false),(52,true),(19,true)],
[(36,true),(20,false),(3,true)]]
def table49 : Array Clause := #[
[(35,false),(36,true),(4,true)],
[(68,true),(35,true),(36,false)],
[(35,false),(68,true),(19,true)],
[(68,false),(84,true),(3,true)],
[(36,false),(84,true),(19,true)],
[(68,false),(84,true),(19,true)],
[(35,false),(52,true),(19,true)],
[(51,false),(52,true),(19,true)],
[(19,false),(36,true),(3,true)],
[(35,false),(68,true),(4,true)],
[(52,false),(68,true),(35,true)],
[(35,false),(68,true),(3,true)],
[(84,true),(35,true),(36,false)],
[(35,false),(52,true),(3,true)],
[(19,true),(51,true),(35,false)],
[(51,false),(52,true),(3,true)],
[(51,false),(68,true),(19,true)],
[(3,true),(35,true),(19,false)],
[(51,false),(68,true),(35,true)],
[(67,false),(68,true),(35,true)],
[(52,false),(84,true),(35,true)],
[(68,false),(84,true),(35,true)],
[(3,true),(51,true),(35,false)],
[(51,false),(68,true),(3,true)]]
def table50 : Array Clause := #[
[(67,false),(68,true),(19,true)],
[(19,true),(67,true),(51,false)],
[(35,true),(19,false),(18,false)],
[(35,true),(67,true),(51,false)],
[(67,false),(68,true),(4,true)],
[(67,false),(68,true),(3,true)],
[(84,true),(51,true),(52,false)],
[(67,false),(84,true),(35,true)],
[(51,true),(35,false),(18,false)],
[(19,false),(3,true),(51,true)],
[(3,true),(67,true),(51,false)],
[(67,false),(84,true),(19,true)],
[(34,true),(35,true),(18,false)],
[(50,true),(35,true),(18,false)],
[(67,false),(84,true),(4,true)],
[(67,false),(84,true),(3,true)],
[(68,false),(84,true),(51,true)],
[(83,false),(84,true),(35,true)],
[(35,true),(83,true),(67,false)],
[(51,true),(19,false),(34,false)],
[(67,true),(51,false),(18,false)],
[(19,false),(3,true),(67,true)],
[(19,true),(83,true),(67,false)],
[(18,false),(34,true),(50,false)]]
def table51 : Array Clause := #[
[(50,true),(51,true),(18,false)],
[(83,false),(84,true),(4,true)],
[(4,true),(83,true),(67,false)],
[(3,true),(83,true),(67,false)],
[(67,false),(84,true),(51,true)],
[(66,false),(35,true),(83,true)],
[(35,true),(66,true),(67,false)],
[(35,false),(51,true),(34,false)],
[(66,false),(19,true),(83,true)],
[(19,true),(66,true),(67,false)],
[(17,false),(34,true),(50,false)],
[(18,false),(51,true),(66,true)],
[(18,false),(50,true),(66,false)],
[(83,true),(67,false),(18,false)],
[(19,false),(3,true),(83,true)],
[(51,true),(83,true),(67,false)],
[(66,false),(35,true),(82,true)],
[(51,false),(35,true),(66,true)],
[(50,true),(51,true),(34,false)],
[(66,true),(51,true),(34,false)],
[(51,false),(19,true),(66,true)],
[(50,false),(33,true),(17,false)],
[(17,false),(49,true),(50,false)],
[(66,true),(67,true),(18,false)]]
def table52 : Array Clause := #[
[(17,false),(50,true),(66,false)],
[(66,false),(18,false),(34,true)],
[(66,false),(83,true),(18,false)],
[(18,false),(66,true),(67,false)],
[(83,true),(19,false),(34,false)],
[(66,false),(51,true),(83,true)],
[(50,false),(35,true),(66,true)],
[(34,false),(50,true),(66,false)],
[(34,false),(19,true),(66,true)],
[(18,false),(66,true)],
[(17,false),(66,true)],
[(19,false),(34,false),(66,true)],
[(18,false),(34,true)],
[(83,true),(18,false)],
[(17,false),(65,true),(49,false)],
[(17,false),(50,true)],
[(33,false),(34,true)],
[(18,false),(82,true)],
[(33,true),(17,false)],
[(17,false),(49,true)],
[(17,false),(82,true)],
[(32,true),(33,true)],
[(48,true),(33,true)],
[(17,false),(81,true),(65,false)]]
def table53 : Array Clause := #[
[(32,true),(48,false)],
[(63,true),(48,false)],
[(66,false),(83,true),(34,false)],
[(83,true),(50,true),(66,false)],
[(66,true),(34,true),(50,false)],
[(34,false),(66,true)],
[(34,false),(50,true)],
[(33,false),(50,true)],
[(49,false),(50,true)],
[(49,true),(33,false)],
[(48,true),(49,true)],
[(49,true),(64,true)],
[(48,true),(64,false)],
[(64,false),(32,true)],
[(64,false),(63,true)],
[(79,true),(64,false)],
[(17,false),(65,true)],
[(17,false),(81,true)],
[(32,true),(81,true)],
[(32,true),(80,true)],
[(83,true),(34,false)],
[(34,false),(82,true)],
[(33,false),(82,true)],
[(50,false),(66,true)]]
def table54 : Array Clause := #[
[(49,false),(66,true)],
[(65,false),(66,true)],
[(65,true),(49,false)],
[(64,true),(65,true)],
[(65,true),(81,true)],
[(64,true),(80,false)],
[(81,false),(64,true)],
[(81,true),(82,false)],
[(82,true),(65,true)],
[(80,false),(32,true)],
[(80,false),(79,true)],
[(81,false),(48,true)],
[(33,false),(81,true)],
[(82,true),(66,true)],
[(32,true)],
[(47,true)],
[(46,true),(62,false)],
[(95,true),(80,false)],
[(95,false),(79,true)],
[(48,true),(81,true)],
[(67,true),(82,true)],
[(35,true),(82,true)],
[(66,true),(83,true)],
[(66,true),(67,false)]]
def table55 : Array Clause := #[
[(62,false),(13,true)],
[(62,false),(29,true)],
[(62,false),(45,true)],
[(61,true),(62,false)],
[(95,false),(78,true)],
[(48,true)],
[(63,true)],
[(62,true),(78,false)],
[(67,true),(83,true)],
[(35,true),(83,true)],
[(83,true),(50,true)],
[(94,false),(78,true)],
[(78,false),(13,true)],
[(78,false),(29,true)],
[(78,false),(45,true)],
[(78,false),(61,true)],
[(4,true),(83,true)],
[(84,true),(67,true)],
[(84,true),(35,true)],
[(50,true),(82,true)],
[(94,false),(13,true)],
[(94,false),(29,true)],
[(94,false),(45,true)],
[(77,true),(78,false)]]
def table56 : Array Clause := #[
[(94,false),(61,true)],
[(84,true),(4,true)],
[(50,true),(81,true)],
[(93,false),(13,true)],
[(93,false),(29,true)],
[(93,false),(45,true)],
[(94,false),(77,true)],
[(93,false),(61,true)],
[(5,true),(84,true)],
[(28,false),(13,true)],
[(44,false),(29,true)],
[(60,false),(45,true)],
[(93,true),(94,false)],
[(93,false),(77,true)],
[(76,false),(61,true)],
[(5,true),(85,true)],
[(12,true),(28,false)],
[(28,true),(44,false)],
[(44,true),(60,false)],
[(60,false),(28,true)],
[(60,false),(12,true)],
[(93,false),(76,true)],
[(60,true),(76,false)],
[(85,true),(6,true)]]
def table57 : Array Clause := #[
[(27,true),(28,false)],
[(60,false),(11,true)],
[(92,false),(76,true)],
[(76,false),(44,true)],
[(86,true),(6,true)],
[(44,false),(27,true)],
[(60,false),(27,true)],
[(76,false),(11,true)],
[(92,false),(60,true)],
[(92,false),(44,true)],
[(7,true),(86,true)],
[(6,true),(87,true)],
[(43,true),(44,false)],
[(92,false),(11,true)],
[(92,false),(27,true)],
[(7,true),(87,true)],
[(60,false),(43,true)],
[(92,false),(43,true)],
[(91,false),(11,true)],
[(91,false),(27,true)],
[(87,true),(8,true)],
[(59,true),(60,false)],
[(91,false),(43,true)],
[(26,false),(11,true)]]
def table58 : Array Clause := #[
[(42,false),(27,true)],
[(88,true),(8,true)],
[(76,false),(59,true)],
[(92,false),(59,true)],
[(58,false),(43,true)],
[(10,true),(26,false)],
[(26,true),(42,false)],
[(9,true),(88,true)],
[(8,true),(89,true)],
[(75,true),(76,false)],
[(91,false),(59,true)],
[(42,true),(58,false)],
[(25,true),(26,false)],
[(42,false),(10,true)],
[(9,true),(89,true)],
[(92,false),(75,true)],
[(74,false),(59,true)],
[(58,false),(26,true)],
[(42,false),(25,true)],
[(58,false),(10,true)],
[(89,true),(10,true)],
[(91,true),(92,false)],
[(91,false),(75,true)],
[(58,true),(74,false)]]
def table59 : Array Clause := #[
[(58,false),(25,true)],
[(41,true),(42,false)],
[(90,true),(10,true)],
[(91,false),(74,true)],
[(74,false),(42,true)],
[(74,false),(10,true)],
[(74,false),(25,true)],
[(58,false),(41,true)],
[(10,true),(91,true)],
[(91,false),(58,true)],
[(90,false),(74,true)],
[(74,false),(41,true)],
[(91,false),(10,true)],
[(57,true),(58,false)],
[(90,false),(58,true)],
[(90,false),(25,true)],
[(90,false),(41,true)],
[(10,true)],
[(9,true)],
[(8,true),(24,false)],
[(74,false),(57,true)],
[(90,false),(57,true)],
[(89,false),(25,true)],
[(89,false),(41,true)]]
def table60 : Array Clause := #[
[(23,true),(24,false)],
[(73,true),(74,false)],
[(89,false),(57,true)],
[(40,false),(25,true)],
[(56,false),(41,true)],
[(90,false),(73,true)],
[(72,false),(57,true)],
[(24,true),(40,false)],
[(40,true),(56,false)],
[(89,true),(90,false)],
[(89,false),(73,true)],
[(56,true),(72,false)],
[(40,false),(8,true)],
[(40,false),(23,true)],
[(89,false),(72,true)],
[(72,false),(40,true)],
[(39,true),(40,false)],
[(89,false),(56,true)],
[(88,false),(72,true)],
[(8,true),(72,true)],
[(72,false),(8,true)],
[(72,false),(23,true)],
[(56,false),(39,true)],
[(72,false),(39,true)]]
def table61 : Array Clause := #[
[(88,false),(56,true)],
[(8,true)],
[(7,true)],
[(6,true),(22,false)],
[(88,false),(23,true)],
[(55,true),(56,false)],
[(88,false),(39,true)],
[(21,true),(22,false)],
[(87,false),(23,true)],
[(72,false),(55,true)],
[(88,false),(55,true)],
[(87,false),(39,true)],
[(38,false),(23,true)],
[(71,true),(72,false)],
[(87,false),(55,true)],
[(54,false),(39,true)],
[(22,true),(38,false)],
[(88,false),(71,true)],
[(70,false),(55,true)],
[(38,true),(54,false)],
[(38,false),(6,true)],
[(38,false),(21,true)],
[(87,true),(88,false)],
[(87,false),(71,true)]]
def table62 : Array Clause := #[
[(54,true),(70,false)],
[(54,false),(6,true)],
[(37,true),(38,false)],
[(54,false),(21,true)],
[(87,false),(70,true)],
[(70,false),(38,true)],
[(70,false),(6,true)],
[(54,false),(37,true)],
[(70,false),(21,true)],
[(87,false),(54,true)],
[(86,false),(70,true)],
[(6,true),(70,true)],
[(70,false),(37,true)],
[(53,true),(54,false)],
[(86,false),(54,true)],
[(86,false),(21,true)],
[(6,true)],
[(5,true)],
[(4,true),(20,false)],
[(86,false),(37,true)],
[(70,false),(53,true)],
[(86,false),(53,true)],
[(85,false),(21,true)],
[(20,false),(3,true)]]
def table63 : Array Clause := #[
[(19,true),(20,false)],
[(85,false),(37,true)],
[(69,true),(70,false)],
[(85,false),(53,true)],
[(36,false),(21,true)],
[(19,false),(3,true)],
[(52,false),(37,true)],
[(86,false),(69,true)],
[(68,false),(53,true)],
[(20,true),(36,false)],
[(19,false),(34,false)],
[(36,true),(52,false)],
[(85,true),(86,false)],
[(85,false),(69,true)],
[(52,true),(68,false)],
[(36,false),(19,true)],
[(85,false),(68,true)],
[(68,false),(36,true)],
[(35,true),(36,false)],
[(35,false),(19,true)],
[(85,false),(52,true)],
[(84,false),(68,true)],
[(52,false),(35,true)],
[(68,false),(35,true)]]
def table64 : Array Clause := #[
[(35,false),(34,false)],
[(67,true),(68,true)],
[(35,true),(68,true)],
[(51,true),(52,false)],
[(50,false),(35,false)],
[(67,true),(51,false)],
[(35,true)],
[(50,false)],
[(81,true)],
[(51,false),(66,false)],
[(80,true)],
[(95,true)],
[(94,true)],
[(93,true)],
[(92,true)],
[(91,true)],
[(90,true)],
[(89,true)],
[(88,true)],
[(87,true)],
[(86,true)],
[(85,true)],
[(52,true)],
[(51,true)]]
def table65 : Array Clause := #[
[(67,true)],
[(66,true)],
[(66,false)],
[]]
def tables : Array (Array Clause) := #[table0,table1,table2,table3,table4,table5,table6,table7,table8,table9,table10,table11,table12,table13,table14,table15,table16,table17,table18,table19,table20,table21,table22,table23,table24,table25,table26,table27,table28,table29,table30,table31,table32,table33,table34,table35,table36,table37,table38,table39,table40,table41,table42,table43,table44,table45,table46,table47,table48,table49,table50,table51,table52,table53,table54,table55,table56,table57,table58,table59,table60,table61,table62,table63,table64,table65]
def bank (i : ℕ) : Clause :=
  if i < 194 then inputs.getD i [] else
    ((tables[(i-194)/24]?).getD #[])[(i-194)%24]?.getD []

def batch0 : List Step := [(99,1,1), (0,113,0), (0,2,0), (196,1,1), (100,194,2), (195,112,15), (199,111,14), (197,18,16), (19,1,1), (116,198,18), (101,117,3), (21,5,3), (6,22,20), (103,119,5), (23,7,5), (8,24,22), (105,121,7), (25,9,7), (122,106,24), (107,123,9), (27,11,9), (124,108,26), (109,125,11), (200,127,13), (31,200,30), (218,110,13), (30,218,29), (195,129,15), (197,221,16), (222,128,31), (223,200,30), (223,217,30)]
theorem checked0 : verify bank 194 batch0 = true := by decide +kernel
def batch1 : List Step := [(201,34,32), (35,202,17), (20,36,34), (37,21,19), (22,38,36), (39,23,21), (24,40,38), (41,25,23), (26,42,40), (43,27,25), (28,44,42), (225,143,29), (47,225,46), (238,218,29), (238,126,29), (46,238,45), (239,110,13), (46,239,45), (222,145,31), (146,130,48), (131,147,33), (148,132,50), (36,52,50), (133,149,35), (53,37,35), (150,134,52), (38,54,52), (135,151,37), (55,39,37), (152,136,54), (40,56,54), (137,153,39)]
theorem checked1 : verify bank 226 batch1 = true := by decide +kernel
def batch2 : List Step := [(57,41,39), (154,138,56), (42,58,56), (139,155,41), (59,43,41), (156,140,58), (44,60,58), (158,142,60), (237,159,45), (63,238,45), (63,239,45), (160,144,62), (244,161,47), (178,162,80), (66,82,80), (67,51,49), (180,164,82), (68,84,82), (69,53,51), (166,150,68), (182,166,84), (70,86,84), (71,55,53), (184,168,86), (72,88,86), (73,57,55), (186,170,88), (58,74,72), (74,90,88), (155,171,57), (75,59,57), (188,172,90)]
theorem checked2 : verify bank 258 batch2 = true := by decide +kernel
def batch3 : List Step := [(76,92,90), (77,61,59), (190,174,92), (78,94,92), (79,63,61), (192,176,94), (80,96,94), (81,65,63), (87,71,69), (89,73,71), (91,75,73), (93,77,75), (95,79,77), (177,193,79), (132,203,34), (204,133,19), (37,205,19), (207,135,21), (39,208,21), (41,211,23), (43,214,25), (126,219,28), (30,219,29), (226,50,48), (51,227,33), (142,240,44), (46,240,45), (30,241,44), (241,62,60), (220,243,44), (79,267,61), (79,268,61)]
theorem checked3 : verify bank 290 batch3 = true := by decide +kernel
def batch4 : List Step := [(52,275,66), (54,279,68), (56,282,70), (58,286,72), (60,290,74), (62,293,76), (64,296,78), (241,311,29), (312,109,12), (315,242,28), (158,315,60), (317,219,29), (319,62,60), (329,109,12), (29,330,28), (158,331,60), (333,216,12), (45,336,27), (336,141,44), (316,338,28), (339,335,44), (340,108,11), (28,340,27), (340,140,43), (45,341,44), (61,342,43), (342,157,60), (61,346,43), (346,157,60), (77,347,59), (340,348,43), (348,156,59)]
theorem checked4 : verify bank 322 batch4 = true := by decide +kernel
def batch5 : List Step := [(348,173,59), (77,349,59), (350,124,27), (44,350,43), (350,156,59), (350,173,59), (28,352,27), (352,156,59), (352,173,59), (206,38,36), (352,215,11), (236,340,27), (247,203,34), (204,249,19), (207,253,21), (348,263,59), (264,348,43), (264,350,43), (273,227,33), (95,294,77), (302,267,61), (302,268,61), (313,272,64), (28,343,27), (44,356,43), (361,345,58), (357,364,27), (365,353,43), (344,369,43), (360,370,42), (377,140,43), (378,156,59)]
theorem checked5 : verify bank 354 batch5 = true := by decide +kernel
def batch6 : List Step := [(380,156,59), (381,108,11), (382,108,11), (384,107,10), (386,107,10), (387,107,10), (387,213,10), (388,107,10), (27,389,26), (27,391,26), (385,392,26), (27,393,26), (235,393,26), (394,139,42), (394,261,42), (43,396,42), (397,139,42), (398,390,42), (59,399,58), (395,400,58), (401,155,58), (401,287,58), (403,155,58), (404,106,9), (404,138,41), (404,259,41), (405,171,57), (75,405,74), (75,406,74), (413,106,9), (413,212,9), (74,413,73)]
theorem checked6 : verify bank 386 batch6 = true := by decide +kernel
def batch7 : List Step := [(285,413,73), (414,122,25), (42,414,41), (234,414,41), (376,202,17), (26,409,25), (417,411,57), (418,410,57), (42,419,41), (420,416,25), (421,415,25), (422,227,33), (423,138,41), (26,424,25), (26,425,25), (426,154,57), (427,154,57), (428,154,57), (429,314,49), (58,430,57), (431,106,9), (432,106,9), (74,433,73), (74,434,73), (74,435,73), (436,83,81), (437,105,8), (438,105,8), (439,105,8), (441,105,8), (442,105,8), (442,210,8)]
theorem checked7 : verify bank 418 batch7 = true := by decide +kernel
def batch8 : List Step := [(443,372,65), (25,444,24), (25,445,24), (233,445,24), (25,446,24), (25,448,24), (440,449,24), (450,198,18), (450,20,18), (451,137,40), (452,137,40), (453,447,40), (454,257,40), (41,456,40), (457,203,34), (457,36,34), (458,36,34), (57,459,56), (283,459,56), (461,153,56), (455,462,56), (463,153,56), (464,52,50), (464,304,50), (465,52,50), (466,52,50), (467,169,72), (468,460,72), (73,469,72), (73,470,72), (73,471,72), (472,68,66)]
theorem checked8 : verify bank 450 batch8 = true := by decide +kernel
def batch9 : List Step := [(473,68,66), (473,164,82), (474,68,66), (475,68,66), (477,185,88), (478,185,88), (479,185,88), (480,185,88), (481,84,82), (482,84,82), (483,366,66), (484,84,82), (485,84,82), (282,486,71), (476,486,71), (486,281,87), (282,487,71), (282,488,71), (324,488,71), (282,489,71), (21,490,3), (101,491,3), (21,491,3), (101,492,3), (21,492,3), (101,493,3), (476,497,71), (498,152,55), (498,255,55), (499,152,55), (500,496,55), (501,152,55)]
theorem checked9 : verify bank 482 batch9 = true := by decide +kernel
def batch10 : List Step := [(494,502,19), (204,503,19), (37,504,19), (204,505,19), (37,506,19), (507,53,51), (56,508,55), (40,509,39), (495,510,39), (512,136,39), (40,513,39), (232,513,39), (514,53,51), (305,515,35), (53,517,35), (305,517,35), (53,518,35), (519,515,35), (520,136,39), (24,522,23), (209,522,23), (24,523,23), (209,523,23), (524,120,23), (525,511,23), (526,516,35), (527,85,83), (69,528,51), (69,529,51), (367,529,51), (165,529,67), (69,530,51)]
theorem checked10 : verify bank 514 batch10 = true := by decide +kernel
def batch11 : List Step := [(531,85,83), (24,532,23), (533,104,7), (534,521,38), (535,104,7), (536,184,87), (537,184,87), (538,104,7), (539,85,83), (540,542,67), (540,543,67), (367,544,51), (546,541,67), (547,104,7), (548,184,87), (549,184,87), (550,184,87), (537,553,22), (553,184,87), (554,545,67), (102,555,4), (102,556,4), (6,556,20), (102,557,4), (102,558,4), (6,558,20), (559,103,6), (560,103,6), (562,103,6), (563,184,87), (564,103,6), (564,207,6)]
theorem checked11 : verify bank 546 batch11 = true := by decide +kernel
def batch12 : List Step := [(565,118,36), (565,38,36), (118,566,20), (118,567,20), (134,568,36), (206,568,36), (118,569,20), (571,54,52), (571,150,68), (571,70,68), (23,572,22), (23,573,22), (231,573,22), (23,574,22), (575,103,6), (23,576,22), (552,577,22), (578,570,20), (579,570,20), (580,166,84), (134,581,36), (363,583,52), (585,70,68), (586,582,52), (587,582,52), (588,135,38), (589,135,38), (591,253,38), (590,592,38), (39,594,38), (595,150,68), (595,70,68)]
theorem checked12 : verify bank 578 batch12 = true := by decide +kernel
def batch13 : List Step := [(596,54,52), (597,584,68), (599,86,84), (600,86,84), (601,86,84), (602,86,84), (55,603,54), (280,603,54), (593,605,54), (606,151,54), (607,151,54), (608,277,84), (609,598,52), (610,70,68), (134,611,36), (616,167,70), (617,604,70), (71,618,70), (71,619,70), (71,620,70), (622,86,84), (623,86,84), (621,624,52), (626,183,86), (627,183,86), (628,183,86), (629,183,86), (103,630,5), (103,631,5), (103,632,5), (612,633,21), (279,633,69)]
theorem checked13 : verify bank 610 batch13 = true := by decide +kernel
def batch14 : List Step := [(625,633,69), (633,278,85), (279,634,69), (323,634,69), (635,614,53), (279,635,69), (279,636,69), (207,637,21), (638,55,53), (207,639,21), (612,642,21), (625,643,69), (644,150,53), (645,642,53), (640,646,37), (613,656,69), (615,656,69), (647,251,53), (648,150,53), (307,649,37), (650,649,37), (55,651,37), (307,651,37), (652,658,37), (657,665,53), (666,182,85), (54,653,53), (655,134,37), (641,659,37), (38,660,37), (230,660,37), (661,87,85)]
theorem checked14 : verify bank 642 batch14 = true := by decide +kernel
def batch15 : List Step := [(662,87,85), (71,663,53), (368,664,53), (668,134,37), (22,669,21), (22,670,21), (671,118,21), (672,654,21), (674,675,69), (673,676,69), (22,677,21), (678,102,5), (679,102,5), (680,182,85), (681,102,5), (8,682,22), (8,683,22), (684,102,5), (685,182,85), (686,182,85), (680,688,20), (688,182,85), (689,561,70), (696,551,54), (697,690,38), (696,698,54), (691,101,4), (692,101,4), (693,101,4), (694,182,85), (695,101,4), (695,204,4)]
theorem checked15 : verify bank 674 batch15 = true := by decide +kernel
def batch16 : List Step := [(21,700,20), (21,701,20), (21,702,20), (229,702,20), (703,101,4), (21,704,20), (687,705,20), (706,133,36), (707,249,36), (708,133,36), (709,710,36), (37,712,36), (53,713,52), (276,713,52), (711,714,52), (716,149,52), (717,149,52), (718,165,68), (719,715,68), (69,720,68), (69,721,68), (69,722,68), (723,198,3), (724,181,84), (725,181,84), (726,181,84), (727,181,84), (20,728,19), (729,198,3), (730,203,3), (731,198,3), (275,732,67)]
theorem checked16 : verify bank 706 batch16 = true := by decide +kernel
def batch17 : List Step := [(733,132,35), (20,734,19), (228,734,19), (275,735,67), (275,736,67), (737,148,51), (52,738,51), (322,738,51), (739,132,35), (275,740,67), (741,148,51), (742,148,51), (36,743,35), (744,164,67), (745,746,67), (752,180,83), (202,753,18), (754,131,34), (754,246,34), (51,755,50), (747,749,35), (758,752,50), (758,180,83), (759,180,83), (202,760,18), (227,761,18), (762,756,50), (67,764,66), (765,757,49), (765,179,82), (766,179,82), (201,767,17)]
theorem checked17 : verify bank 738 batch17 = true := by decide +kernel
def batch18 : List Step := [(201,768,17), (226,768,17), (272,769,65), (770,130,33), (272,770,65), (772,245,49), (773,271,81), (774,775,33), (777,178,81), (778,244,32), (778,270,32), (779,193,80), (779,303,80), (750,748,19), (783,180,83), (763,784,34), (785,147,50), (67,786,66), (787,179,82), (771,788,33), (789,146,49), (272,790,65), (791,178,81), (792,780,48), (81,793,64), (794,193,80), (296,795,79), (328,795,79), (796,160,63), (796,269,63), (798,192,95), (800,159,62)]
theorem checked18 : verify bank 770 batch18 = true := by decide +kernel
def batch19 : List Step := [(800,266,62), (294,800,78), (320,800,78), (321,800,78), (373,800,78), (374,800,78), (375,800,78), (79,801,78), (809,191,94), (293,810,77), (811,265,61), (811,332,61), (811,337,61), (753,751,82), (202,815,18), (816,131,34), (51,817,50), (818,163,66), (201,819,17), (820,130,33), (50,821,49), (822,776,65), (823,244,32), (65,824,48), (297,824,48), (825,177,64), (825,782,64), (826,781,64), (796,828,63), (797,828,63), (829,295,95), (830,799,47)]
theorem checked19 : verify bank 802 batch19 = true := by decide +kernel
def batch20 : List Step := [(831,144,47), (827,832,79), (833,192,95), (834,192,95), (64,835,63), (836,802,46), (837,224,46), (837,225,46), (837,237,46), (838,144,47), (79,839,78), (302,839,78), (805,840,62), (808,840,62), (804,841,62), (807,841,62), (803,842,62), (806,842,62), (843,224,46), (843,225,46), (843,237,46), (844,191,94), (846,191,94), (848,191,94), (850,191,94), (268,852,62), (267,853,62), (63,854,62), (293,855,77), (327,855,77), (856,190,93), (856,292,93)]
theorem checked20 : verify bank 834 batch20 = true := by decide +kernel
def batch21 : List Step := [(857,190,93), (857,292,93), (293,858,77), (858,190,93), (858,292,93), (859,175,78), (860,175,78), (861,175,78), (862,158,61), (863,190,93), (868,812,45), (868,813,45), (868,814,45), (871,856,77), (871,864,77), (871,865,77), (872,857,77), (872,866,77), (872,867,77), (873,858,77), (873,869,77), (873,870,77), (874,190,93), (876,190,93), (877,190,93), (878,190,93), (863,879,61), (875,880,61), (334,881,61), (863,882,61), (875,883,61), (318,884,61)]
theorem checked21 : verify bank 866 batch21 = true := by decide +kernel
def batch22 : List Step := [(863,885,61), (875,886,61), (62,887,61), (891,109,12), (319,892,60), (319,893,60), (894,110,13), (241,895,60), (241,896,60), (897,126,29), (897,311,29), (899,142,45), (900,142,45), (900,315,45), (900,331,45), (903,110,13), (904,109,12), (904,216,12), (906,126,29), (908,109,12), (912,109,12), (913,216,12), (29,914,28), (907,915,28), (911,915,28), (339,917,44), (347,918,60), (351,918,60), (890,919,28), (916,919,28), (920,362,76), (921,141,27)]
theorem checked22 : verify bank 898 batch22 = true := by decide +kernel
def batch23 : List Step := [(45,921,44), (349,922,60), (355,922,60), (923,354,76), (924,173,76), (925,901,76), (927,141,27), (910,929,44), (930,359,76), (931,173,76), (932,926,76), (93,935,75), (935,189,92), (889,936,44), (909,936,44), (61,937,60), (291,937,60), (93,940,75), (940,189,92), (290,942,75), (942,289,91), (944,157,43), (945,173,76), (946,943,76), (290,948,75), (948,289,91), (949,188,91), (928,950,75), (933,950,75), (934,950,75), (888,951,60), (93,953,75)]
theorem checked23 : verify bank 930 batch23 = true := by decide +kernel
def batch24 : List Step := [(953,189,92), (954,188,91), (938,955,75), (939,955,75), (957,379,74), (958,353,74), (383,959,59), (77,960,76), (301,960,76), (290,962,75), (952,962,75), (962,289,91), (964,358,74), (371,965,59), (28,966,27), (365,967,43), (968,108,11), (968,949,74), (968,956,74), (969,189,92), (971,188,91), (952,973,75), (44,974,43), (975,124,27), (975,954,74), (975,963,74), (976,108,11), (977,108,11), (978,107,10), (978,213,10), (980,108,11), (290,981,75)]
theorem checked24 : verify bank 962 batch24 = true := by decide +kernel
def batch25 : List Step := [(326,981,75), (60,983,59), (984,124,27), (985,978,26), (987,124,27), (988,107,10), (310,988,26), (989,107,10), (989,213,10), (27,990,26), (985,990,26), (985,991,26), (992,107,10), (992,213,10), (993,156,59), (994,972,59), (995,140,43), (995,982,74), (998,992,26), (235,999,26), (1000,997,42), (996,1001,26), (996,1002,26), (1003,402,74), (1003,405,74), (1003,412,74), (1005,139,25), (43,1005,42), (998,1006,26), (998,1007,26), (1008,188,91), (1010,1004,42)]
theorem checked25 : verify bank 994 batch25 = true := by decide +kernel
def batch26 : List Step := [(1010,1005,42), (1011,140,43), (1013,1004,42), (1013,1015,42), (262,1016,42), (1010,1020,42), (1021,406,74), (1021,407,74), (1023,139,25), (1027,1012,42), (1027,1022,42), (1027,1023,42), (1024,1027,58), (1028,408,74), (59,1029,41), (1030,1026,58), (59,1031,58), (288,1031,58), (1027,1034,42), (1024,1035,58), (1024,1036,58), (1024,1037,58), (1038,1034,42), (1040,1025,58), (75,1041,57), (1041,171,74), (1042,171,74), (1043,1014,41), (1043,1028,41), (1044,155,41), (1043,1048,74), (1049,171,74)]
theorem checked26 : verify bank 1026 batch26 = true := by decide +kernel
def batch27 : List Step := [(1050,1047,74), (1053,1045,74), (1054,1046,74), (1024,1055,58), (91,1056,73), (1056,187,90), (91,1058,73), (1058,187,90), (91,1059,73), (1060,187,90), (75,1061,74), (300,1061,74), (286,1063,73), (1052,1063,73), (1063,284,89), (286,1065,73), (1065,284,89), (286,1067,73), (1067,284,89), (1068,187,90), (1070,186,89), (1052,1072,73), (1073,186,89), (1033,1074,73), (1051,1074,73), (1075,186,89), (1019,1076,73), (1057,1076,73), (286,1077,73), (325,1077,73), (58,1079,57), (260,1079,57)]
theorem checked27 : verify bank 1058 batch27 = true := by decide +kernel
def batch28 : List Step := [(1082,154,72), (1085,154,72), (1086,154,57), (1087,1071,57), (1088,138,41), (1088,1078,72), (1089,1081,41), (1032,1090,57), (1018,1091,57), (1039,1091,57), (1092,186,89), (1095,138,41), (1096,122,25), (26,1096,40), (1096,1073,72), (1096,1080,72), (42,1097,41), (234,1097,41), (1099,138,56), (1100,1101,56), (1094,1102,40), (1103,1084,25), (1105,122,25), (1106,122,25), (1107,1098,25), (1017,1108,41), (1111,106,9), (10,1111,24), (1111,1083,72), (1109,1112,40), (1114,106,9), (26,1115,25)]
theorem checked28 : verify bank 1090 batch28 = true := by decide +kernel
def batch29 : List Step := [(1116,105,8), (1116,210,8), (1102,1116,24), (1117,1083,72), (1118,106,9), (1120,105,8), (1120,210,8), (1121,106,9), (25,1122,24), (1110,1122,24), (1102,1123,24), (1110,1123,24), (1126,105,8), (1126,210,8), (1119,1126,24), (25,1127,24), (1113,1128,24), (1129,105,8), (309,1129,24), (1132,137,23), (41,1132,40), (1119,1134,24), (1112,1135,24), (1119,1135,24), (41,1138,40), (258,1138,40), (25,1139,24), (1140,1124,40), (1094,1141,40), (1142,1130,23), (1144,137,23), (1146,1137,23)]
theorem checked29 : verify bank 1122 batch29 = true := by decide +kernel
def batch30 : List Step := [(1146,153,56), (1147,1137,23), (1147,1133,56), (1148,137,40), (57,1150,56), (283,1150,56), (1101,1152,40), (1109,1152,40), (1153,153,56), (1155,1131,56), (73,1156,55), (1156,169,72), (1158,169,72), (1159,1149,39), (1159,1151,39), (1160,153,39), (1159,1161,72), (1157,1162,39), (1163,169,72), (1164,1145,72), (1154,1165,55), (1167,1136,72), (1168,1143,72), (1100,1169,56), (89,1170,71), (1170,185,88), (1171,1172,55), (89,1173,71), (1173,185,88), (89,1175,71), (1176,185,88), (73,1177,72)]
theorem checked30 : verify bank 1154 batch30 = true := by decide +kernel
def batch31 : List Step := [(299,1177,72), (282,1179,71), (1166,1179,71), (1179,281,87), (282,1182,71), (1182,281,87), (282,1184,71), (1184,281,87), (1185,185,88), (1187,184,87), (1166,1189,71), (1190,184,87), (1165,1191,71), (1174,1191,71), (1192,184,87), (1172,1193,71), (1180,1193,71), (282,1194,71), (324,1194,71), (56,1196,55), (256,1196,55), (1198,152,70), (1201,152,70), (1203,152,55), (1204,1188,55), (1205,136,39), (1205,1195,70), (1206,1199,39), (1154,1207,55), (1162,1208,55), (1171,1208,55), (1209,184,87)]
theorem checked31 : verify bank 1186 batch31 = true := by decide +kernel
def batch32 : List Step := [(1212,136,39), (1213,120,23), (24,1213,38), (1213,1190,70), (1213,1197,70), (40,1214,39), (232,1214,39), (1215,136,54), (1217,1218,54), (1211,1219,38), (1220,1202,23), (1222,120,23), (1223,120,23), (1224,1216,23), (1157,1225,39), (1228,104,7), (1228,1200,70), (1226,1229,38), (1231,104,7), (24,1232,23), (1233,103,6), (1233,207,6), (1219,1233,22), (1234,104,7), (1236,103,6), (1236,207,6), (1237,104,7), (23,1238,22), (1227,1238,22), (1219,1239,22), (1227,1239,22), (1241,103,6)]
theorem checked32 : verify bank 1218 batch32 = true := by decide +kernel
def batch33 : List Step := [(1241,207,6), (1235,1241,22), (23,1242,22), (1230,1243,22), (1244,103,6), (308,1244,22), (1247,135,21), (39,1247,38), (1235,1249,22), (1229,1250,22), (1235,1250,22), (39,1253,38), (254,1253,38), (23,1254,22), (1255,1240,38), (1211,1256,38), (1257,1245,21), (1259,135,21), (1261,1252,21), (1261,151,54), (1262,1252,21), (1262,1248,54), (1263,135,38), (55,1265,54), (280,1265,54), (1218,1267,38), (1226,1267,38), (1268,151,54), (1270,1246,54), (71,1271,53), (1271,167,70), (1273,167,70)]
theorem checked33 : verify bank 1250 batch33 = true := by decide +kernel
def batch34 : List Step := [(1274,1264,37), (1274,1266,37), (1275,151,37), (1274,1276,70), (1272,1277,37), (1278,167,70), (1279,1260,70), (1269,1280,53), (1282,1251,70), (1283,1258,70), (1217,1284,54), (87,1285,69), (1285,183,86), (1286,1287,53), (87,1288,69), (1288,183,86), (87,1290,69), (1291,183,86), (71,1292,70), (298,1292,70), (279,1294,69), (1281,1294,69), (1294,278,85), (279,1297,69), (1297,278,85), (279,1299,69), (1299,278,85), (1300,183,86), (1302,182,85), (1281,1304,69), (1305,182,85), (1280,1306,69)]
theorem checked34 : verify bank 1282 batch34 = true := by decide +kernel
def batch35 : List Step := [(1289,1306,69), (1307,182,85), (1287,1308,69), (1295,1308,69), (279,1309,69), (323,1309,69), (54,1311,53), (252,1311,53), (1313,150,68), (1316,150,68), (1318,150,53), (1319,1303,53), (1320,134,37), (1320,1310,68), (1321,1314,37), (1269,1322,53), (1277,1323,53), (1286,1323,53), (1324,182,85), (1327,134,37), (1328,118,21), (22,1328,36), (1328,1305,68), (1328,1312,68), (38,1329,37), (230,1329,37), (1330,134,52), (1332,1333,52), (1326,1334,36), (1335,1317,21), (1337,118,21), (1338,118,21)]
theorem checked35 : verify bank 1314 batch35 = true := by decide +kernel
def batch36 : List Step := [(1339,1331,21), (1272,1340,37), (1343,102,5), (1343,1315,68), (1341,1344,36), (1346,102,5), (22,1347,21), (1348,101,4), (1348,204,4), (1334,1348,20), (1349,102,5), (1351,101,4), (1351,204,4), (1352,102,5), (21,1353,20), (1342,1353,20), (1334,1354,20), (1342,1354,20), (1356,101,4), (1356,204,4), (1350,1356,20), (21,1357,20), (1345,1358,20), (1359,101,4), (306,1359,20), (1362,133,19), (37,1362,36), (1350,1364,20), (1344,1365,20), (1350,1365,20), (37,1368,36), (250,1368,36)]
theorem checked36 : verify bank 1346 batch36 = true := by decide +kernel
def batch37 : List Step := [(21,1369,20), (1370,1355,36), (1326,1371,36), (1372,1360,19), (1374,133,19), (1376,1367,19), (1376,149,52), (1377,1367,19), (1377,1363,52), (1378,133,36), (53,1380,52), (276,1380,52), (1333,1382,36), (1341,1382,36), (1383,149,52), (1385,1361,52), (69,1386,51), (1386,165,68), (1387,198,3), (1388,165,68), (1389,1379,35), (1389,1381,35), (1390,149,35), (1389,1391,68), (1392,198,3), (1387,1392,35), (1393,165,68), (1394,1375,68), (20,1396,19), (228,1396,19), (1398,1366,68), (1399,1373,68)]
theorem checked37 : verify bank 1378 batch37 = true := by decide +kernel
def batch38 : List Step := [(1332,1400,52), (85,1401,67), (1401,181,84), (1403,203,3), (1404,198,3), (1403,1404,51), (1405,181,84), (1406,132,35), (1407,1402,35), (85,1408,67), (1408,181,84), (1409,181,84), (69,1410,68), (275,1412,67), (1412,274,83), (1384,1413,19), (275,1416,67), (1416,274,83), (202,1417,18), (1418,52,50), (1418,148,51), (1421,198,3), (1415,1421,67), (1422,181,84), (1423,180,83), (1397,1424,67), (36,1425,35), (248,1425,35), (1395,1427,67), (1428,131,34), (1428,246,34), (1429,1414,51)]
theorem checked38 : verify bank 1410 batch38 = true := by decide +kernel
def batch39 : List Step := [(202,1430,18), (1430,1417,50), (275,1431,67), (1431,274,83), (1432,203,3), (275,1433,67), (52,1435,51), (1436,148,51), (1437,1438,51), (1441,1445,67), (202,1451,18), (116,1451,18), (1451,1443,66), (1451,1444,66), (1452,163,66), (1452,1442,66), (227,1454,18), (1455,180,83), (1457,1439,50), (1457,1440,50), (202,1459,18), (201,1460,17), (226,1460,17), (1462,179,82), (1463,130,33), (1466,270,32), (1426,1446,19), (1447,148,51), (1448,132,35), (1450,1453,19), (1471,1449,66), (1458,1472,34)]
theorem checked39 : verify bank 1442 batch39 = true := by decide +kernel
def batch40 : List Step := [(51,1473,33), (1473,147,50), (1464,1475,33), (1476,50,48), (1476,146,49), (1478,1466,48), (1478,1467,48), (1480,177,63), (1461,1456,49), (1482,1465,65), (201,1483,17), (1484,178,81), (1471,1468,66), (1486,180,83), (1458,1487,34), (1470,1471,34), (1474,1489,50), (67,1490,49), (1490,163,66), (1477,1492,49), (1493,272,64), (1493,162,65), (1493,271,65), (1494,179,65), (1494,83,81), (1495,1479,64), (1495,1481,64), (1496,1478,64), (1488,1497,82), (1498,1491,65), (1485,1499,80), (1504,244,32)]
theorem checked40 : verify bank 1474 batch40 = true := by decide +kernel
def batch41 : List Step := [(1505,144,47), (1500,193,79), (97,1500,80), (1464,1502,33), (1503,68,66), (1503,1434,66), (1503,84,82), (1503,164,82), (1506,224,46), (1506,225,46), (1506,237,46), (1506,266,46), (1508,295,79), (1509,1501,81), (1519,1467,48), (1520,160,63), (1510,84,82), (1511,84,82), (1512,1469,66), (96,1518,95), (1521,1514,62), (1521,1515,62), (1521,1516,62), (1521,1517,62), (1522,1420,67), (1522,85,83), (1523,1411,83), (1524,180,83), (1525,1526,78), (1525,1527,78), (1525,1528,78), (1529,175,61)]
theorem checked41 : verify bank 1506 batch41 = true := by decide +kernel
def batch42 : List Step := [(1525,1529,78), (1530,1419,83), (1533,1497,82), (847,1534,94), (849,1535,94), (851,1536,94), (1525,1537,78), (845,1538,94), (1539,667,4), (902,1541,93), (905,1542,93), (898,1543,93), (1544,191,77), (95,1544,94), (862,1545,93), (1546,86,84), (1547,110,13), (1548,126,29), (1549,142,45), (1549,315,45), (1549,331,45), (1551,292,77), (1552,158,61), (1553,7,5), (1554,216,12), (1558,109,12), (94,1559,93), (1560,1556,60), (1561,1298,85), (1555,1562,28), (1557,1562,28), (1560,1563,60)]
theorem checked42 : verify bank 1538 batch42 = true := by decide +kernel
def batch43 : List Step := [(1564,1560,76), (1564,1565,76), (1566,699,6), (1566,88,86), (1567,141,27), (1564,1569,76), (1570,1568,60), (1572,88,86), (1556,1574,44), (1571,1574,44), (941,1575,92), (947,1576,92), (1577,9,7), (1578,157,43), (961,1579,92), (979,1580,91), (986,1581,91), (1582,1183,87), (1560,1583,60), (1570,1583,60), (1009,1584,91), (1585,108,11), (1586,124,27), (1587,1125,8), (1587,90,88), (1588,173,59), (970,1589,92), (1590,140,43), (1591,213,10), (1592,1591,26), (1593,90,88), (1564,1595,76)]
theorem checked43 : verify bank 1570 batch43 = true := by decide +kernel
def batch44 : List Step := [(993,1596,91), (1597,1592,42), (1592,1598,26), (1597,1599,42), (1600,11,9), (1601,189,75), (93,1601,92), (1602,156,59), (1603,1598,26), (1604,139,25), (1606,1066,89), (1608,289,75), (1609,1597,58), (1609,1605,58), (1609,1610,58), (1597,1611,42), (1612,92,90), (1613,1609,74), (92,1613,91), (1614,1611,42), (1613,1615,74), (1617,155,41), (92,1619,91), (1620,1616,74), (1620,1621,74), (1618,1622,91), (1627,107,10), (1628,106,9), (1609,1623,58), (1624,1623,58), (1064,1625,90), (1062,1626,90)]
theorem checked44 : verify bank 1602 batch44 = true := by decide +kernel
def batch45 : List Step := [(1629,210,8), (1630,171,57), (1069,1631,90), (1104,1632,89), (1093,1633,89), (1620,1635,74), (1086,1636,89), (1637,122,25), (1638,138,41), (1639,187,73), (91,1639,90), (1640,154,57), (1641,1629,24), (1641,1634,24), (1644,284,73), (1645,1642,56), (1647,137,23), (1648,1645,72), (90,1648,89), (1594,1648,89), (1649,1646,40), (1649,1647,40), (1642,1650,40), (1649,1650,40), (90,1651,89), (1653,1654,72), (1659,105,8), (1660,104,7), (1652,1655,72), (1656,153,39), (1652,1657,72), (1661,207,6)]
theorem checked45 : verify bank 1634 batch45 = true := by decide +kernel
def batch46 : List Step := [(1181,1662,88), (1645,1663,56), (1658,1663,56), (1178,1664,88), (1221,1666,87), (1667,169,55), (1186,1668,88), (1210,1669,87), (1670,120,23), (1652,1671,72), (1203,1672,87), (1673,136,39), (1674,1661,22), (1674,1665,22), (1675,185,71), (89,1675,88), (1676,152,55), (1677,1678,38), (1679,135,21), (1677,1679,38), (1681,281,71), (1682,1677,54), (1682,1683,54), (1677,1684,38), (1682,1685,54), (1686,1682,70), (88,1686,87), (1573,1686,87), (1687,1684,38), (1689,151,37), (88,1691,87), (1692,1690,70)]
theorem checked46 : verify bank 1666 batch46 = true := by decide +kernel
def batch47 : List Step := [(1693,1688,70), (1698,103,6), (1699,102,5), (1692,1694,70), (1682,1695,54), (1696,1695,54), (1296,1697,86), (1700,101,4), (1700,204,4), (1293,1701,86), (1702,167,53), (1301,1703,86), (1336,1704,85), (21,1705,20), (1325,1707,85), (1692,1708,70), (1318,1709,85), (1710,118,21), (1711,203,3), (1712,134,37), (1713,183,69), (87,1713,86), (1714,150,53), (1715,1706,20), (1719,278,69), (1720,1717,52), (1721,133,19), (37,1721,36), (1722,1720,68), (86,1722,85), (1717,1724,36), (1723,1724,36)]
theorem checked47 : verify bank 1698 batch47 = true := by decide +kernel
def batch48 : List Step := [(1725,1716,19), (1531,1727,84), (1532,1727,84), (1728,149,35), (132,1730,34), (1731,165,68), (1732,1729,68), (1736,1734,35), (1540,1737,50), (148,1737,50), (1738,178,81), (1740,1507,80), (1741,192,95), (1742,1550,94), (1743,190,93), (1744,1607,92), (1745,188,91), (1746,1643,90), (1747,186,89), (1748,1680,88), (1749,184,87), (1750,1718,86), (1751,1726,85), (1752,1733,52), (1753,1735,51), (1754,1513,67), (1753,1739,51), (1755,1756,66)]
theorem checked48 : verify bank 1730 batch48 = true := by decide +kernel
theorem finish (R : Finset Lit → Prop) (hr : Close R) (start : Known R bank 194) : R ∅ := by
  have h0 : Known R bank 226 := advance R hr bank batch0 194 start checked0
  have h32 : Known R bank 258 := advance R hr bank batch1 226 h0 checked1
  have h64 : Known R bank 290 := advance R hr bank batch2 258 h32 checked2
  have h96 : Known R bank 322 := advance R hr bank batch3 290 h64 checked3
  have h128 : Known R bank 354 := advance R hr bank batch4 322 h96 checked4
  have h160 : Known R bank 386 := advance R hr bank batch5 354 h128 checked5
  have h192 : Known R bank 418 := advance R hr bank batch6 386 h160 checked6
  have h224 : Known R bank 450 := advance R hr bank batch7 418 h192 checked7
  have h256 : Known R bank 482 := advance R hr bank batch8 450 h224 checked8
  have h288 : Known R bank 514 := advance R hr bank batch9 482 h256 checked9
  have h320 : Known R bank 546 := advance R hr bank batch10 514 h288 checked10
  have h352 : Known R bank 578 := advance R hr bank batch11 546 h320 checked11
  have h384 : Known R bank 610 := advance R hr bank batch12 578 h352 checked12
  have h416 : Known R bank 642 := advance R hr bank batch13 610 h384 checked13
  have h448 : Known R bank 674 := advance R hr bank batch14 642 h416 checked14
  have h480 : Known R bank 706 := advance R hr bank batch15 674 h448 checked15
  have h512 : Known R bank 738 := advance R hr bank batch16 706 h480 checked16
  have h544 : Known R bank 770 := advance R hr bank batch17 738 h512 checked17
  have h576 : Known R bank 802 := advance R hr bank batch18 770 h544 checked18
  have h608 : Known R bank 834 := advance R hr bank batch19 802 h576 checked19
  have h640 : Known R bank 866 := advance R hr bank batch20 834 h608 checked20
  have h672 : Known R bank 898 := advance R hr bank batch21 866 h640 checked21
  have h704 : Known R bank 930 := advance R hr bank batch22 898 h672 checked22
  have h736 : Known R bank 962 := advance R hr bank batch23 930 h704 checked23
  have h768 : Known R bank 994 := advance R hr bank batch24 962 h736 checked24
  have h800 : Known R bank 1026 := advance R hr bank batch25 994 h768 checked25
  have h832 : Known R bank 1058 := advance R hr bank batch26 1026 h800 checked26
  have h864 : Known R bank 1090 := advance R hr bank batch27 1058 h832 checked27
  have h896 : Known R bank 1122 := advance R hr bank batch28 1090 h864 checked28
  have h928 : Known R bank 1154 := advance R hr bank batch29 1122 h896 checked29
  have h960 : Known R bank 1186 := advance R hr bank batch30 1154 h928 checked30
  have h992 : Known R bank 1218 := advance R hr bank batch31 1186 h960 checked31
  have h1024 : Known R bank 1250 := advance R hr bank batch32 1218 h992 checked32
  have h1056 : Known R bank 1282 := advance R hr bank batch33 1250 h1024 checked33
  have h1088 : Known R bank 1314 := advance R hr bank batch34 1282 h1056 checked34
  have h1120 : Known R bank 1346 := advance R hr bank batch35 1314 h1088 checked35
  have h1152 : Known R bank 1378 := advance R hr bank batch36 1346 h1120 checked36
  have h1184 : Known R bank 1410 := advance R hr bank batch37 1378 h1152 checked37
  have h1216 : Known R bank 1442 := advance R hr bank batch38 1410 h1184 checked38
  have h1248 : Known R bank 1474 := advance R hr bank batch39 1442 h1216 checked39
  have h1280 : Known R bank 1506 := advance R hr bank batch40 1474 h1248 checked40
  have h1312 : Known R bank 1538 := advance R hr bank batch41 1506 h1280 checked41
  have h1344 : Known R bank 1570 := advance R hr bank batch42 1538 h1312 checked42
  have h1376 : Known R bank 1602 := advance R hr bank batch43 1570 h1344 checked43
  have h1408 : Known R bank 1634 := advance R hr bank batch44 1602 h1376 checked44
  have h1440 : Known R bank 1666 := advance R hr bank batch45 1634 h1408 checked45
  have h1472 : Known R bank 1698 := advance R hr bank batch46 1666 h1440 checked46
  have h1504 : Known R bank 1730 := advance R hr bank batch47 1698 h1472 checked47
  have h1536 : Known R bank 1758 := advance R hr bank batch48 1730 h1504 checked48
  exact h1536 1757 (by decide)

end PEqualNP.Outside.L_lib_28526_aux
open PEqualNP.Outside.L_lib_28526_aux

theorem PEqualNP.Outside.L_lib_28526 : (
  ¬ (let Der : List (Finset (ℕ × Bool)) → ℕ → Finset (ℕ × Bool) → Prop := fun F w C =>
    ∀ R : Finset (ℕ × Bool) → Prop, (∀ D ∈ F, R D) →
      (∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
        (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
          (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
        (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
        R (C1.erase (x, true) ∪ C2.erase (x, false))) →
      R C
  let Cls : List (List ℕ) → ℕ → ℕ → List (Finset (ℕ × Bool)) := fun N s t =>
    ([{(s, true)}, {(t, false)}] : List (Finset (ℕ × Bool))) ++
    (List.range N.length).map (fun w => (insert (w, false) ((N.getD w []).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool))) ++
    (List.range N.length).map (fun w => (insert (w, true) ((N.getD w []).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool)))
  let Ring : ℕ → ℕ → List (List ℕ) := fun k m =>
    (List.range (k * m)).map (fun v =>
      ((v / m) * m + (v % m + 1) % m) ::
        ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List ℕ)) ++
         (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List ℕ))))
  ¬ Der (Cls (Ring 6 16) 0 1) 5 ∅)
  ) := by
  intro h
  apply h
  intro R hf hr
  apply finish R hr
  intro i hi
  have hl : i < inputs.length := by exact lt_of_lt_of_eq hi (by simp [inputs, graph])
  have hm : inputs.getD i [] ∈ inputs := by simp [List.getD, hl]
  simp only [bank, ite_eq_left hi]
  generalize inputs.getD i [] = a at *
  apply hf
  change a.toFinset ∈ _
  simp only [inputs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at hm
  rcases hm with ((rfl | rfl) | ⟨v,hv,rfl⟩) | ⟨v,hv,rfl⟩
  · exact List.mem_append_left _ (List.mem_append_left _ (by simp))
  · exact List.mem_append_left _ (List.mem_append_left _ (by simp))
  · apply List.mem_append_left
    apply List.mem_append_right
    apply List.mem_map.mpr
    exact ⟨v,hv, by ext p; simp [row, graph]⟩
  · apply List.mem_append_right
    apply List.mem_map.mpr
    exact ⟨v,hv, by ext p; simp [row, graph]⟩
