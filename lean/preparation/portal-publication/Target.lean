import Mathlib

open scoped BigOperators

abbrev LiWangLabel {n : ℕ} (d : Fin n → ℕ) := (i : Fin n) → Fin (d i)

def LiWangJoin {n : ℕ} {d : Fin n → ℕ} (J : Finset (Fin n))
    (u : (i : {i : Fin n // i ∈ J}) → Fin (d i))
    (w : (i : {i : Fin n // i ∉ J}) → Fin (d i)) : LiWangLabel d :=
  fun i => if h : i ∈ J then u ⟨i, h⟩ else w ⟨i, h⟩

noncomputable def LiWangOverlap {n : ℕ} {d : Fin n → ℕ} (J : Finset (Fin n))
    (E : Matrix ((i : {i : Fin n // i ∈ J}) → Fin (d i))
      ((i : {i : Fin n // i ∈ J}) → Fin (d i)) ℂ) (x y : LiWangLabel d → ℂ) : ℂ := by
  classical
  exact ∑ w : (i : {i : Fin n // i ∉ J}) → Fin (d i),
    ∑ u : (i : {i : Fin n // i ∈ J}) → Fin (d i),
    ∑ v : (i : {i : Fin n // i ∈ J}) → Fin (d i),
      star (x (LiWangJoin J u w)) * E u v * y (LiWangJoin J v w)

def LiWangStable {n k : ℕ} {d : Fin n → ℕ} (J : Finset (Fin n))
    (ψ : Fin k → LiWangLabel d → ℂ) : Prop := by
  classical
  exact ∀ E : Matrix ((i : {i : Fin n // i ∈ J}) → Fin (d i))
      ((i : {i : Fin n // i ∈ J}) → Fin (d i)) ℂ,
    (∀ a b, a ≠ b → LiWangOverlap J E (ψ a) (ψ b) = 0) →
    ∃ c : ℂ, ∀ u v, E u v = if u = v then c else 0

def LiWangOrthonormal {n k : ℕ} {d : Fin n → ℕ}
    (ψ : Fin k → LiWangLabel d → ℂ) : Prop := by
  classical
  exact ∀ a b, (∑ x : LiWangLabel d, star (ψ a x) * ψ b x) = if a = b then 1 else 0

/-- Li–Wang Conjecture 1(b). Each nonempty proper J is one side of its cut. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (_ : 2 ≤ n) (d : Fin n → ℕ) (_ : ∀ i, 2 ≤ d i),
    IsLeast {k : ℕ | ∃ ψ : Fin k → LiWangLabel d → ℂ,
      LiWangOrthonormal ψ ∧
        ∀ J : Finset (Fin n), J.Nonempty → J ≠ Finset.univ → LiWangStable J ψ}
      (1 + Finset.univ.sup fun i : Fin n => ∏ j ∈ Finset.univ.erase i, d j)
