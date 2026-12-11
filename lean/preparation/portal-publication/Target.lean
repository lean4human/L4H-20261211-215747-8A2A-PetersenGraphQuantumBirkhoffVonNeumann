import Mathlib

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

def wishpool_target_prop : Prop :=
  let Vertex := Fin 5 × Bool
  let Level := {s : ℕ // 0 < s}
  let Square (s : Level) :=
    Vertex → Vertex → Matrix (Fin s.val) (Fin s.val) ℂ
  let adjacent (i j : Vertex) : Bool :=
    if i.2 = j.2 then
      let step : Fin 5 := if i.2 then 2 else 1
      (i.1 + step == j.1) || (j.1 + step == i.1)
    else
      i.1 == j.1
  let magic (s : Level) : Set (Square s) :=
    {X |
      (∀ i j, (X i j).PosSemidef) ∧
      (∀ i, ∑ k, X i k = 1) ∧
      (∀ j, ∑ k, X k j = 1) ∧
      (∀ i j,
        ∑ k ∈ Finset.univ.filter (fun k => adjacent k j = true), X i k =
        ∑ k ∈ Finset.univ.filter (fun k => adjacent k i = true), X k j)}
  let permutations (s : Level) : Set (Square s) :=
    {X | X ∈ magic s ∧ ∀ i j, X i j * X i j = X i j ∧ (X i j)ᴴ = X i j}
  let matrixConvex (R : (s : Level) → Set (Square s)) : Prop :=
    (∀ (s : Level) (X : Square s), X ∈ R s → ∀ i j, (X i j)ᴴ = X i j) ∧
    (∀ (k : Level) (size : Fin k.val → Level)
      (A : (l : Fin k.val) → Square (size l)),
      (∀ l, A l ∈ R (size l)) →
      ∀ (t : Level) (V : (l : Fin k.val) → Matrix (Fin (size l).val) (Fin t.val) ℂ),
        (∑ l, (V l)ᴴ * V l) = 1 →
        (fun i j => ∑ l, (V l)ᴴ * A l i j * V l) ∈ R t)
  let hull (s : Level) : Set (Square s) :=
    {X | ∀ R : (t : Level) → Set (Square t),
      matrixConvex R → (∀ t, permutations t ⊆ R t) → X ∈ R s}
  (∀ s : Level, hull s ⊆ magic s) ∧
    (∃ (s : Level) (X : Square s), X ∈ magic s ∧ X ∉ hull s)
