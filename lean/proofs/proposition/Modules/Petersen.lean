import Mathlib

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

noncomputable section

abbrev Vertex := Fin 5 × Bool
abbrev Level := {s : ℕ // 0 < s}
abbrev Square (s : Level) := Vertex → Vertex → Matrix (Fin s.val) (Fin s.val) ℂ

def adjacent (i j : Vertex) : Bool :=
  if i.2 = j.2 then
    let step : Fin 5 := if i.2 then 2 else 1
    (i.1 + step == j.1) || (j.1 + step == i.1)
  else
    i.1 == j.1

def magic (s : Level) : Set (Square s) :=
  {X | (∀ i j, (X i j).PosSemidef) ∧ (∀ i, ∑ k, X i k = 1) ∧
    (∀ j, ∑ k, X k j = 1) ∧
    (∀ i j, ∑ k ∈ Finset.univ.filter (fun k => adjacent k j = true), X i k =
      ∑ k ∈ Finset.univ.filter (fun k => adjacent k i = true), X k j)}

def permutations (s : Level) : Set (Square s) :=
  {X | X ∈ magic s ∧ ∀ i j, X i j * X i j = X i j ∧ (X i j)ᴴ = X i j}

def matrixConvex (R : (s : Level) → Set (Square s)) : Prop :=
  (∀ (s : Level) (X : Square s), X ∈ R s → ∀ i j, (X i j)ᴴ = X i j) ∧
  (∀ (k : Level) (size : Fin k.val → Level) (A : (l : Fin k.val) → Square (size l)),
    (∀ l, A l ∈ R (size l)) →
    ∀ (t : Level) (V : (l : Fin k.val) → Matrix (Fin (size l).val) (Fin t.val) ℂ),
    (∑ l, (V l)ᴴ * V l) = 1 →
    (fun i j => ∑ l, (V l)ᴴ * A l i j * V l) ∈ R t)

def hull (s : Level) : Set (Square s) :=
  {X | ∀ R : (t : Level) → Set (Square t), matrixConvex R → (∀ t, permutations t ⊆ R t) → X ∈ R s}

lemma magic_convex : matrixConvex magic := by
  constructor
  · intro s X hx i j
    exact (hx.1 i j).isHermitian.eq
  · intro k sizes X hX t V hV
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j
      apply Matrix.posSemidef_sum
      intro l _
      exact (hX l).1 i j |>.conjTranspose_mul_mul_same (V l)
    · intro i
      rw [Finset.sum_comm]
      rw [← hV]
      apply Finset.sum_congr rfl
      intro l _
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, (hX l).2.1, Matrix.mul_one]
    · intro j
      rw [Finset.sum_comm]
      rw [← hV]
      apply Finset.sum_congr rfl
      intro l _
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, (hX l).2.2.1, Matrix.mul_one]
    · intro i j
      change (∑ y ∈ Finset.univ.filter (fun y => adjacent y j = true), ∑ l, (V l)ᴴ * X l i y * V l) =
        ∑ y ∈ Finset.univ.filter (fun y => adjacent y i = true), ∑ l, (V l)ᴴ * X l y j * V l
      rw [Finset.sum_comm (s := Finset.univ.filter (fun y => adjacent y j = true)),
        Finset.sum_comm (s := Finset.univ.filter (fun y => adjacent y i = true))]
      apply Finset.sum_congr rfl
      intro l _
      simp only [← Matrix.sum_mul, ← Matrix.mul_sum, (hX l).2.2.2 i j]

lemma hull_subset (s : Level) : hull s ⊆ magic s := by
  intro X hX
  exact hX magic magic_convex (fun _ _ h => h.1)

def sqnorm {n : Type*} [Fintype n] (v : n → ℂ) : ℝ := (star v ⬝ᵥ v).re

def quadratic {n : Type*} [Fintype n] (P : Matrix n n ℂ) (v : n → ℂ) : ℝ :=
  (star v ⬝ᵥ (P *ᵥ v)).re

lemma quad_nonneg {n : Type*} [Fintype n] {P : Matrix n n ℂ} (h : P.PosSemidef) (v : n → ℂ) :
    0 ≤ quadratic P v := (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg v)).1

lemma quad_zero_iff {n : Type*} [Fintype n] {P : Matrix n n ℂ} (h : P.PosSemidef) (v : n → ℂ) :
    quadratic P v = 0 ↔ P *ᵥ v = 0 := by
  rw [← h.dotProduct_mulVec_zero_iff]
  have hi := (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg v)).2
  constructor
  · intro hv
    apply Complex.ext <;> simp_all [quadratic]
  · intro hv
    simp [quadratic,hv]

lemma sqnorm_proj {n : Type*} [Fintype n] {P : Matrix n n ℂ} (hp : Pᴴ = P) (hi : P * P = P) (v : n → ℂ) :
    sqnorm (P *ᵥ v) = quadratic P v := by
  unfold sqnorm quadratic
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hp, hi, ← dotProduct_mulVec]

lemma sqnorm_zero {n : Type*} [Fintype n] (v : n → ℂ) : sqnorm v = 0 ↔ v = 0 := by
  rw [sqnorm]
  have h := dotProduct_star_self_nonneg (R := ℂ) v
  have hi := (Complex.nonneg_iff.mp h).2
  constructor
  · intro hv
    apply dotProduct_star_self_eq_zero.mp
    apply Complex.ext <;> simp_all
  · rintro rfl; simp

lemma sqnorm_nonneg {n : Type*} [Fintype n] (v : n → ℂ) : 0 ≤ sqnorm v := by
  exact (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg (R := ℂ) v)).1

lemma projection_pythagoras {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n ℂ}
    (hp : Pᴴ = P) (hi : P * P = P) (v : n → ℂ) :
    sqnorm (P *ᵥ v) + sqnorm (v - P *ᵥ v) = sqnorm v := by
  have hc : (1 - P)ᴴ = 1 - P := by simp [hp]
  have hic : (1 - P) * (1 - P) = 1 - P := by noncomm_ring [hi]
  have hv : v - P *ᵥ v = (1-P) *ᵥ v := by rw [sub_mulVec,one_mulVec]
  rw [hv, sqnorm_proj hp hi, sqnorm_proj hc hic]
  simp [quadratic, sqnorm, sub_mulVec, dotProduct_sub]

lemma projection_contract {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n ℂ}
    (hp : Pᴴ = P) (hi : P * P = P) (v : n → ℂ) : sqnorm (P *ᵥ v) ≤ sqnorm v := by
  linarith [projection_pythagoras hp hi v, sqnorm_nonneg (v - P *ᵥ v)]

lemma projection_eq_of_norm {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n ℂ}
    (hp : Pᴴ = P) (hi : P * P = P) (v : n → ℂ)
    (h : sqnorm (P *ᵥ v) = sqnorm v) : P *ᵥ v = v := by
  have hz := projection_pythagoras hp hi v
  rw [h] at hz
  exact (sub_eq_zero.mp ((sqnorm_zero _).mp (by linarith))).symm

lemma quadratic_sum {ι n : Type*} [Fintype n] (S : Finset ι) (P : ι → Matrix n n ℂ) (v : n → ℂ) :
    quadratic (∑ l ∈ S, P l) v = ∑ l ∈ S, quadratic (P l) v := by
  simp only [quadratic, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]

lemma quadratic_compress {n m : Type*} [Fintype n] [Fintype m] (P : Matrix n n ℂ)
    (V : Matrix n m ℂ) (v : m → ℂ) :
    quadratic (Vᴴ * P * V) v = quadratic P (V *ᵥ v) := by
  simp only [quadratic, Matrix.star_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]

lemma quadratic_one {n : Type*} [Fintype n] [DecidableEq n] (v : n → ℂ) :
    quadratic 1 v = sqnorm v := by simp [quadratic, sqnorm]

lemma proj_sum_norm {ι n : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (P : ι → Matrix n n ℂ) (hp : ∀ i, (P i)ᴴ = P i) (hi : ∀ i, P i * P i = P i)
    (hs : ∑ i, P i = 1) (v : n → ℂ) : ∑ i, sqnorm (P i *ᵥ v) = sqnorm v := by
  simp_rw [sqnorm_proj (hp _) (hi _)]
  rw [← quadratic_sum, hs, quadratic_one]

lemma proj_orthogonal {ι n : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
    (P : ι → Matrix n n ℂ) (hp : ∀ i, (P i)ᴴ = P i) (hi : ∀ i, P i * P i = P i)
    (hs : ∑ i, P i = 1) (i j : ι) (hij : i ≠ j) : P i * P j = 0 := by
  have hker : ∀ v : n → ℂ, P j *ᵥ (P i *ᵥ v) = 0 := by
    intro v
    have h := proj_sum_norm P hp hi hs (P i *ᵥ v)
    have hfix : P i *ᵥ (P i *ᵥ v) = P i *ᵥ v := by rw [Matrix.mulVec_mulVec, hi]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hfix, add_eq_right] at h
    have hj := Finset.single_le_sum (f := fun k => sqnorm (P k *ᵥ (P i *ᵥ v)))
      (fun k _ => sqnorm_nonneg _) (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
    rw [h] at hj
    exact (sqnorm_zero _).mp (le_antisymm hj (sqnorm_nonneg _))
  have hz : P j * P i = 0 := by
    ext a b
    have h := congrArg (fun v : n → ℂ => v a) (hker (Pi.single b 1))
    rw [Matrix.mulVec_mulVec] at h
    simpa [Matrix.mulVec_single] using h
  have he := congrArg Matrix.conjTranspose hz
  simpa [Matrix.conjTranspose_mul, hp] using he

lemma row_orthog {s : Level} {P : Square s} (h : P ∈ permutations s) (i j k : Vertex) (hjk : j ≠ k) :
    P i j * P i k = 0 :=
  proj_orthogonal (P i) (fun l => (h.2 i l).2) (fun l => (h.2 i l).1) (h.1.2.1 i) _ _ hjk

lemma col_orthog {s : Level} {P : Square s} (h : P ∈ permutations s) (i j k : Vertex) (hij : i ≠ j) :
    P i k * P j k = 0 :=
  proj_orthogonal (fun l => P l k) (fun l => (h.2 l k).2) (fun l => (h.2 l k).1) (h.1.2.2.1 k) _ _ hij

lemma adj_mismatch {s : Level} {P : Square s} (h : P ∈ permutations s)
    (x y z w : Vertex) (hxz : adjacent z x = true) (hyw : adjacent y w = false) :
    P x y * P z w = 0 := by
  have he := h.1.2.2.2 x w
  have he' := congrArg (fun t => P x y * t * P z w) he
  simp only [Matrix.mul_sum, Matrix.sum_mul] at he'
  have hl : (∑ k ∈ Finset.univ.filter (fun k => adjacent k w = true), P x y * P x k * P z w) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hne : y ≠ k := by rintro rfl; simp [hyw] at hk
    rw [row_orthog h x y k hne, Matrix.zero_mul]
  have hr : (∑ k ∈ Finset.univ.filter (fun k => adjacent k x = true), P x y * P k w * P z w) = P x y * P z w := by
    rw [Finset.sum_eq_single z]
    · rw [Matrix.mul_assoc, (h.2 z w).1]
    · intro k _ hne
      rw [Matrix.mul_assoc, col_orthog h k z w hne, Matrix.mul_zero]
    · simp [hxz]
  rw [hl, hr] at he'
  exact he'.symm

lemma adj_symm (a b : Vertex) : adjacent a b = adjacent b a := by decide +revert

def x0 : Vertex := (0,false)
def a0 : Vertex := (1,false)
def b0 : Vertex := (4,false)
def c0 : Vertex := (0,true)

lemma neighbors_x0 : Finset.univ.filter (fun k => adjacent k x0 = true) = {a0,b0,c0} := by decide
lemma adjacent_common (y z w : Vertex) (hy : adjacent y x0 = true) (hz : adjacent z x0 = true)
    (hyz : y ≠ z) (hyw : adjacent y w = true) (hzw : adjacent z w = true) : w = x0 := by
  decide +revert

lemma vec_relation {s : Level} {P : Square s} (h : P ∈ permutations s) (v : Fin s.val → ℂ)
    (hk : ∀ i j, adjacent i j = false → P i j *ᵥ v = 0)
    (y z : Vertex) (hy : adjacent y x0 = true) (hz : adjacent z x0 = true) (hyz : y ≠ z) :
    P x0 y *ᵥ v = P x0 y *ᵥ (P z x0 *ᵥ v) := by
  have hs : (∑ w, P z w *ᵥ v) = v := by rw [← Matrix.sum_mulVec, h.1.2.1, Matrix.one_mulVec]
  have he : P x0 y *ᵥ v = ∑ w, P x0 y *ᵥ (P z w *ᵥ v) := by rw [← Matrix.mulVec_sum, hs]
  rw [he, Finset.sum_eq_single x0]
  · intro w _ hne
    by_cases hzw : adjacent z w = false
    · simp [hk z w hzw]
    · have hyw : adjacent y w = false := by
        cases heq : adjacent y w
        · rfl
        · exact False.elim (hne (adjacent_common y z w hy hz hyz heq (Bool.eq_true_of_not_eq_false hzw)))
      rw [Matrix.mulVec_mulVec, adj_mismatch h x0 y z w hz hyw, Matrix.zero_mulVec]
  · simp

lemma x0_neighbors_symm (y : Vertex) : adjacent x0 y = adjacent y x0 := adj_symm _ _

lemma row_norm_three {s : Level} {P : Square s} (h : P ∈ permutations s) (v : Fin s.val → ℂ)
    (hk : ∀ i j, adjacent i j = false → P i j *ᵥ v = 0) :
    sqnorm (P x0 a0 *ᵥ v) + sqnorm (P x0 b0 *ᵥ v) + sqnorm (P x0 c0 *ᵥ v) = sqnorm v := by
  have hsum := proj_sum_norm (P x0) (fun l => (h.2 x0 l).2) (fun l => (h.2 x0 l).1) (h.1.2.1 x0) v
  have he : (∑ i, sqnorm (P x0 i *ᵥ v)) = ∑ i ∈ Finset.univ.filter (fun i => adjacent i x0 = true), sqnorm (P x0 i *ᵥ v) := by
    apply Eq.symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    have hfalse : adjacent x0 i = false := by rw [adj_symm]; simpa using hi
    rw [hk _ _ hfalse]
    simp [sqnorm]
  rw [he, neighbors_x0] at hsum
  simpa [show a0 ≠ b0 by decide, show a0 ≠ c0 by decide, show b0 ≠ c0 by decide, add_assoc] using hsum

lemma col_norm_three {s : Level} {P : Square s} (h : P ∈ permutations s) (v : Fin s.val → ℂ)
    (hk : ∀ i j, adjacent i j = false → P i j *ᵥ v = 0) :
    sqnorm (P a0 x0 *ᵥ v) + sqnorm (P b0 x0 *ᵥ v) + sqnorm (P c0 x0 *ᵥ v) = sqnorm v := by
  have hsum := proj_sum_norm (fun i => P i x0) (fun l => (h.2 l x0).2) (fun l => (h.2 l x0).1) (h.1.2.2.1 x0) v
  have he : (∑ i, sqnorm (P i x0 *ᵥ v)) = ∑ i ∈ Finset.univ.filter (fun i => adjacent i x0 = true), sqnorm (P i x0 *ᵥ v) := by
    apply Eq.symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    have hfalse : adjacent i x0 = false := by simpa using hi
    rw [hk _ _ hfalse]
    simp [sqnorm]
  rw [he, neighbors_x0] at hsum
  simpa [show a0 ≠ b0 by decide, show a0 ≠ c0 by decide, show b0 ≠ c0 by decide, add_assoc] using hsum

lemma no_forbidden_kernel {s : Level} {P : Square s} (h : P ∈ permutations s) (v : Fin s.val → ℂ)
    (hk : ∀ i j, adjacent i j = false → P i j *ᵥ v = 0) : v = 0 := by
  have hr := row_norm_three h v hk
  have hc := col_norm_three h v hk
  have hineq (y z : Vertex) (hy : adjacent y x0 = true) (hz : adjacent z x0 = true) (hne : y ≠ z) :
      sqnorm (P x0 y *ᵥ v) ≤ sqnorm (P z x0 *ᵥ v) := by
    rw [vec_relation h v hk y z hy hz hne]
    exact projection_contract (h.2 x0 y).2 (h.2 x0 y).1 _
  have hab := hineq a0 b0 (by decide) (by decide) (by decide)
  have hac := hineq a0 c0 (by decide) (by decide) (by decide)
  have hba := hineq b0 a0 (by decide) (by decide) (by decide)
  have hbc := hineq b0 c0 (by decide) (by decide) (by decide)
  have hca := hineq c0 a0 (by decide) (by decide) (by decide)
  have hcb := hineq c0 b0 (by decide) (by decide) (by decide)
  have hvec (y z : Vertex) (hy : adjacent y x0 = true) (hz : adjacent z x0 = true) (hne : y ≠ z)
      (he : sqnorm (P x0 y *ᵥ v) = sqnorm (P z x0 *ᵥ v)) : P x0 y *ᵥ v = P z x0 *ᵥ v := by
    rw [vec_relation h v hk y z hy hz hne]
    apply projection_eq_of_norm (h.2 x0 y).2 (h.2 x0 y).1
    rw [← vec_relation h v hk y z hy hz hne]
    exact he
  have hvab := hvec a0 b0 (by decide) (by decide) (by decide) (by linarith)
  have hvac := hvec a0 c0 (by decide) (by decide) (by decide) (by linarith)
  have hvbc := hvec b0 c0 (by decide) (by decide) (by decide) (by linarith)
  have hvcb := hvec c0 b0 (by decide) (by decide) (by decide) (by linarith)
  have hveq : P x0 a0 *ᵥ v = P x0 b0 *ᵥ v := hvac.trans hvbc.symm
  have hzero : P x0 a0 *ᵥ v = 0 := by
    have hh := congrArg (fun z => P x0 a0 *ᵥ z) hveq
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, (h.2 x0 a0).1,
      row_orthog h x0 a0 b0 (by decide), Matrix.zero_mulVec] at hh
    exact hh
  have hzero_b : P x0 b0 *ᵥ v = 0 := hveq.symm.trans hzero
  have hzero_c : P x0 c0 *ᵥ v = 0 := hvcb.trans (hvab.symm.trans hzero)
  rw [hzero, hzero_b, hzero_c] at hr
  have hz : sqnorm v = 0 := by simpa [sqnorm] using hr.symm
  exact (sqnorm_zero v).mp hz

def separated (s : Level) : Set (Square s) :=
  {X | X ∈ magic s ∧ ∀ v : Fin s.val → ℂ,
      (∀ i j, adjacent i j = false → X i j *ᵥ v = 0) → v = 0}

lemma separated_convex : matrixConvex separated := by
  constructor
  · intro s X h i j
    exact (h.1.1 i j).isHermitian.eq
  · intro k sizes X hX t V hV
    refine ⟨magic_convex.2 k sizes X (fun l => (hX l).1) t V hV, ?_⟩
    intro v hz
    have hv : ∀ l, V l *ᵥ v = 0 := by
      intro l
      apply (hX l).2
      intro i j hij
      have he : quadratic (∑ a, (V a)ᴴ * X a i j * V a) v = 0 := by
        simp [quadratic, hz i j hij]
      rw [quadratic_sum] at he
      simp_rw [quadratic_compress] at he
      have hnonneg (a : Fin k.val) : 0 ≤ quadratic (X a i j) (V a *ᵥ v) :=
        quad_nonneg ((hX a).1.1 i j) _
      have hle := Finset.single_le_sum (f := fun a => quadratic (X a i j) (V a *ᵥ v))
        (fun a _ => hnonneg a) (Finset.mem_univ l)
      rw [he] at hle
      exact (quad_zero_iff ((hX l).1.1 i j) _).mp (le_antisymm hle (hnonneg l))
    have hh := congrArg (fun M : Matrix (Fin t.val) (Fin t.val) ℂ => M *ᵥ v) hV
    rw [Matrix.sum_mulVec, Matrix.one_mulVec] at hh
    simp_rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, Finset.sum_const_zero] at hh
    exact hh.symm

lemma permutations_separated (s : Level) : permutations s ⊆ separated s := by
  intro P h
  exact ⟨h.1, fun v hv => no_forbidden_kernel h v hv⟩

def scalarLevel : Level := ⟨1, by decide⟩
def scalarWitness : Square scalarLevel := fun i j => if adjacent i j then (1/3 : ℂ) • 1 else 0

lemma adjacent_count (i : Vertex) : (Finset.univ.filter (fun j => adjacent i j = true)).card = 3 := by decide +revert

lemma scalarWitness_magic : scalarWitness ∈ magic scalarLevel := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    unfold scalarWitness
    split
    · exact Matrix.PosSemidef.smul Matrix.PosSemidef.one (by norm_num [Complex.nonneg_iff, Complex.div_re, Complex.normSq])
    · exact Matrix.PosSemidef.zero
  · intro i
    unfold scalarWitness
    rw [← Finset.sum_filter]
    simp [adjacent_count]
    ext a b
    by_cases hab : a = b <;> simp [Matrix.smul_apply, Matrix.ofNat_apply, Matrix.one_apply, hab]
  · intro j
    unfold scalarWitness
    simp_rw [adj_symm _ j]
    rw [← Finset.sum_filter]
    simp [adjacent_count]
    ext a b
    by_cases hab : a = b <;> simp [Matrix.smul_apply, Matrix.ofNat_apply, Matrix.one_apply, hab]
  · intro i j
    unfold scalarWitness
    simp_rw [adj_symm i]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    congr 1
    ext k
    simp [and_comm]

lemma scalarWitness_not_hull : scalarWitness ∉ hull scalarLevel := by
  intro h
  have hsep := h separated separated_convex permutations_separated
  let v : Fin scalarLevel.val → ℂ := fun _ => 1
  have hz : v = 0 := hsep.2 v (fun i j hij => by simp [scalarWitness,hij])
  have hh := congrFun hz (⟨0, by decide⟩ : Fin scalarLevel.val)
  simp [v] at hh

lemma petersen_result : (∀ s : Level, hull s ⊆ magic s) ∧
    ∃ (s : Level) (X : Square s), X ∈ magic s ∧ X ∉ hull s :=
  ⟨hull_subset, ⟨scalarLevel, scalarWitness, scalarWitness_magic, scalarWitness_not_hull⟩⟩
