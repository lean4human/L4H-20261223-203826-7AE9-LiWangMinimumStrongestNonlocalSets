import Mathlib
import Target

open scoped BigOperators ComplexOrder
open Polynomial Matrix


abbrev MeasuredLabel {n : ℕ} (d : Fin n → ℕ) (J : Finset (Fin n)) :=
  (i : {i : Fin n // i ∈ J}) → Fin (d i)

abbrev OrderedDistinct (k : ℕ) := {p : Fin k × Fin k // p.1 ≠ p.2}

theorem orderedDistinct_card (k : ℕ) :
    Fintype.card (OrderedDistinct k) = k*k-k := by
  classical
  have eq : ((Finset.univ : Finset (Fin k × Fin k)).filter fun p => p.1 ≠ p.2) =
      (Finset.univ : Finset (Fin k)).offDiag := by
    ext p
    simp [Finset.mem_offDiag]
  rw [Fintype.card_subtype, eq, Finset.offDiag_card]
  simp

noncomputable def overlapLinear {n k : ℕ} {d : Fin n → ℕ} (J : Finset (Fin n))
    (ψ : Fin k → LiWangLabel d → ℂ) (a b : Fin k) :
      Matrix (MeasuredLabel d J) (MeasuredLabel d J) ℂ →ₗ[ℂ] ℂ where
  toFun E := LiWangOverlap J E (ψ a) (ψ b)
  map_add' E F := by
    classical
    simp only [LiWangOverlap, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c E := by
    classical
    simp only [LiWangOverlap, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    ring

noncomputable def augmentedOverlap {n k : ℕ} {d : Fin n → ℕ} (J : Finset (Fin n))
    (ψ : Fin k → LiWangLabel d → ℂ) (z : MeasuredLabel d J) :
      Matrix (MeasuredLabel d J) (MeasuredLabel d J) ℂ →ₗ[ℂ] (Option (OrderedDistinct k) → ℂ) where
  toFun E p := match p with
    | none => E z z
    | some q => overlapLinear J ψ q.val.1 q.val.2 E
  map_add' E F := by
    funext p
    cases p <;> simp [Matrix.add_apply, Pi.add_apply]
  map_smul' c E := by
    funext p
    cases p <;> simp [Matrix.smul_apply, Pi.smul_apply]

theorem augmentedOverlap_inj {n k : ℕ} {d : Fin n → ℕ} (J : Finset (Fin n))
    (ψ : Fin k → LiWangLabel d → ℂ) (z : MeasuredLabel d J) (hs : LiWangStable J ψ) :
    Function.Injective (augmentedOverlap J ψ z) := by
  classical
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro E hE
  have hzero : augmentedOverlap J ψ z E = 0 := LinearMap.mem_ker.mp hE
  have eig (a b : Fin k) (hne : a ≠ b) : LiWangOverlap J E (ψ a) (ψ b) = 0 :=
    congrFun hzero (some ⟨(a,b),hne⟩)
  obtain ⟨c,hc⟩ := hs E eig
  have hz : E z z = 0 := congrFun hzero none
  have hc0 : c = 0 := by simpa [hc] using hz
  ext u v
  simp [hc u v, hc0]

theorem stable_cut_size_bound {n k : ℕ} {d : Fin n → ℕ} (J : Finset (Fin n))
    (ψ : Fin k → LiWangLabel d → ℂ) (z : MeasuredLabel d J)
    (hs : LiWangStable J ψ) (hlarge : 2 ≤ Fintype.card (MeasuredLabel d J)) :
    Fintype.card (MeasuredLabel d J) + 1 ≤ k := by
  classical
  have rank := LinearMap.finrank_le_finrank_of_injective (augmentedOverlap_inj J ψ z hs)
  rw [Module.finrank_matrix, Module.finrank_fintype_fun_eq_card, Fintype.card_option, orderedDistinct_card] at rank
  simp only [Module.finrank_self, mul_one] at rank
  let D := Fintype.card (MeasuredLabel d J)
  change D*D ≤ k*k-k+1 at rank
  change D+1 ≤ k
  by_contra! h
  have hkl : k ≤ D := by omega
  have hprod : k*k-k ≤ D*(D-1) := by
    rw [show k*k-k = k*(k-1) by rw [Nat.mul_sub_left_distrib, Nat.mul_one]]
    exact Nat.mul_le_mul hkl (by omega)
  have hstrict : D*(D-1)+1 < D*D := by
    rw [Nat.mul_sub_left_distrib]
    simp only [Nat.mul_one]
    have hm : D ≤ D * D := by
      conv_lhs => rw [← Nat.mul_one D]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  omega



def cycleVector {d : ℕ} (i : Fin d) (s : Bool) (j : Fin d) : ℂ :=
  if s then (if j = finRotate d i then 2 else 0) else (if j = i then 1 else 0)

def cycleExtra {d : ℕ} (s : Bool) (_ : Fin d) : ℂ := if s then -1 else 2

noncomputable def cycleOverlap {d : ℕ} (E : Matrix (Fin d) (Fin d) ℂ)
    (x y : Bool → Fin d → ℂ) : ℂ :=
  ∑ s : Bool, ∑ i : Fin d, ∑ j : Fin d, star (x s i) * E i j * y s j

theorem cycleOverlap_vectors {d : ℕ} (E : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    cycleOverlap E (cycleVector i) (cycleVector j) =
      E i j + 4 * E (finRotate d i) (finRotate d j) := by
  classical
  simp [cycleOverlap, cycleVector, apply_ite star, ite_mul, mul_ite]
  ring

theorem cycleOverlap_extra {d : ℕ} (E : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) :
    cycleOverlap E (cycleVector i) cycleExtra =
      2 * (∑ j : Fin d, E i j) - 2 * (∑ j : Fin d, E (finRotate d i) j) := by
  classical
  simp [cycleOverlap, cycleVector, cycleExtra, apply_ite star, ite_mul,
    ← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
  ring

theorem cycle_offdiag_zero {d : ℕ} (E : Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ i j, i ≠ j → cycleOverlap E (cycleVector i) (cycleVector j) = 0)
    (i j : Fin d) (hne : i ≠ j) : E i j = 0 := by
  let s := (Finset.univ : Finset (Fin d)).offDiag
  have mem (a b : Fin d) (hab : a ≠ b) : (a,b) ∈ s := by
    simp [s, Finset.mem_offDiag, hab]
  obtain ⟨⟨a,b⟩, hab, max⟩ := s.exists_max_image (fun p => ‖E p.1 p.2‖) ⟨(i,j), mem i j hne⟩
  have neq : a ≠ b := (Finset.mem_offDiag.mp hab).2.2
  let r := finRotate d
  have hp := max (r.symm a, r.symm b) (mem _ _ (r.symm.injective.ne neq))
  have equation := h (r.symm a) (r.symm b) (r.symm.injective.ne neq)
  rw [cycleOverlap_vectors, r.apply_symm_apply, r.apply_symm_apply] at equation
  have neg : E (r.symm a) (r.symm b) = -(4 * E a b) := eq_neg_of_add_eq_zero_left equation
  change ‖E (r.symm a) (r.symm b)‖ ≤ ‖E a b‖ at hp
  rw [neg, norm_neg, norm_mul] at hp
  norm_num at hp
  have zero : ‖E a b‖ = 0 := by linarith [norm_nonneg (E a b)]
  have bound := max (i,j) (mem i j hne)
  change ‖E i j‖ ≤ ‖E a b‖ at bound
  exact norm_eq_zero.mp (le_antisymm (bound.trans_eq zero) (norm_nonneg _))

theorem cyclic_witness_scalar {d : ℕ} [NeZero d] (E : Matrix (Fin d) (Fin d) ℂ)
    (hv : ∀ i j, i ≠ j → cycleOverlap E (cycleVector i) (cycleVector j) = 0)
    (hu : ∀ i, cycleOverlap E (cycleVector i) cycleExtra = 0) :
    ∃ c : ℂ, ∀ i j, E i j = if i = j then c else 0 := by
  have off := cycle_offdiag_zero E hv
  have rows (i : Fin d) : ∑ j : Fin d, E i j = E i i := by
    rw [Finset.sum_eq_single i]
    · exact fun j _ h => off i j h.symm
    · simp
  have next (i : Fin d) : E (finRotate d i) (finRotate d i) = E i i := by
    have hi := hu i
    rw [cycleOverlap_extra, rows, rows] at hi
    linear_combination -(1/2 : ℂ) * hi
  have invariant (k : ℕ) (i : Fin d) :
      E ((finRotate d)^[k] i) ((finRotate d)^[k] i) = E i i := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', next]
      exact ih
  refine ⟨E 0 0, fun i j => ?_⟩
  split
  · next eq =>
      subst j
      have result := invariant i.val 0
      rw [← finCycle_eq_finRotate_iterate (k := i)] at result
      simpa [finCycle_apply] using result
  · exact off i j ‹i ≠ j›



noncomputable def crossInner {I K : Type*} [Fintype I] [Fintype K]
    (E : Matrix I I ℂ) (x y : K → I → ℂ) : ℂ :=
  ∑ w : K, ∑ u : I, ∑ v : I, star (x w u) * E u v * y w v

theorem crossInner_equiv {I K I' K' : Type*} [Fintype I] [Fintype K]
    [Fintype I'] [Fintype K'] (e : I ≃ I') (f : K ≃ K')
    (E : Matrix I I ℂ) (x y : K' → I' → ℂ) :
    crossInner E (fun w u => x (f w) (e u)) (fun w u => y (f w) (e u)) =
      crossInner (Matrix.of fun u v => E (e.symm u) (e.symm v)) x y := by
  classical
  unfold crossInner
  apply Fintype.sum_equiv f
  intro w
  apply Fintype.sum_equiv e
  intro u
  apply Fintype.sum_equiv e
  intro v
  simp

theorem join_left_right {n : ℕ} {d : Fin n → ℕ} (J : Finset (Fin n))
    (x : LiWangLabel d) :
    LiWangJoin J (fun u => x u.val) (fun w => x w.val) = x := by
  funext i
  by_cases h : i ∈ J <;> simp [LiWangJoin,h]

theorem restrict_join_left {n : ℕ} {d : Fin n → ℕ} (J : Finset (Fin n))
    (u : (i : {i : Fin n // i ∈ J}) → Fin (d i))
    (w : (i : {i : Fin n // i ∉ J}) → Fin (d i)) :
    (fun i : {i : Fin n // i ∈ J} => LiWangJoin J u w i.val) = u := by
  funext i
  simp [LiWangJoin,i.property]

theorem restrict_join_right {n : ℕ} {d : Fin n → ℕ} (J : Finset (Fin n))
    (u : (i : {i : Fin n // i ∈ J}) → Fin (d i))
    (w : (i : {i : Fin n // i ∉ J}) → Fin (d i)) :
    (fun i : {i : Fin n // i ∉ J} => LiWangJoin J u w i.val) = w := by
  funext i
  simp [LiWangJoin,i.property]

noncomputable def restrictEquiv {n : ℕ} (d : Fin n → ℕ) (J : Finset (Fin n)) :
    LiWangLabel d ≃ (((i : {i : Fin n // i ∉ J}) → Fin (d i)) ×
      ((i : {i : Fin n // i ∈ J}) → Fin (d i))) where
  toFun x := (fun w => x w.val, fun u => x u.val)
  invFun p := LiWangJoin J p.2 p.1
  left_inv := join_left_right J
  right_inv p := Prod.ext (restrict_join_right J p.2 p.1) (restrict_join_left J p.2 p.1)




theorem eval_coefficient_conj (t : ℝ) (p : ℂ[X]) :
    (p.map (starRingEnd ℂ)).eval (t : ℂ) = star (p.eval (t : ℂ)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq]
  | monomial n a => simp [Complex.conj_ofReal]

theorem exists_real_avoiding_polys {ι : Type*} (S : Finset ι) (p : ι → ℂ[X])
    (h : ∀ i ∈ S, p i ≠ 0) : ∃ t : ℝ, ∀ i ∈ S, (p i).eval (t : ℂ) ≠ 0 := by
  classical
  let bad (i : ι) : Set ℝ := fun t => (t : ℂ) ∈ (p i).roots
  have finite : (⋃ i ∈ (S : Set ι), bad i).Finite := by
    apply S.finite_toSet.biUnion
    intro i _
    exact ((p i).roots.finite_toSet).preimage Complex.ofReal_injective.injOn
  obtain ⟨t, ht⟩ := finite.exists_notMem
  refine ⟨t, fun i hi he => ht ?_⟩
  exact Set.mem_iUnion₂.mpr ⟨i, hi, (Polynomial.mem_roots (h i hi)).mpr he⟩

def determinantProjection {α m : Type*} [Fintype α] [Fintype m] [DecidableEq m] {R : Type*}
    [CommRing R] (B : Matrix α m R) (dual : Matrix m α R) (z : Matrix α Unit R) :
    Matrix α Unit R :=
  (dual * B).det • z - B * ((dual * B).adjugate * (dual * z))

theorem dual_determinantProjection {α m : Type*} [Fintype α] [Fintype m] [DecidableEq m]
    {R : Type*} [CommRing R] (B : Matrix α m R) (dual : Matrix m α R)
    (z : Matrix α Unit R) :
    dual * determinantProjection B dual z = 0 := by
  rw [determinantProjection, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul, sub_self]

theorem determinantProjection_fixed {α m : Type*} [Fintype α] [Fintype m] [DecidableEq m]
    {R : Type*} [CommRing R] (B : Matrix α m R) (dual : Matrix m α R) (z : Matrix α Unit R)
    (hB : dual * B = 1) (hz : dual * z = 0) :
    determinantProjection B dual z = z := by
  simp [determinantProjection, hB, hz]

theorem map_determinantProjection {α m : Type*} [Fintype α] [Fintype m] [DecidableEq m]
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (B : Matrix α m R) (dual : Matrix m α R) (z : Matrix α Unit R) :
    (determinantProjection B dual z).map f =
      determinantProjection (B.map f) (dual.map f) (z.map f) := by
  have hd : ((dual * B).det |> f) = (dual.map f * B.map f).det := by
    rw [RingHom.map_det]
    congr 1
    exact Matrix.map_mul
  have ha : (dual * B).adjugate.map f = (dual.map f * B.map f).adjugate := by
    change f.mapMatrix (dual * B).adjugate = _
    rw [RingHom.map_adjugate]
    congr 1
    exact Matrix.map_mul
  have pref (a : R) (X : Matrix α Unit R) :
      (a • X).map f = f a • X.map f := by
    ext i j
    simp [Matrix.smul_apply, smul_eq_mul]
  unfold determinantProjection
  have subtract (X Y : Matrix α Unit R) : (X-Y).map f = X.map f - Y.map f := by
    ext i j
    exact map_sub f _ _
  rw [subtract, pref, hd, Matrix.map_mul, Matrix.map_mul, ha, Matrix.map_mul]


noncomputable def polyAdjoint {α β : Type*} (M : Matrix α β ℂ[X]) : Matrix β α ℂ[X] :=
  fun i j => (M j i).map (starRingEnd ℂ)

theorem map_polyAdjoint {α β : Type*} (t : ℝ) (M : Matrix α β ℂ[X]) :
    (polyAdjoint M).map (evalRingHom (t : ℂ)) =
      (M.map (evalRingHom (t : ℂ))).conjTranspose := by
  ext i j
  exact eval_coefficient_conj t (M j i)

def framePrefix {α R : Type*} {k : ℕ} (Z : Fin k → α → R) (i : Fin k) :
    Matrix α (Fin i.val) R :=
  fun u j => Z ⟨j.val, j.isLt.trans i.isLt⟩ u

def frameColumn {α R : Type*} {k : ℕ} (Z : Fin k → α → R) (i : Fin k) :
    Matrix α Unit R :=
  fun u _ => Z i u

noncomputable def projectedColumn {α : Type*} [Fintype α] {k : ℕ}
    (Z : Fin k → α → ℂ[X]) (i : Fin k) : Matrix α Unit ℂ[X] :=
  determinantProjection (framePrefix Z i) (polyAdjoint (framePrefix Z i)) (frameColumn Z i)

noncomputable def evaluatedFrame {α : Type*} [Fintype α] {k : ℕ}
    (Z : Fin k → α → ℂ[X]) (t : ℝ) (i : Fin k) (u : α) : ℂ :=
  (projectedColumn Z i u ()).eval (t : ℂ)

theorem eval_projectedColumn {α : Type*} [Fintype α] {k : ℕ}
    (Z : Fin k → α → ℂ[X]) (t : ℝ) (i : Fin k) :
    (projectedColumn Z i).map (evalRingHom (t : ℂ)) =
      determinantProjection (framePrefix (fun j u => (Z j u).eval (t : ℂ)) i)
        (framePrefix (fun j u => (Z j u).eval (t : ℂ)) i).conjTranspose
        (frameColumn (fun j u => (Z j u).eval (t : ℂ)) i) := by
  unfold projectedColumn
  rw [map_determinantProjection, map_polyAdjoint]
  rfl

theorem evaluatedFrame_fixed {α : Type*} [Fintype α] {k : ℕ}
    (Z : Fin k → α → ℂ[X]) (t : ℝ)
    (h : ∀ a b : Fin k, (∑ u : α, star ((Z a u).eval (t : ℂ)) * (Z b u).eval (t : ℂ)) =
      if a = b then 1 else 0) :
    evaluatedFrame Z t = fun i x => (Z i x).eval (t : ℂ) := by
  funext i x
  let F : Fin k → α → ℂ := fun j u => (Z j u).eval (t : ℂ)
  let B := framePrefix F i
  let z := frameColumn F i
  have gram : B.conjTranspose * B = 1 := by
    ext a b
    have relate : (⟨a.val, a.isLt.trans i.isLt⟩ : Fin k) =
        ⟨b.val, b.isLt.trans i.isLt⟩ ↔ a = b := by
      simp [Fin.ext_iff]
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, framePrefix, Matrix.one_apply,
      relate, B, F] using h ⟨a.val,a.isLt.trans i.isLt⟩ ⟨b.val,b.isLt.trans i.isLt⟩
  have perpendicular : B.conjTranspose * z = 0 := by
    ext a b
    have ane : (⟨a.val,a.isLt.trans i.isLt⟩ : Fin k) ≠ i := by
      intro heq
      have hv := congrArg Fin.val heq
      exact a.isLt.ne hv
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, framePrefix, frameColumn,
      Matrix.zero_apply, B, z, F, ane, ite_false] using h ⟨a.val,a.isLt.trans i.isLt⟩ i
  have eq : (projectedColumn Z i).map (evalRingHom (t : ℂ)) = z := by
    rw [eval_projectedColumn]
    exact determinantProjection_fixed B B.conjTranspose z gram perpendicular
  exact congrFun (congrFun eq x) ()

noncomputable def interpolateFrame {α ι : Type*} {k : ℕ} (S : Finset ι)
    (node : ι → ℝ) (F : ι → Fin k → α → ℂ) : Fin k → α → ℂ[X] :=
  by
    classical
    exact fun i x => Lagrange.interpolate S (fun c => (node c : ℂ)) (fun c => F c i x)

theorem interpolateFrame_at {α ι : Type*} {k : ℕ} (S : Finset ι) (node : ι → ℝ)
    (hnode : Function.Injective node) (F : ι → Fin k → α → ℂ) {c : ι} (hc : c ∈ S)
    (i : Fin k) (x : α) : (interpolateFrame S node F i x).eval (node c : ℂ) = F c i x := by
  classical
  exact Lagrange.eval_interpolate_at_node (fun c => F c i x)
    (fun _ _ _ _ heq => hnode (Complex.ofReal_injective heq)) hc


theorem projectedFrame_orthogonal {α : Type*} [Fintype α] {k : ℕ}
    (Z : Fin k → α → ℂ[X]) (t : ℝ) (i j : Fin k) (hij : i ≠ j) :
    ∑ u : α, star (evaluatedFrame Z t i u) * evaluatedFrame Z t j u = 0 := by
  have before (a b : Fin k) (hab : a < b) :
      ∑ u : α, star ((Z a u).eval (t : ℂ)) * evaluatedFrame Z t b u = 0 := by
    let F : Fin k → α → ℂ := fun j u => (Z j u).eval (t : ℂ)
    let B := framePrefix F b
    have h := dual_determinantProjection B B.conjTranspose (frameColumn F b)
    rw [← eval_projectedColumn Z t b] at h
    exact congrFun (congrFun h ⟨a.val,hab⟩) ()
  have after (a b : Fin k) (hab : a < b) :
      ∑ u : α, star (evaluatedFrame Z t a u) * evaluatedFrame Z t b u = 0 := by
    let F : Fin k → α → ℂ := fun j u => (Z j u).eval (t : ℂ)
    let A := framePrefix F a
    let col := frameColumn F a
    let B : Matrix α Unit ℂ := (projectedColumn Z b).map (evalRingHom (t : ℂ))
    have hl : col.conjTranspose * B = 0 := by
      ext i j
      cases i
      cases j
      exact before a b hab
    have hA : A.conjTranspose * B = 0 := by
      ext i j
      cases j
      exact before ⟨i.val,i.isLt.trans a.isLt⟩ b (i.isLt.trans hab)
    have eq : ((projectedColumn Z a).map (evalRingHom (t : ℂ))).conjTranspose * B = 0 := by
      rw [eval_projectedColumn]
      change (determinantProjection A A.conjTranspose col).conjTranspose * B = 0
      rw [determinantProjection, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_mul, Matrix.sub_mul, Matrix.smul_mul, hl, smul_zero,
        Matrix.mul_assoc, hA, Matrix.mul_zero, sub_zero]
    exact congrFun (congrFun eq ()) ()
  rcases lt_or_gt_of_ne hij with h | h
  · exact after i j h
  · have hh := congrArg (starRingEnd ℂ) (after j i h)
    rw [map_sum, map_zero] at hh
    simp only [map_mul, starRingEnd_apply, star_star] at hh
    simpa only [mul_comm] using hh



noncomputable def tensorInner {α : Type*} [Fintype α] (f g : α → ℂ) : ℂ :=
  ∑ u, star (f u) * g u

theorem tensorInner_scale {α : Type*} [Fintype α] (f g : α → ℂ) (a b : ℂ) :
    tensorInner (fun u => a * f u) (fun u => b * g u) =
      star a * b * tensorInner f g := by
  simp only [tensorInner, star_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  ring

theorem tensorInner_conj {α : Type*} [Fintype α] (f g : α → ℂ) :
    star (tensorInner f g) = tensorInner g f := by
  change starRingEnd ℂ _ = _
  simp only [tensorInner, map_sum, map_mul, starRingEnd_apply, star_star]
  apply Finset.sum_congr rfl
  intro u _
  ring

noncomputable def squaredMass {α : Type*} [Fintype α] (f : α → ℂ) : ℝ :=
  ∑ u, Complex.normSq (f u)

theorem squaredMass_inner {α : Type*} [Fintype α] (f : α → ℂ) :
    (squaredMass f : ℂ) = tensorInner f f := by
  simp only [squaredMass, tensorInner, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self,
    starRingEnd_apply]

theorem squaredMass_pos {α : Type*} [Fintype α] {f : α → ℂ} (h : f ≠ 0) :
    0 < squaredMass f := by
  classical
  by_contra! hn
  have hs : 0 ≤ squaredMass f := Finset.sum_nonneg (fun x _ => Complex.normSq_nonneg (f x))
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => Complex.normSq_nonneg (f x))).mp
    (le_antisymm hn hs)
  apply h
  funext x
  exact Complex.normSq_eq_zero.mp (hz x (Finset.mem_univ _))

noncomputable def normalizingScalar {α : Type*} [Fintype α] (f : α → ℂ) : ℂ :=
  ((Real.sqrt (squaredMass f))⁻¹ : ℝ)

theorem normalizingScalar_ne_zero {α : Type*} [Fintype α] {f : α → ℂ} (hf : f ≠ 0) :
    normalizingScalar f ≠ 0 := by
  simp [normalizingScalar, (Real.sqrt_pos.2 (squaredMass_pos hf)).ne']

theorem normalized_inner {α : Type*} [Fintype α] {I : Type*} [DecidableEq I]
    (f : I → α → ℂ) (hn : ∀ i, f i ≠ 0)
    (ho : ∀ a b, a ≠ b → tensorInner (f a) (f b) = 0) (a b : I) :
    tensorInner (fun u => normalizingScalar (f a) * f a u)
      (fun u => normalizingScalar (f b) * f b u) = if a = b then 1 else 0 := by
  rw [tensorInner_scale]
  split
  · rename_i hab
    subst b
    rw [← squaredMass_inner]
    unfold normalizingScalar
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_one]
    congr 1
    have hsq := Real.sq_sqrt (le_of_lt (squaredMass_pos (hn a)))
    have hp := Real.sqrt_pos.2 (squaredMass_pos (hn a))
    field_simp
    exact hsq.symm
  · rw [ho _ _ ‹a ≠ b›, mul_zero]

theorem liWangOverlap_scale {n : ℕ} {d : Fin n → ℕ} (J : Finset (Fin n))
    (E : Matrix ((i : {i : Fin n // i ∈ J}) → Fin (d i))
      ((i : {i : Fin n // i ∈ J}) → Fin (d i)) ℂ) (x y : LiWangLabel d → ℂ) (a b : ℂ) :
    LiWangOverlap J E (fun u => a * x u) (fun u => b * y u) =
      star a * b * LiWangOverlap J E x y := by
  classical
  simp only [LiWangOverlap, star_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem stable_scale {n k : ℕ} {d : Fin n → ℕ} (J : Finset (Fin n))
    (f : Fin k → LiWangLabel d → ℂ) (c : Fin k → ℂ) (hc : ∀ i, c i ≠ 0)
    (hs : LiWangStable J f) : LiWangStable J (fun i u => c i * f i u) := by
  classical
  intro E hE
  apply hs E
  intro a b hab
  have hh := hE a b hab
  rw [liWangOverlap_scale] at hh
  exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (star_ne_zero.mpr (hc a)) (hc b))




theorem det_nonzero_of_injective_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (h : Function.Injective A.mulVec) : A.det ≠ 0 := by
  have hker : (Matrix.toLin' A).ker = ⊥ :=
    LinearMap.ker_eq_bot.mpr (fun x y eq => h (by simpa only [Matrix.toLin'_apply] using eq))
  obtain ⟨B,hB⟩ := LinearMap.exists_leftInverse_of_injective (f := Matrix.toLin' A) hker
  apply Matrix.det_ne_zero_of_left_inverse (B := Matrix.toLin'.symm B)
  apply Matrix.toLin'.injective
  simpa only [Matrix.toLin'_mul, LinearEquiv.apply_symm_apply, Matrix.toLin'_one] using hB

noncomputable def polyOverlap {n : ℕ} {d : Fin n → ℕ} (J : Finset (Fin n))
    (E : Matrix (MeasuredLabel d J) (MeasuredLabel d J) ℂ[X])
    (x y : LiWangLabel d → ℂ[X]) : ℂ[X] := by
  classical
  exact ∑ w : (i : {i : Fin n // i ∉ J}) → Fin (d i),
    ∑ u : MeasuredLabel d J, ∑ v : MeasuredLabel d J,
      (x (LiWangJoin J u w)).map (starRingEnd ℂ) * E u v * y (LiWangJoin J v w)

theorem polyOverlap_eval {n : ℕ} {d : Fin n → ℕ} (J : Finset (Fin n))
    (E : Matrix (MeasuredLabel d J) (MeasuredLabel d J) ℂ[X])
    (x y : LiWangLabel d → ℂ[X]) (t : ℝ) :
    (polyOverlap J E x y).eval (t : ℂ) =
      LiWangOverlap J (E.map (evalRingHom (t : ℂ)))
        (fun u => (x u).eval (t : ℂ)) (fun u => (y u).eval (t : ℂ)) := by
  classical
  simp only [polyOverlap, LiWangOverlap, eval_finsetSum, eval_mul, eval_coefficient_conj,
    Matrix.map_apply]
  rfl

noncomputable def unitMatrixEntry {R I : Type*} [Zero R] [One R] [DecidableEq I]
    (p : I × I) : Matrix I I R := fun u v => if (u,v) = p then 1 else 0

theorem unitMatrixEntry_sum {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (E : Matrix I I R) : ∑ p : I × I, E p.1 p.2 • unitMatrixEntry p = E := by
  ext u v
  simp [unitMatrixEntry, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_ite]

noncomputable def polyAugmented {n k : ℕ} {d : Fin n → ℕ} (J : Finset (Fin n))
    (F : Fin k → LiWangLabel d → ℂ[X]) (z : MeasuredLabel d J) :
    Matrix (Option (OrderedDistinct k)) (MeasuredLabel d J × MeasuredLabel d J) ℂ[X] := by
  classical
  exact fun row p => match row with
    | none => unitMatrixEntry p z z
    | some q => polyOverlap J (unitMatrixEntry p) (F q.val.1) (F q.val.2)

theorem eval_polyAugmented_mulVec {n k : ℕ} {d : Fin n → ℕ} (J : Finset (Fin n))
    (F : Fin k → LiWangLabel d → ℂ[X]) (z : MeasuredLabel d J) (t : ℝ)
    (E : Matrix (MeasuredLabel d J) (MeasuredLabel d J) ℂ) :
    ((polyAugmented J F z).map (evalRingHom (t : ℂ))).mulVec (fun p => E p.1 p.2) =
      augmentedOverlap J (fun i u => (F i u).eval (t : ℂ)) z E := by
  classical
  let ψ : Fin k → LiWangLabel d → ℂ := fun i u => (F i u).eval (t : ℂ)
  have basisMap (p : MeasuredLabel d J × MeasuredLabel d J) :
      (unitMatrixEntry (R := ℂ[X]) p).map (evalRingHom (t : ℂ)) = unitMatrixEntry (R := ℂ) p := by
    ext u v
    by_cases eq : (u,v)=p <;> simp [unitMatrixEntry, eq]
  funext row
  have entry (p : MeasuredLabel d J × MeasuredLabel d J) :
      ((polyAugmented J F z).map (evalRingHom (t : ℂ))) row p =
        augmentedOverlap J ψ z (unitMatrixEntry p) row := by
    cases row with
    | none =>
      change (unitMatrixEntry (R := ℂ[X]) p z z).eval (t : ℂ) = unitMatrixEntry (R := ℂ) p z z
      exact congrFun (congrFun (basisMap p) z) z
    | some q =>
      change (polyOverlap J (unitMatrixEntry p) (F q.val.1) (F q.val.2)).eval (t : ℂ) = _
      rw [polyOverlap_eval, basisMap]
      rfl
  simp only [Matrix.mulVec, dotProduct, entry]
  conv_rhs =>
    rw [← unitMatrixEntry_sum E, map_sum]
  simp only [LinearMap.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro p _
  ring

theorem polyAugmented_inj_of_stable {n k : ℕ} {d : Fin n → ℕ} (J : Finset (Fin n))
    (F : Fin k → LiWangLabel d → ℂ[X]) (z : MeasuredLabel d J) (t : ℝ)
    (hs : LiWangStable J (fun i u => (F i u).eval (t : ℂ))) :
    Function.Injective ((polyAugmented J F z).map (evalRingHom (t : ℂ))).mulVec := by
  intro a b hab
  let A : Matrix (MeasuredLabel d J) (MeasuredLabel d J) ℂ := fun u v => a (u,v)
  let B : Matrix (MeasuredLabel d J) (MeasuredLabel d J) ℂ := fun u v => b (u,v)
  let M := (polyAugmented J F z).map (evalRingHom (t : ℂ))
  change M.mulVec (fun p => A p.1 p.2) = M.mulVec (fun p => B p.1 p.2) at hab
  dsimp only [M] at hab
  rw [eval_polyAugmented_mulVec, eval_polyAugmented_mulVec] at hab
  have eq := augmentedOverlap_inj J _ z hs hab
  funext p
  exact congrFun (congrFun eq p.1) p.2

theorem overlap_id {n k : ℕ} {d : Fin n → ℕ} (J : Finset (Fin n))
    (ψ : Fin k → LiWangLabel d → ℂ) (a b : Fin k) :
    LiWangOverlap J 1 (ψ a) (ψ b) = tensorInner (ψ a) (ψ b) := by
  classical
  unfold LiWangOverlap tensorInner
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  let g (u : LiWangLabel d) := star (ψ a u) * ψ b u
  let eq := (restrictEquiv d J).symm
  calc
    _ = ∑ p, g (eq p) := (Fintype.sum_prod_type (fun p => g (eq p))).symm
    _ = _ := Fintype.sum_equiv eq _ _ (fun _ => rfl)

theorem stable_of_augmentedOverlap_inj {n k : ℕ} {d : Fin n → ℕ} (J : Finset (Fin n))
    (ψ : Fin k → LiWangLabel d → ℂ) (z : MeasuredLabel d J)
    (orth : ∀ a b : Fin k, a ≠ b → tensorInner (ψ a) (ψ b) = 0)
    (hi : Function.Injective (augmentedOverlap J ψ z)) :
    LiWangStable J ψ := by
  classical
  intro E hE
  have images : augmentedOverlap J ψ z E = augmentedOverlap J ψ z (E z z • 1) := by
    funext row
    cases row with
    | none => simp [augmentedOverlap]
    | some q =>
      change overlapLinear J ψ q.val.1 q.val.2 E =
        overlapLinear J ψ q.val.1 q.val.2 (E z z • 1)
      rw [LinearMap.map_smul]
      change LiWangOverlap J E (ψ q.val.1) (ψ q.val.2) =
        E z z * LiWangOverlap J 1 (ψ q.val.1) (ψ q.val.2)
      rw [hE _ _ q.property, overlap_id, orth _ _ q.property, mul_zero]
  refine ⟨E z z,fun u v => ?_⟩
  have hval := congrFun (congrFun (hi images) u) v
  by_cases h : u = v <;> simpa [h, Matrix.smul_apply, Matrix.one_apply] using hval

noncomputable def augmentedGram {n k : ℕ} {d : Fin n → ℕ} (J : Finset (Fin n))
    (F : Fin k → LiWangLabel d → ℂ[X]) (z : MeasuredLabel d J) :
    Matrix (MeasuredLabel d J × MeasuredLabel d J) (MeasuredLabel d J × MeasuredLabel d J) ℂ[X] := by
  classical
  exact polyAdjoint (polyAugmented J F z) * polyAugmented J F z

theorem augmentedGram_eval_det {n k : ℕ} {d : Fin n → ℕ} (J : Finset (Fin n))
    (F : Fin k → LiWangLabel d → ℂ[X]) (z : MeasuredLabel d J) (t : ℝ) :
    by
      classical
      let A := (polyAugmented J F z).map (evalRingHom (t : ℂ))
      exact (augmentedGram J F z).det.eval (t : ℂ) = (A.conjTranspose * A).det := by
  classical
  change (evalRingHom (t : ℂ)) _ = _
  rw [RingHom.map_det]
  change (augmentedGram J F z |>.map (evalRingHom (t : ℂ))).det = _
  rw [augmentedGram, Matrix.map_mul, map_polyAdjoint]

theorem augmentedGram_ne_of_stable {n k : ℕ} {d : Fin n → ℕ} (J : Finset (Fin n))
    (F : Fin k → LiWangLabel d → ℂ[X]) (z : MeasuredLabel d J) (t : ℝ)
    (hs : LiWangStable J (fun i u => (F i u).eval (t : ℂ))) :
    by
      classical
      exact (augmentedGram J F z).det ≠ 0 := by
  classical
  intro zero
  have eq := augmentedGram_eval_det J F z t
  rw [zero, eval_zero] at eq
  let A := (polyAugmented J F z).map (evalRingHom (t : ℂ))
  have inj := polyAugmented_inj_of_stable J F z t hs
  have gram : Function.Injective (A.conjTranspose * A).mulVec := by
    have mapInj : Function.Injective A.mulVecLin := by
      intro v w h
      exact inj h
    have hker : (A.conjTranspose * A).mulVecLin.ker = ⊥ := by
      rw [Matrix.ker_mulVecLin_conjTranspose_mul_self, LinearMap.ker_eq_bot]
      exact mapInj
    exact fun _ _ h => (LinearMap.ker_eq_bot.mp hker) h
  exact det_nonzero_of_injective_mulVec _ gram eq.symm

theorem stable_of_det_eval_ne {n k : ℕ} {d : Fin n → ℕ} (J : Finset (Fin n))
    (F : Fin k → LiWangLabel d → ℂ[X]) (z : MeasuredLabel d J) (t : ℝ)
    (orth : ∀ a b : Fin k, a ≠ b →
      tensorInner (fun u => (F a u).eval (t : ℂ)) (fun u => (F b u).eval (t : ℂ)) = 0)
    (hn : by classical exact (augmentedGram J F z).det.eval (t : ℂ) ≠ 0) :
    LiWangStable J (fun i u => (F i u).eval (t : ℂ)) := by
  classical
  apply stable_of_augmentedOverlap_inj J _ z orth
  intro E G eq
  rw [← eval_polyAugmented_mulVec, ← eval_polyAugmented_mulVec] at eq
  let A := (polyAugmented J F z).map (evalRingHom (t : ℂ))
  have hd : (A.conjTranspose * A).det ≠ 0 := by
    rw [augmentedGram_eval_det] at hn
    exact hn
  have hmul := congrArg A.conjTranspose.mulVec eq
  change A.conjTranspose.mulVec (A.mulVec _) = A.conjTranspose.mulVec (A.mulVec _) at hmul
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hmul
  have he := Matrix.mulVec_injective_of_det_ne_zero hd hmul
  ext u v
  exact congrFun he (u,v)


theorem simultaneous_stability {n k : ℕ} {d : Fin n → ℕ}
    (cuts : Finset (Finset (Fin n))) (hne : cuts.Nonempty) (hd : ∀ i, 0 < d i)
    (witness : ∀ J ∈ cuts, ∃ ψ : Fin k → LiWangLabel d → ℂ,
      LiWangOrthonormal ψ ∧ LiWangStable J ψ) :
    ∃ ψ : Fin k → LiWangLabel d → ℂ,
      LiWangOrthonormal ψ ∧ ∀ J ∈ cuts, LiWangStable J ψ := by
  classical
  choose ψ horth hstable using witness
  obtain ⟨first, hfirst⟩ := hne
  let inputs (J : Finset (Fin n)) := if hJ : J ∈ cuts then ψ J hJ else ψ first hfirst
  let node (J : Finset (Fin n)) : ℝ := ((Fintype.equivFin (Finset (Fin n)) J).val : ℕ)
  have inj : Function.Injective node := by
    intro a b he
    apply (Fintype.equivFin _).injective
    apply Fin.ext
    dsimp only [node] at he
    exact_mod_cast he
  let Z := interpolateFrame cuts node inputs
  have same (J : Finset (Fin n)) (hJ : J ∈ cuts) :
      evaluatedFrame Z (node J) = ψ J hJ := by
    have base (i : Fin k) (u : LiWangLabel d) :
        (Z i u).eval (node J : ℂ) = ψ J hJ i u := by
      rw [interpolateFrame_at cuts node inj inputs hJ]
      simp [inputs, hJ]
    have orth (a b : Fin k) : ∑ u : LiWangLabel d,
        star ((Z a u).eval (node J : ℂ)) * (Z b u).eval (node J : ℂ) =
          if a = b then 1 else 0 := by
      simpa only [base] using horth J hJ a b
    rw [evaluatedFrame_fixed Z (node J) orth]
    exact funext (fun i => funext (base i))
  have support (i : Fin k) : ∃ u : LiWangLabel d, ψ first hfirst i u ≠ 0 := by
    by_contra! hz
    have h := horth first hfirst i i
    change ∑ u : LiWangLabel d, star (ψ first hfirst i u) * ψ first hfirst i u =
      if i = i then 1 else 0 at h
    simp [hz] at h
  choose coord hcoord using support
  let z (J : Finset (Fin n)) : MeasuredLabel d J := fun i => ⟨0,hd i.val⟩
  let polFrame (i : Fin k) (u : LiWangLabel d) := projectedColumn Z i u ()
  let polys : Fin k ⊕ Finset (Fin n) → ℂ[X] := fun key => match key with
    | .inl i => polFrame i (coord i)
    | .inr J => (augmentedGram J polFrame (z J)).det
  let keys := (Finset.univ : Finset (Fin k)).disjSum cuts
  have pnonzero : ∀ key ∈ keys, polys key ≠ 0 := by
    intro key hkey
    cases key with
    | inl i =>
      intro hz
      have he := congrFun (congrFun (same first hfirst) i) (coord i)
      change (polFrame i (coord i)).eval (node first : ℂ) = _ at he
      change polFrame i (coord i) = 0 at hz
      exact hcoord i (by simpa [hz] using he.symm)
    | inr J =>
      have hj : J ∈ cuts := by simpa [keys] using hkey
      apply augmentedGram_ne_of_stable J polFrame (z J) (node J)
      change LiWangStable J (evaluatedFrame Z (node J))
      rw [same J hj]
      exact hstable J hj
  obtain ⟨t,ht⟩ := exists_real_avoiding_polys keys polys pnonzero
  let f := evaluatedFrame Z t
  have nonzero (i : Fin k) : f i ≠ 0 := by
    intro h
    exact ht (.inl i) (by simp [keys]) (congrFun h (coord i))
  have orth (a b : Fin k) (hab : a ≠ b) : tensorInner (f a) (f b) = 0 :=
    projectedFrame_orthogonal Z t a b hab
  let norm := fun i => normalizingScalar (f i)
  refine ⟨fun i u => norm i * f i u, ?_, ?_⟩
  · exact fun a b => normalized_inner f nonzero orth a b
  · intro J hJ
    apply stable_scale J f norm (fun i => normalizingScalar_ne_zero (nonzero i))
    apply stable_of_det_eval_ne J polFrame (z J) t orth
    exact ht (.inr J) (by simp [keys,hJ])




def extendedCycle {d b : ℕ} (hb : 2 ≤ b) (i : Option (Fin d)) (w : Fin b) (u : Fin d) : ℂ :=
  if w = ⟨0,by omega⟩ then
    match i with
      | none => cycleExtra false u
      | some j => cycleVector j false u
  else if w = ⟨1,by omega⟩ then
    match i with
      | none => cycleExtra true u
      | some j => cycleVector j true u
  else 0

theorem extendedCycle_overlap {d b : ℕ} (hb : 2 ≤ b) (E : Matrix (Fin d) (Fin d) ℂ)
    (i j : Option (Fin d)) :
    crossInner E (extendedCycle hb i) (extendedCycle hb j) =
      cycleOverlap E
        (match i with | none => cycleExtra | some q => cycleVector q)
        (match j with | none => cycleExtra | some q => cycleVector q) := by
  classical
  let x := fun i : Option (Fin d) => match i with | none => cycleExtra | some q => cycleVector q
  let index0 : Fin b := ⟨0,by omega⟩
  let index1 : Fin b := ⟨1,by omega⟩
  have ne01 : index0 ≠ index1 := by
    intro eq
    exact Nat.zero_ne_one (congrArg Fin.val eq)
  have h0 (w : Fin b) (u : Fin d) :
      extendedCycle hb i w u = if w=index0 then x i false u else if w=index1 then x i true u else 0 := by
    cases i <;> rfl
  have h1 (w : Fin b) (u : Fin d) :
      extendedCycle hb j w u = if w=index0 then x j false u else if w=index1 then x j true u else 0 := by
    cases j <;> rfl
  unfold crossInner cycleOverlap
  calc
    _ = ∑ w ∈ ({index0,index1} : Finset (Fin b)),
          ∑ u : Fin d, ∑ v : Fin d, star (extendedCycle hb i w u) * E u v * extendedCycle hb j w v := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro w _ hn
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        simp [h0, hn.1, hn.2]
    _ = _ := by
      rw [Finset.sum_insert (by simpa using ne01), Finset.sum_singleton]
      simp only [h0,h1,ite_true,ne01.symm,ite_false]
      simp [x, add_comm]

theorem cycleVector_inner {d : ℕ} (i j : Fin d) :
    cycleOverlap 1 (cycleVector i) (cycleVector j) = if i = j then 5 else 0 := by
  classical
  rw [cycleOverlap_vectors]
  by_cases h : i = j <;> norm_num [Matrix.one_apply,h]

theorem cycleExtra_inner {d : ℕ} (i : Fin d) :
    cycleOverlap 1 (cycleVector i) cycleExtra = 0 := by
  classical
  rw [cycleOverlap_extra]
  simp [Matrix.one_apply]

theorem cycleExtra_mass (d : ℕ) :
    cycleOverlap 1 (cycleExtra : Bool → Fin d → ℂ) cycleExtra = 5*(d:ℂ) := by
  classical
  norm_num [cycleOverlap,cycleExtra,Matrix.one_apply,mul_ite,ite_mul]
  rw [show (starRingEnd ℂ) (2 : ℂ) = 2 by
    exact_mod_cast Complex.conj_natCast 2]
  ring

theorem crossInner_identity {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I]
    (x y : K → I → ℂ) :
    crossInner 1 x y = ∑ w : K, ∑ u : I, star (x w u) * y w u := by
  simp [crossInner,Matrix.one_apply,mul_ite,ite_mul]

theorem tensor_of_index_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (f g : β → ℂ) :
    tensorInner (fun u => f (e u)) (fun u => g (e u)) = tensorInner f g :=
  Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem one_cut_small_frame {n : ℕ} {d : Fin n → ℕ} (J : Finset (Fin n))
    {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (e : MeasuredLabel d J ≃ Fin a)
    (f : ((i : {i : Fin n // i ∉ J}) → Fin (d i)) ≃ Fin b) :
    ∃ ψ : Fin (a+1) → LiWangLabel d → ℂ, LiWangOrthonormal ψ ∧ LiWangStable J ψ := by
  classical
  let : NeZero a := ⟨by omega⟩
  let opt : Fin (a+1) ≃ Option (Fin a) := (Fintype.equivFinOfCardEq (by simp : Fintype.card (Option (Fin a)) = a+1)).symm
  let eq : LiWangLabel d ≃ Fin b × Fin a := (restrictEquiv d J).trans (Equiv.prodCongr f e)
  let X (i : Fin (a+1)) (w : LiWangLabel d) := extendedCycle hb (opt i) (eq w).1 (eq w).2
  have Xoverlap (E : Matrix (MeasuredLabel d J) (MeasuredLabel d J) ℂ) (i j : Fin (a+1)) :
      LiWangOverlap J E (X i) (X j) =
        crossInner (Matrix.of fun u v => E (e.symm u) (e.symm v))
          (extendedCycle hb (opt i)) (extendedCycle hb (opt j)) := by
    have atJoin (l : Fin (a+1)) (u : MeasuredLabel d J)
        (w : (i : {i : Fin n // i ∉ J}) → Fin (d i)) :
        X l (LiWangJoin J u w) = extendedCycle hb (opt l) (f w) (e u) := by
      simp [X, eq, restrictEquiv, restrict_join_right, restrict_join_left]
    unfold LiWangOverlap
    simp only [atJoin]
    exact crossInner_equiv e f E _ _
  have hid : (Matrix.of fun u v => (1 : Matrix (MeasuredLabel d J) (MeasuredLabel d J) ℂ)
      (e.symm u) (e.symm v)) = (1 : Matrix (Fin a) (Fin a) ℂ) := by
    ext u v
    simp [Matrix.one_apply, e.symm.injective.eq_iff]
  have inner (i j : Fin (a+1)) :
      tensorInner (X i) (X j) = cycleOverlap 1
        (match opt i with | none => cycleExtra | some q => cycleVector q)
        (match opt j with | none => cycleExtra | some q => cycleVector q) := by
    rw [← overlap_id J X i j, Xoverlap, hid]
    exact extendedCycle_overlap hb (1 : Matrix (Fin a) (Fin a) ℂ) (opt i) (opt j)
  have hn (i : Fin (a+1)) : X i ≠ 0 := by
    intro zero
    have h := inner i i
    rw [zero] at h
    simp [tensorInner] at h
    cases hi : opt i with
    | none =>
      rw [hi, cycleExtra_mass] at h
      have az : (a:ℂ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
      exact (mul_ne_zero (by norm_num) az) h.symm
    | some j =>
      rw [hi, cycleVector_inner] at h
      norm_num at h
  have ho (i j : Fin (a+1)) (hij : i ≠ j) : tensorInner (X i) (X j) = 0 := by
    rw [inner]
    have hne := opt.injective.ne hij
    cases hi : opt i <;> cases hj : opt j
    · simp [hi,hj] at hne
    · have inv := inner j i
      rw [hj,hi,cycleExtra_inner] at inv
      have hh := congrArg (star : ℂ → ℂ) inv
      rw [tensorInner_conj, star_zero] at hh
      simpa only [hi,hj] using (inner i j).symm.trans hh
    · simp [cycleExtra_inner]
    · rw [cycleVector_inner]
      simp_all
  have hs : LiWangStable J X := by
    intro E hE
    let E' : Matrix (Fin a) (Fin a) ℂ := Matrix.of fun u v => E (e.symm u) (e.symm v)
    have hv (i j : Fin a) (hij : i ≠ j) : cycleOverlap E' (cycleVector i) (cycleVector j) = 0 := by
      have ne : opt.symm (some i) ≠ opt.symm (some j) := opt.symm.injective.ne (by simpa using hij)
      have h := hE _ _ ne
      rw [Xoverlap] at h
      change crossInner E' _ _ = 0 at h
      rw [extendedCycle_overlap hb] at h
      simpa [E'] using h
    have hu (i : Fin a) : cycleOverlap E' (cycleVector i) cycleExtra = 0 := by
      have ne : opt.symm (some i) ≠ opt.symm none := opt.symm.injective.ne (by simp)
      have h := hE _ _ ne
      rw [Xoverlap] at h
      change crossInner E' _ _ = 0 at h
      rw [extendedCycle_overlap hb] at h
      simpa [E'] using h
    obtain ⟨c,hc⟩ := cyclic_witness_scalar E' hv hu
    refine ⟨c,fun u v => ?_⟩
    simpa [E'] using hc (e u) (e v)
  let c := fun i => normalizingScalar (X i)
  exact ⟨fun i u => c i * X i u, fun i j => normalized_inner X hn ho i j,
    stable_scale J X c (fun i => normalizingScalar_ne_zero (hn i)) hs⟩



theorem extend_coordinate_frame {α : Type*} [Fintype α] {p k : ℕ}
    (hp : p ≤ k) (hk : k ≤ Fintype.card α)
    (ψ : Fin p → α → ℂ)
    (hψ : ∀ a b : Fin p, tensorInner (ψ a) (ψ b) = if a = b then 1 else 0) :
    ∃ φ : Fin k → α → ℂ,
      (∀ a b : Fin k, tensorInner (φ a) (φ b) = if a = b then 1 else 0) ∧
      ∀ a : Fin p, φ (Fin.castLEEmb hp a) = ψ a := by
  classical
  let D := Fintype.card α
  let e := Fin.castLEEmb (hp.trans hk)
  let psi (i : Fin p) : EuclideanSpace ℂ α := WithLp.toLp 2 (ψ i)
  let raw : Fin D → EuclideanSpace ℂ α := Function.extend e psi 0
  have her (i : Fin p) : raw (e i) = psi i := Function.Injective.extend_apply e.injective _ _ _
  have base : Orthonormal ℂ ((Set.range e).domRestrict raw) := by
    rw [orthonormal_iff_ite]
    intro i j
    obtain ⟨a, ha⟩ := i.property
    obtain ⟨b, hb⟩ := j.property
    change inner ℂ (raw i.val) (raw j.val) = _
    rw [← ha, ← hb, her, her]
    have neq : i = j ↔ a = b := by
      rw [Subtype.ext_iff, ← ha, ← hb, e.injective.eq_iff]
    simpa [psi, PiLp.inner_apply, RCLike.inner_apply, tensorInner, mul_comm, neq] using hψ a b
  obtain ⟨B, hB⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by simp [D] : Module.finrank ℂ (EuclideanSpace ℂ α) = Fintype.card (Fin D)) base
  let cast := Fin.castLEEmb hk
  let φ (i : Fin k) : α → ℂ := (B (cast i)).ofLp
  refine ⟨φ,?_,?_⟩
  · intro a b
    have h := orthonormal_iff_ite.mp B.orthonormal (cast a) (cast b)
    simpa [φ, PiLp.inner_apply, RCLike.inner_apply, tensorInner, mul_comm, cast.injective.eq_iff] using h
  · intro a
    have h := (hB (e a) (Set.mem_range_self a)).trans (her a)
    exact congrArg WithLp.ofLp h

theorem stable_extend_frame {n p k : ℕ} {d : Fin n → ℕ} (J : Finset (Fin n))
    (hp : p ≤ k) (ψ : Fin p → LiWangLabel d → ℂ)
    (φ : Fin k → LiWangLabel d → ℂ) (h : ∀ a, φ (Fin.castLEEmb hp a) = ψ a)
    (hs : LiWangStable J ψ) : LiWangStable J φ := by
  classical
  intro E hE
  apply hs E
  intro a b hne
  have he := hE (Fin.castLEEmb hp a) (Fin.castLEEmb hp b) ((Fin.castLEEmb hp).injective.ne hne)
  simpa only [h] using he



theorem cut_dimension_eq {n : ℕ} (d : Fin n → ℕ) (J : Finset (Fin n)) :
    Fintype.card (MeasuredLabel d J) = ∏ i ∈ J, d i := by
  classical
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  exact (Finset.prod_subtype J (fun _ => Iff.rfl) d).symm

theorem full_dimension_eq {n : ℕ} (d : Fin n → ℕ) :
    Fintype.card (LiWangLabel d) = ∏ i, d i := by
  simp [LiWangLabel,Fintype.card_pi]

theorem complement_dimension_eq {n : ℕ} (d : Fin n → ℕ) (J : Finset (Fin n)) :
    Fintype.card ((i : {i : Fin n // i ∉ J}) → Fin (d i)) = ∏ i ∈ Finset.univ \ J, d i := by
  classical
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  exact (Finset.prod_subtype (Finset.univ \ J)
    (fun i => by simp) d).symm

theorem dimension_product {n : ℕ} (d : Fin n → ℕ) (J : Finset (Fin n)) :
    Fintype.card (LiWangLabel d) = Fintype.card ((i : {i : Fin n // i ∉ J}) → Fin (d i)) *
      Fintype.card (MeasuredLabel d J) := by
  rw [Fintype.card_congr (restrictEquiv d J),Fintype.card_prod]

theorem cut_dim_ge_two {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 2 ≤ d i)
    (J : Finset (Fin n)) (hJ : J.Nonempty) : 2 ≤ Fintype.card (MeasuredLabel d J) := by
  classical
  obtain ⟨i,hi⟩ := hJ
  rw [cut_dimension_eq]
  apply (hd i).trans
  exact Finset.single_le_prod (f := d) (fun j _ => by have := hd j; omega) hi

theorem complement_dim_ge_two {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 2 ≤ d i)
    (J : Finset (Fin n)) (hJ : J ≠ Finset.univ) :
    2 ≤ Fintype.card ((i : {i : Fin n // i ∉ J}) → Fin (d i)) := by
  classical
  have nz : (Finset.univ \ J).Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro h
    exact hJ (Finset.Subset.antisymm (Finset.subset_univ _) (Finset.sdiff_eq_empty_iff_subset.mp h))
  rw [complement_dimension_eq]
  obtain ⟨i,hi⟩ := nz
  apply (hd i).trans
  exact Finset.single_le_prod (f := d) (fun j _ => by have := hd j; omega) hi

theorem one_cut_frame {n k : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 2 ≤ d i)
    (J : Finset (Fin n)) (hne : J.Nonempty) (hproper : J ≠ Finset.univ)
    (hl : Fintype.card (MeasuredLabel d J)+1 ≤ k)
    (hu : k ≤ Fintype.card (LiWangLabel d)) :
    ∃ ψ : Fin k → LiWangLabel d → ℂ, LiWangOrthonormal ψ ∧ LiWangStable J ψ := by
  classical
  obtain ⟨ψ,horth,hs⟩ := one_cut_small_frame J
    (cut_dim_ge_two d hd J hne) (complement_dim_ge_two d hd J hproper)
    (Fintype.equivFin _) (Fintype.equivFin _)
  obtain ⟨φ,hφ,he⟩ := extend_coordinate_frame hl hu ψ horth
  exact ⟨φ,hφ,stable_extend_frame J hl ψ φ he hs⟩

theorem cuts_frame {n k : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 2 ≤ d i)
    (cuts : Finset (Finset (Fin n))) (hne : cuts.Nonempty)
    (hproper : ∀ J ∈ cuts, J.Nonempty ∧ J ≠ Finset.univ)
    (hl : ∀ J ∈ cuts, Fintype.card (MeasuredLabel d J)+1 ≤ k)
    (hu : k ≤ Fintype.card (LiWangLabel d)) :
    ∃ ψ : Fin k → LiWangLabel d → ℂ, LiWangOrthonormal ψ ∧
      ∀ J ∈ cuts, LiWangStable J ψ := by
  exact simultaneous_stability cuts hne (fun i => by have := hd i; omega)
    (fun J hJ => one_cut_frame d hd J (hproper J hJ).1 (hproper J hJ).2 (hl J hJ) hu)

theorem finite_family_minimum {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 2 ≤ d i)
    (cuts : Finset (Finset (Fin n))) (hne : cuts.Nonempty)
    (hproper : ∀ J ∈ cuts, J.Nonempty ∧ J ≠ Finset.univ) :
    IsLeast {k : ℕ | ∃ ψ : Fin k → LiWangLabel d → ℂ, LiWangOrthonormal ψ ∧
      ∀ J ∈ cuts, LiWangStable J ψ}
      (1 + cuts.sup (fun J => Fintype.card (MeasuredLabel d J))) := by
  classical
  let D := Fintype.card (LiWangLabel d)
  let m := cuts.sup (fun J => Fintype.card (MeasuredLabel d J))
  have upper (J : Finset (Fin n)) (hJ : J ∈ cuts) :
      Fintype.card (MeasuredLabel d J)+1 ≤ D := by
    have hdA := cut_dim_ge_two d hd J (hproper J hJ).1
    have hdB := complement_dim_ge_two d hd J (hproper J hJ).2
    have h := Nat.mul_le_mul_right (Fintype.card (MeasuredLabel d J)) hdB
    rw [← dimension_product d J, two_mul] at h
    omega
  have mpos : 0 < m := by
    obtain ⟨J,hJ⟩ := hne
    have hj := cut_dim_ge_two d hd J (hproper J hJ).1
    have hle : Fintype.card (MeasuredLabel d J) ≤ m := Finset.le_sup (f := fun J => Fintype.card (MeasuredLabel d J)) hJ
    omega
  have mu : m+1 ≤ D := by
    have hm : m ≤ D-1 := Finset.sup_le (fun J hJ => by have := upper J hJ; omega)
    omega
  constructor
  · exact cuts_frame d hd cuts hne hproper
      (fun J hJ => by have : Fintype.card (MeasuredLabel d J) ≤ m := Finset.le_sup (f := fun J => Fintype.card (MeasuredLabel d J)) hJ; omega)
      (by omega : 1 + m ≤ D)
  · intro k hk
    obtain ⟨ψ,horth,hstable⟩ := hk
    have lo (J : Finset (Fin n)) (hJ : J ∈ cuts) : Fintype.card (MeasuredLabel d J)+1 ≤ k :=
      stable_cut_size_bound J ψ (fun i => ⟨0,by have := hd i.val; omega⟩)
        (hstable J hJ) (cut_dim_ge_two d hd J (hproper J hJ).1)
    have hm : m ≤ k-1 := Finset.sup_le (fun J hJ => by have := lo J hJ; omega)
    change 1 + m ≤ k
    omega



def allProperCuts (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun J => J.Nonempty ∧ J ≠ Finset.univ)

theorem allProperCuts_mem {n : ℕ} (J : Finset (Fin n)) :
    J ∈ allProperCuts n ↔ J.Nonempty ∧ J ≠ Finset.univ := by
  simp [allProperCuts]

theorem coSingleton_mem_allProperCuts {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    Finset.univ.erase i ∈ allProperCuts n := by
  classical
  apply (allProperCuts_mem _).2
  have hcard : (Finset.univ.erase i).card = n-1 := by
    simp [Finset.card_erase_of_mem]
  refine ⟨Finset.card_pos.mp (by omega),fun eq => ?_⟩
  simp [eq] at hcard
  omega

theorem allProperCuts_sup {n : ℕ} (hn : 2 ≤ n) (d : Fin n → ℕ) (hd : ∀ i, 2 ≤ d i) :
    (allProperCuts n).sup (fun J => Fintype.card (MeasuredLabel d J)) =
      Finset.univ.sup (fun i => ∏ j ∈ Finset.univ.erase i, d j) := by
  classical
  apply le_antisymm
  · apply Finset.sup_le
    intro J hJ
    have missing : ∃ i : Fin n, i ∉ J := by
      by_contra! hh
      exact ((allProperCuts_mem J).mp hJ).2 (Finset.eq_univ_iff_forall.mpr hh)
    obtain ⟨i,hi⟩ := missing
    have sub : J ⊆ Finset.univ.erase i := by
      intro j hj
      exact Finset.mem_erase.mpr ⟨fun e => hi (e ▸ hj),Finset.mem_univ _⟩
    rw [cut_dimension_eq]
    calc
      _ ≤ ∏ j ∈ Finset.univ.erase i, d j :=
        Finset.prod_le_prod_of_subset_of_one_le sub (fun j _ _ => by have := hd j; omega)
      _ ≤ _ := Finset.le_sup (f := fun i => ∏ j ∈ Finset.univ.erase i, d j) (Finset.mem_univ i)
  · apply Finset.sup_le
    intro i _
    have bound := Finset.le_sup (f := fun J => Fintype.card (MeasuredLabel d J))
      (coSingleton_mem_allProperCuts hn i)
    simpa only [cut_dimension_eq] using bound

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro n hn d hd
  let z : Fin n := ⟨0,by omega⟩
  have hne : (allProperCuts n).Nonempty := ⟨_, coSingleton_mem_allProperCuts hn z⟩
  have result := finite_family_minimum d hd (allProperCuts n) hne
    (fun J hJ => (allProperCuts_mem J).mp hJ)
  rw [allProperCuts_sup hn d hd] at result
  convert result using 2
  ext k
  constructor
  · rintro ⟨ψ,ho,hs⟩
    exact ⟨ψ,ho,fun J hJ => hs J ((allProperCuts_mem J).mp hJ).1 ((allProperCuts_mem J).mp hJ).2⟩
  · rintro ⟨ψ,ho,hs⟩
    exact ⟨ψ,ho,fun J hJ hP => hs J ((allProperCuts_mem J).2 ⟨hJ,hP⟩)⟩
