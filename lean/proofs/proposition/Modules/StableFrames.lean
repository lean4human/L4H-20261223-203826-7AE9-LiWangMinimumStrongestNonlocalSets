import Target

-- The off-diagonal constraints plus one anchor give an injective test.
open Module Matrix
namespace LW
variable {n k : ℕ} {d : Fin n → ℕ}
abbrev V (d : Fin n → ℕ) (J : Finset (Fin n)) :=
  (i : {i : Fin n // i ∈ J}) → Fin (d i)
abbrev Mat (d : Fin n → ℕ) (J : Finset (Fin n)) := Matrix (V d J) (V d J) ℂ
abbrev Ix (k : ℕ) := Option (Σ a : Fin k, {b : Fin k // b ≠ a})
noncomputable def test (J : Finset (Fin n)) (ψ : Fin k → LiWangLabel d → ℂ)
    (u : V d J) : Mat d J →ₗ[ℂ] (Ix k → ℂ) where
  toFun E := fun
    | none => E u u
    | some ⟨a,b⟩ => LiWangOverlap J E (ψ a) (ψ b.val)
  map_add' E F := by
    funext i
    cases i with
    | none => rfl
    | some v => simp [LiWangOverlap,mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' c E := by
    funext i
    cases i with
    | none => rfl
    | some v =>
      simp only [LiWangOverlap, Matrix.smul_apply, RingHom.id_apply, Pi.smul_apply,
        smul_eq_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring

theorem test_inj (J : Finset (Fin n)) (ψ : Fin k → LiWangLabel d → ℂ)
    (u : V d J) (h : LiWangStable J ψ) : Function.Injective (test J ψ u) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro E he
  have hu : E u u = 0 := congrFun he none
  obtain ⟨c,hc⟩ := h E fun a b hab => congrFun he (some ⟨a,b,Ne.symm hab⟩)
  have : c = 0 := by simpa [hc] using hu
  ext x y
  simp [hc,this]

theorem cardIx : Fintype.card (Ix k) = k * (k - 1) + 1 := by
  have c (a : Fin k) : Fintype.card {b : Fin k // b ≠ a} = k - 1 := by
    simp
  simp [Ix,Fintype.card_sigma,c]

theorem dim_lower (J : Finset (Fin n)) (ψ : Fin k → LiWangLabel d → ℂ)
    (h : LiWangStable J ψ) (hm : 2 ≤ Fintype.card (V d J)) :
    Fintype.card (V d J) < k := by
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 2) hm)
  have e := LinearMap.finrank_le_finrank_of_injective (test_inj J ψ u h)
  rw [finrank_matrix,finrank_self,mul_one,finrank_pi,cardIx] at e
  by_contra! le
  cases k with
  | zero => simp only [zero_mul,zero_add] at e; nlinarith
  | succ k =>
    simp only [Nat.add_one_sub_one] at e
    nlinarith

theorem cardV (J : Finset (Fin n)) :
    Fintype.card (V d J) = ∏ i ∈ J, d i := by
  rw [Fintype.card_pi]
  simpa only [Fintype.card_fin] using (J.prod_subtype (p := fun i => i ∈ J) (fun _ => Iff.rfl) d).symm

theorem dim_ge (hd : ∀ i, 2 ≤ d i) (J : Finset (Fin n)) (hj : J.Nonempty) :
    2 ≤ Fintype.card (V d J) := by
  rw [cardV]
  obtain ⟨i,hi⟩ := hj
  rw [← Finset.mul_prod_erase J d hi]
  exact le_trans (hd i) (Nat.le_mul_of_pos_right _ (Finset.prod_pos fun j _ => by have := hd j; omega))

theorem lower (hn : 2 ≤ n) (hd : ∀ i, 2 ≤ d i) (ψ : Fin k → LiWangLabel d → ℂ)
    (h : ∀ J : Finset (Fin n), J.Nonempty → J ≠ Finset.univ → LiWangStable J ψ) :
    1 + (Finset.univ.sup fun i : Fin n => ∏ j ∈ Finset.univ.erase i, d j) ≤ k := by
  have aux (i : Fin n) : (∏ j ∈ Finset.univ.erase i, d j) < k := by
    let J := Finset.univ.erase i
    have hj : J.Nonempty := by
      rw [← Finset.card_pos]
      simp [J,Finset.card_erase_of_mem]
      omega
    have ne : J ≠ Finset.univ := by
      intro e
      have hi : i ∈ J := by rw [e]; simp
      simp [J] at hi
    rw [← cardV]
    exact dim_lower J ψ (h J hj ne) (dim_ge hd J hj)
  have hk := aux ⟨0,by omega⟩
  have hs : (Finset.univ.sup fun i : Fin n => ∏ j ∈ Finset.univ.erase i, d j) ≤ k-1 :=
    Finset.sup_le fun i _ => Nat.le_sub_one_of_lt (aux i)
  omega
end LW

-- Division-free orthogonalization fixes each orthonormal frame.
namespace LW
variable {α : Type} [Fintype α] {k : ℕ}
noncomputable def ip (x y : α → ℂ) : ℂ := ∑ i, star (x i) * y i
noncomputable def remove (v w : α → ℂ) : α → ℂ := fun i => ip v v * w i - ip v w * v i
theorem ip_remove (u v w : α → ℂ) :
    ip u (remove v w) = ip v v * ip u w - ip v w * ip u v := by
  unfold remove ip
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem ip_symm (v w : α → ℂ) : star (ip v w) = ip w v := by
  simp [ip,star_sum,mul_comm]

noncomputable def sweep (x : Fin k → α → ℂ) (p : Fin k) : Fin k → α → ℂ :=
  fun j => if p < j then remove (x p) (x j) else x j
noncomputable def gram (x : Fin k → α → ℂ) : ℕ → Fin k → α → ℂ
  | 0 => x
  | m+1 => if h : m < k then sweep (gram x m) ⟨m,h⟩ else gram x m

theorem fixed (x : Fin k → α → ℂ)
    (hx : ∀ i j, ip (x i) (x j) = if i = j then 1 else 0) (m : ℕ) :
    gram x m = x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [gram,ih]
    split
    · funext j a
      unfold sweep
      split
      · rename_i h
        simp [remove,hx,ne_of_lt h]
      · rfl
    · rfl

theorem gram_orth (x : Fin k → α → ℂ) (m : ℕ) (i j : Fin k)
    (hi : i.val < m) (hij : i < j) : ip (gram x m i) (gram x m j) = 0 := by
  induction m generalizing i j with
  | zero => omega
  | succ m ih =>
    rw [gram]
    split
    next h =>
      let p : Fin k := ⟨m,h⟩
      change ip (sweep _ p i) (sweep _ p j) = 0
      have le : i ≤ p := by change i.val ≤ m; omega
      simp only [sweep,not_lt_of_ge le,ite_false]
      by_cases e : i = p
      · subst i
        rw [ite_eq_left hij,ip_remove]
        ring
      have l := lt_of_le_of_ne le e
      split
      · rw [ip_remove,ih i j l hij,ih i p l l]
        ring
      · exact ih i j l hij
    next h => exact ih i j (by omega) hij
end LW

-- An injective specialization provides a determinant nonzero on a dense open set.
namespace LW
open Filter Topology
variable {W : Type} [NormedAddCommGroup W]
def Generic (p : W → Prop) : Prop := ∃ s : Set W, IsOpen s ∧ Dense s ∧ ∀ x ∈ s, p x

theorem Generic.and {p q : W → Prop} (hp : Generic p) (hq : Generic q) :
    Generic (fun x => p x ∧ q x) := by
  obtain ⟨s,os,ds,ps⟩ := hp
  obtain ⟨t,ot,dt,pt⟩ := hq
  exact ⟨s ∩ t,os.inter ot,ds.inter_of_isOpen_left dt os,
    fun x h => ⟨ps x h.1,pt x h.2⟩⟩
theorem Generic.all {ι : Type} [Fintype ι] {p : ι → W → Prop} (h : ∀ i, Generic (p i)) :
    Generic (fun x => ∀ i, p i x) := by
  classical
  suffices ∀ s : Finset ι, Generic (fun x => ∀ i ∈ s, p i x) by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Set.univ,isOpen_univ,dense_univ,by simp⟩
  | @insert i s _ ih => simpa using (h i).and ih

variable [NormedSpace ℝ W]
theorem generic_ne {g : W → ℂ} (hg : ∀ x, AnalyticAt ℝ g x) (x : W) (hx : g x ≠ 0) :
    Generic (fun w => g w ≠ 0) := by
  have co : Continuous g := continuous_iff_continuousAt.mpr fun w => (hg w).continuousAt
  refine ⟨{w | g w ≠ 0}, isOpen_ne_fun co continuous_const,?_,fun _ h => h⟩
  rw [dense_iff_inter_open]
  rintro s hs ⟨a,ha⟩
  by_contra e
  have eq : g =ᶠ[𝓝 a] fun _ => 0 := by
    filter_upwards [hs.mem_nhds ha] with b hb
    by_contra h
    exact e ⟨b,hb,h⟩
  have hh : AnalyticOnNhd ℝ g Set.univ := fun z _ => hg z
  exact hx (congrFun (hh.eq_of_eventuallyEq analyticOnNhd_const eq) x)

theorem generic_inj {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Fintype ι] (F : W → V →ₗ[ℂ] (ι → ℂ))
    (h : ∀ v w, AnalyticAt ℝ (fun z => F z v) w)
    (x : W) (hx : Function.Injective (F x)) :
    Generic (fun w => Function.Injective (F w)) := by
  classical
  obtain ⟨G,hG⟩ := (F x).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hx)
  let b := Module.finBasis ℂ V
  let m := fun z => LinearMap.toMatrix b b (G.comp (F z))
  have an (i j) (w : W) : AnalyticAt ℝ (fun z => m z i j) w := by
    let l := (b.coord i).comp G
    let c := (LinearMap.toContinuousLinearMap l).restrictScalars ℝ
    simp only [m, LinearMap.toMatrix_apply, LinearMap.comp_apply]
    exact (c.analyticAt _).comp (h (b j) w)
  have ad (w : W) : AnalyticAt ℝ (fun z => (m z).det) w := by
    simp_rw [Matrix.det_apply']
    apply Finset.analyticAt_fun_sum
    intro σ _
    apply AnalyticAt.fun_mul analyticAt_const
    apply Finset.analyticAt_fun_prod
    exact fun i _ => an _ _ _
  obtain ⟨s,os,ds,ps⟩ := generic_ne ad x (by simp [m,hG])
  refine ⟨s,os,ds,?_⟩
  intro w hw v u e
  have a : IsUnit (m w).det := isUnit_iff_ne_zero.mpr (ps w hw)
  apply (LinearEquiv.ofIsUnitDet a).injective
  change G (F w v) = G (F w u)
  rw [e]
end LW

-- Use real analyticity, since conjugation occurs in the overlap.
namespace LW
variable {α : Type} [Fintype α] {k : ℕ}
abbrev Frame (k : ℕ) (α : Type) := Fin k → α → ℂ
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
theorem anStar {g : W → ℂ} {x : W} (h : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun w => star (g w)) x := by
  exact (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp h

theorem anIp {g h : W → α → ℂ} {x : W}
    (a : ∀ i, AnalyticAt ℝ (fun w => g w i) x)
    (b : ∀ i, AnalyticAt ℝ (fun w => h w i) x) :
    AnalyticAt ℝ (fun w => ip (g w) (h w)) x := by
  unfold ip
  apply Finset.analyticAt_fun_sum
  exact fun i _ => (anStar (a i)).fun_mul (b i)

theorem anGram (m : ℕ) (i : Fin k) (j : α) (x : Frame k α) :
    AnalyticAt ℝ (fun w => gram w m i j) x := by
  induction m generalizing i j with
  | zero =>
    let ev : Frame k α →L[ℝ] (α → ℂ) := ContinuousLinearMap.proj i
    let ev' : (α → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj j
    exact (ev'.comp ev).analyticAt x
  | succ m ih =>
    simp only [gram]
    by_cases e : m < k
    · simp only [dite_eq_left e, sweep]
      split
      next =>
        unfold remove
        exact ((anIp (ih _) (ih _)).fun_mul (ih _ _)).fun_sub
          ((anIp (ih _) (ih _)).fun_mul (ih _ _))
      next => exact ih _ _
    · simp only [dite_eq_right e]
      exact ih _ _

variable {n : ℕ} {d : Fin n → ℕ}
theorem anTest (J : Finset (Fin n)) (u : V d J) (E : Mat d J)
    (x : Frame k (LiWangLabel d)) :
    AnalyticAt ℝ (fun w => test J (gram w k) u E) x := by
  apply AnalyticAt.pi
  intro i
  cases i with
  | none => exact analyticAt_const
  | some v =>
    change AnalyticAt ℝ (fun w => LiWangOverlap J E (gram w k v.1) (gram w k v.2.val)) x
    unfold LiWangOverlap
    apply Finset.analyticAt_fun_sum
    intro b _
    apply Finset.analyticAt_fun_sum
    intro a _
    apply Finset.analyticAt_fun_sum
    intro c _
    exact ((anStar (anGram _ _ _ _)).fun_mul analyticAt_const).fun_mul (anGram _ _ _ _)

theorem common (C : Finset (Finset (Fin n))) (hs : ∀ J ∈ C,
    ∃ x : Frame k (LiWangLabel d), LiWangOrthonormal x ∧ LiWangStable J x)
    (hd : ∀ i, 2 ≤ d i) (hc : C.Nonempty) :
    ∃ x : Frame k (LiWangLabel d),
      (∀ i, ip (x i) (x i) ≠ 0) ∧ (∀ i j, i ≠ j → ip (x i) (x j) = 0) ∧
      ∀ J ∈ C, ∃ u : V d J, Function.Injective (test J x u) := by
  classical
  let u (J : Finset (Fin n)) : V d J := fun i => ⟨0,by have := hd i; omega⟩
  have gc (j : ↥C) : Generic (fun w : Frame k (LiWangLabel d) =>
      Function.Injective (test j.val (gram w k) (u j.val))) := by
    obtain ⟨x,hx,h⟩ := hs j.val j.property
    apply generic_inj (fun z => test j.val (gram z k) (u j.val)) (anTest _ _) x
    rw [fixed x hx]
    exact test_inj _ _ _ h
  obtain ⟨J,hJ⟩ := hc
  obtain ⟨y,hy,_⟩ := hs J hJ
  have gn (i : Fin k) : Generic (fun w : Frame k (LiWangLabel d) =>
      ip (gram w k i) (gram w k i) ≠ 0) := by
    apply generic_ne (fun z => anIp (fun a => anGram k i a z) (fun a => anGram k i a z)) y
    rw [fixed y hy]
    have e : ip (y i) (y i) = 1 := by simpa [ip] using hy i i
    rw [e]; exact one_ne_zero
  obtain ⟨s,_,ds,h⟩ := (Generic.all gn).and (Generic.all gc)
  obtain ⟨w,hw⟩ := ds.nonempty
  refine ⟨gram w k,(h w hw).1,?_,fun j hj => ⟨u j,(h w hw).2 ⟨j,hj⟩⟩⟩
  intro i j e
  rcases lt_or_gt_of_ne e with l|l
  · exact gram_orth w k i j i.isLt l
  rw [← ip_symm,gram_orth w k j i j.isLt l,star_zero]
end LW

-- Normalization and the lifted identity in product coordinates.
namespace LW
variable {α : Type} [Fintype α] {k n : ℕ} {d : Fin n → ℕ}
theorem scaleIP (v w : α → ℂ) (a b : ℂ) :
    ip (fun x => a * v x) (fun x => b * w x) = star a * b * ip v w := by
  unfold ip
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [star_mul]
  ring
theorem scaleOverlap (J : Finset (Fin n)) (E : Mat d J) (v w : LiWangLabel d → ℂ) (a b : ℂ) :
    LiWangOverlap J E (fun x => a * v x) (fun x => b * w x) =
      star a * b * LiWangOverlap J E v w := by
  unfold LiWangOverlap
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  rw [star_mul]
  ring
theorem scale_exists (v : α → ℂ) (hv : ip v v ≠ 0) :
    ∃ a : ℂ, a ≠ 0 ∧ star a * a * ip v v = 1 := by
  let t := ∑ i, ‖v i‖ ^ 2
  have ht : ip v v = (t : ℂ) := by
    simp [ip,t,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  have pos : 0 < t := by
    have nn : 0 ≤ t := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact lt_of_le_of_ne nn fun h => hv (by rw [ht,← h,Complex.ofReal_zero])
  have nz : (Real.sqrt t : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_ne_zero'.mpr pos)
  refine ⟨(Real.sqrt t : ℂ)⁻¹, inv_ne_zero nz, ?_⟩
  rw [ht]
  have sq : (Real.sqrt t : ℂ) ^ 2 = t := by exact_mod_cast (Real.sq_sqrt pos.le)
  simp only [star_inv₀,Complex.star_def,Complex.conj_ofReal]
  field_simp
  exact sq.symm

abbrev Cmp (d : Fin n → ℕ) (J : Finset (Fin n)) := (i : {i : Fin n // i ∉ J}) → Fin (d i)
def split (d : Fin n → ℕ) (J : Finset (Fin n)) : LiWangLabel d ≃ V d J × Cmp d J :=
  Equiv.piEquivPiSubtypeProd (fun i => i ∈ J) (fun i => Fin (d i))

theorem scalarOverlap (J : Finset (Fin n)) (c : ℂ) (x y : LiWangLabel d → ℂ) :
    LiWangOverlap J (c • (1 : Mat d J)) x y = c * ip x y := by
  unfold LiWangOverlap ip
  rw [← Equiv.sum_comp (split d J).symm, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite,mul_one,mul_zero,
    ite_mul,zero_mul, Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro v _
  change star (x (LiWangJoin J w v)) * c * y (LiWangJoin J w v) =
    c * (star (x (LiWangJoin J w v)) * y (LiWangJoin J w v))
  ring
end LW

-- Intersect all conditions before normalizing the common frame.
namespace LW
variable {k n : ℕ} {d : Fin n → ℕ}
theorem simultaneous (C : Finset (Finset (Fin n))) (hs : ∀ J ∈ C,
    ∃ x : Frame k (LiWangLabel d), LiWangOrthonormal x ∧ LiWangStable J x)
    (hd : ∀ i, 2 ≤ d i) (hc : C.Nonempty) :
    ∃ x : Frame k (LiWangLabel d), LiWangOrthonormal x ∧ ∀ J ∈ C, LiWangStable J x := by
  obtain ⟨v,nz,orth,inj⟩ := common C hs hd hc
  choose a ha eq using fun i => scale_exists (v i) (nz i)
  refine ⟨fun i x => a i * v i x, ?_, ?_⟩
  · intro i j
    change ip _ _ = _
    rw [scaleIP]
    split
    next h => subst j; exact eq i
    next h => rw [orth i j h,mul_zero]
  intro J hJ E he
  obtain ⟨u,hu⟩ := inj J hJ
  let c := E u u
  have e : E = c • (1 : Mat d J) := by
    apply hu
    funext i
    cases i with
    | none => change E u u = _; simp [test,c]
    | some s =>
      obtain ⟨i,j,hji⟩ := s
      have g := he i j (Ne.symm hji)
      rw [scaleOverlap] at g
      change LiWangOverlap J E (v i) (v j) = LiWangOverlap J _ (v i) (v j)
      rw [scalarOverlap,orth i j (Ne.symm hji),mul_zero]
      exact (mul_eq_zero.mp g).resolve_left (mul_ne_zero (star_ne_zero.mpr (ha i)) (ha j))
  refine ⟨c,fun x y => ?_⟩
  rw [e]
  simp [Matrix.one_apply]
end LW

-- Reflect the all-ones direction. An eigenvector with full support forces scalarity.
namespace LW
variable {α : Type} [Fintype α] [DecidableEq α]
noncomputable def q (α : Type) [Fintype α] : ℂ := 2 / (Fintype.card α : ℂ)
noncomputable def H (i j : α) : ℂ := (if i = j then 1 else 0) - q α
theorem Hsymm (i j : α) : H i j = H j i := by simp [H,eq_comm]
theorem Hreal (i j : α) : star (H i j) = H i j := by simp [H,q,apply_ite star]
theorem Hnz (h : 3 ≤ Fintype.card α) (i j : α) : H i j ≠ 0 := by
  have nz : (Fintype.card α : ℂ) ≠ 0 := by exact_mod_cast (show Fintype.card α ≠ 0 by omega)
  unfold H q
  split
  · rw [sub_ne_zero,ne_eq,eq_div_iff nz,one_mul]
    exact_mod_cast (show Fintype.card α ≠ 2 by omega)
  simp [nz]
theorem Horth (i j : α) : ∑ a, H i a * H j a = if i = j then (1 : ℂ) else 0 := by
  have nz : (Fintype.card α : ℂ) ≠ 0 := by
    let : Nonempty α := ⟨i⟩
    exact_mod_cast Fintype.card_ne_zero
  simp [H,sub_mul,mul_sub,Finset.sum_sub_distrib,ite_mul,mul_ite,eq_comm (a := j)]
  unfold q
  field_simp
  ring
noncomputable def R (α : Type) [Fintype α] [DecidableEq α] : Matrix α α ℂ := Matrix.of H
theorem RR : R α * R α = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [R,Matrix.of_apply,Matrix.one_apply]
  simp_rw [Hsymm _ j]
  exact Horth i j

theorem rigid (h : 3 ≤ Fintype.card α) (M : Matrix α α ℂ) (a : α)
    (ha : ∀ j, j ≠ a → M j a = 0)
    (off : ∀ i j, i ≠ j → (R α * M * R α) i j = 0) :
    M = M a a • (1 : Matrix α α ℂ) := by
  let N := R α * M * R α
  have eq : N * R α = R α * M := by unfold N; rw [mul_assoc, RR,mul_one]
  have diag (i : α) : N i i = M a a := by
    have e := congrArg (fun X : Matrix α α ℂ => X i a) eq
    change (N * R α) i a = (R α * M) i a at e
    rw [Matrix.mul_apply,Finset.sum_eq_single i,Matrix.mul_apply,Finset.sum_eq_single a] at e
    · exact mul_right_cancel₀ (Hnz h i a) (e.trans (mul_comm _ _))
    · intro j _ hj; rw [ha j hj,mul_zero]
    · simp
    · intro j _ hj
      have : N i j = 0 := off i j (Ne.symm hj)
      rw [this,zero_mul]
    · simp
  have ne : N = M a a • (1 : Matrix α α ℂ) := by
    ext i j
    by_cases e : i = j
    · subst j; simp [diag]
    have : N i j = 0 := off i j e
    simp [this,e]
  have e := congrArg (fun X => R α * X) eq.symm
  change R α * (R α * M) = R α * (N * R α) at e
  rw [← mul_assoc,RR,one_mul,ne] at e
  simpa [RR] using e
end LW

-- Extend a coordinate-supported family to the required size.
namespace LW
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {k : ℕ}
theorem extend (f : α ↪ β) (v : α → β → ℂ)
    (hv : ∀ i j, ip (v i) (v j) = if i = j then 1 else 0)
    (hs : ∀ i b, b ∉ Set.range f → v i b = 0)
    (h : Fintype.card α ≤ k) (hk : k ≤ Fintype.card β) :
    ∃ (w : Fin k → β → ℂ) (e : α ↪ Fin k),
      (∀ i j, ip (w i) (w j) = if i = j then 1 else 0) ∧ ∀ i, w (e i) = v i := by
  classical
  let γ := Fin (k - Fintype.card α)
  have le : Fintype.card γ ≤ Fintype.card (↥((Set.range f)ᶜ)) := by
    rw [Fintype.card_compl_set,← Fintype.card_congr f.toEquivRange]
    simp [γ]; omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le le
  let a : α ⊕ γ ≃ Fin k := Fintype.equivOfCardEq (by simp [γ]; omega)
  let z : α ⊕ γ → β → ℂ := Sum.elim v (fun j b => if b = (g j).val then 1 else 0)
  have hz (i j : α ⊕ γ) : ip (z i) (z j) = if i = j then 1 else 0 := by
    cases i with
    | inl i =>
      cases j with
      | inl j => simpa [z] using hv i j
      | inr j => simp [ip,z,mul_ite,hs i _ (g j).property]
    | inr i =>
      cases j with
      | inl j => simp [ip,z,ite_mul,apply_ite star,hs j _ (g i).property]
      | inr j =>
        simp [ip,z,eq_comm (a := j),apply_ite star,Subtype.val_inj,g.injective.eq_iff]
  refine ⟨fun i => z (a.symm i),⟨fun i => a (.inl i),fun i j h => Sum.inl.inj (a.injective h)⟩,?_,?_⟩
  · intro i j
    simp [hz]
  intro i
  change z (a.symm (a (.inl i))) = _
  rw [a.symm_apply_apply]
  rfl
end LW

-- Compute the reflected overlap inside a coordinate subspace.
namespace LW
variable {n : ℕ} {d : Fin n → ℕ} {J : Finset (Fin n)}
variable {α : Type} [Fintype α] [DecidableEq α] {β : Type} [Fintype β] [DecidableEq β]
noncomputable def wave (f : α ↪ β) (i : α) (x : β) : ℂ :=
  ∑ j, if x = f j then H i j else 0
omit [Fintype β] in
theorem wave_out (f : α ↪ β) (i : α) (b : β) (h : b ∉ Set.range f) :
    wave f i b = 0 := by
  have e : ∀ j, b ≠ f j := fun j h' => h ⟨j,h'.symm⟩
  simp [wave,e]
theorem wave_ip (f : α ↪ β) (i j : α) : ip (wave f i) (wave f j) = if i = j then 1 else 0 := by
  unfold ip
  have e (x : β) : star (wave f i x) = wave f i x := by
    simp only [wave,star_sum,apply_ite star,Hreal,star_zero]
  simp_rw [e,show ∀ x, wave f i x = ∑ j, if x = f j then H i j else 0 from fun _ => rfl,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simpa [wave,f.injective.eq_iff] using Horth i j

noncomputable def localM (J : Finset (Fin n)) (E : Mat d J) : Matrix (LiWangLabel d) (LiWangLabel d) ℂ :=
  Matrix.of fun x y => if (split d J x).2 = (split d J y).2 then
    E (split d J x).1 (split d J y).1 else 0
theorem local_eq (E : Mat d J) (x y : LiWangLabel d → ℂ) :
    LiWangOverlap J E x y = ∑ a, ∑ b, star (x a) * localM J E a b * y b := by
  let e := (split d J).symm
  have s (g : LiWangLabel d → ℂ) :
      ∑ a, g a = ∑ w : Cmp d J, ∑ v : V d J, g (e (v,w)) := by
    rw [← Equiv.sum_comp e g,Fintype.sum_prod_type_right]
  rw [s]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro u _
  rw [s]
  simp only [localM,Matrix.of_apply,e,Equiv.apply_symm_apply,mul_ite,mul_zero,ite_mul,
    zero_mul,← Finset.ite_sum_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rfl
theorem wave_overlap (E : Mat d J) (f : α ↪ LiWangLabel d) (i j : α) :
    LiWangOverlap J E (wave f i) (wave f j) =
      (R α * (localM J E).submatrix f f * R α) i j := by
  rw [local_eq,Matrix.mul_assoc,Matrix.mul_apply]
  have e (x : LiWangLabel d) : star (wave f i x) = wave f i x := by
    simp only [wave,star_sum,apply_ite star,Hreal,star_zero]
  simp_rw [e,show ∀ x, wave f i x = ∑ j, if x = f j then H i j else 0 from fun _ => rfl,Finset.sum_mul]
  conv => lhs; arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp_rw [wave,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_ite,mul_zero, Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    Matrix.mul_apply,Matrix.submatrix_apply,R,Matrix.of_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Hsymm j b,mul_assoc]
end LW

-- All rows on one complementary label and one extra state on another.
namespace LW
variable {n k : ℕ} {d : Fin n → ℕ} {J : Finset (Fin n)}
theorem single (hd : ∀ i, 2 ≤ d i) (hj : J.Nonempty) (hne : J ≠ Finset.univ)
    (hm : Fintype.card (V d J) < k) (hk : k ≤ Fintype.card (LiWangLabel d)) :
    ∃ x : Frame k (LiWangLabel d), LiWangOrthonormal x ∧ LiWangStable J x := by
  classical
  have hc : ∃ i, i ∉ J := by
    by_contra! e
    exact hne (Finset.eq_univ_of_forall e)
  obtain ⟨i,hi⟩ := hc
  let w : Cmp d J := fun j => ⟨0,by have := hd j; omega⟩
  let t : Cmp d J := fun j => ⟨1,by have := hd j; omega⟩
  have ne : w ≠ t := fun e => by
    have := congrArg Fin.val (congrFun e ⟨i,hi⟩)
    exact Nat.zero_ne_one this
  let u : V d J := fun j => ⟨0,by have := hd j; omega⟩
  let g : Option (V d J) → V d J × Cmp d J
    | none => (u,t)
    | some v => (v,w)
  have gi : Function.Injective g := by
    intro a b e
    cases a <;> cases b <;> simp_all only [g,Prod.mk.injEq,Ne.symm ne] <;> grind
  let f : Option (V d J) ↪ LiWangLabel d :=
    ⟨fun a => (split d J).symm (g a), (split d J).symm.injective.comp gi⟩
  obtain ⟨x,e,ho,he⟩ := extend f (wave f) (wave_ip f) (wave_out f)
    (by rw [Fintype.card_option]; omega) hk
  refine ⟨x,ho,?_⟩
  intro E h
  let M := (localM J E).submatrix f f
  have off (a b) (hab : a ≠ b) : (R (Option (V d J)) * M * R (Option (V d J))) a b = 0 := by
    have l := h (e a) (e b) (e.injective.ne hab)
    rwa [he,he,wave_overlap] at l
  have col (j) (hj : j ≠ none) : M j none = 0 := by
    cases j with
    | none => contradiction
    | some v => simp [M,localM,f,g,ne]
  have hM := rigid (by rw [Fintype.card_option]; have := dim_ge hd J hj; omega) M none col off
  refine ⟨M none none,?_⟩
  intro a b
  have eq := congrArg (fun A : Matrix (Option (V d J)) (Option (V d J)) ℂ => A (some a) (some b)) hM
  change M (some a) (some b) = _ at eq
  simp only [Matrix.smul_apply,Matrix.one_apply,Option.some.injEq,smul_eq_mul,mul_ite,mul_one,mul_zero] at eq
  simpa [M,localM,f,g] using eq
end LW
