import Target
import StableFrames

open LW
theorem wishpool_solution : wishpool_target_prop := by
  intro n hn d hd
  let m := Finset.univ.sup fun i : Fin n => ∏ j ∈ Finset.univ.erase i, d j
  let C := Finset.univ.filter fun J : Finset (Fin n) => J.Nonempty ∧ J ≠ Finset.univ
  have hc : C.Nonempty := by
    let i : Fin n := ⟨0,by omega⟩
    refine ⟨{i},Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.singleton_nonempty _,?_⟩⟩
    intro h
    have := congrArg Finset.card h
    simp at this
    omega
  have hk : 1 + m ≤ Fintype.card (LiWangLabel d) := by
    have tot : Fintype.card (LiWangLabel d) = ∏ i, d i := by
      simp [LiWangLabel,Fintype.card_pi]
    rw [tot]
    have p : 0 < ∏ i, d i := Finset.prod_pos fun i _ => by have := hd i; omega
    have le : m ≤ (∏ i, d i) - 1 := by
      apply Finset.sup_le
      intro i hi
      have he := Finset.mul_prod_erase Finset.univ d hi
      have hp := hd i
      have he' : 0 < ∏ j ∈ Finset.univ.erase i, d j :=
        Finset.prod_pos fun j _ => by have := hd j; omega
      apply Nat.le_sub_one_of_lt
      nlinarith
    omega
  have hs (J : Finset (Fin n)) (hJ : J ∈ C) :
      ∃ x : Frame (1 + m) (LiWangLabel d), LiWangOrthonormal x ∧ LiWangStable J x := by
    obtain ⟨hj,ne⟩ := (Finset.mem_filter.mp hJ).2
    apply single hd hj ne _ hk
    obtain ⟨i,hi⟩ : ∃ i, i ∉ J := by
      by_contra! h
      exact ne (Finset.eq_univ_of_forall h)
    have le : Fintype.card (V d J) ≤ m := by
      rw [cardV]
      refine le_trans ?_ (Finset.le_sup (f := fun i => ∏ j ∈ Finset.univ.erase i, d j)
        (Finset.mem_univ i))
      apply Finset.prod_le_prod_of_subset_of_one_le
      · intro j hj'
        exact Finset.mem_erase.mpr ⟨by rintro rfl; contradiction,Finset.mem_univ j⟩
      · intro j _ _
        have := hd j
        omega
    omega
  obtain ⟨x,hx,stable⟩ := simultaneous C hs hd hc
  refine ⟨⟨x,hx,fun J h ne => stable J (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,ne⟩)⟩,?_⟩
  rintro k ⟨ψ,_,h⟩
  exact lower hn hd ψ h
