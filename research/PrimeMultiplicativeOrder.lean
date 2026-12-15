import Target

private theorem rotate_val {n : ℕ} (k : Fin n) :
    (finRotate n k).val = if k.val + 1 < n then k.val + 1 else 0 := by
  cases n with
  | zero => exact Fin.elim0 k
  | succ n =>
    by_cases h : k = Fin.last n
    · subst k
      simp
    · rw [coe_finRotate_of_ne_last h, ite_eq_left (Nat.succ_lt_succ (Fin.val_lt_last h))]

theorem sun_hou_sums_prime_multiplicative_order (F : Type) [Field F] [Fintype F]
    (large : 7 < Fintype.card F) (prime : (Fintype.card F - 1).Prime) :
    ∃ a : Fin (Fintype.card F) ≃ F,
      ∀ i : Fin (Fintype.card F),
        IsPrimitiveRoot (a i + a (finRotate (Fintype.card F) i)) (Fintype.card F - 1) := by
  classical
  let q := Fintype.card F
  change 7 < q at large
  change (q - 1).Prime at prime
  have qq : 0 < q - 1 := by omega
  have primitive (x : F) (hzero : x ≠ 0) (hone : x ≠ 1) : IsPrimitiveRoot x (q - 1) := by
    have powone : x ^ (q - 1) = 1 := FiniteField.pow_card_sub_one_eq_one x hzero
    have ord : orderOf x = q - 1 :=
      ((Nat.dvd_prime prime).mp (orderOf_dvd_of_pow_eq_one powone)).resolve_left
        (fun h => hone (orderOf_eq_one_iff.mp h))
    exact ⟨powone, fun i hi => by simpa only [ord] using orderOf_dvd_of_pow_eq_one hi⟩
  let blocked : Finset F := {0, 1, -1}
  have blocked_size : blocked.card ≤ 3 := by
    unfold blocked
    calc
      _ ≤ ({1, -1} : Finset F).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({-1} : Finset F).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) _
      _ = 3 := by simp
  obtain ⟨g, hg⟩ : ∃ g : F, g ∉ blocked := by
    by_contra! all
    have hc : (Finset.univ : Finset F).card ≤ blocked.card :=
      Finset.card_le_card (fun x _ => all x)
    simp only [Finset.card_univ] at hc
    change q ≤ blocked.card at hc
    omega
  have g0 : g ≠ 0 := fun h => hg (by simp [blocked, h])
  have g1 : g ≠ 1 := fun h => hg (by simp [blocked, h])
  have gn1 : g ≠ -1 := fun h => hg (by simp [blocked, h])
  have sum0 : g + 1 ≠ 0 := by
    intro h
    exact gn1 (eq_neg_of_add_eq_zero_left h)
  let c := (g + 1)⁻¹
  let b := g * c
  have c0 : c ≠ 0 := inv_ne_zero sum0
  have b0 : b ≠ 0 := mul_ne_zero g0 c0
  have norm : c * (g + 1) = 1 := inv_mul_cancel₀ sum0
  have c1 : c ≠ 1 := by
    intro h
    rw [h, one_mul] at norm
    exact g0 (by linear_combination norm)
  have b1 : b ≠ 1 := by
    intro h
    have hmul : b * (g + 1) = g := by
      rw [show b * (g + 1) = g * (c * (g + 1)) by unfold b; ring, norm, mul_one]
    rw [h, one_mul] at hmul
    exact one_ne_zero (by linear_combination hmul : (1 : F) = 0)
  have gr := primitive g g0 g1
  let val (i : Fin q) : F := if i.val = 0 then 0 else b * g^(i.val-1)
  have val_inj : Function.Injective val := by
    intro i j h
    have hi := i.isLt
    have hj := j.isLt
    unfold val at h
    split at h <;> split at h
    · apply Fin.ext
      omega
    · exact (mul_ne_zero b0 (pow_ne_zero _ g0) h.symm).elim
    · exact (mul_ne_zero b0 (pow_ne_zero _ g0) h).elim
    · have he := gr.pow_inj (by omega : i.val - 1 < q - 1)
        (by omega : j.val - 1 < q - 1) (mul_left_cancel₀ b0 h)
      apply Fin.ext
      omega
  let a := Equiv.ofBijective val
    ((Fintype.bijective_iff_injective_and_card val).mpr ⟨val_inj, by simp [q]⟩)
  refine ⟨a, fun i => ?_⟩
  change IsPrimitiveRoot (val i + val (finRotate q i)) (q - 1)
  have pi : i.val < q := i.isLt
  have hr := @rotate_val q i
  by_cases internal : i.val + 1 < q
  · have hrot := hr.trans (ite_eq_left internal)
    have nxtNz : (finRotate q i).val ≠ 0 := by omega
    by_cases start : i.val = 0
    · have nxtOne : (finRotate q i).val - 1 = 0 := by omega
      simpa only [val, ite_eq_left start, ite_eq_right nxtNz, nxtOne, pow_zero, mul_one, zero_add]
        using primitive b b0 b1
    · have he : i.val - 1 + 1 = i.val := by omega
      have step : val i + val (finRotate q i) = g ^ i.val := by
        have nxtExp : (finRotate q i).val - 1 = i.val := by omega
        simp only [val, ite_eq_right start, ite_eq_right nxtNz, nxtExp]
        have powStep : g^i.val = g^(i.val-1)*g := by rw [← pow_succ, he]
        calc
          _ = b * g^(i.val - 1) + b * (g^(i.val-1)*g) := by rw [powStep]
          _ = (g * (c * (g + 1))) * g^(i.val - 1) := by unfold b; ring
          _ = _ := by rw [norm, mul_one, powStep]; ring
      rw [step]
      apply primitive _ (pow_ne_zero _ g0)
      intro h
      have heq := gr.pow_inj (by omega : i.val < q - 1) qq (by simpa only [pow_zero] using h)
      omega
  · have last : i.val = q - 1 := by omega
    have curNz : i.val ≠ 0 := by omega
    have hrot := hr.trans (ite_eq_right internal)
    have step : val i + val (finRotate q i) = c := by
      simp only [val, ite_eq_right curNz, ite_eq_left hrot, add_zero]
      rw [show i.val - 1 = q - 2 by omega]
      calc
        _ = c * g ^ ((q - 2) + 1) := by unfold b; rw [pow_succ]; ring
        _ = c := by rw [show q - 2 + 1 = q - 1 by omega, gr.pow_eq_one, mul_one]
    rw [step]
    exact primitive c c0 c1

#print axioms sun_hou_sums_prime_multiplicative_order
