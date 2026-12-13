import TokenSwap

namespace B001

theorem prod_sq_le {A B S A' B' S' : Nat} (ha : A * S' ≤ A' * S) (hb : B * S' ≤ B' * S) :
    A * B * S' ^ 2 ≤ A' * B' * S ^ 2 := by
  have h := Nat.mul_le_mul ha hb
  calc A * B * S' ^ 2 = (A * S') * (B * S') := by rw [Nat.pow_two]; ac_rfl
    _ ≤ (A' * S) * (B' * S) := h
    _ = A' * B' * S ^ 2 := by rw [Nat.pow_two]; ac_rfl

/-- withdrawing `m` of `S` shares and paying `m * A / S` keeps `A / S` from decreasing -/
theorem withdraw_ratio (A S m : Nat) (_hm : m ≤ S) :
    A * (S - m) ≤ (A - m * A / S) * S := by
  have h1 : m * A / S * S ≤ m * A := Nat.div_mul_le_self _ _
  rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_comm A m]
  omega

/-- depositing `u` into reserve `A` and minting `L ≤ u * S / A` shares -/
theorem deposit_ratio (A S u L : Nat) (hA : 0 < A) (hL : L ≤ u * S / A) :
    A * (S + L) ≤ (A + u) * S := by
  have h1 : L * A ≤ u * S := (Nat.le_div_iff_mul_le hA).1 hL
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm A L]
  omega

theorem mul_le_of_eq {a b c a' b' : Nat} (ha : a = a') (hb : b = b') :
    a * b * c ≤ a' * b' * c := by
  subst ha; subst hb; exact Nat.le_refl _

end B001

theorem TokenSwap.step_lp_share_value_nondecreasing (config : Config) (pool pool' : Pool)
    (hp : pool.Inv) (hs : Step config pool pool') :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  have hoA := hp.owedA_le; have hoB := hp.owedB_le; have eA := hp.effectiveA_pos
  have eB := hp.effectiveB_pos
  cases hs with
  | deposit w w' a b m h =>
    unfold depositLiquidity depositAndMint at h
    ok_facts h
    all_goals
      subst_vars
      dsimp only
      simp only [Pool.effectiveA, Pool.effectiveB] at eA eB ⊢
      rw [Nat.sub_add_comm hoA, Nat.sub_add_comm hoB, Nat.add_right_comm pool.lpSupply]
      exact B001.prod_sq_le (B001.deposit_ratio _ _ _ _ eA (Nat.min_le_left _ _))
        (B001.deposit_ratio _ _ _ _ eB (Nat.min_le_right _ _))
  | withdraw w w' a ma mb h =>
    unfold withdrawLiquidity at h
    ok_facts h
    all_goals
      subst_vars
      dsimp only
      simp only [Pool.effectiveA, Pool.effectiveB]
      have hm : a ≤ pool.lpSupply := by omega
      rw [Nat.sub_right_comm pool.vaultA, Nat.sub_right_comm pool.vaultB,
        ← Nat.sub_add_comm hm]
      exact B001.prod_sq_le (B001.withdraw_ratio _ _ _ (by omega))
        (B001.withdraw_ratio _ _ _ (by omega))
  | swap w w' d i m h =>
    unfold swapTokens at h
    ok_facts h
    all_goals
      subst_vars
      dsimp only
      simp only [Pool.effectiveA, Pool.effectiveB]
      exact Nat.mul_le_mul_right _ (by assumption)
  | claim w w' h =>
    unfold claimAdminFees at h
    ok_facts h
    all_goals
      subst_vars
      dsimp only
      simp only [Pool.effectiveA, Pool.effectiveB]
      exact B001.mul_le_of_eq (by omega) (by omega)
