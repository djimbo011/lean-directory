import TokenSwap

theorem TokenSwap.lb301_key (x y x' y' t t' : Nat) (hx : x * t' ≤ x' * t) (hy : y * t' ≤ y' * t) :
    x * y * t' ^ 2 ≤ x' * y' * t ^ 2 := by
  have h := Nat.mul_le_mul hx hy
  calc x * y * t' ^ 2 = (x * t') * (y * t') := by rw [Nat.pow_two]; ac_rfl
    _ ≤ (x' * t) * (y' * t) := h
    _ = x' * y' * t ^ 2 := by rw [Nat.pow_two]; ac_rfl

theorem TokenSwap.lb301_depside (v o S M u L : Nat) (ho : o ≤ v) (hp : 0 < v - o)
    (hL : L ≤ u * (S + M) / (v - o)) :
    (v - o) * (S + L + M) ≤ (v + u - o) * (S + M) := by
  have e1 : v + u - o = (v - o) + u := by omega
  rw [e1]
  have h1 : L * (v - o) ≤ u * (S + M) := (Nat.le_div_iff_mul_le hp).1 hL
  generalize v - o = e at *
  have h2 : e * L ≤ u * (S + M) := by rw [Nat.mul_comm]; exact h1
  calc e * (S + L + M) = e * (S + M) + e * L := by simp only [Nat.mul_add]; omega
    _ ≤ e * (S + M) + u * (S + M) := Nat.add_le_add_left h2 _
    _ = (e + u) * (S + M) := (Nat.add_mul _ _ _).symm

theorem TokenSwap.lb301_dep (vA oA vB oB S M uA uB : Nat) (hA : oA ≤ vA) (hB : oB ≤ vB)
    (hpA : 0 < vA - oA) (hpB : 0 < vB - oB) :
    (vA - oA) * (vB - oB) * (S + min (uA * (S + M) / (vA - oA)) (uB * (S + M) / (vB - oB)) + M) ^ 2 ≤
      (vA + uA - oA) * (vB + uB - oB) * (S + M) ^ 2 :=
  TokenSwap.lb301_key _ _ _ _ _ _
    (TokenSwap.lb301_depside vA oA S M uA _ hA hpA (Nat.min_le_left _ _))
    (TokenSwap.lb301_depside vB oB S M uB _ hB hpB (Nat.min_le_right _ _))

theorem TokenSwap.lb301_wdside (v o S M a : Nat) (ha : a ≤ S) :
    (v - o) * (S - a + M) ≤ (v - a * (v - o) / (S + M) - o) * (S + M) := by
  generalize hq : a * (v - o) / (S + M) = q
  have h1 : q * (S + M) ≤ a * (v - o) := hq ▸ Nat.div_mul_le_self _ _
  have h2 : v - q - o = (v - o) - q := by omega
  have h3 : S - a + M = (S + M) - a := by omega
  rw [h2, h3]
  generalize v - o = e at *
  rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_comm e a]
  omega

theorem TokenSwap.lb301_wd (vA oA vB oB S M a : Nat) (ha : a ≤ S) :
    (vA - oA) * (vB - oB) * (S - a + M) ^ 2 ≤
      (vA - a * (vA - oA) / (S + M) - oA) * (vB - a * (vB - oB) / (S + M) - oB) * (S + M) ^ 2 :=
  TokenSwap.lb301_key _ _ _ _ _ _ (TokenSwap.lb301_wdside vA oA S M a ha)
    (TokenSwap.lb301_wdside vB oB S M a ha)

theorem TokenSwap.step_lp_share_value_nondecreasing (config : Config) (pool pool' : Pool)
    (hp : pool.Inv) (hs : Step config pool pool') :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  have hoA := hp.owedA_le; have hoB := hp.owedB_le
  have hpA := hp.effectiveA_pos; have hpB := hp.effectiveB_pos
  have := hp.vaultA_lt; have := hp.vaultB_lt
  cases hs with
  | deposit w w' a b m h =>
    simp only [Pool.effectiveA, Pool.effectiveB] at *
    unfold depositLiquidity depositAndMint at h
    ok_facts h
    all_goals (try subst pool'); (try dsimp only)
    all_goals exact TokenSwap.lb301_dep _ _ _ _ _ _ _ _ hoA hoB hpA hpB
  | withdraw w w' a ma mb h =>
    simp only [Pool.effectiveA, Pool.effectiveB] at *
    unfold withdrawLiquidity at h
    ok_facts h
    all_goals (try subst pool'); (try dsimp only)
    all_goals exact TokenSwap.lb301_wd _ _ _ _ _ _ _ (by assumption)
  | swap w w' d i m h =>
    simp only [Pool.effectiveA, Pool.effectiveB] at *
    unfold swapTokens feeSplit swapOutput at h
    cases d <;> simp only [Bool.false_eq_true, false_and, true_and, not_false_eq_true,
      not_true_eq_false, ↓reduceIte] at h ⊢ <;> ok_facts h
    all_goals (try subst pool'); (try dsimp only)
    all_goals exact Nat.mul_le_mul_right _ (by assumption)
  | claim w w' h =>
    simp only [Pool.effectiveA, Pool.effectiveB] at *
    unfold claimAdminFees at h
    simp only [debit, credit] at h
    repeat' (first | (split at h) | (split at *))
    all_goals simp_all [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]
    all_goals
      obtain ⟨rfl, -⟩ := h
      simp
