import SplStakePoolCore

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open spl_stake_pool_core
open core.ops.control_flow

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

private lemma cast128 (x : U64) : (UScalar.cast .U128 x).val = x.val := by
  have h := UScalar.cast_inBounds_spec .U128 x (by scalar_tac)
  simp [lift]

private lemma cast64 (x : U128) (hx : x.val ≤ UScalar.max .U64) :
    (UScalar.cast .U64 x).val = x.val := by
  have h := UScalar.cast_inBounds_spec .U64 x hx
  simpa [lift] using h

private lemma zero64 : (0#u64).val = 0 := by scalar_tac

private lemma zero128 : (0#u128).val = 0 := by scalar_tac

private lemma eq_zero64 (x : U64) : x = 0#u64 ↔ x.val = 0 := by
  constructor
  · intro h
    have := (UScalar.eq_equiv x (0#u64)).1 h
    simpa [zero64] using this
  · intro h
    exact (UScalar.eq_equiv x (0#u64)).2 (by simpa [zero64] using h)

private lemma eq_zero128 (x : U128) : x = 0#u128 ↔ x.val = 0 := by
  constructor
  · intro h
    have := (UScalar.eq_equiv x (0#u128)).1 h
    simpa [zero128] using this
  · intro h
    exact (UScalar.eq_equiv x (0#u128)).2 (by simpa [zero128] using h)

private lemma branch_some {α} (x : α) :
    core.option.Option.Insts.CoreOpsTry_traitTry.branch (some x) =
      ok (ControlFlow.Continue x) := by
  unfold core.option.Option.Insts.CoreOpsTry_traitTry.branch
  rfl

private lemma branch_none {α} :
    core.option.Option.Insts.CoreOpsTry_traitTry.branch (none : Option α) =
      ok (ControlFlow.Break (none : Option Never)) := by
  unfold core.option.Option.Insts.CoreOpsTry_traitTry.branch
  rfl

private lemma fromRes {α} (r : Option Never) :
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual α r =
      ok (none : Option α) := by
  unfold core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
  rfl

private lemma rok {α β} (x : α) :
    core.result.Result.ok (E := β) (core.result.Result.Ok x) = ok (some x) := by
  unfold core.result.Result.ok
  rfl

private lemma rerr {α β} (e : β) :
    core.result.Result.ok (T := α) (core.result.Result.Err e) = ok (none : Option α) := by
  unfold core.result.Result.ok
  rfl

private lemma try_ok (i : U128) (hle : i.val ≤ UScalar.max .U64) :
    U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from i =
      ok (core.result.Result.Ok (UScalar.cast .U64 i)) := by
  simp [U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from, core.num.tryFromUScalar,
    UScalar.max_UScalarTy_U64_eq, hle]
  scalar_tac

private lemma try_err (i : U128) (hgt : ¬ i.val ≤ UScalar.max .U64) :
    U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from i =
      ok (core.result.Result.Err ()) := by
  simp [U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from, core.num.tryFromUScalar,
    UScalar.max_UScalarTy_U64_eq, hgt]
  scalar_tac

private lemma ok_some_inj {α} {a b : α}
    (h : (ok (some a) : Result (Option α)) = ok (some b)) : a = b := by
  have := Result.ok_injective h
  injection this

private lemma ok_some_ne_none {α} {a : α}
    (h : (ok (none : Option α)) = ok (some a)) : False := by
  have := Result.ok_injective h
  injection this

private lemma mul_u64 (a b : U64) :
    ∃ z : U128, U128.checked_mul (UScalar.cast .U128 a) (UScalar.cast .U128 b) = some z ∧
      z.val = a.val * b.val := by
  have hs := U128.checked_mul_bv_spec (UScalar.cast .U128 a) (UScalar.cast .U128 b)
  cases h : U128.checked_mul (UScalar.cast .U128 a) (UScalar.cast .U128 b) with
  | some z =>
      simp only [h, cast128] at hs
      obtain ⟨_, hz, _⟩ := hs
      exact ⟨z, rfl, hz⟩
  | none =>
      simp only [h, cast128] at hs
      exfalso
      scalar_tac

private lemma div_u128 (a b : U128) (hb : b.val ≠ 0) :
    ∃ z : U128, U128.checked_div a b = some z ∧ z.val = a.val / b.val := by
  have hs := U128.checked_div_bv_spec a b
  cases h : U128.checked_div a b with
  | some z =>
      simp only [h] at hs
      exact ⟨z, rfl, hs.2.1⟩
  | none =>
      simp only [h] at hs
      exact absurd hs hb

private theorem deposit_spec (pool : state.StakePool) (lamports tokens : U64)
    (h : state.StakePool.calc_pool_tokens_for_deposit pool lamports = ok (some tokens)) :
    tokens.val =
      if pool.total_lamports.val = 0 ∨ pool.pool_token_supply.val = 0 then lamports.val
      else lamports.val * pool.pool_token_supply.val / pool.total_lamports.val := by
  unfold state.StakePool.calc_pool_tokens_for_deposit at h
  by_cases hT : pool.total_lamports = 0#u64
  · simp only [hT, ite_true] at h
    have he := ok_some_inj h
    simp [eq_zero64, hT, he]
  · by_cases hS : pool.pool_token_supply = 0#u64
    · simp only [hT, hS, ite_false, ite_true] at h
      have he := ok_some_inj h
      simp [eq_zero64, hS, he]
    · simp only [hT, hS, ite_false] at h
      simp only [lift, bind_ok] at h
      obtain ⟨z, hz, hzval⟩ := mul_u64 lamports pool.pool_token_supply
      rw [hz, branch_some, bind_ok] at h
      simp only [lift, bind_ok] at h
      have hTnz : (UScalar.cast .U128 pool.total_lamports).val ≠ 0 := by
        simpa [cast128, eq_zero64] using hT
      obtain ⟨q, hq, hqval⟩ :=
        div_u128 z (UScalar.cast .U128 pool.total_lamports) hTnz
      rw [hq, branch_some, bind_ok] at h
      by_cases hfit : q.val ≤ UScalar.max .U64
      · simp only [try_ok q hfit, rok, bind_ok] at h
        have he := ok_some_inj h
        have htv : tokens.val = q.val := by simpa [he] using cast64 q hfit
        simp only [eq_zero64] at hT hS
        simp [hT, hS, ite_false, htv, hqval, hzval, cast128]
      · simp only [try_err q hfit, rerr, bind_ok] at h
        exact (ok_some_ne_none h).elim

private theorem withdraw_spec (pool : state.StakePool) (tokens out : U64)
    (h : state.StakePool.calc_lamports_withdraw_amount pool tokens = ok (some out)) :
    out.val =
      if pool.pool_token_supply.val = 0 ∨ tokens.val * pool.total_lamports.val < pool.pool_token_supply.val
      then 0 else tokens.val * pool.total_lamports.val / pool.pool_token_supply.val := by
  unfold state.StakePool.calc_lamports_withdraw_amount at h
  simp only [lift, bind_ok] at h
  obtain ⟨z, hz, hzval⟩ := mul_u64 tokens pool.total_lamports
  rw [hz, branch_some, bind_ok] at h
  simp only [lift, bind_ok] at h
  set den := UScalar.cast .U128 pool.pool_token_supply
  have hden : den.val = pool.pool_token_supply.val := cast128 _
  by_cases hlt : z < den
  · simp only [hlt, ite_true] at h
    have he := ok_some_inj h
    have hltv : tokens.val * pool.total_lamports.val < pool.pool_token_supply.val := by
      simpa [hzval, hden, UScalar.lt_equiv] using hlt
    have : out.val = 0 := by rw [← he]; exact zero64
    simp [this, hltv]
  · simp only [hlt, ite_false] at h
    by_cases hdz : den = 0#u128
    · simp only [hdz, ite_true] at h
      have he := ok_some_inj h
      have hSv : pool.pool_token_supply.val = 0 := by simpa [hden, eq_zero128] using hdz
      have : out.val = 0 := by rw [← he]; exact zero64
      simp [this, hSv]
    · simp only [hdz, ite_false] at h
      have hnz : den.val ≠ 0 := by simpa [eq_zero128] using hdz
      obtain ⟨q, hq, hqval⟩ := div_u128 z den hnz
      rw [hq, branch_some, bind_ok] at h
      by_cases hfit : q.val ≤ UScalar.max .U64
      · simp only [try_ok q hfit, rok, bind_ok] at h
        have he := ok_some_inj h
        have htv : out.val = q.val := by simpa [he] using cast64 q hfit
        have hltv : ¬ z.val < den.val := by simpa [UScalar.lt_equiv] using hlt
        have hSv : ¬ pool.pool_token_supply.val = 0 := by simpa [hden] using hnz
        simp [htv, hqval, hzval, hden, hSv, hltv, ite_false]
      · simp only [try_err q hfit, rerr, bind_ok] at h
        exact (ok_some_ne_none h).elim

private theorem div_le_of_le_mul (num den L : Nat) (hden : 0 < den) (h : num ≤ L * den) :
    num / den ≤ L := by
  have hle : num / den ≤ (L * den) / den := Nat.div_le_div_right h
  simpa [Nat.mul_div_left L hden] using hle

private theorem ite_withdraw_le (den num L : Nat) (hden : 0 < den) (h : num ≤ L * den) :
    (if den = 0 ∨ num < den then 0 else num / den) ≤ L := by
  have hne : ¬ den = 0 := by omega
  by_cases hlt : num < den
  · simp [hlt]
  · simp only [hne, hlt, or_false, ite_false]
    exact div_le_of_le_mul num den L hden h

private theorem roundtrip (T S L t outv : Nat)
    (hempty : S = 0 → T = 0)
    (ht : t = if T = 0 ∨ S = 0 then L else L * S / T)
    (hv : outv = if S + t = 0 ∨ t * (T + L) < S + t then 0 else t * (T + L) / (S + t)) :
    outv ≤ L := by
  subst ht hv
  by_cases hem : T = 0 ∨ S = 0
  · simp only [hem, ite_true]
    by_cases hS : S = 0
    · have hT : T = 0 := hempty hS
      subst hT hS
      by_cases hL : L = 0
      · simp [hL]
      · have hpos : 0 < L := Nat.pos_of_ne_zero hL
        simp only [Nat.zero_add]
        exact ite_withdraw_le L (L * L) L hpos (Nat.le_refl _)
    · have hT : T = 0 := by
        cases hem with
        | inl h => exact h
        | inr h => exact absurd h hS
      subst hT
      simp only [Nat.zero_add]
      have hden : 0 < S + L := by omega
      apply ite_withdraw_le (S + L) (L * L) L hden
      rw [Nat.mul_add]
      exact Nat.le_add_left (L * L) (L * S)
  · simp only [hem, ite_false]
    have hT : T ≠ 0 := fun h => hem (Or.inl h)
    have hS : S ≠ 0 := fun h => hem (Or.inr h)
    have hTpos : 0 < T := Nat.pos_of_ne_zero hT
    have hSpos : 0 < S := Nat.pos_of_ne_zero hS
    have hden : 0 < S + L * S / T := Nat.lt_of_lt_of_le hSpos (Nat.le_add_right _ _)
    have hmul : L * S / T * T ≤ L * S := Nat.div_mul_le_self (L * S) T
    apply ite_withdraw_le (S + L * S / T) ((L * S / T) * (T + L)) L hden
    rw [Nat.mul_add, Nat.mul_add]
    have hcomm : (L * S / T) * L = L * (L * S / T) := Nat.mul_comm _ _
    rw [hcomm]
    exact Nat.add_le_add_right hmul _

theorem spl_stake_pool_core.state.StakePool.deposit_then_withdraw_no_profit
    (pool pool' : spl_stake_pool_core.state.StakePool) (lamports tokens out : Aeneas.Std.U64)
    (hempty : pool.pool_token_supply.val = 0 → pool.total_lamports.val = 0)
    (hdeposit : spl_stake_pool_core.state.StakePool.calc_pool_tokens_for_deposit pool lamports =
      Aeneas.Std.Result.ok (some tokens))
    (hlamports : pool'.total_lamports.val = pool.total_lamports.val + lamports.val)
    (hsupply : pool'.pool_token_supply.val = pool.pool_token_supply.val + tokens.val)
    (hwithdraw : spl_stake_pool_core.state.StakePool.calc_lamports_withdraw_amount pool' tokens =
      Aeneas.Std.Result.ok (some out)) :
    out.val ≤ lamports.val := by
  have hd := deposit_spec pool lamports tokens hdeposit
  have hw := withdraw_spec pool' tokens out hwithdraw
  simp only [hlamports, hsupply] at hw
  exact roundtrip pool.total_lamports.val pool.pool_token_supply.val lamports.val tokens.val out.val
    hempty hd hw
