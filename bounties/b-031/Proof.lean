import OrcaWhirlpoolMath

-- ===== LDC =====

namespace LDProof

def chainD (D : Nat) : List Nat → Nat → Nat → Nat
  | [], x, _ => x
  | K :: Ks, x, n => chainD D Ks (if n % 2 = 1 then x * K / D else x) (n / 2)

def KpL : List Nat := [79232123823359799118286999567, 79236085330515764027303304731, 79244008939048815603706035061,
  79259858533276714757314932305, 79291567232598584799939703904, 79355022692464371645785046466,
  79482085999252804386437311141, 79736823300114093921829183326, 80248749790819932309965073892,
  81282483887344747381513967011, 83390072131320151908154831281, 87770609709833776024991924138,
  97234110755111693312479820773, 119332217159966728226237229890, 179736315981702064433883588727,
  407748233172238350107850275304, 2098478828474011932436660412517, 55581415166113811149459800483533,
  38992368544603139932233054999993551]

def KnL : List Nat := [18445821805675392311, 18444899583751176498, 18443055278223354162, 18439367220385604838,
  18431993317065449817, 18417254355718160513, 18387811781193591352, 18329067761203520168,
  18212142134806087854, 17980523815641551639, 17526086738831147013, 16651378430235024244,
  15030750278693429944, 12247334978882834399, 8131365268884726200, 3584323654723342297,
  696457651847595233, 26294789957452057, 37481735321082]

/-- monotone in x when steps are monotone (any D>0) -/
theorem chainD_mono (D : Nat) (Ks : List Nat) (x y n : Nat) (h : x ≤ y) : chainD D Ks x n ≤ chainD D Ks y n := by
  induction Ks generalizing x y n with
  | nil => simpa [chainD]
  | cons K Ks ih =>
    simp only [chainD]
    apply ih
    split
    · exact Nat.div_le_div_right (Nat.mul_le_mul_right K h)
    · exact h

/-- gap preservation for growing steps -/
theorem chainD_gap (D : Nat) (hD : 0 < D) (Ks : List Nat) (hK : ∀ K ∈ Ks, D ≤ K) (g x y n : Nat) (h : x + g ≤ y) :
    chainD D Ks x n + g ≤ chainD D Ks y n := by
  induction Ks generalizing x y n with
  | nil => simpa [chainD]
  | cons K Ks ih =>
    simp only [chainD]
    apply ih (fun K' hK' => hK K' (List.mem_cons_of_mem _ hK'))
    split
    · have hKD : D ≤ K := hK K (List.mem_cons_self ..)
      have e1 : x * K / D + g = (x * K + g * D) / D := by rw [Nat.add_mul_div_right _ _ hD]
      rw [e1]
      apply Nat.div_le_div_right
      calc x * K + g * D ≤ x * K + g * K := by have := Nat.mul_le_mul_left g hKD; omega
        _ = (x + g) * K := by ring
        _ ≤ y * K := Nat.mul_le_mul_right K h
    · exact h

theorem chainD_ge (D : Nat) (hD : 0 < D) (Ks : List Nat) (hK : ∀ K ∈ Ks, D ≤ K) (x n : Nat) :
    x ≤ chainD D Ks x n := by
  induction Ks generalizing x n with
  | nil => simp [chainD]
  | cons K Ks ih =>
    simp only [chainD]
    refine le_trans ?_ (ih (fun K' hK' => hK K' (List.mem_cons_of_mem _ hK')) _ _)
    split
    · have hKD : D ≤ K := hK K (List.mem_cons_self ..)
      rw [Nat.le_div_iff_mul_le hD]
      exact Nat.mul_le_mul_left x hKD
    · exact le_refl _

def checkP (D g : Nat) : List Nat → Nat → Nat → Bool
  | [], _, _ => true
  | K :: Ks, x, y => decide (x + g ≤ y * K / D) && checkP D g Ks (x * K / D) y

theorem chainD_succ_gap (D : Nat) (hD : 0 < D) (g : Nat) (Ks : List Nat) (hK : ∀ K ∈ Ks, D ≤ K) (x y n : Nat)
    (hc : checkP D g Ks x y = true) (hn : n + 1 < 2 ^ Ks.length) :
    chainD D Ks x n + g ≤ chainD D Ks y (n + 1) := by
  induction Ks generalizing x y n with
  | nil => simp at hn
  | cons K Ks ih =>
    simp only [checkP, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hK' : ∀ K' ∈ Ks, D ≤ K' := fun K' hK' => hK K' (List.mem_cons_of_mem _ hK')
    simp only [chainD]
    simp only [List.length_cons, Nat.pow_succ] at hn
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have e1 : (2 * m) % 2 = 0 := by omega
      have e2 : (2 * m + 1) % 2 = 1 := by omega
      have e3 : (2 * m + 1) / 2 = m := by omega
      have e4 : (2 * m) / 2 = m := by omega
      simp only [e1, e2, e3, e4, ite_true]
      simp only [show ¬ (0 = 1) from by omega, ite_false]
      exact chainD_gap D hD Ks hK' g _ _ m hc.1
    · have e1 : (2 * m + 1) % 2 = 1 := by omega
      have e2 : (2 * m + 1 + 1) % 2 = 0 := by omega
      have e3 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      have e4 : (2 * m + 1) / 2 = m := by omega
      simp only [e1, e2, e3, e4, ite_true, show ¬ (0 = 1) from by omega, ite_false]
      exact ih hK' _ _ m hc.2 (by omega)

theorem KpL_ge : ∀ K ∈ KpL, 2^96 ≤ K := by decide
theorem checkP_ok : checkP (2^96) (2^32) KpL (2^96) (2^96) = true := by decide
theorem KpL_len : KpL.length = 19 := rfl

end LDProof

namespace LDProof

def condL (D N : Nat) : List Nat → Nat → Bool
  | [], c => decide (1 ≤ c)
  | K :: Ks, c => decide (N * (D - 1) ≤ K * c) && condL D N Ks ((K * c - N * (D - 1)) / D)

theorem condL_mono (D N : Nat) (Ks : List Nat) (c c2 : Nat) (h : condL D N Ks c = true) (hc : c ≤ c2) :
    condL D N Ks c2 = true := by
  induction Ks generalizing c c2 with
  | nil => simp [condL] at *; omega
  | cons K Ks ih =>
    simp only [condL, Bool.and_eq_true, decide_eq_true_eq] at *
    have hm : K * c ≤ K * c2 := Nat.mul_le_mul_left K hc
    refine ⟨by omega, ih _ _ h.2 ?_⟩
    exact Nat.div_le_div_right (by omega)

/-- one shrinking step preserves the robust gap -/
theorem step_slack (D N K a b c : Nat) (hD : 0 < D) (hinv : (N + 1) * a + c ≤ N * b)
    (hcK : N * (D - 1) ≤ K * c) :
    (N + 1) * (a * K / D) + (K * c - N * (D - 1)) / D ≤ N * (b * K / D) := by
  have h1 : D * (a * K / D) ≤ a * K := Nat.mul_div_le (a * K) D
  have h2 : b * K < D * (b * K / D) + D := by
    have := Nat.div_add_mod (b * K) D; have := Nat.mod_lt (b * K) hD; omega
  have h3 : D * ((K * c - N * (D - 1)) / D) ≤ K * c - N * (D - 1) := Nat.mul_div_le _ D
  have hmul : ((N + 1) * a + c) * K ≤ N * b * K := by
    have := Nat.mul_le_mul_right K hinv; simpa [Nat.mul_assoc] using this
  -- multiply target by D
  suffices hs : D * ((N + 1) * (a * K / D) + (K * c - N * (D - 1)) / D) ≤ D * (N * (b * K / D)) from
    Nat.le_of_mul_le_mul_left hs hD
  have e1 : D * ((N + 1) * (a * K / D)) = (N + 1) * (D * (a * K / D)) := by ring
  have e2 : D * (N * (b * K / D)) = N * (D * (b * K / D)) := by ring
  rw [Nat.mul_add, e1, e2]
  have h1' : (N + 1) * (D * (a * K / D)) ≤ (N + 1) * (a * K) := Nat.mul_le_mul_left _ h1
  have h2' : N * (b * K) ≤ N * (D * (b * K / D)) + N * (D - 1) := by
    have : b * K ≤ D * (b * K / D) + (D - 1) := by omega
    have := Nat.mul_le_mul_left N this; rw [Nat.mul_add] at this; exact this
  have e3 : ((N + 1) * a + c) * K = (N + 1) * (a * K) + K * c := by ring
  have e4 : N * b * K = N * (b * K) := by ring
  rw [e3, e4] at hmul
  generalize D * ((K * c - N * (D - 1)) / D) = Z at *
  generalize D * (a * K / D) = A' at *
  generalize D * (b * K / D) = B' at *
  generalize (N + 1) * (a * K) = P at *
  generalize N * (b * K) = Q at *
  generalize K * c = R at *
  generalize N * (D - 1) = S at *
  have : (N + 1) * A' ≤ P := h1'
  generalize (N + 1) * A' = U at *
  generalize N * B' = V at *
  omega

theorem chain_pres (D N : Nat) (hD : 0 < D) (Ks : List Nat) (hK : ∀ K ∈ Ks, K ≤ D) (a b c n : Nat)
    (hinv : (N + 1) * a + c ≤ N * b) (hc : condL D N Ks c = true) :
    chainD D Ks a n < chainD D Ks b n := by
  induction Ks generalizing a b c n with
  | nil =>
    simp [condL, chainD] at *
    have : N * a + a + c ≤ N * b := by rw [Nat.add_mul, Nat.one_mul] at hinv; omega
    by_contra hh
    have : N * b ≤ N * a := Nat.mul_le_mul_left N (by omega)
    omega
  | cons K Ks ih =>
    simp only [condL, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hK' : ∀ K' ∈ Ks, K' ≤ D := fun K' hK' => hK K' (List.mem_cons_of_mem _ hK')
    simp only [chainD]
    split
    · exact ih hK' _ _ _ _ (step_slack D N K a b c hD hinv hc.1) hc.2
    · apply ih hK' _ _ c _ hinv
      apply condL_mono D N Ks _ c hc.2
      have hKD : K ≤ D := hK K (List.mem_cons_self ..)
      apply Nat.div_le_of_le_mul
      have : K * c ≤ D * c := Nat.mul_le_mul_right c hKD
      omega

def checkN (D N : Nat) : List Nat → Nat → Nat → Bool
  | [], _, _ => true
  | K :: Ks, x, y =>
    decide ((N + 1) * (y * K / D) ≤ N * x) && condL D N Ks (N * x - (N + 1) * (y * K / D)) &&
      checkN D N Ks (x * K / D) y

theorem chainN_succ (D N : Nat) (hD : 0 < D) (Ks : List Nat) (hK : ∀ K ∈ Ks, K ≤ D) (x y n : Nat)
    (hc : checkN D N Ks x y = true) (hn : n + 1 < 2 ^ Ks.length) :
    chainD D Ks y (n + 1) < chainD D Ks x n := by
  induction Ks generalizing x y n with
  | nil => simp at hn
  | cons K Ks ih =>
    simp only [checkN, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hK' : ∀ K' ∈ Ks, K' ≤ D := fun K' hK' => hK K' (List.mem_cons_of_mem _ hK')
    simp only [chainD]
    simp only [List.length_cons, Nat.pow_succ] at hn
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have e1 : (2 * m) % 2 = 0 := by omega
      have e2 : (2 * m + 1) % 2 = 1 := by omega
      have e3 : (2 * m + 1) / 2 = m := by omega
      have e4 : (2 * m) / 2 = m := by omega
      simp only [e1, e2, e3, e4, ite_true, show ¬ (0 = 1) from by omega, ite_false]
      exact chain_pres D N hD Ks hK' _ _ _ m (by omega) hc.1.2
    · have e1 : (2 * m + 1) % 2 = 1 := by omega
      have e2 : (2 * m + 1 + 1) % 2 = 0 := by omega
      have e3 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      have e4 : (2 * m + 1) / 2 = m := by omega
      simp only [e1, e2, e3, e4, ite_true, show ¬ (0 = 1) from by omega, ite_false]
      exact ih hK' _ _ m hc.2 (by omega)

theorem KnL_le : ∀ K ∈ KnL, K ≤ 2^64 := by decide
theorem checkN_ok : checkN (2^64) 40000 KnL (2^64) (2^64) = true := by decide

end LDProof


-- ===== LDD =====
namespace LDProof

theorem chainD_append (D : Nat) (L1 L2 : List Nat) (x n : Nat) :
    chainD D (L1 ++ L2) x n = chainD D L2 (chainD D L1 x n) (n / 2 ^ L1.length) := by
  induction L1 generalizing x n with
  | nil => simp [chainD]
  | cons K L ih =>
    simp only [List.cons_append, chainD, ih, List.length_cons]
    congr 1
    rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm (2^L.length) 2]

theorem chainD_single (D K x m : Nat) : chainD D [K] x m = if m % 2 = 1 then x * K / D else x := by
  simp [chainD]

def Mc (D : Nat) (L : List Nat) (x0 : Nat) (k n : Nat) : Nat := chainD D (L.take (k + 1)) x0 n

theorem Mc_succ (D : Nat) (L : List Nat) (x0 k n : Nat) (hk : k + 1 < L.length) :
    Mc D L x0 (k + 1) n = if (n / 2 ^ (k + 1)) % 2 = 1 then Mc D L x0 k n * L[k+1] / D else Mc D L x0 k n := by
  unfold Mc
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, chainD_append, chainD_single]
  rw [List.length_take, Nat.min_eq_left (by omega)]

theorem Mc_zero (D : Nat) (K : Nat) (L : List Nat) (x0 n : Nat) :
    Mc D (K :: L) x0 0 n = if n % 2 = 1 then x0 * K / D else x0 := by
  simp [Mc, chainD]

theorem Mc_full (D : Nat) (L : List Nat) (x0 n : Nat) : Mc D L x0 (L.length - 1) n = chainD D L x0 n := by
  unfold Mc
  cases L with
  | nil => simp
  | cons K L => simp

theorem Mc_le_full (D : Nat) (hD : 0 < D) (L : List Nat) (hK : ∀ K ∈ L, D ≤ K) (x0 k n : Nat) :
    Mc D L x0 k n ≤ chainD D L x0 n := by
  unfold Mc
  conv => rhs; rw [← List.take_append_drop (k + 1) L]
  rw [chainD_append]
  apply chainD_ge D hD
  intro K hK'
  exact hK K (List.mem_of_mem_drop hK')


theorem chainD_le (D : Nat) (hD : 0 < D) (L : List Nat) (hK : ∀ K ∈ L, K ≤ D) (x n : Nat) : chainD D L x n ≤ x := by
  induction L generalizing x n with
  | nil => simp [chainD]
  | cons K L ih =>
    simp only [chainD]
    refine le_trans (ih (fun K' hK' => hK K' (List.mem_cons_of_mem _ hK')) _ _) ?_
    split
    · apply Nat.div_le_of_le_mul
      have := Nat.mul_le_mul_left x (hK K (List.mem_cons_self ..)); rw [Nat.mul_comm D x]; exact this
    · exact le_refl _

theorem Mc_le_x0 (D : Nat) (hD : 0 < D) (L : List Nat) (hK : ∀ K ∈ L, K ≤ D) (x0 k n : Nat) : Mc D L x0 k n ≤ x0 :=
  chainD_le D hD _ (fun K h => hK K (List.mem_of_mem_take h)) _ _

theorem mono_of_succ (f : Nat → Nat) (B : Nat) (h : ∀ n, n + 1 ≤ B → f n < f (n + 1)) :
    ∀ a b, a < b → b ≤ B → f a < f b := by
  intro a b hab hb
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with h1 | h1
    · exact lt_trans (ih h1 (by omega)) (h b hb)
    · subst h1; exact h a hb

theorem anti_of_succ (f : Nat → Nat) (B : Nat) (h : ∀ n, n + 1 ≤ B → f (n + 1) < f n) :
    ∀ a b, a < b → b ≤ B → f b < f a := by
  intro a b hab hb
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with h1 | h1
    · exact lt_trans (h b hb) (ih h1 (by omega))
    · subst h1; exact h a hb

def posFull (n : Nat) : Nat := chainD (2^96) KpL (2^96) n
def negFull (n : Nat) : Nat := chainD (2^64) KnL (2^64) n

theorem pos_gap (n : Nat) (hn : n + 1 ≤ 443636) : posFull n + 2^32 ≤ posFull (n + 1) :=
  chainD_succ_gap (2^96) (by positivity) (2^32) KpL KpL_ge _ _ n checkP_ok (by rw [KpL_len]; omega)

theorem pos_price_succ (n : Nat) (hn : n + 1 ≤ 443636) : posFull n / 2^32 < posFull (n + 1) / 2^32 := by
  have := pos_gap n hn
  have h2 : (posFull n + 2^32) / 2^32 = posFull n / 2^32 + 1 := by omega
  have h3 : (posFull n + 2^32) / 2^32 ≤ posFull (n+1) / 2^32 := Nat.div_le_div_right this
  omega

theorem pos_le (a b : Nat) (hab : a ≤ b) (hb : b ≤ 443636) : posFull a ≤ posFull b := by
  rcases Nat.eq_or_lt_of_le hab with h | h
  · rw [h]
  · exact le_of_lt (mono_of_succ posFull 443636 (fun n hn => by have := pos_gap n hn; omega) a b h hb)

theorem posFull_max : posFull 443636 < 2^128 := by decide

theorem posFull_lt (n : Nat) (hn : n ≤ 443636) : posFull n < 2^128 :=
  lt_of_le_of_lt (pos_le n 443636 hn (le_refl _)) posFull_max

theorem posFull_zero : posFull 0 = 2^96 := by decide

theorem neg_succ (m : Nat) (hm : m + 1 ≤ 443636) : negFull (m + 1) < negFull m :=
  chainN_succ (2^64) 40000 (by positivity) KnL KnL_le _ _ m checkN_ok (by rw [show KnL.length = 19 from rfl]; omega)

theorem negFull_one : negFull 1 < 2^64 := by decide

end LDProof


-- ===== LDA =====
open Aeneas Aeneas.Std Result
open orca_whirlpool_math

namespace LDProof

theorem spec_eq_ok {α} {m : Result α} {p : α → Prop} (h : m ⦃ x => p x ⦄) : ∃ v, m = ok v ∧ p v := by
  cases m <;> simp_all [WP.spec_ok]

def W (x : math.u256_math.U256Muldiv) : Nat :=
  x.items.val.foldr (fun (w : Aeneas.Std.U64) (acc : Nat) => w.val + 2 ^ 64 * acc) 0

theorem lo_u128_spec (x : U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128 x ⦃ z => z.val = x.val % 2^64 ⦄ := by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128 math.u256_math.U64_MAX
  simp only [bind_ok, WP.spec_ok]
  rw [UScalar.val_and, UScalar.cast_val_eq]
  have : (core.num.U64.MAX).val = 2^64 - 1 := by rfl
  rw [this]
  norm_num
  exact Nat.and_two_pow_sub_one_eq_mod _ 64

theorem hi_u128_spec (x : U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128 x ⦃ z => z.val = x.val / 2^64 ⦄ := by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128 math.u256_math.U64_RESOLUTION
  step*

theorem lo_spec (x : U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo x ⦃ z => z.val = x.val % 2^64 ⦄ := by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo math.u256_math.U64_MAX
  simp only [bind_ok, WP.spec_ok, lift]
  rw [UScalar.cast_val_eq, UScalar.val_and, UScalar.cast_val_eq]
  have : (core.num.U64.MAX).val = 2^64 - 1 := by rfl
  rw [this]
  norm_num
  rw [Nat.and_two_pow_sub_one_eq_mod _ 64]
  simp

theorem hi_spec (x : U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi x ⦃ z => z.val = x.val / 2^64 ⦄ := by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi math.u256_math.U64_RESOLUTION
  step*

theorem u128_lt (x : U128) : x.val < 2^128 := by
  scalar_tac
theorem u64_lt (x : U64) : x.val < 2^64 := by
  scalar_tac

theorem hi_lo_spec (h l : U64) :
    math.u256_math.hi_lo h l ⦃ z => z.val = h.val * 2^64 + l.val ⦄ := by
  unfold math.u256_math.hi_lo math.u256_math.U64_RESOLUTION
  step*
  have hh := u64_lt h; have hl := u64_lt l
  rw [UScalar.val_or, i1_post, i_post, i2_post, UScalar.cast_val_eq, UScalar.cast_val_eq]
  have hs : (U128.size : Nat) = 2^128 := by simp [U128.size, U128.numBits]
  simp only [UScalarTy.numBits, hs]
  rw [Nat.mod_eq_of_lt (by omega : h.val < 2^128), Nat.mod_eq_of_lt (by omega : l.val < 2^128), Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega)]
  rw [Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hl]

theorem new_spec (h l : U128) :
    math.u256_math.U256Muldiv.new h l ⦃ z => W z = l.val + 2^128 * h.val ⦄ := by
  unfold math.u256_math.U256Muldiv.new
  let* ⟨ i, i_post ⟩ ← lo_spec
  let* ⟨ i1, i1_post ⟩ ← hi_spec
  let* ⟨ i2, i2_post ⟩ ← lo_spec
  let* ⟨ i3, i3_post ⟩ ← hi_spec
  simp [W, Array.make, i_post, i1_post, i2_post, i3_post]
  omega

theorem mul_math (a b : Nat) (ha : a < 2^128) (hb : b < 2^128) :
    let al := a % 2^64; let ah := a / 2^64; let bl := b % 2^64; let bh := b / 2^64
    let c0 := al * bl; let a1 := al * bh; let b0 := ah * bl
    let c1 := c0 / 2^64 + a1 % 2^64 + b0 % 2^64
    ((c1 % 2^64) * 2^64 + c0 % 2^64) + 2^128 * (ah * bh + c1 / 2^64 + a1 / 2^64 + b0 / 2^64) = a * b := by
  intro al ah bl bh c0 a1 b0 c1
  have e : a * b = ah*bh*2^128 + (al*bh + ah*bl)*2^64 + al*bl := by
    have h1 : a = ah * 2^64 + al := by omega
    have h2 : b = bh * 2^64 + bl := by omega
    rw [h1, h2]; ring
  rw [e]
  simp only [c1, c0, a1, b0]
  generalize al * bl = X; generalize al * bh = Y; generalize ah * bl = Z; generalize ah*bh = Q
  omega

theorem mul_u256_spec (a b : U128) :
    math.u256_math.mul_u256 a b ⦃ r => W r = a.val * b.val ⦄ := by
  have ha := u128_lt a; have hb := u128_lt b
  have hal : a.val % 2^64 < 2^64 := Nat.mod_lt _ (by norm_num)
  have hbl : b.val % 2^64 < 2^64 := Nat.mod_lt _ (by norm_num)
  have hah : a.val / 2^64 < 2^64 := by omega
  have hbh : b.val / 2^64 < 2^64 := by omega
  have m1 : ∀ x y : Nat, x < 2^64 → y < 2^64 → x * y ≤ 2^128 - 2^65 + 1 := by
    intro x y hx hy
    have : x * y ≤ (2^64-1)*(2^64-1) := Nat.mul_le_mul (by omega) (by omega)
    norm_num at this ⊢; omega
  unfold math.u256_math.mul_u256
  let* ⟨ i, i_post ⟩ ← lo_u128_spec
  let* ⟨ i1, i1_post ⟩ ← lo_u128_spec
  let* ⟨ c0, c0_post ⟩ ← U128.mul_spec
  let* ⟨ i2, i2_post ⟩ ← hi_u128_spec
  let* ⟨ a1, a1_post ⟩ ← U128.mul_spec
  let* ⟨ i3, i3_post ⟩ ← hi_u128_spec
  let* ⟨ b0, b0_post ⟩ ← U128.mul_spec
  let* ⟨ i4, i4_post ⟩ ← hi_u128_spec
  let* ⟨ i5, i5_post ⟩ ← lo_u128_spec
  let* ⟨ i6, i6_post ⟩ ← U128.add_spec
  let* ⟨ i7, i7_post ⟩ ← lo_u128_spec
  let* ⟨ c1, c1_post ⟩ ← U128.add_spec
  let* ⟨ i8, i8_post ⟩ ← lo_spec
  let* ⟨ i9, i9_post ⟩ ← lo_spec
  let* ⟨ c01, c01_post ⟩ ← hi_lo_spec
  let* ⟨ i10, i10_post ⟩ ← U128.mul_spec
  let* ⟨ i11, i11_post ⟩ ← hi_u128_spec
  let* ⟨ i12, i12_post ⟩ ← U128.add_spec
  let* ⟨ i13, i13_post ⟩ ← hi_u128_spec
  let* ⟨ i14, i14_post ⟩ ← U128.add_spec
  let* ⟨ i15, i15_post ⟩ ← hi_u128_spec
  let* ⟨ c11, c11_post ⟩ ← U128.add_spec
  let* ⟨ r, r_post ⟩ ← new_spec
  all_goals (simp only [U128.max_eq, *] at ⊢)
  all_goals (have hmm := mul_math a.val b.val ha hb; simp only at hmm)
  exact hmm

theorem new_items_spec (h l : U128) :
    math.u256_math.U256Muldiv.new h l ⦃ z => z.items.val.map UScalar.val = [l.val % 2^64, l.val / 2^64, h.val % 2^64, h.val / 2^64] ⦄ := by
  unfold math.u256_math.U256Muldiv.new
  let* ⟨ i, i_post ⟩ ← lo_spec
  let* ⟨ i1, i1_post ⟩ ← hi_spec
  let* ⟨ i2, i2_post ⟩ ← lo_spec
  let* ⟨ i3, i3_post ⟩ ← hi_spec
  simp [Array.make, i_post, i1_post, i2_post, i3_post]

open math.u256_math

theorem list4 (l : List U64) (a b c d : Nat) (h : l.map UScalar.val = [a, b, c, d]) :
    ∃ u0 u1 u2 u3 : U64, l = [u0, u1, u2, u3] ∧ u0.val = a ∧ u1.val = b ∧ u2.val = c ∧ u3.val = d := by
  match l, h with
  | [u0, u1, u2, u3], h => simp at h; exact ⟨u0, u1, u2, u3, rfl, h⟩

theorem swr_spec (x : U256Muldiv) (w0 w1 w2 w3 : Nat) (hx : x.items.val.map UScalar.val = [w0, w1, w2, w3]) :
    U256Muldiv.shift_word_right x ⦃ r => r.items.val.map UScalar.val = [w1, w2, w3, 0] ⦄ := by
  obtain ⟨u0, u1, u2, u3, hl, rfl, rfl, rfl, rfl⟩ := list4 _ _ _ _ _ hx
  unfold U256Muldiv.shift_word_right U256Muldiv.shift_word_right_loop
  simp only [NUM_WORDS]
  let* ⟨ result, result_post ⟩ ← new_items_spec
  let* ⟨ i, i_post, i_post1 ⟩ ← Usize.sub_spec
  apply loop.spec_decr_nat (fun p => 3 - p.1.start.val)
    (fun p => p.1.end.val = 3 ∧ (
      (p.1.start.val = 0 ∧ p.2.items.val.map UScalar.val = [0,0,0,0]) ∨
      (p.1.start.val = 1 ∧ p.2.items.val.map UScalar.val = [u1.val,0,0,0]) ∨
      (p.1.start.val = 2 ∧ p.2.items.val.map UScalar.val = [u1.val,u2.val,0,0]) ∨
      (p.1.start.val = 3 ∧ p.2.items.val.map UScalar.val = [u1.val,u2.val,u3.val,0])))
  · rintro ⟨rg, res⟩ ⟨hend, hinv⟩
    simp only at hend hinv
    unfold U256Muldiv.shift_word_right_loop.body
    have hlen2 : res.items.val.length = 4 := res.items.property
    step*
    all_goals (split at o_post)
    all_goals (try (obtain ⟨h1, h2⟩ := o_post))
    all_goals (try subst_vars)
    all_goals (try simp_all)
    all_goals (rcases hinv with ⟨hs, hr⟩ | ⟨hs, hr⟩ | ⟨hs, hr⟩ | ⟨hs, hr⟩ <;> simp_all <;> first | omega | scalar_tac)
  · simp_all
end LDProof

namespace LDProof
open math.u256_math
theorem copy_spec (x : U256Muldiv) : U256Muldiv.copy x ⦃ r => r.items.val = x.items.val ⦄ := by
  unfold U256Muldiv.copy
  step*
  subst_vars
  simp [Array.from_slice, Array.to_slice]

theorem srl0_spec (x : U256Muldiv) (w0 w1 w2 w3 : Nat) (hx : x.items.val.map UScalar.val = [w0, w1, w2, w3]) :
    U256Muldiv.shift_right_loop0 96#u32 x ⦃ s r => s.val = 32 ∧ r.items.val.map UScalar.val = [w1, w2, w3, 0] ⦄ := by
  unfold U256Muldiv.shift_right_loop0
  apply loop.spec_decr_nat (fun p => p.1.val)
    (fun p => (p.1.val = 96 ∧ p.2.items.val.map UScalar.val = [w0, w1, w2, w3]) ∨
              (p.1.val = 32 ∧ p.2.items.val.map UScalar.val = [w1, w2, w3, 0]))
  · rintro ⟨s, res⟩ hinv
    simp only at hinv
    unfold U256Muldiv.shift_right_loop0.body
    simp only [U64_RESOLUTION]
    rcases hinv with ⟨hs, hr⟩ | ⟨hs, hr⟩
    · have : s ≥ 64#u32 := by scalar_tac
      simp only [this, ite_true]
      step with swr_spec res w0 w1 w2 w3 hr
      step*
    · have : ¬ (s ≥ 64#u32) := by scalar_tac
      simp only [this, ite_false]
      simp_all
  · left; simp_all

def nw (a b : Nat) : Nat := a / 2^32 + (b * 2^32) % 2^64

theorem or_lemma (a b : Nat) (ha : a < 2^64) : (a >>> 32) ||| ((b <<< 32) % 2^64) = a / 2^32 + (b * 2^32) % 2^64 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have h1 : (b * 2^32) % 2^64 = 2^32 * (b % 2^32) := by
    rw [show (2:Nat)^64 = 2^32 * 2^32 by norm_num, Nat.mul_comm b, Nat.mul_mod_mul_left]
  rw [h1, Nat.lor_comm, ← Nat.two_pow_add_eq_or_of_lt]
  · omega
  · rw [Nat.div_lt_iff_lt_mul (by norm_num)]; omega

set_option maxHeartbeats 1000000 in
theorem srl1_spec (x : U256Muldiv) (s : U32) (hs : s.val = 32) (v0 v1 v2 v3 : Nat)
    (hx : x.items.val.map UScalar.val = [v0, v1, v2, v3]) :
    U256Muldiv.shift_right_loop1 ⟨0#usize, 3#usize⟩ s x ⦃ r =>
      r.items.val.map UScalar.val = [nw v0 v1, nw v1 v2, nw v2 v3, v3] ⦄ := by
  obtain ⟨x0, x1, x2, x3, _, ex0, ex1, ex2, ex3⟩ := list4 _ _ _ _ _ hx
  have hv0 : v0 < 2^64 := ex0 ▸ u64_lt x0
  have hv1 : v1 < 2^64 := ex1 ▸ u64_lt x1
  have hv2 : v2 < 2^64 := ex2 ▸ u64_lt x2
  have hsz : (U64.size : Nat) = 2^64 := by simp [U64.size, U64.numBits]
  unfold U256Muldiv.shift_right_loop1
  apply loop.spec_decr_nat (fun p => 3 - p.1.start.val)
    (fun p => p.1.end.val = 3 ∧ (
      (p.1.start.val = 0 ∧ p.2.items.val.map UScalar.val = [v0, v1, v2, v3]) ∨
      (p.1.start.val = 1 ∧ p.2.items.val.map UScalar.val = [nw v0 v1, v1, v2, v3]) ∨
      (p.1.start.val = 2 ∧ p.2.items.val.map UScalar.val = [nw v0 v1, nw v1 v2, v2, v3]) ∨
      (p.1.start.val = 3 ∧ p.2.items.val.map UScalar.val = [nw v0 v1, nw v1 v2, nw v2 v3, v3])))
  · rintro ⟨rg, res⟩ ⟨hend, hinv⟩
    simp only at hend hinv
    unfold U256Muldiv.shift_right_loop1.body
    simp only [U64_RESOLUTION]
    have hlen2 : res.items.val.length = 4 := res.items.property
    step*
    all_goals (split at o_post)
    all_goals (try (obtain ⟨h1, h2⟩ := o_post))
    all_goals (try subst_vars)
    all_goals (try simp_all)
    all_goals (rcases hinv with ⟨hs, hr⟩ | ⟨hs, hr⟩ | ⟨hs, hr⟩ | ⟨hs, hr⟩)
    all_goals (obtain ⟨u0, u1, u2, u3, hl, e0, e1, e2, e3⟩ := list4 _ _ _ _ _ hr)
    all_goals (simp_all)
    all_goals (first | scalar_tac | (rw [show (18446744073709551616:Nat) = 2^64 by norm_num]; exact or_lemma _ _ (by omega)))
  · simp_all
end LDProof


-- ===== LDB =====
open Aeneas Aeneas.Std Result
open orca_whirlpool_math

namespace LDProof
theorem rev_next_spec (r : core.ops.range.Range Usize) :
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize) ⟨r⟩
    ⦃ o it => if r.start.val < r.end.val then
        (∃ e : Usize, o = some e ∧ e.val + 1 = r.end.val ∧ it.iter.start = r.start ∧ it.iter.end = e)
      else o = none ⦄ := by
  simp only [core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
    core.ops.range.Range.Insts.DoubleEndedIterator]
  unfold core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back
  simp [core.iter.range.StepUsize, core.iter.range.UScalarStep, core.iter.range.UScalarStep.backward_checked, core.cmp.PartialOrdUsize, core.cmp.impls.PartialOrdUsize.lt]
  by_cases h : r.start.val < r.end.val
  · have h1 : 1 ≤ r.end.val := by omega
    simp [h, h1, UScalar.ofNatCore_val_eq]
  · simp [h]
end LDProof

namespace LDProof
open math.u256_math

theorem num_words_le2 (x : U256Muldiv) (a b : Nat) (hx : x.items.val.map UScalar.val = [a, b, 0, 0]) :
    U256Muldiv.num_words x ⦃ n => n.val ≤ 2 ⦄ := by
  obtain ⟨u0, u1, u2, u3, hl, e0, e1, e2, e3⟩ := list4 _ _ _ _ _ hx
  unfold U256Muldiv.num_words U256Muldiv.num_words_loop
  step*
  apply loop.spec_decr_nat (fun it => it.iter.end.val)
    (fun it => it.iter.start.val = 0 ∧ it.iter.end.val ≤ 4)
  · rintro ⟨rg⟩ ⟨hs, he⟩
    simp only at hs he
    unfold U256Muldiv.num_words_loop.body
    step with rev_next_spec rg
    split at o_post
    · obtain ⟨e, rfl, he1, hs1, he2⟩ := o_post
      have hlen : x.items.val.length = 4 := x.items.property
      simp only
      step*
      · have hev : e.val < 4 := by omega
        rename_i hne
        have : e.val = 0 ∨ e.val = 1 ∨ e.val = 2 ∨ e.val = 3 := by omega
        rcases this with h|h|h|h <;> simp_all <;> (rename_i hh; apply hh; scalar_tac)
    · rw [o_post]; simp
  · simp_all [Array.to_slice, Slice.len]

theorem try_into_spec (x : U256Muldiv) (a b : Nat) (hx : x.items.val.map UScalar.val = [a, b, 0, 0]) :
    U256Muldiv.try_into_u128 x ⦃ r => ∃ v : U128, r = .Ok v ∧ v.val = a + 2^64 * b ⦄ := by
  obtain ⟨u0, u1, u2, u3, hl, e0, e1, e2, e3⟩ := list4 _ _ _ _ _ hx
  unfold U256Muldiv.try_into_u128
  step with num_words_le2 x a b hx
  have : ¬ (i > 2#usize) := by scalar_tac
  simp only [this, ite_false]
  have hlen : x.items.val.length = 4 := x.items.property
  simp only [U64_RESOLUTION]
  step*
  refine ⟨i6, rfl, ?_⟩
  have hi1 : i1.val = b := by simp_all
  have hi4 : i4.val = a := by simp_all
  have hb : b < 2^64 := hi1 ▸ u64_lt i1
  have ha : a < 2^64 := hi4 ▸ u64_lt i4
  have hs : (U128.size : Nat) = 2^128 := by simp [U128.size, U128.numBits]
  rw [i6_post, UScalar.val_or, i3_post, i2_post, i5_post, UScalar.cast_val_eq, UScalar.cast_val_eq, hi1, hi4, hs]
  simp only [UScalarTy.numBits]
  rw [Nat.mod_eq_of_lt (by omega : b < 2^128), Nat.mod_eq_of_lt (by omega : a < 2^128), Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt ha]
  ring

theorem sr96_spec (x : U256Muldiv) (w0 w1 w2 w3 : Nat) (hx : x.items.val.map UScalar.val = [w0, w1, w2, w3]) :
    U256Muldiv.shift_right x 96#u32 ⦃ r => r.items.val.map UScalar.val = [nw w1 w2, nw w2 w3, nw w3 0, 0] ⦄ := by
  unfold U256Muldiv.shift_right
  simp only [U64_RESOLUTION, NUM_WORDS]
  step*
  step with copy_spec x
  have hc : result.items.val.map UScalar.val = [w0, w1, w2, w3] := by rw [result_post]; exact hx
  step with srl0_spec result w0 w1 w2 w3 hc as ⟨shift_amount1, result1, hs32, hr1⟩
  have : ¬ (shift_amount1 = 0#u32) := by intro h; rw [h] at hs32; simp at hs32
  simp only [this, ite_false]
  step*
  have hi2 : i2 = 3#usize := by scalar_tac
  rw [hi2]
  step with srl1_spec result1 shift_amount1 hs32 w1 w2 w3 0 hr1
  have hlen : result2.items.val.length = 4 := result2.items.property
  step*
  obtain ⟨v0, v1, v2, v3, hl, e0, e1, e2, e3⟩ := list4 _ _ _ _ _ result2_post
  simp_all

theorem W_words (x : U256Muldiv) : ∃ w0 w1 w2 w3 : Nat, x.items.val.map UScalar.val = [w0, w1, w2, w3] ∧
    W x = w0 + 2^64 * (w1 + 2^64 * (w2 + 2^64 * w3)) ∧ w0 < 2^64 ∧ w1 < 2^64 ∧ w2 < 2^64 ∧ w3 < 2^64 := by
  have hlen : x.items.val.length = 4 := x.items.property
  unfold W
  generalize x.items.val = l at *
  match l, hlen with
  | [u0, u1, u2, u3], _ =>
    exact ⟨u0.val, u1.val, u2.val, u3.val, rfl, by simp, u64_lt u0, u64_lt u1, u64_lt u2, u64_lt u3⟩

theorem ms96_spec (a b : U128) (h : a.val * b.val < 2^224) :
    math.tick_math.mul_shift_96 a b ⦃ c => c.val = a.val * b.val / 2^96 ⦄ := by
  unfold math.tick_math.mul_shift_96
  step with mul_u256_spec a b as ⟨um, hum⟩
  obtain ⟨w0, w1, w2, w3, hw, hW, b0, b1, b2, b3⟩ := W_words um
  step with sr96_spec um w0 w1 w2 w3 hw as ⟨um1, hum1⟩
  have h3 : w3 < 2^32 := by
    rw [hum] at hW
    generalize a.val * b.val = P at *
    omega
  have hz : nw w3 0 = 0 := by simp [nw]; omega
  rw [hz] at hum1
  step with try_into_spec um1 _ _ hum1 as ⟨r, v, hr, hv⟩
  subst hr
  simp [core.result.Result.unwrap]
  rw [hv]
  rw [hum] at hW
  generalize a.val * b.val = P at *
  simp only [nw]
  omega
end LDProof


-- ===== E12 =====
open Aeneas Aeneas.Std Result
open orca_whirlpool_math
namespace LDProof

theorem i32_nonneg_toNat (t : I32) (h : 0 ≤ t.val) : t.bv.toNat = t.val.toNat := by
  have h2 : t.bv.toInt = t.val := rfl
  have hlt : t.bv.toNat < 2^32 := t.bv.isLt
  rw [BitVec.toInt_eq_toNat_cond] at h2
  split at h2 <;> omega

theorem i32_eq_iff (x y : I32) : x = y ↔ (IScalar.bv x).toNat = (IScalar.bv y).toNat := by
  constructor
  · intro h; rw [h]
  · intro h; cases x; cases y; simp only [IScalar.mk.injEq]; exact BitVec.eq_of_toNat_eq h

theorem bit_test (t c : I32) (k : Nat) (ht : 0 ≤ t.val) (hcn : c.bv.toNat = 2^k) :
    ((t &&& c) != 0#i32) = true ↔ (t.val.toNat / 2^k) % 2 = 1 := by
  rw [bne_iff_ne, ne_eq, i32_eq_iff]
  have e1 : IScalar.bv (t &&& c) = IScalar.bv t &&& IScalar.bv c := rfl
  have e2 : (IScalar.bv (0#i32 : I32)).toNat = 0 := rfl
  rw [e1, e2, BitVec.toNat_and, i32_nonneg_toNat t ht, hcn, Nat.and_two_pow]
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : (t.val.toNat / 2^k) % 2 = 1 <;> simp [h]


theorem pos_step (t : I32) (ht0 : 0 ≤ t.val) (ht1 : t.val ≤ 443636) (k : Nat) (hk : k + 1 < 19) (c : I32)
    (hc : (IScalar.bv c).toNat = 2^(k+1)) (K r : U128) (hK : K.val = KpL[k+1]'(by rw [KpL_len]; omega))
    (hr : r.val = Mc (2^96) KpL (2^96) k t.val.toNat) :
    (if ((t &&& c) != 0#i32) = true then math.tick_math.mul_shift_96 r K else ok r) ⦃ z =>
      z.val = Mc (2^96) KpL (2^96) (k+1) t.val.toNat ⦄ := by
  have hM := Mc_succ (2^96) KpL (2^96) k t.val.toNat (by rw [KpL_len]; omega)
  have hbt := bit_test t c (k+1) ht0 hc
  by_cases hb : (t.val.toNat / 2 ^ (k + 1)) % 2 = 1
  · have hb' : ((t &&& c) != 0#i32) = true := hbt.mpr hb
    rw [if_pos hb']
    rw [if_pos hb] at hM
    have hle := Mc_le_full (2^96) (by positivity) KpL KpL_ge (2^96) (k+1) t.val.toNat
    have hlt := posFull_lt t.val.toNat (by omega)
    unfold posFull at hlt
    have hbound : r.val * K.val < 2^224 := by
      rw [hr, hK]
      have : Mc (2^96) KpL (2^96) k t.val.toNat * KpL[k+1] / 2^96 < 2^128 := by omega
      rw [Nat.div_lt_iff_lt_mul (by positivity)] at this
      exact lt_of_lt_of_eq this (by norm_num)
    apply WP.spec_mono (ms96_spec r K hbound)
    intro z hz
    rw [hz, hM, hr, hK]
  · have hb' : ¬ (((t &&& c) != 0#i32) = true) := fun h => hb (hbt.mp h)
    rw [if_neg hb']
    rw [if_neg hb] at hM
    simp only [WP.spec_ok]; rw [hM]; exact hr

theorem pos_step0 (t : I32) (ht0 : 0 ≤ t.val) :
    (if ((t &&& 1#i32) != 0#i32) = true then ok 79232123823359799118286999567#u128 else ok 79228162514264337593543950336#u128) ⦃ z =>
      z.val = Mc (2^96) KpL (2^96) 0 t.val.toNat ⦄ := by
  have hbt := bit_test t 1#i32 0 ht0 (by decide)
  rw [show KpL = 79232123823359799118286999567 :: KpL.tail from rfl, Mc_zero]
  by_cases hb : t.val.toNat % 2 = 1
  · rw [if_pos (hbt.mpr (by simpa using hb)), if_pos hb]; simp
  · rw [if_neg (fun h => hb (by simpa using hbt.mp h)), if_neg hb]; simp

theorem pos_spec (t : I32) (ht0 : 0 ≤ t.val) (ht1 : t.val ≤ 443636) :
    math.tick_math.get_sqrt_price_positive_tick t ⦃ p => p.val = posFull t.val.toNat / 2^32 ⦄ := by
  unfold math.tick_math.get_sqrt_price_positive_tick
  simp only [lift, bind_ok]
  step with pos_step0 t ht0 as ⟨r0, h0⟩
  step with pos_step t ht0 ht1 0 (by decide) 2#i32 (by decide) 79236085330515764027303304731#u128 r0 (by decide) h0 as ⟨r1, h1⟩
  step with pos_step t ht0 ht1 1 (by decide) 4#i32 (by decide) 79244008939048815603706035061#u128 r1 (by decide) h1 as ⟨r2, h2⟩
  step with pos_step t ht0 ht1 2 (by decide) 8#i32 (by decide) 79259858533276714757314932305#u128 r2 (by decide) h2 as ⟨r3, h3⟩
  step with pos_step t ht0 ht1 3 (by decide) 16#i32 (by decide) 79291567232598584799939703904#u128 r3 (by decide) h3 as ⟨r4, h4⟩
  step with pos_step t ht0 ht1 4 (by decide) 32#i32 (by decide) 79355022692464371645785046466#u128 r4 (by decide) h4 as ⟨r5, h5⟩
  step with pos_step t ht0 ht1 5 (by decide) 64#i32 (by decide) 79482085999252804386437311141#u128 r5 (by decide) h5 as ⟨r6, h6⟩
  step with pos_step t ht0 ht1 6 (by decide) 128#i32 (by decide) 79736823300114093921829183326#u128 r6 (by decide) h6 as ⟨r7, h7⟩
  step with pos_step t ht0 ht1 7 (by decide) 256#i32 (by decide) 80248749790819932309965073892#u128 r7 (by decide) h7 as ⟨r8, h8⟩
  step with pos_step t ht0 ht1 8 (by decide) 512#i32 (by decide) 81282483887344747381513967011#u128 r8 (by decide) h8 as ⟨r9, h9⟩
  step with pos_step t ht0 ht1 9 (by decide) 1024#i32 (by decide) 83390072131320151908154831281#u128 r9 (by decide) h9 as ⟨r10, h10⟩
  step with pos_step t ht0 ht1 10 (by decide) 2048#i32 (by decide) 87770609709833776024991924138#u128 r10 (by decide) h10 as ⟨r11, h11⟩
  step with pos_step t ht0 ht1 11 (by decide) 4096#i32 (by decide) 97234110755111693312479820773#u128 r11 (by decide) h11 as ⟨r12, h12⟩
  step with pos_step t ht0 ht1 12 (by decide) 8192#i32 (by decide) 119332217159966728226237229890#u128 r12 (by decide) h12 as ⟨r13, h13⟩
  step with pos_step t ht0 ht1 13 (by decide) 16384#i32 (by decide) 179736315981702064433883588727#u128 r13 (by decide) h13 as ⟨r14, h14⟩
  step with pos_step t ht0 ht1 14 (by decide) 32768#i32 (by decide) 407748233172238350107850275304#u128 r14 (by decide) h14 as ⟨r15, h15⟩
  step with pos_step t ht0 ht1 15 (by decide) 65536#i32 (by decide) 2098478828474011932436660412517#u128 r15 (by decide) h15 as ⟨r16, h16⟩
  step with pos_step t ht0 ht1 16 (by decide) 131072#i32 (by decide) 55581415166113811149459800483533#u128 r16 (by decide) h16 as ⟨r17, h17⟩
  step with pos_step t ht0 ht1 17 (by decide) 262144#i32 (by decide) 38992368544603139932233054999993551#u128 r17 (by decide) h17 as ⟨r18, h18⟩
  step*
  rw [p_post, h18, Nat.shiftRight_eq_div_pow]
  rw [show (17 + 1 : Nat) = KpL.length - 1 from rfl, Mc_full]
  rfl

theorem KnL_len : KnL.length = 19 := rfl
theorem KnL_lt : ∀ K ∈ KnL, K < 2^64 := by decide

theorem neg_step (a : I32) (ha0 : 0 ≤ a.val) (k : Nat) (hk : k + 1 < 19) (c : I32)
    (hc : (IScalar.bv c).toNat = 2^(k+1)) (K r : U128) (hK : K.val = KnL[k+1]'(by rw [KnL_len]; omega))
    (hr : r.val = Mc (2^64) KnL (2^64) k a.val.toNat) :
    (if ((a &&& c) != 0#i32) = true then (do let i ← r * K; i >>> 64#i32) else ok r) ⦃ z =>
      z.val = Mc (2^64) KnL (2^64) (k+1) a.val.toNat ⦄ := by
  have hM := Mc_succ (2^64) KnL (2^64) k a.val.toNat (by rw [KnL_len]; omega)
  have hbt := bit_test a c (k+1) ha0 hc
  by_cases hb : (a.val.toNat / 2 ^ (k + 1)) % 2 = 1
  · have hb' : ((a &&& c) != 0#i32) = true := hbt.mpr hb
    rw [if_pos hb']
    rw [if_pos hb] at hM
    have hle := Mc_le_x0 (2^64) (by positivity) KnL KnL_le (2^64) k a.val.toNat
    have hKlt : K.val < 2^64 := by rw [hK]; exact KnL_lt _ (List.getElem_mem _)
    have hbound : r.val * K.val ≤ U128.max := by
      rw [U128.max_eq]
      have : r.val * K.val ≤ 2^64 * (2^64 - 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    step*
  · have hb' : ¬ (((a &&& c) != 0#i32) = true) := fun h => hb (hbt.mp h)
    rw [if_neg hb']
    rw [if_neg hb] at hM
    simp only [WP.spec_ok]; rw [hM]; exact hr

theorem neg_step0 (a : I32) (ha0 : 0 ≤ a.val) :
    (if ((a &&& 1#i32) != 0#i32) = true then ok 18445821805675392311#u128 else ok 18446744073709551616#u128) ⦃ z =>
      z.val = Mc (2^64) KnL (2^64) 0 a.val.toNat ⦄ := by
  have hbt := bit_test a 1#i32 0 ha0 (by decide)
  rw [show KnL = 18445821805675392311 :: KnL.tail from rfl, Mc_zero]
  by_cases hb : a.val.toNat % 2 = 1
  · rw [if_pos (hbt.mpr (by simpa using hb)), if_pos hb]; simp
  · rw [if_neg (fun h => hb (by simpa using hbt.mp h)), if_neg hb]; simp

theorem toInt_mk32 (m : Nat) (h : ((m:Int) % 2^32).toNat < 2^32) (hm : m < 2^31) :
    (BitVec.ofFin ⟨((m:Int) % 2^32).toNat, h⟩ : BitVec 32).toInt = m := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofFin]
  split <;> omega

theorem abs_spec (t : I32) (ht : -443636 ≤ t.val) : core.num.I32.abs t ⦃ a => a.val = (t.val.natAbs : Int) ⦄ := by
  unfold core.num.I32.abs
  show Result.ofOption (IScalar.tryMkOpt .I32 ((t.val.natAbs : Nat) : Int)) Error.integerOverflow ⦃ a => a.val = (t.val.natAbs : Int) ⦄
  have hb : t.val < 2^31 := by scalar_tac
  have hcb : IScalar.check_bounds .I32 ((t.val.natAbs : Nat) : Int) := by
    simp only [IScalar.check_bounds, IScalarTy.numBits, decide_eq_true_eq, Bool.and_eq_true]
    omega
  unfold IScalar.tryMkOpt
  rw [dif_pos hcb]
  simp only [Result.ofOption, WP.spec_ok]
  simp only [IScalar.ofIntCore, IScalar.val, IScalarTy.numBits, BitVec.toInt_ofInt]
  have hm : t.bv.toInt.natAbs < 2^31 := by
    have h1 : t.val = t.bv.toInt := rfl
    omega
  exact toInt_mk32 _ _ hm

theorem neg_spec (t : I32) (ht0 : t.val < 0) (ht1 : -443636 ≤ t.val) :
    math.tick_math.get_sqrt_price_negative_tick t ⦃ p => p.val = negFull t.val.natAbs ⦄ := by
  unfold math.tick_math.get_sqrt_price_negative_tick
  simp only [lift, bind_ok]
  step with abs_spec t ht1 as ⟨a, ha⟩
  have ha0 : 0 ≤ a.val := by rw [ha]; omega
  have han : a.val.toNat = t.val.natAbs := by rw [ha]; exact Int.toNat_natCast _
  step with neg_step0 a ha0 as ⟨r0, h0⟩
  step with neg_step a ha0 0 (by decide) 2#i32 (by decide) 18444899583751176498#u128 r0 (by decide) h0 as ⟨r1, h1⟩
  step with neg_step a ha0 1 (by decide) 4#i32 (by decide) 18443055278223354162#u128 r1 (by decide) h1 as ⟨r2, h2⟩
  step with neg_step a ha0 2 (by decide) 8#i32 (by decide) 18439367220385604838#u128 r2 (by decide) h2 as ⟨r3, h3⟩
  step with neg_step a ha0 3 (by decide) 16#i32 (by decide) 18431993317065449817#u128 r3 (by decide) h3 as ⟨r4, h4⟩
  step with neg_step a ha0 4 (by decide) 32#i32 (by decide) 18417254355718160513#u128 r4 (by decide) h4 as ⟨r5, h5⟩
  step with neg_step a ha0 5 (by decide) 64#i32 (by decide) 18387811781193591352#u128 r5 (by decide) h5 as ⟨r6, h6⟩
  step with neg_step a ha0 6 (by decide) 128#i32 (by decide) 18329067761203520168#u128 r6 (by decide) h6 as ⟨r7, h7⟩
  step with neg_step a ha0 7 (by decide) 256#i32 (by decide) 18212142134806087854#u128 r7 (by decide) h7 as ⟨r8, h8⟩
  step with neg_step a ha0 8 (by decide) 512#i32 (by decide) 17980523815641551639#u128 r8 (by decide) h8 as ⟨r9, h9⟩
  step with neg_step a ha0 9 (by decide) 1024#i32 (by decide) 17526086738831147013#u128 r9 (by decide) h9 as ⟨r10, h10⟩
  step with neg_step a ha0 10 (by decide) 2048#i32 (by decide) 16651378430235024244#u128 r10 (by decide) h10 as ⟨r11, h11⟩
  step with neg_step a ha0 11 (by decide) 4096#i32 (by decide) 15030750278693429944#u128 r11 (by decide) h11 as ⟨r12, h12⟩
  step with neg_step a ha0 12 (by decide) 8192#i32 (by decide) 12247334978882834399#u128 r12 (by decide) h12 as ⟨r13, h13⟩
  step with neg_step a ha0 13 (by decide) 16384#i32 (by decide) 8131365268884726200#u128 r13 (by decide) h13 as ⟨r14, h14⟩
  step with neg_step a ha0 14 (by decide) 32768#i32 (by decide) 3584323654723342297#u128 r14 (by decide) h14 as ⟨r15, h15⟩
  step with neg_step a ha0 15 (by decide) 65536#i32 (by decide) 696457651847595233#u128 r15 (by decide) h15 as ⟨r16, h16⟩
  step with neg_step a ha0 16 (by decide) 131072#i32 (by decide) 26294789957452057#u128 r16 (by decide) h16 as ⟨r17, h17⟩
  apply WP.spec_mono (neg_step a ha0 17 (by decide) 262144#i32 (by decide) 37481735321082#u128 r17 (by decide) h17)
  intro z hz
  rw [hz, show (17 + 1 : Nat) = KnL.length - 1 from rfl, Mc_full, han]
  rfl

def price (z : Int) : Nat := if 0 ≤ z then posFull z.toNat / 2^32 else negFull z.natAbs

theorem sqrt_spec (t : I32) (h1 : -443636 ≤ t.val) (h2 : t.val ≤ 443636) :
    math.tick_math.sqrt_price_from_tick_index t ⦃ p => p.val = price t.val ⦄ := by
  unfold math.tick_math.sqrt_price_from_tick_index
  split
  · rename_i h
    have h0 : 0 ≤ t.val := by scalar_tac
    apply WP.spec_mono (pos_spec t h0 h2)
    intro z hz; rw [hz, price, if_pos h0]
  · rename_i h
    have h0 : t.val < 0 := by scalar_tac
    apply WP.spec_mono (neg_spec t h0 h1)
    intro z hz; rw [hz, price, if_neg (by omega)]

theorem price_mono (a b : Int) (h1 : -443636 ≤ a) (hab : a < b) (h2 : b ≤ 443636) : price a < price b := by
  unfold price
  by_cases ha : 0 ≤ a
  · rw [if_pos ha, if_pos (by omega)]
    exact mono_of_succ (fun n => posFull n / 2^32) 443636 pos_price_succ a.toNat b.toNat (by omega) (by omega)
  · rw [if_neg ha]
    have hneg1 : negFull a.natAbs ≤ negFull 1 := by
      rcases Nat.eq_or_lt_of_le (show 1 ≤ a.natAbs by omega) with h | h
      · rw [← h]
      · exact le_of_lt (anti_of_succ negFull 443636 neg_succ 1 a.natAbs h (by omega))
    by_cases hb : 0 ≤ b
    · rw [if_pos hb]
      have := pos_le 0 b.toNat (by omega) (by omega)
      rw [posFull_zero] at this
      have h3 : 2^96 / 2^32 ≤ posFull b.toNat / 2^32 := Nat.div_le_div_right this
      have := negFull_one
      have h4 : (2:Nat)^96 / 2^32 = 2^64 := by norm_num
      omega
    · rw [if_neg hb]
      exact anti_of_succ negFull 443636 neg_succ b.natAbs a.natAbs (by omega) (by omega)

end LDProof

open LDProof in
theorem orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index_strictMono
    (t t' : Aeneas.Std.I32) (hlo : -443636 ≤ t.val) (hlt : t.val < t'.val) (hhi : t'.val ≤ 443636) :
    ∃ p p' : Aeneas.Std.U128,
      orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index t = Aeneas.Std.Result.ok p ∧
      orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index t' = Aeneas.Std.Result.ok p' ∧
      p.val < p'.val := by
  obtain ⟨p, hp, hpv⟩ := spec_eq_ok (sqrt_spec t hlo (by omega))
  obtain ⟨p', hp', hpv'⟩ := spec_eq_ok (sqrt_spec t' (by omega) hhi)
  refine ⟨p, p', hp, hp', ?_⟩
  rw [hpv, hpv']
  exact price_mono _ _ hlo hlt hhi
