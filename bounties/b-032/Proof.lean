import OrcaWhirlpoolMath
-- OrcaTick.lean (2026-12-14 b-032 drill): Orca tick_index_from_sqrt_price building blocks. Imports OrcaWhirlpoolMath only.
-- Plain theorems, namespace LDProof, std axioms. main_of reduces the b-032 statement to FA/FB/Fmin/FC. Plan: fast/proofs/b-032/NOTES.md.
open Aeneas Aeneas.Std Result
open orca_whirlpool_math
namespace LDProof

/-- Pure selection: if the true tick T is bracketed lo ≤ T ≤ hi ≤ lo+1, and f(hi) ≤ p ↔ hi ≤ T,
    the correction step returns T. -/
theorem tick_select (p : U128) (lo hi : I32) (T : Int)
    (h1 : lo.val ≤ T) (h2 : T ≤ hi.val) (h3 : hi.val ≤ lo.val + 1)
    (hf : ∀ q : U128, math.tick_math.sqrt_price_from_tick_index hi = ok q → (q.val ≤ p.val ↔ hi.val ≤ T))
    (hok : ∃ q : U128, math.tick_math.sqrt_price_from_tick_index hi = ok q) :
    ∃ t : I32, (if lo = hi then ok lo else do
        let q ← math.tick_math.sqrt_price_from_tick_index hi
        if q <= p then ok hi else ok lo : Result I32) = ok t ∧ t.val = T := by
  by_cases he : lo = hi
  · subst he; refine ⟨lo, by simp, by omega⟩
  · have hne : lo.val ≠ hi.val := fun h => he (IScalar.eq_of_val_eq h)
    obtain ⟨q, hq⟩ := hok
    have := hf q hq
    rw [if_neg he, hq, bind_ok]
    by_cases hqp : q.val ≤ p.val
    · refine ⟨hi, ?_, by omega⟩
      rw [if_pos (by scalar_tac)]
    · refine ⟨lo, ?_, by omega⟩
      rw [if_neg (by scalar_tac)]


/-- Pure model of the 14-step log2 fraction loop (n steps remaining). -/
def lgP : Nat → Nat → Nat → Nat → Nat
  | 0, _, f, _ => f
  | n+1, bit, f, r => lgP n (bit / 2) (f + bit * (r * r / 2^127)) (r * r / 2^(63 + r * r / 2^127))

theorem bitprec : (math.tick_math.BIT_PRECISION).val = 14 := by unfold math.tick_math.BIT_PRECISION; rfl

theorem norm_step (r : Nat) (h1 : 2^63 ≤ r) (h2 : r < 2^64) :
    r * r / 2^127 ≤ 1 ∧ 2^63 ≤ r * r / 2^(63 + r * r / 2^127) ∧ r * r / 2^(63 + r * r / 2^127) < 2^64 := by
  have a1 : 2^126 ≤ r * r := by
    have := Nat.mul_le_mul h1 h1; simpa [← pow_add] using this
  have a2 : r * r < 2^128 := by
    have := Nat.mul_lt_mul'' h2 h2; simpa [← pow_add] using this
  by_cases hb : 2^127 ≤ r * r
  · have e : r * r / 2^127 = 1 := by
      apply le_antisymm
      · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).2 (by omega))
      · exact (Nat.le_div_iff_mul_le (by positivity)).2 (by omega)
    rw [e]; refine ⟨le_refl _, ?_, ?_⟩
    · exact (Nat.le_div_iff_mul_le (by positivity)).2 (by norm_num; omega)
    · exact (Nat.div_lt_iff_lt_mul (by positivity)).2 (by norm_num; omega)
  · have e : r * r / 2^127 = 0 := Nat.div_eq_of_lt (by omega)
    rw [e]; refine ⟨by omega, ?_, ?_⟩
    · exact (Nat.le_div_iff_mul_le (by positivity)).2 (by norm_num; omega)
    · exact (Nat.div_lt_iff_lt_mul (by positivity)).2 (by norm_num; omega)

theorem loop_spec (n : Nat) : ∀ (bit : I128) (prec : U32) (frac : I128) (r : U128),
    prec.val + n = 14 → bit.val = 2^(49+n) → 0 ≤ frac.val → frac.val + 2 * bit.val ≤ 2^64 →
    2^63 ≤ r.val → r.val < 2^64 →
    math.tick_math.tick_index_from_sqrt_price_loop bit prec frac r ⦃ v =>
      v.val = (lgP n bit.val.toNat frac.val.toNat r.val : Int) ⦄ := by
  induction n with
  | zero =>
    intro bit prec frac r hp hb hf0 hf hr1 hr2
    rw [math.tick_math.tick_index_from_sqrt_price_loop, loop]
    simp only [math.tick_math.tick_index_from_sqrt_price_loop.body]
    have hbp := bitprec
    have h1 : ¬ (prec < math.tick_math.BIT_PRECISION) := by scalar_tac
    have h2 : bit > 0#i128 := by scalar_tac
    rw [if_pos h2, if_neg h1]
    simp only [bind_ok, WP.spec_ok, lgP]
    omega
  | succ n ih =>
    intro bit prec frac r hp hb hf0 hf hr1 hr2
    rw [math.tick_math.tick_index_from_sqrt_price_loop, loop]
    simp only [math.tick_math.tick_index_from_sqrt_price_loop.body]
    have hbp := bitprec
    have h1 : prec < math.tick_math.BIT_PRECISION := by scalar_tac
    have hpos : (0:Int) < 2^(49+(n+1)) := by positivity
    have h2 : bit > 0#i128 := by scalar_tac
    rw [if_pos h2, if_pos h1]
    obtain ⟨n1, n2, n3⟩ := norm_step r.val hr1 hr2
    progress as ⟨r1, hr1v⟩
    progress as ⟨b, hbv⟩
    progress as ⟨i, hiv⟩
    progress as ⟨r2, hr2v⟩
    have hb1 : b.val ≤ 1 := by
      rw [hbv, Nat.shiftRight_eq_div_pow, hr1v]; exact n1
    progress with UScalar.hcast_inBounds_spec as ⟨i1, hi1v⟩
    have hi01 : i1.val = 0 ∨ i1.val = 1 := by omega
    have hm1 : bit.val * i1.val ≤ bit.val := by rcases hi01 with h | h <;> rw [h] <;> omega
    have hm0 : 0 ≤ bit.val * i1.val := by rcases hi01 with h | h <;> rw [h] <;> omega
    progress as ⟨i2, hi2v⟩
    progress as ⟨f1, hf1v⟩
    progress as ⟨bit1, hbit1⟩
    progress as ⟨p1, hp1⟩
    have hB : bit.val = 2 * (2:Int)^(49+n) := by rw [hb, show 49+(n+1) = (49+n)+1 by omega, pow_succ]; ring
    have hBpos : (0:Int) < 2^(49+n) := by positivity
    have hbit1' : bit1.val = 2^(49+n) := by
      rw [hbit1, hB, Int.shiftRight_eq_div_pow]; simp
    have hbv' : b.val = r.val * r.val / 2^127 := by rw [hbv, Nat.shiftRight_eq_div_pow, hr1v]
    have hr2' : r2.val = r.val * r.val / 2^(63 + r.val * r.val / 2^127) := by
      rw [hr2v, Nat.shiftRight_eq_div_pow, hiv, hbv', hr1v]
    have hf1' : f1.val = frac.val + bit.val * (b.val : Int) := by rw [hf1v, hi2v, hi1v]
    have key := ih bit1 p1 f1 r2 (by omega) hbit1' (by rcases hi01 with h | h <;> omega)
      (by rcases hi01 with h | h <;> omega) (by rw [hr2']; exact n2) (by rw [hr2']; exact n3)
    rw [math.tick_math.tick_index_from_sqrt_price_loop] at key
    have e : lgP n bit1.val.toNat f1.val.toNat r2.val = lgP (n+1) bit.val.toNat frac.val.toNat r.val := by
      rw [lgP, hr2', ← hbv']
      congr 1
      · omega
      · rcases hi01 with h | h
        · have : b.val = 0 := by omega
          rw [hf1', this]; simp
        · have : b.val = 1 := by omega
          rw [hf1', this]; simp; omega
    rw [← e]; exact key

theorem lgP_lt (n : Nat) : ∀ f r, 2^63 ≤ r → r < 2^64 → f ≤ lgP n (2^(49+n)) f r ∧ lgP n (2^(49+n)) f r < f + 2^(50+n) := by
  induction n with
  | zero => intro f r _ _; simp [lgP]
  | succ n ih =>
    intro f r h1 h2
    obtain ⟨n1, n2, n3⟩ := norm_step r h1 h2
    have e : 2^(49+(n+1)) / 2 = 2^(49+n) := by
      rw [show 49+(n+1) = (49+n)+1 by omega, pow_succ]; simp
    rw [lgP, e]
    have := ih (f + 2^(49+(n+1)) * (r * r / 2^127)) _ n2 n3
    have e2 : (2:Nat)^(50+n) = 2^(49+(n+1)) := by rw [show 50+n = 49+(n+1) by omega]
    have e3 : (2:Nat)^(50+(n+1)) = 2 * 2^(49+(n+1)) := by
      rw [show 50+(n+1) = (49+(n+1))+1 by omega, pow_succ]; ring
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp n1 with h | h <;> rw [h] at this ⊢ <;> simp at this ⊢ <;> omega

def normP (p : Nat) : Nat :=
  if 64 ≤ Nat.log 2 p then p / 2^(Nat.log 2 p - 63) else p * 2^(63 - Nat.log 2 p)

theorem normP_bounds (p : Nat) (hp : p ≠ 0) : 2^63 ≤ normP p ∧ normP p < 2^64 := by
  have a1 := Nat.pow_log_le_self 2 hp
  have a2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p
  unfold normP
  split
  · rename_i h
    constructor
    · rw [Nat.le_div_iff_mul_le (by positivity), ← pow_add]
      exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) a1
    · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      exact lt_of_lt_of_le a2 (Nat.pow_le_pow_right (by norm_num) (by omega))
  · rename_i h
    constructor
    · calc 2^63 = 2^(Nat.log 2 p) * 2^(63 - Nat.log 2 p) := by rw [← pow_add]; congr 1; omega
        _ ≤ p * 2^(63 - Nat.log 2 p) := Nat.mul_le_mul_right _ a1
    · calc p * 2^(63 - Nat.log 2 p) < 2^(Nat.log 2 p).succ * 2^(63 - Nat.log 2 p) :=
            Nat.mul_lt_mul_of_pos_right a2 (by positivity)
        _ = 2^64 := by rw [← pow_add]; congr 1; omega


theorem lz_val (p : U128) (hp : p.val ≠ 0) :
    (core.num.U128.leading_zeros p).val = 127 - Nat.log 2 p.val := by
  have hl : Nat.log 2 p.val < 128 := by
    have h := p.hBounds
    have : p.val < 2^128 := by scalar_tac
    exact Nat.log_lt_of_lt_pow (by omega) this
  have hbv : p.bv ≠ 0 := by
    intro h; apply hp; simp [UScalar.val, h]
  simp only [core.num.U128.leading_zeros, BitVec.leadingZeros, if_neg hbv]
  simp only [UScalar.val, BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat] at hl ⊢
  have : (128 - Nat.log 2 p.bv.toNat - 1) < 2 ^ UScalarTy.U32.numBits := by
    have h32 : (2:Nat) ^ UScalarTy.U32.numBits = 2^32 := rfl
    rw [h32]; omega
  rw [Nat.mod_eq_of_lt this]
  generalize Nat.log 2 p.bv.toNat = x
  omega

def XP (p : Nat) : Int :=
  ((Nat.log 2 p : Int) - 64) * 2^32 + ((lgP 14 (2^63) 0 (normP p) : Int) / 2^32)
def LOP (p : Nat) : Int := (XP p * 59543866431248 - 184467440737095516) / 2^64
def HIP (p : Nat) : Int := (XP p * 59543866431248 + 15793534762490258745) / 2^64

theorem tf_spec (x : I128) (h1 : -2^31 ≤ x.val) (h2 : x.val < 2^31) :
    I32.Insts.CoreConvertTryFromI128TryFromIntError.try_from x ⦃ r => ∃ y : I32, r = .Ok y ∧ y.val = x.val ⦄ := by
  unfold I32.Insts.CoreConvertTryFromI128TryFromIntError.try_from
  have := IScalar.tryMkOpt_eq .I32 x.val
  cases hm : IScalar.tryMkOpt .I32 x.val with
  | none =>
    rw [hm] at this
    simp [IScalar.inBounds, IScalarTy.numBits] at this; omega
  | some y =>
    rw [hm] at this
    simp only [WP.spec_ok]
    exact ⟨y, rfl, this.1⟩
theorem unwrap_ok {T E : Type} (D : core.fmt.Debug E) (y : T) :
    core.result.Result.unwrap D (.Ok y : core.result.Result T E) = ok y := rfl

theorem tick_pre (p : U128) (hp : p.val ≠ 0) (Q : I32 → Prop)
    (hQ : ∀ lo hi : I32, lo.val = LOP p.val → hi.val = HIP p.val →
      (if lo = hi then ok lo else do
        let q ← math.tick_math.sqrt_price_from_tick_index hi
        if q <= p then ok hi else ok lo : Result I32) ⦃ Q ⦄) :
    math.tick_math.tick_index_from_sqrt_price p ⦃ Q ⦄ := by
  have hlz := lz_val p hp
  have hl : Nat.log 2 p.val < 128 := by
    have : p.val < 2^128 := by scalar_tac
    exact Nat.log_lt_of_lt_pow (by omega) this
  obtain ⟨nb1, nb2⟩ := normP_bounds p.val hp
  unfold math.tick_math.tick_index_from_sqrt_price
  simp only [lift, bind_ok]
  progress as ⟨i1, hi1⟩
  progress as ⟨msb, hmsb⟩
  have hmv : msb.val = Nat.log 2 p.val := by omega
  have hr : (if msb ≥ 64#u32 then do
            let i4 ← msb - 63#u32
            Shared0U128.Insts.CoreOpsBitShrU32U128.shr p i4
          else do
            let i4 ← 63#u32 - msb
            Shared0U128.Insts.CoreOpsBitShlU32U128.shl p i4) ⦃ r => r.val = normP p.val ⦄ := by
    clear hQ
    split
    next hge =>
      progress as ⟨i4, hi4⟩
      unfold Shared0U128.Insts.CoreOpsBitShrU32U128.shr
      progress as ⟨z, hz⟩
      have h64 : 64 ≤ Nat.log 2 p.val := by
        have e1 : (64#u32).val ≤ msb.val := hge
        have e2 : (64#u32).val = 64 := rfl
        omega
      rw [hz, Nat.shiftRight_eq_div_pow, hi4, hmv]; unfold normP; rw [if_pos h64]
    next hge =>
      progress as ⟨i4, hi4⟩
      unfold Shared0U128.Insts.CoreOpsBitShlU32U128.shl
      progress as ⟨z, hz⟩
      have h64 : ¬ 64 ≤ Nat.log 2 p.val := by
        have e1 : ¬ (64#u32).val ≤ msb.val := hge
        have e2 : (64#u32).val = 64 := rfl
        omega
      have hs : U128.size = 2^128 := by simp [U128.size_def, U128.numBits]
      have nb2' := nb2
      unfold normP at nb2'; rw [if_neg h64] at nb2'
      rw [hz, Nat.shiftLeft_eq, hi4, hmv, hs]; unfold normP; rw [if_neg h64]
      exact Nat.mod_eq_of_lt (by omega)
  have hc : (UScalar.hcast IScalarTy.I128 msb).val = (msb.val : Int) := by
    rw [UScalar.hcast_val_eq]
    have hm : msb.val < 128 := by omega
    simp only [IScalarTy.numBits, Int.bmod]
    split <;> omega
  progress as ⟨i3, hi3⟩
  progress as ⟨li, hli⟩
  progress with hr as ⟨r, hrv⟩
  progress with loop_spec 14 as ⟨fr, hfr⟩
  have hLB := (lgP_lt 14 0 r.val (by omega) (by omega)).2
  have hfr' : (fr.val) < 2^64 := by rw [hfr]; simp at hLB ⊢; omega
  have hfr0 : 0 ≤ fr.val := by rw [hfr]; omega
  have c1 : math.tick_math.LOG_B_2_X32 = 59543866431248#i128 := by unfold math.tick_math.LOG_B_2_X32; rfl
  have c2 : math.tick_math.LOG_B_P_ERR_MARGIN_LOWER_X64 = 184467440737095516#i128 := by
    unfold math.tick_math.LOG_B_P_ERR_MARGIN_LOWER_X64; rfl
  have c3 : math.tick_math.LOG_B_P_ERR_MARGIN_UPPER_X64 = 15793534762490258745#i128 := by
    unfold math.tick_math.LOG_B_P_ERR_MARGIN_UPPER_X64; rfl
  rw [c1, c2, c3]
  progress as ⟨f32, hf32⟩
  have hf32' : f32.val = fr.val / 2^32 := by rw [hf32, Int.shiftRight_eq_div_pow]; norm_num
  have hi3' : i3.val = (Nat.log 2 p.val : Int) - 64 := by omega
  have hli' : li.val = ((Nat.log 2 p.val : Int) - 64) * 2^32 := by
    have hs : I128.size = 2^128 := by simp [I128.size_def, I128.numBits]
    rw [hli, Int.shiftLeft_eq, hs, hi3']
    simp only [Int.bmod]; split <;> omega
  have hX : li.val + f32.val = XP p.val := by
    rw [hli', hf32', hfr, hrv]; unfold XP; norm_num
  have hXb : -2^40 ≤ li.val + f32.val ∧ li.val + f32.val ≤ 2^40 := by
    rw [hf32', hli']; omega
  progress as ⟨x32, hx32⟩
  progress as ⟨lb, hlb⟩
  progress as ⟨i4, hi4⟩
  progress as ⟨i5, hi5⟩
  have hi5' : i5.val = (lb.val - 184467440737095516) / 18446744073709551616 := by
    rw [hi5, Int.shiftRight_eq_div_pow, hi4]; norm_num
  progress with tf_spec as ⟨r1, y1, hy1, hy1v⟩
  subst hy1
  rw [unwrap_ok, bind_ok]
  progress as ⟨i6, hi6⟩
  progress as ⟨i7, hi7⟩
  have hi7' : i7.val = (lb.val + 15793534762490258745) / 18446744073709551616 := by
    rw [hi7, Int.shiftRight_eq_div_pow, hi6]; norm_num
  progress with tf_spec as ⟨r2, y2, hy2, hy2v⟩
  subst hy2
  rw [unwrap_ok, bind_ok]
  apply hQ
  · rw [hy1v, hi5', hlb, hx32, hX]; unfold LOP; norm_num
  · rw [hy2v, hi7', hlb, hx32, hX]; unfold HIP; norm_num
theorem spec_ex {α} (x : Result α) (p : α → Prop) (h : x ⦃ v => p v ⦄) : ∃ v, x = ok v ∧ p v := by
  revert h
  refine Result.cases (motive := fun x => x ⦃ v => p v ⦄ → ∃ v, x = ok v ∧ p v) x ?_ ?_ ?_
  · intro r h; exact ⟨r, rfl, (WP.spec_ok r).1 h⟩
  · intro i k h; exact ((WP.spec_vis i k).1 h).elim
  · intro h; exact (WP.spec_div.1 h).elim

theorem lohi (p : Nat) : LOP p ≤ HIP p ∧ HIP p ≤ LOP p + 1 := by
  unfold LOP HIP; omega

/-- Reduction of the bounty statement to three facts about a pure model F of sqrt_price_from_tick_index
    (FA: refinement/no-error, FB: strict monotonicity, FC: the log bracket). -/
theorem main_of (F : Int → Nat)
    (FA : ∀ t : I32, -443636 ≤ t.val → t.val ≤ 443636 →
      ∃ q : U128, math.tick_math.sqrt_price_from_tick_index t = ok q ∧ q.val = F t.val)
    (FB : ∀ a b : Int, -443636 ≤ a → a < b → b ≤ 443636 → F a < F b)
    (Fmin : F (-443636) = 4295048016)
    (FC : ∀ (p : Nat) (T : Int), 4295048016 ≤ p → p ≤ 79226673515401279992447579055 →
      -443636 ≤ T → T ≤ 443636 → F T ≤ p → (T < 443636 → p < F (T+1)) →
      LOP p ≤ T ∧ T ≤ HIP p ∧ HIP p ≤ 443636)
    (p : U128) (hlo : 4295048016 ≤ p.val) (hhi : p.val ≤ 79226673515401279992447579055) :
    ∃ t : I32,
      math.tick_math.tick_index_from_sqrt_price p = ok t ∧
      -443636 ≤ t.val ∧ t.val ≤ 443636 ∧
      (∃ q : U128, math.tick_math.sqrt_price_from_tick_index t = ok q ∧ q.val ≤ p.val) ∧
      ∀ (t' : I32) (q' : U128), t.val < t'.val → t'.val ≤ 443636 →
        math.tick_math.sqrt_price_from_tick_index t' = ok q' → p.val < q'.val := by
  -- the true tick T
  have hex : ∃ k : Nat, k = 887272 ∨ p.val < F (-443636 + (k:Int) + 1) := ⟨887272, Or.inl rfl⟩
  classical
  let k := Nat.find hex
  have hk : k = 887272 ∨ p.val < F (-443636 + (k:Int) + 1) := Nat.find_spec hex
  have hkle : k ≤ 887272 := Nat.find_min' hex (Or.inl rfl)
  have hkmin : ∀ j < k, ¬ (j = 887272 ∨ p.val < F (-443636 + (j:Int) + 1)) := fun j hj => Nat.find_min hex hj
  set T : Int := -443636 + (k:Int) with hT
  have hT1 : -443636 ≤ T := by omega
  have hT2 : T ≤ 443636 := by omega
  have hFT : F T ≤ p.val := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [hT, h0]; simp [Fmin]; exact hlo
    · have := hkmin (k-1) (by omega)
      push_neg at this
      have e : -443636 + ((k-1 : Nat) : Int) + 1 = T := by rw [hT]; omega
      rw [e] at this; exact this.2
  have hFT1 : T < 443636 → p.val < F (T+1) := by
    intro h; rcases hk with h' | h'
    · omega
    · exact h'
  obtain ⟨c1, c2, c3⟩ := FC p.val T (by omega) hhi hT1 hT2 hFT hFT1
  obtain ⟨c4, c5⟩ := lohi p.val
  have hpre := tick_pre p (by omega) (fun t => t.val = T) (by
    intro lo hi hlo' hhi'
    have hok : ∃ q : U128, math.tick_math.sqrt_price_from_tick_index hi = ok q ∧ q.val = F hi.val :=
      FA hi (by omega) (by omega)
    obtain ⟨t, ht, htv⟩ := tick_select p lo hi T (by omega) (by omega) (by omega)
      (by
        intro q hq
        obtain ⟨q2, hq2, hq2v⟩ := hok
        rw [hq] at hq2
        have hqq : q = q2 := by simpa using hq2
        subst hqq
        constructor
        · intro hle
          by_contra hcon
          have hTlt : T < 443636 := by omega
          have : F (T+1) ≤ F hi.val := by
            rcases (show T + 1 = hi.val ∨ T + 1 < hi.val by omega) with e | e
            · rw [e]
            · exact le_of_lt (FB _ _ (by omega) e (by omega))
          have := hFT1 hTlt
          omega
        · intro hle
          rcases (show hi.val = T ∨ hi.val < T by omega) with e | e
          · rw [hq2v, e]; exact hFT
          · have := FB _ _ (by omega) e (by omega); omega)
      (by obtain ⟨q2, hq2, _⟩ := hok; exact ⟨q2, hq2⟩)
    rw [ht]; simp only [WP.spec_ok]; exact htv)
  obtain ⟨t, ht, htv⟩ := spec_ex _ _ hpre
  refine ⟨t, ht, by omega, by omega, ?_, ?_⟩
  · obtain ⟨q, hq, hqv⟩ := FA t (by omega) (by omega)
    exact ⟨q, hq, by rw [hqv, htv]; exact hFT⟩
  · intro t' q' hlt hle hq'
    obtain ⟨q2, hq2, hq2v⟩ := FA t' (by omega) hle
    rw [hq'] at hq2
    have hqq : q' = q2 := by simpa using hq2
    subst hqq
    have hTlt : T < 443636 := by omega
    have := hFT1 hTlt
    rcases (show T + 1 = t'.val ∨ T + 1 < t'.val by omega) with e | e
    · rw [hq2v, ← e]; exact this
    · have := FB _ _ (by omega) e hle; omega

-- ===== negative-tick refinement (T7/T8/T9) =====

theorem neg_step (ratio c : U128) (m : I32) (hr : ratio.val ≤ 2^64) (hc : c.val < 2^64) :
    (if m != 0#i32 then do
        let x ← ratio * c
        x >>> 64#i32
      else ok ratio : Result U128) ⦃ r =>
      r.val = (if m.val ≠ 0 then ratio.val * c.val / 2^64 else ratio.val) ∧ r.val ≤ 2^64 ⦄ := by
  by_cases hm : m.val = 0
  · have : m = 0#i32 := IScalar.eq_of_val_eq (by simp [hm])
    subst this
    simp
    exact hr
  · have hne : (m != 0#i32) = true := by
      simp only [bne_iff_ne, ne_eq]; intro h; apply hm; rw [h]; rfl
    rw [if_pos hne]
    have hmul : ratio.val * c.val ≤ 2^64 * 2^64 := Nat.mul_le_mul hr (by omega)
    progress as ⟨x, hx⟩
    progress as ⟨y, hy⟩
    rw [if_pos hm, hy, Nat.shiftRight_eq_div_pow, hx]
    refine ⟨rfl, ?_⟩
    rw [Nat.div_le_iff_le_mul_add_pred (by positivity)]
    calc ratio.val * c.val ≤ ratio.val * 2^64 := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 2^64 * 2^64 := Nat.mul_le_mul_right _ hr
      _ ≤ _ := by omega


theorem i32_and_nonneg (x y : I32) (hx : 0 ≤ x.val) :
    (x &&& y).val = ((x.val.toNat &&& y.bv.toNat : Nat) : Int) := by
  have hxb : x.bv.toInt = x.val := rfl
  have hlt : x.bv.toNat < 2^31 := by
    have := BitVec.toInt_eq_toNat_cond x.bv
    have h2 := x.bv.isLt
    split at this <;> omega
  have hxv : x.val = (x.bv.toNat : Int) := by
    rw [← hxb, BitVec.toInt_eq_toNat_cond]; simp; omega
  have hand : (x.bv &&& y.bv).toNat < 2^31 := by
    rw [BitVec.toNat_and]; exact lt_of_le_of_lt Nat.and_le_left hlt
  show (x.bv &&& y.bv).toInt = _
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [show 2 * (x.bv &&& y.bv).toNat < 2^32 by omega, if_true]
  rw [BitVec.toNat_and, hxv]; simp

def nstep (a k c r : Nat) : Nat := if a &&& k ≠ 0 then r * c / 2^64 else r
def spNeg (a : Nat) : Nat :=
  (nstep a 262144 37481735321082 (nstep a 131072 26294789957452057 (nstep a 65536 696457651847595233 (nstep a 32768 3584323654723342297 (nstep a 16384 8131365268884726200 (nstep a 8192 12247334978882834399 (nstep a 4096 15030750278693429944 (nstep a 2048 16651378430235024244 (nstep a 1024 17526086738831147013 (nstep a 512 17980523815641551639 (nstep a 256 18212142134806087854 (nstep a 128 18329067761203520168 (nstep a 64 18387811781193591352 (nstep a 32 18417254355718160513 (nstep a 16 18431993317065449817 (nstep a 8 18439367220385604838 (nstep a 4 18443055278223354162 (nstep a 2 18444899583751176498 (if a &&& 1 ≠ 0 then 18445821805675392311 else 18446744073709551616)))))))))))))))))))

theorem abs_spec (x : I32) (h : -2^31 < x.val) :
    core.num.I32.abs x ⦃ y => y.val = (x.val.natAbs : Int) ⦄ := by
  have hb := x.hBounds
  have hv : ((x.val.natAbs : Nat) : Int) < 2^31 := by simp [IScalarTy.numBits] at hb; omega
  have hv0 : 0 ≤ ((x.val.natAbs : Nat) : Int) := by omega
  unfold core.num.I32.abs IScalar.tryMk
  generalize ((x.val.natAbs : Nat) : Int) = v at hv hv0 ⊢
  have := IScalar.tryMkOpt_eq IScalarTy.I32 v
  cases hm : IScalar.tryMkOpt IScalarTy.I32 v with
  | none =>
    rw [hm] at this
    have h32 : IScalarTy.I32.numBits = 32 := rfl
    simp [IScalar.inBounds, h32] at this; omega
  | some y =>
    rw [hm] at this
    simp only [Result.ofOption, WP.spec_ok]
    exact this.1

theorem neg_spec (tick : I32) (h1 : -443636 ≤ tick.val) (h2 : tick.val < 0) :
    math.tick_math.get_sqrt_price_negative_tick tick ⦃ r => r.val = spNeg tick.val.natAbs ⦄ := by
  unfold math.tick_math.get_sqrt_price_negative_tick
  progress with abs_spec as ⟨a, ha⟩
  have ha0 : 0 ≤ a.val := by omega
  have hand : ∀ y : I32, (a &&& y).val = ((a.val.toNat &&& y.bv.toNat : Nat) : Int) := fun y => i32_and_nonneg a y ha0
  have hat : a.val.toNat = tick.val.natAbs := by omega
  progress as ⟨i0, hi0⟩
  have r0 : (if i0 != 0#i32 then ok (18445821805675392311#u128) else ok (18446744073709551616#u128) : Result U128) ⦃ r =>
      r.val = (if tick.val.natAbs &&& 1 ≠ 0 then 18445821805675392311 else 18446744073709551616) ∧ r.val ≤ 2^64 ⦄ := by
    have e : i0.val = ((tick.val.natAbs &&& 1 : Nat) : Int) := by rw [hi0, hand, hat]; rfl
    by_cases hz : tick.val.natAbs &&& 1 = 0
    · have : i0 = 0#i32 := IScalar.eq_of_val_eq (by rw [e, hz]; rfl)
      subst this; simp [hz]
    · have hne : (i0 != 0#i32) = true := by
        have hz' : i0.val ≠ 0 := by rw [e]; exact_mod_cast hz
        simp only [bne_iff_ne, ne_eq]; intro h; apply hz'; rw [h]; rfl
      rw [if_pos hne]; simp only [WP.spec_ok]; exact ⟨by rw [if_pos hz]; rfl, by norm_num⟩
  progress with r0 as ⟨q0, hq0, hb0⟩
  progress as ⟨i1, hi1⟩
  have e1 : i1.val = ((tick.val.natAbs &&& 2 : Nat) : Int) := by rw [hi1, hand, hat]; rfl
  progress with neg_step as ⟨q1, hq1, hb1⟩
  progress as ⟨i2, hi2⟩
  have e2 : i2.val = ((tick.val.natAbs &&& 4 : Nat) : Int) := by rw [hi2, hand, hat]; rfl
  progress with neg_step as ⟨q2, hq2, hb2⟩
  progress as ⟨i3, hi3⟩
  have e3 : i3.val = ((tick.val.natAbs &&& 8 : Nat) : Int) := by rw [hi3, hand, hat]; rfl
  progress with neg_step as ⟨q3, hq3, hb3⟩
  progress as ⟨i4, hi4⟩
  have e4 : i4.val = ((tick.val.natAbs &&& 16 : Nat) : Int) := by rw [hi4, hand, hat]; rfl
  progress with neg_step as ⟨q4, hq4, hb4⟩
  progress as ⟨i5, hi5⟩
  have e5 : i5.val = ((tick.val.natAbs &&& 32 : Nat) : Int) := by rw [hi5, hand, hat]; rfl
  progress with neg_step as ⟨q5, hq5, hb5⟩
  progress as ⟨i6, hi6⟩
  have e6 : i6.val = ((tick.val.natAbs &&& 64 : Nat) : Int) := by rw [hi6, hand, hat]; rfl
  progress with neg_step as ⟨q6, hq6, hb6⟩
  progress as ⟨i7, hi7⟩
  have e7 : i7.val = ((tick.val.natAbs &&& 128 : Nat) : Int) := by rw [hi7, hand, hat]; rfl
  progress with neg_step as ⟨q7, hq7, hb7⟩
  progress as ⟨i8, hi8⟩
  have e8 : i8.val = ((tick.val.natAbs &&& 256 : Nat) : Int) := by rw [hi8, hand, hat]; rfl
  progress with neg_step as ⟨q8, hq8, hb8⟩
  progress as ⟨i9, hi9⟩
  have e9 : i9.val = ((tick.val.natAbs &&& 512 : Nat) : Int) := by rw [hi9, hand, hat]; rfl
  progress with neg_step as ⟨q9, hq9, hb9⟩
  progress as ⟨i10, hi10⟩
  have e10 : i10.val = ((tick.val.natAbs &&& 1024 : Nat) : Int) := by rw [hi10, hand, hat]; rfl
  progress with neg_step as ⟨q10, hq10, hb10⟩
  progress as ⟨i11, hi11⟩
  have e11 : i11.val = ((tick.val.natAbs &&& 2048 : Nat) : Int) := by rw [hi11, hand, hat]; rfl
  progress with neg_step as ⟨q11, hq11, hb11⟩
  progress as ⟨i12, hi12⟩
  have e12 : i12.val = ((tick.val.natAbs &&& 4096 : Nat) : Int) := by rw [hi12, hand, hat]; rfl
  progress with neg_step as ⟨q12, hq12, hb12⟩
  progress as ⟨i13, hi13⟩
  have e13 : i13.val = ((tick.val.natAbs &&& 8192 : Nat) : Int) := by rw [hi13, hand, hat]; rfl
  progress with neg_step as ⟨q13, hq13, hb13⟩
  progress as ⟨i14, hi14⟩
  have e14 : i14.val = ((tick.val.natAbs &&& 16384 : Nat) : Int) := by rw [hi14, hand, hat]; rfl
  progress with neg_step as ⟨q14, hq14, hb14⟩
  progress as ⟨i15, hi15⟩
  have e15 : i15.val = ((tick.val.natAbs &&& 32768 : Nat) : Int) := by rw [hi15, hand, hat]; rfl
  progress with neg_step as ⟨q15, hq15, hb15⟩
  progress as ⟨i16, hi16⟩
  have e16 : i16.val = ((tick.val.natAbs &&& 65536 : Nat) : Int) := by rw [hi16, hand, hat]; rfl
  progress with neg_step as ⟨q16, hq16, hb16⟩
  progress as ⟨i17, hi17⟩
  have e17 : i17.val = ((tick.val.natAbs &&& 131072 : Nat) : Int) := by rw [hi17, hand, hat]; rfl
  progress with neg_step as ⟨q17, hq17, hb17⟩
  progress as ⟨i18, hi18⟩
  have e18 : i18.val = ((tick.val.natAbs &&& 262144 : Nat) : Int) := by rw [hi18, hand, hat]; rfl
  progress with neg_step as ⟨q18, hq18, hb18⟩
  have f1 : q1.val = nstep tick.val.natAbs 2 18444899583751176498 q0.val := by
    rw [hq1, e1]; unfold nstep; simp only [ne_eq, Nat.cast_eq_zero]
  have f2 : q2.val = nstep tick.val.natAbs 4 18443055278223354162 q1.val := by
    rw [hq2, e2]; unfold nstep; simp only [ne_eq, Nat.cast_eq_zero]
  have f3 : q3.val = nstep tick.val.natAbs 8 18439367220385604838 q2.val := by
    rw [hq3, e3]; unfold nstep; simp only [ne_eq, Nat.cast_eq_zero]
  have f4 : q4.val = nstep tick.val.natAbs 16 18431993317065449817 q3.val := by
    rw [hq4, e4]; unfold nstep; simp only [ne_eq, Nat.cast_eq_zero]
  have f5 : q5.val = nstep tick.val.natAbs 32 18417254355718160513 q4.val := by
    rw [hq5, e5]; unfold nstep; simp only [ne_eq, Nat.cast_eq_zero]
  have f6 : q6.val = nstep tick.val.natAbs 64 18387811781193591352 q5.val := by
    rw [hq6, e6]; unfold nstep; simp only [ne_eq, Nat.cast_eq_zero]
  have f7 : q7.val = nstep tick.val.natAbs 128 18329067761203520168 q6.val := by
    rw [hq7, e7]; unfold nstep; simp only [ne_eq, Nat.cast_eq_zero]
  have f8 : q8.val = nstep tick.val.natAbs 256 18212142134806087854 q7.val := by
    rw [hq8, e8]; unfold nstep; simp only [ne_eq, Nat.cast_eq_zero]
  have f9 : q9.val = nstep tick.val.natAbs 512 17980523815641551639 q8.val := by
    rw [hq9, e9]; unfold nstep; simp only [ne_eq, Nat.cast_eq_zero]
  have f10 : q10.val = nstep tick.val.natAbs 1024 17526086738831147013 q9.val := by
    rw [hq10, e10]; unfold nstep; simp only [ne_eq, Nat.cast_eq_zero]
  have f11 : q11.val = nstep tick.val.natAbs 2048 16651378430235024244 q10.val := by
    rw [hq11, e11]; unfold nstep; simp only [ne_eq, Nat.cast_eq_zero]
  have f12 : q12.val = nstep tick.val.natAbs 4096 15030750278693429944 q11.val := by
    rw [hq12, e12]; unfold nstep; simp only [ne_eq, Nat.cast_eq_zero]
  have f13 : q13.val = nstep tick.val.natAbs 8192 12247334978882834399 q12.val := by
    rw [hq13, e13]; unfold nstep; simp only [ne_eq, Nat.cast_eq_zero]
  have f14 : q14.val = nstep tick.val.natAbs 16384 8131365268884726200 q13.val := by
    rw [hq14, e14]; unfold nstep; simp only [ne_eq, Nat.cast_eq_zero]
  have f15 : q15.val = nstep tick.val.natAbs 32768 3584323654723342297 q14.val := by
    rw [hq15, e15]; unfold nstep; simp only [ne_eq, Nat.cast_eq_zero]
  have f16 : q16.val = nstep tick.val.natAbs 65536 696457651847595233 q15.val := by
    rw [hq16, e16]; unfold nstep; simp only [ne_eq, Nat.cast_eq_zero]
  have f17 : q17.val = nstep tick.val.natAbs 131072 26294789957452057 q16.val := by
    rw [hq17, e17]; unfold nstep; simp only [ne_eq, Nat.cast_eq_zero]
  have f18 : q18.val = nstep tick.val.natAbs 262144 37481735321082 q17.val := by
    rw [hq18, e18]; unfold nstep; simp only [ne_eq, Nat.cast_eq_zero]
  rw [f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, hq0]; rfl

theorem spNeg_min : spNeg 443636 = 4295048016 := by decide
end LDProof
-- Depends on lib OrcaTick.lean (append after it; uses i32_and_nonneg, neg_spec, spNeg_min, spec_ex).
-- Positive half of FA (2026-12-14 05:35-05:40 WIB). mul_u256/shift_right/try_into/ms96 block copied from b-033 Proof.lean (LDA/LDB).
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
open Aeneas Aeneas.Std Result
open orca_whirlpool_math
namespace LDProof

/-- positive-tick constants c_k (bit 2^k), default 2^96. -/
def cst (n : Nat) : Nat :=
  match n with
  | 0 => 79232123823359799118286999567
  | 1 => 79236085330515764027303304731
  | 2 => 79244008939048815603706035061
  | 3 => 79259858533276714757314932305
  | 4 => 79291567232598584799939703904
  | 5 => 79355022692464371645785046466
  | 6 => 79482085999252804386437311141
  | 7 => 79736823300114093921829183326
  | 8 => 80248749790819932309965073892
  | 9 => 81282483887344747381513967011
  | 10 => 83390072131320151908154831281
  | 11 => 87770609709833776024991924138
  | 12 => 97234110755111693312479820773
  | 13 => 119332217159966728226237229890
  | 14 => 179736315981702064433883588727
  | 15 => 407748233172238350107850275304
  | 16 => 2098478828474011932436660412517
  | 17 => 55581415166113811149459800483533
  | 18 => 38992368544603139932233054999993551
  | _ => 2^96

theorem cst_ge (n : Nat) : 2^96 ≤ cst n := by
  unfold cst; split <;> norm_num

def pstep (t k c r : Nat) : Nat := if t &&& k ≠ 0 then r * c / 2^96 else r

/-- value of the ratio after processing bits 0..n of t (no overflow). -/
def pch (t : Nat) : Nat → Nat
  | 0 => if t &&& 1 ≠ 0 then cst 0 else 2^96
  | n+1 => pstep t (2^(n+1)) (cst (n+1)) (pch t n)

def spPos (t : Nat) : Nat := pch t 18 / 2^32

theorem pch_succ (t n : Nat) : pch t (n+1) = pstep t (2^(n+1)) (cst (n+1)) (pch t n) := rfl

theorem pch_le_succ (t n : Nat) : pch t n ≤ pch t (n+1) := by
  rw [pch_succ]; unfold pstep
  split
  · rw [Nat.le_div_iff_mul_le (by positivity)]
    exact Nat.mul_le_mul_left _ (cst_ge _)
  · exact le_refl _

theorem pch_mono (t n m : Nat) (h : n ≤ m) : pch t n ≤ pch t m := by
  induction m with
  | zero => have : n = 0 := by omega
            subst this; exact le_refl _
  | succ m ih =>
    rcases Nat.lt_or_ge n (m+1) with h1 | h1
    · exact le_trans (ih (by omega)) (pch_le_succ t m)
    · have : n = m+1 := by omega
      subst this; exact le_refl _

theorem pch_bound (t n : Nat) (hn : n+1 ≤ 18) (hB : pch t 18 < 2^128) (hb : t &&& 2^(n+1) ≠ 0) :
    pch t n * cst (n+1) < 2^224 := by
  have h1 := pch_mono t (n+1) 18 hn
  rw [pch_succ] at h1; unfold pstep at h1
  rw [if_pos hb] at h1
  have h2 : pch t n * cst (n+1) / 2^96 < 2^128 := lt_of_le_of_lt h1 hB
  rw [Nat.div_lt_iff_lt_mul (by positivity)] at h2
  calc _ < 2^128 * 2^96 := h2
    _ = 2^224 := by norm_num

theorem pos_step (ratio c : U128) (m : I32) (h : m.val ≠ 0 → ratio.val * c.val < 2^224) :
    (if m != 0#i32 then math.tick_math.mul_shift_96 ratio c else ok ratio : Result U128) ⦃ r =>
      r.val = (if m.val ≠ 0 then ratio.val * c.val / 2^96 else ratio.val) ⦄ := by
  by_cases hm : m.val = 0
  · have : m = 0#i32 := IScalar.eq_of_val_eq (by simp [hm])
    subst this
    simp
  · have hne : (m != 0#i32) = true := by
      simp only [bne_iff_ne, ne_eq]; intro h; apply hm; rw [h]; rfl
    rw [if_pos hne, if_pos hm]
    exact ms96_spec ratio c (h hm)

theorem pos_spec (tick : I32) (h1 : 0 ≤ tick.val) (hB : pch tick.val.toNat 18 < 2^128) :
    math.tick_math.get_sqrt_price_positive_tick tick ⦃ r => r.val = spPos tick.val.toNat ⦄ := by
  unfold math.tick_math.get_sqrt_price_positive_tick
  have hand : ∀ y : I32, (tick &&& y).val = ((tick.val.toNat &&& y.bv.toNat : Nat) : Int) := fun y => i32_and_nonneg tick y h1
  progress as ⟨i0, hi0⟩
  have r0 : (if i0 != 0#i32 then ok (79232123823359799118286999567#u128) else ok (79228162514264337593543950336#u128) : Result U128) ⦃ r =>
      r.val = pch tick.val.toNat 0 ⦄ := by
    have e : i0.val = ((tick.val.toNat &&& 1 : Nat) : Int) := by rw [hi0, hand]; rfl
    by_cases hz : tick.val.toNat &&& 1 = 0
    · have : i0 = 0#i32 := IScalar.eq_of_val_eq (by rw [e, hz]; rfl)
      subst this; simp [pch, hz]
    · have hne : (i0 != 0#i32) = true := by
        have hz' : i0.val ≠ 0 := by rw [e]; exact_mod_cast hz
        simp only [bne_iff_ne, ne_eq]; intro h; apply hz'; rw [h]; rfl
      rw [if_pos hne]; simp only [WP.spec_ok]; simp only [pch, if_pos hz]; rfl
  progress with r0 as ⟨q0, f0⟩
  progress as ⟨i1, hi1⟩
  have e1 : i1.val = ((tick.val.toNat &&& 2 : Nat) : Int) := by rw [hi1, hand]; rfl
  have b1 : i1.val ≠ 0 → q0.val * (79236085330515764027303304731#u128 : U128).val < 2^224 := by
    intro h; rw [f0]
    exact pch_bound tick.val.toNat 0 (by norm_num) hB (by rw [e1] at h; exact_mod_cast h)
  progress with pos_step _ _ _ b1 as ⟨q1, hq1⟩
  have f1 : q1.val = pch tick.val.toNat 1 := by
    rw [pch_succ, ← f0, hq1, e1]; unfold pstep; simp only [ne_eq, Nat.cast_eq_zero]; rfl
  progress as ⟨i2, hi2⟩
  have e2 : i2.val = ((tick.val.toNat &&& 4 : Nat) : Int) := by rw [hi2, hand]; rfl
  have b2 : i2.val ≠ 0 → q1.val * (79244008939048815603706035061#u128 : U128).val < 2^224 := by
    intro h; rw [f1]
    exact pch_bound tick.val.toNat 1 (by norm_num) hB (by rw [e2] at h; exact_mod_cast h)
  progress with pos_step _ _ _ b2 as ⟨q2, hq2⟩
  have f2 : q2.val = pch tick.val.toNat 2 := by
    rw [pch_succ, ← f1, hq2, e2]; unfold pstep; simp only [ne_eq, Nat.cast_eq_zero]; rfl
  progress as ⟨i3, hi3⟩
  have e3 : i3.val = ((tick.val.toNat &&& 8 : Nat) : Int) := by rw [hi3, hand]; rfl
  have b3 : i3.val ≠ 0 → q2.val * (79259858533276714757314932305#u128 : U128).val < 2^224 := by
    intro h; rw [f2]
    exact pch_bound tick.val.toNat 2 (by norm_num) hB (by rw [e3] at h; exact_mod_cast h)
  progress with pos_step _ _ _ b3 as ⟨q3, hq3⟩
  have f3 : q3.val = pch tick.val.toNat 3 := by
    rw [pch_succ, ← f2, hq3, e3]; unfold pstep; simp only [ne_eq, Nat.cast_eq_zero]; rfl
  progress as ⟨i4, hi4⟩
  have e4 : i4.val = ((tick.val.toNat &&& 16 : Nat) : Int) := by rw [hi4, hand]; rfl
  have b4 : i4.val ≠ 0 → q3.val * (79291567232598584799939703904#u128 : U128).val < 2^224 := by
    intro h; rw [f3]
    exact pch_bound tick.val.toNat 3 (by norm_num) hB (by rw [e4] at h; exact_mod_cast h)
  progress with pos_step _ _ _ b4 as ⟨q4, hq4⟩
  have f4 : q4.val = pch tick.val.toNat 4 := by
    rw [pch_succ, ← f3, hq4, e4]; unfold pstep; simp only [ne_eq, Nat.cast_eq_zero]; rfl
  progress as ⟨i5, hi5⟩
  have e5 : i5.val = ((tick.val.toNat &&& 32 : Nat) : Int) := by rw [hi5, hand]; rfl
  have b5 : i5.val ≠ 0 → q4.val * (79355022692464371645785046466#u128 : U128).val < 2^224 := by
    intro h; rw [f4]
    exact pch_bound tick.val.toNat 4 (by norm_num) hB (by rw [e5] at h; exact_mod_cast h)
  progress with pos_step _ _ _ b5 as ⟨q5, hq5⟩
  have f5 : q5.val = pch tick.val.toNat 5 := by
    rw [pch_succ, ← f4, hq5, e5]; unfold pstep; simp only [ne_eq, Nat.cast_eq_zero]; rfl
  progress as ⟨i6, hi6⟩
  have e6 : i6.val = ((tick.val.toNat &&& 64 : Nat) : Int) := by rw [hi6, hand]; rfl
  have b6 : i6.val ≠ 0 → q5.val * (79482085999252804386437311141#u128 : U128).val < 2^224 := by
    intro h; rw [f5]
    exact pch_bound tick.val.toNat 5 (by norm_num) hB (by rw [e6] at h; exact_mod_cast h)
  progress with pos_step _ _ _ b6 as ⟨q6, hq6⟩
  have f6 : q6.val = pch tick.val.toNat 6 := by
    rw [pch_succ, ← f5, hq6, e6]; unfold pstep; simp only [ne_eq, Nat.cast_eq_zero]; rfl
  progress as ⟨i7, hi7⟩
  have e7 : i7.val = ((tick.val.toNat &&& 128 : Nat) : Int) := by rw [hi7, hand]; rfl
  have b7 : i7.val ≠ 0 → q6.val * (79736823300114093921829183326#u128 : U128).val < 2^224 := by
    intro h; rw [f6]
    exact pch_bound tick.val.toNat 6 (by norm_num) hB (by rw [e7] at h; exact_mod_cast h)
  progress with pos_step _ _ _ b7 as ⟨q7, hq7⟩
  have f7 : q7.val = pch tick.val.toNat 7 := by
    rw [pch_succ, ← f6, hq7, e7]; unfold pstep; simp only [ne_eq, Nat.cast_eq_zero]; rfl
  progress as ⟨i8, hi8⟩
  have e8 : i8.val = ((tick.val.toNat &&& 256 : Nat) : Int) := by rw [hi8, hand]; rfl
  have b8 : i8.val ≠ 0 → q7.val * (80248749790819932309965073892#u128 : U128).val < 2^224 := by
    intro h; rw [f7]
    exact pch_bound tick.val.toNat 7 (by norm_num) hB (by rw [e8] at h; exact_mod_cast h)
  progress with pos_step _ _ _ b8 as ⟨q8, hq8⟩
  have f8 : q8.val = pch tick.val.toNat 8 := by
    rw [pch_succ, ← f7, hq8, e8]; unfold pstep; simp only [ne_eq, Nat.cast_eq_zero]; rfl
  progress as ⟨i9, hi9⟩
  have e9 : i9.val = ((tick.val.toNat &&& 512 : Nat) : Int) := by rw [hi9, hand]; rfl
  have b9 : i9.val ≠ 0 → q8.val * (81282483887344747381513967011#u128 : U128).val < 2^224 := by
    intro h; rw [f8]
    exact pch_bound tick.val.toNat 8 (by norm_num) hB (by rw [e9] at h; exact_mod_cast h)
  progress with pos_step _ _ _ b9 as ⟨q9, hq9⟩
  have f9 : q9.val = pch tick.val.toNat 9 := by
    rw [pch_succ, ← f8, hq9, e9]; unfold pstep; simp only [ne_eq, Nat.cast_eq_zero]; rfl
  progress as ⟨i10, hi10⟩
  have e10 : i10.val = ((tick.val.toNat &&& 1024 : Nat) : Int) := by rw [hi10, hand]; rfl
  have b10 : i10.val ≠ 0 → q9.val * (83390072131320151908154831281#u128 : U128).val < 2^224 := by
    intro h; rw [f9]
    exact pch_bound tick.val.toNat 9 (by norm_num) hB (by rw [e10] at h; exact_mod_cast h)
  progress with pos_step _ _ _ b10 as ⟨q10, hq10⟩
  have f10 : q10.val = pch tick.val.toNat 10 := by
    rw [pch_succ, ← f9, hq10, e10]; unfold pstep; simp only [ne_eq, Nat.cast_eq_zero]; rfl
  progress as ⟨i11, hi11⟩
  have e11 : i11.val = ((tick.val.toNat &&& 2048 : Nat) : Int) := by rw [hi11, hand]; rfl
  have b11 : i11.val ≠ 0 → q10.val * (87770609709833776024991924138#u128 : U128).val < 2^224 := by
    intro h; rw [f10]
    exact pch_bound tick.val.toNat 10 (by norm_num) hB (by rw [e11] at h; exact_mod_cast h)
  progress with pos_step _ _ _ b11 as ⟨q11, hq11⟩
  have f11 : q11.val = pch tick.val.toNat 11 := by
    rw [pch_succ, ← f10, hq11, e11]; unfold pstep; simp only [ne_eq, Nat.cast_eq_zero]; rfl
  progress as ⟨i12, hi12⟩
  have e12 : i12.val = ((tick.val.toNat &&& 4096 : Nat) : Int) := by rw [hi12, hand]; rfl
  have b12 : i12.val ≠ 0 → q11.val * (97234110755111693312479820773#u128 : U128).val < 2^224 := by
    intro h; rw [f11]
    exact pch_bound tick.val.toNat 11 (by norm_num) hB (by rw [e12] at h; exact_mod_cast h)
  progress with pos_step _ _ _ b12 as ⟨q12, hq12⟩
  have f12 : q12.val = pch tick.val.toNat 12 := by
    rw [pch_succ, ← f11, hq12, e12]; unfold pstep; simp only [ne_eq, Nat.cast_eq_zero]; rfl
  progress as ⟨i13, hi13⟩
  have e13 : i13.val = ((tick.val.toNat &&& 8192 : Nat) : Int) := by rw [hi13, hand]; rfl
  have b13 : i13.val ≠ 0 → q12.val * (119332217159966728226237229890#u128 : U128).val < 2^224 := by
    intro h; rw [f12]
    exact pch_bound tick.val.toNat 12 (by norm_num) hB (by rw [e13] at h; exact_mod_cast h)
  progress with pos_step _ _ _ b13 as ⟨q13, hq13⟩
  have f13 : q13.val = pch tick.val.toNat 13 := by
    rw [pch_succ, ← f12, hq13, e13]; unfold pstep; simp only [ne_eq, Nat.cast_eq_zero]; rfl
  progress as ⟨i14, hi14⟩
  have e14 : i14.val = ((tick.val.toNat &&& 16384 : Nat) : Int) := by rw [hi14, hand]; rfl
  have b14 : i14.val ≠ 0 → q13.val * (179736315981702064433883588727#u128 : U128).val < 2^224 := by
    intro h; rw [f13]
    exact pch_bound tick.val.toNat 13 (by norm_num) hB (by rw [e14] at h; exact_mod_cast h)
  progress with pos_step _ _ _ b14 as ⟨q14, hq14⟩
  have f14 : q14.val = pch tick.val.toNat 14 := by
    rw [pch_succ, ← f13, hq14, e14]; unfold pstep; simp only [ne_eq, Nat.cast_eq_zero]; rfl
  progress as ⟨i15, hi15⟩
  have e15 : i15.val = ((tick.val.toNat &&& 32768 : Nat) : Int) := by rw [hi15, hand]; rfl
  have b15 : i15.val ≠ 0 → q14.val * (407748233172238350107850275304#u128 : U128).val < 2^224 := by
    intro h; rw [f14]
    exact pch_bound tick.val.toNat 14 (by norm_num) hB (by rw [e15] at h; exact_mod_cast h)
  progress with pos_step _ _ _ b15 as ⟨q15, hq15⟩
  have f15 : q15.val = pch tick.val.toNat 15 := by
    rw [pch_succ, ← f14, hq15, e15]; unfold pstep; simp only [ne_eq, Nat.cast_eq_zero]; rfl
  progress as ⟨i16, hi16⟩
  have e16 : i16.val = ((tick.val.toNat &&& 65536 : Nat) : Int) := by rw [hi16, hand]; rfl
  have b16 : i16.val ≠ 0 → q15.val * (2098478828474011932436660412517#u128 : U128).val < 2^224 := by
    intro h; rw [f15]
    exact pch_bound tick.val.toNat 15 (by norm_num) hB (by rw [e16] at h; exact_mod_cast h)
  progress with pos_step _ _ _ b16 as ⟨q16, hq16⟩
  have f16 : q16.val = pch tick.val.toNat 16 := by
    rw [pch_succ, ← f15, hq16, e16]; unfold pstep; simp only [ne_eq, Nat.cast_eq_zero]; rfl
  progress as ⟨i17, hi17⟩
  have e17 : i17.val = ((tick.val.toNat &&& 131072 : Nat) : Int) := by rw [hi17, hand]; rfl
  have b17 : i17.val ≠ 0 → q16.val * (55581415166113811149459800483533#u128 : U128).val < 2^224 := by
    intro h; rw [f16]
    exact pch_bound tick.val.toNat 16 (by norm_num) hB (by rw [e17] at h; exact_mod_cast h)
  progress with pos_step _ _ _ b17 as ⟨q17, hq17⟩
  have f17 : q17.val = pch tick.val.toNat 17 := by
    rw [pch_succ, ← f16, hq17, e17]; unfold pstep; simp only [ne_eq, Nat.cast_eq_zero]; rfl
  progress as ⟨i18, hi18⟩
  have e18 : i18.val = ((tick.val.toNat &&& 262144 : Nat) : Int) := by rw [hi18, hand]; rfl
  have b18 : i18.val ≠ 0 → q17.val * (38992368544603139932233054999993551#u128 : U128).val < 2^224 := by
    intro h; rw [f17]
    exact pch_bound tick.val.toNat 17 (by norm_num) hB (by rw [e18] at h; exact_mod_cast h)
  progress with pos_step _ _ _ b18 as ⟨q18, hq18⟩
  have f18 : q18.val = pch tick.val.toNat 18 := by
    rw [pch_succ, ← f17, hq18, e18]; unfold pstep; simp only [ne_eq, Nat.cast_eq_zero]; rfl
  progress as ⟨r, hr⟩
  rw [hr, f18, Nat.shiftRight_eq_div_pow]; rfl

end LDProof
open Aeneas Aeneas.Std Result
open orca_whirlpool_math
namespace LDProof

theorem band (t k : Nat) : (t &&& 2^k ≠ 0) ↔ t.testBit k = true := by
  constructor
  · intro h; by_contra hb
    apply h; apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hi : k = i
    · subst hi; simp_all
    · simp [hi]
  · intro h h0
    have := congrArg (fun x => x.testBit k) h0
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit, h] at this
    simp at this

theorem topbit (t n : Nat) (h : t < 2^(n+1)) : t.testBit n = decide (2^n ≤ t) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h1 : t / 2^n < 2 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [pow_succ] at h; omega
  have h2 : 1 ≤ t / 2^n ↔ 2^n ≤ t := by rw [Nat.le_div_iff_mul_le (by positivity)]; simp
  generalize t / 2^n = q at *
  by_cases hq : 2^n ≤ t
  · simp [hq]; omega
  · simp [hq]; omega


/-- product over bits k < n of (bit k of t ? cst k : 2^96). -/
def G : Nat → Nat → Nat
  | 0, _ => 1
  | n+1, t => G n t * (if t.testBit n then cst n else 2^96)

def Cp : Nat → Nat
  | 0 => 1
  | n+1 => Cp n * cst n

theorem G_le_Cp (n t : Nat) : G n t ≤ Cp n := by
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    simp only [G, Cp]
    apply Nat.mul_le_mul ih
    split
    · exact le_refl _
    · exact cst_ge n

theorem G_ge (n t : Nat) : 2^(96*n) ≤ G n t := by
  induction n with
  | zero => simp [G]
  | succ n ih =>
    simp only [G]
    rw [show 96*(n+1) = 96*n + 96 by ring, pow_add]
    apply Nat.mul_le_mul ih
    split
    · exact cst_ge n
    · exact le_refl _

theorem G_mod (m n t : Nat) (h : m ≤ n) : G m t = G m (t % 2^n) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [G]
    rw [ih (by omega), Nat.testBit_mod_two_pow]
    have : decide (m < n) = true := by simp; omega
    rw [this, Bool.true_and]

theorem Cp_num : ∀ n < 19, Cp n * 2^96 ≤ cst n * 2^(96*n) := by decide

theorem G_mono (n : Nat) (hn : n ≤ 19) : ∀ t T, t ≤ T → T < 2^n → G n t ≤ G n T := by
  induction n with
  | zero => intro t T _ _; exact le_refl _
  | succ n ih =>
    intro t T htT hT
    have ht : t < 2^(n+1) := by omega
    simp only [G]
    rw [topbit t n ht, topbit T n hT, G_mod n n t (le_refl _), G_mod n n T (le_refl _)]
    have hp : 2^(n+1) = 2^n + 2^n := by rw [pow_succ]; ring
    by_cases hTn : 2^n ≤ T
    · by_cases htn : 2^n ≤ t
      · simp only [hTn, htn, decide_true, if_true]
        apply Nat.mul_le_mul_right
        apply ih (by omega)
        · rw [Nat.mod_eq_sub_mod htn, Nat.mod_eq_sub_mod hTn, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        · exact Nat.mod_lt _ (by positivity)
      · simp only [hTn, htn, decide_true, decide_false, if_true, Bool.false_eq_true, if_false]
        calc G n (t % 2^n) * 2^96 ≤ Cp n * 2^96 := Nat.mul_le_mul_right _ (G_le_Cp n _)
          _ ≤ cst n * 2^(96*n) := Cp_num n (by omega)
          _ ≤ cst n * G n (T % 2^n) := Nat.mul_le_mul_left _ (G_ge n _)
          _ = G n (T % 2^n) * cst n := Nat.mul_comm _ _
    · have htn : ¬ 2^n ≤ t := by omega
      simp only [hTn, htn, decide_false, Bool.false_eq_true, if_false]
      apply Nat.mul_le_mul_right
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      exact ih (by omega) t T htT (by omega)

theorem pch_G (t n : Nat) : pch t n * 2^(96*n) ≤ G (n+1) t := by
  induction n with
  | zero =>
    show (if t &&& 1 ≠ 0 then cst 0 else 2^96) * 1 ≤ 1 * (if t.testBit 0 then cst 0 else 2^96)
    rw [Nat.mul_one, Nat.one_mul]
    have hz := band t 0
    rw [pow_zero] at hz
    by_cases hb : t.testBit 0 = true
    · rw [if_pos (hz.2 hb), if_pos hb]
    · have hb' : ¬ (t &&& 1 ≠ 0) := fun h => hb (hz.1 h)
      rw [if_neg hb', if_neg hb]
  | succ n ih =>
    rw [pch_succ]; unfold pstep
    show _ ≤ G (n+1) t * (if t.testBit (n+1) then cst (n+1) else 2^96)
    rw [show 2^(96*(n+1)) = 2^(96*n) * 2^96 by rw [← pow_add, Nat.mul_succ]]
    by_cases hb : t.testBit (n+1) = true
    · rw [if_pos ((band t (n+1)).2 hb), if_pos hb]
      calc pch t n * cst (n+1) / 2^96 * (2^(96*n) * 2^96)
          = (pch t n * cst (n+1) / 2^96 * 2^96) * 2^(96*n) := by ring
        _ ≤ (pch t n * cst (n+1)) * 2^(96*n) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
        _ = (pch t n * 2^(96*n)) * cst (n+1) := by ring
        _ ≤ G (n+1) t * cst (n+1) := Nat.mul_le_mul_right _ ih
    · have hb' : ¬ (t &&& 2^(n+1) ≠ 0) := fun h => hb ((band t (n+1)).1 h)
      rw [if_neg hb', if_neg hb, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ ih

theorem G_top : G 19 443636 < 2^128 * 2^(96*18) := by decide +kernel

theorem pch_lt (t : Nat) (ht : t ≤ 443636) : pch t 18 < 2^128 := by
  have h1 : pch t 18 * 2^(96*18) ≤ G 19 t := pch_G t 18
  have h2 := G_mono 19 (le_refl _) t 443636 ht (by norm_num)
  exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt (le_trans h1 h2) G_top)


/-- explicit pure model of sqrt_price_from_tick_index on [-443636, 443636]. -/
def F (t : Int) : Nat := if 0 ≤ t then spPos t.toNat else spNeg t.natAbs

theorem sp_spec (t : I32) (h1 : -443636 ≤ t.val) (h2 : t.val ≤ 443636) :
    math.tick_math.sqrt_price_from_tick_index t ⦃ q => q.val = F t.val ⦄ := by
  unfold math.tick_math.sqrt_price_from_tick_index
  by_cases h0 : 0 ≤ t.val
  · have hge : t ≥ 0#i32 := by scalar_tac
    rw [if_pos hge]
    have hB := pch_lt t.val.toNat (by omega)
    have := pos_spec t h0 hB
    unfold F; rw [if_pos h0]; exact this
  · have hge : ¬ (t ≥ 0#i32) := by scalar_tac
    rw [if_neg hge]
    have := neg_spec t h1 (by omega)
    unfold F; rw [if_neg h0]; exact this

theorem FA : ∀ t : I32, -443636 ≤ t.val → t.val ≤ 443636 →
    ∃ q : U128, math.tick_math.sqrt_price_from_tick_index t = ok q ∧ q.val = F t.val :=
  fun t h1 h2 => spec_ex _ _ (sp_spec t h1 h2)

theorem Fmin : F (-443636) = 4295048016 := by
  unfold F; rw [if_neg (by norm_num)]; exact spNeg_min

end LDProof
open Aeneas Aeneas.Std Result
open orca_whirlpool_math
namespace LDProof

theorem Cp_num2 : ∀ n < 19, Cp n * 2^96 * (2^20+1) ≤ cst n * 2^(96*n) * 2^20 := by decide

theorem G_smono (n : Nat) (hn : n ≤ 19) : ∀ t T, t < T → T < 2^n → G n t * (2^20+1) ≤ G n T * 2^20 := by
  induction n with
  | zero => intro t T h1 h2; simp at h2; omega
  | succ n ih =>
    intro t T htT hT
    have ht : t < 2^(n+1) := by omega
    simp only [G]
    rw [topbit t n ht, topbit T n hT, G_mod n n t (le_refl _), G_mod n n T (le_refl _)]
    have hp : 2^(n+1) = 2^n + 2^n := by rw [pow_succ]; ring
    by_cases hTn : 2^n ≤ T
    · by_cases htn : 2^n ≤ t
      · simp only [hTn, htn, decide_true, if_true]
        have := ih (by omega) (t % 2^n) (T % 2^n) (by
          rw [Nat.mod_eq_sub_mod htn, Nat.mod_eq_sub_mod hTn, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
          (Nat.mod_lt _ (by positivity))
        calc G n (t % 2^n) * cst n * (2^20+1) = (G n (t % 2^n) * (2^20+1)) * cst n := by ring
          _ ≤ (G n (T % 2^n) * 2^20) * cst n := Nat.mul_le_mul_right _ this
          _ = _ := by ring
      · simp only [hTn, htn, decide_true, decide_false, if_true, Bool.false_eq_true, if_false]
        calc G n (t % 2^n) * 2^96 * (2^20+1) ≤ Cp n * 2^96 * (2^20+1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (G_le_Cp n _))
          _ ≤ cst n * 2^(96*n) * 2^20 := Cp_num2 n (by omega)
          _ ≤ cst n * G n (T % 2^n) * 2^20 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (G_ge n _))
          _ = G n (T % 2^n) * cst n * 2^20 := by ring
    · have htn : ¬ 2^n ≤ t := by omega
      simp only [hTn, htn, decide_false, Bool.false_eq_true, if_false]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have := ih (by omega) t T htT (by omega)
      calc G n t * 2^96 * (2^20+1) = (G n t * (2^20+1)) * 2^96 := by ring
        _ ≤ (G n T * 2^20) * 2^96 := Nat.mul_le_mul_right _ this
        _ = _ := by ring

theorem low_step (n G c P P' A B : Nat) (hIH : G*B ≤ P*A*B + n*G) (hP : P*c < (P'+1)*B)
    (hGe : A*B*B ≤ G*c) : G*c*B ≤ P'*(A*B)*B + (n+1)*(G*c) := by
  have e1 : G*c*B ≤ (P*A*B + n*G)*c := by
    calc G*c*B = (G*B)*c := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hIH
  have e2 : P*c*(A*B) ≤ (P'+1)*B*(A*B) := Nat.mul_le_mul_right _ hP.le
  have e3 : (P*A*B + n*G)*c = P*c*(A*B) + n*(G*c) := by ring
  have e4 : (P'+1)*B*(A*B) = P'*(A*B)*B + A*B*B := by ring
  have e5 : (n+1)*(G*c) = n*(G*c) + G*c := by ring
  generalize G*c*B = x1 at *
  generalize P*c*(A*B) = x2 at *
  generalize P'*(A*B)*B = x3 at *
  generalize n*(G*c) = x4 at *
  generalize A*B*B = x5 at *
  generalize G*c = x6 at *
  omega

theorem G1 (t : Nat) : G 1 t = pch t 0 := by
  show 1 * (if t.testBit 0 then cst 0 else 2^96) = (if t &&& 1 ≠ 0 then cst 0 else 2^96)
  have hz := band t 0
  rw [pow_zero] at hz
  rw [Nat.one_mul]
  by_cases hb : t.testBit 0 = true
  · rw [if_pos (hz.2 hb), if_pos hb]
  · have hb' : ¬ (t &&& 1 ≠ 0) := fun h => hb (hz.1 h)
    rw [if_neg hb', if_neg hb]

theorem pch_low (t n : Nat) : G (n+1) t * 2^96 ≤ pch t n * 2^(96*n) * 2^96 + n * G (n+1) t := by
  induction n with
  | zero => rw [G1]; simp
  | succ n ih =>
    rw [pch_succ]; unfold pstep
    show G (n+1) t * (if t.testBit (n+1) then cst (n+1) else 2^96) * 2^96 ≤
      _ * 2^(96*(n+1)) * 2^96 + (n+1) * (G (n+1) t * (if t.testBit (n+1) then cst (n+1) else 2^96))
    rw [show 2^(96*(n+1)) = 2^(96*n) * 2^96 by rw [← pow_add, Nat.mul_succ]]
    have hGe := G_ge (n+2) t
    rw [show 96*(n+2) = 96*n + 96 + 96 by ring, pow_add, pow_add] at hGe
    by_cases hb : t.testBit (n+1) = true
    · rw [if_pos ((band t (n+1)).2 hb), if_pos hb]
      have hG2 : G (n+2) t = G (n+1) t * cst (n+1) := by
        show G (n+1) t * (if t.testBit (n+1) then cst (n+1) else 2^96) = _
        rw [if_pos hb]
      rw [hG2] at hGe
      apply low_step n _ _ (pch t n) _ _ _ ih
      · rw [Nat.mul_comm _ (2^96)]; exact Nat.lt_mul_div_succ _ (by positivity)
      · exact hGe
    · have hb' : ¬ (t &&& 2^(n+1) ≠ 0) := fun h => hb ((band t (n+1)).1 h)
      rw [if_neg hb', if_neg hb]
      have h1 := Nat.mul_le_mul_right (2^96) ih
      have e3 : (pch t n * 2^(96*n) * 2^96 + n * G (n+1) t) * 2^96 =
          pch t n * (2^(96*n) * 2^96) * 2^96 + n * (G (n+1) t * 2^96) := by ring
      have e4 : (n+1) * (G (n+1) t * 2^96) = n * (G (n+1) t * 2^96) + G (n+1) t * 2^96 := by ring
      rw [e3] at h1; rw [e4]
      exact le_trans h1 (Nat.add_le_add_left (Nat.le_add_right _ _) _)

theorem pch_gap (a b : Nat) (hab : a < b) (hb : b ≤ 443636) : pch a 18 + 2^32 ≤ pch b 18 := by
  have h1 : pch a 18 * 2^(96*18) ≤ G 19 a := pch_G a 18
  have h2 := G_smono 19 (le_refl _) a b hab (by norm_num; omega)
  have h3 : G 19 b * 2^96 ≤ pch b 18 * 2^(96*18) * 2^96 + 18 * G 19 b := pch_low b 18
  have h4 : 2^(96*18) * 2^96 ≤ G 19 b := by rw [← pow_add]; exact G_ge 19 b
  have hK : 0 < 2^(96*18) := by positivity
  apply Nat.le_of_mul_le_mul_right _ hK
  rw [Nat.add_mul]
  generalize 2^(96*18) = K at *
  generalize pch b 18 * K = X at *
  generalize pch a 18 * K = Y at *
  generalize G 19 a = ga at *
  generalize G 19 b = gb at *
  omega

theorem spPos_lt (a b : Nat) (hab : a < b) (hb : b ≤ 443636) : spPos a < spPos b := by
  have h := pch_gap a b hab hb
  unfold spPos
  have : pch a 18 / 2^32 + 1 = (pch a 18 + 2^32) / 2^32 := (Nat.add_div_right _ (by positivity)).symm
  have h2 : (pch a 18 + 2^32) / 2^32 ≤ pch b 18 / 2^32 := Nat.div_le_div_right h
  omega

end LDProof
open Aeneas Aeneas.Std Result
open orca_whirlpool_math
namespace LDProof

/-- negative-tick constants d_k (bit 2^k of |t|), default 2^64. -/
def dst (n : Nat) : Nat :=
  match n with
  | 0 => 18445821805675392311
  | 1 => 18444899583751176498
  | 2 => 18443055278223354162
  | 3 => 18439367220385604838
  | 4 => 18431993317065449817
  | 5 => 18417254355718160513
  | 6 => 18387811781193591352
  | 7 => 18329067761203520168
  | 8 => 18212142134806087854
  | 9 => 17980523815641551639
  | 10 => 17526086738831147013
  | 11 => 16651378430235024244
  | 12 => 15030750278693429944
  | 13 => 12247334978882834399
  | 14 => 8131365268884726200
  | 15 => 3584323654723342297
  | 16 => 696457651847595233
  | 17 => 26294789957452057
  | 18 => 37481735321082
  | _ => 2^64

theorem dst_le (n : Nat) : dst n ≤ 2^64 := by
  unfold dst; split <;> norm_num

def nch (a : Nat) : Nat → Nat
  | 0 => if a &&& 1 ≠ 0 then dst 0 else 2^64
  | n+1 => nstep a (2^(n+1)) (dst (n+1)) (nch a n)

theorem nch_succ (a n : Nat) : nch a (n+1) = nstep a (2^(n+1)) (dst (n+1)) (nch a n) := rfl

theorem spNeg_eq (a : Nat) : spNeg a = nch a 18 := rfl

def H : Nat → Nat → Nat
  | 0, _ => 1
  | n+1, t => H n t * (if t.testBit n then dst n else 2^64)

def Dp : Nat → Nat
  | 0 => 1
  | n+1 => Dp n * dst n

theorem H_le (n t : Nat) : H n t ≤ 2^(64*n) := by
  induction n with
  | zero => simp [H]
  | succ n ih =>
    simp only [H]
    rw [show 64*(n+1) = 64*n + 64 by ring, pow_add]
    apply Nat.mul_le_mul ih
    split
    · exact dst_le n
    · exact le_refl _

theorem H_ge (n t : Nat) : Dp n ≤ H n t := by
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    simp only [H, Dp]
    apply Nat.mul_le_mul ih
    split
    · exact le_refl _
    · exact dst_le n

theorem H_mod (m n t : Nat) (h : m ≤ n) : H m t = H m (t % 2^n) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [H]
    rw [ih (by omega), Nat.testBit_mod_two_pow]
    have : decide (m < n) = true := by simp; omega
    rw [this, Bool.true_and]

theorem Dp_num2 : ∀ n < 19, dst n * 2^(64*n) * (2^20+1) ≤ Dp n * 2^64 * 2^20 := by decide

theorem H_santi (n : Nat) (hn : n ≤ 19) : ∀ t T, t < T → T < 2^n → H n T * (2^20+1) ≤ H n t * 2^20 := by
  induction n with
  | zero => intro t T h1 h2; simp at h2; omega
  | succ n ih =>
    intro t T htT hT
    have ht : t < 2^(n+1) := by omega
    simp only [H]
    rw [topbit t n ht, topbit T n hT, H_mod n n t (le_refl _), H_mod n n T (le_refl _)]
    have hp : 2^(n+1) = 2^n + 2^n := by rw [pow_succ]; ring
    by_cases hTn : 2^n ≤ T
    · by_cases htn : 2^n ≤ t
      · simp only [hTn, htn, decide_true, if_true]
        have := ih (by omega) (t % 2^n) (T % 2^n) (by
          rw [Nat.mod_eq_sub_mod htn, Nat.mod_eq_sub_mod hTn, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
          (Nat.mod_lt _ (by positivity))
        calc H n (T % 2^n) * dst n * (2^20+1) = (H n (T % 2^n) * (2^20+1)) * dst n := by ring
          _ ≤ (H n (t % 2^n) * 2^20) * dst n := Nat.mul_le_mul_right _ this
          _ = _ := by ring
      · simp only [hTn, htn, decide_true, decide_false, if_true, Bool.false_eq_true, if_false]
        calc H n (T % 2^n) * dst n * (2^20+1) = dst n * H n (T % 2^n) * (2^20+1) := by ring
          _ ≤ dst n * 2^(64*n) * (2^20+1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (H_le n _))
          _ ≤ Dp n * 2^64 * 2^20 := Dp_num2 n (by omega)
          _ ≤ H n (t % 2^n) * 2^64 * 2^20 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (H_ge n _))
    · have htn : ¬ 2^n ≤ t := by omega
      simp only [hTn, htn, decide_false, Bool.false_eq_true, if_false]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have := ih (by omega) t T htT (by omega)
      calc H n T * 2^64 * (2^20+1) = (H n T * (2^20+1)) * 2^64 := by ring
        _ ≤ (H n t * 2^20) * 2^64 := Nat.mul_le_mul_right _ this
        _ = _ := by ring

theorem H1 (t : Nat) : H 1 t = nch t 0 := by
  show 1 * (if t.testBit 0 then dst 0 else 2^64) = (if t &&& 1 ≠ 0 then dst 0 else 2^64)
  have hz := band t 0
  rw [pow_zero] at hz
  rw [Nat.one_mul]
  by_cases hb : t.testBit 0 = true
  · rw [if_pos (hz.2 hb), if_pos hb]
  · have hb' : ¬ (t &&& 1 ≠ 0) := fun h => hb (hz.1 h)
    rw [if_neg hb', if_neg hb]

theorem nch_up (t n : Nat) : nch t n * 2^(64*n) ≤ H (n+1) t := by
  induction n with
  | zero => rw [H1]; simp
  | succ n ih =>
    rw [nch_succ]; unfold nstep
    show _ ≤ H (n+1) t * (if t.testBit (n+1) then dst (n+1) else 2^64)
    rw [show 2^(64*(n+1)) = 2^(64*n) * 2^64 by rw [← pow_add, Nat.mul_succ]]
    by_cases hb : t.testBit (n+1) = true
    · rw [if_pos ((band t (n+1)).2 hb), if_pos hb]
      calc nch t n * dst (n+1) / 2^64 * (2^(64*n) * 2^64)
          = (nch t n * dst (n+1) / 2^64 * 2^64) * 2^(64*n) := by ring
        _ ≤ (nch t n * dst (n+1)) * 2^(64*n) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
        _ = (nch t n * 2^(64*n)) * dst (n+1) := by ring
        _ ≤ H (n+1) t * dst (n+1) := Nat.mul_le_mul_right _ ih
    · have hb' : ¬ (t &&& 2^(n+1) ≠ 0) := fun h => hb ((band t (n+1)).1 h)
      rw [if_neg hb', if_neg hb, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ ih

theorem nch_low (t n : Nat) : H (n+1) t ≤ (nch t n + n) * 2^(64*n) := by
  induction n with
  | zero => rw [H1]; simp
  | succ n ih =>
    rw [nch_succ]; unfold nstep
    show H (n+1) t * (if t.testBit (n+1) then dst (n+1) else 2^64) ≤ _
    rw [show 2^(64*(n+1)) = 2^(64*n) * 2^64 by rw [← pow_add, Nat.mul_succ]]
    by_cases hb : t.testBit (n+1) = true
    · rw [if_pos ((band t (n+1)).2 hb), if_pos hb]
      have hd := dst_le (n+1)
      have hq : nch t n * dst (n+1) < (nch t n * dst (n+1) / 2^64 + 1) * 2^64 := by
        rw [Nat.mul_comm _ (2^64)]; exact Nat.lt_mul_div_succ _ (by positivity)
      have e1 : H (n+1) t * dst (n+1) ≤ (nch t n + n) * 2^(64*n) * dst (n+1) := Nat.mul_le_mul_right _ ih
      have e2 : (nch t n + n) * 2^(64*n) * dst (n+1) = (nch t n * dst (n+1)) * 2^(64*n) + n * dst (n+1) * 2^(64*n) := by ring
      have e3 : n * dst (n+1) * 2^(64*n) ≤ n * 2^64 * 2^(64*n) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)
      have e4 : (nch t n * dst (n+1)) * 2^(64*n) ≤ (nch t n * dst (n+1) / 2^64 + 1) * 2^64 * 2^(64*n) :=
        Nat.mul_le_mul_right _ hq.le
      have e5 : (nch t n * dst (n+1) / 2^64 + (n+1)) * (2^(64*n) * 2^64) =
          (nch t n * dst (n+1) / 2^64 + 1) * 2^64 * 2^(64*n) + n * 2^64 * 2^(64*n) := by ring
      rw [e5]; rw [e2] at e1; omega
    · have hb' : ¬ (t &&& 2^(n+1) ≠ 0) := fun h => hb ((band t (n+1)).1 h)
      rw [if_neg hb', if_neg hb]
      have e1 : H (n+1) t * 2^64 ≤ (nch t n + n) * 2^(64*n) * 2^64 := Nat.mul_le_mul_right _ ih
      have e2 : (nch t n + n) * 2^(64*n) * 2^64 ≤ (nch t n + (n+1)) * (2^(64*n) * 2^64) := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      exact le_trans e1 e2

theorem H_top : 2^32 * 2^(64*18) ≤ H 19 443636 := by decide +kernel

theorem H_anti (t T : Nat) (h : t ≤ T) (hT : T ≤ 443636) : H 19 T ≤ H 19 t := by
  rcases Nat.lt_or_ge t T with h1 | h1
  · have := H_santi 19 (le_refl _) t T h1 (by norm_num; omega)
    omega
  · have : t = T := by omega
    subst this; exact le_refl _

theorem nch_gap (a b : Nat) (hab : a < b) (hb : b ≤ 443636) : nch b 18 + 1 ≤ nch a 18 := by
  have h1 : nch b 18 * 2^(64*18) ≤ H 19 b := nch_up b 18
  have h2 := H_santi 19 (le_refl _) a b hab (by norm_num; omega)
  have h3 : H 19 a ≤ (nch a 18 + 18) * 2^(64*18) := nch_low a 18
  have h4 := le_trans H_top (H_anti b 443636 hb (le_refl _))
  have hK : 0 < 2^(64*18) := by positivity
  apply Nat.le_of_mul_le_mul_right _ hK
  rw [Nat.add_mul] at h3 ⊢
  generalize 2^(64*18) = K at *
  generalize nch b 18 * K = X at *
  generalize nch a 18 * K = Y at *
  generalize H 19 a = ha at *
  generalize H 19 b = hb at *
  omega


theorem H19_1 : H 19 1 < 2^64 * 2^(64*18) := by decide +kernel

theorem nch_lt64 (x : Nat) (h1 : 1 ≤ x) (h2 : x ≤ 443636) : nch x 18 < 2^64 := by
  have e1 : nch x 18 * 2^(64*18) ≤ H 19 x := nch_up x 18
  have e2 := H_anti 1 x h1 h2
  exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt (le_trans e1 e2) H19_1)

theorem spPos_zero : spPos 0 = 2^64 := by decide +kernel

theorem spPos_ge (b : Nat) (hb : b ≤ 443636) : 2^64 ≤ spPos b := by
  rcases Nat.eq_zero_or_pos b with h | h
  · subst h; rw [spPos_zero]
  · have := spPos_lt 0 b h hb; rw [spPos_zero] at this; omega

theorem FB : ∀ a b : Int, -443636 ≤ a → a < b → b ≤ 443636 → F a < F b := by
  intro a b h1 h2 h3
  unfold F
  by_cases ha : 0 ≤ a
  · rw [if_pos ha, if_pos (by omega)]
    exact spPos_lt a.toNat b.toNat (by omega) (by omega)
  · rw [if_neg ha]
    by_cases hb : 0 ≤ b
    · rw [if_pos hb, spNeg_eq]
      exact lt_of_lt_of_le (nch_lt64 a.natAbs (by omega) (by omega)) (spPos_ge b.toNat (by omega))
    · rw [if_neg hb, spNeg_eq, spNeg_eq]
      have := nch_gap b.natAbs a.natAbs (by omega) (by omega)
      omega

end LDProof
open Aeneas Aeneas.Std Result
open orca_whirlpool_math
namespace LDProof

/-- per-constant certificates (upper): (c_k / 2^96)^2 ≤ 1.0001^(2^k), integer form. -/
theorem cst_cert : ∀ n < 19, cst n ^ 2 * 10000^(2^n) ≤ 10001^(2^n) * 2^192 := by decide +kernel

theorem mod_split (t n : Nat) : t % 2^(n+1) = t % 2^n + (if t.testBit n then 2^n else 0) := by
  rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
  have h := Nat.mod_lt (t / 2^n) (by norm_num : 0 < 2)
  generalize t / 2^n % 2 = q at *
  rcases (by omega : q = 0 ∨ q = 1) with h | h <;> subst h <;> simp

/-- product bound: (G n t / 2^(96 n))^2 ≤ 1.0001^(t mod 2^n), integer form. -/
theorem G_cert (n t : Nat) (hn : n ≤ 19) :
    G n t ^ 2 * 10000^(t % 2^n) ≤ 10001^(t % 2^n) * 2^(192*n) := by
  induction n with
  | zero => simp [G, Nat.mod_one]
  | succ n ih =>
    have ih := ih (by omega)
    simp only [G]
    rw [mod_split, show 192*(n+1) = 192*n + 192 by ring, pow_add, pow_add, pow_add]
    by_cases hb : t.testBit n = true
    · simp only [hb, if_true]
      have hc := cst_cert n (by omega)
      calc (G n t * cst n)^2 * (10000^(t % 2^n) * 10000^(2^n))
          = (G n t ^2 * 10000^(t % 2^n)) * (cst n ^ 2 * 10000^(2^n)) := by ring
        _ ≤ (10001^(t % 2^n) * 2^(192*n)) * (10001^(2^n) * 2^192) := Nat.mul_le_mul ih hc
        _ = _ := by ring
    · simp only [hb, Bool.false_eq_true, if_false, pow_zero, Nat.mul_one]
      calc (G n t * 2^96)^2 * 10000^(t % 2^n) = (G n t ^2 * 10000^(t % 2^n)) * 2^192 := by ring
        _ ≤ (10001^(t % 2^n) * 2^(192*n)) * 2^192 := Nat.mul_le_mul_right _ ih
        _ = _ := by ring


/-- per-constant certificates (lower): 1.0001^(2^k) < ((c_k+1)/2^96)^2, integer form. -/
theorem cst_cert_lo : ∀ n < 19, 10001^(2^n) * 2^192 ≤ (cst n + 1) ^ 2 * 10000^(2^n) := by decide +kernel

/-- G with every constant rounded up (c_k + 1). -/
def Gu : Nat → Nat → Nat
  | 0, _ => 1
  | n+1, t => Gu n t * (if t.testBit n then cst n + 1 else 2^96)

theorem Gu_cert (n t : Nat) (hn : n ≤ 19) :
    10001^(t % 2^n) * 2^(192*n) ≤ Gu n t ^ 2 * 10000^(t % 2^n) := by
  induction n with
  | zero => simp [Gu, Nat.mod_one]
  | succ n ih =>
    have ih := ih (by omega)
    simp only [Gu]
    rw [mod_split, show 192*(n+1) = 192*n + 192 by ring, pow_add, pow_add, pow_add]
    by_cases hb : t.testBit n = true
    · simp only [hb, if_true]
      have hc := cst_cert_lo n (by omega)
      calc (10001^(t % 2^n) * 10001^(2^n)) * (2^(192*n) * 2^192)
          = (10001^(t % 2^n) * 2^(192*n)) * (10001^(2^n) * 2^192) := by ring
        _ ≤ (Gu n t ^2 * 10000^(t % 2^n)) * ((cst n + 1) ^ 2 * 10000^(2^n)) := Nat.mul_le_mul ih hc
        _ = _ := by ring
    · simp only [hb, Bool.false_eq_true, if_false, pow_zero, Nat.mul_one]
      calc 10001^(t % 2^n) * (2^(192*n) * 2^192) = (10001^(t % 2^n) * 2^(192*n)) * 2^192 := by ring
        _ ≤ (Gu n t ^2 * 10000^(t % 2^n)) * 2^192 := Nat.mul_le_mul_right _ ih
        _ = _ := by ring

/-- rounding-up costs at most a factor (1 + 2n/2^96). -/
theorem Gu_le (n t : Nat) (hn : n ≤ 19) : Gu n t * 2^96 ≤ G n t * (2^96 + 2*n) := by
  induction n with
  | zero => simp [Gu, G]
  | succ n ih =>
    have ih := ih (by omega)
    simp only [Gu, G]
    by_cases hb : t.testBit n = true
    · simp only [hb, if_true]
      have hc := cst_ge n
      have e1 : Gu n t * (cst n + 1) * 2^96 ≤ G n t * (2^96 + 2*n) * (cst n + 1) := by
        calc Gu n t * (cst n + 1) * 2^96 = (Gu n t * 2^96) * (cst n + 1) := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ ih
      have e2 : G n t * (2^96 + 2*n) ≤ G n t * (2 * cst n) := Nat.mul_le_mul_left _ (by omega)
      have e3 : G n t * (2^96 + 2*n) * (cst n + 1) = G n t * cst n * (2^96 + 2*n) + G n t * (2^96 + 2*n) := by ring
      have e4 : G n t * cst n * (2^96 + 2*(n+1)) = G n t * cst n * (2^96 + 2*n) + G n t * (2 * cst n) := by ring
      rw [e4]; rw [e3] at e1
      exact le_trans e1 (Nat.add_le_add_left e2 _)
    · simp only [hb, Bool.false_eq_true, if_false]
      calc Gu n t * 2^96 * 2^96 = (Gu n t * 2^96) * 2^96 := by ring
        _ ≤ G n t * (2^96 + 2*n) * 2^96 := Nat.mul_le_mul_right _ ih
        _ ≤ G n t * (2^96 + 2*(n+1)) * 2^96 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
        _ = _ := by ring


/-- FD upper (positive side), exponent form: (pch t 18 / 2^96)^2 ≤ 1.0001^t, i.e. 2^32·F t ≤ 2^96 s^t. -/
theorem pch_cert (t : Nat) (ht : t ≤ 443636) : pch t 18 ^ 2 * 10000^t ≤ 10001^t * 2^192 := by
  have h1 : pch t 18 * 2^(96*18) ≤ G 19 t := pch_G t 18
  have h2 := G_cert 19 t (le_refl _)
  rw [Nat.mod_eq_of_lt (by norm_num; omega)] at h2
  have hK : 0 < (2^(96*18))^2 := by positivity
  apply Nat.le_of_mul_le_mul_right _ hK
  calc pch t 18 ^ 2 * 10000^t * (2^(96*18))^2 = (pch t 18 * 2^(96*18))^2 * 10000^t := by ring
    _ ≤ G 19 t ^ 2 * 10000^t := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 2)
    _ ≤ 10001^t * 2^(192*19) := h2
    _ = 10001^t * 2^192 * (2^(96*18))^2 := by rw [← pow_mul, Nat.mul_assoc, ← pow_add]


/-- FD lower (positive side), exponent form: 1.0001^t (1-18/2^96)^2 ≤ (pch t 18/2^96)^2 (1+38/2^96)^2. -/
theorem pch_cert_lo (t : Nat) (ht : t ≤ 443636) :
    10001^t * 2^192 * (2^96 - 18)^2 ≤ pch t 18 ^ 2 * 10000^t * (2^96 + 38)^2 := by
  have h0 : G 19 t * 2^96 ≤ pch t 18 * 2^(96*18) * 2^96 + 18 * G 19 t := pch_low t 18
  have hA : G 19 t * (2^96 - 18) ≤ pch t 18 * 2^(96*18) * 2^96 := by
    rw [Nat.mul_sub, tsub_le_iff_right, Nat.mul_comm (G 19 t) 18]; exact h0
  have hB : Gu 19 t * 2^96 ≤ G 19 t * (2^96 + 38) := Gu_le 19 t (le_refl _)
  have hC := Gu_cert 19 t (le_refl _)
  rw [Nat.mod_eq_of_lt (by norm_num; omega)] at hC
  rw [show 2^(192*19) = 2^192 * (2^(96*18))^2 by rw [← pow_mul, ← pow_add]] at hC
  have hK : 0 < 2^192 * (2^(96*18))^2 := by positivity
  apply Nat.le_of_mul_le_mul_right _ hK
  generalize 2^96 - 18 = L at hA ⊢
  generalize 2^(96*18) = K at hA hC ⊢
  calc 10001^t * 2^192 * L^2 * (2^192 * K^2) = (10001^t * (2^192 * K^2)) * (2^192 * L^2) := by ring
    _ ≤ (Gu 19 t ^ 2 * 10000^t) * (2^192 * L^2) := Nat.mul_le_mul_right _ hC
    _ = (Gu 19 t * 2^96)^2 * L^2 * 10000^t := by ring
    _ ≤ (G 19 t * (2^96 + 38))^2 * L^2 * 10000^t :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hB 2))
    _ = (G 19 t * L)^2 * (2^96 + 38)^2 * 10000^t := by ring
    _ ≤ (pch t 18 * K * 2^96)^2 * (2^96 + 38)^2 * 10000^t :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hA 2))
    _ = pch t 18 ^ 2 * 10000^t * (2^96 + 38)^2 * (2^192 * K^2) := by ring

end LDProof
open Aeneas Aeneas.Std Result
open orca_whirlpool_math
namespace LDProof

theorem dst_cert : ∀ n < 19, dst n ^ 2 * 10001^(2^n) ≤ 10000^(2^n) * 2^128 := by decide +kernel
theorem dst_cert_lo : ∀ n < 19, 10000^(2^n) * 2^128 ≤ (dst n + 1) ^ 2 * 10001^(2^n) := by decide +kernel
theorem dst_ge : ∀ n < 19, 2^45 ≤ dst n := by decide

theorem H_cert (n t : Nat) (hn : n ≤ 19) :
    H n t ^ 2 * 10001^(t % 2^n) ≤ 10000^(t % 2^n) * 2^(128*n) := by
  induction n with
  | zero => simp [H, Nat.mod_one]
  | succ n ih =>
    have ih := ih (by omega)
    simp only [H]
    rw [mod_split, show 128*(n+1) = 128*n + 128 by ring, pow_add, pow_add, pow_add]
    by_cases hb : t.testBit n = true
    · simp only [hb, if_true]
      have hc := dst_cert n (by omega)
      calc (H n t * dst n)^2 * (10001^(t % 2^n) * 10001^(2^n))
          = (H n t ^2 * 10001^(t % 2^n)) * (dst n ^ 2 * 10001^(2^n)) := by ring
        _ ≤ (10000^(t % 2^n) * 2^(128*n)) * (10000^(2^n) * 2^128) := Nat.mul_le_mul ih hc
        _ = _ := by ring
    · simp only [hb, Bool.false_eq_true, if_false, pow_zero, Nat.mul_one]
      calc (H n t * 2^64)^2 * 10001^(t % 2^n) = (H n t ^2 * 10001^(t % 2^n)) * 2^128 := by ring
        _ ≤ (10000^(t % 2^n) * 2^(128*n)) * 2^128 := Nat.mul_le_mul_right _ ih
        _ = _ := by ring

def Hu : Nat → Nat → Nat
  | 0, _ => 1
  | n+1, t => Hu n t * (if t.testBit n then dst n + 1 else 2^64)

theorem Hu_cert (n t : Nat) (hn : n ≤ 19) :
    10000^(t % 2^n) * 2^(128*n) ≤ Hu n t ^ 2 * 10001^(t % 2^n) := by
  induction n with
  | zero => simp [Hu, Nat.mod_one]
  | succ n ih =>
    have ih := ih (by omega)
    simp only [Hu]
    rw [mod_split, show 128*(n+1) = 128*n + 128 by ring, pow_add, pow_add, pow_add]
    by_cases hb : t.testBit n = true
    · simp only [hb, if_true]
      have hc := dst_cert_lo n (by omega)
      calc (10000^(t % 2^n) * 10000^(2^n)) * (2^(128*n) * 2^128)
          = (10000^(t % 2^n) * 2^(128*n)) * (10000^(2^n) * 2^128) := by ring
        _ ≤ (Hu n t ^2 * 10001^(t % 2^n)) * ((dst n + 1) ^ 2 * 10001^(2^n)) := Nat.mul_le_mul ih hc
        _ = _ := by ring
    · simp only [hb, Bool.false_eq_true, if_false, pow_zero, Nat.mul_one]
      calc 10000^(t % 2^n) * (2^(128*n) * 2^128) = (10000^(t % 2^n) * 2^(128*n)) * 2^128 := by ring
        _ ≤ (Hu n t ^2 * 10001^(t % 2^n)) * 2^128 := Nat.mul_le_mul_right _ ih
        _ = _ := by ring

theorem Hu_le (n t : Nat) (hn : n ≤ 19) : Hu n t * 2^45 ≤ H n t * (2^45 + 2*n) := by
  induction n with
  | zero => simp [Hu, H]
  | succ n ih =>
    have ih := ih (by omega)
    simp only [Hu, H]
    by_cases hb : t.testBit n = true
    · simp only [hb, if_true]
      have hc := dst_ge n (by omega)
      have e1 : Hu n t * (dst n + 1) * 2^45 ≤ H n t * (2^45 + 2*n) * (dst n + 1) := by
        calc Hu n t * (dst n + 1) * 2^45 = (Hu n t * 2^45) * (dst n + 1) := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ ih
      have e2 : H n t * (2^45 + 2*n) ≤ H n t * (2 * dst n) := Nat.mul_le_mul_left _ (by omega)
      have e3 : H n t * (2^45 + 2*n) * (dst n + 1) = H n t * dst n * (2^45 + 2*n) + H n t * (2^45 + 2*n) := by ring
      have e4 : H n t * dst n * (2^45 + 2*(n+1)) = H n t * dst n * (2^45 + 2*n) + H n t * (2 * dst n) := by ring
      rw [e4]; rw [e3] at e1
      exact le_trans e1 (Nat.add_le_add_left e2 _)
    · simp only [hb, Bool.false_eq_true, if_false]
      calc Hu n t * 2^64 * 2^45 = (Hu n t * 2^45) * 2^64 := by ring
        _ ≤ H n t * (2^45 + 2*n) * 2^64 := Nat.mul_le_mul_right _ ih
        _ ≤ H n t * (2^45 + 2*(n+1)) * 2^64 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
        _ = _ := by ring

/-- FD upper (negative side): (nch a 18 / 2^64)^2 ≤ 1.0001^(-a). -/
theorem nch_cert (a : Nat) (ha : a ≤ 443636) : nch a 18 ^ 2 * 10001^a ≤ 10000^a * 2^128 := by
  have h1 : nch a 18 * 2^(64*18) ≤ H 19 a := nch_up a 18
  have h2 := H_cert 19 a (le_refl _)
  rw [Nat.mod_eq_of_lt (by norm_num; omega)] at h2
  have hK : 0 < (2^(64*18))^2 := by positivity
  apply Nat.le_of_mul_le_mul_right _ hK
  calc nch a 18 ^ 2 * 10001^a * (2^(64*18))^2 = (nch a 18 * 2^(64*18))^2 * 10001^a := by ring
    _ ≤ H 19 a ^ 2 * 10001^a := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 2)
    _ ≤ 10000^a * 2^(128*19) := h2
    _ = 10000^a * 2^128 * (2^(64*18))^2 := by rw [← pow_mul, Nat.mul_assoc, ← pow_add]

/-- FD lower (negative side): 1.0001^(-a) · 2^90 ≤ ((nch a 18 + 18)/2^64)^2 (2^45+38)^2 [scaled]. -/
theorem nch_cert_lo (a : Nat) (ha : a ≤ 443636) :
    10000^a * 2^128 * 2^90 ≤ (nch a 18 + 18) ^ 2 * 10001^a * (2^45 + 38)^2 := by
  have hA : H 19 a ≤ (nch a 18 + 18) * 2^(64*18) := nch_low a 18
  have hB : Hu 19 a * 2^45 ≤ H 19 a * (2^45 + 38) := Hu_le 19 a (le_refl _)
  have hC := Hu_cert 19 a (le_refl _)
  rw [Nat.mod_eq_of_lt (by norm_num; omega)] at hC
  rw [show 2^(128*19) = 2^128 * (2^(64*18))^2 by rw [← pow_mul, ← pow_add]] at hC
  have hK : 0 < (2^(64*18))^2 := by positivity
  apply Nat.le_of_mul_le_mul_right _ hK
  generalize 2^(64*18) = K at hA hC ⊢
  calc 10000^a * 2^128 * 2^90 * K^2 = (10000^a * (2^128 * K^2)) * 2^90 := by ring
    _ ≤ (Hu 19 a ^ 2 * 10001^a) * 2^90 := Nat.mul_le_mul_right _ hC
    _ = (Hu 19 a * 2^45)^2 * 10001^a := by ring
    _ ≤ (H 19 a * (2^45 + 38))^2 * 10001^a := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hB 2)
    _ = H 19 a ^ 2 * (2^45 + 38)^2 * 10001^a := by ring
    _ ≤ ((nch a 18 + 18) * K)^2 * (2^45 + 38)^2 * 10001^a :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hA 2))
    _ = (nch a 18 + 18) ^ 2 * 10001^a * (2^45 + 38)^2 * K^2 := by ring

end LDProof

namespace LDProof
/-- log certificate: log2(1.0001) > 468/3244091 (rel. error 3.8e-10; kernel GMP, ~1 s). -/
theorem lg_lo : 2^468 * 10000^3244091 < 10001^3244091 := by decide +kernel
/-- log certificate: log2(1.0001) < 479/3320341 (rel. error 2.6e-10). -/
theorem lg_hi : 10001^3320341 < 2^479 * 10000^3320341 := by decide +kernel
end LDProof
-- OrcaTickFC.lean (2026-12-14 b-032 drill): FL (log2 loop error bound, exponent form), log bounds for p, slack certificates,
-- exponent→linear lemmas and FC. Append AFTER OrcaTick.lean + OrcaTickPos.lean (uses lg_lo/lg_hi, pch_cert*, nch_cert*, F).
open Aeneas Aeneas.Std Result
open orca_whirlpool_math
namespace LDProof

/-- Integer bits of the log2 loop (n steps remaining), MSB first. -/
def Bn : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, r => (r * r / 2^127) * 2^n + Bn n (r * r / 2^(63 + r * r / 2^127))

theorem lgP_Bn (n : Nat) : ∀ f r, lgP n (2^(49+n)) f r = f + 2^50 * Bn n r := by
  induction n with
  | zero => intro f r; simp [lgP, Bn]
  | succ n ih =>
    intro f r
    have e : 2^(49+(n+1)) / 2 = 2^(49+n) := by
      rw [show 49+(n+1) = (49+n)+1 by omega, pow_succ]; simp
    rw [lgP, e, ih, Bn]
    have e2 : (2:Nat)^(49+(n+1)) = 2^50 * 2^n := by
      rw [← pow_add]; congr 1; omega
    rw [e2]; ring

theorem pow_two_succ (a n : Nat) : a^(2^(n+1)) = (a*a)^(2^n) := by
  rw [pow_succ', pow_mul, sq]

/-- FL lower: truncation only lowers r, so the bits are a lower bound of log2. -/
theorem FL1 (n : Nat) : ∀ r, 2^63 ≤ r → r < 2^64 → 2^(Bn n r) * (2^63)^(2^n) ≤ r^(2^n) := by
  induction n with
  | zero => intro r h1 _; simp [Bn]; exact h1
  | succ n ih =>
    intro r h1 h2
    obtain ⟨n1, n2, n3⟩ := norm_step r h1 h2
    generalize hb : r * r / 2^127 = b at n1 n2 n3
    have hB : Bn (n+1) r = b * 2^n + Bn n (r * r / 2^(63 + b)) := by rw [Bn, hb]
    generalize hr' : r * r / 2^(63 + b) = r' at n2 n3 hB
    have hq : r' * 2^(63+b) ≤ r * r := by rw [← hr']; exact Nat.div_mul_le_self _ _
    have h1' := Nat.pow_le_pow_left hq (2^n)
    have k1 : (r' * 2^(63+b))^(2^n) = r'^(2^n) * ((2^63)^(2^n) * (2^b)^(2^n)) := by
      rw [pow_add, mul_pow, mul_pow]
    rw [k1] at h1'
    have ih' := ih r' n2 n3
    rw [pow_two_succ r n, hB]
    have e1 : (2:Nat)^(b * 2^n + Bn n r') = (2^b)^(2^n) * 2^(Bn n r') := by rw [pow_add, pow_mul]
    have e2 : ((2:Nat)^63)^(2^(n+1)) = (2^63)^(2^n) * (2^63)^(2^n) := by
      rw [pow_two_succ, mul_pow]
    rw [e1, e2]
    generalize (2:Nat)^(Bn n r') = A at *
    generalize ((2:Nat)^63)^(2^n) = X at *
    generalize ((2:Nat)^b)^(2^n) = Y at *
    generalize r'^(2^n) = R at *
    generalize (r*r)^(2^n) = Q at *
    calc Y * A * (X * X) = (A * X) * (X * Y) := by ring
      _ ≤ R * (X * Y) := Nat.mul_le_mul_right _ ih'
      _ = R * (X * Y) := by ring
      _ ≤ Q := h1'

/-- FL upper: r^(2^n) < 2^(Bn+1) * (2^63+1)^(2^n). -/
theorem FL2 (n : Nat) : ∀ r, 2^63 ≤ r → r < 2^64 → r^(2^n) < 2^(Bn n r + 1) * (2^63+1)^(2^n) := by
  induction n with
  | zero => intro r _ h2; simp [Bn]; omega
  | succ n ih =>
    intro r h1 h2
    obtain ⟨n1, n2, n3⟩ := norm_step r h1 h2
    generalize hb : r * r / 2^127 = b at n1 n2 n3
    have hB : Bn (n+1) r = b * 2^n + Bn n (r * r / 2^(63 + b)) := by rw [Bn, hb]
    have hq : r * r < (r * r / 2^(63+b) + 1) * 2^(63+b) := by
      calc r * r < 2^(63+b) * (r * r / 2^(63+b) + 1) := Nat.lt_mul_div_succ _ (by positivity)
        _ = _ := Nat.mul_comm _ _
    generalize hr' : r * r / 2^(63 + b) = r' at n2 n3 hB hq
    have h1' := Nat.pow_lt_pow_left hq (by positivity : 2^n ≠ 0)
    have k1 : ((r'+1) * 2^(63+b))^(2^n) = (r'+1)^(2^n) * ((2^63)^(2^n) * (2^b)^(2^n)) := by
      rw [pow_add, mul_pow, mul_pow]
    rw [k1] at h1'
    have h2 : (r'+1) * 2^63 ≤ r' * (2^63+1) := by omega
    have h3 := Nat.pow_le_pow_left h2 (2^n)
    have k3 : ((r'+1) * 2^63)^(2^n) = (r'+1)^(2^n) * (2^63)^(2^n) := mul_pow _ _ _
    have k4 : (r' * (2^63+1))^(2^n) = r'^(2^n) * (2^63+1)^(2^n) := mul_pow _ _ _
    rw [k3, k4] at h3
    have ih' := ih r' n2 n3
    have hX : 0 < ((2:Nat)^63)^(2^n) := by positivity
    have hY : 0 < ((2:Nat)^b)^(2^n) := by positivity
    have hP : 0 < ((2:Nat)^63+1)^(2^n) := by positivity
    rw [pow_two_succ r n, hB]
    have e1 : (2:Nat)^(b * 2^n + Bn n r' + 1) = (2^b)^(2^n) * 2^(Bn n r' + 1) := by
      rw [add_assoc, pow_add, pow_mul]
    have e2 : ((2:Nat)^63+1)^(2^(n+1)) = (2^63+1)^(2^n) * (2^63+1)^(2^n) := by
      rw [pow_two_succ, mul_pow]
    rw [e1, e2]
    generalize (2:Nat)^(Bn n r' + 1) = A at *
    generalize ((2:Nat)^63)^(2^n) = X at *
    generalize ((2:Nat)^63+1)^(2^n) = P at *
    generalize ((2:Nat)^b)^(2^n) = Y at *
    generalize (r'+1)^(2^n) = C at *
    generalize r'^(2^n) = R at *
    generalize (r*r)^(2^n) = Q at *
    apply Nat.lt_of_mul_lt_mul_right (a := X)
    calc Q * X < C * (X * Y) * X := Nat.mul_lt_mul_of_pos_right h1' hX
      _ = (C * X) * (X * Y) := by ring
      _ ≤ (R * P) * (X * Y) := Nat.mul_le_mul_right _ h3
      _ = R * (P * X * Y) := by ring
      _ < (A * P) * (P * X * Y) := Nat.mul_lt_mul_of_pos_right ih' (by positivity)
      _ = Y * A * (P * P) * X := by ring

end LDProof

open Aeneas Aeneas.Std Result
open orca_whirlpool_math
namespace LDProof

theorem lgP14_Bn (r : Nat) : lgP 14 (2^63) 0 r = 2^50 * Bn 14 r := by
  have := lgP_Bn 14 0 r
  rw [show (49:Nat) + 14 = 63 by rfl] at this
  rw [this]; simp

theorem Bn14_lt (r : Nat) (h1 : 2^63 ≤ r) (h2 : r < 2^64) : Bn 14 r < 2^14 := by
  have := (lgP_lt 14 0 r h1 h2).2
  rw [show (49:Nat) + 14 = 63 by rfl, lgP14_Bn] at this
  omega

theorem XP_eq (p : Nat) : XP p = ((Nat.log 2 p : Int) - 64) * 2^32 + 2^18 * (Bn 14 (normP p) : Int) := by
  unfold XP
  rw [lgP14_Bn]
  congr 1
  push_cast
  omega

/-- Pure finishing lemma, lower tick side: log upper bound (via lg_hi) ⇒ LOP ≤ T. -/
theorem FC_lo_lin (N T : Int) (hT1 : -443636 ≤ T) (hT2 : T ≤ 443636)
    (h : 2 * N * 3320341 < 479 * (T + 1) * 2^14) :
    (2^18 * N * 59543866431248 - 184467440737095516) / 2^64 ≤ T := by
  omega

/-- Pure finishing lemma, upper tick side: log lower bound (via lg_lo, slack 100) ⇒ T ≤ HIP. -/
theorem FC_hi_lin (N T : Int) (hT1 : -443636 ≤ T) (hT2 : T ≤ 443636)
    (h : 468 * T * 2^14 ≤ 3244091 * (2 * N + 2) + 100) :
    T ≤ (2^18 * N * 59543866431248 + 15793534762490258745) / 2^64 := by
  omega

/-- Pure finishing lemma: HIP ≤ 443636 from the log upper bound at p ≤ MAX. -/
theorem FC_max_lin (N : Int) (h : 2 * N * 3320341 < 479 * 443636 * 2^14) :
    (2^18 * N * 59543866431248 + 15793534762490258745) / 2^64 ≤ 443636 := by
  omega

end LDProof

open Aeneas Aeneas.Std Result
open orca_whirlpool_math
namespace LDProof

theorem pow_split (a e n : Nat) (h : a ≤ e) : (2:Nat)^(e * 2^n) = (2^a)^(2^n) * (2^(e-a))^(2^n) := by
  rw [← pow_mul, ← pow_mul, ← pow_add, ← Nat.add_mul]; congr 2; omega

/-- log2 lower bound for p (bits of the loop, exponent form). -/
theorem logLo (p n : Nat) (hp : p ≠ 0) :
    2^(Bn n (normP p)) * 2^(Nat.log 2 p * 2^n) ≤ p^(2^n) := by
  have hb := normP_bounds p hp
  have L := FL1 n (normP p) hb.1 hb.2
  generalize Bn n (normP p) = B at L ⊢
  by_cases h : 64 ≤ Nat.log 2 p
  · have hr : normP p * 2^(Nat.log 2 p - 63) ≤ p := by
      unfold normP; rw [if_pos h]; exact Nat.div_mul_le_self _ _
    have h2 := Nat.pow_le_pow_left hr (2^n)
    rw [mul_pow] at h2
    rw [pow_split 63 _ n (by omega)]
    generalize ((2:Nat)^63)^(2^n) = X at *
    generalize ((2:Nat)^(Nat.log 2 p - 63))^(2^n) = Y at *
    generalize (normP p)^(2^n) = R at *
    calc 2^B * (X * Y) = (2^B * X) * Y := by ring
      _ ≤ R * Y := Nat.mul_le_mul_right _ L
      _ ≤ p^(2^n) := h2
  · have hr : normP p = p * 2^(63 - Nat.log 2 p) := by unfold normP; rw [if_neg h]
    have e1 : ((2:Nat)^63)^(2^n) = (2^(Nat.log 2 p))^(2^n) * (2^(63 - Nat.log 2 p))^(2^n) := by
      rw [← pow_mul, pow_split (Nat.log 2 p) 63 n (by omega)]
    rw [hr, mul_pow, e1] at L
    have hZ : 0 < ((2:Nat)^(63 - Nat.log 2 p))^(2^n) := by positivity
    rw [show (2:Nat)^(Nat.log 2 p * 2^n) = (2^(Nat.log 2 p))^(2^n) by rw [pow_mul]]
    generalize ((2:Nat)^(Nat.log 2 p))^(2^n) = X at *
    generalize ((2:Nat)^(63 - Nat.log 2 p))^(2^n) = Z at *
    apply Nat.le_of_mul_le_mul_right (c := Z) _ hZ
    calc 2^B * X * Z = 2^B * (X * Z) := by ring
      _ ≤ _ := L

/-- log2 upper bound for p (exponent form, slack (1+2^-63)^(2^(n+1))). -/
theorem logHi (p n : Nat) (hp : p ≠ 0) :
    p^(2^n) * (2^63)^(2^(n+1)) < 2^(Bn n (normP p) + 1) * 2^(Nat.log 2 p * 2^n) * (2^63+1)^(2^(n+1)) := by
  have hb := normP_bounds p hp
  have L := FL2 n (normP p) hb.1 hb.2
  have hsq : ((2:Nat)^63)^(2^(n+1)) = (2^63)^(2^n) * (2^63)^(2^n) := by rw [pow_two_succ, mul_pow]
  have hsq' : ((2:Nat)^63+1)^(2^(n+1)) = (2^63+1)^(2^n) * (2^63+1)^(2^n) := by rw [pow_two_succ, mul_pow]
  have hP1 : ((2:Nat)^63)^(2^n) ≤ (2^63+1)^(2^n) := Nat.pow_le_pow_left (by omega) _
  rw [hsq, hsq']
  generalize Bn n (normP p) + 1 = B at L ⊢
  by_cases h : 64 ≤ Nat.log 2 p
  · have hr : p < (normP p + 1) * 2^(Nat.log 2 p - 63) := by
      unfold normP; rw [if_pos h]
      calc p < 2^(Nat.log 2 p - 63) * (p / 2^(Nat.log 2 p - 63) + 1) := Nat.lt_mul_div_succ _ (by positivity)
        _ = _ := Nat.mul_comm _ _
    have h2 := Nat.pow_lt_pow_left hr (by positivity : 2^n ≠ 0)
    rw [mul_pow] at h2
    have h3 : (normP p + 1) * 2^63 ≤ normP p * (2^63+1) := by omega
    have h4 := Nat.pow_le_pow_left h3 (2^n)
    rw [mul_pow, mul_pow] at h4
    rw [pow_split 63 _ n (by omega)]
    have hX : 0 < ((2:Nat)^63)^(2^n) := by positivity
    have hY : 0 < ((2:Nat)^(Nat.log 2 p - 63))^(2^n) := by positivity
    generalize ((2:Nat)^63)^(2^n) = X at *
    generalize ((2:Nat)^63+1)^(2^n) = P at *
    generalize ((2:Nat)^(Nat.log 2 p - 63))^(2^n) = Y at *
    generalize (normP p + 1)^(2^n) = C at *
    generalize (normP p)^(2^n) = R at *
    generalize p^(2^n) = Q at *
    calc Q * (X * X) < (C * Y) * (X * X) := Nat.mul_lt_mul_of_pos_right h2 (by positivity)
      _ = (C * X) * (X * Y) := by ring
      _ ≤ (R * P) * (X * Y) := Nat.mul_le_mul_right _ h4
      _ = R * (P * X * Y) := by ring
      _ ≤ (2^B * P) * (P * X * Y) := Nat.mul_le_mul_right _ (Nat.le_of_lt L)
      _ = 2^B * (X * Y) * (P * P) := by ring
  · have hr : normP p = p * 2^(63 - Nat.log 2 p) := by unfold normP; rw [if_neg h]
    rw [hr, mul_pow] at L
    have e1 : ((2:Nat)^63)^(2^n) = (2^(Nat.log 2 p))^(2^n) * (2^(63 - Nat.log 2 p))^(2^n) := by
      rw [← pow_mul, pow_split (Nat.log 2 p) 63 n (by omega)]
    rw [show (2:Nat)^(Nat.log 2 p * 2^n) = (2^(Nat.log 2 p))^(2^n) by rw [pow_mul], e1]
    have hZ : 0 < ((2:Nat)^(63 - Nat.log 2 p))^(2^n) := by positivity
    have hE : 0 < ((2:Nat)^(Nat.log 2 p))^(2^n) := by positivity
    rw [e1] at hP1
    generalize ((2:Nat)^63+1)^(2^n) = P at *
    generalize ((2:Nat)^(Nat.log 2 p))^(2^n) = E at *
    generalize ((2:Nat)^(63 - Nat.log 2 p))^(2^n) = Z at *
    generalize p^(2^n) = Q at *
    calc Q * (E * Z * (E * Z)) = (Q * Z) * (E * (E * Z)) := by ring
      _ < (2^B * P) * (E * (E * Z)) := Nat.mul_lt_mul_of_pos_right L (by positivity)
      _ = 2^B * E * P * (E * Z) := by ring
      _ ≤ 2^B * E * P * P := Nat.mul_le_mul_left _ hP1
      _ = 2^B * E * (P * P) := by ring

end LDProof

open Aeneas Aeneas.Std Result
open orca_whirlpool_math
namespace LDProof

/-- exponent comparison from a strict power inequality of 2-powers. -/
theorem two_pow_lt (x y : Nat) (h : 2^x < 2^y) : x < y := by
  by_contra hc
  have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_of_not_lt hc)
  omega

/-- Generic "exponent form → linear" (log2(1.0001) > a/c side) with a slack factor ((2^12+1)/2^12)^j. -/
theorem exp_low_gen (a c k X M j : Nat) (hlg : 2^a * 10000^c < 10001^c) (hs0 : (2^12+1)^c < 2^k * 4096^c)
    (h : 10001^M * 2^(12*j) < 2^X * 10000^M * (2^12+1)^j) : a * M < c * X + k * j := by
  have hc : c ≠ 0 := by
    rintro rfl; simp at hlg
  have hs : (2^12+1)^c < 2^(12*c+k) := by
    have e : (2:Nat)^(12*c+k) = 2^k * 4096^c := by
      rw [pow_add, pow_mul, mul_comm]; norm_num
    rw [e]; exact hs0
  have h1 := Nat.pow_lt_pow_left h hc
  have h2 : (2^a * 10000^c)^M ≤ (10001^c)^M := Nat.pow_le_pow_left hlg.le M
  have h3 := Nat.pow_le_pow_left hs.le j
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at h1
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h2
  rw [← pow_mul, ← pow_mul] at h3
  rw [show M * c = c * M by ring, show j * c = c * j by ring, show 12 * j * c = 12 * c * j by ring] at h1
  rw [show a * M = a * M by rfl] at h2
  have hB : 0 < (10000:Nat)^(c*M) := by positivity
  generalize (10001:Nat)^(c*M) = A at *
  generalize (10000:Nat)^(c*M) = Bq at *
  generalize ((2:Nat)^12+1)^(c*j) = S at *
  have key : 2^(a*M + 12*c*j) * Bq < 2^(X*c + (12*c+k)*j) * Bq := by
    rw [pow_add, pow_add]
    calc 2^(a*M) * 2^(12*c*j) * Bq = (2^(a*M) * Bq) * 2^(12*c*j) := by ring
      _ ≤ A * 2^(12*c*j) := Nat.mul_le_mul_right _ h2
      _ < 2^(X*c) * Bq * S := h1
      _ ≤ 2^(X*c) * Bq * 2^((12*c+k)*j) := Nat.mul_le_mul_left _ h3
      _ = 2^(X*c) * 2^((12*c+k)*j) * Bq := by ring
  have := two_pow_lt _ _ (Nat.lt_of_mul_lt_mul_right key)
  nlinarith

/-- Generic "exponent form → linear" (log2(1.0001) < a/c side) with slack. -/
theorem exp_up_gen (a c k X M j : Nat) (hc : c ≠ 0) (hlg : 10001^c < 2^a * 10000^c) (hs0 : (2^12+1)^c < 2^k * 4096^c)
    (h : 2^X * 10000^M * 2^(12*j) < 10001^M * (2^12+1)^j) : c * X < a * M + k * j := by
  have hs : (2^12+1)^c < 2^(12*c+k) := by
    have e : (2:Nat)^(12*c+k) = 2^k * 4096^c := by
      rw [pow_add, pow_mul, mul_comm]; norm_num
    rw [e]; exact hs0
  have h1 := Nat.pow_lt_pow_left h hc
  have h2 : (10001^c)^M ≤ (2^a * 10000^c)^M := Nat.pow_le_pow_left hlg.le M
  have h3 := Nat.pow_le_pow_left hs.le j
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at h1
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h2
  rw [← pow_mul, ← pow_mul] at h3
  rw [show M * c = c * M by ring, show j * c = c * j by ring, show 12 * j * c = 12 * c * j by ring] at h1
  have hB : 0 < (10000:Nat)^(c*M) := by positivity
  generalize (10001:Nat)^(c*M) = A at *
  generalize (10000:Nat)^(c*M) = Bq at *
  generalize ((2:Nat)^12+1)^(c*j) = S at *
  have key : 2^(X*c + 12*c*j) * Bq < 2^(a*M + (12*c+k)*j) * Bq := by
    rw [pow_add, pow_add]
    calc 2^(X*c) * 2^(12*c*j) * Bq = 2^(X*c) * Bq * 2^(12*c*j) := by ring
      _ < A * S := h1
      _ ≤ (2^(a*M) * Bq) * S := Nat.mul_le_mul_right _ h2
      _ ≤ (2^(a*M) * Bq) * 2^((12*c+k)*j) := Nat.mul_le_mul_left _ h3
      _ = 2^(a*M) * 2^((12*c+k)*j) * Bq := by ring
  have := two_pow_lt _ _ (Nat.lt_of_mul_lt_mul_right key)
  nlinarith

end LDProof

namespace LDProof

theorem sl_lo : (2^12+1)^3244091 < 2^1143 * 4096^3244091 := by decide +kernel
theorem sl_hi : (2^12+1)^3320341 < 2^1170 * 4096^3320341 := by decide +kernel
theorem sl_p : ((2^32+1)^(2^14))^2 * 2^12 ≤ ((2^32)^(2^14))^2 * (2^12+1) := by decide +kernel
theorem sl_p18 : ((2^32+18)^(2^14))^2 * 2^12 ≤ ((2^32)^(2^14))^2 * (2^12+1) := by decide +kernel
theorem sl_63 : ((2^63+1)^(2^14))^4 * 2^12 ≤ ((2^63)^(2^14))^4 * (2^12+1) := by decide +kernel
theorem sl_96 : ((2^96+38)^(2^14))^2 * 2^12 ≤ ((2^96-18)^(2^14))^2 * (2^12+1) := by decide +kernel
theorem sl_45 : ((2^45+38)^(2^14))^2 * 2^12 ≤ ((2^45)^(2^14))^2 * (2^12+1) := by decide +kernel

end LDProof

open Aeneas Aeneas.Std Result
open orca_whirlpool_math
namespace LDProof

/-- positive side, upper log bound in exponent form: p < F t ⇒ (p/2^64)^2 < 1.0001^t, raised to 2^n,
    with p^(2^n) bounded below by the loop bits. -/
theorem up_pos_exp (p t n : Nat) (hp : p ≠ 0) (ht : t ≤ 443636) (hlt : p < spPos t) :
    2^(2*Bn n (normP p) + 2*(Nat.log 2 p * 2^n)) * 10000^(t*2^n) < 10001^(t*2^n) * (2^128)^(2^n) := by
  have hpch : (p+1)*2^32 ≤ pch t 18 := by
    unfold spPos at hlt; exact (Nat.le_div_iff_mul_le (by positivity)).1 hlt
  have hc := pch_cert t ht
  have h1 : (p*2^32)^2 < (pch t 18)^2 := Nat.pow_lt_pow_left (by omega) (by norm_num)
  have h2 : p^2 * 10000^t < 10001^t * 2^128 := by
    have hT : 0 < (10000:Nat)^t := by positivity
    apply Nat.lt_of_mul_lt_mul_right (a := 2^64)
    calc p^2 * 10000^t * 2^64 = (p*2^32)^2 * 10000^t := by ring
      _ < (pch t 18)^2 * 10000^t := Nat.mul_lt_mul_of_pos_right h1 hT
      _ ≤ 10001^t * 2^192 := hc
      _ = 10001^t * 2^128 * 2^64 := by ring
  have h3 := Nat.pow_lt_pow_left h2 (by positivity : 2^n ≠ 0)
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, show 2 * 2^n = 2^n * 2 by ring, pow_mul] at h3
  have L := Nat.pow_le_pow_left (logLo p n hp) 2
  have e1 : (2:Nat)^(2*Bn n (normP p) + 2*(Nat.log 2 p * 2^n)) = (2^(Bn n (normP p)) * 2^(Nat.log 2 p * 2^n))^2 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  rw [e1]
  generalize (2^(Bn n (normP p)) * 2^(Nat.log 2 p * 2^n))^2 = A at *
  generalize (p^(2^n))^2 = Q at *
  calc A * 10000^(t*2^n) ≤ Q * 10000^(t*2^n) := Nat.mul_le_mul_right _ L
    _ < _ := h3

end LDProof

namespace LDProof

theorem up_pos_lin (p t : Nat) (hp : p ≠ 0) (ht : t ≤ 443636) (hlt : p < spPos t) :
    2 * (((Nat.log 2 p : Int) - 64) * 2^14 + (Bn 14 (normP p) : Int)) * 3320341 < 479 * (t : Int) * 2^14 := by
  have h := up_pos_exp p t 14 hp ht hlt
  generalize Bn 14 (normP p) = B at h ⊢
  generalize Nat.log 2 p = e at h ⊢
  by_cases hX : 128 * 2^14 ≤ 2*B + 2*(e * 2^14)
  · have ee : 2*B + 2*(e * 2^14) = (2*B + 2*(e * 2^14) - 128 * 2^14) + 128 * 2^14 := by omega
    rw [ee, pow_add, pow_mul] at h
    generalize 2*B + 2*(e * 2^14) - 128 * 2^14 = X at h ee
    have hK : 0 < ((2:Nat)^128)^(2^14) := by positivity
    have h' : 2^X * 10000^(t*2^14) * 2^(12*0) < 10001^(t*2^14) * (2^12+1)^0 := by
      apply Nat.lt_of_mul_lt_mul_right (a := ((2:Nat)^128)^(2^14))
      calc 2^X * 10000^(t*2^14) * 2^(12*0) * ((2:Nat)^128)^(2^14)
          = 2^X * ((2:Nat)^128)^(2^14) * 10000^(t*2^14) := by ring
        _ < _ := h
        _ = _ := by ring
    have := exp_up_gen 479 3320341 1170 X (t*2^14) 0 (by norm_num) lg_hi sl_hi h'
    omega
  · omega

end LDProof

open Aeneas Aeneas.Std Result
open orca_whirlpool_math
namespace LDProof

/-- positive side, lower log bound in exponent form (F t ≤ p, p ≥ 2^32). -/
theorem lo_pos_exp (p t n : Nat) (hp : 2^32 ≤ p) (ht : t ≤ 443636) (hle : spPos t ≤ p) :
    10001^(t*2^n) * (2^128)^(2^n) * ((2^96-18)^(2^n))^2 * ((2^32)^(2^n))^2 * ((2^63)^(2^n))^4 <
    (2^(Bn n (normP p) + 1) * 2^(Nat.log 2 p * 2^n))^2 * 10000^(t*2^n) * ((2^96+38)^(2^n))^2 *
      ((2^32+1)^(2^n))^2 * ((2^63+1)^(2^n))^4 := by
  have hq : (p+1)*2^32 ≤ p*(2^32+1) := by omega
  have hpch : pch t 18 < (p+1)*2^32 := by
    unfold spPos at hle; exact (Nat.div_lt_iff_lt_mul (by positivity)).1 (by omega)
  have hc := pch_cert_lo t ht
  have h1 : (pch t 18)^2 < ((p+1)*2^32)^2 := Nat.pow_lt_pow_left hpch (by norm_num)
  have h2 : 10001^t * 2^128 * (2^96-18)^2 < (p+1)^2 * 10000^t * (2^96+38)^2 := by
    have hT : 0 < (10000:Nat)^t * (2^96+38)^2 := by positivity
    apply Nat.lt_of_mul_lt_mul_right (a := 2^64)
    calc 10001^t * 2^128 * (2^96-18)^2 * 2^64 = 10001^t * 2^192 * (2^96-18)^2 := by ring
      _ ≤ (pch t 18)^2 * 10000^t * (2^96+38)^2 := hc
      _ = (pch t 18)^2 * (10000^t * (2^96+38)^2) := by ring
      _ < ((p+1)*2^32)^2 * (10000^t * (2^96+38)^2) := Nat.mul_lt_mul_of_pos_right h1 hT
      _ = (p+1)^2 * 10000^t * (2^96+38)^2 * 2^64 := by ring
  have f1 := Nat.pow_lt_pow_left h2 (by positivity : 2^n ≠ 0)
  have k1 : ((10001:Nat)^t * 2^128 * (2^96-18)^2)^(2^n) = 10001^(t*2^n) * (2^128)^(2^n) * ((2^96-18)^(2^n))^2 := by
    rw [mul_pow, mul_pow, ← pow_mul, pow_right_comm _ 2]
  have k2 : ((p+1)^2 * (10000:Nat)^t * (2^96+38)^2)^(2^n) = ((p+1)^(2^n))^2 * 10000^(t*2^n) * ((2^96+38)^(2^n))^2 := by
    rw [mul_pow, mul_pow, pow_right_comm (p+1) 2, pow_right_comm (2^96+38) 2, pow_mul 10000 t]
  rw [k1, k2] at f1
  have f2 := Nat.pow_le_pow_left hq (2^n)
  rw [mul_pow, mul_pow] at f2
  have f3 := logHi p n (by omega)
  rw [pow_two_succ, mul_pow, pow_two_succ (2^63+1), mul_pow] at f3
  rw [show (2:Nat)^128 = (2^128) by rfl]
  have hZ : 0 < ((2:Nat)^32)^(2^n) := by positivity
  have hY : 0 < ((2:Nat)^63)^(2^n) := by positivity
  generalize (10001:Nat)^(t*2^n) = A1 at *
  generalize (10000:Nat)^(t*2^n) = A0 at *
  generalize ((2:Nat)^128)^(2^n) = K at *
  generalize ((2:Nat)^96-18)^(2^n) = Wn at *
  generalize ((2:Nat)^96+38)^(2^n) = Vn at *
  generalize (p+1)^(2^n) = Pp at *
  generalize p^(2^n) = P at *
  generalize ((2:Nat)^32)^(2^n) = Z at *
  generalize ((2:Nat)^32+1)^(2^n) = Z1 at *
  generalize ((2:Nat)^63)^(2^n) = Y at *
  generalize ((2:Nat)^63+1)^(2^n) = Y1 at *
  generalize (2:Nat)^(Bn n (normP p) + 1) * 2^(Nat.log 2 p * 2^n) = Ee at *
  have f2' : (Pp*Z)^2 ≤ (P*Z1)^2 := Nat.pow_le_pow_left f2 2
  have f3' : (P*(Y*Y))^2 ≤ (Ee*(Y1*Y1))^2 := Nat.pow_le_pow_left f3.le 2
  calc A1 * K * Wn^2 * Z^2 * Y^4 = (A1 * K * Wn^2) * (Z^2 * Y^4) := by ring
    _ < (Pp^2 * A0 * Vn^2) * (Z^2 * Y^4) := Nat.mul_lt_mul_of_pos_right f1 (by positivity)
    _ = (Pp*Z)^2 * (A0 * Vn^2 * Y^4) := by ring
    _ ≤ (P*Z1)^2 * (A0 * Vn^2 * Y^4) := Nat.mul_le_mul_right _ f2'
    _ = (P*(Y*Y))^2 * (A0 * Vn^2 * Z1^2) := by ring
    _ ≤ (Ee*(Y1*Y1))^2 * (A0 * Vn^2 * Z1^2) := Nat.mul_le_mul_right _ f3'
    _ = Ee^2 * A0 * Vn^2 * Z1^2 * Y1^4 := by ring

end LDProof

namespace LDProof

theorem lo_pos_lin_gen (p t n : Nat) (hp : 2^32 ≤ p) (ht : t ≤ 443636) (hle : spPos t ≤ p)
    (sv : ((2^96+38)^(2^n))^2 * 2^12 ≤ ((2^96-18)^(2^n))^2 * (2^12+1))
    (sz : ((2^32+1)^(2^n))^2 * 2^12 ≤ ((2^32)^(2^n))^2 * (2^12+1))
    (sy : ((2^63+1)^(2^n))^4 * 2^12 ≤ ((2^63)^(2^n))^4 * (2^12+1)) :
    468 * (t : Int) * 2^n < 3244091 * (2 * (((Nat.log 2 p : Int) - 64) * 2^n + (Bn n (normP p) : Int)) + 2) + 3429 := by
  have h := lo_pos_exp p t n hp ht hle
  have hA : (10000:Nat)^(t*2^n) ≤ 10001^(t*2^n) := Nat.pow_le_pow_left (by norm_num) _
  have hWp : 0 < ((2:Nat)^96-18)^(2^n) := Nat.pow_pos (by norm_num)
  have hZp : 0 < ((2:Nat)^32)^(2^n) := by positivity
  have hYp : 0 < ((2:Nat)^63)^(2^n) := by positivity
  have hK : 0 < ((2:Nat)^128)^(2^n) := by positivity
  have eE : ((2:Nat)^(Bn n (normP p) + 1) * 2^(Nat.log 2 p * 2^n))^2
      = 2^(2*Bn n (normP p) + 2 + 2*(Nat.log 2 p * 2^n)) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  rw [eE] at h
  generalize Bn n (normP p) = B at h ⊢
  generalize Nat.log 2 p = e at h ⊢
  generalize ((2:Nat)^96-18)^(2^n) = Wn at *
  generalize ((2:Nat)^96+38)^(2^n) = Vn at *
  generalize ((2:Nat)^32)^(2^n) = Z at *
  generalize ((2:Nat)^32+1)^(2^n) = Z1 at *
  generalize ((2:Nat)^63)^(2^n) = Y at *
  generalize ((2:Nat)^63+1)^(2^n) = Y1 at *
  -- cancel the slack atoms
  have core : (10001:Nat)^(t*2^n) * ((2:Nat)^128)^(2^n) * 2^(12*3) < 2^(2*B + 2 + 2*(e * 2^n)) * (10000:Nat)^(t*2^n) * (2^12+1)^3 := by
    have hpos : 0 < Wn^2 * Z^2 * Y^4 := by positivity
    apply Nat.lt_of_mul_lt_mul_right (a := Wn^2 * Z^2 * Y^4)
    calc (10001:Nat)^(t*2^n) * ((2:Nat)^128)^(2^n) * 2^(12*3) * (Wn^2 * Z^2 * Y^4)
        = ((10001:Nat)^(t*2^n) * ((2:Nat)^128)^(2^n) * Wn^2 * Z^2 * Y^4) * 2^(12*3) := by ring
      _ < (2^(2*B + 2 + 2*(e * 2^n)) * (10000:Nat)^(t*2^n) * Vn^2 * Z1^2 * Y1^4) * 2^(12*3) :=
          Nat.mul_lt_mul_of_pos_right h (by positivity)
      _ = 2^(2*B + 2 + 2*(e * 2^n)) * (10000:Nat)^(t*2^n) * ((Vn^2 * 2^12) * (Z1^2 * 2^12) * (Y1^4 * 2^12)) := by ring
      _ ≤ 2^(2*B + 2 + 2*(e * 2^n)) * (10000:Nat)^(t*2^n) * ((Wn^2 * (2^12+1)) * (Z^2 * (2^12+1)) * (Y^4 * (2^12+1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul sv sz) sy)
      _ = 2^(2*B + 2 + 2*(e * 2^n)) * (10000:Nat)^(t*2^n) * (2^12+1)^3 * (Wn^2 * Z^2 * Y^4) := by ring
  clear h sv sz sy
  by_cases hX : 128 * 2^n ≤ 2*B + 2 + 2*(e * 2^n)
  · have ee : 2*B + 2 + 2*(e * 2^n) = (2*B + 2 + 2*(e * 2^n) - 128 * 2^n) + 128 * 2^n := by omega
    rw [ee, pow_add, pow_mul 2 128 (2^n)] at core
    generalize 2*B + 2 + 2*(e * 2^n) - 128 * 2^n = X at core ee
    generalize ((2:Nat)^128)^(2^n) = K at core hK
    have h' : (10001:Nat)^(t*2^n) * 2^(12*3) < 2^X * (10000:Nat)^(t*2^n) * (2^12+1)^3 := by
      apply Nat.lt_of_mul_lt_mul_right (a := K)
      calc (10001:Nat)^(t*2^n) * 2^(12*3) * K = (10001:Nat)^(t*2^n) * K * 2^(12*3) := by ring
        _ < 2^X * K * (10000:Nat)^(t*2^n) * (2^12+1)^3 := core
        _ = 2^X * (10000:Nat)^(t*2^n) * (2^12+1)^3 * K := by ring
    have := exp_low_gen 468 3244091 1143 X (t*2^n) 3 lg_lo sl_lo h'
    have h1 : ((468 * (t * 2^n) : Nat) : Int) < ((3244091 * X + 1143 * 3 : Nat) : Int) := by exact_mod_cast this
    have h2 : ((2*B + 2 + 2*(e * 2^n) : Nat) : Int) = ((X + 128 * 2^n : Nat) : Int) := by rw [ee]
    push_cast at h1 h2 ⊢
    linarith
  · exfalso
    have ee : 128 * 2^n = (2*B + 2 + 2*(e * 2^n)) + (128 * 2^n - (2*B + 2 + 2*(e * 2^n))) := by omega
    have hD : 1 ≤ 128 * 2^n - (2*B + 2 + 2*(e * 2^n)) := by omega
    generalize 2*B + 2 + 2*(e * 2^n) = Q at core ee hD
    rw [← pow_mul, ee, pow_add] at core
    generalize 128 * 2^n - Q = D at core hD
    have hG : 0 < (2:Nat)^Q := by positivity
    generalize (2:Nat)^Q = G at core hG
    have hS : ((2:Nat)^12+1)^3 < 2^(12*3) * 2 := by norm_num
    have h2D : 2 ≤ (2:Nat)^D := by
      calc (2:Nat) = 2^1 := by norm_num
        _ ≤ 2^D := Nat.pow_le_pow_right (by norm_num) hD
    have hA1 : 0 < (10001:Nat)^(t*2^n) := by positivity
    have : G * (10000:Nat)^(t*2^n) * (2^12+1)^3 < G * (2^D) * (10001:Nat)^(t*2^n) * 2^(12*3) := by
      calc G * (10000:Nat)^(t*2^n) * (2^12+1)^3 ≤ G * (10001:Nat)^(t*2^n) * (2^12+1)^3 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hA)
        _ < G * (10001:Nat)^(t*2^n) * (2^(12*3) * 2) := Nat.mul_lt_mul_of_pos_left hS (by positivity)
        _ ≤ G * (10001:Nat)^(t*2^n) * (2^(12*3) * 2^D) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2D)
        _ = G * (2^D) * (10001:Nat)^(t*2^n) * 2^(12*3) := by ring
    have e2 : (10001:Nat)^(t*2^n) * (G * 2^D) * 2^(12*3) = G * (2^D) * (10001:Nat)^(t*2^n) * 2^(12*3) := by ring
    rw [e2] at core
    omega

end LDProof

namespace LDProof

theorem lo_pos_lin (p t : Nat) (hp : 2^32 ≤ p) (ht : t ≤ 443636) (hle : spPos t ≤ p) :
    468 * (t : Int) * 2^14 < 3244091 * (2 * (((Nat.log 2 p : Int) - 64) * 2^14 + (Bn 14 (normP p) : Int)) + 2) + 3429 :=
  lo_pos_lin_gen p t 14 hp ht hle sl_96 sl_p sl_63

end LDProof

open Aeneas Aeneas.Std Result
open orca_whirlpool_math
namespace LDProof

/-- negative side, upper log bound: p < F(-a) = nch a 18 (a ≥ 1) ⇒ linear fact (via lg_lo). -/
theorem up_neg_lin_gen (p a n : Nat) (hp : p ≠ 0) (ha : a ≤ 443636) (hlt : p < nch a 18) :
    2 * (((Nat.log 2 p : Int) - 64) * 2^n + (Bn n (normP p) : Int)) * 3244091 < -(468 * (a : Int) * 2^n) := by
  have hc := nch_cert a ha
  have h1 : p^2 < (nch a 18)^2 := Nat.pow_lt_pow_left hlt (by norm_num)
  have h2 : p^2 * 10001^a < 10000^a * 2^128 :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (by positivity)) hc
  have f1 := Nat.pow_lt_pow_left h2 (by positivity : 2^n ≠ 0)
  have k1 : (p^2 * (10001:Nat)^a)^(2^n) = (p^(2^n))^2 * 10001^(a*2^n) := by
    rw [mul_pow, pow_right_comm p 2, pow_mul 10001 a]
  have k2 : ((10000:Nat)^a * 2^128)^(2^n) = 10000^(a*2^n) * (2^128)^(2^n) := by
    rw [mul_pow, pow_mul 10000 a]
  rw [k1, k2] at f1
  have L := Nat.pow_le_pow_left (logLo p n hp) 2
  have e1 : (2^(Bn n (normP p)) * 2^(Nat.log 2 p * 2^n))^2 = (2:Nat)^(2*Bn n (normP p) + 2*(Nat.log 2 p * 2^n)) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  rw [e1] at L
  have hA : (10000:Nat)^(a*2^n) ≤ 10001^(a*2^n) := Nat.pow_le_pow_left (by norm_num) _
  have core : 2^(2*Bn n (normP p) + 2*(Nat.log 2 p * 2^n)) * 10001^(a*2^n) < 10000^(a*2^n) * (2^128)^(2^n) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ L) f1
  clear f1 L h1 h2 hc k1 k2 e1
  generalize Bn n (normP p) = B at core ⊢
  generalize Nat.log 2 p = e at core ⊢
  by_cases hX : 128 * 2^n ≤ 2*B + 2*(e * 2^n)
  · exfalso
    have ee : 2*B + 2*(e * 2^n) = (2*B + 2*(e * 2^n) - 128 * 2^n) + 128 * 2^n := by omega
    rw [ee, pow_add, pow_mul 2 128 (2^n)] at core
    generalize 2*B + 2*(e * 2^n) - 128 * 2^n = X at core
    have hK : 0 < ((2:Nat)^128)^(2^n) := by positivity
    generalize ((2:Nat)^128)^(2^n) = K at core hK
    have hX1 : 1 ≤ (2:Nat)^X := Nat.one_le_two_pow
    have : (10000:Nat)^(a*2^n) * K ≤ 2^X * K * 10001^(a*2^n) := by
      calc (10000:Nat)^(a*2^n) * K ≤ 10001^(a*2^n) * K := Nat.mul_le_mul_right _ hA
        _ = 1 * K * 10001^(a*2^n) := by ring
        _ ≤ 2^X * K * 10001^(a*2^n) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hX1)
    omega
  · generalize hQ : 2*B + 2*(e * 2^n) = Q at core hX
    have ee : 128 * 2^n = Q + (128 * 2^n - Q) := by omega
    rw [← pow_mul, ee, pow_add] at core
    generalize hD : 128 * 2^n - Q = D at core ee
    have hG : 0 < (2:Nat)^Q := by positivity
    have h' : (10001:Nat)^(a*2^n) * 2^(12*0) < 2^D * 10000^(a*2^n) * (2^12+1)^0 := by
      apply Nat.lt_of_mul_lt_mul_left (a := (2:Nat)^Q)
      calc (2:Nat)^Q * ((10001:Nat)^(a*2^n) * 2^(12*0)) = 2^Q * 10001^(a*2^n) := by ring
        _ < 10000^(a*2^n) * (2^Q * 2^D) := core
        _ = _ := by ring
    have := exp_low_gen 468 3244091 1143 D (a*2^n) 0 lg_lo sl_lo h'
    have h1 : ((468 * (a * 2^n) : Nat) : Int) < ((3244091 * D + 1143 * 0 : Nat) : Int) := by exact_mod_cast this
    have h2 : ((128 * 2^n : Nat) : Int) = ((Q + D : Nat) : Int) := by rw [ee]
    have h3 : ((2*B + 2*(e * 2^n) : Nat) : Int) = (Q : Int) := by rw [hQ]
    push_cast at h1 h2 h3 ⊢
    linarith


/-- negative side, lower log bound: F(-a) = nch a 18 ≤ p ⇒ linear fact (via lg_hi). -/
theorem lo_neg_lin_gen (p a n : Nat) (hp : 2^32 ≤ p) (ha : a ≤ 443636) (hle : nch a 18 ≤ p)
    (sv : ((2^45+38)^(2^n))^2 * 2^12 ≤ ((2^45)^(2^n))^2 * (2^12+1))
    (sz : ((2^32+18)^(2^n))^2 * 2^12 ≤ ((2^32)^(2^n))^2 * (2^12+1))
    (sy : ((2^63+1)^(2^n))^4 * 2^12 ≤ ((2^63)^(2^n))^4 * (2^12+1)) :
    -(479 * (a : Int) * 2^n) < 3320341 * (2 * (((Nat.log 2 p : Int) - 64) * 2^n + (Bn n (normP p) : Int)) + 2) + 3510 := by
  have hq : (p+18)*2^32 ≤ p*(2^32+18) := by clear sv sz sy; omega
  have hc := nch_cert_lo a ha
  have h1 : (nch a 18 + 18)^2 ≤ (p+18)^2 := Nat.pow_le_pow_left (by clear sv sz sy; omega) 2
  have h2 : 10000^a * 2^128 * (2^45)^2 ≤ (p+18)^2 * 10001^a * (2^45+38)^2 := by
    rw [show ((2:Nat)^45)^2 = 2^90 by norm_num]
    exact le_trans hc (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1))
  have f1 := Nat.pow_le_pow_left h2 (2^n)
  have k1 : ((10000:Nat)^a * 2^128 * (2^45)^2)^(2^n) = 10000^(a*2^n) * (2^128)^(2^n) * ((2^45)^(2^n))^2 := by
    rw [mul_pow, mul_pow, pow_mul 10000 a, pow_right_comm (2^45) 2]
  have k2 : ((p+18)^2 * (10001:Nat)^a * (2^45+38)^2)^(2^n) = ((p+18)^(2^n))^2 * 10001^(a*2^n) * ((2^45+38)^(2^n))^2 := by
    rw [mul_pow, mul_pow, pow_right_comm (p+18) 2, pow_right_comm (2^45+38) 2, pow_mul 10001 a]
  rw [k1, k2] at f1
  have f2 := Nat.pow_le_pow_left hq (2^n)
  rw [mul_pow, mul_pow] at f2
  have f3 := logHi p n (by clear sv sz sy; omega)
  rw [pow_two_succ, mul_pow, pow_two_succ (2^63+1), mul_pow] at f3
  have eE : ((2:Nat)^(Bn n (normP p) + 1) * 2^(Nat.log 2 p * 2^n))^2
      = 2^(2*Bn n (normP p) + 2 + 2*(Nat.log 2 p * 2^n)) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  have hHp : 0 < ((2:Nat)^45)^(2^n) := by positivity
  have hZp : 0 < ((2:Nat)^32)^(2^n) := by positivity
  have hYp : 0 < ((2:Nat)^63)^(2^n) := by positivity
  have hV : 0 < ((2:Nat)^45+38)^(2^n) := by positivity
  have hZ18 : 0 < ((2:Nat)^32+18)^(2^n) := by positivity
  have hA1 : 0 < (10001:Nat)^(a*2^n) := by positivity
  generalize hK : ((2:Nat)^128)^(2^n) = K at *
  generalize ((2:Nat)^45)^(2^n) = Hh at *
  generalize ((2:Nat)^45+38)^(2^n) = Vn at *
  generalize (p+18)^(2^n) = Pp at *
  generalize p^(2^n) = P at *
  generalize ((2:Nat)^32)^(2^n) = Z at *
  generalize ((2:Nat)^32+18)^(2^n) = Z18 at *
  generalize ((2:Nat)^63)^(2^n) = Y at *
  generalize ((2:Nat)^63+1)^(2^n) = Y1 at *
  generalize hEe : (2:Nat)^(Bn n (normP p) + 1) * 2^(Nat.log 2 p * 2^n) = Ee at f3 eE
  have f2' : (Pp*Z)^2 ≤ (P*Z18)^2 := Nat.pow_le_pow_left f2 2
  have f3' : (P*(Y*Y))^2 < (Ee*(Y1*Y1))^2 := Nat.pow_lt_pow_left f3 (by norm_num)
  have core0 : (10000:Nat)^(a*2^n) * K * Hh^2 * Z^2 * Y^4 < Ee^2 * 10001^(a*2^n) * Vn^2 * Z18^2 * Y1^4 := by
    calc (10000:Nat)^(a*2^n) * K * Hh^2 * Z^2 * Y^4 = ((10000:Nat)^(a*2^n) * K * Hh^2) * (Z^2 * Y^4) := by ring
      _ ≤ (Pp^2 * 10001^(a*2^n) * Vn^2) * (Z^2 * Y^4) := Nat.mul_le_mul_right _ f1
      _ = (Pp*Z)^2 * (10001^(a*2^n) * Vn^2 * Y^4) := by ring
      _ ≤ (P*Z18)^2 * (10001^(a*2^n) * Vn^2 * Y^4) := Nat.mul_le_mul_right _ f2'
      _ = (P*(Y*Y))^2 * (10001^(a*2^n) * Vn^2 * Z18^2) := by ring
      _ < (Ee*(Y1*Y1))^2 * (10001^(a*2^n) * Vn^2 * Z18^2) := Nat.mul_lt_mul_of_pos_right f3' (by positivity)
      _ = Ee^2 * 10001^(a*2^n) * Vn^2 * Z18^2 * Y1^4 := by ring
  rw [eE] at core0
  have core : (10000:Nat)^(a*2^n) * K * 2^(12*3) < 2^(2*Bn n (normP p) + 2 + 2*(Nat.log 2 p * 2^n)) * 10001^(a*2^n) * (2^12+1)^3 := by
    have hpos : 0 < Hh^2 * Z^2 * Y^4 := by positivity
    apply Nat.lt_of_mul_lt_mul_right (a := Hh^2 * Z^2 * Y^4)
    calc (10000:Nat)^(a*2^n) * K * 2^(12*3) * (Hh^2 * Z^2 * Y^4)
        = ((10000:Nat)^(a*2^n) * K * Hh^2 * Z^2 * Y^4) * 2^(12*3) := by ring
      _ < (2^(2*Bn n (normP p) + 2 + 2*(Nat.log 2 p * 2^n)) * 10001^(a*2^n) * Vn^2 * Z18^2 * Y1^4) * 2^(12*3) :=
          Nat.mul_lt_mul_of_pos_right core0 (by positivity)
      _ = 2^(2*Bn n (normP p) + 2 + 2*(Nat.log 2 p * 2^n)) * 10001^(a*2^n) * ((Vn^2 * 2^12) * (Z18^2 * 2^12) * (Y1^4 * 2^12)) := by ring
      _ ≤ 2^(2*Bn n (normP p) + 2 + 2*(Nat.log 2 p * 2^n)) * 10001^(a*2^n) * ((Hh^2 * (2^12+1)) * (Z^2 * (2^12+1)) * (Y^4 * (2^12+1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul sv sz) sy)
      _ = 2^(2*Bn n (normP p) + 2 + 2*(Nat.log 2 p * 2^n)) * 10001^(a*2^n) * (2^12+1)^3 * (Hh^2 * Z^2 * Y^4) := by ring
  clear core0 f1 f2 f3 f2' f3' sv sz sy eE hEe
  generalize Bn n (normP p) = B at core ⊢
  generalize Nat.log 2 p = e at core ⊢
  have hapos : (0:Int) ≤ (a:Int) * 2^n := by positivity
  by_cases hX : 128 * 2^n ≤ 2*B + 2 + 2*(e * 2^n)
  · have h2 : ((128 * 2^n : Nat) : Int) ≤ ((2*B + 2 + 2*(e * 2^n) : Nat) : Int) := by exact_mod_cast hX
    push_cast at h2 ⊢
    nlinarith
  · generalize hQ : 2*B + 2 + 2*(e * 2^n) = Q at core hX
    have ee : 128 * 2^n = Q + (128 * 2^n - Q) := by omega
    rw [← hK, ← pow_mul, ee, pow_add] at core
    generalize hD : 128 * 2^n - Q = D at core ee
    have hG : 0 < (2:Nat)^Q := by positivity
    have h' : 2^D * (10000:Nat)^(a*2^n) * 2^(12*3) < 10001^(a*2^n) * (2^12+1)^3 := by
      apply Nat.lt_of_mul_lt_mul_left (a := (2:Nat)^Q)
      calc (2:Nat)^Q * (2^D * (10000:Nat)^(a*2^n) * 2^(12*3)) = (10000:Nat)^(a*2^n) * (2^Q * 2^D) * 2^(12*3) := by ring
        _ < 2^Q * 10001^(a*2^n) * (2^12+1)^3 := core
        _ = _ := by ring
    have := exp_up_gen 479 3320341 1170 D (a*2^n) 3 (by norm_num) lg_hi sl_hi h'
    have h1 : ((3320341 * D : Nat) : Int) < ((479 * (a * 2^n) + 1170 * 3 : Nat) : Int) := by exact_mod_cast this
    have h2 : ((128 * 2^n : Nat) : Int) = ((Q + D : Nat) : Int) := by rw [ee]
    have h3 : ((2*B + 2 + 2*(e * 2^n) : Nat) : Int) = (Q : Int) := by rw [hQ]
    push_cast at h1 h2 h3 ⊢
    linarith


theorem up_neg_lin (p a : Nat) (hp : p ≠ 0) (ha : a ≤ 443636) (hlt : p < nch a 18) :
    2 * (((Nat.log 2 p : Int) - 64) * 2^14 + (Bn 14 (normP p) : Int)) * 3244091 < -(468 * (a : Int) * 2^14) :=
  up_neg_lin_gen p a 14 hp ha hlt

theorem lo_neg_lin (p a : Nat) (hp : 2^32 ≤ p) (ha : a ≤ 443636) (hle : nch a 18 ≤ p) :
    -(479 * (a : Int) * 2^14) < 3320341 * (2 * (((Nat.log 2 p : Int) - 64) * 2^14 + (Bn 14 (normP p) : Int)) + 2) + 3510 :=
  lo_neg_lin_gen p a 14 hp ha hle sl_45 sl_p18 sl_63

/-- non-strict positive upper bound (used at p ≤ MAX = F 443636). -/
theorem up_pos_exp_le (p t n : Nat) (hp : p ≠ 0) (ht : t ≤ 443636) (hle : p ≤ spPos t) :
    2^(2*Bn n (normP p) + 2*(Nat.log 2 p * 2^n)) * 10000^(t*2^n) ≤ 10001^(t*2^n) * (2^128)^(2^n) := by
  have hpch : p*2^32 ≤ pch t 18 := by
    unfold spPos at hle; exact (Nat.le_div_iff_mul_le (by positivity)).1 hle
  have hc := pch_cert t ht
  have h1 : (p*2^32)^2 ≤ (pch t 18)^2 := Nat.pow_le_pow_left hpch 2
  have h2 : p^2 * 10000^t ≤ 10001^t * 2^128 := by
    apply Nat.le_of_mul_le_mul_right (c := 2^64) _ (by positivity)
    calc p^2 * 10000^t * 2^64 = (p*2^32)^2 * 10000^t := by ring
      _ ≤ (pch t 18)^2 * 10000^t := Nat.mul_le_mul_right _ h1
      _ ≤ 10001^t * 2^192 := hc
      _ = 10001^t * 2^128 * 2^64 := by ring
  have h3 := Nat.pow_le_pow_left h2 (2^n)
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, show 2 * 2^n = 2^n * 2 by ring, pow_mul] at h3
  have L := Nat.pow_le_pow_left (logLo p n hp) 2
  have e1 : (2:Nat)^(2*Bn n (normP p) + 2*(Nat.log 2 p * 2^n)) = (2^(Bn n (normP p)) * 2^(Nat.log 2 p * 2^n))^2 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  rw [e1]
  generalize (2^(Bn n (normP p)) * 2^(Nat.log 2 p * 2^n))^2 = A at *
  generalize (p^(2^n))^2 = Q at *
  calc A * 10000^(t*2^n) ≤ Q * 10000^(t*2^n) := Nat.mul_le_mul_right _ L
    _ ≤ _ := h3

theorem up_pos_lin_le (p t : Nat) (hp : p ≠ 0) (ht : t ≤ 443636) (hle : p ≤ spPos t) :
    2 * (((Nat.log 2 p : Int) - 64) * 2^14 + (Bn 14 (normP p) : Int)) * 3320341 < 479 * (t : Int) * 2^14 + 1170 := by
  have h := up_pos_exp_le p t 14 hp ht hle
  generalize Bn 14 (normP p) = B at h ⊢
  generalize Nat.log 2 p = e at h ⊢
  by_cases hX : 128 * 2^14 ≤ 2*B + 2*(e * 2^14)
  · have ee : 2*B + 2*(e * 2^14) = (2*B + 2*(e * 2^14) - 128 * 2^14) + 128 * 2^14 := by omega
    rw [ee, pow_add, pow_mul 2 128 (2^14)] at h
    generalize 2*B + 2*(e * 2^14) - 128 * 2^14 = X at h ee
    have hK : 0 < ((2:Nat)^128)^(2^14) := by positivity
    have hM : 0 < (10001:Nat)^(t*2^14) := by positivity
    generalize ((2:Nat)^128)^(2^14) = K at h hK
    have h0 : 2^X * 10000^(t*2^14) ≤ 10001^(t*2^14) := by
      apply Nat.le_of_mul_le_mul_right (c := K) _ hK
      calc 2^X * 10000^(t*2^14) * K = 2^X * K * 10000^(t*2^14) := by ring
        _ ≤ _ := h
    have h' : 2^X * 10000^(t*2^14) * 2^(12*1) < 10001^(t*2^14) * (2^12+1)^1 := by
      calc 2^X * 10000^(t*2^14) * 2^(12*1) ≤ 10001^(t*2^14) * 2^(12*1) := Nat.mul_le_mul_right _ h0
        _ < 10001^(t*2^14) * (2^12+1)^1 := Nat.mul_lt_mul_of_pos_left (by norm_num) hM
    have := exp_up_gen 479 3320341 1170 X (t*2^14) 1 (by norm_num) lg_hi sl_hi h'
    omega
  · omega

end LDProof

open Aeneas Aeneas.Std Result
open orca_whirlpool_math
namespace LDProof

theorem FC_lo_lin_neg (N T : Int) (hT1 : -443636 ≤ T) (hT2 : T + 1 ≤ 0)
    (h : 2 * N * 3244091 < -(468 * (-(T + 1)) * 2^14)) :
    (2^18 * N * 59543866431248 - 184467440737095516) / 2^64 ≤ T := by
  omega

theorem FC_hi_lin_pos (N T : Int) (hT1 : 0 ≤ T) (hT2 : T ≤ 443636)
    (h : 468 * T * 2^14 < 3244091 * (2 * N + 2) + 3429) :
    T ≤ (2^18 * N * 59543866431248 + 15793534762490258745) / 2^64 := by
  omega

theorem FC_hi_lin_neg (N T : Int) (hT1 : -443636 ≤ T) (hT2 : T < 0)
    (h : -(479 * (-T) * 2^14) < 3320341 * (2 * N + 2) + 3510) :
    T ≤ (2^18 * N * 59543866431248 + 15793534762490258745) / 2^64 := by
  omega

theorem FC_max_lin' (N : Int) (h : 2 * N * 3320341 < 479 * 443636 * 2^14 + 1170) :
    (2^18 * N * 59543866431248 + 15793534762490258745) / 2^64 ≤ 443636 := by
  omega


theorem spPos_max : spPos 443636 = 79226673515401279992447579055 := by decide +kernel

theorem FC : ∀ (p : Nat) (T : Int), 4295048016 ≤ p → p ≤ 79226673515401279992447579055 →
      -443636 ≤ T → T ≤ 443636 → F T ≤ p → (T < 443636 → p < F (T+1)) →
      LOP p ≤ T ∧ T ≤ HIP p ∧ HIP p ≤ 443636 := by
  intro p T h1 h2 h3 h4 h5 h6
  have hp0 : p ≠ 0 := by omega
  have hp32 : 2^32 ≤ p := by norm_num; omega
  have hX : XP p = 2^18 * (((Nat.log 2 p : Int) - 64) * 2^14 + (Bn 14 (normP p) : Int)) := by
    rw [XP_eq]; ring
  -- HIP ≤ 443636
  have hM := up_pos_lin_le p 443636 hp0 (le_refl _) (by rw [spPos_max]; exact h2)
  -- T ≤ HIP
  have hHi : T ≤ (2^18 * (((Nat.log 2 p : Int) - 64) * 2^14 + (Bn 14 (normP p) : Int)) * 59543866431248
      + 15793534762490258745) / 2^64 := by
    by_cases hT : 0 ≤ T
    · have hF : F T = spPos T.toNat := by unfold F; rw [if_pos hT]
      rw [hF] at h5
      have := lo_pos_lin p T.toNat hp32 (by omega) h5
      rw [Int.toNat_of_nonneg hT] at this
      exact FC_hi_lin_pos _ T hT h4 this
    · have hF : F T = nch T.natAbs 18 := by unfold F; rw [if_neg hT]; rfl
      rw [hF] at h5
      have := lo_neg_lin p T.natAbs hp32 (by omega) h5
      rw [show ((T.natAbs : Nat) : Int) = -T by omega] at this
      exact FC_hi_lin_neg _ T h3 (by omega) this
  have hMax := FC_max_lin' _ hM
  -- LOP ≤ T
  have hLo : (2^18 * (((Nat.log 2 p : Int) - 64) * 2^14 + (Bn 14 (normP p) : Int)) * 59543866431248
      - 184467440737095516) / 2^64 ≤ T := by
    by_cases hT : T < 443636
    · have h7 := h6 hT
      by_cases hT1 : 0 ≤ T + 1
      · have hF : F (T+1) = spPos (T+1).toNat := by unfold F; rw [if_pos hT1]
        rw [hF] at h7
        have := up_pos_lin p (T+1).toNat hp0 (by omega) h7
        rw [Int.toNat_of_nonneg hT1] at this
        exact FC_lo_lin _ T h3 h4 this
      · have hF : F (T+1) = nch (T+1).natAbs 18 := by unfold F; rw [if_neg hT1]; rfl
        rw [hF] at h7
        have := up_neg_lin p (T+1).natAbs hp0 (by omega) h7
        rw [show (((T+1).natAbs : Nat) : Int) = -(T+1) by omega] at this
        exact FC_lo_lin_neg _ T h3 (by omega) this
    · omega
  unfold LOP HIP
  rw [hX]
  exact ⟨hLo, hHi, hMax⟩

end LDProof



theorem orca_whirlpool_math.math.tick_math.tick_index_from_sqrt_price_spec
    (p : Aeneas.Std.U128) (hlo : 4295048016 ≤ p.val) (hhi : p.val ≤ 79226673515401279992447579055) :
    ∃ t : Aeneas.Std.I32,
      orca_whirlpool_math.math.tick_math.tick_index_from_sqrt_price p = Aeneas.Std.Result.ok t ∧
      -443636 ≤ t.val ∧ t.val ≤ 443636 ∧
      (∃ q : Aeneas.Std.U128,
        orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index t = Aeneas.Std.Result.ok q ∧
        q.val ≤ p.val) ∧
      ∀ (t' : Aeneas.Std.I32) (q' : Aeneas.Std.U128), t.val < t'.val → t'.val ≤ 443636 →
        orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index t' = Aeneas.Std.Result.ok q' →
        p.val < q'.val := by
  exact LDProof.main_of LDProof.F LDProof.FA LDProof.FB LDProof.Fmin LDProof.FC p hlo hhi
