import OrcaWhirlpoolMath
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
set_option linter.all false

namespace LDProof

def wk {α} (m : Result α) (P : α → Prop) : Prop := ∀ v, m = ok v → P v

theorem bind_inv {α β} {m : Result α} {f : α → Result β} {v : β} (h : Std.bind m f = ok v) :
    ∃ a, m = ok a ∧ f a = ok v := by
  cases m with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

theorem spec_ok_eq {α} {m : Result α} {P : α → Prop} {v : α} (h : m ⦃ x => P x ⦄) (hv : m = ok v) : P v := by
  subst hv; simpa using h

theorem wk_of_spec {α} {m : Result α} {P : α → Prop} (h : m ⦃ x => P x ⦄) : wk m P :=
  fun _ hv => spec_ok_eq h hv

theorem wk_ok {α} {x : α} {P : α → Prop} (h : P x) : wk (ok x) P := by
  intro v hv; rw [Result.ok.injEq] at hv; subst hv; exact h

theorem wk_fail {α} {e : Error} {P : α → Prop} : wk (fail e) P := by
  intro v hv; exact absurd hv fail_not_ok

theorem wk_bind {α β} {m : Result α} {f : α → Result β} {Pm : α → Prop} {Q : β → Prop}
    (hm : wk m Pm) (hk : ∀ a, Pm a → wk (f a) Q) : wk (Std.bind m f) Q := by
  intro v hv
  obtain ⟨a, ha, hfa⟩ := bind_inv hv
  exact hk a (hm a ha) v hfa

theorem wk_bind_spec {α β} {m : Result α} {f : α → Result β} {Pm : α → Prop} {Q : β → Prop}
    (hm : m ⦃ x => Pm x ⦄) (hk : ∀ a, Pm a → wk (f a) Q) : wk (Std.bind m f) Q :=
  wk_bind (wk_of_spec hm) hk

theorem wk_mono {α} {m : Result α} {P Q : α → Prop} (h : wk m P) (hpq : ∀ x, P x → Q x) : wk m Q :=
  fun v hv => hpq v (h v hv)

theorem wk_loop {α β} (body : α → Result (ControlFlow α β)) (meas : α → Nat) (Inv : α → Prop) (P : β → Prop)
    (h : ∀ x, Inv x → wk (body x) (fun r => match r with
      | .cont x' => Inv x' ∧ meas x' < meas x
      | .done y => P y)) : ∀ x, Inv x → wk (loop body x) P := by
  intro x
  induction hm : meas x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro hx v hv
    rw [loop.eq_1] at hv
    obtain ⟨r, hr, hrest⟩ := bind_inv hv
    have := h x hx r hr
    cases r with
    | cont x' =>
      simp only at this hrest
      exact ih (meas x') (hm ▸ this.2) x' rfl this.1 v hrest
    | done y =>
      simp only at this hrest
      rw [Result.ok.injEq] at hrest; subst hrest; exact this


/-! Pure Knuth algorithm D facts. X = T3*B + Xr, V = T2*B + Vr with T3 = (x2*b + x1)*b + x0, T2 = v1*b + v2. -/

theorem knuth_a (b x2 x1 x0 v1 v2 Xr Vr B qh rh : Nat) (hB : 0 < B) (hVr : Vr < B) (hv1 : 1 ≤ v1) (hq : qh < b)
    (hd : qh * v1 + rh = x2 * b + x1) (hc : qh * v2 ≤ rh * b + x0) :
    qh ≤ (((x2 * b + x1) * b + x0) * B + Xr) / ((v1 * b + v2) * B + Vr) + 1 := by
  have hT : qh * (v1 * b + v2) ≤ (x2 * b + x1) * b + x0 := by
    have : qh * (v1 * b + v2) = (qh * v1) * b + qh * v2 := by ring
    rw [this]
    have h2 : (qh * v1) * b + rh * b = (x2 * b + x1) * b := by rw [← hd]; ring
    nlinarith
  have hVpos : b * B ≤ (v1 * b + v2) * B + Vr := by
    have e : (v1 * b + v2) * B = v1 * (b * B) + v2 * B := by ring
    have : 1 * (b * B) ≤ v1 * (b * B) := Nat.mul_le_mul_right _ hv1
    omega
  have hqB : qh * Vr ≤ qh * B := Nat.mul_le_mul_left _ hVr.le
  have hqB2 : qh * B < b * B := Nat.mul_lt_mul_of_pos_right hq hB
  rcases Nat.eq_zero_or_pos qh with h0 | h0
  · subst h0; exact Nat.zero_le _
  have key : (qh - 1) * ((v1 * b + v2) * B + Vr) ≤ ((x2 * b + x1) * b + x0) * B + Xr := by
    have e1 : qh * ((v1 * b + v2) * B + Vr) = qh * (v1 * b + v2) * B + qh * Vr := by ring
    have e2 : (qh - 1) * ((v1 * b + v2) * B + Vr) + ((v1 * b + v2) * B + Vr) = qh * ((v1 * b + v2) * B + Vr) := by
      have : qh = (qh - 1) + 1 := by omega
      conv_rhs => rw [this]
      ring
    have h3 : qh * (v1 * b + v2) * B ≤ ((x2 * b + x1) * b + x0) * B := Nat.mul_le_mul_right _ hT
    have h4 : ((x2 * b + x1) * b + x0) * B ≤ ((x2 * b + x1) * b + x0) * B + Xr := Nat.le_add_right _ _
    linarith
  have hVp : 0 < (v1 * b + v2) * B + Vr := by
    have : 0 < b * B := Nat.mul_pos (by omega) hB
    omega
  exact Nat.le_add_of_sub_le ((Nat.le_div_iff_mul_le hVp).mpr key)

theorem knuth_b (b x2 x1 x0 v1 v2 Xr Vr B qh rh : Nat) (hB : 0 < B) (hXr : Xr < B)
    (hd : qh * v1 + rh = x2 * b + x1) (hc : rh * b + x0 < qh * v2) :
    (((x2 * b + x1) * b + x0) * B + Xr) / ((v1 * b + v2) * B + Vr) < qh := by
  have hT : (x2 * b + x1) * b + x0 + 1 ≤ qh * (v1 * b + v2) := by
    have : qh * (v1 * b + v2) = (qh * v1) * b + qh * v2 := by ring
    rw [this]
    have h2 : (qh * v1) * b + rh * b = (x2 * b + x1) * b := by rw [← hd]; ring
    nlinarith
  have hVp : 0 < (v1 * b + v2) * B + Vr := by
    have : 0 < qh * (v1 * b + v2) := by omega
    have : 0 < v1 * b + v2 := Nat.pos_of_mul_pos_left this
    nlinarith
  rw [Nat.div_lt_iff_lt_mul hVp]
  have h3 : ((x2 * b + x1) * b + x0 + 1) * B ≤ qh * (v1 * b + v2) * B := Nat.mul_le_mul_right _ hT
  have : qh * (v1 * b + v2) * B ≤ qh * ((v1 * b + v2) * B + Vr) := by nlinarith
  nlinarith

theorem knuth_c (b x2 x1 x0 v1 v2 Xr Vr B : Nat) (hB : 0 < B) (hXr : Xr < B) (hx0 : x0 < b) (hv1 : 1 ≤ v1) :
    (((x2 * b + x1) * b + x0) * B + Xr) / ((v1 * b + v2) * B + Vr) ≤ (x2 * b + x1) / v1 := by
  set q := (((x2 * b + x1) * b + x0) * B + Xr) / ((v1 * b + v2) * B + Vr)
  have hb : 0 < b := by omega
  have hVp : 0 < (v1 * b + v2) * B + Vr := by
    have : 0 < v1 * b := Nat.mul_pos (by omega) hb
    have : 0 < (v1 * b + v2) * B := Nat.mul_pos (by omega) hB
    omega
  have hq : q * ((v1 * b + v2) * B + Vr) ≤ ((x2 * b + x1) * b + x0) * B + Xr := Nat.div_mul_le_self _ _
  have h1 : q * (v1 * b + v2) * B < ((x2 * b + x1) * b + x0 + 1) * B := by nlinarith
  have h2 : q * (v1 * b + v2) < (x2 * b + x1) * b + x0 + 1 := Nat.lt_of_mul_lt_mul_right h1
  have h3 : q * v1 * b < (x2 * b + x1 + 1) * b := by nlinarith
  have h4 : q * v1 < x2 * b + x1 + 1 := Nat.lt_of_mul_lt_mul_right h3
  rw [Nat.le_div_iff_mul_le (by omega)]
  omega

theorem knuth_d (b X V : Nat) (h : X < b * V) : X / V < b := by
  have : 0 < V := by rcases Nat.eq_zero_or_pos V with h0 | h0 <;> simp_all
  rw [Nat.div_lt_iff_lt_mul this]; linarith

theorem knuth_e (b x2 x1 x0 v1 v2 Xr Vr B : Nat) (hB : 0 < B) (hv2 : v2 < b) (hVr : Vr < B)
    (h : ((x2 * b + x1) * b + x0) * B + Xr < b * ((v1 * b + v2) * B + Vr)) : x2 ≤ v1 := by
  by_contra hc
  simp only [not_le] at hc
  have h1 : (v1 + 1) * b * b * B ≤ x2 * b * b * B := by
    apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; omega
  have h0 : x2 * b * b * B ≤ ((x2 * b + x1) * b + x0) * B + Xr := by
    have e : ((x2 * b + x1) * b + x0) * B = x2 * b * b * B + (x1 * b * B + x0 * B) := by ring
    omega
  have h2 : b * ((v1 * b + v2) * B + Vr) < (v1 + 1) * b * b * B := by
    have : (v1 * b + v2) * B + Vr < (v1 * b + b) * B := by nlinarith
    calc b * ((v1 * b + v2) * B + Vr) < b * ((v1 * b + b) * B) := by
          apply Nat.mul_lt_mul_of_pos_left this; omega
      _ = (v1 + 1) * b * b * B := by ring
  omega

theorem knuth_f (b x2 x1 v1 : Nat) (hx2 : x2 ≤ v1) (hx1 : x1 < b) (hv1 : b ≤ 2 * v1) :
    (x2 * b + x1) / v1 ≤ b + 1 ∧ ((x2 * b + x1) / v1 = b + 1 → (x2 * b + x1) % v1 + v1 < b) := by
  have hv : 0 < v1 := by omega
  have hd := Nat.div_add_mod (x2 * b + x1) v1
  have hm := Nat.mod_lt (x2 * b + x1) hv
  have h1 : x2 * b ≤ v1 * b := Nat.mul_le_mul_right _ hx2
  constructor
  · by_contra hc
    simp only [not_le] at hc
    have : v1 * (b + 2) ≤ v1 * ((x2 * b + x1) / v1) := Nat.mul_le_mul_left _ hc
    have e : v1 * (b + 2) = v1 * b + 2 * v1 := by ring
    omega
  · intro he
    rw [he] at hd
    have e : v1 * (b + 1) = v1 * b + v1 := by ring
    omega

end LDProof

open Aeneas Aeneas.Std Result
open orca_whirlpool_math
set_option linter.all false

namespace LDProof

def QInv (x2 x1 x0 v1 v2 Q qh rh c1 c2 : Nat) : Prop :=
  qh * v1 + rh = x2 * 2^64 + x1 ∧ rh < 2^64 ∧ c1 = rh * 2^64 + x0 ∧ c2 = qh * v2 ∧ Q ≤ qh ∧ qh ≤ 2^64 + 1 ∧
    (qh = 2^64 + 1 → rh + v1 < 2^64)

theorem qdec_spec (x2 x1 x0 v1 v2 Q : Nat) (hx0 : x0 < 2^64) (hv1 : v1 < 2^64) (hv2 : v2 < 2^64)
    (hQa : ∀ qh rh, qh < 2^64 → qh * v1 + rh = x2 * 2^64 + x1 → qh * v2 ≤ rh * 2^64 + x0 → qh ≤ Q + 1)
    (d1 d1_2 qhat rhat cmp1 cmp2 : U128) (hd1 : d1.val = v1) (hd12 : d1_2.val = v2)
    (hI : QInv x2 x1 x0 v1 v2 Q qhat.val rhat.val cmp1.val cmp2.val) (hgt : Q < qhat.val) :
    (do
      let qhat1 ← qhat - 1#u128
      let rhat1 ← rhat + d1
      let i1 ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi rhat1
      if i1 != 0#u64
      then ok (ControlFlow.done qhat1)
      else
        let i2 ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo rhat1
        let i3 ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo cmp1
        let cmp11 ← math.u256_math.hi_lo i2 i3
        let cmp21 ← cmp2 - d1_2
        ok (ControlFlow.cont (qhat1, rhat1, cmp11, cmp21)) : Result (ControlFlow (U128 × U128 × U128 × U128) U128))
    ⦃ r => match r with
      | .cont (qh, rh, c1, c2) => QInv x2 x1 x0 v1 v2 Q qh.val rh.val c1.val c2.val ∧ qh.val < qhat.val
      | .done y => Q ≤ y.val ∧ y.val ≤ Q + 1 ∧ y.val < 2^64 ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hI
  have hmax : (U128.max : Nat) = 2^128 - 1 := by rw [U128.max_eq]; simp [U128.size, U128.numBits]
  step*
  step with hi_spec rhat1 as ⟨i1, hi1⟩
  split
  · rename_i hne
    have hi1' : i1.val ≠ 0 := by simpa using hne
    simp only [WP.spec_ok]
    have hr1 : 2^64 ≤ rhat1.val := by
      rw [hi1] at hi1'; omega
    have hlt : qhat1.val < 2^64 := by
      by_contra hc
      have hqb : qhat.val = 2^64 + 1 := by omega
      have := h7 hqb
      omega
    refine ⟨by omega, ?_, hlt⟩
    · apply hQa qhat1.val rhat1.val
      · exact hlt
      · rw [qhat1_post, rhat1_post, hd1]
        have : (qhat.val - 1) * v1 + v1 = qhat.val * v1 := by
          have e : qhat.val = (qhat.val - 1) + 1 := by omega
          conv_rhs => rw [e]
          ring
        omega
      · have : qhat1.val * v2 ≤ (2^64 - 1) * (2^64 - 1) := Nat.mul_le_mul (by omega) (by omega)
        have : 2^64 * 2^64 ≤ rhat1.val * 2^64 := Nat.mul_le_mul_right _ hr1
        omega
  · rename_i hne
    have hi10 : i1.val = 0 := by simpa using hne
    have hr1 : rhat1.val < 2^64 := by rw [hi1] at hi10; omega
    step with lo_spec rhat1 as ⟨i2, hi2⟩
    step with lo_spec cmp1 as ⟨i3, hi3⟩
    step with hi_lo_spec i2 i3 as ⟨cmp11, hc11⟩
    have hc2 : v2 ≤ cmp2.val := by
      rw [h4]
      have : 1 * v2 ≤ qhat.val * v2 := Nat.mul_le_mul_right _ (by omega)
      omega
    step*
    simp only [QInv]
    refine ⟨⟨?_, by omega, ?_, ?_, by omega, by omega, by omega⟩, by omega⟩
    · rw [qhat1_post, rhat1_post, hd1]
      have : (qhat.val - 1) * v1 + v1 = qhat.val * v1 := by
        have e : qhat.val = (qhat.val - 1) + 1 := by omega
        conv_rhs => rw [e]
        ring
      omega
    · rw [hc11, hi2, hi3, h3]
      have : (rhat.val * 2^64 + x0) % 2^64 = x0 := by omega
      rw [this, Nat.mod_eq_of_lt hr1]
    · rw [cmp21_post, h4, hd12, qhat1_post]
      have e : qhat.val = (qhat.val - 1) + 1 := by omega
      conv_lhs => rw [e]
      ring_nf; omega


theorem loop0_spec (x2 x1 x0 v1 v2 Q : Nat) (hx0 : x0 < 2^64) (hv1 : v1 < 2^64) (hv2 : v2 < 2^64)
    (hQa : ∀ qh rh, qh < 2^64 → qh * v1 + rh = x2 * 2^64 + x1 → qh * v2 ≤ rh * 2^64 + x0 → qh ≤ Q + 1)
    (hQb : ∀ qh rh, qh * v1 + rh = x2 * 2^64 + x1 → rh * 2^64 + x0 < qh * v2 → Q < qh)
    (hQd : Q < 2^64)
    (d1 d1_2 qhat rhat cmp1 cmp2 : U128) (hd1 : d1.val = v1) (hd12 : d1_2.val = v2)
    (hI : QInv x2 x1 x0 v1 v2 Q qhat.val rhat.val cmp1.val cmp2.val) :
    math.u256_math.div_loop_loop0 d1 qhat rhat d1_2 cmp1 cmp2 ⦃ y => Q ≤ y.val ∧ y.val ≤ Q + 1 ∧ y.val < 2^64 ⦄ := by
  unfold math.u256_math.div_loop_loop0
  apply loop.spec_decr_nat (fun p => p.1.val)
    (fun p => QInv x2 x1 x0 v1 v2 Q p.1.val p.2.1.val p.2.2.1.val p.2.2.2.val)
  · rintro ⟨qh, rh, c1, c2⟩ hinv
    simp only at hinv
    unfold math.u256_math.div_loop_loop0.body
    step with hi_spec qh as ⟨i, hi⟩
    split
    · rename_i hne
      have hi' : i.val ≠ 0 := by simpa using hne
      have hgt : Q < qh.val := by rw [hi] at hi'; omega
      apply WP.spec_mono (qdec_spec x2 x1 x0 v1 v2 Q hx0 hv1 hv2 hQa d1 d1_2 qh rh c1 c2 hd1 hd12 hinv hgt)
      intro r hr
      rcases r with ⟨⟨a, b, c, d⟩⟩ | y
      · exact hr
      · exact hr
    · rename_i hne
      have hi0 : i.val = 0 := by simpa using hne
      have hlt : qh.val < 2^64 := by rw [hi] at hi0; omega
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hinv
      split
      · rename_i hc
        have hgt : Q < qh.val := hQb qh.val rh.val h1 (by scalar_tac)
        apply WP.spec_mono (qdec_spec x2 x1 x0 v1 v2 Q hx0 hv1 hv2 hQa d1 d1_2 qh rh c1 c2 hd1 hd12
          ⟨h1, h2, h3, h4, h5, h6, h7⟩ hgt)
        intro r hr
        rcases r with ⟨⟨a, b, c, d⟩⟩ | y
        · exact hr
        · exact hr
      · rename_i hc
        simp only [WP.spec_ok]
        refine ⟨h5, hQa qh.val rh.val hlt h1 ?_, hlt⟩
        have : c2.val ≤ c1.val := by scalar_tac
        omega
  · exact hI

end LDProof

-- U256Div.lean: reusable lemmas for Orca U256Muldiv (div/shift/num_words/long division). Built 2026-12-14 (b-030 drill).
-- Depends on lib V1_wk_knuth (-> U0_checker_clean_LDA_LDB). All plain theorems, fully proven (std axioms only).
open Aeneas Aeneas.Std Result
open orca_whirlpool_math
set_option linter.all false
namespace LDProof
open math.u256_math

-- ===== WD.lean =====

def wd (x : U256Muldiv) (j : Nat) : Nat := (x.items.val[j]!).val

theorem W_wd (x : U256Muldiv) : W x = wd x 0 + 2^64 * (wd x 1 + 2^64 * (wd x 2 + 2^64 * wd x 3)) := by
  have hlen : x.items.val.length = 4 := x.items.property
  unfold W wd
  generalize x.items.val = l at *
  match l, hlen with
  | [u0, u1, u2, u3], _ => simp

theorem wd_lt (x : U256Muldiv) (j : Nat) : wd x j < 2^64 := by
  unfold wd; exact u64_lt _

theorem get_word_eq (x : U256Muldiv) (j : Usize) (hj : j.val < 4) :
    ∃ w : U64, x.get_word j = ok w ∧ w.val = wd x j.val := by
  have hlen : x.items.val.length = 4 := x.items.property
  unfold U256Muldiv.get_word wd
  have := Std.Array.index_usize_spec x.items j (by simp [Std.Array.length]; omega)
  obtain ⟨w, hw, hwv⟩ := spec_eq_ok this
  refine ⟨w, hw, ?_⟩
  rw [hwv]
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show j.val < x.items.val.length by omega)]

theorem get_word_u128_eq (x : U256Muldiv) (j : Usize) (hj : j.val < 4) :
    ∃ w : U128, x.get_word_u128 j = ok w ∧ w.val = wd x j.val := by
  obtain ⟨w, hw, hwv⟩ := get_word_eq x j hj
  unfold U256Muldiv.get_word_u128
  unfold U256Muldiv.get_word at hw
  rw [hw]
  refine ⟨UScalar.cast .U128 w, by simp, ?_⟩
  rw [UScalar.cast_val_eq, ← hwv]
  have := u64_lt w
  simp [UScalarTy.numBits]; omega

theorem update_word_eq (x : U256Muldiv) (j : Usize) (v : U64) (hj : j.val < 4) :
    ∃ y, x.update_word j v = ok y ∧ ∀ i, i < 4 → wd y i = if i = j.val then v.val else wd x i := by
  have hlen : x.items.val.length = 4 := x.items.property
  unfold U256Muldiv.update_word wd
  have := Std.Array.update_spec x.items j v (by simp [Std.Array.length]; omega)
  obtain ⟨a, ha, hav⟩ := spec_eq_ok this
  refine ⟨⟨a⟩, by simp [ha], fun i hi => ?_⟩
  simp only [hav]
  have hl2 : (x.items.set j v).val.length = 4 := (x.items.set j v).property
  by_cases hij : i = j.val
  · subst hij
    simp [Std.Array.set, List.getElem!_eq_getElem?_getD, List.getElem?_set]
    rw [if_pos hi]; rfl
  · simp [hij, Std.Array.set, List.getElem!_eq_getElem?_getD, List.getElem?_set]

theorem W_update (x y : U256Muldiv) (j : Nat) (hj : j < 4) (v : Nat)
    (hy : ∀ i, i < 4 → wd y i = if i = j then v else wd x i) :
    W y + wd x j * 2^(64*j) = W x + v * 2^(64*j) := by
  rw [W_wd y, W_wd x]
  have e0 := hy 0 (by omega); have e1 := hy 1 (by omega); have e2 := hy 2 (by omega); have e3 := hy 3 (by omega)
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> simp at e0 e1 e2 e3 <;> rw [e0, e1, e2, e3] <;> ring

theorem W_div_split (x : U256Muldiv) (j : Nat) (hj : j < 4) :
    W x / 2^(64*j) = (W x / 2^(64*(j+1))) * 2^64 + wd x j := by
  rw [W_wd x]
  have h0 := wd_lt x 0; have h1 := wd_lt x 1; have h2 := wd_lt x 2; have h3 := wd_lt x 3
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> norm_num <;> omega

theorem ldiv_step (N D k nj : Nat) (hD : 0 < D) (hk : k = N % D) :
    (N * 2^64 + nj) / D = (N / D) * 2^64 + (k * 2^64 + nj) / D ∧
    (N * 2^64 + nj) % D = (k * 2^64 + nj) % D := by
  have e : N * 2^64 + nj = (k * 2^64 + nj) + D * ((N / D) * 2^64) := by
    rw [hk]; have := Nat.mod_add_div N D
    calc N * 2^64 + nj = (N % D + D * (N / D)) * 2^64 + nj := by rw [this]
      _ = _ := by ring
  rw [e, Nat.add_mul_div_left _ _ hD, Nat.add_mul_mod_self_left]
  exact ⟨by ring, rfl⟩

-- ===== NW.lean =====

theorem num_words_spec (x : U256Muldiv) :
    U256Muldiv.num_words x ⦃ n => n.val ≤ 4 ∧
      (∀ j, n.val ≤ j → j < 4 → (x.items.val[j]!).val = 0) ∧
      (0 < n.val → (x.items.val[n.val - 1]!).val ≠ 0) ⦄ := by
  have hlen : x.items.val.length = 4 := x.items.property
  unfold U256Muldiv.num_words U256Muldiv.num_words_loop
  step*
  apply loop.spec_decr_nat (fun it => it.iter.end.val)
    (fun it => it.iter.start.val = 0 ∧ it.iter.end.val ≤ 4 ∧
      (∀ j, it.iter.end.val ≤ j → j < 4 → (x.items.val[j]!).val = 0))
  · rintro ⟨rg⟩ ⟨hs, he, hz⟩
    simp only at hs he hz
    unfold U256Muldiv.num_words_loop.body
    step with rev_next_spec rg
    split at o_post
    · obtain ⟨e, rfl, he1, hs1, he2⟩ := o_post
      simp only
      step*
      · rename_i hne
        have he4 : e.val < 4 := by omega
        refine ⟨by omega, fun j hj hj4 => hz j (by omega) hj4, fun _ => ?_⟩
        have hi2 : i2.val - 1 = e.val := by omega
        rw [hi2, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, ← i1_post]
        intro h0
        have : i1 = 0#u64 := by scalar_tac
        simp [this] at hne
      · rename_i hne
        have he4 : e.val < 4 := by omega
        refine ⟨by rw [hs1]; exact hs, by rw [he2]; omega, fun j hj hj4 => ?_, by rw [he2]; omega⟩
        rw [he2] at hj
        rcases Nat.lt_or_ge j rg.end.val with h | h
        · have hje : j = e.val := by omega
          subst hje
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, ← i1_post]
          simp at hne
          simp [hne]
        · exact hz j h hj4
    · rw [o_post]; simp
      intro j hj
      have := hz j (by omega) hj
      rw [List.getElem!_eq_getElem?_getD] at this
      exact this
  · simp_all [Array.to_slice, Slice.len]

theorem W_bounds_of_nw (x : U256Muldiv) (n : Nat) (hn : n ≤ 4)
    (hz : ∀ j, n ≤ j → j < 4 → (x.items.val[j]!).val = 0)
    (hnz : 0 < n → (x.items.val[n - 1]!).val ≠ 0) :
    W x < 2^(64*n) ∧ (0 < n → 2^(64*(n-1)) ≤ W x) := by
  have hlen : x.items.val.length = 4 := x.items.property
  unfold W
  generalize x.items.val = l at *
  match l, hlen with
  | [u0, u1, u2, u3], _ =>
    have h0 := u64_lt u0; have h1 := u64_lt u1; have h2 := u64_lt u2; have h3 := u64_lt u3
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl
    · have a := hz 0 (by omega) (by omega); have b := hz 1 (by omega) (by omega)
      have c := hz 2 (by omega) (by omega); have d := hz 3 (by omega) (by omega)
      simp at a b c d ⊢; omega
    · have b := hz 1 (by omega) (by omega)
      have c := hz 2 (by omega) (by omega); have d := hz 3 (by omega) (by omega)
      have e := hnz (by omega)
      simp at b c d e ⊢; omega
    · have c := hz 2 (by omega) (by omega); have d := hz 3 (by omega) (by omega)
      have e := hnz (by omega)
      simp at c d e ⊢; omega
    · have d := hz 3 (by omega) (by omega)
      have e := hnz (by omega)
      simp at d e ⊢; omega
    · have e := hnz (by omega)
      simp at e ⊢; omega

/-- word value is zero iff num_words = 0; dividend has fewer words than divisor → W n < W d. -/
theorem W_lt_of_nw_lt (x y : U256Muldiv) (nx ny : Nat) (hx : W x < 2^(64*nx)) (hy : 0 < ny → 2^(64*(ny-1)) ≤ W y)
    (h : nx < ny) : W x < W y := by
  have := hy (by omega)
  have : 2^(64*nx) ≤ 2^(64*(ny-1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem nw_ok (x : U256Muldiv) : ∃ k : Usize, U256Muldiv.num_words x = ok k ∧ k.val ≤ 4 ∧
      (∀ j, k.val ≤ j → j < 4 → (x.items.val[j]!).val = 0) ∧
      (0 < k.val → (x.items.val[k.val - 1]!).val ≠ 0) := spec_eq_ok (num_words_spec x)

theorem copy_eq (x : U256Muldiv) : U256Muldiv.copy x = ok x := by
  obtain ⟨y, hy, hyx⟩ := spec_eq_ok (copy_spec x)
  rw [hy]; cases x; cases y; simp only at hyx; rw [Std.Array.ext _ _ hyx]

theorem new00 : ∃ z, U256Muldiv.new 0#u128 0#u128 = ok z ∧ W z = 0 := by
  obtain ⟨z, hz, hW⟩ := spec_eq_ok (new_spec 0#u128 0#u128)
  exact ⟨z, hz, by simp_all⟩

theorem div_small_cases (n d q r : U256Muldiv) (rr : Bool)
    (h : U256Muldiv.div n d rr = ok (q, r))
    (hs : ∀ kn kd : Usize, U256Muldiv.num_words n = ok kn → U256Muldiv.num_words d = ok kd →
       kn.val = 0 ∨ kn.val < kd.val) :
    W q = W n / W d ∧ W r = (if rr then W n % W d else 0) := by
  obtain ⟨kn, hkn, hn4, hnz, hnnz⟩ := nw_ok n
  obtain ⟨kd, hkd, hd4, hdz, hdnz⟩ := nw_ok d
  obtain ⟨z, hz, hWz⟩ := new00
  have hbn := W_bounds_of_nw n kn.val hn4 hnz hnnz
  have hbd := W_bounds_of_nw d kd.val hd4 hdz hdnz
  unfold U256Muldiv.div at h
  rw [copy_eq, hz] at h
  simp only [bind_ok] at h
  rw [hkn, hkd] at h
  simp only [bind_ok] at h
  by_cases h0 : kn.val = 0
  · have hW0 : W n = 0 := by
      have := hbn.1; rw [h0] at this; simpa using this
    have hk : kn = 0#usize := by scalar_tac
    simp [hk, massert] at h
    by_cases hd0 : kd.val = 0
    · simp [hd0] at h
    · simp [hd0] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [hWz, hW0]
  · have hlt := (hs kn kd hkn hkd).resolve_left h0
    have hWlt := W_lt_of_nw_lt n d kn.val kd.val hbn.1 hbd.2 hlt
    have hk : kn ≠ 0#usize := by intro e; apply h0; rw [e]; rfl
    have hk' : kn < kd := by first | exact hlt | (show kn.val < kd.val; exact hlt) | simpa using hlt
    by_cases hd0 : kd.val = 0
    · omega
    · simp [hk, hk', massert, hd0] at h
      cases rr <;> simp at h <;> obtain ⟨rfl, rfl⟩ := h <;>
        simp [hWz, Nat.div_eq_of_lt hWlt, Nat.mod_eq_of_lt hWlt]

theorem try_ok (x : U256Muldiv) (k : Usize) (hk : k.val < 3)
    (hz : ∀ j, k.val ≤ j → j < 4 → (x.items.val[j]!).val = 0) :
    ∃ v : U128, x.try_into_u128 = ok (.Ok v) ∧ v.val = W x := by
  obtain ⟨w0, w1, w2, w3, hl, hW, _, _, _, _⟩ := W_words x
  obtain ⟨u0, u1, u2, u3, hl2, e0, e1, e2, e3⟩ := list4 _ _ _ _ _ hl
  have h2 := hz 2 (by omega) (by omega)
  have h3 := hz 3 (by omega) (by omega)
  rw [hl2] at h2 h3
  simp at h2 h3
  have hw2 : w2 = 0 := by omega
  have hw3 : w3 = 0 := by omega
  subst hw2 hw3
  obtain ⟨r, hr, v, rfl, hv⟩ := spec_eq_ok (try_into_spec x w0 w1 hl)
  exact ⟨v, hr, by rw [hW]; omega⟩


-- ===== L0.lean =====

theorem loop0_wk (n d : U256Muldiv) (D : Nat) (hD : wd d 0 = D) (hD0 : 0 < D) :
    ∀ st : core.iter.adapters.rev.Rev (core.ops.range.Range Usize) × U256Muldiv × U128,
    (st.1.iter.start.val = 0 ∧ st.1.iter.end.val ≤ 4 ∧ st.2.2.val = (W n / 2^(64*st.1.iter.end.val)) % D ∧
      (∀ i, st.1.iter.end.val ≤ i → i < 4 → True) ∧
      (∀ i, i < st.1.iter.end.val → wd st.2.1 i = 0) ∧
      W st.2.1 = (W n / 2^(64*st.1.iter.end.val)) / D * 2^(64*st.1.iter.end.val)) →
    wk (loop (fun (x : core.iter.adapters.rev.Rev (core.ops.range.Range Usize) × U256Muldiv × U128) =>
        U256Muldiv.div_loop0.body d n x.1 x.2.1 x.2.2) st)
      (fun r => W r.1 = W n / D ∧ r.2.val = W n % D) := by
  apply wk_loop _ (fun st => st.1.iter.end.val)
  rintro ⟨⟨rg⟩, Q, k⟩ ⟨hs, he, hk, -, hQz, hQ⟩
  simp only at hs he hk hQz hQ
  intro v hv
  unfold U256Muldiv.div_loop0.body at hv
  obtain ⟨⟨o, it1⟩, hnext, hpost⟩ := spec_eq_ok (rev_next_spec rg)
  rw [hnext] at hv
  simp only [bind_ok] at hv
  by_cases hlt : rg.start.val < rg.end.val
  · simp only [WP.uncurry'] at hpost
    rw [if_pos hlt] at hpost
    obtain ⟨e, rfl, he1, hs1, he2⟩ := hpost
    first | (dsimp only at hv) | (simp only [] at hv) | (simp at hv) | skip
    have he4 : e.val < 4 := by omega
    have hDlt : D < 2^64 := hD ▸ wd_lt d 0
    have hk_lt : k.val < D := hk ▸ Nat.mod_lt _ hD0
    obtain ⟨kl, hkl, hklv⟩ := spec_eq_ok (lo_spec k)
    obtain ⟨nj, hnj, hnjv⟩ := get_word_eq n e he4
    obtain ⟨d1, hd1, hd1v⟩ := spec_eq_ok (hi_lo_spec kl nj)
    obtain ⟨d2, hd2, hd2v⟩ := get_word_u128_eq d 0#usize (by simp)
    have hd2D : d2.val = D := by rw [hd2v, ← hD]; rfl
    have hd20 : d2.val ≠ 0 := by omega
    obtain ⟨q, hq, hqv⟩ := UScalar.div_spec d1 hd20
    have hklk : kl.val = k.val := by rw [hklv]; omega
    have hnjl := wd_lt n e.val
    have hd1lt : d1.val < D * 2^64 := by
      rw [hd1v, hklk, hnjv]
      have : (k.val + 1) * 2^64 ≤ D * 2^64 := Nat.mul_le_mul_right _ hk_lt
      omega
    have hqlt : q.val < 2^64 := by
      rw [hqv, hd2D]; exact Nat.div_lt_of_lt_mul hd1lt
    have hmul : d2.val * q.val ≤ d1.val := by rw [hqv]; exact Nat.mul_div_le _ _
    obtain ⟨i2, hi2, hi2v⟩ := spec_eq_ok (UScalar.mul_spec (x := d2) (y := q) (by have := u128_lt d1; simp only [UScalar.max, UScalarTy.numBits]; omega))
    obtain ⟨k1, hk1, hk1v, -⟩ := spec_eq_ok (UScalar.sub_spec (x := d1) (y := i2) (by omega))
    obtain ⟨ql, hql, hqlv⟩ := spec_eq_ok (lo_spec q)
    obtain ⟨Q1, hQ1, hQ1v⟩ := update_word_eq Q e ql he4
    simp only [hkl, hnj, hd1, hd2, hq, hi2, hk1, hql, hQ1, bind_ok] at hv
    rw [Result.ok.injEq] at hv; subst hv
    simp only
    have hsplit := W_div_split n e.val he4
    rw [← he1] at hk hQ hQz
    have hst := ldiv_step (W n / 2^(64*(e.val+1))) D k.val (wd n e.val) hD0 hk
    rw [← hsplit] at hst
    have hd1e : d1.val = k.val * 2^64 + wd n e.val := by rw [hd1v, hklk, hnjv]
    have hqlq : ql.val = q.val := by rw [hqlv]; omega
    have hwQ := W_update Q Q1 e.val he4 ql.val hQ1v
    rw [hQz e.val (by omega)] at hwQ
    refine ⟨⟨by rw [hs1]; exact hs, by rw [he2]; omega, ?_, fun _ _ _ => trivial, ?_, ?_⟩, by rw [he2]; omega⟩
    · rw [he2, hk1v, hst.2, hi2v, hqv, hd2D, hd1e]
      have := Nat.div_add_mod (k.val * 2 ^ 64 + wd n e.val) D
      omega
    · intro i hi
      rw [he2] at hi
      rw [hQ1v i (by omega), if_neg (by omega)]
      exact hQz i (by omega)
    · have h2 : 2^(64*(e.val+1)) = 2^64 * 2^(64*e.val) := by rw [← Nat.pow_add]; ring_nf
      rw [hqlq] at hwQ
      have hW1 : W Q1 = W Q + q.val * 2^(64*e.val) := by simpa using hwQ
      rw [he2, hW1, hQ, h2, hst.1, ← hd1e, ← hd2D, ← hqv]
      rw [h2]
      ring
  · simp only [WP.uncurry'] at hpost
    rw [if_neg hlt] at hpost
    subst hpost
    first | (dsimp only at hv) | (simp only [] at hv) | (simp at hv) | skip
    subst hv
    have h0 : rg.end.val = 0 := by omega
    rw [h0] at hk hQ
    simp at hk hQ
    exact ⟨hQ, hk⟩

-- ===== SH.lean =====

theorem sh1 (a s : Nat) (hs : s ≤ 64) :
    a * 2^s = (a / 2^(64-s)) * 2^64 + (a % 2^(64-s)) * 2^s ∧ (a % 2^(64-s)) * 2^s < 2^64 ∧
    (a * 2^s) % 2^64 = (a % 2^(64-s)) * 2^s := by
  have hB : (2:Nat)^64 = 2^(64-s) * 2^s := by rw [← Nat.pow_add]; congr 1; omega
  have hP' : 0 < 2^(64-s) := Nat.two_pow_pos _
  have hP : 0 < 2^s := Nat.two_pow_pos _
  have e1 : a * 2^s = (a / 2^(64-s)) * 2^64 + (a % 2^(64-s)) * 2^s := by
    rw [hB]; conv_lhs => rw [← Nat.div_add_mod a (2^(64-s))]
    ring
  have e2 : (a % 2^(64-s)) * 2^s < 2^64 := by
    rw [hB]; exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ hP') hP
  refine ⟨e1, e2, ?_⟩
  rw [e1, Nat.mul_comm (a / 2^(64-s)), Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt e2]

theorem shl_words (a0 a1 a2 a3 s : Nat) (hs : s ≤ 64)
    (h0 : a0 < 2^64) (h1 : a1 < 2^64) (h2 : a2 < 2^64) (h3 : a3 < 2^64) :
    ((a0 * 2^s) % 2^64) + 2^64 * ((((a1 * 2^s) % 2^64) + a0 / 2^(64-s)) + 2^64 * ((((a2 * 2^s) % 2^64) + a1 / 2^(64-s))
      + 2^64 * (((a3 * 2^s) % 2^64) + a2 / 2^(64-s))))
    = ((a0 + 2^64 * (a1 + 2^64 * (a2 + 2^64 * a3))) * 2^s) % 2^256 ∧
    (a1 * 2^s) % 2^64 + a0 / 2^(64-s) < 2^64 ∧ (a2 * 2^s) % 2^64 + a1 / 2^(64-s) < 2^64 ∧
    (a3 * 2^s) % 2^64 + a2 / 2^(64-s) < 2^64 ∧
    (a0 + 2^64 * (a1 + 2^64 * (a2 + 2^64 * a3))) * 2^s / 2^256 = a3 / 2^(64-s) := by
  have hB : (2:Nat)^64 = 2^(64-s) * 2^s := by rw [← Nat.pow_add]; congr 1; omega
  obtain ⟨e0, b0, m0⟩ := sh1 a0 s hs
  obtain ⟨e1, b1, m1⟩ := sh1 a1 s hs
  obtain ⟨e2, b2, m2⟩ := sh1 a2 s hs
  obtain ⟨e3, b3, m3⟩ := sh1 a3 s hs
  rw [m0, m1, m2, m3]
  generalize hP : 2^s = P at *
  generalize hP' : 2^(64-s) = P' at *
  have hPpos : 0 < P := by rw [← hP]; exact Nat.two_pow_pos _
  have hP'pos : 0 < P' := by rw [← hP']; exact Nat.two_pow_pos _
  -- quotient by P' is < P
  have q : ∀ a, a < 2^64 → a / P' < P := fun a ha => by
    apply Nat.div_lt_of_lt_mul; rw [← hB]; exact ha
  -- word bound: (a % P') * P + h < 2^64 when h < P
  have wb : ∀ a h, h < P → (a % P') * P + h < 2^64 := fun a h hh => by
    have : a % P' + 1 ≤ P' := Nat.mod_lt _ hP'pos
    have : (a % P' + 1) * P ≤ P' * P := Nat.mul_le_mul_right _ this
    rw [hB]; nlinarith
  have w1 := wb a1 _ (q a0 h0); have w2 := wb a2 _ (q a1 h1); have w3 := wb a3 _ (q a2 h2)
  have hR : (a0 % P') * P + 2^64 * ((a1 % P') * P + a0 / P' + 2^64 * ((a2 % P') * P + a1 / P' + 2^64 * ((a3 % P') * P + a2 / P'))) < 2^256 := by
    have : (a0 % P') * P < 2^64 := b0
    omega
  have eW : (a0 + 2^64 * (a1 + 2^64 * (a2 + 2^64 * a3))) * P =
      ((a0 % P') * P + 2^64 * ((a1 % P') * P + a0 / P' + 2^64 * ((a2 % P') * P + a1 / P' + 2^64 * ((a3 % P') * P + a2 / P'))))
      + (a3 / P') * 2^256 := by
    calc (a0 + 2^64 * (a1 + 2^64 * (a2 + 2^64 * a3))) * P
        = a0 * P + 2^64 * (a1 * P + 2^64 * (a2 * P + 2^64 * (a3 * P))) := by ring
      _ = _ := by rw [e0, e1, e2, e3]; ring
  refine ⟨?_, w1, w2, w3, ?_⟩
  · rw [eW, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hR]
  · rw [eW, Nat.add_mul_div_right _ _ (by norm_num), Nat.div_eq_of_lt hR, Nat.zero_add]

-- ===== SL.lean =====

def wsh (x : U256Muldiv) (s : Nat) (i : Nat) : Nat :=
  (wd x i * 2^s) % 2^64 + wd x (i - 1) / 2^(64 - s)

theorem or_disj (a b s : Nat) (hs : s ≤ 64) (hb : b < 2^s) :
    ((a * 2^s) % 2^64) ||| b = (a * 2^s) % 2^64 + b := by
  obtain ⟨-, -, m⟩ := sh1 a s hs
  rw [m, ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt hb]

theorem sl_loop1 (x : U256Muldiv) (s : U32) (hs0 : 0 < s.val) (hs : s.val < 64) :
    ∀ st : core.iter.adapters.rev.Rev (core.ops.range.Range Usize) × U256Muldiv,
    (st.1.iter.start.val = 1 ∧ 1 ≤ st.1.iter.end.val ∧ st.1.iter.end.val ≤ 4 ∧
      ∀ i, i < 4 → wd st.2 i = if i < st.1.iter.end.val then wd x i else wsh x s.val i) →
    wk (loop (fun (p : core.iter.adapters.rev.Rev (core.ops.range.Range Usize) × U256Muldiv) =>
        U256Muldiv.shift_left_loop1.body s p.1 p.2) st)
      (fun r => ∀ i, i < 4 → wd r i = if i < 1 then wd x i else wsh x s.val i) := by
  apply wk_loop _ (fun st => st.1.iter.end.val)
  rintro ⟨⟨rg⟩, res⟩ ⟨hs1, he1, he4, hw⟩
  simp only at hs1 he1 he4 hw
  intro v hv
  unfold U256Muldiv.shift_left_loop1.body at hv
  obtain ⟨⟨o, it1⟩, hnext, hpost⟩ := spec_eq_ok (rev_next_spec rg)
  rw [hnext] at hv
  simp only [bind_ok] at hv
  simp only [WP.uncurry'] at hpost
  by_cases hlt : rg.start.val < rg.end.val
  · rw [if_pos hlt] at hpost
    obtain ⟨e, rfl, hee, hs2, he2⟩ := hpost
    simp at hv
    have hlen : res.items.val.length = 4 := res.items.property
    have ei4 : e.val < 4 := by omega
    have ei1 : 1 ≤ e.val := by omega
    obtain ⟨i1, hi1, hi1v⟩ := spec_eq_ok (Std.Array.index_usize_spec res.items e (by simp [Std.Array.length]; omega))
    obtain ⟨i2, hi2, hi2v, -⟩ := spec_eq_ok (UScalar.ShiftLeft_spec i1 s (2^64) (by simp [UScalarTy.numBits]; omega) (by first | rfl | simp [U64.size, U64.numBits] | decide))
    obtain ⟨i3, hi3, hi3v⟩ := spec_eq_ok (Usize.sub_spec (x := e) (y := 1#usize) (by simp; omega))
    obtain ⟨i4, hi4, hi4v⟩ := spec_eq_ok (Std.Array.index_usize_spec res.items i3 (by simp [Std.Array.length]; omega))
    obtain ⟨i5, hi5, hi5v, -⟩ := spec_eq_ok (UScalar.sub_spec (x := U64_RESOLUTION) (y := s) (by simp [U64_RESOLUTION]; omega))
    obtain ⟨i6, hi6, hi6v, -⟩ := spec_eq_ok (UScalar.ShiftRight_spec i4 i5 (by simp [UScalarTy.numBits, U64_RESOLUTION] at hi5v ⊢; omega))
    obtain ⟨a, ha, hav⟩ := spec_eq_ok (Std.Array.update_spec res.items e (i2 ||| i6) (by simp [Std.Array.length]; omega))
    simp only [hi1, hi2, hi3, hi4, hi5, hi6, ha, bind_ok, lift] at hv
    rw [Result.ok.injEq] at hv
    subst hv
    have hwe : wd res e.val = wd x e.val := by rw [hw e.val ei4, if_pos (by omega)]
    have hwe1 : wd res (e.val - 1) = wd x (e.val - 1) := by rw [hw (e.val-1) (by omega), if_pos (by omega)]
    have hi1n : i1.val = wd x e.val := by rw [← hwe, hi1v]; unfold wd; simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show e.val < res.items.val.length by omega)]
    have hi3n : i3.val = e.val - 1 := by simp at hi3v; omega
    have hi4n : i4.val = wd x (e.val - 1) := by
      rw [← hwe1, hi4v]; unfold wd; rw [List.getElem!_eq_getElem?_getD, ← hi3n, List.getElem?_eq_getElem (by omega)]; simp
    have hi5n : i5.val = 64 - s.val := by rw [hi5v]; first | (simp [U64_RESOLUTION]) | (unfold U64_RESOLUTION; simp) | decide
    have hval : (i2 ||| i6).val = wsh x s.val e.val := by
      rw [UScalar.val_or, hi2v, hi6v, hi1n, hi4n, hi5n, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
      unfold wsh
      apply or_disj _ _ _ (by omega)
      have := wd_lt x (e.val - 1)
      apply Nat.div_lt_of_lt_mul
      rw [← Nat.pow_add]; rw [show 64 - s.val + s.val = 64 by omega]; exact this
    have hl2 : (res.items.set e (i2 ||| i6)).val.length = 4 := (res.items.set e (i2 ||| i6)).property
    refine ⟨⟨by simp only; rw [hs2]; exact hs1, by simp only; rw [he2]; omega, by simp only; rw [he2]; omega, ?_⟩, by simp only; rw [he2]; omega⟩
    intro i hi
    simp only
    rw [he2]
    unfold wd
    rw [hav]
    by_cases hie : i = e.val
    · subst hie
      simp [Std.Array.set, List.getElem!_eq_getElem?_getD, List.getElem?_set, ei4]
      rw [← UScalar.val_or]; exact hval
    · simp [hie, Std.Array.set, List.getElem!_eq_getElem?_getD, List.getElem?_set]
      have := hw i hi
      unfold wd at this
      rw [List.getElem!_eq_getElem?_getD] at this
      rw [this]
      by_cases h1 : i < e.val
      · rw [if_pos (by omega), if_pos h1]; simp [List.getElem!_eq_getElem?_getD]
      · rw [if_neg (by omega), if_neg h1]
  · rw [if_neg hlt] at hpost
    subst hpost
    simp at hv
    subst hv
    intro i hi
    have : rg.end.val = 1 := by omega
    rw [hw i hi, this]

theorem W_lt (x : U256Muldiv) : W x < 2^256 := by
  rw [W_wd x]; have := wd_lt x 0; have := wd_lt x 1; have := wd_lt x 2; have := wd_lt x 3; omega

theorem rev_td (r : core.ops.range.Range Usize) :
    core.iter.traits.iterator.Iterator.rev.trait_default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize) r = ok ⟨r⟩ := by
  rfl

theorem sl_loop0 (x : U256Muldiv) (s : U32) (hs : s.val < 64) :
    U256Muldiv.shift_left_loop0 s x = ok (s, x) := by
  unfold U256Muldiv.shift_left_loop0
  rw [loop.eq_1]
  have : ¬ (s ≥ U64_RESOLUTION) := by
    intro h; have : (U64_RESOLUTION).val ≤ s.val := h
    have : (U64_RESOLUTION).val = 64 := by first | (simp [U64_RESOLUTION]) | (unfold U64_RESOLUTION; simp) | decide
    omega
  simp [U256Muldiv.shift_left_loop0.body, this]

theorem shift_left_W (x : U256Muldiv) (s : U32) (hs : s.val < 64) :
    wk (x.shift_left s) (fun y => W y = (W x * 2^s.val) % 2^256 ∧ W x * 2^s.val / 2^256 = wd x 3 / 2^(64 - s.val)) := by
  intro v hv
  unfold U256Muldiv.shift_left at hv
  have hc : (UScalar.cast .U32 NUM_WORDS).val = 4 := by simp [NUM_WORDS]
  have hr : (U64_RESOLUTION).val = 64 := by first | (simp [U64_RESOLUTION]) | (unfold U64_RESOLUTION; simp) | decide
  obtain ⟨i1, hi1, hi1v⟩ := spec_eq_ok (UScalar.mul_spec (x := U64_RESOLUTION) (y := UScalar.cast .U32 NUM_WORDS)
    (by rw [hc, hr]; first | scalar_tac | decide | (simp [UScalar.max]; decide)))
  have hge : ¬ (s ≥ i1) := by
    intro h; have : i1.val ≤ s.val := h
    rw [hi1v, hc, hr] at this; omega
  simp only [lift, bind_ok, hi1, hge, if_false, copy_eq, sl_loop0 x s hs] at hv
  have hsplit := shl_words (wd x 0) (wd x 1) (wd x 2) (wd x 3) s.val (by omega) (wd_lt x 0) (wd_lt x 1) (wd_lt x 2) (wd_lt x 3)
  rw [← W_wd x] at hsplit
  by_cases hs0 : s = 0#u32
  · simp [hs0] at hv
    subst hv
    have hs00 : s.val = 0 := by rw [hs0]; rfl
    exact ⟨by rw [hs00, pow_zero, mul_one, Nat.mod_eq_of_lt (W_lt x)],
      by rw [hs00, pow_zero, mul_one, Nat.sub_zero, Nat.div_eq_of_lt (W_lt x), Nat.div_eq_of_lt (wd_lt x 3)]⟩
  · have hs0' : 0 < s.val := by
      rcases Nat.eq_zero_or_pos s.val with h | h
      · exact absurd (by scalar_tac : s = 0#u32) hs0
      · exact h
    simp [hs0, rev_td] at hv
    obtain ⟨r2, hl, hrest⟩ := bind_inv hv
    have hpost := sl_loop1 x s hs0' hs (⟨⟨1#usize, NUM_WORDS⟩⟩, x)
      ⟨rfl, by simp [NUM_WORDS], by simp [NUM_WORDS], fun i hi => by simp [NUM_WORDS]; intro h; omega⟩
    unfold U256Muldiv.shift_left_loop1 at hl
    have hw := hpost r2 hl
    have hlen : r2.items.val.length = 4 := r2.items.property
    obtain ⟨i2, hi2, hi2v⟩ := spec_eq_ok (Std.Array.index_usize_spec r2.items 0#usize (by simp [Std.Array.length]))
    obtain ⟨i3, hi3, hi3v, -⟩ := spec_eq_ok (UScalar.ShiftLeft_spec i2 s (2^64) (by simp [UScalarTy.numBits]; omega) (by first | rfl | simp [U64.size, U64.numBits] | decide))
    obtain ⟨a, ha, hav⟩ := spec_eq_ok (Std.Array.update_spec r2.items 0#usize i3 (by simp [Std.Array.length]))
    simp only [hi2, hi3, ha, bind_ok, Result.ok.injEq] at hrest
    subst hrest
    have hw0 := hw 0 (by omega); have hw1 := hw 1 (by omega); have hw2 := hw 2 (by omega); have hw3 := hw 3 (by omega)
    simp [wsh] at hw0 hw1 hw2 hw3
    have hi2n : i2.val = wd x 0 := by rw [← hw0, hi2v]; unfold wd; simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show 0 < r2.items.val.length by omega)]
    refine ⟨?_, hsplit.2.2.2.2⟩
    rw [← hsplit.1, W_wd]
    unfold wd
    rw [hav]
    unfold wd at hw1 hw2 hw3
    simp [Std.Array.set, List.getElem!_eq_getElem?_getD, List.getElem?_set] at hw1 hw2 hw3 ⊢
    rw [hw1, hw2, hw3, hi3v, Nat.shiftLeft_eq, hi2n]
    unfold wd
    simp [List.getElem!_eq_getElem?_getD]

-- ===== LZ.lean =====

theorem lz_spec (w : U64) (hw : w.val ≠ 0) :
    (core.num.U64.leading_zeros w).val < 64 ∧
    2^63 ≤ w.val * 2^(core.num.U64.leading_zeros w).val ∧ w.val * 2^(core.num.U64.leading_zeros w).val < 2^64 := by
  have hwlt : w.val < 2^64 := by scalar_tac
  have hbv : w.bv.toNat = w.val := rfl
  have hne : w.bv ≠ 0 := by intro h; apply hw; rw [← hbv, h]; rfl
  have hlog1 : 2 ^ Nat.log 2 w.val ≤ w.val := Nat.pow_log_le_self 2 hw
  have hlog2 : w.val < 2 ^ (Nat.log 2 w.val + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hL : Nat.log 2 w.val < 64 := by
    by_contra h
    have : 2^64 ≤ 2 ^ Nat.log 2 w.val := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hv : (core.num.U64.leading_zeros w).val = 63 - Nat.log 2 w.val := by
    change (BitVec.ofNat 32 (BitVec.leadingZeros w.bv)).toNat = _
    rw [BitVec.toNat_ofNat, BitVec.leadingZeros, if_neg hne, hbv]
    omega
  rw [hv]
  refine ⟨by omega, ?_, ?_⟩
  · calc 2^63 = 2 ^ Nat.log 2 w.val * 2^(63 - Nat.log 2 w.val) := by rw [← Nat.pow_add]; congr 1; omega
      _ ≤ _ := Nat.mul_le_mul_right _ hlog1
  · calc w.val * 2^(63 - Nat.log 2 w.val) < 2 ^ (Nat.log 2 w.val + 1) * 2^(63 - Nat.log 2 w.val) :=
          Nat.mul_lt_mul_of_pos_right hlog2 (Nat.two_pow_pos _)
      _ = 2^64 := by rw [← Nat.pow_add]; congr 1; omega

-- ===== MS.lean =====

theorem fwd_next_spec (r : core.ops.range.Range Usize) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize r
    ⦃ o r' => if r.start.val < r.end.val then
        (o = some r.start ∧ r'.start.val = r.start.val + 1 ∧ r'.end = r.end)
      else o = none ⦄ := by
  by_cases h : r.start.val < r.end.val
  · simp only [h, if_true]
    exact core.iter.range.IteratorRange.next_UScalar_some_spec (fun _ => rfl)
      (fun a b => by simp [core.cmp.PartialOrdUsize, core.cmp.impls.PartialOrdUsize.lt]) r h
  · simp only [h, if_false]
    apply WP.spec_mono (core.iter.range.IteratorRange.next_UScalar_none_spec
      (fun a b => by simp [core.cmp.PartialOrdUsize, core.cmp.impls.PartialOrdUsize.lt]) r (by omega))
    rintro ⟨o, r'⟩ ho; simp only [WP.uncurry'] at ho ⊢; exact ho.1

def win (x : U256Muldiv) (j : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => win x j i + wd x (j + i) * 2^(64 * i)

theorem win_congr (a b : U256Muldiv) (j i : Nat) (h : ∀ t, t < i → wd a (j + t) = wd b (j + t)) :
    win a j i = win b j i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [win]; rw [ih (fun t ht => h t (by omega)), h i (by omega)]

theorem msub_word (x k p : Nat) (hx : x < 2^64) (hk : k < 2^64) (hp : p ≤ (2^64-1)*(2^64-1)) :
    x + (((p / 2^64) % 2^64 + (2^64 - (((x + (2^128 - k)) % 2^128 + (2^128 - p % 2^64)) % 2^128 / 2^64) % 2^64)) % 2^64) * 2^64
      = ((x + (2^128 - k)) % 2^128 + (2^128 - p % 2^64)) % 2^128 % 2^64 + k + p := by
  omega

theorem msub_loop (index : Usize) (dv : U256Muldiv) (qhat : U128) (hq : qhat.val < 2^64)
    (n0 : U256Muldiv) (kd : Nat) (hik : index.val + kd ≤ 4) :
    ∀ st : core.ops.range.Range Usize × U256Muldiv × U128,
    (st.1.end.val = kd ∧ st.1.start.val ≤ kd ∧ st.2.2.val < 2^64 ∧
      (∀ t, t < 4 → (t < index.val ∨ index.val + st.1.start.val ≤ t) → wd st.2.1 t = wd n0 t) ∧
      win n0 index.val st.1.start.val + st.2.2.val * 2^(64 * st.1.start.val)
        = win st.2.1 index.val st.1.start.val + qhat.val * win dv 0 st.1.start.val) →
    wk (loop (fun (p : core.ops.range.Range Usize × U256Muldiv × U128) =>
        math.u256_math.div_loop_loop1.body index dv qhat p.1 p.2.1 p.2.2) st)
      (fun r => r.2.val < 2^64 ∧
        (∀ t, t < 4 → (t < index.val ∨ index.val + kd ≤ t) → wd r.1 t = wd n0 t) ∧
        win n0 index.val kd + r.2.val * 2^(64 * kd) = win r.1 index.val kd + qhat.val * win dv 0 kd) := by
  apply wk_loop _ (fun st => st.1.end.val - st.1.start.val)
  rintro ⟨rg, D, k⟩ ⟨he, hs, hk, hD, hinv⟩
  simp only at he hs hk hD hinv
  intro v hv
  unfold math.u256_math.div_loop_loop1.body at hv
  obtain ⟨⟨o, r1⟩, hnext, hpost⟩ := spec_eq_ok (fwd_next_spec rg)
  rw [hnext] at hv
  simp only [bind_ok] at hv
  simp only [WP.uncurry'] at hpost
  by_cases hlt : rg.start.val < rg.end.val
  · rw [if_pos hlt] at hpost
    obtain ⟨rfl, hs1, he1⟩ := hpost
    simp at hv
    have hi4 : index.val + rg.start.val < 4 := by omega
    obtain ⟨vi, hvi, hviv⟩ := get_word_u128_eq dv rg.start (by omega)
    have hvlt := wd_lt dv rg.start.val
    have hqv : qhat.val * vi.val ≤ (2^64-1)*(2^64-1) := by
      rw [hviv]; exact Nat.mul_le_mul (by omega) (by omega)
    obtain ⟨p, hp, hpv⟩ := spec_eq_ok (UScalar.mul_spec (x := qhat) (y := vi)
      (by simp only [UScalar.max, UScalarTy.numBits]; omega))
    obtain ⟨i2, hi2, hi2v⟩ := spec_eq_ok (Usize.add_spec (x := index) (y := rg.start) (by scalar_tac))
    obtain ⟨xi, hxi, hxiv⟩ := get_word_u128_eq D i2 (by omega)
    obtain ⟨i5, hi5, hi5v⟩ := spec_eq_ok (lo_u128_spec p)
    obtain ⟨i6, hi6, hi6v⟩ := spec_eq_ok (lo_spec (core.num.U128.wrapping_sub (core.num.U128.wrapping_sub xi k) i5))
    obtain ⟨D1, hD1, hD1v⟩ := update_word_eq D i2 i6 (by omega)
    have hr : (U64_RESOLUTION).val = 64 := by first | (simp [U64_RESOLUTION]) | (unfold U64_RESOLUTION; simp) | decide
    obtain ⟨i7, hi7, hi7v, -⟩ := spec_eq_ok (UScalar.ShiftRight_spec p U64_RESOLUTION (by rw [hr]; simp [UScalarTy.numBits]))
    obtain ⟨i9, hi9, hi9v, -⟩ := spec_eq_ok (UScalar.ShiftRight_spec (core.num.U128.wrapping_sub (core.num.U128.wrapping_sub xi k) i5) U64_RESOLUTION (by rw [hr]; simp [UScalarTy.numBits]))
    simp only [hvi, hp, hi2, hxi, hi5, hi6, hD1, hi7, hi9, bind_ok, lift] at hv
    rw [Result.ok.injEq] at hv
    subst hv
    simp only
    have hXD : wd D (index.val + rg.start.val) = wd n0 (index.val + rg.start.val) := hD _ hi4 (Or.inr (by omega))
    have hi2n : i2.val = index.val + rg.start.val := hi2v
    have hX : xi.val = wd n0 (index.val + rg.start.val) := by rw [hxiv, hi2n, hXD]
    have hXlt := wd_lt n0 (index.val + rg.start.val)
    have key := msub_word (wd n0 (index.val + rg.start.val)) k.val p.val hXlt hk (by rw [hpv]; exact hqv)
    have ht : (core.num.U128.wrapping_sub (core.num.U128.wrapping_sub xi k) i5).val
        = ((wd n0 (index.val + rg.start.val) + (2^128 - k.val)) % 2^128 + (2^128 - p.val % 2^64)) % 2^128 := by
      have hs128 : UScalar.size UScalarTy.U128 = 2^128 := by first | simp [UScalar.size_def] | simp [UScalar.size] | decide
      simp only [core.num.U128.wrapping_sub_val_eq, hX, hi5v, hs128]
    generalize hT : (core.num.U128.wrapping_sub (core.num.U128.wrapping_sub xi k) i5) = T at *
    have hk1 : (UScalar.cast UScalarTy.U128 (core.num.U64.wrapping_sub (UScalar.cast UScalarTy.U64 i7) (UScalar.cast UScalarTy.U64 i9))).val
        = ((p.val / 2^64) % 2^64 + (2^64 - (T.val / 2^64) % 2^64)) % 2^64 := by
      simp only [UScalar.cast_val_eq, core.num.U64.wrapping_sub_val_eq, hi7v, hi9v, Nat.shiftRight_eq_div_pow, hr]
      have : (UScalar.size UScalarTy.U64) = 2^64 := by first | simp [UScalar.size_def] | simp [UScalar.size] | decide
      rw [this]
      simp only [UScalarTy.numBits]
      have h1 : ((p.val / 2^64) % 2^64 + (2^64 - (T.val / 2^64) % 2^64)) % 2^64 < 2^64 := Nat.mod_lt _ (by norm_num)
      omega
    generalize hK : (UScalar.cast UScalarTy.U128 (core.num.U64.wrapping_sub (UScalar.cast UScalarTy.U64 i7) (UScalar.cast UScalarTy.U64 i9))) = K1 at *
    have hnew : i6.val = T.val % 2^64 := hi6v
    rw [← ht, ← hk1, ← hnew] at key
    have hrs : r1.start.val = rg.start.val + 1 := hs1
    have hre : r1.end.val = kd := by rw [he1]; exact he
    have hD1o : ∀ t, t < 4 → t ≠ index.val + rg.start.val → wd D1 t = wd D t := fun t ht hne => by
      rw [hD1v t ht, if_neg (by rw [hi2n]; exact hne)]
    have hD1i : wd D1 (index.val + rg.start.val) = i6.val := by rw [hD1v _ hi4, if_pos hi2n.symm]
    refine ⟨⟨hre, by omega, by rw [hk1]; exact Nat.mod_lt _ (by norm_num), ?_, ?_⟩, by omega⟩
    · intro t ht hor
      rw [hD1o t ht (by omega)]
      exact hD t ht (by omega)
    · rw [hrs]
      simp only [win]
      rw [win_congr D1 D index.val rg.start.val (fun t htt => hD1o _ (by omega) (by omega)), hD1i, Nat.zero_add, ← hviv]
      have hpw : 2^(64 * (rg.start.val + 1)) = 2^64 * 2^(64 * rg.start.val) := by rw [← Nat.pow_add]; ring_nf
      rw [hpw]
      have key2 := congrArg (· * 2^(64 * rg.start.val)) key
      try simp only at key2
      rw [hpv] at key2
      generalize (2:Nat)^(64 * rg.start.val) = Bi at *
      generalize (2:Nat)^64 = B at *
      generalize hNEW : T.val % B = NEW at *
      zify at key2 hinv ⊢
      first | linarith [key2, hinv] | nlinarith [key2, hinv]
  · rw [if_neg hlt] at hpost
    subst hpost
    simp at hv
    subst hv
    have : rg.start.val = kd := by omega
    rw [this] at hD hinv
    exact ⟨hk, hD, hinv⟩

theorem addb_word (x v k : Nat) (hx : x < 2^64) (hv : v < 2^64) (hk : k ≤ 1) :
    ((x + v) % 2^128 + k) % 2^128 % 2^64 + (((x + v) % 2^128 + k) % 2^128 / 2^64) * 2^64 = x + v + k ∧
    ((x + v) % 2^128 + k) % 2^128 / 2^64 ≤ 1 := by
  omega

theorem addb_loop (index : Usize) (dv : U256Muldiv) (n0 : U256Muldiv) (kd : Nat) (hik : index.val + kd ≤ 4) :
    ∀ st : core.ops.range.Range Usize × U256Muldiv × U128 × U128,
    (st.1.end.val = kd ∧ st.1.start.val ≤ kd ∧ st.2.2.1.val ≤ 1 ∧
      (∀ t, t < 4 → (t < index.val ∨ index.val + st.1.start.val ≤ t) → wd st.2.1 t = wd n0 t) ∧
      win n0 index.val st.1.start.val + win dv 0 st.1.start.val
        = win st.2.1 index.val st.1.start.val + st.2.2.1.val * 2^(64 * st.1.start.val)) →
    wk (loop (fun (p : core.ops.range.Range Usize × U256Muldiv × U128 × U128) =>
        math.u256_math.div_loop_loop2.body index dv p.1 p.2.1 p.2.2.1 p.2.2.2) st)
      (fun r => r.2.val ≤ 1 ∧
        (∀ t, t < 4 → (t < index.val ∨ index.val + kd ≤ t) → wd r.1 t = wd n0 t) ∧
        win n0 index.val kd + win dv 0 kd = win r.1 index.val kd + r.2.val * 2^(64 * kd)) := by
  apply wk_loop _ (fun st => st.1.end.val - st.1.start.val)
  rintro ⟨rg, D, k, t0⟩ ⟨he, hs, hk, hD, hinv⟩
  simp only at he hs hk hD hinv
  intro v hv
  unfold math.u256_math.div_loop_loop2.body at hv
  obtain ⟨⟨o, r1⟩, hnext, hpost⟩ := spec_eq_ok (fwd_next_spec rg)
  rw [hnext] at hv
  simp only [bind_ok] at hv
  simp only [WP.uncurry'] at hpost
  by_cases hlt : rg.start.val < rg.end.val
  · rw [if_pos hlt] at hpost
    obtain ⟨rfl, hs1, he1⟩ := hpost
    simp at hv
    have hi4 : index.val + rg.start.val < 4 := by omega
    obtain ⟨i1, hi1, hi1v⟩ := spec_eq_ok (Usize.add_spec (x := index) (y := rg.start) (by scalar_tac))
    have hi1n : i1.val = index.val + rg.start.val := hi1v
    obtain ⟨xi, hxi, hxiv⟩ := get_word_u128_eq D i1 (by omega)
    obtain ⟨vi, hvi, hviv⟩ := get_word_u128_eq dv rg.start (by omega)
    obtain ⟨i5, hi5, hi5v⟩ := spec_eq_ok (lo_spec (core.num.U128.wrapping_add (core.num.U128.wrapping_add xi vi) k))
    obtain ⟨D1, hD1, hD1v⟩ := update_word_eq D i1 i5 (by omega)
    have hr : (U64_RESOLUTION).val = 64 := by first | (simp [U64_RESOLUTION]) | (unfold U64_RESOLUTION; simp) | decide
    obtain ⟨k1, hk1, hk1v, -⟩ := spec_eq_ok (UScalar.ShiftRight_spec (core.num.U128.wrapping_add (core.num.U128.wrapping_add xi vi) k) U64_RESOLUTION (by rw [hr]; simp [UScalarTy.numBits]))
    simp only [hi1, hxi, hvi, hi5, hD1, hk1, bind_ok, lift] at hv
    rw [Result.ok.injEq] at hv
    subst hv
    simp only
    have hXD : wd D (index.val + rg.start.val) = wd n0 (index.val + rg.start.val) := hD _ hi4 (Or.inr (by omega))
    have hX : xi.val = wd n0 (index.val + rg.start.val) := by rw [hxiv, hi1n, hXD]
    have hs128 : UScalar.size UScalarTy.U128 = 2^128 := by first | simp [UScalar.size_def] | simp [UScalar.size] | decide
    have ht : (core.num.U128.wrapping_add (core.num.U128.wrapping_add xi vi) k).val
        = ((wd n0 (index.val + rg.start.val) + wd dv rg.start.val) % 2^128 + k.val) % 2^128 := by
      simp only [core.num.U128.wrapping_add_val_eq, hX, hviv, hs128]
    generalize hT : (core.num.U128.wrapping_add (core.num.U128.wrapping_add xi vi) k) = T at *
    have key := addb_word (wd n0 (index.val + rg.start.val)) (wd dv rg.start.val) k.val (wd_lt _ _) (wd_lt _ _) hk
    rw [← ht] at key
    have hk1n : k1.val = T.val / 2^64 := by rw [hk1v, hr, Nat.shiftRight_eq_div_pow]
    have hnew : i5.val = T.val % 2^64 := hi5v
    rw [← hk1n, ← hnew] at key
    have hrs : r1.start.val = rg.start.val + 1 := hs1
    have hre : r1.end.val = kd := by rw [he1]; exact he
    have hD1o : ∀ t, t < 4 → t ≠ index.val + rg.start.val → wd D1 t = wd D t := fun t ht hne => by
      rw [hD1v t ht, if_neg (by rw [hi1n]; exact hne)]
    have hD1i : wd D1 (index.val + rg.start.val) = i5.val := by rw [hD1v _ hi4, if_pos hi1n.symm]
    refine ⟨⟨hre, by omega, key.2, ?_, ?_⟩, by omega⟩
    · intro t ht hor
      rw [hD1o t ht (by omega)]
      exact hD t ht (by omega)
    · rw [hrs]
      simp only [win]
      rw [win_congr D1 D index.val rg.start.val (fun t htt => hD1o _ (by omega) (by omega)), hD1i, Nat.zero_add]
      have hpw : 2^(64 * (rg.start.val + 1)) = 2^64 * 2^(64 * rg.start.val) := by rw [← Nat.pow_add]; ring_nf
      rw [hpw]
      have key2 := congrArg (· * 2^(64 * rg.start.val)) key.1
      try simp only at key2
      generalize (2:Nat)^(64 * rg.start.val) = Bi at *
      generalize (2:Nat)^64 = B at *
      zify at key2 hinv ⊢
      first | linarith [key2, hinv] | nlinarith [key2, hinv]
  · rw [if_neg hlt] at hpost
    subst hpost
    simp at hv
    subst hv
    have : rg.start.val = kd := by omega
    rw [this] at hD hinv
    exact ⟨hk, hD, hinv⟩

-- ===== M.lean (div_loop0_W) =====
theorem div_loop0_W (n d : U256Muldiv) (kn : Usize) (hkn : kn.val ≤ 4) (hn : W n < 2^(64*kn.val))
    (z : U256Muldiv) (hz : W z = 0) (hzw : ∀ i, i < 4 → wd z i = 0)
    (hd : 0 < wd d 0) (Q : U256Muldiv) (k : U128)
    (h : U256Muldiv.div_loop0 ⟨⟨0#usize, kn⟩⟩ d n z 0#u128 = ok (Q, k)) :
    W Q = W n / wd d 0 ∧ k.val = W n % wd d 0 := by
  unfold U256Muldiv.div_loop0 at h
  have := loop0_wk n d (wd d 0) rfl hd (⟨⟨0#usize, kn⟩⟩, z, 0#u128)
    ⟨rfl, hkn, by simp [Nat.div_eq_of_lt hn], fun _ _ _ => trivial, fun i hi => hzw i (by simp at hi; omega),
     by simp [hz, Nat.div_eq_of_lt hn]⟩
  exact this _ h



-- ===== SR.lean =====

theorem shr_words (a0 a1 a2 a3 s : Nat) (hs : s ≤ 64) :
    (a0 / 2^s + (a1 * 2^(64-s)) % 2^64) + 2^64 * ((a1 / 2^s + (a2 * 2^(64-s)) % 2^64) + 2^64 * ((a2 / 2^s + (a3 * 2^(64-s)) % 2^64)
      + 2^64 * (a3 / 2^s)))
    = (a0 + 2^64 * (a1 + 2^64 * (a2 + 2^64 * a3))) / 2^s := by
  have hB : (2:Nat)^64 = 2^s * 2^(64-s) := by rw [← Nat.pow_add]; congr 1; omega
  obtain ⟨-, -, m1⟩ := sh1 a1 (64 - s) (by omega)
  obtain ⟨-, -, m2⟩ := sh1 a2 (64 - s) (by omega)
  obtain ⟨-, -, m3⟩ := sh1 a3 (64 - s) (by omega)
  have e : 64 - (64 - s) = s := by omega
  rw [e] at m1 m2 m3
  rw [m1, m2, m3]
  have hPpos : 0 < 2^s := Nat.two_pow_pos _
  have d0 := Nat.div_add_mod a0 (2^s); have d1 := Nat.div_add_mod a1 (2^s)
  have d2 := Nat.div_add_mod a2 (2^s); have d3 := Nat.div_add_mod a3 (2^s)
  have r0 := Nat.mod_lt a0 hPpos
  rw [hB]
  generalize 2^(64-s) = Q at *
  generalize 2^s = P at *
  generalize a0 / P = h0 at *; generalize a0 % P = q0 at *
  generalize a1 / P = h1 at *; generalize a1 % P = q1 at *
  generalize a2 / P = h2 at *; generalize a2 % P = q2 at *
  generalize a3 / P = h3 at *; generalize a3 % P = q3 at *
  subst d0 d1 d2 d3
  have eW : P * h0 + q0 + P * Q * (P * h1 + q1 + P * Q * (P * h2 + q2 + P * Q * (P * h3 + q3)))
      = q0 + (h0 + q1 * Q + P * Q * (h1 + q2 * Q + P * Q * (h2 + q3 * Q + P * Q * h3))) * P := by ring
  rw [eW, Nat.add_mul_div_right _ _ hPpos, Nat.div_eq_of_lt r0, Nat.zero_add]

def wsr (x : U256Muldiv) (s : Nat) (i : Nat) : Nat :=
  wd x i / 2^s + (wd x (i + 1) * 2^(64 - s)) % 2^64

theorem sr_loop1 (x : U256Muldiv) (s : U32) (hs0 : 0 < s.val) (hs : s.val < 64) :
    ∀ st : core.ops.range.Range Usize × U256Muldiv,
    (st.1.end.val = 3 ∧ st.1.start.val ≤ 3 ∧
      ∀ i, i < 4 → wd st.2 i = if i < st.1.start.val then wsr x s.val i else wd x i) →
    wk (loop (fun (p : core.ops.range.Range Usize × U256Muldiv) =>
        U256Muldiv.shift_right_loop1.body s p.1 p.2) st)
      (fun r => ∀ i, i < 4 → wd r i = if i < 3 then wsr x s.val i else wd x i) := by
  apply wk_loop _ (fun st => st.1.end.val - st.1.start.val)
  rintro ⟨rg, res⟩ ⟨he, hs1, hw⟩
  simp only at he hs1 hw
  intro v hv
  unfold U256Muldiv.shift_right_loop1.body at hv
  obtain ⟨⟨o, r1⟩, hnext, hpost⟩ := spec_eq_ok (fwd_next_spec rg)
  rw [hnext] at hv
  simp only [bind_ok] at hv
  simp only [WP.uncurry'] at hpost
  by_cases hlt : rg.start.val < rg.end.val
  · rw [if_pos hlt] at hpost
    obtain ⟨rfl, hsn, hen⟩ := hpost
    simp at hv
    have hlen : res.items.val.length = 4 := res.items.property
    have ei3 : rg.start.val < 3 := by omega
    obtain ⟨i1, hi1, hi1v⟩ := spec_eq_ok (Std.Array.index_usize_spec res.items rg.start (by simp [Std.Array.length]; omega))
    obtain ⟨i2, hi2, hi2v, -⟩ := spec_eq_ok (UScalar.ShiftRight_spec i1 s (by simp [UScalarTy.numBits]; omega))
    obtain ⟨i3, hi3, hi3v⟩ := spec_eq_ok (Usize.add_spec (x := rg.start) (y := 1#usize) (by scalar_tac))
    obtain ⟨i4, hi4, hi4v⟩ := spec_eq_ok (Std.Array.index_usize_spec res.items i3 (by simp [Std.Array.length] at hi3v ⊢; omega))
    obtain ⟨i5, hi5, hi5v, -⟩ := spec_eq_ok (UScalar.sub_spec (x := U64_RESOLUTION) (y := s) (by simp [U64_RESOLUTION]; omega))
    have hi5n : i5.val = 64 - s.val := by rw [hi5v]; first | (simp [U64_RESOLUTION]) | (unfold U64_RESOLUTION; simp) | decide
    obtain ⟨i6, hi6, hi6v, -⟩ := spec_eq_ok (UScalar.ShiftLeft_spec i4 i5 (2^64) (by rw [hi5n]; simp [UScalarTy.numBits]; omega) (by first | rfl | simp [U64.size, U64.numBits] | decide))
    obtain ⟨a, ha, hav⟩ := spec_eq_ok (Std.Array.update_spec res.items rg.start (i2 ||| i6) (by simp [Std.Array.length]; omega))
    simp only [hi1, hi2, hi3, hi4, hi5, hi6, ha, bind_ok, lift] at hv
    rw [Result.ok.injEq] at hv
    subst hv
    have hwe : wd res rg.start.val = wd x rg.start.val := by rw [hw _ (by omega), if_neg (by omega)]
    have hwe1 : wd res (rg.start.val + 1) = wd x (rg.start.val + 1) := by rw [hw _ (by omega), if_neg (by omega)]
    have hi1n : i1.val = wd x rg.start.val := by rw [← hwe, hi1v]; unfold wd; simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show rg.start.val < res.items.val.length by omega)]
    have hi3n : i3.val = rg.start.val + 1 := by simpa using hi3v
    have hi4n : i4.val = wd x (rg.start.val + 1) := by
      rw [← hwe1, hi4v]; unfold wd; rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show rg.start.val + 1 < res.items.val.length by omega)]; simp [hi3n]
    have hval : (i2 ||| i6).val = wsr x s.val rg.start.val := by
      rw [UScalar.val_or, hi2v, hi6v, hi1n, hi4n, hi5n, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
      unfold wsr
      rw [Nat.lor_comm]
      have := or_disj (wd x (rg.start.val + 1)) (wd x rg.start.val / 2^s.val) (64 - s.val) (by omega) (by
        have := wd_lt x rg.start.val
        apply Nat.div_lt_of_lt_mul
        rw [← Nat.pow_add, show s.val + (64 - s.val) = 64 by omega]; exact this)
      rw [this]; ring
    refine ⟨⟨by simp only; rw [hen]; exact he, by simp only; omega, ?_⟩, by simp only; rw [hen]; omega⟩
    intro i hi
    simp only
    rw [hsn]
    unfold wd
    rw [hav]
    by_cases hie : i = rg.start.val
    · subst hie
      simp [Std.Array.set, List.getElem!_eq_getElem?_getD, List.getElem?_set, hi]
      rw [← UScalar.val_or]; exact hval
    · simp [hie, Std.Array.set, List.getElem!_eq_getElem?_getD, List.getElem?_set]
      have := hw i hi
      unfold wd at this
      rw [List.getElem!_eq_getElem?_getD] at this
      rw [this]
      by_cases h1 : i < rg.start.val
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]; simp [List.getElem!_eq_getElem?_getD]
  · rw [if_neg hlt] at hpost
    subst hpost
    simp at hv
    subst hv
    intro i hi
    have : rg.start.val = 3 := by omega
    rw [hw i hi, this]

theorem sr_loop0 (x : U256Muldiv) (s : U32) (hs : s.val < 64) :
    U256Muldiv.shift_right_loop0 s x = ok (s, x) := by
  unfold U256Muldiv.shift_right_loop0
  rw [loop.eq_1]
  have : ¬ (s ≥ U64_RESOLUTION) := by
    intro h; have : (U64_RESOLUTION).val ≤ s.val := h
    have : (U64_RESOLUTION).val = 64 := by first | (simp [U64_RESOLUTION]) | (unfold U64_RESOLUTION; simp) | decide
    omega
  simp [U256Muldiv.shift_right_loop0.body, this]

theorem shift_right_W (x : U256Muldiv) (s : U32) (hs : s.val < 64) :
    wk (x.shift_right s) (fun y => W y = W x / 2^s.val) := by
  intro v hv
  unfold U256Muldiv.shift_right at hv
  have hc : (UScalar.cast .U32 NUM_WORDS).val = 4 := by simp [NUM_WORDS]
  have hr : (U64_RESOLUTION).val = 64 := by first | (simp [U64_RESOLUTION]) | (unfold U64_RESOLUTION; simp) | decide
  obtain ⟨i1, hi1, hi1v⟩ := spec_eq_ok (UScalar.mul_spec (x := U64_RESOLUTION) (y := UScalar.cast .U32 NUM_WORDS)
    (by rw [hc, hr]; first | scalar_tac | decide | (simp [UScalar.max]; decide)))
  have hge : ¬ (s ≥ i1) := by
    intro h; have : i1.val ≤ s.val := h
    rw [hi1v, hc, hr] at this; omega
  simp only [lift, bind_ok, hi1, hge, if_false, copy_eq, sr_loop0 x s hs] at hv
  have hsplit := shr_words (wd x 0) (wd x 1) (wd x 2) (wd x 3) s.val (by omega)
  rw [← W_wd x] at hsplit
  by_cases hs0 : s = 0#u32
  · simp [hs0] at hv
    subst hv
    have hs00 : s.val = 0 := by rw [hs0]; rfl
    rw [hs00]; simp
  · have hs0' : 0 < s.val := by
      rcases Nat.eq_zero_or_pos s.val with h | h
      · exact absurd (by scalar_tac : s = 0#u32) hs0
      · exact h
    simp [hs0] at hv
    obtain ⟨i2, hi2, hi2v⟩ := spec_eq_ok (Usize.sub_spec (x := NUM_WORDS) (y := 1#usize) (by simp [NUM_WORDS]))
    simp only [hi2, bind_ok] at hv
    obtain ⟨r2, hl, hrest⟩ := bind_inv hv
    have hi2n : i2.val = 3 := by simp [NUM_WORDS] at hi2v; omega
    have hpost := sr_loop1 x s hs0' hs (⟨0#usize, i2⟩, x)
      ⟨hi2n, by simp, fun i hi => by simp⟩
    unfold U256Muldiv.shift_right_loop1 at hl
    have hw := hpost r2 hl
    have hlen : r2.items.val.length = 4 := r2.items.property
    obtain ⟨i3, hi3, hi3v⟩ := spec_eq_ok (Std.Array.index_usize_spec r2.items 3#usize (by simp [Std.Array.length]))
    obtain ⟨i4, hi4, hi4v, -⟩ := spec_eq_ok (UScalar.ShiftRight_spec i3 s (by simp [UScalarTy.numBits]; omega))
    obtain ⟨a, ha, hav⟩ := spec_eq_ok (Std.Array.update_spec r2.items 3#usize i4 (by simp [Std.Array.length]))
    simp only [hi3, hi4, ha, bind_ok, Result.ok.injEq] at hrest
    subst hrest
    have hw0 := hw 0 (by omega); have hw1 := hw 1 (by omega); have hw2 := hw 2 (by omega); have hw3 := hw 3 (by omega)
    simp [wsr] at hw0 hw1 hw2 hw3
    have hi3n : i3.val = wd x 3 := by rw [← hw3, hi3v]; unfold wd; simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show 3 < r2.items.val.length by omega)]
    rw [← hsplit, W_wd]
    unfold wd
    rw [hav]
    unfold wd at hw0 hw1 hw2
    simp [Std.Array.set, List.getElem!_eq_getElem?_getD, List.getElem?_set] at hw0 hw1 hw2 ⊢
    rw [hw0, hw1, hw2, hi4v, Nat.shiftRight_eq_div_pow, hi3n]
    unfold wd
    simp [List.getElem!_eq_getElem?_getD]


-- ===== DG.lean (Knuth digit correction, pure Nat) =====

/-- Knuth D step, no add-back case: borrow k ≤ top word. -/
theorem digit_noadd (X V M Q qh low k xm Dn : Nat) (hV : 0 < V) (hVM : V ≤ M) (hDn : Dn < M)
    (hX : X = low + xm * M) (hms : low + k * M = Dn + qh * V) (hQ : Q = X / V) (hQq : Q ≤ qh) (hk : k ≤ xm) :
    qh = X / V ∧ xm - k = 0 ∧ Dn = X % V := by
  have e : X = qh * V + (Dn + (xm - k) * M) := by
    have : xm * M = k * M + (xm - k) * M := by rw [← Nat.add_mul]; congr 1; omega
    rw [hX, this]; omega
  have hle : qh * V ≤ X := by omega
  have hq1 : qh ≤ X / V := (Nat.le_div_iff_mul_le hV).2 hle
  have hqe : qh = X / V := by omega
  have hR : Dn + (xm - k) * M = X % V := by
    have := Nat.div_add_mod X V
    rw [← hqe] at this
    have : V * qh = qh * V := Nat.mul_comm _ _
    omega
  have hRlt : Dn + (xm - k) * M < M := by
    have := Nat.mod_lt X hV; omega
  have h0 : xm - k = 0 := by
    rcases Nat.eq_zero_or_pos (xm - k) with h | h
    · exact h
    · have : M ≤ (xm - k) * M := Nat.le_mul_of_pos_left M h
      omega
  refine ⟨hqe, h0, ?_⟩
  rw [h0, Nat.zero_mul, Nat.add_zero] at hR; exact hR

/-- Knuth D step, add-back case: borrow k > top word. After adding V back with carry k2: -/
theorem digit_add (X V M Q qh low k xm Dn Dn' k2 : Nat) (hV : 0 < V) (hVM : V ≤ M) (hDn : Dn < M) (hDn' : Dn' < M)
    (hX : X = low + xm * M) (hms : low + k * M = Dn + qh * V) (hQ : Q = X / V) (hQq : Q ≤ qh) (hqQ : qh ≤ Q + 1)
    (hk : xm < k) (hadd : Dn + V = Dn' + k2 * M) :
    qh = X / V + 1 ∧ k2 = k - xm ∧ Dn' = X % V := by
  have e : X + (k - xm) * M = Dn + qh * V := by
    have : k * M = xm * M + (k - xm) * M := by rw [← Nat.add_mul]; congr 1; omega
    rw [hX]; omega
  have hpos : M ≤ (k - xm) * M := Nat.le_mul_of_pos_left M (by omega)
  have hlt : X < qh * V := by omega
  have hq1 : X / V < qh := by
    by_contra h
    have : qh * V ≤ X / V * V := Nat.mul_le_mul_right _ (by omega)
    have := Nat.div_mul_le_self X V
    omega
  have hqe : qh = X / V + 1 := by omega
  have hdm := Nat.div_add_mod X V
  have hmod := Nat.mod_lt X hV
  -- X % V + (k - xm) * M = Dn + V  (using qh = X/V + 1)
  have e2 : X % V + (k - xm) * M = Dn + V := by
    rw [hqe, Nat.add_mul, Nat.one_mul] at e
    have : V * (X / V) = X / V * V := Nat.mul_comm _ _
    omega
  -- so X % V + (k-xm) M = Dn' + k2 M
  have e3 : X % V + (k - xm) * M = Dn' + k2 * M := by omega
  have hk2 : k2 = k - xm := by
    rcases Nat.lt_trichotomy k2 (k - xm) with h | h | h
    · exfalso
      have : (k2 + 1) * M ≤ (k - xm) * M := Nat.mul_le_mul_right _ h
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    · exact h
    · exfalso
      have : (k - xm + 1) * M ≤ k2 * M := Nat.mul_le_mul_right _ h
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
  refine ⟨hqe, hk2, ?_⟩
  rw [hk2] at e3; omega

end LDProof

open Aeneas Aeneas.Std Result
open orca_whirlpool_math
set_option linter.all false
namespace LDProof
open math.u256_math

def topw (D : U256Muldiv) (c : Nat) (i : Nat) : Nat := if i = 4 then c else wd D i

theorem win_lt (x : U256Muldiv) (j i : Nat) : win x j i < 2^(64 * i) := by
  induction i with
  | zero => simp [win]
  | succ i ih =>
    simp only [win]
    have h1 := wd_lt x (j + i)
    have : 2^(64 * (i+1)) = 2^(64*i) * 2^64 := by rw [← Nat.pow_add]; ring_nf
    rw [this]
    have : wd x (j+i) * 2^(64*i) ≤ (2^64 - 1) * 2^(64*i) := Nat.mul_le_mul_right _ (by omega)
    have : (2^64 - 1) * 2^(64*i) + 2^(64*i) = 2^(64*i) * 2^64 := by
      rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm]; have := Nat.one_le_two_pow (n := 64*i)
      have : 2^(64*i) ≤ 2^(64*i) * 2^64 := Nat.le_mul_of_pos_right _ (by norm_num)
      omega
    omega

theorem win_split2 (x : U256Muldiv) (j m : Nat) (hm : 2 ≤ m) :
    win x j m = win x j (m-2) + ((wd x (j+m-1) * 2^64 + wd x (j+m-2))) * 2^(64*(m-2)) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m-2, by omega⟩
  simp only [win, show r + 2 - 2 = r by omega, show j + (r+2) - 1 = j + (r+1) by omega,
    show j + (r+2) - 2 = j + r by omega]
  have : 2^(64*(r+1)) = 2^64 * 2^(64*r) := by rw [← Nat.pow_add]; ring_nf
  rw [this]; ring

theorem W_win (x : U256Muldiv) (m : Nat) (hm : m ≤ 4) (hz : ∀ t, m ≤ t → t < 4 → wd x t = 0) :
    W x = win x 0 m := by
  rw [W_wd]
  have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;> simp only [win] <;>
    (try rw [hz 0 (by omega) (by omega)]) <;> (try rw [hz 1 (by omega) (by omega)]) <;>
    (try rw [hz 2 (by omega) (by omega)]) <;> (try rw [hz 3 (by omega) (by omega)]) <;> ring_nf


theorem gw128_oob (x : U256Muldiv) : x.get_word_u128 4#usize = fail .arrayOutOfBounds := by
  unfold U256Muldiv.get_word_u128
  have hlen : x.items.val.length = 4 := x.items.property
  simp [Std.Array.index_usize, hlen]

theorem div_loop_step (j m : Usize) (D dv Q : U256Muldiv) (c : U64)
    (hm2 : 2 ≤ m.val) (hjm : j.val + m.val ≤ 4)
    (hdz : ∀ t, m.val ≤ t → t < 4 → wd dv t = 0) (hnorm : 2^63 ≤ wd dv (m.val - 1))
    (hwin : win D j.val m.val + topw D c.val (j.val + m.val) * 2^(64 * m.val) < W dv * 2^64)
    (Q' D' : U256Muldiv) (c' : U64)
    (h : div_loop j m D c dv Q = ok ((Q', D'), c')) :
    let X := win D j.val m.val + topw D c.val (j.val + m.val) * 2^(64 * m.val)
    (∀ t, t < 4 → wd Q' t = if t = j.val then X / W dv else wd Q t) ∧
    win D' j.val m.val = X % W dv ∧ topw D' c'.val (j.val + m.val) = 0 ∧
    (∀ t, t < 4 → (t < j.val ∨ j.val + m.val < t) → wd D' t = wd D t) ∧
    (j.val + m.val < 4 → c' = c) := by
  intro X
  have hN4 : NUM_WORDS = 4#usize := by simp [NUM_WORDS]
  have hb : (2:Nat)^64 = 18446744073709551616 := by norm_num
  unfold math.u256_math.div_loop at h
  simp only [hN4] at h
  obtain ⟨i, hi, hiv⟩ := spec_eq_ok (Usize.add_spec (x := j) (y := m) (by scalar_tac))
  have hin : i.val = j.val + m.val := hiv
  rw [hi] at h; simp only [bind_ok] at h
  -- top word
  obtain ⟨dh, hdh, h⟩ := bind_inv h
  have hdhv : dh.val = topw D c.val (j.val + m.val) := by
    by_cases e : i.val = 4
    · have : i = 4#usize := by scalar_tac
      simp [this] at hdh; subst hdh; simp [topw, ← hin, e]
    · have : i ≠ 4#usize := by intro hh; apply e; rw [hh]; rfl
      obtain ⟨w, hw, hwv⟩ := get_word_eq D i (by omega)
      simp [this, hw] at hdh; subst hdh; simp [topw, ← hin, e, hwv]
  obtain ⟨i1, hi1, hi1v, -⟩ := spec_eq_ok (Usize.sub_spec (x := i) (y := 1#usize) (by simp; omega))
  obtain ⟨x1w, hx1w, hx1wv⟩ := get_word_eq D i1 (by simp at hi1v; omega)
  obtain ⟨d0, hd0, hd0v⟩ := spec_eq_ok (hi_lo_spec dh x1w)
  obtain ⟨i3, hi3, hi3v, -⟩ := spec_eq_ok (Usize.sub_spec (x := m) (y := 1#usize) (by simp; omega))
  obtain ⟨d1, hd1, hd1v⟩ := get_word_u128_eq dv i3 (by simp at hi3v; omega)
  have hv1 : d1.val = wd dv (m.val - 1) := by rw [hd1v]; simp at hi3v; rw [hi3v]
  have hd10 : d1.val ≠ 0 := by omega
  obtain ⟨qh0, hqh0, hqh0v⟩ := UScalar.div_spec d0 hd10
  have hmul0 : d1.val * qh0.val ≤ d0.val := by rw [hqh0v]; exact Nat.mul_div_le _ _
  obtain ⟨i4, hi4, hi4v⟩ := spec_eq_ok (UScalar.mul_spec (x := d1) (y := qh0) (by have := u128_lt d0; simp only [UScalar.max, UScalarTy.numBits]; omega))
  obtain ⟨rh0, hrh0, hrh0v, -⟩ := spec_eq_ok (UScalar.sub_spec (x := d0) (y := i4) (by omega))
  obtain ⟨i5, hi5, hi5v, -⟩ := spec_eq_ok (Usize.sub_spec (x := i) (y := 2#usize) (by simp; omega))
  obtain ⟨x0w, hx0w, hx0wv⟩ := get_word_eq D i5 (by simp at hi5v; omega)
  obtain ⟨i6, hi6, hi6v, -⟩ := spec_eq_ok (Usize.sub_spec (x := m) (y := 2#usize) (by simp; omega))
  obtain ⟨d12, hd12, hd12v⟩ := get_word_u128_eq dv i6 (by simp at hi6v; omega)
  obtain ⟨i7, hi7, hi7v⟩ := spec_eq_ok (lo_spec rh0)
  obtain ⟨cmp1, hcmp1, hcmp1v⟩ := spec_eq_ok (hi_lo_spec i7 x0w)
  simp only [hi1, hx1w, hd0, hi3, hd1, hqh0, hi4, hrh0, hi5, hx0w, hi6, hd12, hi7, hcmp1, bind_ok, lift] at h
  -- pure values
  have hx1 : x1w.val = wd D (j.val + m.val - 1) := by rw [hx1wv]; simp at hi1v; rw [hi1v, hin]
  have hx0 : x0w.val = wd D (j.val + m.val - 2) := by rw [hx0wv]; simp at hi5v; rw [hi5v, hin]
  have hv2 : d12.val = wd dv (m.val - 2) := by rw [hd12v]; simp at hi6v; rw [hi6v]
  set x2 := topw D c.val (j.val + m.val) with hx2def
  set x1 := wd D (j.val + m.val - 1)
  set x0 := wd D (j.val + m.val - 2)
  set v1 := wd dv (m.val - 1)
  set v2 := wd dv (m.val - 2)
  set B := 2^(64 * (m.val - 2)) with hBdef
  set Xr := win D j.val (m.val - 2)
  set Vr := win dv 0 (m.val - 2)
  have hBpos : 0 < B := Nat.two_pow_pos _
  have hXr : Xr < B := win_lt _ _ _
  have hVr : Vr < B := win_lt _ _ _
  have hx2lt : x2 < 2^64 := by
    rw [hx2def]; unfold topw; split
    · exact u64_lt c
    · exact wd_lt _ _
  have hx1lt : x1 < 2^64 := wd_lt _ _
  have hx0lt : x0 < 2^64 := wd_lt _ _
  have hv1lt : v1 < 2^64 := wd_lt _ _
  have hv2lt : v2 < 2^64 := wd_lt _ _
  have hM : 2^(64 * m.val) = 2^64 * 2^64 * B := by
    rw [hBdef, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have hXe : X = ((x2 * 2^64 + x1) * 2^64 + x0) * B + Xr := by
    show win D j.val m.val + x2 * 2^(64 * m.val) = _
    rw [win_split2 D j.val m.val hm2, hM]; ring
  have hVe : W dv = ((v1 * 2^64 + v2) * B + Vr) := by
    rw [W_win dv m.val (by omega) hdz, win_split2 dv 0 m.val hm2]
    simp only [Nat.zero_add]; ring
  set V := W dv with hVdef
  have hXV : X < 2^64 * V := by rw [Nat.mul_comm]; exact hwin
  have hx2v1 : x2 ≤ v1 := knuth_e (2^64) x2 x1 x0 v1 v2 Xr Vr B hBpos hv2lt hVr (by rw [← hXe, ← hVe]; exact hXV)
  have hkf := knuth_f (2^64) x2 x1 v1 hx2v1 hx1lt (by omega)
  have hd0e : d0.val = x2 * 2^64 + x1 := by rw [hd0v, hdhv, hx1]
  have hqh0e : qh0.val = (x2 * 2^64 + x1) / v1 := by rw [hqh0v, hd0e, hv1]
  have hrh0e : rh0.val = (x2 * 2^64 + x1) % v1 := by
    rw [hrh0v, hi4v, hd0e, hqh0e, hv1]; have := Nat.div_add_mod (x2 * 2^64 + x1) v1; omega
  have hrhlt : rh0.val < v1 := by rw [hrh0e]; exact Nat.mod_lt _ (by omega)
  have hq0le : qh0.val ≤ 2^64 + 1 := by rw [hqh0e]; exact hkf.1
  have hcmp2 : (core.num.U128.wrapping_mul qh0 d12).val = qh0.val * v2 := by
    rw [core.num.U128.wrapping_mul_val_eq, hv2]
    have hs128 : UScalar.size UScalarTy.U128 = 2^128 := by first | simp [UScalar.size_def] | simp [UScalar.size] | decide
    rw [hs128]; apply Nat.mod_eq_of_lt
    have : qh0.val * v2 ≤ (2^64 + 1) * (2^64 - 1) := Nat.mul_le_mul hq0le (by omega)
    omega
  have hQd : X / V < 2^64 := knuth_d (2^64) X V hXV
  have hQa : ∀ qh rh, qh < 2^64 → qh * v1 + rh = x2 * 2^64 + x1 → qh * v2 ≤ rh * 2^64 + x0 → qh ≤ X / V + 1 := by
    intro qh rh hq hd hc
    have := knuth_a (2^64) x2 x1 x0 v1 v2 Xr Vr B qh rh hBpos hVr (by omega) hq hd hc
    rwa [← hXe, ← hVe] at this
  have hQb : ∀ qh rh, qh * v1 + rh = x2 * 2^64 + x1 → rh * 2^64 + x0 < qh * v2 → X / V < qh := by
    intro qh rh hd hc
    have := knuth_b (2^64) x2 x1 x0 v1 v2 Xr Vr B qh rh hBpos hXr hd hc
    rwa [← hXe, ← hVe] at this
  have hQc : X / V ≤ (x2 * 2^64 + x1) / v1 := by
    have := knuth_c (2^64) x2 x1 x0 v1 v2 Xr Vr B hBpos hXr hx0lt (by omega)
    rwa [← hXe, ← hVe] at this
  have hI : QInv x2 x1 x0 v1 v2 (X / V) qh0.val rh0.val cmp1.val (core.num.U128.wrapping_mul qh0 d12).val := by
    refine ⟨?_, by omega, ?_, hcmp2, by rw [hqh0e]; exact hQc, hq0le, ?_⟩
    · rw [hqh0e, hrh0e]; have := Nat.div_add_mod (x2 * 2^64 + x1) v1; rw [Nat.mul_comm]; omega
    · have e7 : rh0.val % 2^64 = rh0.val := Nat.mod_eq_of_lt (by omega)
      rw [hcmp1v, hi7v, hx0, e7]
    · intro e; rw [hrh0e]; rw [hqh0e] at e; exact hkf.2 e
  obtain ⟨qh1, hqh1, hqh1v⟩ := spec_eq_ok (loop0_spec x2 x1 x0 v1 v2 (X / V) hx0lt hv1lt hv2lt hQa hQb hQd d1 d12 qh0 rh0 cmp1 _ hv1 hv2 hI)
  rw [hqh1] at h; simp only [bind_ok] at h
  obtain ⟨⟨D1, k⟩, hl1, h⟩ := bind_inv h
  have hms := msub_loop j dv qh1 hqh1v.2.2 D m.val hjm (⟨0#usize, m⟩, D, 0#u128)
    ⟨rfl, by simp, by simp, fun _ _ _ => rfl, by simp [win]⟩ (D1, k) (by unfold div_loop_loop1 at hl1; exact hl1)
  simp only at hms
  obtain ⟨hklt, hD1o, hD1e⟩ := hms
  have hs128 : UScalar.size UScalarTy.U128 = 2^128 := by first | simp [UScalar.size_def] | simp [UScalar.size] | decide
  have hVw : V = win dv 0 m.val := W_win dv m.val (by omega) hdz
  rw [← hVw] at hD1e
  set M := 2^(64 * m.val) with hMdef
  have hVM : V ≤ M := by rw [hVw]; exact (win_lt _ _ _).le
  have hVpos : 0 < V := by
    rw [hVe]; have : 0 < v1 * 2^64 := Nat.mul_pos (by omega) (by norm_num)
    have : 0 < (v1 * 2^64 + v2) * B := Nat.mul_pos (Nat.lt_of_lt_of_le this (Nat.le_add_right _ _)) hBpos
    exact Nat.lt_of_lt_of_le this (Nat.le_add_right _ _)
  have hDn : win D1 j.val m.val < M := win_lt _ _ _
  have hXl : X = win D j.val m.val + x2 * M := rfl
  have hMpos : 0 < M := Nat.two_pow_pos _
  simp at h
  by_cases e4 : i.val = 4
  · have hi4 : i = 4#usize := by scalar_tac
    simp only [hi4, if_true, bind_ok] at h
    obtain ⟨tl, htl, htlv⟩ := spec_eq_ok (lo_spec (core.num.U128.wrapping_sub (UScalar.cast UScalarTy.U128 c) k))
    simp [htl] at h
    have hcv : (UScalar.cast UScalarTy.U128 c).val = x2 := by
      rw [hx2def]; simp only [topw, ← hin, e4, if_true]; simp
    by_cases hk : k.val ≤ x2
    · have hcc : c.val = x2 := by rw [hx2def]; simp only [topw, ← hin, e4, if_true]
      have hng : ¬ (c.val < k.val) := by
        omega
      simp only [hng, if_false] at h
      obtain ⟨ql, hql, hqlv⟩ := spec_eq_ok (lo_spec qh1)
      obtain ⟨Q1, hQ1, hQ1v⟩ := update_word_eq Q j ql (by omega)
      simp only [hql, hQ1, bind_ok] at h
      rw [Result.ok.injEq] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      obtain ⟨hqe, hz, hDe⟩ := digit_noadd X V M (X / V) qh1.val (win D j.val m.val) k.val x2 (win D1 j.val m.val)
        hVpos hVM hDn hXl hD1e rfl hqh1v.1 hk
      refine ⟨?_, hDe, ?_, ?_, ?_⟩
      · intro t ht; rw [hQ1v t ht]; split
        · rw [hqlv, hqe]; exact Nat.mod_eq_of_lt hQd
        · rfl
      · simp only [topw, ← hin, e4, if_true]
        rw [htlv, core.num.U128.wrapping_sub_val_eq, hs128, hcv]
        have : k.val = x2 := by omega
        rw [this]; omega
      · intro t ht hor; exact hD1o t ht (by omega)
      · intro hh; omega
    · have hcc : c.val = x2 := by rw [hx2def]; simp only [topw, ← hin, e4, if_true]
      have hgt : c.val < k.val := by
        omega
      simp only [hgt, if_true] at h
      obtain ⟨q2, -, h⟩ := bind_inv h
      obtain ⟨⟨D3, k1⟩, -, h⟩ := bind_inv h
      simp [gw128_oob] at h
  · have hi4 : i ≠ 4#usize := by intro hh; apply e4; rw [hh]; rfl
    simp only [hi4, if_false, bind_ok] at h
    have hilt : i.val < 4 := by omega
    obtain ⟨dhd, hdhd, hdhdv⟩ := get_word_u128_eq D1 i hilt
    have hdx : dhd.val = x2 := by
      rw [hdhdv, hD1o _ hilt (by omega), hx2def]; simp only [topw, ← hin, e4, if_false]
    obtain ⟨tl, htl, htlv⟩ := spec_eq_ok (lo_spec (core.num.U128.wrapping_sub dhd k))
    obtain ⟨D2, hD2, hD2v⟩ := update_word_eq D1 i tl hilt
    simp only [hdhd, htl, hD2, bind_ok] at h
    have hD2w : win D2 j.val m.val = win D1 j.val m.val :=
      win_congr _ _ _ _ (fun t ht => by rw [hD2v _ (by omega), if_neg (by omega)])
    have htv : tl.val = (x2 + (2^128 - k.val)) % 2^128 % 2^64 := by
      rw [htlv, core.num.U128.wrapping_sub_val_eq, hs128, hdx]
    by_cases hk : k.val ≤ x2
    · have hng : ¬ (dhd.val < k.val) := by
        omega
      try simp at h
      simp only [hng, if_false] at h
      obtain ⟨ql, hql, hqlv⟩ := spec_eq_ok (lo_spec qh1)
      obtain ⟨Q1, hQ1, hQ1v⟩ := update_word_eq Q j ql (by omega)
      simp only [hql, hQ1, bind_ok] at h
      rw [Result.ok.injEq] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      obtain ⟨hqe, hz, hDe⟩ := digit_noadd X V M (X / V) qh1.val (win D j.val m.val) k.val x2 (win D1 j.val m.val)
        hVpos hVM hDn hXl hD1e rfl hqh1v.1 hk
      refine ⟨?_, by rw [hD2w]; exact hDe, ?_, ?_, fun _ => rfl⟩
      · intro t ht; rw [hQ1v t ht]; split
        · rw [hqlv, hqe]; exact Nat.mod_eq_of_lt hQd
        · rfl
      · simp only [topw, ← hin, e4, if_false]
        rw [hD2v _ hilt, if_pos rfl, htv]
        have : k.val = x2 := by omega
        rw [this]; omega
      · intro t ht hor
        rw [hD2v _ ht, if_neg (by omega)]; exact hD1o t ht (by omega)
    · have hgt : dhd.val < k.val := by omega
      simp only [hgt, if_true] at h
      have hq1pos : 1 ≤ qh1.val := by
        by_contra hc
        have : qh1.val = 0 := by omega
        rw [this, Nat.zero_mul, Nat.add_zero] at hD1e
        have : M ≤ k.val * M := Nat.le_mul_of_pos_left M (by omega)
        omega
      obtain ⟨q2, hq2, hq2v, -⟩ := spec_eq_ok (UScalar.sub_spec (x := qh1) (y := 1#u128) (by simp; omega))
      simp only [hq2, bind_ok] at h
      obtain ⟨⟨D3, k1⟩, hl2, h⟩ := bind_inv h
      have hab := addb_loop j dv D2 m.val hjm (⟨0#usize, m⟩, D2, 0#u128, core.num.U128.wrapping_sub dhd k)
        ⟨rfl, by simp, by simp, fun _ _ _ => rfl, by simp [win]⟩ (D3, k1) (by unfold div_loop_loop2 at hl2; exact hl2)
      simp only at hab
      obtain ⟨hk1, hD3o, hD3e⟩ := hab
      obtain ⟨w9, hw9, hw9v⟩ := get_word_u128_eq D3 i hilt
      have hw9e : w9.val = tl.val := by
        rw [hw9v, hD3o _ hilt (by omega), hD2v _ hilt, if_pos rfl]
      obtain ⟨i13, hi13, hi13v⟩ := spec_eq_ok (lo_spec (core.num.U128.wrapping_add w9 k1))
      obtain ⟨D5, hD5, hD5v⟩ := update_word_eq D3 i i13 hilt
      obtain ⟨ql, hql, hqlv⟩ := spec_eq_ok (lo_spec q2)
      obtain ⟨Q1, hQ1, hQ1v⟩ := update_word_eq Q j ql (by omega)
      simp only [hql, hQ1, bind_ok, lift] at h
      simp at h
      simp only [hw9, hi13, hD5, bind_ok] at h
      rw [Result.ok.injEq] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      have hDn' : win D3 j.val m.val < M := win_lt _ _ _
      have hadd : win D1 j.val m.val + V = win D3 j.val m.val + k1.val * M := by
        rw [← hD2w, hVw]; exact hD3e
      obtain ⟨hqe, hk1e, hDe⟩ := digit_add X V M (X / V) qh1.val (win D j.val m.val) k.val x2 (win D1 j.val m.val)
        (win D3 j.val m.val) k1.val hVpos hVM hDn hDn' hXl hD1e rfl hqh1v.1 hqh1v.2.1 (by omega) hadd
      have hD5w : win D5 j.val m.val = win D3 j.val m.val :=
        win_congr _ _ _ _ (fun t ht => by rw [hD5v _ (by omega), if_neg (by omega)])
      refine ⟨?_, by rw [hD5w]; exact hDe, ?_, ?_, fun _ => rfl⟩
      · intro t ht; rw [hQ1v t ht]; split
        · have h1 : ((1#u128 : U128).val) = 1 := by simp
          rw [hqlv, hq2v, hqe, h1, Nat.add_sub_cancel]; exact Nat.mod_eq_of_lt hQd
        · rfl
      · simp only [topw, ← hin, e4, if_false]
        rw [hD5v _ hilt, if_pos rfl, hi13v, core.num.U128.wrapping_add_val_eq, hs128, hw9e, htv, hk1e]
        have hx2k : x2 < k.val := by omega
        omega
      · intro t ht hor
        rw [hD5v _ ht, if_neg (by omega), hD3o t ht (by omega), hD2v _ ht, if_neg (by omega)]
        exact hD1o t ht (by omega)

end LDProof

open Aeneas Aeneas.Std Result
open orca_whirlpool_math
set_option linter.all false
namespace LDProof
open math.u256_math

theorem Rdecomp (D : U256Muldiv) (c j m : Nat) (hm : 2 ≤ m) (hjm : j + m ≤ 4)
    (hz : ∀ t, j + m < t → t < 4 → wd D t = 0) (hc : j + m < 4 → c = 0) :
    W D + c * 2^256 = win D 0 j + (win D j m + topw D c (j + m) * 2^(64 * m)) * 2^(64 * j) := by
  rw [W_wd]
  have h3 := hz 3; have h2 := hz 2
  have hcases : (j = 0 ∧ m = 2) ∨ (j = 0 ∧ m = 3) ∨ (j = 0 ∧ m = 4) ∨ (j = 1 ∧ m = 2) ∨ (j = 1 ∧ m = 3) ∨ (j = 2 ∧ m = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp_all [win, topw] <;> ring


theorem div_loop1_wk (dv : U256Muldiv) (m : Usize) (V A : Nat) (hV : W dv = V) (hm2 : 2 ≤ m.val) (hm4 : m.val ≤ 4)
    (hdz : ∀ t, m.val ≤ t → t < 4 → wd dv t = 0) (hnorm : 2^63 ≤ wd dv (m.val - 1)) :
    ∀ st : core.iter.adapters.rev.Rev (core.ops.range.Range Usize) × U256Muldiv × U256Muldiv × U64,
    (st.1.iter.start.val = 0 ∧ st.1.iter.end.val + m.val ≤ 5 ∧
      A = W st.2.2.1 * V + (W st.2.1 + st.2.2.2.val * 2^256) ∧
      W st.2.1 + st.2.2.2.val * 2^256 < V * 2^(64 * st.1.iter.end.val) ∧
      (∀ t, t < st.1.iter.end.val → t < 4 → wd st.2.2.1 t = 0) ∧
      (∀ t, st.1.iter.end.val + m.val ≤ t → t < 4 → wd st.2.1 t = 0) ∧
      (st.1.iter.end.val + m.val ≤ 4 → st.2.2.2.val = 0)) →
    wk (loop (fun (x : core.iter.adapters.rev.Rev (core.ops.range.Range Usize) × U256Muldiv × U256Muldiv × U64) =>
        U256Muldiv.div_loop1.body dv m x.1 x.2.1 x.2.2.1 x.2.2.2) st)
      (fun r => A = W r.2 * V + W r.1 ∧ W r.1 < V) := by
  apply wk_loop _ (fun st => st.1.iter.end.val)
  rintro ⟨⟨rg⟩, D, Q, c⟩ ⟨hs, he, hA, hR, hQz, hDz, hc⟩
  simp only at hs he hA hR hQz hDz hc
  intro v hv
  unfold U256Muldiv.div_loop1.body at hv
  obtain ⟨⟨o, it1⟩, hnext, hpost⟩ := spec_eq_ok (rev_next_spec rg)
  rw [hnext] at hv
  simp only [bind_ok] at hv
  by_cases hlt : rg.start.val < rg.end.val
  · simp only [WP.uncurry'] at hpost
    rw [if_pos hlt] at hpost
    obtain ⟨e, rfl, he1, hs1, he2⟩ := hpost
    first | (dsimp only at hv) | (simp only [] at hv) | (simp at hv) | skip
    obtain ⟨⟨⟨Q', D'⟩, c'⟩, hdl, hv⟩ := bind_inv hv
    first | (dsimp only at hv) | (simp only [] at hv) | (simp at hv) | skip
    subst hv
    have hjm : e.val + m.val ≤ 4 := by omega
    set X := win D e.val m.val + topw D c.val (e.val + m.val) * 2^(64 * m.val) with hXdef
    have hRd := Rdecomp D c.val e.val m.val hm2 hjm (fun t ht ht4 => hDz t (by omega) ht4) (fun h => hc (by omega))
    rw [← hXdef] at hRd
    set P := 2^(64 * e.val) with hP
    have hP1 : 2^(64 * rg.end.val) = 2^64 * P := by rw [← he1, hP, ← Nat.pow_add]; ring_nf
    have hL := win_lt D 0 e.val
    rw [← hP] at hL
    have hPpos : 0 < P := Nat.two_pow_pos _
    have hwin : X < W dv * 2^64 := by
      rw [hRd, hP1] at hR
      have : X * P < (V * 2^64) * P := by
        have : V * (2^64 * P) = (V * 2^64) * P := by ring
        omega
      rw [hV]; exact Nat.lt_of_mul_lt_mul_right this
    obtain ⟨hQ', hD'w, hD'top, hD'fr, hc'⟩ := div_loop_step e m D dv Q c hm2 hjm hdz hnorm hwin Q' D' c' hdl
    rw [hV] at hQ' hD'w
    have hVpos : 0 < V := by
      rcases Nat.eq_zero_or_pos V with h0 | h0
      · rw [h0] at hR; simp at hR
      · exact h0
    have hWQ := W_update Q Q' e.val (by omega) (X / V) hQ'
    rw [hQz e.val (by omega) (by omega), Nat.zero_mul, Nat.add_zero] at hWQ
    rw [← hP] at hWQ
    have hRd' := Rdecomp D' c'.val e.val m.val hm2 hjm
      (fun t ht ht4 => by rw [hD'fr t ht4 (Or.inr ht)]; exact hDz t (by omega) ht4)
      (fun h => by rw [hc' h]; exact hc (by omega))
    rw [hD'top, Nat.zero_mul, Nat.add_zero, hD'w,
      win_congr D' D 0 e.val (fun t ht => hD'fr _ (by omega) (Or.inl (by omega)))] at hRd'
    rw [← hP] at hRd'
    have hm := Nat.mod_lt X hVpos
    refine ⟨⟨by simp only; rw [hs1]; exact hs, by simp only; rw [he2]; omega, ?_, ?_, ?_, ?_, ?_⟩, by simp only; rw [he2]; omega⟩
    · simp only
      rw [hRd']
      have e1 : X * P = (X / V) * P * V + (X % V) * P := by
        have := Nat.div_add_mod X V
        calc X * P = (V * (X / V) + X % V) * P := by rw [this]
          _ = _ := by ring
      rw [hA, hRd, hWQ]
      rw [show (W Q + X / V * P) * V + (win D 0 e.val + X % V * P) = W Q * V + (win D 0 e.val + ((X / V) * P * V + (X % V) * P)) by ring, ← e1]
    · simp only
      rw [hRd', he2]
      have h1 : (X % V + 1) * P ≤ V * P := Nat.mul_le_mul_right _ hm
      have h2 : (X % V + 1) * P = X % V * P + P := by ring
      show win D 0 e.val + X % V * P < V * P
      omega
    · intro t ht ht4
      simp only at ht ⊢
      rw [he2] at ht
      rw [hQ' t ht4, if_neg (by omega)]; exact hQz t (by omega) ht4
    · intro t ht ht4
      simp only at ht ⊢
      rw [he2] at ht
      by_cases hte : t = e.val + m.val
      · have h4 : e.val + m.val < 4 := by omega
        have := hD'top; simp only [topw, if_neg (show e.val + m.val ≠ 4 by omega)] at this
        rw [hte]; exact this
      · rw [hD'fr t ht4 (Or.inr (by omega))]; exact hDz t (by omega) ht4
    · intro h4
      simp only at h4 ⊢
      rw [he2] at h4
      by_cases hte : e.val + m.val = 4
      · have := hD'top; simp only [topw, if_pos hte] at this; exact this
      · rw [hc' (by omega)]; exact hc (by omega)
  · simp only [WP.uncurry'] at hpost
    rw [if_neg hlt] at hpost
    subst hpost
    first | (dsimp only at hv) | (simp only [] at hv) | (simp at hv) | skip
    subst hv
    have h0 : rg.end.val = 0 := by omega
    have hc0 := hc (by omega)
    rw [h0, hc0] at hR
    rw [hc0] at hA
    simp at hR hA
    exact ⟨hA, hR⟩

end LDProof

open Aeneas Aeneas.Std Result
open orca_whirlpool_math
set_option linter.all false
namespace LDProof
open math.u256_math

theorem wd_hi_zero (x : U256Muldiv) (k : Nat) (hk : k ≤ 4) (h : W x < 2^(64 * k)) :
    ∀ t, k ≤ t → t < 4 → wd x t = 0 := by
  intro t ht ht4
  rw [W_wd] at h
  have := wd_lt x 0; have := wd_lt x 1; have := wd_lt x 2; have := wd_lt x 3
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  have ht' : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases hk' with rfl|rfl|rfl|rfl|rfl <;> rcases ht' with rfl|rfl|rfl|rfl <;> norm_num at h ⊢ <;> omega

theorem wd_top (x : U256Muldiv) (k : Nat) (hk1 : 1 ≤ k) (hk : k ≤ 4) (h : W x < 2^(64 * k)) :
    wd x (k - 1) = W x / 2^(64 * (k - 1)) := by
  have hz := wd_hi_zero x k hk h
  rw [W_wd] at h ⊢
  have := wd_lt x 0; have := wd_lt x 1; have := wd_lt x 2; have := wd_lt x 3
  have hk' : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk' with rfl|rfl|rfl|rfl <;> norm_num at h ⊢ <;>
    (try rw [hz 1 (by omega) (by omega)]) <;> (try rw [hz 2 (by omega) (by omega)]) <;>
    (try rw [hz 3 (by omega) (by omega)]) <;> omega

theorem shl_bound (Wd hi P s : Nat) (hs : s < 64) (hW : Wd < (hi + 1) * P) (h1 : hi * 2^s < 2^64) :
    Wd * 2^s < 2^64 * P := by
  have e : 2^64 = 2^(64 - s) * 2^s := by rw [← Nat.pow_add]; congr 1; omega
  have hpos : 0 < 2^s := Nat.two_pow_pos _
  have h2 : hi < 2^(64 - s) := by
    rw [e] at h1; exact Nat.lt_of_mul_lt_mul_right h1
  have h3 : (hi + 1) * 2^s ≤ 2^64 := by rw [e]; exact Nat.mul_le_mul_right _ h2
  calc Wd * 2^s < (hi + 1) * P * 2^s := Nat.mul_lt_mul_of_pos_right hW hpos
    _ = (hi + 1) * 2^s * P := by ring
    _ ≤ 2^64 * P := Nat.mul_le_mul_right _ h3

theorem div_W (n d q r : U256Muldiv) (rr : Bool)
    (h : U256Muldiv.div n d rr = ok (q, r)) :
    W q = W n / W d ∧ W r = (if rr then W n % W d else 0) := by
  obtain ⟨kn, hkn, hn4, hnz, hnnz⟩ := nw_ok n
  obtain ⟨kd, hkd, hd4, hdz, hdnz⟩ := nw_ok d
  obtain ⟨z, hz, hWz⟩ := new00
  have hbn := W_bounds_of_nw n kn.val hn4 hnz hnnz
  have hbd := W_bounds_of_nw d kd.val hd4 hdz hdnz
  by_cases hsmall : kn.val = 0 ∨ kn.val < kd.val
  · exact div_small_cases n d q r rr h (fun a b ha hb => by
      rw [hkn, Result.ok.injEq] at ha; rw [hkd, Result.ok.injEq] at hb; subst ha hb; exact hsmall)
  have h0 : kn.val ≠ 0 := by omega
  have hlt : ¬ kn.val < kd.val := by omega
  unfold U256Muldiv.div at h
  rw [copy_eq, hz] at h
  simp only [bind_ok] at h
  rw [hkn, hkd] at h
  simp only [bind_ok] at h
  by_cases hd0 : kd.val = 0
  · have : kd = 0#usize := by scalar_tac
    simp [this, massert] at h
  have hkd0 : kd ≠ 0#usize := by intro e; apply hd0; rw [e]; rfl
  have hkn0 : kn ≠ 0#usize := by intro e; apply h0; rw [e]; rfl
  have hlt' : ¬ kn < kd := by first | exact hlt | (intro hh; exact hlt hh)
  have hWd : 0 < W d := by
    have := hbd.2 (by omega); have := Nat.one_le_two_pow (n := 64 * (kd.val - 1)); omega
  by_cases h3 : kn.val < 3
  · have h3' : kn < 3#usize := by scalar_tac
    obtain ⟨a, ha, hav⟩ := try_ok n kn h3 hnz
    obtain ⟨b, hb, hbv⟩ := try_ok d kd (by omega) hdz
    have hb0 : b.val ≠ 0 := by omega
    obtain ⟨qq, hqq, hqqv⟩ := UScalar.div_spec a hb0
    obtain ⟨rm, hrm, hrmv⟩ := spec_eq_ok (UScalar.rem_spec a hb0)
    obtain ⟨u1, hu1, hu1v⟩ := spec_eq_ok (new_spec 0#u128 qq)
    obtain ⟨u2, hu2, hu2v⟩ := spec_eq_ok (new_spec 0#u128 rm)
    simp [massert, hkd0, hkn0, hlt', h3', ha, hb, core.result.Result.unwrap, hqq] at h
    cases rr <;> simp [hrm, hu1, hu2] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
      simp [hu1v, hu2v, hqqv, hrmv, hav, hbv, hWz]
  have h3 : 3 ≤ kn.val := by omega
  have h3n : ¬ kn < 3#usize := by scalar_tac
  simp [massert, hkd0, hkn0, hlt', h3n] at h
  by_cases h1 : kd.val = 1
  · have hk1 : kd = 1#usize := by scalar_tac
    simp only [hk1, if_true, rev_td, bind_ok] at h
    obtain ⟨⟨Q, k⟩, hl, hrest⟩ := bind_inv h
    have hd1 : W d = wd d 0 := by
      have := hbd.1; rw [h1] at this
      have := W_wd d; have := wd_lt d 0; omega
    have hzw : ∀ i, i < 4 → wd z i = 0 := by
      intro i hi; have := W_wd z
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> nlinarith [Nat.zero_le (wd z 0), Nat.zero_le (wd z 1), Nat.zero_le (wd z 2), Nat.zero_le (wd z 3)]
    obtain ⟨hQ, hk⟩ := div_loop0_W n d kn hn4 hbn.1 z hWz hzw (by omega) Q k hl
    obtain ⟨u, hu, huv⟩ := spec_eq_ok (new_spec 0#u128 k)
    rw [hd1]
    cases rr <;> simp [hu] at hrest <;> obtain ⟨rfl, rfl⟩ := hrest <;> simp [hQ, hk, huv, hWz]
  have hkd1 : kd ≠ 1#usize := by intro e; apply h1; rw [e]; rfl
  simp only [hkd1, if_false, bind_ok, lift] at h
  have hdzw : ∀ t, kd.val ≤ t → t < 4 → wd d t = 0 := hdz
  have hnzw : ∀ t, kn.val ≤ t → t < 4 → wd n t = 0 := hnz
  have hkd2 : 2 ≤ kd.val := by omega
  have hknd : kd.val ≤ kn.val := by omega
  obtain ⟨i, hi, hiv, -⟩ := spec_eq_ok (Usize.sub_spec (x := kd) (y := 1#usize) (by simp; omega))
  obtain ⟨i1, hi1, hi1v⟩ := get_word_eq d i (by simp at hiv; omega)
  have hi1d : i1.val = wd d (kd.val - 1) := by rw [hi1v]; simp at hiv; rw [hiv]
  have hdtop : wd d (kd.val - 1) ≠ 0 := hdnz (by omega)
  obtain ⟨hs64, hsn1, hsn2⟩ := lz_spec i1 (by rw [hi1d]; exact hdtop)
  obtain ⟨i2, hi2, hi2v, -⟩ := spec_eq_ok (Usize.sub_spec (x := kn) (y := 1#usize) (by simp; omega))
  obtain ⟨i3, hi3, hi3v⟩ := get_word_eq n i2 (by simp at hi2v; omega)
  have hi3n : i3.val = wd n (kn.val - 1) := by rw [hi3v]; simp at hi2v; rw [hi2v]
  have hntop : wd n (kn.val - 1) ≠ 0 := hnnz (by omega)
  obtain ⟨-, -, hbn2⟩ := lz_spec i3 (by rw [hi3n]; exact hntop)
  simp only [hi, hi1, hi2, hi3, bind_ok] at h
  set s := core.num.U64.leading_zeros i1 with hsdef
  set b := core.num.U64.leading_zeros i3 with hbdef
  rw [hi1d] at hsn1 hsn2
  rw [hi3n] at hbn2
  -- carry
  obtain ⟨⟨n1, cy⟩, hif, h⟩ := bind_inv h
  have hcy : n1 = n ∧ cy.val = wd n 3 / 2^(64 - s.val) := by
    by_cases hk4 : kn.val = 4
    · have hkN : kn = NUM_WORDS := by simp [NUM_WORDS]; scalar_tac
      rw [if_pos hkN] at hif
      by_cases hbs : b.val < s.val
      · rw [if_pos hbs] at hif
        have hlen : n.items.val.length = 4 := n.items.property
        obtain ⟨w4, hw4, hw4v⟩ := spec_eq_ok (Std.Array.index_usize_spec n.items i2 (by simp [Std.Array.length]; simp at hi2v; omega))
        obtain ⟨i5, hi5, hi5v, -⟩ := spec_eq_ok (UScalar.sub_spec (x := U64_RESOLUTION) (y := s) (by simp [U64_RESOLUTION]; omega))
        obtain ⟨i6, hi6, hi6v, -⟩ := spec_eq_ok (UScalar.ShiftRight_spec w4 i5 (by simp [UScalarTy.numBits, U64_RESOLUTION] at hi5v ⊢; omega))
        simp only [hw4, hi5, hi6, bind_ok] at hif
        rw [Result.ok.injEq] at hif
        simp only [Prod.mk.injEq] at hif
        obtain ⟨rfl, rfl⟩ := hif
        refine ⟨rfl, ?_⟩
        have hw4n : w4.val = wd n 3 := by
          have h3 : i2.val = 3 := by simp at hi2v; omega
          simp [hw4v, wd, List.getElem!_eq_getElem?_getD, h3]
        rw [hi6v, Nat.shiftRight_eq_div_pow, hw4n, hi5v]; simp [U64_RESOLUTION]
      · rw [if_neg hbs] at hif
        rw [Result.ok.injEq] at hif
        simp only [Prod.mk.injEq] at hif
        obtain ⟨rfl, rfl⟩ := hif
        refine ⟨rfl, ?_⟩
        rw [hk4] at hbn2
        have hle : wd n 3 * 2^s.val ≤ wd n 3 * 2^b.val := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
        have e : 2^64 = 2^(64 - s.val) * 2^s.val := by rw [← Nat.pow_add]; congr 1; omega
        have : wd n 3 * 2^s.val < 2^(64 - s.val) * 2^s.val := by rw [← e]; simp at hbn2; omega
        have := Nat.lt_of_mul_lt_mul_right this
        simp [Nat.div_eq_of_lt this]
    · have hkN : kn ≠ NUM_WORDS := by intro e; apply hk4; rw [e]; simp [NUM_WORDS]
      rw [if_neg hkN] at hif
      rw [Result.ok.injEq] at hif
      simp only [Prod.mk.injEq] at hif
      obtain ⟨rfl, rfl⟩ := hif
      refine ⟨rfl, ?_⟩
      rw [hnzw 3 (by omega) (by omega)]; simp
  obtain ⟨hn1, hcyv⟩ := hcy
  rw [hn1] at h
  first | (dsimp only at h) | (simp only [] at h) | skip
  obtain ⟨N2, hN2, h⟩ := bind_inv h
  obtain ⟨hWN2, hcar⟩ := shift_left_W n s hs64 N2 hN2
  obtain ⟨dv, hdv, h⟩ := bind_inv h
  obtain ⟨hWdv, -⟩ := shift_left_W d s hs64 dv hdv
  rw [← hcar] at hcyv
  -- divisor facts
  have hPd : 2^(64 * kd.val) = 2^64 * 2^(64 * (kd.val - 1)) := by rw [← Nat.pow_add]; congr 1; omega
  have htopd := wd_top d kd.val (by omega) hd4 hbd.1
  have hdlt : W d < (wd d (kd.val - 1) + 1) * 2^(64 * (kd.val - 1)) := by
    rw [htopd]; have := Nat.lt_div_mul_add (a := W d) (Nat.two_pow_pos (64 * (kd.val - 1))); rw [Nat.add_mul, Nat.one_mul]; exact this
  have hdge : wd d (kd.val - 1) * 2^(64 * (kd.val - 1)) ≤ W d := by rw [htopd]; exact Nat.div_mul_le_self _ _
  have hVb := shl_bound (W d) (wd d (kd.val - 1)) (2^(64 * (kd.val - 1))) s.val hs64 hdlt hsn2
  rw [← hPd] at hVb
  have h256 : 2^(64 * kd.val) ≤ 2^256 := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [Nat.mod_eq_of_lt (by omega)] at hWdv
  set V := W d * 2^s.val with hVdef
  have hdvz := wd_hi_zero dv kd.val hd4 (by rw [hWdv]; exact hVb)
  have hdvtop : 2^63 ≤ wd dv (kd.val - 1) := by
    rw [wd_top dv kd.val (by omega) hd4 (by rw [hWdv]; exact hVb), hWdv]
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
    calc 2^63 * 2^(64 * (kd.val - 1)) ≤ wd d (kd.val - 1) * 2^s.val * 2^(64 * (kd.val - 1)) := Nat.mul_le_mul_right _ hsn1
      _ = wd d (kd.val - 1) * 2^(64 * (kd.val - 1)) * 2^s.val := by ring
      _ ≤ W d * 2^s.val := Nat.mul_le_mul_right _ hdge
  -- loop
  obtain ⟨i4, hi4, hi4v, -⟩ := spec_eq_ok (Usize.sub_spec (x := kn) (y := kd) hknd)
  obtain ⟨i5, hi5, hi5v⟩ := spec_eq_ok (Usize.add_spec (x := i4) (y := 1#usize) (by simp at hi4v ⊢; scalar_tac))
  simp only [hi4, hi5, rev_td, bind_ok] at h
  obtain ⟨⟨R, Qr⟩, hl, h⟩ := bind_inv h
  have hVpos : 0 < V := Nat.mul_pos hWd (Nat.two_pow_pos _)
  have hi5n : i5.val = kn.val - kd.val + 1 := by simp at hi4v hi5v; omega
  have hNs : W N2 + cy.val * 2^256 = W n * 2^s.val := by
    rw [hWN2, hcyv]; have := Nat.mod_add_div (W n * 2^s.val) (2^256); rw [Nat.mul_comm (W n * 2 ^ s.val / 2 ^ 256)]; omega
  have hNlt : W n * 2^s.val < 2^(64 * (kn.val + 1)) := by
    have : 2^(64 * (kn.val + 1)) = 2^(64 * kn.val) * 2^64 := by rw [← Nat.pow_add]; congr 1
    rw [this]
    exact Nat.mul_lt_mul_of_lt_of_le hbn.1 (Nat.pow_le_pow_right (by norm_num) (by omega)) (by norm_num)
  have hloop := div_loop1_wk dv kd V (W n * 2^s.val) hWdv hkd2 hd4 hdvz hdvtop
    (⟨⟨0#usize, i5⟩⟩, N2, z, cy) ⟨rfl, by simp only; omega, ?_, ?_, ?_, ?_, ?_⟩ (R, Qr) (by unfold U256Muldiv.div_loop1 at hl; exact hl)
  rotate_left
  · simp only; rw [hWz, Nat.zero_mul, Nat.zero_add, hNs]
  · simp only; rw [hNs, hi5n]
    have hE : 2^(64 * kn.val) ≤ 2^(64 * (kd.val - 1)) * 2^(64 * (kn.val - kd.val + 1)) := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have := hbd.2 (by omega)
    calc W n * 2^s.val < 2^(64 * kn.val) * 2^s.val := Nat.mul_lt_mul_of_pos_right hbn.1 (Nat.two_pow_pos _)
      _ ≤ 2^(64 * (kd.val - 1)) * 2^(64 * (kn.val - kd.val + 1)) * 2^s.val := Nat.mul_le_mul_right _ hE
      _ ≤ W d * 2^(64 * (kn.val - kd.val + 1)) * 2^s.val := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
      _ = V * 2^(64 * (kn.val - kd.val + 1)) := by rw [hVdef]; ring
  · intro t _ ht4; simp only
    have hW0 := W_wd z
    rw [hWz] at hW0
    have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> omega
  · intro t ht ht4; simp only at ht ⊢
    rw [hi5n] at ht
    apply wd_hi_zero N2 (kn.val + 1) (by omega) _ t (by omega) ht4
    have : W N2 ≤ W n * 2^s.val := by rw [← hNs]; omega
    omega
  · intro hh; simp only at hh ⊢
    rw [hi5n] at hh
    rw [hcyv]
    have : 2^(64 * (kn.val + 1)) ≤ 2^256 := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact Nat.div_eq_of_lt (by omega)
  simp only at hloop
  obtain ⟨hA, hRlt⟩ := hloop
  have hQq : W Qr = W n / W d := by
    have e1 : (W n * 2^s.val) / V = W Qr := by
      rw [hA, Nat.add_comm, Nat.add_mul_div_right _ _ hVpos, Nat.div_eq_of_lt hRlt, Nat.zero_add]
    rw [← e1, hVdef, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)]
  have hRr : W R = (W n % W d) * 2^s.val := by
    have e1 : (W n * 2^s.val) % V = W R := by
      rw [hA, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hRlt]
    rw [← e1, hVdef, Nat.mul_mod_mul_right]
  cases rr
  · simp at h
    obtain ⟨rfl, rfl⟩ := h
    simp [hQq, hWz]
  · simp only [if_true] at h
    obtain ⟨R2, hR2, h⟩ := bind_inv h
    have hR2v := shift_right_W R s hs64 R2 hR2
    rw [Result.ok.injEq] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨hQq, ?_⟩
    simp only [if_true]
    rw [hR2v, hRr, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

end LDProof

theorem orca_whirlpool_math.math.u256_math.U256Muldiv.div_ok_spec
    (n d q r : orca_whirlpool_math.math.u256_math.U256Muldiv) (return_remainder : Bool)
    (h : orca_whirlpool_math.math.u256_math.U256Muldiv.div n d return_remainder =
      Aeneas.Std.Result.ok (q, r)) :
    let v : orca_whirlpool_math.math.u256_math.U256Muldiv → Nat :=
      fun x => x.items.val.foldr (fun (w : Aeneas.Std.U64) (acc : Nat) => w.val + 2 ^ 64 * acc) 0
    v q = v n / v d ∧ v r = (if return_remainder then v n % v d else 0) := by
  exact LDProof.div_W n d q r return_remainder h
