import Mathlib.AlgebraicGeometry.EllipticCurve.Affine
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Data.Nat.Log
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Legendre 族の点数と同種写像の箱
Lean 4.19.0 / mathlib v4.19.0.  `lake env lean LegendreResearch.lean`

点数・加法畳み込み・モーメントは有限体上の等式として証明する。
箱は整数格子の加法作用で扱う。自由性に必要な短い関係の排除、
各辺に対するモジュラー多項式の公式、分解素数の等分布、
ワード RAM での各操作の費用は、該当する補題の仮定か未形式化の部分である。
`orderedCounts` は直接数える照合用実装。
-/

namespace LegendreResearch

open Finset
open scoped BigOperators

section Counts

variable {F : Type*} [Field F]

def cubic (l x : F) : F := x * (x - 1) * (x - l)

def curve (l : F) : WeierstrassCurve F := ⟨0, -(1 + l), 0, l, 0⟩

theorem curve_equation (l x y : F) :
    (curve l).toAffine.Equation x y ↔ y ^ 2 = cubic l x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [curve, cubic]
  ring_nf

theorem curve_discriminant (l : F) : (curve l).Δ = 16 * l^2 * (l - 1)^2 := by
  simp [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem discriminant_ne_zero (hF : ringChar F ≠ 2) {l : F} (h0 : l ≠ 0) (h1 : l ≠ 1) :
    (curve l).Δ ≠ 0 := by
  have h16 : (16 : F) ≠ 0 := by
    rw [show (16 : F) = 2 ^ 4 by norm_num]
    exact pow_ne_zero _ (Ring.two_ne_zero hF)
  rw [curve_discriminant]
  exact mul_ne_zero (mul_ne_zero h16 (pow_ne_zero _ h0)) (pow_ne_zero _ (sub_ne_zero.mpr h1))

variable [Fintype F] [DecidableEq F]

/-- 各 x で平方根を数え、無限遠点を一つ加える。 -/
def pointCount (l : F) : ℕ :=
  1 + ∑ x : F, (univ.filter fun y : F => y ^ 2 = cubic l x).card

/-- mathlib の曲線の点と、無限遠点または各 x 上の平方根との全単射。 -/
def pointEquiv {l : F} (hΔ : (curve l).Δ ≠ 0) :
    (curve l).toAffine.Point ≃ Option ((x : F) × {y : F // y ^ 2 = cubic l x}) where
  toFun
    | .zero => none
    | .some (x := x) (y := y) h => some ⟨x, y, (curve_equation ..).mp h.1⟩
  invFun
    | none => .zero
    | some ⟨x, y, h⟩ => .some (((curve l).toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
        ((curve_equation l x y).mpr h))
  left_inv := by rintro (_ | h) <;> rfl
  right_inv := by rintro (_ | ⟨x, y, h⟩) <;> rfl

theorem card_curve (hF : ringChar F ≠ 2) {l : F} (h0 : l ≠ 0) (h1 : l ≠ 1) :
    Nat.card (curve l).toAffine.Point = pointCount l := by
  rw [Nat.card_congr (pointEquiv (discriminant_ne_zero hF h0 h1)), Nat.card_eq_fintype_card]
  simp [pointCount, Fintype.card_subtype, Nat.add_comm]

noncomputable def charSum (l : F) : ℤ := ∑ x : F, quadraticChar F (cubic l x)

theorem pointCount_eq_charSum (hF : ringChar F ≠ 2) (l : F) :
    (pointCount l : ℤ) = Fintype.card F + 1 + charSum l := by
  have roots (a : F) : ((univ.filter fun y : F => y ^ 2 = a).card : ℤ) =
      quadraticChar F a + 1 := by
    simpa only [Set.toFinset_setOf] using quadraticChar_card_sqrts hF a
  simp [pointCount, charSum, Nat.cast_sum, roots, sum_add_distrib]
  ring

noncomputable def weight (x : F) : ℤ := quadraticChar F x * quadraticChar F (x - 1)

def convolution (A B : F → ℤ) (l : F) : ℤ := ∑ x : F, A x * B (l - x)

theorem charSum_eq_convolution (l : F) :
    charSum l = convolution weight (fun z : F => quadraticChar F (-z)) l := by
  simp [charSum, convolution, cubic, weight, map_mul]

theorem pointCount_eq_convolution (hF : ringChar F ≠ 2) (l : F) :
    (pointCount l : ℤ) = Fintype.card F + 1 +
      convolution weight (fun z : F => quadraticChar F (-z)) l := by
  rw [pointCount_eq_charSum hF, charSum_eq_convolution]

/-- 非特異パラメータを 2, 3, …, p−1 の順に列挙する参照実装。 -/
def orderedCounts (p : ℕ) [Fact p.Prime] : List ℕ :=
  List.ofFn fun i : Fin (p - 2) => pointCount ((i.val + 2 : ℕ) : ZMod p)

@[simp] theorem orderedCounts_length (p : ℕ) [Fact p.Prime] :
    (orderedCounts p).length = p - 2 := by simp [orderedCounts]

theorem orderedCounts_entry (p : ℕ) [Fact p.Prime] (i : Fin (p - 2)) :
    (orderedCounts p)[i.val]'(by simp) =
      pointCount ((i.val + 2 : ℕ) : ZMod p) := by simp [orderedCounts]

theorem orderedCounts_correct (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (i : Fin (p - 2)) :
    (orderedCounts p)[i.val]'(by simp) =
      Nat.card (curve ((i.val + 2 : ℕ) : ZMod p)).toAffine.Point := by
  have hi := i.isLt
  have hb : i.val + 2 < p := by omega
  have hv : (((i.val + 2 : ℕ) : ZMod p)).val = i.val + 2 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hb]
  rw [orderedCounts_entry, ← card_curve]
  · simpa only [ZMod.ringChar_zmod_n] using hp
  · intro h
    rw [h, ZMod.val_zero] at hv
    omega
  · intro h
    rw [h, ZMod.val_one] at hv
    omega

example : orderedCounts 3 = [4] := by decide
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
example : orderedCounts 5 = [8, 4, 8] := by decide

end Counts

section Moments

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- 二つの平行移動した指標の内積。対角と非対角を一つの式で扱う。 -/
theorem character_gram (hF : ringChar F ≠ 2) (a b : F) :
    ∑ x : F, quadraticChar F (x-a) * quadraticChar F (x-b) =
      (if a=b then (Fintype.card F : ℤ) else 0) - 1 := by
  by_cases hab : a = b
  · subst b
    have h (x : F) : quadraticChar F (x-a) * quadraticChar F (x-a) =
        1 - (if x=a then 1 else 0 : ℤ) := by
      by_cases hx : x=a
      · simp [hx]
      · simpa [hx, ← sq] using quadraticChar_sq_one (sub_ne_zero.mpr hx : x-a ≠ 0)
    simp_rw [h]
    simp [sum_sub_distrib]
  · let e : F ≃ F := (((Equiv.subRight b).trans (Equiv.inv F)).trans
        (Equiv.mulLeft₀ (b-a) (sub_ne_zero.mpr (Ne.symm hab)))).trans (Equiv.addLeft 1)
    have he : ∑ x : F, quadraticChar F (e x) = 0 :=
      (e.sum_comp (quadraticChar F)).trans (quadraticChar_sum_zero hF)
    have h (x : F) : quadraticChar F (x-a) * quadraticChar F (x-b) =
        quadraticChar F (e x) - (if x=b then 1 else 0 : ℤ) := by
      change _ = quadraticChar F (1+(b-a)*(x-b)⁻¹) - _
      by_cases hx : x=b
      · simp [hx]
      · have hxb := sub_ne_zero.mpr hx
        have hf : (x-a)*(x-b) = (1+(b-a)*(x-b)⁻¹) * (x-b)^2 := by
          field_simp [hxb]
          ring
        rw [← map_mul, hf, map_mul, quadraticChar_sq_one' hxb]
        simp [hx]
    simp_rw [h]
    rw [sum_sub_distrib, he]
    simp [hab]

private theorem sum_weight (hF : ringChar F ≠ 2) : ∑ x : F, weight x = -1 := by
  simpa [weight, zero_ne_one] using character_gram hF (0 : F) 1

private theorem sum_weight_sq : ∑ x : F, (weight x)^2 = (Fintype.card F : ℤ)-2 := by
  have h (x : F) : (weight x)^2 = 1 - (if x=0 then 1 else 0 : ℤ) -
      (if x=1 then 1 else 0 : ℤ) := by
    by_cases hx : x=0
    · simp [hx, weight]
    by_cases h1 : x=1
    · simp [h1, weight]
    rw [weight, mul_pow, quadraticChar_sq_one hx, quadraticChar_sq_one (sub_ne_zero.mpr h1)]
    simp [hx, h1]
  simp [h, sum_sub_distrib]
  ring

private theorem charSum_as_sum (l : F) :
    charSum l = ∑ x : F, weight x * quadraticChar F (x-l) := by
  simp [charSum, cubic, weight, map_mul]

theorem first_moment (hF : ringChar F ≠ 2) : ∑ l : F, charSum l = 0 := by
  simp_rw [charSum_as_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro x _
  rw [← mul_sum]
  have h := (Equiv.subLeft x).sum_comp (quadraticChar F)
  change (∑ l : F, quadraticChar F (x-l)) = _ at h
  rw [h, quadraticChar_sum_zero hF, mul_zero]

/-- 任意の重みに対してグラム行列 pI−J の二次形式を評価する。 -/
theorem kernel_energy (hF : ringChar F ≠ 2) (A : F → ℤ) :
    (∑ l : F, (∑ x : F, A x * quadraticChar F (x-l))^2) =
      (Fintype.card F : ℤ) * (∑ x : F, (A x)^2) - (∑ x : F, A x)^2 := by
  have inner (x y : F) : ∑ l : F, quadraticChar F (x-l)*quadraticChar F (y-l) =
      (if x=y then (Fintype.card F : ℤ) else 0) - 1 := by
    have q := character_gram hF (-x) (-y)
    have e := Equiv.sum_comp (Equiv.neg F)
      (fun z => quadraticChar F (z-(-x))*quadraticChar F (z-(-y)))
    change (∑ l : F, quadraticChar F (-l-(-x))*quadraticChar F (-l-(-y))) = _ at e
    simpa [sub_eq_add_neg, add_comm] using e.trans q
  have expand (l : F) : (∑ x : F, A x * quadraticChar F (x-l))^2 =
      ∑ x : F, ∑ y : F, A x * A y * (quadraticChar F (x-l)*quadraticChar F (y-l)) := by
    rw [sq, Fintype.sum_mul_sum]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    ring
  simp_rw [expand]
  rw [sum_comm]
  conv_lhs => arg 2; ext x; rw [sum_comm]
  simp_rw [← mul_sum, inner, mul_sub, mul_one, mul_ite, mul_zero, sum_sub_distrib]
  simp [sq, Fintype.sum_mul_sum, sum_mul, mul_sum, mul_comm]

/-- 特異パラメータ 0,1 を含めた二次モーメント。 -/
theorem second_moment (hF : ringChar F ≠ 2) :
    ∑ l : F, (charSum l)^2 = (Fintype.card F : ℤ) * (Fintype.card F - 2 : ℤ) - 1 := by
  simp_rw [charSum_as_sum]
  rw [kernel_energy hF, sum_weight_sq, sum_weight hF]
  ring

end Moments

section Hasse

variable {p : ℕ} [Fact p.Prime]

private theorem power_sum_select {m e : ℕ} (hp : p = 2*m+1) (hm : 0 < m)
    (he : 0 < e) (hlt : e < 4*m) :
    (∑ x : ZMod p, x^e) = if e=2*m then -1 else 0 := by
  have hc : Fintype.card (ZMod p) - 1 = 2*m := by rw [ZMod.card]; omega
  have period (x : ZMod p) (hx : x ≠ 0) : x^(2*m) = 1 := by
    simpa only [hc] using FiniteField.pow_card_sub_one_eq_one x hx
  split_ifs with hd
  · subst e
    have point (x : ZMod p) : x^(2*m) = 1 - (if x=0 then 1 else 0) := by
      by_cases hx : x=0
      · simp [hx, zero_pow (by omega : 2*m ≠ 0)]
      · simpa [hx] using period x hx
    simp_rw [point]
    simp [sum_sub_distrib, ZMod.card]
  · by_cases below : e < 2*m
    · exact FiniteField.sum_pow_lt_card_sub_one _ e (hc ▸ below)
    · have he' : 0 < e-2*m := by omega
      have reduce (x : ZMod p) : x^e = x^(e-2*m) := by
        by_cases hx : x=0
        · simp [hx, zero_pow he.ne', zero_pow he'.ne']
        · calc
            _ = x^(2*m + (e-2*m)) := by congr 1; omega
            _ = _ := by rw [pow_add, period x hx, one_mul]
      simp_rw [reduce]
      exact FiniteField.sum_pow_lt_card_sub_one _ _ (by rw [hc]; omega)

/-- Hasse 多項式。係数は (m.choose i)^2。 -/
def hassePolyValue (m : ℕ) (l : ZMod p) : ZMod p :=
  ∑ i ∈ range (m+1), (m.choose i : ZMod p)^2 * l^i

/-- 指標和を p で還元した値と Hasse 多項式の恒等式。 -/
theorem charSum_mod_prime (hp2 : p ≠ 2) (l : ZMod p) :
    (charSum l : ZMod p) =
      -(quadraticChar (ZMod p) (-1) : ℤ) * hassePolyValue ((p-1)/2) l := by
  let m := (p-1)/2
  have hprime : Nat.Prime p := Fact.out
  obtain ⟨t, ht⟩ := hprime.odd_of_ne_two hp2
  have hp : p = 2*m+1 := by dsimp [m]; omega
  have hm : 0 < m := by have := hprime.two_le; omega
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have euler (x : ZMod p) : (quadraticChar (ZMod p) x : ZMod p) = x^m := by
    rw [quadraticChar_eq_pow_of_char_ne_two' hchar, ZMod.card]
    congr 1
    omega
  let c := fun i j : ℕ =>
    (-1 : ZMod p)^(m-i) * (-l)^j * (m.choose i : ZMod p) * (m.choose j : ZMod p)
  have expand (x : ZMod p) : (cubic l x)^m =
      ∑ i ∈ range (m+1), ∑ j ∈ range (m+1), c i j * x^(m+i+(m-j)) := by
    rw [cubic, mul_pow, mul_pow, sub_eq_add_neg x 1, show x-l = -l+x by ring,
      add_pow x (-1) m, add_pow (-l) x m]
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    simp only [c, pow_add]
    ring
  have select (i j : ℕ) (hi : i ∈ range (m+1)) (hj : j ∈ range (m+1)) :
      (∑ x : ZMod p, x^(m+i+(m-j))) = if j=i then -1 else 0 := by
    rw [mem_range] at hi hj
    rw [power_sum_select hp hm (by omega) (by omega)]
    have iffEq : m+i+(m-j) = 2*m ↔ j=i := by omega
    simp only [iffEq]
  have diag (i : ℕ) (hi : i ∈ range (m+1)) :
      c i i * (-1) = -((-1 : ZMod p)^m) * ((m.choose i : ZMod p)^2 * l^i) := by
    rw [mem_range] at hi
    have h := pow_add (-1 : ZMod p) (m-i) i
    rw [show m-i+i = m by omega] at h
    dsimp [c]
    rw [show -l = (-1)*l by ring, mul_pow, h]
    ring
  change (↑(∑ x : ZMod p, quadraticChar (ZMod p) (cubic l x)) : ZMod p) =
    -(quadraticChar (ZMod p) (-1) : ℤ) * hassePolyValue m l
  push_cast
  simp_rw [euler, expand]
  rw [sum_comm]
  conv_lhs => arg 2; ext i; rw [sum_comm]
  simp_rw [← mul_sum]
  unfold hassePolyValue
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  calc
    _ = ∑ j ∈ range (m+1), (if j=i then c i j * (-1) else 0) := by
      apply sum_congr rfl
      intro j hj
      rw [select i j hi hj, mul_ite, mul_zero]
    _ = c i i * (-1) := by simp [hi]
    _ = _ := diag i hi

end Hasse

section Twists

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- 二次指標では分母も同じ符号を与える。 -/
theorem char_div (a b : F) :
    quadraticChar F (a/b) = quadraticChar F a * quadraticChar F b := by
  by_cases h : b=0
  · simp [h]
  have e : quadraticChar F (a/b) * quadraticChar F b = quadraticChar F a := by
    rw [← map_mul, div_mul_cancel₀ _ h]
  rcases quadraticChar_dichotomy h with hb | hb <;> rw [hb] at e ⊢ <;> linarith

def rho (l : F) := (curve l).c₆ / (curve l).c₄

private def A (l : F) := -(curve l).c₄ / 48
private def B (l : F) := -(curve l).c₆ / 864

omit [Fintype F] [DecidableEq F] in
private theorem regular_constants (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    (48 : F) ≠ 0 ∧ (864 : F) ≠ 0 := by
  rw [show (48 : F) = 2^4*3 by norm_num, show (864 : F) = 2^5*3^3 by norm_num]
  exact ⟨mul_ne_zero (pow_ne_zero _ h2) h3, mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)⟩

omit [Fintype F] [DecidableEq F] in
private theorem short_model (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (l z : F) :
    cubic l (z+(1+l)/3) = z^3 + A l*z + B l := by
  obtain ⟨h48, h864⟩ := regular_constants h2 h3
  simp only [A, B, cubic, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, curve]
  field_simp [h3, h48, h864]
  ring

private noncomputable def shortSum (a b : F) : ℤ := ∑ x : F, quadraticChar F (x^3 + a*x + b)

private theorem charSum_short (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (l : F) :
    charSum l = shortSum (A l) (B l) := by
  have h := Equiv.sum_comp (Equiv.addRight ((1+l)/3)) (fun x => quadraticChar F (cubic l x))
  change (∑ z : F, quadraticChar F (cubic l (z+(1+l)/3))) = charSum l at h
  simpa only [short_model h2 h3, shortSum] using h.symm

private theorem shortSum_twist (a b d : F) (hd : d ≠ 0) :
    shortSum (d^2*a) (d^3*b) = quadraticChar F d * shortSum a b := by
  have h := Equiv.sum_comp (Equiv.mulLeft₀ d hd)
    (fun x => quadraticChar F (x^3 + (d^2*a)*x + d^3*b))
  change (∑ z : F, quadraticChar F ((d*z)^3+(d^2*a)*(d*z)+d^3*b)) = _ at h
  have polys (z : F) : (d*z)^3+(d^2*a)*(d*z)+d^3*b = d * d^2 * (z^3+a*z+b) := by ring
  simpa only [shortSum, polys, map_mul, quadraticChar_sq_one' hd, mul_one, mul_sum] using h.symm

/-- 同じ j の非特殊な代表から、別の Legendre パラメータへの符号復元。
j の等式は分母を払った形で入力する。 -/
theorem same_j_charSum (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (r l : F)
    (hr4 : (curve r).c₄ ≠ 0) (hl4 : (curve l).c₄ ≠ 0)
    (hr6 : (curve r).c₆ ≠ 0) (hl6 : (curve l).c₆ ≠ 0)
    (hj : (curve r).c₄^3 * (curve l).Δ = (curve l).c₄^3 * (curve r).Δ) :
    charSum l = quadraticChar F (rho r * rho l) * charSum r := by
  let d := rho l / rho r
  have hd : d ≠ 0 := div_ne_zero (div_ne_zero hl6 hl4) (div_ne_zero hr6 hr4)
  have rel : (curve r).c₄^3 * (curve l).c₆^2 = (curve l).c₄^3 * (curve r).c₆^2 := by
    linear_combination (curve r).c₄^3 * (curve l).c_relation -
      (curve l).c₄^3 * (curve r).c_relation - 1728 * hj
  have h4 : d^2 * (curve r).c₄ = (curve l).c₄ := by
    dsimp [d, rho]
    field_simp [hr4, hl4, hr6]
    linear_combination rel
  have h6 : d * (curve l).c₄ * (curve r).c₆ = (curve l).c₆ * (curve r).c₄ := by
    dsimp [d, rho]
    field_simp [hr4, hl4, hr6]
    ring
  have h6' : d^3 * (curve r).c₆ = (curve l).c₆ := by
    apply mul_right_cancel₀ hr4
    linear_combination d * (curve r).c₆ * h4 + h6
  have hA : A l = d^2 * A r := by unfold A; rw [← h4]; ring
  have hB : B l = d^3 * B r := by unfold B; rw [← h6']; ring
  have hs : quadraticChar F d = quadraticChar F (rho r * rho l) := by
    rw [show d = rho l / rho r by rfl, char_div, map_mul, mul_comm]
  rw [charSum_short h2 h3 l, charSum_short h2 h3 r, hA, hB, shortSum_twist _ _ _ hd, hs]

/-- 代表 r のトレース tr から、l の点数を整数として復元する。 -/
theorem points_from_representative (hF : ringChar F ≠ 2) (h3 : (3 : F) ≠ 0) (r l : F)
    (hr4 : (curve r).c₄ ≠ 0) (hl4 : (curve l).c₄ ≠ 0)
    (hr6 : (curve r).c₆ ≠ 0) (hl6 : (curve l).c₆ ≠ 0)
    (hj : (curve r).c₄^3 * (curve l).Δ = (curve l).c₄^3 * (curve r).Δ)
    (tr : ℤ) (seed : tr = (Fintype.card F : ℤ) + 1 - pointCount r) :
    (pointCount l : ℤ) = Fintype.card F + 1 - quadraticChar F (rho r*rho l) * tr := by
  rw [seed, pointCount_eq_charSum hF l, pointCount_eq_charSum hF r,
    same_j_charSum (Ring.two_ne_zero hF) h3 r l hr4 hl4 hr6 hl6 hj]
  ring

/-- 商曲線の ρ の平方類の公式から、実装の辺の符号を導く。
ρq の平方類を与える同種写像論の主張は明示的な仮定。 -/
theorem edge_sign_of_quotient (ell j h dx dy src dst rq u : F) (hu : u ≠ 0)
    (hq : rq = src * ((-j*dx)/(ell*h*dy)) * u^2) :
    quadraticChar F (dst/rq) = quadraticChar F (-ell*j*h*dx*dy*src*dst) := by
  rw [hq, char_div]
  rw [show -ell = (-1)*ell by ring, show -j = (-1)*j by ring]
  simp only [map_mul, char_div, quadraticChar_sq_one' hu, mul_one]
  ring

end Twists

section LocalChecks

/-- §1 の逆元表の漸化式。p%i は i より小さく、零にもならない。 -/
theorem inverse_table_step {p i : ℕ} [Fact p.Prime] (hi : 1 < i) (hip : i < p) :
    p % i < i ∧ p % i ≠ 0 ∧
    (i : ZMod p)⁻¹ = -((p/i : ℕ) : ZMod p) * ((p%i : ℕ) : ZMod p)⁻¹ := by
  have hr : p%i ≠ 0 := by
    intro hz
    rcases (Nat.dvd_prime (Fact.out : Nat.Prime p)).mp (Nat.dvd_of_mod_eq_zero hz) with h | h <;> omega
  have ht := Nat.mod_lt p (by omega : 0 < i)
  have hzn (v : ℕ) (hv : v < p) (h0 : v ≠ 0) : (v : ZMod p) ≠ 0 := by
    intro h
    have e := congrArg ZMod.val h
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt hv, h0] at e
  refine ⟨ht, hr, ?_⟩
  have eqn := congrArg (fun v : ℕ => (v : ZMod p)) (Nat.mod_add_div p i)
  push_cast at eqn
  rw [ZMod.natCast_self] at eqn
  field_simp [hzn i hip (by omega), hzn (p%i) (by omega) hr]
  linear_combination eqn

/-- 商体上の GCD が一次なら、二つのファイバーに共通する根はちょうど一つ。
GCD のスカラー正規化の選び方によらない。 -/
theorem unique_corner {F : Type*} [Field F] [DecidableEq F] (f g : Polynomial F)
    (h : (EuclideanDomain.gcd f g).degree = 1) :
    ∃! x : F, f.IsRoot x ∧ g.IsRoot x := by
  let G := EuclideanDomain.gcd f g
  have hG : G.degree = 1 := h
  have hne : G ≠ 0 := by intro h0; simp [h0] at hG
  have onlyRoot (x : F) : G.IsRoot x ↔ x = -(G.coeff 1)⁻¹ * G.coeff 0 := by
    rw [← Polynomial.mem_roots hne, Polynomial.roots_degree_eq_one hG]
    simp
  let root := -(G.coeff 1)⁻¹ * G.coeff 0
  refine ⟨root, Polynomial.isRoot_gcd_iff_isRoot_left_right.mp ((onlyRoot root).mpr rfl), ?_⟩
  intro x hx
  exact (onlyRoot x).mp (Polynomial.isRoot_gcd_iff_isRoot_left_right.mpr hx)

/-- Hasse 区間の二つの整数は、M² > 16p のとき M を法とする剰余で区別できる。 -/
theorem unique_hasse_lift {p M a b : ℤ} (hM : 0 < M) (hsize : 16*p < M^2)
    (ha : a^2 ≤ 4*p) (hb : b^2 ≤ 4*p) (hmod : a ≡ b [ZMOD M]) : a = b := by
  have hs : (b-a)^2 < M^2 := by nlinarith [sq_nonneg (a+b)]
  have hab : |b-a| < M := by
    by_contra! h
    have hm := mul_self_le_mul_self hM.le h
    rw [← sq, ← sq, sq_abs] at hm
    linarith
  have habs : (b-a).natAbs < M.natAbs := by
    rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs, Int.natCast_natAbs, abs_of_pos hM]
    exact hab
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hmod.dvd habs
  omega

theorem unique_lift_mod_prime {p a b : ℤ} (hp : 17 ≤ p) (ha : a^2 ≤ 4*p)
    (hb : b^2 ≤ 4*p) (hmod : a ≡ b [ZMOD p]) : a=b := by
  apply unique_hasse_lift (p := p) (by omega) _ ha hb hmod
  nlinarith [mul_nonneg (show 0 ≤ p-17 by omega) (show 0 ≤ p by omega)]

/-- §4 の虚二次整元のノルム下界。D は判別式の絶対値。 -/
theorem nonrational_norm_bound {D a b N : ℤ} (hD : 0 ≤ D) (hb : b ≠ 0)
    (hn : 4*N = a^2 + D*b^2) : D ≤ 4*N := by
  have hb' : 1 ≤ b^2 := by
    rcases lt_or_gt_of_ne hb with h | h <;> nlinarith [sq_nonneg (b+1), sq_nonneg (b-1)]
  nlinarith [mul_nonneg hD (sub_nonneg.mpr hb'), sq_nonneg a]

end LocalChecks

section SignedScan

variable {X : Type*} [DecidableEq X]

/-- 受理された辺の符号の積。空の経路の符号は 1。 -/
inductive SignedPath (edge : X → X → ℤ → Prop) : X → X → ℤ → Prop
  | nil (a : X) : SignedPath edge a a 1
  | step {a b c : X} {s t : ℤ} : SignedPath edge a b s → edge b c t → SignedPath edge a c (t*s)

omit [DecidableEq X] in
theorem path_sign_correct (T : X → ℤ) {edge : X → X → ℤ → Prop}
    (localSign : ∀ a b s, edge a b s → T b = s*T a)
    {a b : X} {s : ℤ} (path : SignedPath edge a b s) : T b = s*T a := by
  induction path with
  | nil => simp
  | step path e ih => rw [localSign _ _ _ e, ih, mul_assoc]

/-- sign a b は a の箱で採用した経路の符号。箱を棄却した場合は none。
中心の個別計数を必ず保存し、既に記録した値は再利用する。 -/
def scanTraces (seed : X → ℤ) (sign : X → X → Option ℤ) :
    List X → (X → Option ℤ) → X → Option ℤ
  | [], cache => cache
  | a :: rest, cache =>
    if (cache a).isSome then scanTraces seed sign rest cache
    else scanTraces seed sign rest fun b =>
      if b=a then some (seed a) else (cache b).or ((sign a b).map (fun s => s*seed a))

private theorem scan_invariant (T seed : X → ℤ) (sign : X → X → Option ℤ)
    (seedOK : ∀ a, seed a = T a)
    (valid : ∀ a b s, sign a b = some s → s*T a = T b)
    (todo : List X) (cache : X → Option ℤ)
    (initial : ∀ x v, cache x = some v → v = T x) :
    (∀ x v, scanTraces seed sign todo cache x = some v → v = T x) ∧
    (∀ x, x ∈ todo ∨ (cache x).isSome → scanTraces seed sign todo cache x = some (T x)) := by
  induction todo generalizing cache with
  | nil =>
    refine ⟨initial, ?_⟩
    intro x hx
    cases h : cache x with
    | none => simp [h] at hx
    | some v => simpa [scanTraces, h] using initial x v h
  | cons a rest ih =>
    cases ha : cache a with
    | some va =>
      simp only [scanTraces, ha, Option.isSome_some, if_true]
      obtain ⟨hs,hc⟩ := ih cache initial
      refine ⟨hs, fun x hx => hc x ?_⟩
      rcases hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · simp [ha]
        · exact Or.inl h
      · exact Or.inr h
    | none =>
      simp only [scanTraces, ha, Option.isSome_none, Bool.false_eq_true, if_false]
      let next := fun b => if b=a then some (seed a) else
        (cache b).or ((sign a b).map (fun s => s*seed a))
      have safe (x : X) (v : ℤ) (hv : next x = some v) : v = T x := by
        by_cases hx : x=a
        · simpa [next, hx, seedOK, eq_comm] using hv
        cases hold : cache x with
        | some old =>
          have he : old=v := by simpa [next,hx,hold] using hv
          exact he ▸ initial x old hold
        | none =>
          cases hsign : sign a x with
          | none => simp [next, hx, hold, hsign] at hv
          | some s =>
            have he : s*seed a=v := by simpa [next,hx,hold,hsign] using hv
            rw [← he, seedOK]
            exact valid a x s hsign
      obtain ⟨hs,hc⟩ := ih next safe
      refine ⟨hs, fun x hx => hc x ?_⟩
      rcases hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · simp [next]
        · exact Or.inl h
      · right
        by_cases hx : x=a
        · simp [next,hx]
        · cases hold : cache x with
          | none => simp [hold] at h
          | some v => simp [next, hx, hold]

/-- 中心計数および受理された個々の辺が正しければ、箱の失敗のしかたによらず、
一回の走査後に列挙した全代表に正しいトレースが存在する。 -/
theorem signed_scan_correct (T seed : X → ℤ) (sign : X → X → Option ℤ)
    (edge : X → X → ℤ → Prop) (seedOK : ∀ a, seed a = T a)
    (localSign : ∀ a b s, edge a b s → T b = s*T a)
    (paths : ∀ a b s, sign a b = some s → SignedPath edge a b s)
    (todo : List X) (x : X) (hx : x ∈ todo) :
    scanTraces seed sign todo (fun _ => none) x = some (T x) :=
  (scan_invariant T seed sign seedOK
    (fun a b s h => (path_sign_correct T localSign (paths a b s h)).symm)
    todo _ (by simp)).2 x (Or.inl hx)

end SignedScan

section Boxes

/-- 指数ベクトルの両側対称な整数箱。 -/
def latticeBox (k R : ℕ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset fun _ => Icc (-(R : ℤ)) (R : ℤ)

theorem mem_latticeBox {k R : ℕ} {u : Fin k → ℤ} :
    u ∈ latticeBox k R ↔ ∀ i, -(R : ℤ) ≤ u i ∧ u i ≤ (R : ℤ) := by
  simp [latticeBox, Fintype.mem_piFinset]

@[simp] theorem card_latticeBox (k R : ℕ) : (latticeBox k R).card = (2*R+1)^k := by
  rw [latticeBox, Fintype.card_piFinset_const, Int.card_Icc]
  congr 1
  omega

theorem sub_mem_double_box {k R : ℕ} {u v : Fin k → ℤ}
    (hu : u ∈ latticeBox k R) (hv : v ∈ latticeBox k R) :
    u - v ∈ latticeBox k (2*R) := by
  apply mem_latticeBox.mpr
  intro i
  obtain ⟨hu₁,hu₂⟩ := mem_latticeBox.mp hu i
  obtain ⟨hv₁,hv₂⟩ := mem_latticeBox.mp hv i
  simp only [Pi.sub_apply, Nat.cast_mul, Nat.cast_ofNat]
  omega

variable {k : ℕ} {X : Type*} [AddAction (Fin k → ℤ) X] [DecidableEq X]

def orbitBox (R : ℕ) (a : X) : Finset X :=
  (latticeBox k R).image (fun u => u +ᵥ a)

omit [DecidableEq X] in
private theorem sub_translate {u v : Fin k → ℤ} {a b : X} (h : u +ᵥ a = v +ᵥ b) :
    (u - v) +ᵥ a = b := by
  rw [sub_eq_neg_add, add_vadd, h, ← add_vadd, neg_add_cancel, zero_vadd]

/-- 二箱の交点から、片方の中心へ届く短い指数差を取り出す。 -/
theorem center_mem_double_of_overlap {R : ℕ} {a b t : X}
    (ha : t ∈ orbitBox (k := k) R a) (hb : t ∈ orbitBox (k := k) R b) :
    b ∈ orbitBox (k := k) (2*R) a := by
  obtain ⟨u, hu, eu⟩ := mem_image.mp ha
  obtain ⟨v, hv, ev⟩ := mem_image.mp hb
  exact mem_image.mpr ⟨u-v, sub_mem_double_box hu hv, sub_translate (eu.trans ev.symm)⟩

/-- 半径 2R の範囲に非自明な安定化元がなければ、半径 R の箱は単射。 -/
theorem orbitBox_card {R : ℕ} {a : X}
    (free : ∀ d ∈ latticeBox k (2*R), d +ᵥ a = a → d = 0) :
    (orbitBox (k := k) R a).card = (2*R+1)^k := by
  rw [orbitBox, card_image_of_injOn, card_latticeBox]
  intro u hu v hv h
  exact sub_eq_zero.mp (free (u-v) (sub_mem_double_box hu hv) (sub_translate h))

/-- 各層で走査した中心を自然数で時刻付けする。先の外箱に後の中心がないことから、
内箱の直和をその層の頂点集合に埋め込む。 -/
theorem packing_bound (R : ℕ) (times : Finset ℕ) (center : ℕ → X) (layer : Finset X)
    (fresh : ∀ i ∈ times, ∀ j ∈ times, i < j → center j ∉ orbitBox (k := k) (2*R) (center i))
    (free : ∀ i ∈ times, ∀ d ∈ latticeBox k (2*R), d +ᵥ center i = center i → d = 0)
    (inside : ∀ i ∈ times, orbitBox (k := k) R (center i) ⊆ layer) :
    times.card * (2*R+1)^k ≤ layer.card := by
  let B := fun i => orbitBox (k := k) R (center i)
  have disj : (times : Set ℕ).PairwiseDisjoint B := by
    intro i hi j hj hne
    apply disjoint_left.mpr
    intro t hti htj
    rcases lt_or_gt_of_ne hne with h | h
    · exact fresh i hi j hj h (center_mem_double_of_overlap hti htj)
    · exact fresh j hj i hi h (center_mem_double_of_overlap htj hti)
  have sub : times.biUnion B ⊆ layer := by
    intro t ht
    obtain ⟨i, hi, hit⟩ := mem_biUnion.mp ht
    exact inside i hi hit
  calc
    _ = ∑ i ∈ times, (2*R+1)^k := by simp
    _ = ∑ i ∈ times, (B i).card := sum_congr rfl (fun i hi => (orbitBox_card (free i hi)).symm)
    _ = (times.biUnion B).card := (card_biUnion disj).symm
    _ ≤ _ := card_le_card sub

theorem outer_volume_le (k R : ℕ) : (4*R+1)^k ≤ 2^k * (2*R+1)^k := by
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by omega) k

theorem inner_volume_32 (w : ℕ) : w ^ 16 ≤ (2 * Nat.sqrt w + 1) ^ 32 := by
  have h : w ≤ (2 * Nat.sqrt w + 1)^2 := le_trans (Nat.lt_succ_sqrt' w).le
    (Nat.pow_le_pow_left (by omega) 2)
  have hb := Nat.pow_le_pow_left h 16
  simpa only [← pow_mul] using hb

end Boxes

section NormBoxes

variable {k : ℕ}

/-- 分解素イデアルの一方ずつを使った積のノルム。 -/
def relationNorm (ell : Fin k → ℕ) (d : Fin k → ℤ) : ℕ :=
  ∏ i, (ell i)^(d i).natAbs

theorem relationNorm_le {R L : ℕ} (hL : 0 < L) (ell : Fin k → ℕ) (hell : ∀ i, ell i ≤ L)
    {d : Fin k → ℤ} (hd : d ∈ latticeBox k R) : relationNorm ell d ≤ L^(R*k) := by
  calc
    _ ≤ ∏ _ : Fin k, L^R := by
      apply prod_le_prod' (s := univ)
      intro i _
      have hh := mem_latticeBox.mp hd i
      have hab : (d i).natAbs ≤ R := by
        rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, abs_le]
        exact hh
      exact (Nat.pow_le_pow_left (hell i) _).trans (Nat.pow_le_pow_right hL hab)
    _ = _ := by simp [pow_mul]

/-- 主イデアルの生成元を (a+b√−D)/2 と書いたときの二つの入力。
b=0 のとき、整数の主イデアルは共役な素イデアルに等しい付値を持つ。 -/
structure PrincipalRelation (D : ℕ) (ell : Fin k → ℕ) (d : Fin k → ℤ) where
  a : ℤ
  b : ℤ
  normForm : 4*(relationNorm ell d : ℤ) = a^2 + (D:ℤ)*b^2
  conjugateValuations : b=0 → ∀ i, max (d i) 0 = max (-(d i)) 0

/-- 作用の関係が主イデアルから上の証拠を与えるとき、小ノルムなら箱は単射。
記録の存在は実際の CM 作用に対して証明する必要がある。 -/
theorem orbitBox_card_of_norm {X : Type*} [AddAction (Fin k → ℤ) X] [DecidableEq X]
    (a : X) (R D L : ℕ) (ell : Fin k → ℕ) (hL : 0 < L) (hell : ∀ i, ell i ≤ L)
    (small : 4*L^((2*R)*k) < D)
    (principal : ∀ d ∈ latticeBox k (2*R), d +ᵥ a = a → Nonempty (PrincipalRelation D ell d)) :
    (orbitBox (k := k) R a).card = (2*R+1)^k := by
  apply orbitBox_card
  intro d hd ha
  obtain ⟨w⟩ := principal d hd ha
  have budget := relationNorm_le hL ell hell hd
  have hN : (4:ℤ)*(relationNorm ell d : ℤ) < D := by
    exact_mod_cast lt_of_le_of_lt (Nat.mul_le_mul_left 4 budget) small
  have hb : w.b = 0 := by
    by_contra h
    exact (not_le_of_gt hN) (nonrational_norm_bound (by positivity) h w.normForm)
  funext i
  have v := w.conjugateValuations hb i
  change d i = 0
  omega

end NormBoxes

section Scan

variable {X : Type*} [DecidableEq X]

/-- mark a は成功時に確定する頂点の集合。失敗した箱なら中心だけを返せる。 -/
def newCenters (mark : X → Finset X) : List X → Finset X → List X
  | [], _ => []
  | a :: rest, seen =>
    if a ∈ seen then newCenters mark rest seen
    else a :: newCenters mark rest (seen ∪ mark a)

private theorem centers_avoid_seen (mark : X → Finset X) (todo : List X) (seen : Finset X) :
    ∀ x ∈ newCenters mark todo seen, x ∉ seen := by
  induction todo generalizing seen with
  | nil => simp [newCenters]
  | cons a rest ih =>
    by_cases ha : a ∈ seen
    · simpa [newCenters, ha] using ih seen
    · intro x hx
      simp only [newCenters, ha, if_false, List.mem_cons] at hx
      rcases hx with rfl | h
      · exact ha
      · exact fun hs => ih _ x h (mem_union_left _ hs)

/-- 後で採用する中心は先に確定した頂点集合の外にある。 -/
theorem centers_fresh (mark : X → Finset X) (todo : List X) (seen : Finset X) :
    (newCenters mark todo seen).Pairwise (fun a b => b ∉ mark a) := by
  induction todo generalizing seen with
  | nil => simp [newCenters]
  | cons a rest ih =>
    by_cases ha : a ∈ seen
    · simpa [newCenters, ha] using ih seen
    · simp only [newCenters, ha, if_false, List.pairwise_cons]
      exact ⟨fun b hb hmark => centers_avoid_seen _ _ _ b hb (mem_union_right _ hmark), ih _⟩

variable {k : ℕ} [AddAction (Fin k → ℤ) X]

/-- 層内の良い中心の外箱が完成する場合の走査の充填上界。
todo に他の層や失敗する中心を含めてもよい。 -/
theorem scan_packing_bound [Inhabited X] (R : ℕ) (mark : X → Finset X) (todo : List X)
    (seen layer : Finset X) (good : X → Bool)
    (filled : ∀ a, good a = true → orbitBox (k := k) (2*R) a ⊆ mark a)
    (free : ∀ a, good a = true → ∀ d ∈ latticeBox k (2*R), d +ᵥ a = a → d = 0)
    (inside : ∀ a, good a = true → orbitBox (k := k) R a ⊆ layer) :
    ((newCenters mark todo seen).filter good).length * (2*R+1)^k ≤ layer.card := by
  let L := (newCenters mark todo seen).filter good
  let c := fun i : ℕ => L[i]?.getD default
  have getC {i : ℕ} (hi : i < L.length) : c i = L[i] := by simp [c, List.getElem?_eq_getElem hi]
  have hgood {i : ℕ} (hi : i < L.length) : good (c i) = true := by
    have hmem : L[i] ∈ L := List.getElem_mem hi
    rw [getC hi]
    exact (List.mem_filter.mp hmem).2
  have hfresh : L.Pairwise (fun a b => b ∉ mark a) := (centers_fresh mark todo seen).filter _
  have separation : ∀ i ∈ range L.length, ∀ j ∈ range L.length, i < j →
      c j ∉ orbitBox (k := k) (2*R) (c i) := by
    intro i hi j hj hij hbox
    rw [mem_range] at hi hj
    have bad := filled (c i) (hgood hi) hbox
    rw [getC hi, getC hj] at bad
    exact (List.pairwise_iff_getElem.mp hfresh i j hi hj hij) bad
  simpa only [card_range] using packing_bound R (range L.length) c layer separation
    (fun i hi => free _ (hgood (mem_range.mp hi)))
    (fun i hi => inside _ (hgood (mem_range.mp hi)))

end Scan

section Splitting

/-- 独立な試行のうち、先頭 n 回で成功が k 回以下となるモデル確率。
q i は候補 i の厳密分解確率。 -/
noncomputable def fewSplits (q : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n+1, 0 => (1-q n) * fewSplits q n 0
  | n+1, k+1 => (1-q n)*fewSplits q n (k+1) + q n*fewSplits q n k

/-- 独立モデルの裾を一様に抑える。有限体上の曲線への移行には
有限レベルのトレース等分布評価が別途必要。 -/
theorem fewSplits_bound (q : ℕ → ℝ) (hq : ∀ i, 1/4 ≤ q i ∧ q i ≤ 1) (n k : ℕ) :
    fewSplits q n k ≤ (2:ℝ)^k * ((n:ℝ)+1)^k * (3/4:ℝ)^n := by
  induction n generalizing k with
  | zero =>
    simpa only [fewSplits, Nat.cast_zero, zero_add, one_pow, pow_zero, mul_one] using
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) : 1 ≤ (2:ℝ)^k)
  | succ n ih =>
    have qr := hq n
    have hn : (0:ℝ) ≤ n := by positivity
    cases k with
    | zero =>
      simp only [fewSplits, pow_zero, one_mul]
      calc
        _ ≤ (1-q n)*(3/4:ℝ)^n := mul_le_mul_of_nonneg_left (by simpa using ih 0) (by linarith)
        _ ≤ (3/4:ℝ)*(3/4:ℝ)^n := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
    | succ k =>
      let C := (2:ℝ)^k
      let v := (n:ℝ)+1
      let g := (3/4:ℝ)^n
      have hC : 0 ≤ C := by dsimp [C]; positivity
      have hv : 0 ≤ v := by dsimp [v]; positivity
      have hg : 0 ≤ g := by dsimp [g]; positivity
      have step : v^(k+1) + v^k ≤ (v+1)^(k+1) := by
        calc
          _ = v^k * (v+1) := by ring
          _ ≤ (v+1)^k * (v+1) := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ hv (by linarith) _) (by linarith)
          _ = _ := (pow_succ ..).symm
      have hbig : 0 ≤ (2*C)*v^(k+1)*g := by positivity
      have hsmall : 0 ≤ C*v^k*g := by positivity
      have hi : fewSplits q n (k+1) ≤ (2*C)*v^(k+1)*g := by
        simpa only [C, v, g, pow_succ (2 : ℝ), mul_comm ((2:ℝ)^k) 2] using ih (k+1)
      change (1-q n)*fewSplits q n (k+1) + q n*fewSplits q n k ≤ _
      calc
        _ ≤ (1-q n)*((2*C)*v^(k+1)*g) + q n*(C*v^k*g) :=
          add_le_add (mul_le_mul_of_nonneg_left hi (by linarith))
            (mul_le_mul_of_nonneg_left (ih k) (by linarith))
        _ ≤ (3/4)*((2*C)*v^(k+1)*g) + 1*(C*v^k*g) :=
          add_le_add (mul_le_mul_of_nonneg_right (by linarith) hbig)
            (mul_le_mul_of_nonneg_right qr.2 hsmall)
        _ ≤ (3/2*C*g)*(v^(k+1)+v^k) := by nlinarith [hsmall]
        _ ≤ (3/2*C*g)*(v+1)^(k+1) := mul_le_mul_of_nonneg_left step (by positivity)
        _ = _ := by simp only [C, v, g, Nat.cast_succ, pow_succ]; ring

end Splitting

section Decay

/-- m = 1000(1+⌊log₂ w⌋) とする原稿の設定で、独立モデルの例外確率に
w¹⁰⁰ を掛けても有界。定数は k にだけ依存する。 -/
theorem rare_split_profile (k : ℕ) :
    ∃ K : ℝ, ∀ (w : ℕ) (q : ℕ → ℝ), (∀ i, 1/4 ≤ q i ∧ q i ≤ 1) →
      (w:ℝ)^100 * fewSplits q (1000*(Nat.log 2 w+1)) k ≤ K := by
  let f := fun s : ℕ => ((s:ℝ)+1)^k * (6/7:ℝ)^s
  have hsum : Summable f := by
    have hs := summable_pow_mul_geometric_of_norm_lt_one k (r := (6/7 : ℝ)) (by norm_num)
    apply (((summable_nat_add_iff 1).mpr hs).mul_right (7/6 : ℝ)).congr
    intro n
    simp [f, pow_succ]
    ring
  let K := ∑' s, f s
  have match_le (m : ℕ) : f m ≤ K := by
    have h := hsum.sum_le_tsum {m} (fun i _ => (by dsimp [f]; positivity))
    simpa [K] using h
  refine ⟨2^k*K, ?_⟩
  intro w q hq
  let bits := Nat.log 2 w+1
  let m := 1000*bits
  have hw : (w : ℝ) ≤ (2:ℝ)^bits := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) w).le
  have short : (w:ℝ)^100 * (7/8 : ℝ)^m ≤ 1 := by
    have expEq : m = 10*(bits*100) := by dsimp [m]; omega
    calc
      _ ≤ ((2:ℝ)^bits)^100 * (7/8:ℝ)^m :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hw _) (by positivity)
      _ = (2 * (7/8:ℝ)^10)^(bits*100) := by rw [expEq, mul_pow, pow_mul 2, pow_mul]
      _ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have split : (3/4:ℝ)^m = (6/7:ℝ)^m * (7/8:ℝ)^m := by
    rw [← mul_pow]; norm_num
  have hfn : 0 ≤ f m := by dsimp [f]; positivity
  change (w:ℝ)^100 * fewSplits q m k ≤ 2^k*K
  have hw0 : 0 ≤ (w:ℝ)^100 := pow_nonneg (Nat.cast_nonneg _) _
  have h2k : 0 ≤ (2:ℝ)^k := pow_nonneg (by norm_num) _
  calc
    _ ≤ (w:ℝ)^100 * ((2:ℝ)^k * ((m:ℝ)+1)^k * (3/4:ℝ)^m) :=
      mul_le_mul_of_nonneg_left (fewSplits_bound q hq m k) hw0
    _ = (2:ℝ)^k * f m * ((w:ℝ)^100 * (7/8:ℝ)^m) := by rw [split]; dsimp [f]; ring
    _ ≤ (2:ℝ)^k * f m * 1 := mul_le_mul_of_nonneg_left short (mul_nonneg h2k hfn)
    _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left (match_le m) h2k

end Decay

section Costs

/-- 分解成功率が (ℓ−1−r)/(2(ℓ−1)) のときに使う一様下界。 -/
theorem split_fraction_ge_quarter {ell roots : ℝ} (hℓ : 5 ≤ ell) (hr : roots ≤ 2) :
    1/4 ≤ (ell - 1 - roots) / (2 * (ell - 1)) := by
  rw [le_div_iff₀ (by linarith : 0 < 2 * (ell - 1))]
  linarith

noncomputable def envelope (d s : ℕ) : ℝ := ((s : ℝ)+1)^d * (3/4 : ℝ)^s

private theorem envelope_summable (d : ℕ) : Summable (envelope d) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one d
    (r := (3/4 : ℝ)) (by norm_num)
  have h' := (summable_nat_add_iff 1).mpr h
  apply (h'.mul_right (4/3 : ℝ)).congr
  intro n
  simp [envelope, pow_succ]
  ring

/-- 各層の個数に指数減衰する主項と一様誤差 E があり、次数別の費用が
多項式で抑えられるときの有限和。定数 K は走査層数 m と入力 p に依存しない。 -/
theorem weighted_layer_bound (k b : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (m : ℕ) (p E A B : ℝ) (J cost : ℕ → ℝ),
      0 ≤ p → 0 ≤ E → 0 ≤ A → 0 ≤ B →
      (∀ s < m, 0 ≤ J s) →
      (∀ s < m, J s ≤ A*p*envelope k s + E) →
      (∀ s < m, cost s ≤ B*((s : ℝ)+1)^b) →
      ∑ s ∈ range m, J s * cost s ≤
        A*p*B*K + E*B*(m : ℝ)*((m : ℝ)+1)^b := by
  let K := ∑' s, envelope (k+b) s
  have hn (d s : ℕ) : 0 ≤ envelope d s := by unfold envelope; positivity
  refine ⟨K, tsum_nonneg (hn _), ?_⟩
  intro m p E A B J cost hp hE hA hB hJ htail hcost
  have one (s : ℕ) (hs : s ∈ range m) :
      J s * cost s ≤ A*p*B * envelope (k+b) s + E*B*((m : ℝ)+1)^b := by
    have hsm := mem_range.mp hs
    have he : ((s : ℝ)+1)^b ≤ ((m : ℝ)+1)^b :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hsm.le 1) b
    calc
      _ ≤ J s * (B*((s : ℝ)+1)^b) := mul_le_mul_of_nonneg_left (hcost s hsm) (hJ s hsm)
      _ ≤ (A*p*envelope k s + E) * (B*((s : ℝ)+1)^b) :=
        mul_le_mul_of_nonneg_right (htail s hsm) (by positivity)
      _ = A*p*B * envelope (k+b) s + E*B*((s : ℝ)+1)^b := by
        unfold envelope
        rw [pow_add]
        ring
      _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left he (by positivity)) _
  have hs := (envelope_summable (k+b)).sum_le_tsum (range m) (fun i _ => hn _ i)
  calc
    _ ≤ ∑ s ∈ range m, (A*p*B * envelope (k+b) s + E*B*((m : ℝ)+1)^b) :=
      sum_le_sum one
    _ = A*p*B * (∑ s ∈ range m, envelope (k+b) s) + E*B*(m : ℝ)*((m : ℝ)+1)^b := by
      rw [sum_add_distrib, ← mul_sum]
      simp
      ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hs (by positivity)) _

/-- 層 s の中心数 Cₛ と頂点数 Jₛ の関係 CₛV ≤ Jₛ を使って、
各中心の外箱をすべて数えた費用を次数別の重み付き和に戻す。 -/
theorem packed_work_le (k R m : ℕ) (centers vertices cost : ℕ → ℕ)
    (packed : ∀ s < m, centers s * (2*R+1)^k ≤ vertices s) :
    ∑ s ∈ range m, centers s * (4*R+1)^k * cost s ≤
      2^k * ∑ s ∈ range m, vertices s * cost s := by
  rw [mul_sum]
  apply sum_le_sum
  intro s hs
  calc
    _ ≤ centers s * (2^k * (2*R+1)^k) * cost s :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (outer_volume_le k R))
    _ = 2^k * (centers s * (2*R+1)^k) * cost s := by ring
    _ ≤ 2^k * vertices s * cost s :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (packed s (mem_range.mp hs)))
    _ = _ := by ring

/-- p−2 個のワードの書出しを課金するときの明示出力下界。 -/
theorem output_lower_bound {p writes : ℕ} (hp : 4 ≤ p) (h : p-2 ≤ writes) :
    p ≤ 2*writes := by omega

end Costs

section Total

/-- 実行記録を各層の中心数・頂点数・一訪問の費用で記述する。
other は表・代表の計数・軸・例外・書出しを合計したワード数。 -/
structure WorkAccount where
  radius : ℕ
  layers : ℕ
  centers : ℕ → ℕ
  vertices : ℕ → ℕ
  visit : ℕ → ℕ
  other : ℕ

def WorkAccount.boxWork (a : WorkAccount) (k : ℕ) : ℕ :=
  ∑ s ∈ range a.layers, a.centers s * (4*a.radius+1)^k * a.visit s

/-- §6 の条件付き総計。K は p、層数、誤差 E、個々の実行記録に依存しない。
仮定は層ごとの充填、有限レベルの誤差、その総予算、各段の操作数。 -/
theorem total_linear_of_estimates (k b : ℕ) (A B D H : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hH : 0 ≤ H) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (p time : ℕ) (a : WorkAccount) (E : ℝ),
      4 ≤ p → 0 ≤ E → p-2 ≤ time → time ≤ a.other + a.boxWork k →
      (a.other : ℝ) ≤ H*p →
      (∀ s < a.layers, a.centers s * (2*a.radius+1)^k ≤ a.vertices s) →
      (∀ s < a.layers, (a.vertices s : ℝ) ≤ A*p*envelope k s + E) →
      (∀ s < a.layers, (a.visit s : ℝ) ≤ B*((s:ℝ)+1)^b) →
      E*(a.layers:ℝ)*((a.layers:ℝ)+1)^b ≤ D*p →
      (p:ℝ)/2 ≤ time ∧ (time:ℝ) ≤ K*p := by
  obtain ⟨L,hL,weighted⟩ := weighted_layer_bound k b
  refine ⟨H + 2^k*(A*B*L+B*D), by positivity, ?_⟩
  intro p time a E hp hE hwrite htime hother hpack htail hvisit herror
  constructor
  · have lo : (p : ℝ) ≤ 2*(time:ℝ) := by exact_mod_cast output_lower_bound hp hwrite
    linarith
  · have packed := packed_work_le k a.radius a.layers a.centers a.vertices a.visit hpack
    have hb : (a.boxWork k : ℝ) ≤ (2:ℝ)^k *
        ∑ s ∈ range a.layers, (a.vertices s : ℝ)*(a.visit s : ℝ) := by
      exact_mod_cast packed
    have layers := weighted a.layers p E A B (fun s => (a.vertices s : ℝ))
      (fun s => (a.visit s : ℝ)) (by positivity) hE hA hB (fun _ _ => by positivity) htail hvisit
    have he' := mul_le_mul_of_nonneg_left herror hB
    have full : (time:ℝ) ≤ (a.other:ℝ) + (a.boxWork k : ℝ) := by exact_mod_cast htime
    calc
      (time:ℝ) ≤ _ := full
      _ ≤ H*p + (2:ℝ)^k * (∑ s ∈ range a.layers, (a.vertices s : ℝ)*(a.visit s : ℝ)) :=
        add_le_add hother hb
      _ ≤ H*p + (2:ℝ)^k * (A*p*B*L + B*(D*p)) := by
        apply add_le_add_left
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact layers.trans (add_le_add_left (by linear_combination he') _)
      _ = _ := by ring

end Total

section Asymptotic

open Filter Asymptotics

/-- p が奇素数を走り、無限大に向かうフィルター。 -/
def oddPrimesAtTop : Filter ℕ :=
  atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ p ≠ 2}

/-- 実際の実行時間関数に §5–6 の費用評価を与えたときの漸近定理。 -/
theorem theta_of_word_estimates (k b : ℕ) (A B D H : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (T : ℕ → ℕ) (account : ℕ → WorkAccount) (err : ℕ → ℝ)
    (estimates : ∀ᶠ p in oddPrimesAtTop,
      let a := account p
      0 ≤ err p ∧ p-2 ≤ T p ∧ T p ≤ a.other + a.boxWork k ∧
      (a.other:ℝ) ≤ H*p ∧
      (∀ s < a.layers, a.centers s * (2*a.radius+1)^k ≤ a.vertices s) ∧
      (∀ s < a.layers, (a.vertices s:ℝ) ≤ A*p*envelope k s + err p) ∧
      (∀ s < a.layers, (a.visit s:ℝ) ≤ B*((s:ℝ)+1)^b) ∧
      err p*(a.layers:ℝ)*((a.layers:ℝ)+1)^b ≤ D*p) :
    (fun p => (T p : ℝ)) =Θ[oddPrimesAtTop] (fun p => (p : ℝ)) := by
  obtain ⟨K, _, total⟩ := total_linear_of_estimates k b A B D H hA hB hD hH
  have large : ∀ᶠ p in oddPrimesAtTop, 4 ≤ p :=
    (eventually_ge_atTop 4).filter_mono (show oddPrimesAtTop ≤ atTop from inf_le_left)
  have bounds : ∀ᶠ (p : ℕ) in oddPrimesAtTop, (p:ℝ)/2 ≤ (T p : ℝ) ∧ (T p:ℝ) ≤ K*p := by
    filter_upwards [large, estimates] with p hp he
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := he
    exact total p (T p) (account p) (err p) hp h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  constructor
  · apply IsBigO.of_bound K
    filter_upwards [bounds] with p h
    simpa only [Real.norm_natCast] using h.2
  · apply IsBigO.of_bound 2
    filter_upwards [bounds] with p h
    simp only [Real.norm_natCast]
    linarith [h.1]

end Asymptotic

end LegendreResearch
