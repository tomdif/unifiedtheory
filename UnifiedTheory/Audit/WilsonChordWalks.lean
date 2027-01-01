/-
Scalar and counting implications for WILSON_CHORD_WALKS.
The contact interpretation and walk recurrence are supplied separately.
-/
import UnifiedTheory.Audit.WilsonMagneticHexagons
import Mathlib.Tactic.FieldSimp
open Finset
noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonChordWalks

theorem charge {n₂ n₃ T P C : ℕ} (ht : n₂+2*n₃ = T+P)
    (hc : 2*P+n₃ ≤ 2*C) : 2*n₂+5*n₃ ≤ 2*(T+C) := by omega

theorem weight {f g h : ℝ} {n₂ n₃ T P C : ℕ} (ht : n₂+2*n₃ = T+P)
    (hc : 2*P+n₃ ≤ 2*C) (hf : 1 ≤ f) (hh : 0 ≤ h)
    (hu : g^2 ≤ h^2 * f^5) :
    f^n₂ * g^n₃ ≤ f^(T+C) * h^n₃ := by
  have h0 : 0 ≤ f := by linarith
  have h1 : (f^n₂ * g^n₃)^2 ≤ (f^(T+C) * h^n₃)^2 := by
    calc
      _ = f^(2*n₂) * (g^2)^n₃ := by rw [mul_pow, ← pow_mul f n₂ 2, ← pow_mul g n₃ 2, ← pow_mul g 2 n₃,
          Nat.mul_comm n₂ 2, Nat.mul_comm n₃ 2]
      _ ≤ f^(2*n₂) * (h^2*f^5)^n₃ := by gcongr
      _ = f^(2*n₂+5*n₃) * (h^2)^n₃ := by rw [mul_pow, pow_add, pow_mul f 5 n₃]; ring
      _ ≤ f^(2*(T+C)) * (h^2)^n₃ := by
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hf (charge ht hc)) (by positivity)
      _ = (f^(T+C) * h^n₃)^2 := by
        rw [mul_pow, ← pow_mul f (T+C) 2, ← pow_mul h 2 n₃, ← pow_mul h n₃ 2,
          Nat.mul_comm 2 (T+C), Nat.mul_comm 2 n₃]
  have h2 : 0 ≤ f^(T+C) * h^n₃ := by positivity
  nlinarith

theorem chosen_step (x y W F : ℝ) (hw : 0 ≤ W) (hf : 0 ≤ F) (h : x ≤ y) :
    W*F*x ≤ W*F*y := mul_le_mul_of_nonneg_left h (mul_nonneg hw hf)

theorem terminal_turn :
    (0.129457:ℝ)*1.122^6*1.154^3 < 0.5 ∧
    (1.537590:ℝ)^2 < 1.122^5 * 1.154^2 := by norm_num

theorem arithmetic : 2^39*5*1154*1122 < 2^64 ∧
    2^39*129457 < 2^64 ∧ 2^32*1000000 < 2^64 := by decide

theorem early : 5501488933+1290569545+334997481+93664742+27699970 < 7249000000 := by decide

theorem short_winding : 613748116+1237907726+1191933168 < 3045000000 := by decide

theorem middle_winding :
    706362591+3826873+321656033+13399470+128237910+16077861+
    47815597+11790349+209311 < 1250000000 := by decide

theorem tail : 7248420671+364436509 < 7614000000 ∧ 915916002 < 916000000 := by decide

theorem flux_square (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a^2+b^2+c^2 ≤ (a+b+c)^2 := by
  nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg hb hc]

theorem budget :
    (0.011025:ℝ)*0.191773+0.000507*0.043084+(0.16888-0.000507)*0.009815+
    0.02348*0.04667+(0.16888-0.02348)*0.005960+
    0.04410*0.012044+(0.16888-0.04410)*0.002065+
    0.16888*(0.00146+0.003352+0.007614+(0.01544+0.000876)/1.67219)+
    3*(0.003045/3)^2+2*(0.003045/3)*0.00231+0.00231^2 < 0.01030 := by norm_num

end UnifiedTheory.Audit.WilsonChordWalks
