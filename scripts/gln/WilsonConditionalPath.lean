import WilsonQuaternionTransfer

/-!
Iterated integration along links whose conditional Wilson fields are fixed.
A field entry contains its concentration and the center of the conditional law.
-/

noncomputable section
namespace WilsonGln
open QuaternionForms MeasureTheory

theorem translateRight (t : ℝ) (n : ℕ) (p y : S3) :
    transfer t (fun q => spinChar n (q*y)) p = coeff t n * spinChar n (p*y) := by
  rw [spinChar_mul_comm n p y, ← normalizedEigen]
  unfold transfer link
  congr 1
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  beta_reduce
  rw [spinChar_mul_comm n (p*q) y, mul_assoc]

theorem transferScale (t a : ℝ) (f : S3 → ℝ) (p : S3) :
    transfer t (fun q => a * f q) p = a * transfer t f p := by
  unfold transfer link
  simp only [mul_left_comm (Real.exp _) a, integral_const_mul, mul_div_assoc]

abbrev Fields := List (ℝ × S3)

def walk (n : ℕ) : Fields → S3 → ℝ
  | [], p => spinChar n p
  | (t,x)::l, p => transfer t (walk n l) (p*x)

def centers : Fields → S3
  | [] => 1
  | (_,x)::l => x * centers l

def gain (n : ℕ) : Fields → ℝ
  | [] => 1
  | (t,_)::l => coeff t n * gain n l

theorem pathIdentity (n : ℕ) (l : Fields) (p : S3) :
    walk n l p = gain n l * spinChar n (p * centers l) := by
  induction l generalizing p with
  | nil => simp [walk, centers, gain]
  | cons a l ih =>
    obtain ⟨t,x⟩ := a
    rw [walk, gain, centers, funext ih, transferScale, translateRight, mul_assoc]
    ring

def cost (n : ℕ) : ℝ := (n:ℝ) * (n+1:ℝ) + 1

theorem costStep (n : ℕ) : cost (n+1) = cost n + 2 * (n+1:ℝ) := by
  unfold cost
  push_cast
  ring

theorem radialDecay {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) :
    (2 * t + cost n) * coeff t n ≤ 2 * t := by
  induction n, hn using Nat.le_induction with
  | base =>
    have r := (div_le_iff₀ (by positivity : (0:ℝ) < 2*t+3)).mp (fundamentalGap ht).1
    norm_num [cost]
    linarith only [r]
  | succ m _ ih =>
    rw [costStep]
    have u := mul_le_mul_of_nonneg_left (coeffDecreasing ht (Nat.le_succ m))
      (show 0 ≤ cost m by unfold cost; positivity)
    linarith only [ih, u, coeffRatio ht m]

theorem underCap {t R : ℝ} (ht : 0 ≤ t) (hR : t ≤ R) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ coeff t n ∧ coeff t n ≤ 2 * R / (2 * R + cost n) := by
  have r := ht.trans hR
  have c : 0 < cost n := by unfold cost; positivity
  obtain e | e := ht.eq_or_lt
  · subst t
    have k : n ≠ 0 := Nat.ne_of_gt hn
    simp only [coeffAtZero, k, ite_false]
    exact ⟨le_rfl, by positivity⟩
  · refine ⟨(coeffPositive e _).le, (le_div_iff₀ (by positivity)).mpr ?_⟩
    have a := coeffDecreasing e (Nat.zero_le n)
    rw [coeffVacuum] at a
    linarith only [radialDecay e hn, mul_nonneg (sub_nonneg.mpr hR) (sub_nonneg.mpr a)]

theorem gainBound {R : ℝ} (l : Fields)
    (h : ∀ z ∈ l, 0 ≤ z.1 ∧ z.1 ≤ R) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ gain n l ∧ gain n l ≤ (2*R / (2*R + cost n)) ^ l.length := by
  induction l with
  | nil => simp [gain]
  | cons a l ih =>
    obtain ⟨t,x⟩ := a
    obtain ⟨a,b⟩ := h (t,x) (List.mem_cons_self)
    obtain ⟨c,d⟩ := underCap a b hn
    obtain ⟨u,v⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    rw [gain, List.length_cons, pow_succ']
    exact ⟨mul_nonneg c u, mul_le_mul d v u (c.trans d)⟩

theorem pathBound {b : ℝ} (l : Fields)
    (h : ∀ z ∈ l, 0 ≤ z.1 ∧ z.1 ≤ 6*b) {n : ℕ} (hn : 1 ≤ n) (p : S3) :
    |walk n l p| / (n+1:ℝ) ≤ (12*b / (12*b + cost n)) ^ l.length := by
  obtain ⟨u,v⟩ := gainBound (R := 6*b) l h hn
  rw [show (2:ℝ) * (6*b) = 12*b by ring] at v
  rw [pathIdentity, abs_mul, abs_of_nonneg u, div_le_iff₀ (by positivity)]
  exact mul_le_mul v (abs_spinChar_le n _) (abs_nonneg _) (u.trans v)

end WilsonGln

#print axioms WilsonGln.pathIdentity
#print axioms WilsonGln.pathBound

