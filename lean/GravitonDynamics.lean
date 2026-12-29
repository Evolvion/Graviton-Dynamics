import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite algebra in "Graviton Relative Entropy and the Reconstruction of
Gravitational Self-Interaction". The real variables are reduced coefficients.
The PDE, geometric identities and harmonic reductions are inputs.
-/
namespace GravitonDynamics

/-- The comparison once the source vanishes and the remainder is bounded. -/
theorem comparison (D S p : ℝ) (h : D = S + p) (hp : 0 ≤ p) (hu : 3*p ≤ S) :
    S ≤ D ∧ D ≤ 4*S/3 := by
  constructor <;> linarith

/-- The extra U1 contribution cancels when the second frequency doubles.
The variable t is omega squared times either real component of U1. -/
theorem twoFrequencies (beta t : ℝ) :
    (5*(beta + 4*t/3) - 2*(beta + 10*t/3))/3 = beta := by ring

/-- Four normalized tests in the per-factor class U1 = 0. -/
theorem fourTests (u v w : ℝ) :
    (0 ≤ -6*v + 3*w ∧ 0 ≤ 2*v - 3*w ∧
     0 ≤ -16*u - 2*v - 3*w ∧ 0 ≤ 16*u + 6*v + 3*w) ↔
    (u = 0 ∧ v = 0 ∧ w = 0) := by
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp

/-- The four normalized rows need different positive factors to give
the raw gaps. The last inequality tests sqrt 2 times the fifth gap. -/
theorem fiveTests (u v w t a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    let r₁ := -6*v + 3*w
    let r₂ := 2*v - 3*w
    let r₃ := -16*u - 2*v - 3*w - 24*t
    let r₄ := 16*u + 6*v + 3*w + 8*t
    (0 ≤ r₁ ∧ 0 ≤ r₂ ∧ 0 ≤ r₃ ∧ 0 ≤ r₄ ∧
     0 ≤ -(a*r₁ + b*r₂ + c*r₃ + d*r₄)) ↔
    (u = 0 ∧ v = 0 ∧ w = 0 ∧ t = 0) := by
  intro r₁ r₂ r₃ r₄
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    have q₁ := mul_nonneg ha.le h₁
    have q₂ := mul_nonneg hb.le h₂
    have q₃ := mul_nonneg hc.le h₃
    have q₄ := mul_nonneg hd.le h₄
    have e₁ : r₁ = 0 := (mul_eq_zero.mp (show a*r₁ = 0 by linarith)).resolve_left ha.ne'
    have e₂ : r₂ = 0 := (mul_eq_zero.mp (show b*r₂ = 0 by linarith)).resolve_left hb.ne'
    have e₃ : r₃ = 0 := (mul_eq_zero.mp (show c*r₃ = 0 by linarith)).resolve_left hc.ne'
    have e₄ : r₄ = 0 := (mul_eq_zero.mp (show d*r₄ = 0 by linarith)).resolve_left hd.ne'
    dsimp [r₁, r₂, r₃, r₄] at e₁ e₂ e₃ e₄
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [e₁, e₂, e₃, e₄]
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    simp [r₁, r₂, r₃, r₄]

/-- Pad a list of at most n+1 rows by zeros. A nonzero vector passes
all rows even with arbitrary nonnegative Einstein costs. -/
theorem fixedInsufficient (n : ℕ) (A : (Fin (n+1) → ℝ) →ₗ[ℝ] (Fin (n+1) → ℝ))
    (p : Fin (n+1) → ℝ) (hp : ∀ i, 0 ≤ p i) :
    ∃ c : Fin (n+1) → ℝ, c ≠ 0 ∧ ∀ i, 0 ≤ p i + A c i := by
  by_cases h : Function.Injective A
  · obtain ⟨c, hc⟩ := LinearMap.surjective_of_injective h (fun _ => 1)
    refine ⟨c, ?_, ?_⟩
    · intro hz
      have hh := congrFun hc 0
      simp [hz] at hh
    · intro i
      rw [hc]
      exact add_nonneg (hp i) zero_le_one
  · unfold Function.Injective at h
    push Not at h
    obtain ⟨a, b, hab, hne⟩ := h
    refine ⟨a-b, sub_ne_zero.mpr hne, ?_⟩
    intro i
    simpa [map_sub, hab] using hp i

theorem threeInsufficient (A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
    (p : Fin 3 → ℝ) (hp : ∀ i, 0 ≤ p i) :
    ∃ c : Fin 3 → ℝ, c ≠ 0 ∧ ∀ i, 0 ≤ p i + A c i :=
  fixedInsufficient 2 A p hp

theorem fourInsufficient (A : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    (p : Fin 4 → ℝ) (hp : ∀ i, 0 ≤ p i) :
    ∃ c : Fin 4 → ℝ, c ≠ 0 ∧ ∀ i, 0 ≤ p i + A c i :=
  fixedInsufficient 3 A p hp

/-- Each pair gives a nonnegative baseline and a response to an odd
coupling. At zero baseline the odd response must vanish. -/
theorem finiteOdd (rows : List (ℝ × ℝ))
    (compatible : ∀ z ∈ rows, 0 ≤ z.1 ∧ (z.1 = 0 → z.2 = 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : ℝ, |g| < δ → ∀ z ∈ rows, 0 ≤ z.1 + g*z.2 := by
  induction rows with
  | nil => exact ⟨1, zero_lt_one, by simp⟩
  | cons z zs ih =>
    obtain ⟨δ, hd, rest⟩ := ih (fun w hw => compatible w (List.mem_cons_of_mem _ hw))
    obtain ⟨hp, hz⟩ := compatible z List.mem_cons_self
    by_cases h : z.1 = 0
    · refine ⟨δ, hd, ?_⟩
      intro g hg w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · simp [h, hz h]
      · exact rest g hg w hw
    · have hpos := lt_of_le_of_ne hp (Ne.symm h)
      have hd' : 0 < |z.2| + 1 := by linarith [abs_nonneg z.2]
      refine ⟨min δ (z.1/(|z.2|+1)), lt_min hd (div_pos hpos hd'), ?_⟩
      intro g hg w hw
      rcases List.mem_cons.mp hw with he | hw
      · subst w
        have hmul := (lt_div_iff₀ hd').mp (lt_min_iff.mp hg).2
        have hneg := neg_le_abs (g*z.2)
        rw [abs_mul] at hneg
        linarith [abs_nonneg g]
      · exact rest g (lt_min_iff.mp hg).1 w hw

/-- The two-sided local inequality forces the signed response to vanish.
Choose a test inside the allowed interval, even when the response is tiny. -/
theorem slopeZero (I p δ : ℝ) (hp : 0 ≤ p) (hd : 0 < δ)
    (test : ∀ t : ℝ, |t| < δ → 0 ≤ 2*t*I + t^2*p) : I = 0 := by
  let d := p + |I|/δ + 1
  have ha := abs_nonneg I
  have hq := div_nonneg ha hd.le
  have hdp : p < d := by unfold d; linarith
  have hpos := lt_of_le_of_lt hp hdp
  have hs : |I|/δ < d := by unfold d; linarith
  have ht : |(-I)/d| < δ := by
    rw [abs_div, abs_neg, abs_of_pos hpos, div_lt_iff₀ hpos, mul_comm]
    exact (div_lt_iff₀ hd).mp hs
  have h := test _ ht
  field_simp at h
  by_contra hn
  have hsq := sq_pos_of_ne_zero hn
  have hneg : p - 2*d < 0 := by linarith
  nlinarith [mul_neg_of_pos_of_neg hsq hneg]

/-- Two distinct samples of an affine polynomial from phased readings. -/
theorem affinePair (v w x y a b : ℝ) (hxy : x ≠ y) (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : a*(v-x*w) + b*(v-y*w) = 0)
    (hd : a*(v-x*w) - b*(v-y*w) = 0) : v = 0 ∧ w = 0 := by
  have hx : v-x*w = 0 := (mul_eq_zero.mp (show a*(v-x*w) = 0 by linarith)).resolve_left ha
  have hy : v-y*w = 0 := (mul_eq_zero.mp (show b*(v-y*w) = 0 by linarith)).resolve_left hb
  have hw : w = 0 :=
    (mul_eq_zero.mp (show (x-y)*w = 0 by linarith)).resolve_left (sub_ne_zero.mpr hxy)
  subst w
  simp at hx
  exact ⟨hx, rfl⟩

/-- Six readings with U constant, applied to each real component. -/
theorem oblique (u v w x y a b c e f : ℝ) (hxy : x ≠ y)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hs : a*(v-x*w) + b*(v-y*w) = 0)
    (hd : a*(v-x*w) - b*(v-y*w) = 0)
    (hl : c*u + e*v + f*w = 0) : u = 0 ∧ v = 0 ∧ w = 0 := by
  obtain ⟨rfl, rfl⟩ := affinePair v w x y a b hxy ha hb hs hd
  simp only [mul_zero, add_zero] at hl
  exact ⟨(mul_eq_zero.mp hl).resolve_left hc, rfl, rfl⟩

/-- Eight signed responses. The negative-helicity terms proportional to
V have arbitrary known weights after taking phase combinations. -/
theorem obliqueEight (u v w t x y a b c d e f g h : ℝ) (hxy : x ≠ y)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (vs : a*(v-x*w) + b*(v-y*w) = 0) (vd : a*(v-x*w) - b*(v-y*w) = 0)
    (us : c*(u+x*t) + d*(u+y*t) + e*v + f*w = 0)
    (ud : c*(u+x*t) - d*(u+y*t) + g*v + h*w = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 ∧ t = 0 := by
  obtain ⟨rfl, rfl⟩ := affinePair v w x y a b hxy ha hb vs vd
  simp only [mul_zero, add_zero] at us ud
  obtain ⟨hu, ht⟩ := affinePair u (-t) x y c d hxy hc hd
    (by simpa using us) (by simpa using ud)
  exact ⟨hu, rfl, rfl, neg_eq_zero.mp ht⟩

def amp (l : ℝ) := 4*(l-2)*(l+2)*(2*l+1)*(2*l+3)
noncomputable def entropy (l R : ℝ) := l*(l-1)*R^4 / (4*(l+2)*(2*l+3))
def first (l : ℝ) := 2*l*(l-1)*(l-2)*(2*l+1)
noncomputable def tilt (l R : ℝ) := (l-3)*(2*l-1)/R^2

/-- Divide S and the two weighted Laplacian integrals by R^(2l-2).
Here e and b are the projections of beta-4a and b at the same angle,
and m is the magnetic fraction of the entropy. -/
theorem staticRatio (l R m e b : ℝ) (hl : 2 ≤ l) (hr : 0 < R) :
    (entropy l R * (1 + m/(l+1)) +
      (2*e*first l - b*(2*tilt l R*first l))/4) / entropy l R =
      1 + m/(l+1) + amp l*(e-tilt l R*b)/R^4 := by
  have hl0 : 0 < l := by linarith
  have hl1 : 0 < l-1 := by linarith
  unfold entropy first amp
  field_simp
  ring

/-- The square on the left is evaluated on the doubled-angle circle. -/
theorem disk (a b r : ℝ) (hr : 0 ≤ r) :
    (∀ u v : ℝ, u^2 + v^2 = 1 → 0 ≤ r + a*u + b*v) ↔
    a^2 + b^2 ≤ r^2 := by
  constructor
  · intro test
    by_contra! h
    let d := Real.sqrt (a^2 + b^2)
    have hpos : 0 < a^2 + b^2 := lt_of_le_of_lt (sq_nonneg r) h
    have hd : 0 < d := Real.sqrt_pos.2 hpos
    have he : d^2 = a^2 + b^2 := Real.sq_sqrt hpos.le
    have hc : (-a/d)^2 + (-b/d)^2 = 1 := by
      field_simp
      nlinarith
    have hm := test _ _ hc
    field_simp at hm
    have hrd : r < d := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right hrd hd]
  · intro h u v hu
    have identity : (a*u+b*v)^2+(a*v-b*u)^2 = a^2+b^2 := by
      calc
        _ = (a^2+b^2)*(u^2+v^2) := by ring
        _ = _ := by rw [hu, mul_one]
    nlinarith [sq_nonneg (a*v-b*u)]

/-- The octupole and degree four recover each real component of V0,V1. -/
theorem staticInversion (v w R : ℝ) (hr : 0 < R) :
    let f := fun l => 2*(v-tilt l R*w)
    f 3 / 2 = v ∧ R^2*(f 3-f 4)/14 = w := by
  dsimp [tilt]
  constructor <;> field_simp <;> ring

end GravitonDynamics
