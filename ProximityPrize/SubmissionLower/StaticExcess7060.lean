import ProximityPrize.SubmissionLower.Plucker25P
import ProximityPrize.SubmissionLower.GraphFee7044
import ProximityPrize.SubmissionLower.StaticSurface7000

/-!
# Static Excess Dichotomy for Order-2 Two-Pole Polynomials (`StaticExcess7060.lean`)

Let `P ∈ Source2 \ {0}` lie in `TriWeightedAmbient D w t u A₀ A₁ k W`, `physical2 word S`,
and `singleBlockPoleSpace Crt i Lpole 0` for `i ∈ poles` (`poles = {0}` or `{0, 1}`).

Define the exact additive valuation on `Source2 \ {0}` for any subset `A' ⊆ A_γ` of size `T`:
```
  excess(Q, A') = ∑_{j ∈ A'} physOrd2(nodeL j, word j, Q)
                + ∑_{i ∈ poles} ∑_{p ∈ (D.block i).factors} deg(p) * poleOrd2(Crt, i, p, Q)
                - degA(k, Q).
```
Because `physOrd2`, `poleOrd2`, and `degA` are exact additive valuations on the integral domain
`Source2`, we have:
1. `excess(Q₁ * Q₂, A') = excess(Q₁, A') + excess(Q₂, A')`.
2. `excess(Q, A') > 0` implies `evalAt2 Q z f = 0` identically in `L[X]`.
3. `excess(P, A') ≥ S * T - W` (the `|poles| * h * Lpole` pole term cancels EXACTLY!).
4. `excess(∂_{y₂} Q, A') ≥ excess(Q, A') - (T - k + 2 + |poles| * h)`, from the exact chain rules:
   - `atPhysical2 x r (∂_{y₂} Q) = ∂_{y₂}(atPhysical2 x r Q) + X² * ∂_{y₀}(atPhysical2 x r Q)`
   - `∂_{Y₂}(forward2Gen H lift Q) = H * forward2Gen H lift (∂_{y₂} Q)`.

Consequently, whenever `S * T - W > e_kill * (T - k + 2 + |poles| * h)`:
for every `z`-free irreducible factor `R` of `P` with `0 < deg_{y₂}(R) < p7000` and
multiplicity `e ≤ e_kill` (`P = R^e * H_rest`, `R ∤ H_rest`), every `γ ∈ Γ_stat ∩ Γ_R`
satisfies either `evalAt2 (∂_{y₂} R) = 0` or `evalAt2 H_stat = 0` — reducing `R` from a
2D static surface (`O(k² J₄(P_R))`) to a 1D curve (`≤ Cstat(k) * M₄(P_R, P₀, P₀)`).
Only factors with multiplicity `e ≥ e_kill + 1` pay `GraphSurface7044.total`, giving a
`(e_kill + 1)^3` factor reduction on `J₄` and `(e_kill + 1)^2` on `M₄(P, P, ray₃)`.
-/

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 24000

namespace Koala7060.StaticExcess

open Polynomial MvPolynomial Finset
open K1 (I K node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift MarkResidues nodeL residueAt seedPair otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 hasse2 grade2 jetOrder2
  coeffAt2 coeffAt2_zero coeffAt2_add atPhysical2 evalAt2 evalAt2_add evalAt2_mul evalAt2_C
  evalSeedAt cubic_remainder_dvd forward2Raw)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 jetPoint)
open Koala7000.Plucker (forward2Gen singleLift singleBlockPoleSpace singleBlockPoleSliceSpace
  mem_singleBlockPoleSpace_of_sliceSpace TriWeightedAmbient triWeightedEligible)
open Koala7000.Bezout3Cap (pointKer4 one_le_lengthAt4 DimLE4 sourceToPoly4 aeval_jetPoint_sourceToPoly4)
open Koala7014.Bezout4Cap
open Koala7014.CascadePair (eAxis coord5)
open Koala7000.StaticDiff
open Koala7000.StaticSurface
open scoped Polynomial BigOperators Classical

noncomputable section

private lemma sourceHasse2_zero_eq (i : Fin 2) (Q : Source2) :
    Koala6971.Order2.sourceHasse2 i 0 Q = Q := by
  apply MvPolynomial.ext; intro e
  apply Polynomial.ext; intro a
  apply MvPolynomial.ext; intro u
  change coeffAt2 (Koala6971.Order2.sourceHasse2 i 0 Q) e a u = coeffAt2 Q e a u
  rw [Koala6971.Order2.coeffAt2_sourceHasse2, Koala6971.Order2.seedCoeff_coeff_eq]
  simp [coeffAt2]

private lemma isUnit_mvPoly_eq_C {R σ : Type*} [CommRing R] [IsDomain R] {f : MvPolynomial σ R}
    (hf : IsUnit f) : ∃ c : R, IsUnit c ∧ f = MvPolynomial.C c := by
  have htd : f.totalDegree = 0 := by
    obtain ⟨g, rfl⟩ := hf
    have h1 : ((g : MvPolynomial σ R) * (g⁻¹ : (MvPolynomial σ R)ˣ)).totalDegree = 0 := by
      simp
    have hne : (g : MvPolynomial σ R) ≠ 0 := g.ne_zero
    have hgne : ((g⁻¹ : (MvPolynomial σ R)ˣ) : MvPolynomial σ R) ≠ 0 := (g⁻¹).ne_zero
    have := MvPolynomial.totalDegree_mul_of_isDomain hne hgne
    omega
  have hfc : f = MvPolynomial.C (f.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd
  refine ⟨f.coeff 0, ?_, hfc⟩
  have h1 := hf.map (MvPolynomial.constantCoeff (σ := σ) (R := R))
  rw [hfc, MvPolynomial.constantCoeff_C] at h1
  exact h1

private def sourceToPoly4Hom : Source2 →+* Poly4 :=
  (MvPolynomial.map (algebraMap (Polynomial L) BaseField)).comp Koala7000.Anchor25Q.toPoly4

private lemma sourceToPoly4_eq_hom (P : Source2) : sourceToPoly4 P = sourceToPoly4Hom P := rfl

private lemma mvPoly_sum_monomial_coeff {R σ : Type*} [CommSemiring R] (f : MvPolynomial σ R) :
    ∑ m ∈ f.support, MvPolynomial.monomial m (f.coeff m) = f := f.as_sum.symm

private lemma poly_sum_monomial_coeff {R : Type*} [CommSemiring R] (p : Polynomial R) :
    ∑ n ∈ p.support, Polynomial.monomial n (p.coeff n) = p := p.as_sum_support.symm

/-! ### 1. Exact `degA` Valuation on `Source2` -/

/-- Weighted ambient `X`-degree of a monomial `(e, a)` at scalar degree bound `k`:
`a + k * grade2 e - jetOrder2 e`. -/
def ambWt (k : ℕ) (e : Fin 3 →₀ ℕ) (a : ℕ) : ℕ :=
  a + k * grade2 e - jetOrder2 e

lemma ambWt_add {k : ℕ} (hk : 2 ≤ k) (e₁ e₂ : Fin 3 →₀ ℕ) (a₁ a₂ : ℕ) :
    ambWt k (e₁ + e₂) (a₁ + a₂) = ambWt k e₁ a₁ + ambWt k e₂ a₂ := by
  have hj₁ : jetOrder2 e₁ ≤ k * grade2 e₁ := by
    unfold jetOrder2 grade2; nlinarith
  have hj₂ : jetOrder2 e₂ ≤ k * grade2 e₂ := by
    unfold jetOrder2 grade2; nlinarith
  have hg : grade2 (e₁ + e₂) = grade2 e₁ + grade2 e₂ := by
    unfold grade2; simp only [Finsupp.add_apply]; omega
  have hj : jetOrder2 (e₁ + e₂) = jetOrder2 e₁ + jetOrder2 e₂ := by
    unfold jetOrder2; simp only [Finsupp.add_apply]; omega
  unfold ambWt; rw [hg, hj, Nat.mul_add]; omega

/-- Weighted ambient degree of `Q ∈ Source2` (`0` if `Q = 0`). -/
def degA (k : ℕ) (Q : Source2) : ℕ :=
  Q.support.sup fun e => (Q.coeff e).support.sup fun a => ambWt k e a

lemma ambWt_le_degA {k : ℕ} {Q : Source2} {e : Fin 3 →₀ ℕ} {a : ℕ} {u : Fin 2 →₀ ℕ}
    (h : coeffAt2 Q e a u ≠ 0) : ambWt k e a ≤ degA k Q := by
  have ha : a ∈ (Q.coeff e).support := by
    rw [Polynomial.mem_support_iff]; intro hz
    apply h; change ((Q.coeff e).coeff a).coeff u = 0; rw [hz]; simp
  have he : e ∈ Q.support := by
    rw [MvPolynomial.mem_support_iff]; intro hz
    rw [hz] at ha; simp at ha
  exact (Finset.le_sup (f := fun a' => ambWt k e a') ha).trans
    (Finset.le_sup (f := fun e' => (Q.coeff e').support.sup fun a' => ambWt k e' a') he)

lemma degA_le_iff {k : ℕ} {Q : Source2} {M : ℕ} :
    degA k Q ≤ M ↔ ∀ e a u, coeffAt2 Q e a u ≠ 0 → ambWt k e a ≤ M := by
  constructor
  · intro h e a u hnz; exact (ambWt_le_degA hnz).trans h
  · intro h
    unfold degA
    refine Finset.sup_le fun e he => Finset.sup_le fun a ha => ?_
    have hp : (Q.coeff e).coeff a ≠ 0 := Polynomial.mem_support_iff.mp ha
    obtain ⟨u, hu⟩ := MvPolynomial.support_nonempty.mpr hp
    exact h e a u (MvPolynomial.mem_support_iff.mp hu)

lemma degA_le_of_triWeighted {D w t u A₀ A₁ k W : ℕ} (hk : 2 ≤ k) {P : Source2}
    (hP : P ∈ TriWeightedAmbient D w t u A₀ A₁ k W) : degA k P ≤ W := by
  rw [degA_le_iff]
  intro e a s hnz
  have hel : triWeightedEligible D w t u A₀ A₁ k W e a s := by
    by_contra hnot; exact hnz (hP e a s hnot)
  have hw := hel.2.2
  have hj : jetOrder2 e ≤ k * grade2 e := by unfold jetOrder2 grade2; nlinarith
  unfold ambWt
  have hm : grade2 e * k = k * grade2 e := Nat.mul_comm _ _
  omega

/-- Generic weighted top homogeneous component helper on `Source2`. -/
private def wtPart (φ : (Fin 3 →₀ ℕ) → ℕ → ℕ) (d : ℕ) (Q : Source2) : Source2 :=
  ∑ e ∈ Q.support, MvPolynomial.monomial e
    (∑ a ∈ (Q.coeff e).support.filter (fun a => φ e a = d),
      Polynomial.monomial a ((Q.coeff e).coeff a))

private lemma coeffAt2_wtPart (φ : (Fin 3 →₀ ℕ) → ℕ → ℕ) (d : ℕ) (Q : Source2)
    (e : Fin 3 →₀ ℕ) (a : ℕ) (u : Fin 2 →₀ ℕ) :
    coeffAt2 (wtPart φ d Q) e a u = if φ e a = d then coeffAt2 Q e a u else 0 := by
  unfold wtPart coeffAt2
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases he : e ∈ Q.support
  · rw [Finset.sum_eq_single e]
    · simp only [↓reduceIte, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases ha : a ∈ (Q.coeff e).support
      · by_cases hd : φ e a = d
        · rw [Finset.sum_eq_single a]
          · simp [hd]
          · intro a' _ hne; exact Finsupp.single_eq_of_ne hne.symm
          · intro hn; exact (hn (Finset.mem_filter.mpr ⟨ha, hd⟩)).elim
        · rw [ite_eq_right hd, Finset.sum_eq_zero]
          · simp
          · intro a' ha'
            have hne : a' ≠ a := fun h => hd (h ▸ (Finset.mem_filter.mp ha').2)
            exact Finsupp.single_eq_of_ne hne.symm
      · have hz : (Q.coeff e).coeff a = 0 := Polynomial.notMem_support_iff.mp ha
        rw [Finset.sum_eq_zero]
        · simp [hz]
        · intro a' ha'
          have hne : a' ≠ a := fun h => ha (h ▸ (Finset.mem_filter.mp ha').1)
          exact Finsupp.single_eq_of_ne hne.symm
    · intro e' _ hne; exact by simp [hne]
    · intro hn; exact (hn he).elim
  · rw [Finset.sum_eq_zero]
    · have hz : Q.coeff e = 0 := MvPolynomial.notMem_support_iff.mp he
      simp [hz]
    · intro e' he'
      have hne : e' ≠ e := fun h => he (h ▸ he')
      exact by simp [hne]

private lemma wtPart_mul (φ : (Fin 3 →₀ ℕ) → ℕ → ℕ)
    (hadd : ∀ e₁ e₂ a₁ a₂, φ (e₁ + e₂) (a₁ + a₂) = φ e₁ a₁ + φ e₂ a₂)
    (d₁ d₂ : ℕ) (P Q : Source2)
    (hP : ∀ e a u, coeffAt2 P e a u ≠ 0 → φ e a ≤ d₁)
    (hQ : ∀ e a u, coeffAt2 Q e a u ≠ 0 → φ e a ≤ d₂) :
    wtPart φ (d₁ + d₂) (P * Q) = wtPart φ d₁ P * wtPart φ d₂ Q := by
  have coeff_mul_eq (A B : Source2) (e : Fin 3 →₀ ℕ) (a : ℕ) :
      ((A * B).coeff e).coeff a =
        ∑ p ∈ (Finset.antidiagonal e), ∑ q ∈ Finset.antidiagonal a,
          (A.coeff p.1).coeff q.1 * (B.coeff p.2).coeff q.2 := by
    rw [MvPolynomial.coeff_mul, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Polynomial.coeff_mul]
  apply MvPolynomial.ext; intro e
  apply Polynomial.ext; intro a
  apply MvPolynomial.ext; intro u
  change coeffAt2 (wtPart φ (d₁ + d₂) (P * Q)) e a u =
    coeffAt2 (wtPart φ d₁ P * wtPart φ d₂ Q) e a u
  rw [coeffAt2_wtPart]
  have hmul_lhs : ((P * Q).coeff e).coeff a =
      ∑ p ∈ Finset.antidiagonal e, ∑ q ∈ Finset.antidiagonal a,
        (P.coeff p.1).coeff q.1 * (Q.coeff p.2).coeff q.2 := coeff_mul_eq P Q e a
  have hmul_rhs : ((wtPart φ d₁ P * wtPart φ d₂ Q).coeff e).coeff a =
      ∑ p ∈ Finset.antidiagonal e, ∑ q ∈ Finset.antidiagonal a,
        ((wtPart φ d₁ P).coeff p.1).coeff q.1 * ((wtPart φ d₂ Q).coeff p.2).coeff q.2 :=
    coeff_mul_eq (wtPart φ d₁ P) (wtPart φ d₂ Q) e a
  by_cases hφ : φ e a = d₁ + d₂
  · simp only [hφ, ↓reduceIte]
    change (((P * Q).coeff e).coeff a).coeff u =
      (((wtPart φ d₁ P * wtPart φ d₂ Q).coeff e).coeff a).coeff u
    rw [hmul_lhs, hmul_rhs]
    refine congrArg (fun r : SeedPoly => r.coeff u) ?_
    refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
    have he_eq : p.1 + p.2 = e := Finset.mem_antidiagonal.mp hp
    have ha_eq : q.1 + q.2 = a := Finset.mem_antidiagonal.mp hq
    have hsum : φ p.1 q.1 + φ p.2 q.2 = d₁ + d₂ := by
      rw [← hadd, he_eq, ha_eq, hφ]
    have hwt1 : ((wtPart φ d₁ P).coeff p.1).coeff q.1 =
        if φ p.1 q.1 = d₁ then (P.coeff p.1).coeff q.1 else 0 := by
      apply MvPolynomial.ext; intro v
      have hc := coeffAt2_wtPart φ d₁ P p.1 q.1 v
      by_cases h1 : φ p.1 q.1 = d₁ <;> simpa [coeffAt2, h1] using hc
    have hwt2 : ((wtPart φ d₂ Q).coeff p.2).coeff q.2 =
        if φ p.2 q.2 = d₂ then (Q.coeff p.2).coeff q.2 else 0 := by
      apply MvPolynomial.ext; intro v
      have hc := coeffAt2_wtPart φ d₂ Q p.2 q.2 v
      by_cases h2 : φ p.2 q.2 = d₂ <;> simpa [coeffAt2, h2] using hc
    rw [hwt1, hwt2]
    by_cases hp0 : (P.coeff p.1).coeff q.1 = 0
    · simp [hp0]
    · by_cases hq0 : (Q.coeff p.2).coeff q.2 = 0
      · simp [hq0]
      · obtain ⟨u₁, hu₁⟩ := MvPolynomial.support_nonempty.mpr hp0
        obtain ⟨u₂, hu₂⟩ := MvPolynomial.support_nonempty.mpr hq0
        have h1 : φ p.1 q.1 ≤ d₁ := hP p.1 q.1 u₁ (MvPolynomial.mem_support_iff.mp hu₁)
        have h2 : φ p.2 q.2 ≤ d₂ := hQ p.2 q.2 u₂ (MvPolynomial.mem_support_iff.mp hu₂)
        have he1 : φ p.1 q.1 = d₁ := by omega
        have he2 : φ p.2 q.2 = d₂ := by omega
        simp [he1, he2]
  · simp only [hφ, ↓reduceIte]
    change (0 : L) = (((wtPart φ d₁ P * wtPart φ d₂ Q).coeff e).coeff a).coeff u
    rw [hmul_rhs]
    symm
    have hz : ∑ p ∈ Finset.antidiagonal e, ∑ q ∈ Finset.antidiagonal a,
        ((wtPart φ d₁ P).coeff p.1).coeff q.1 * ((wtPart φ d₂ Q).coeff p.2).coeff q.2 = 0 := by
      refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => ?_
      have he_eq : p.1 + p.2 = e := Finset.mem_antidiagonal.mp hp
      have ha_eq : q.1 + q.2 = a := Finset.mem_antidiagonal.mp hq
      have hwt1 : ((wtPart φ d₁ P).coeff p.1).coeff q.1 =
          if φ p.1 q.1 = d₁ then (P.coeff p.1).coeff q.1 else 0 := by
        apply MvPolynomial.ext; intro v
        have hc := coeffAt2_wtPart φ d₁ P p.1 q.1 v
        by_cases h1 : φ p.1 q.1 = d₁ <;> simpa [coeffAt2, h1] using hc
      have hwt2 : ((wtPart φ d₂ Q).coeff p.2).coeff q.2 =
          if φ p.2 q.2 = d₂ then (Q.coeff p.2).coeff q.2 else 0 := by
        apply MvPolynomial.ext; intro v
        have hc := coeffAt2_wtPart φ d₂ Q p.2 q.2 v
        by_cases h2 : φ p.2 q.2 = d₂ <;> simpa [coeffAt2, h2] using hc
      rw [hwt1, hwt2]
      split_ifs with h1 h2
      · exfalso; apply hφ; rw [← he_eq, ← ha_eq, hadd, h1, h2]
      · simp
      · simp
      · simp
    rw [hz]; simp

private lemma wtPart_ne_zero_of_eq {φ : (Fin 3 →₀ ℕ) → ℕ → ℕ} {d : ℕ} {Q : Source2}
    (h : ∃ e a u, coeffAt2 Q e a u ≠ 0 ∧ φ e a = d) : wtPart φ d Q ≠ 0 := by
  obtain ⟨e, a, u, hnz, hd⟩ := h
  intro hz
  have := congrArg (fun R => coeffAt2 R e a u) hz
  rw [coeffAt2_wtPart, if_pos hd, coeffAt2_zero] at this
  exact hnz this

/-- Exact additivity of `degA` on nonzero polynomials in `Source2`. -/
theorem degA_mul {k : ℕ} (hk : 2 ≤ k) {P Q : Source2} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    degA k (P * Q) = degA k P + degA k Q := by
  have hle : degA k (P * Q) ≤ degA k P + degA k Q := by
    rw [degA_le_iff]
    intro e a u hnz
    have hcoeff : ((P * Q).coeff e).coeff a ≠ 0 := by
      intro hz
      apply hnz
      change (((P * Q).coeff e).coeff a).coeff u = 0
      rw [hz]; simp
    rw [MvPolynomial.coeff_mul, Polynomial.finsetSum_coeff] at hcoeff
    obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
    rw [Polynomial.coeff_mul] at hpne
    obtain ⟨q, hq, hqne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpne
    have h1ne : (P.coeff p.1).coeff q.1 ≠ 0 := left_ne_zero_of_mul hqne
    have h2ne : (Q.coeff p.2).coeff q.2 ≠ 0 := right_ne_zero_of_mul hqne
    obtain ⟨u₁, hu₁⟩ := MvPolynomial.support_nonempty.mpr h1ne
    obtain ⟨u₂, hu₂⟩ := MvPolynomial.support_nonempty.mpr h2ne
    have he_eq : p.1 + p.2 = e := Finset.mem_antidiagonal.mp hp
    have ha_eq : q.1 + q.2 = a := Finset.mem_antidiagonal.mp hq
    rw [← he_eq, ← ha_eq, ambWt_add hk]
    exact Nat.add_le_add (ambWt_le_degA (MvPolynomial.mem_support_iff.mp hu₁))
      (ambWt_le_degA (MvPolynomial.mem_support_iff.mp hu₂))
  have hex_max (R : Source2) (hR : R ≠ 0) : ∃ e a u, coeffAt2 R e a u ≠ 0 ∧ ambWt k e a = degA k R := by
    have hne : R.support.Nonempty := MvPolynomial.support_nonempty.mpr hR
    obtain ⟨e, he, hmax_e⟩ := Finset.exists_mem_eq_sup' hne
      (fun e => (R.coeff e).support.sup fun a => ambWt k e a)
    have ha_ne : (R.coeff e).support.Nonempty :=
      Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp he)
    obtain ⟨a, ha, hmax_a⟩ := Finset.exists_mem_eq_sup' ha_ne (fun a => ambWt k e a)
    obtain ⟨u, hu⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp ha)
    refine ⟨e, a, u, MvPolynomial.mem_support_iff.mp hu, ?_⟩
    rw [degA, ← Finset.sup'_eq_sup hne, hmax_e, ← Finset.sup'_eq_sup ha_ne, hmax_a]
  have hwt_prod := wtPart_mul (ambWt k) (ambWt_add hk) (degA k P) (degA k Q) P Q
    (fun _ _ _ h => ambWt_le_degA h) (fun _ _ _ h => ambWt_le_degA h)
  have hne1 : wtPart (ambWt k) (degA k P) P ≠ 0 := wtPart_ne_zero_of_eq (hex_max P hP)
  have hne2 : wtPart (ambWt k) (degA k Q) Q ≠ 0 := wtPart_ne_zero_of_eq (hex_max Q hQ)
  have hmul_ne : wtPart (ambWt k) (degA k P + degA k Q) (P * Q) ≠ 0 := by
    rw [hwt_prod]; exact mul_ne_zero hne1 hne2
  obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hmul_ne
  obtain ⟨a, ha⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp he)
  obtain ⟨u, hu⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp ha)
  have hnz : coeffAt2 (wtPart (ambWt k) (degA k P + degA k Q) (P * Q)) e a u ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hu
  rw [coeffAt2_wtPart] at hnz
  split_ifs at hnz with heq
  · exact le_antisymm hle (heq ▸ ambWt_le_degA hnz)
  · exact (hnz rfl).elim

/-- Correct subtraction form (holds even when `∂_{y₂} Q = 0` or `degA Q < k - 2`). -/
lemma degA_pderiv2_le_sub {k : ℕ} (hk : 2 ≤ k) (Q : Source2) :
    degA k (MvPolynomial.pderiv 2 Q) ≤ degA k Q - (k - 2) := by
  rw [degA_le_iff]
  intro e a u hnz
  have hnz' : coeffAt2 Q (e + Finsupp.single 2 1) a u ≠ 0 := by
    intro h0
    apply hnz
    change (((MvPolynomial.pderiv 2 Q).coeff e).coeff a).coeff u = 0
    rw [MvPolynomial.coeff_pderiv,
      show ((e 2 : Polynomial SeedPoly) + 1) = Polynomial.C (((e 2 + 1 : ℕ) : SeedPoly)) by
        simp [map_add, map_natCast],
      Polynomial.coeff_mul_C]
    have h0' : ((Q.coeff (e + Finsupp.single 2 1)).coeff a).coeff u = 0 := h0
    rw [show (((e 2 + 1 : ℕ) : SeedPoly)) = MvPolynomial.C (((e 2 + 1 : ℕ) : L)) by
        simp [map_add, map_natCast],
      mul_comm, MvPolynomial.coeff_C_mul]
    exact mul_eq_zero_of_right _ h0'
  have hle := ambWt_le_degA (k := k) hnz'
  have hstep : ambWt k (e + Finsupp.single 2 1) a = ambWt k e a + (k - 2) := by
    have := ambWt_add hk e (Finsupp.single 2 1) a 0
    have hs : ambWt k (Finsupp.single 2 1) 0 = k - 2 := by
      unfold ambWt grade2 jetOrder2; simp
    simpa [hs] using this
  omega

/-- `evalAt2 Q z S` has `natDegree ≤ degA k Q` whenever `S.natDegree ≤ k`. -/
lemma evalAt2_natDegree_le_degA {k : ℕ} (hk : 2 ≤ k) (Q : Source2) (z : K) {S : Polynomial K}
    (hS : S.natDegree ≤ k) : (evalAt2 Q z S).natDegree ≤ degA k Q := by
  unfold evalAt2
  let base : Polynomial SeedPoly →+* Polynomial L := Polynomial.mapRingHom (evalSeedAt z)
  let sL := liftPoly S
  have hs0 : sL.natDegree ≤ k := by
    dsimp only [sL, liftPoly]
    exact Polynomial.natDegree_map_le.trans hS
  have hs1 : sL.derivative.natDegree ≤ k - 1 :=
    (Polynomial.natDegree_derivative_le sL).trans (Nat.sub_le_sub_right hs0 1)
  have hs2 : (hasse2 sL).natDegree ≤ k - 2 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
    rw [hasse2, Polynomial.hasseDeriv_coeff]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  change (MvPolynomial.eval₂ base ![sL, sL.derivative, hasse2 sL] Q).natDegree ≤ degA k Q
  rw [MvPolynomial.eval₂_eq']
  refine (Polynomial.natDegree_sum_le Q.support _).trans (Finset.sup_le fun e he => ?_)
  have hprod_le : (∏ i : Fin 3, ![sL, sL.derivative, hasse2 sL] i ^ e i).natDegree ≤
      k * grade2 e - jetOrder2 e := by
    rw [Fin.prod_univ_three]
    calc (sL ^ e 0 * sL.derivative ^ e 1 * hasse2 sL ^ e 2).natDegree
        ≤ (sL ^ e 0 * sL.derivative ^ e 1).natDegree + (hasse2 sL ^ e 2).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ (sL ^ e 0).natDegree + (sL.derivative ^ e 1).natDegree + (hasse2 sL ^ e 2).natDegree :=
          Nat.add_le_add_right Polynomial.natDegree_mul_le _
      _ ≤ e 0 * sL.natDegree + e 1 * sL.derivative.natDegree + e 2 * (hasse2 sL).natDegree :=
          Nat.add_le_add (Nat.add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le)
            Polynomial.natDegree_pow_le
      _ ≤ e 0 * k + e 1 * (k - 1) + e 2 * (k - 2) :=
          Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hs0) (Nat.mul_le_mul_left _ hs1))
            (Nat.mul_le_mul_left _ hs2)
      _ = k * grade2 e - jetOrder2 e := by
          unfold grade2 jetOrder2
          have h1 : e 1 ≤ k * e 1 := by nlinarith
          have h2 : 2 * e 2 ≤ k * e 2 := by nlinarith
          have hm0 : e 0 * k = k * e 0 := Nat.mul_comm _ _
          have hm1 : e 1 * (k - 1) = k * e 1 - e 1 := by rw [Nat.mul_sub_left_distrib, mul_one, mul_comm]
          have hm2 : e 2 * (k - 2) = k * e 2 - 2 * e 2 := by rw [Nat.mul_sub_left_distrib, mul_comm, mul_comm (e 2) 2]
          rw [hm0, hm1, hm2, Nat.mul_add, Nat.mul_add]
          omega
  have hbase_le : (base (Q.coeff e)).natDegree ≤ (Q.coeff e).natDegree :=
    Polynomial.natDegree_map_le
  have hce_ne : Q.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
  refine Polynomial.natDegree_mul_le.trans ?_
  calc (base (Q.coeff e)).natDegree + (∏ i : Fin 3, ![sL, sL.derivative, hasse2 sL] i ^ e i).natDegree
      ≤ (Q.coeff e).natDegree + (k * grade2 e - jetOrder2 e) := Nat.add_le_add hbase_le hprod_le
    _ = ambWt k e (Q.coeff e).natDegree := by
        unfold ambWt
        have : jetOrder2 e ≤ k * grade2 e := by unfold jetOrder2 grade2; nlinarith
        omega
    _ ≤ degA k Q := by
        have hm : (Q.coeff e).natDegree ∈ (Q.coeff e).support :=
          Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hce_ne)
        obtain ⟨u, hu⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hm)
        exact ambWt_le_degA (MvPolynomial.mem_support_iff.mp hu)

/-! ### 2. Exact `physOrd2` Valuation on `Source2` -/

/-- Physical contact weight `a + 3 * e 0` of a monomial `(e, a)`. -/
def physWt (e : Fin 3 →₀ ℕ) (a : ℕ) : ℕ := a + 3 * e 0

lemma physWt_add (e₁ e₂ : Fin 3 →₀ ℕ) (a₁ a₂ : ℕ) :
    physWt (e₁ + e₂) (a₁ + a₂) = physWt e₁ a₁ + physWt e₂ a₂ := by
  unfold physWt; simp only [Finsupp.add_apply]; omega

/-- Lowest weighted component helper for `min`-valuations on `Source2`. -/
private lemma wtPart_mul_min (φ : (Fin 3 →₀ ℕ) → ℕ → ℕ)
    (hadd : ∀ e₁ e₂ a₁ a₂, φ (e₁ + e₂) (a₁ + a₂) = φ e₁ a₁ + φ e₂ a₂)
    (d₁ d₂ : ℕ) (P Q : Source2)
    (hP : ∀ e a u, coeffAt2 P e a u ≠ 0 → d₁ ≤ φ e a)
    (hQ : ∀ e a u, coeffAt2 Q e a u ≠ 0 → d₂ ≤ φ e a) :
    wtPart φ (d₁ + d₂) (P * Q) = wtPart φ d₁ P * wtPart φ d₂ Q := by
  have coeff_mul_eq (A B : Source2) (e : Fin 3 →₀ ℕ) (a : ℕ) :
      ((A * B).coeff e).coeff a =
        ∑ p ∈ Finset.antidiagonal e, ∑ q ∈ Finset.antidiagonal a,
          (A.coeff p.1).coeff q.1 * (B.coeff p.2).coeff q.2 := by
    rw [MvPolynomial.coeff_mul, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun p _ => Polynomial.coeff_mul ..
  apply MvPolynomial.ext; intro e
  apply Polynomial.ext; intro a
  apply MvPolynomial.ext; intro u
  change coeffAt2 (wtPart φ (d₁ + d₂) (P * Q)) e a u =
    coeffAt2 (wtPart φ d₁ P * wtPart φ d₂ Q) e a u
  rw [coeffAt2_wtPart]
  have hmul_lhs : ((P * Q).coeff e).coeff a =
      ∑ p ∈ Finset.antidiagonal e, ∑ q ∈ Finset.antidiagonal a,
        (P.coeff p.1).coeff q.1 * (Q.coeff p.2).coeff q.2 := coeff_mul_eq P Q e a
  have hmul_rhs : ((wtPart φ d₁ P * wtPart φ d₂ Q).coeff e).coeff a =
      ∑ p ∈ Finset.antidiagonal e, ∑ q ∈ Finset.antidiagonal a,
        ((wtPart φ d₁ P).coeff p.1).coeff q.1 * ((wtPart φ d₂ Q).coeff p.2).coeff q.2 :=
    coeff_mul_eq (wtPart φ d₁ P) (wtPart φ d₂ Q) e a
  by_cases hφ : φ e a = d₁ + d₂
  · simp only [hφ, ↓reduceIte]
    change (((P * Q).coeff e).coeff a).coeff u =
      (((wtPart φ d₁ P * wtPart φ d₂ Q).coeff e).coeff a).coeff u
    rw [hmul_lhs, hmul_rhs]
    refine congrArg (fun r : SeedPoly => r.coeff u) ?_
    refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
    have he_eq : p.1 + p.2 = e := Finset.mem_antidiagonal.mp hp
    have ha_eq : q.1 + q.2 = a := Finset.mem_antidiagonal.mp hq
    have hsum : φ p.1 q.1 + φ p.2 q.2 = d₁ + d₂ := by rw [← hadd, he_eq, ha_eq, hφ]
    have hwt1 : ((wtPart φ d₁ P).coeff p.1).coeff q.1 =
        if φ p.1 q.1 = d₁ then (P.coeff p.1).coeff q.1 else 0 := by
      apply MvPolynomial.ext; intro v
      have hc := coeffAt2_wtPart φ d₁ P p.1 q.1 v
      by_cases h1 : φ p.1 q.1 = d₁ <;> simpa [coeffAt2, h1] using hc
    have hwt2 : ((wtPart φ d₂ Q).coeff p.2).coeff q.2 =
        if φ p.2 q.2 = d₂ then (Q.coeff p.2).coeff q.2 else 0 := by
      apply MvPolynomial.ext; intro v
      have hc := coeffAt2_wtPart φ d₂ Q p.2 q.2 v
      by_cases h2 : φ p.2 q.2 = d₂ <;> simpa [coeffAt2, h2] using hc
    rw [hwt1, hwt2]
    by_cases hp0 : (P.coeff p.1).coeff q.1 = 0
    · simp [hp0]
    · by_cases hq0 : (Q.coeff p.2).coeff q.2 = 0
      · simp [hq0]
      · obtain ⟨u₁, hu₁⟩ := MvPolynomial.support_nonempty.mpr hp0
        obtain ⟨u₂, hu₂⟩ := MvPolynomial.support_nonempty.mpr hq0
        have h1 : d₁ ≤ φ p.1 q.1 := hP p.1 q.1 u₁ (MvPolynomial.mem_support_iff.mp hu₁)
        have h2 : d₂ ≤ φ p.2 q.2 := hQ p.2 q.2 u₂ (MvPolynomial.mem_support_iff.mp hu₂)
        have he1 : φ p.1 q.1 = d₁ := by omega
        have he2 : φ p.2 q.2 = d₂ := by omega
        simp [he1, he2]
  · simp only [hφ, ↓reduceIte]
    change (0 : L) = (((wtPart φ d₁ P * wtPart φ d₂ Q).coeff e).coeff a).coeff u
    rw [hmul_rhs]; symm
    have hz : ∑ p ∈ Finset.antidiagonal e, ∑ q ∈ Finset.antidiagonal a,
        ((wtPart φ d₁ P).coeff p.1).coeff q.1 * ((wtPart φ d₂ Q).coeff p.2).coeff q.2 = 0 := by
      refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => ?_
      have he_eq : p.1 + p.2 = e := Finset.mem_antidiagonal.mp hp
      have ha_eq : q.1 + q.2 = a := Finset.mem_antidiagonal.mp hq
      have hwt1 : ((wtPart φ d₁ P).coeff p.1).coeff q.1 =
          if φ p.1 q.1 = d₁ then (P.coeff p.1).coeff q.1 else 0 := by
        apply MvPolynomial.ext; intro v
        have hc := coeffAt2_wtPart φ d₁ P p.1 q.1 v
        by_cases h1 : φ p.1 q.1 = d₁ <;> simpa [coeffAt2, h1] using hc
      have hwt2 : ((wtPart φ d₂ Q).coeff p.2).coeff q.2 =
          if φ p.2 q.2 = d₂ then (Q.coeff p.2).coeff q.2 else 0 := by
        apply MvPolynomial.ext; intro v
        have hc := coeffAt2_wtPart φ d₂ Q p.2 q.2 v
        by_cases h2 : φ p.2 q.2 = d₂ <;> simpa [coeffAt2, h2] using hc
      rw [hwt1, hwt2]
      split_ifs with h1 h2
      · exfalso; apply hφ; rw [← he_eq, ← ha_eq, hadd, h1, h2]
      · simp
      · simp
      · simp
    rw [hz]; simp

/-- Physical weight order `min {a + 3 e₀ : coeffAt2 (atPhysical2 x r Q) e a u ≠ 0}` (`0` if `Q = 0`). -/
def physOrd2 (x r : L) (Q : Source2) : ℕ :=
  let T := atPhysical2 x r Q
  if h : ∃ m : ℕ, ∃ e a u, coeffAt2 T e a u ≠ 0 ∧ physWt e a = m then Nat.find h else 0

lemma physOrd2_le_of_coeff_ne {x r : L} {Q : Source2} {e : Fin 3 →₀ ℕ} {a : ℕ} {u : Fin 2 →₀ ℕ}
    (h : coeffAt2 (atPhysical2 x r Q) e a u ≠ 0) : physOrd2 x r Q ≤ physWt e a := by
  have hex : ∃ m : ℕ, ∃ e' a' u', coeffAt2 (atPhysical2 x r Q) e' a' u' ≠ 0 ∧ physWt e' a' = m :=
    ⟨physWt e a, e, a, u, h, rfl⟩
  unfold physOrd2; rw [dif_pos hex]
  exact Nat.find_min' hex ⟨e, a, u, h, rfl⟩

lemma coeff_eq_zero_of_lt_physOrd2 {x r : L} {Q : Source2} {e : Fin 3 →₀ ℕ} {a : ℕ} {u : Fin 2 →₀ ℕ}
    (hlt : physWt e a < physOrd2 x r Q) : coeffAt2 (atPhysical2 x r Q) e a u = 0 := by
  by_contra hnz
  exact (not_le_of_gt hlt) (physOrd2_le_of_coeff_ne hnz)

lemma atPhysical2_ne_zero {x r : L} {Q : Source2} (hQ : Q ≠ 0) : atPhysical2 x r Q ≠ 0 := by
  let xm : Polynomial SeedPoly := Polynomial.X - Polynomial.C (MvPolynomial.C x)
  let baseInv : Polynomial SeedPoly →+* Polynomial SeedPoly :=
    Polynomial.eval₂RingHom Polynomial.C xm
  let evInv : Source2 →+* Source2 :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      ![-MvPolynomial.C (Polynomial.C (MvPolynomial.C r)) + MvPolynomial.X 0 -
          MvPolynomial.C xm * MvPolynomial.X 1 +
          MvPolynomial.C (xm ^ 2) * MvPolynomial.X 2,
        MvPolynomial.X 1,
        MvPolynomial.X 2]
  let inv : Source2 →+* Source2 := evInv.comp (MvPolynomial.map baseInv)
  have hbase : ∀ p : Polynomial SeedPoly,
      baseInv ((Polynomial.eval₂AlgHom (IsScalarTower.toAlgHom L SeedPoly (Polynomial SeedPoly))
        (Polynomial.X (R := SeedPoly) + Polynomial.C (MvPolynomial.C x))
        (fun _ => Commute.all _ _)) p) = p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
      have hC1 : (Polynomial.eval₂AlgHom (IsScalarTower.toAlgHom L SeedPoly (Polynomial SeedPoly))
          (Polynomial.X (R := SeedPoly) + Polynomial.C (MvPolynomial.C x))
          (fun _ => Commute.all _ _)) (Polynomial.C c) = Polynomial.C c := by simp
      have hC2 : ∀ s : SeedPoly, baseInv (Polynomial.C s) = Polynomial.C s := fun _ =>
        Polynomial.eval₂_C Polynomial.C xm
      have hX : baseInv ((Polynomial.eval₂AlgHom (IsScalarTower.toAlgHom L SeedPoly (Polynomial SeedPoly))
          (Polynomial.X (R := SeedPoly) + Polynomial.C (MvPolynomial.C x))
          (fun _ => Commute.all _ _)) Polynomial.X) = Polynomial.X := by
        have h1 : (Polynomial.eval₂AlgHom (IsScalarTower.toAlgHom L SeedPoly (Polynomial SeedPoly))
            (Polynomial.X (R := SeedPoly) + Polynomial.C (MvPolynomial.C x))
            (fun _ => Commute.all _ _)) Polynomial.X =
            Polynomial.X + Polynomial.C (MvPolynomial.C x) := by simp
        rw [h1, map_add, hC2]
        have hbx : baseInv Polynomial.X = xm := by
          change Polynomial.eval₂ Polynomial.C xm Polynomial.X = xm; exact Polynomial.eval₂_X _ _
        rw [hbx]; dsimp only [xm]; ring
      rw [hC1, hC2, hX]
  have hinv_comp : inv.comp (atPhysical2 x r).toRingHom = RingHom.id Source2 := by
    apply MvPolynomial.ringHom_ext
    · intro p
      change evInv (MvPolynomial.map baseInv (atPhysical2 x r (MvPolynomial.C p))) = MvPolynomial.C p
      have hc : atPhysical2 x r (MvPolynomial.C p) =
          MvPolynomial.C ((Polynomial.eval₂AlgHom (IsScalarTower.toAlgHom L SeedPoly (Polynomial SeedPoly))
            (Polynomial.X (R := SeedPoly) + Polynomial.C (MvPolynomial.C x))
            (fun _ => Commute.all _ _)) p) := by
        simp [atPhysical2]
      rw [hc, MvPolynomial.map_C, hbase p]
      change MvPolynomial.eval₂Hom MvPolynomial.C _ (MvPolynomial.C p) = MvPolynomial.C p
      exact MvPolynomial.eval₂Hom_C _ _ p
    · intro i
      have hbx : baseInv Polynomial.X = xm := by
        change Polynomial.eval₂ Polynomial.C xm Polynomial.X = xm; exact Polynomial.eval₂_X _ _
      have hbC : ∀ s : SeedPoly, baseInv (Polynomial.C s) = Polynomial.C s := fun _ =>
        Polynomial.eval₂_C Polynomial.C xm
      have hevC : ∀ p : Polynomial SeedPoly, evInv (MvPolynomial.C p) = MvPolynomial.C p := fun p =>
        MvPolynomial.eval₂Hom_C _ _ p
      fin_cases i
      · change evInv (MvPolynomial.map baseInv (atPhysical2 x r (MvPolynomial.X 0))) = MvPolynomial.X 0
        have h1 : atPhysical2 x r (MvPolynomial.X 0) =
            MvPolynomial.C (Polynomial.C (MvPolynomial.C r)) + MvPolynomial.X 0 +
              MvPolynomial.C (Polynomial.X (R := SeedPoly)) * MvPolynomial.X 1 -
              MvPolynomial.C ((Polynomial.X (R := SeedPoly)) ^ 2) * MvPolynomial.X 2 := by
          simp [atPhysical2]
        rw [h1, map_sub, map_add, map_add, map_mul, map_mul,
          MvPolynomial.map_C, MvPolynomial.map_X, MvPolynomial.map_C, MvPolynomial.map_X,
          MvPolynomial.map_C, MvPolynomial.map_X, hbC, map_pow, hbx]
        rw [map_sub, map_add, map_add, map_mul, map_mul, hevC, hevC, hevC,
          MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        ring
      · change evInv (MvPolynomial.map baseInv (atPhysical2 x r (MvPolynomial.X 1))) = MvPolynomial.X 1
        have h1 : atPhysical2 x r (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [atPhysical2]
        rw [h1, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']; rfl
      · change evInv (MvPolynomial.map baseInv (atPhysical2 x r (MvPolynomial.X 2))) = MvPolynomial.X 2
        have h1 : atPhysical2 x r (MvPolynomial.X 2) = MvPolynomial.X 2 := by simp [atPhysical2]
        rw [h1, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']; rfl
  intro hz
  have := RingHom.congr_fun hinv_comp Q
  rw [RingHom.comp_apply, RingHom.id_apply] at this
  change inv (atPhysical2 x r Q) = Q at this
  rw [hz, map_zero] at this
  exact hQ this.symm

lemma physOrd2_ge_of_forall {x r : L} {Q : Source2} {m : ℕ} (hQ : Q ≠ 0)
    (h : ∀ e a u, physWt e a < m → coeffAt2 (atPhysical2 x r Q) e a u = 0) :
    m ≤ physOrd2 x r Q := by
  have hT_ne := atPhysical2_ne_zero (x := x) (r := r) hQ
  obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hT_ne
  obtain ⟨a, ha⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp he)
  obtain ⟨u, hu⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp ha)
  have hex : ∃ n : ℕ, ∃ e' a' u', coeffAt2 (atPhysical2 x r Q) e' a' u' ≠ 0 ∧ physWt e' a' = n :=
    ⟨physWt e a, e, a, u, MvPolynomial.mem_support_iff.mp hu, rfl⟩
  unfold physOrd2; rw [dif_pos hex]
  obtain ⟨e', a', u', hnz', heq'⟩ := Nat.find_spec hex
  by_contra hlt; push Not at hlt
  exact hnz' (h e' a' u' (heq'.symm ▸ hlt))

theorem physOrd2_mul (x r : L) {P Q : Source2} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    physOrd2 x r (P * Q) = physOrd2 x r P + physOrd2 x r Q := by
  have hex_min (R : Source2) (hR : R ≠ 0) :
      ∃ e a u, coeffAt2 (atPhysical2 x r R) e a u ≠ 0 ∧ physWt e a = physOrd2 x r R := by
    have hT_ne := atPhysical2_ne_zero (x := x) (r := r) hR
    obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hT_ne
    obtain ⟨a, ha⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp he)
    obtain ⟨u, hu⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp ha)
    have hex : ∃ n : ℕ, ∃ e' a' u', coeffAt2 (atPhysical2 x r R) e' a' u' ≠ 0 ∧ physWt e' a' = n :=
      ⟨physWt e a, e, a, u, MvPolynomial.mem_support_iff.mp hu, rfl⟩
    unfold physOrd2; rw [dif_pos hex]
    exact Nat.find_spec hex
  have hwt := wtPart_mul_min physWt physWt_add (physOrd2 x r P) (physOrd2 x r Q)
    (atPhysical2 x r P) (atPhysical2 x r Q)
    (fun e a u hnz => physOrd2_le_of_coeff_ne hnz)
    (fun e a u hnz => physOrd2_le_of_coeff_ne hnz)
  rw [← map_mul] at hwt
  have hge : physOrd2 x r P + physOrd2 x r Q ≤ physOrd2 x r (P * Q) := by
    apply physOrd2_ge_of_forall (mul_ne_zero hP hQ)
    intro e a u hlt
    have hcoeff_eq : ((atPhysical2 x r (P * Q)).coeff e).coeff a =
        ∑ p ∈ Finset.antidiagonal e, ∑ q ∈ Finset.antidiagonal a,
          ((atPhysical2 x r P).coeff p.1).coeff q.1 * ((atPhysical2 x r Q).coeff p.2).coeff q.2 := by
      rw [map_mul, MvPolynomial.coeff_mul, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun p _ => Polynomial.coeff_mul ..
    change (((atPhysical2 x r (P * Q)).coeff e).coeff a).coeff u = 0
    rw [hcoeff_eq]
    have hz : ∑ p ∈ Finset.antidiagonal e, ∑ q ∈ Finset.antidiagonal a,
        ((atPhysical2 x r P).coeff p.1).coeff q.1 * ((atPhysical2 x r Q).coeff p.2).coeff q.2 = 0 := by
      refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => ?_
      have he_eq : p.1 + p.2 = e := Finset.mem_antidiagonal.mp hp
      have ha_eq : q.1 + q.2 = a := Finset.mem_antidiagonal.mp hq
      have hsum : physWt p.1 q.1 + physWt p.2 q.2 < physOrd2 x r P + physOrd2 x r Q := by
        rw [← physWt_add, he_eq, ha_eq]; exact hlt
      by_cases h1 : physWt p.1 q.1 < physOrd2 x r P
      · have : ((atPhysical2 x r P).coeff p.1).coeff q.1 = 0 :=
          MvPolynomial.ext _ _ fun v => coeff_eq_zero_of_lt_physOrd2 h1
        rw [this, zero_mul]
      · have h2 : physWt p.2 q.2 < physOrd2 x r Q := by omega
        have : ((atPhysical2 x r Q).coeff p.2).coeff q.2 = 0 :=
          MvPolynomial.ext _ _ fun v => coeff_eq_zero_of_lt_physOrd2 h2
        rw [this, mul_zero]
    rw [hz]; simp
  have hne_mul : wtPart physWt (physOrd2 x r P + physOrd2 x r Q) (atPhysical2 x r (P * Q)) ≠ 0 := by
    rw [hwt]; exact mul_ne_zero (wtPart_ne_zero_of_eq (hex_min P hP)) (wtPart_ne_zero_of_eq (hex_min Q hQ))
  obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hne_mul
  obtain ⟨a, ha⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp he)
  obtain ⟨u, hu⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp ha)
  have hnz : coeffAt2 (wtPart physWt (physOrd2 x r P + physOrd2 x r Q) (atPhysical2 x r (P * Q))) e a u ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hu
  rw [coeffAt2_wtPart] at hnz
  split_ifs at hnz with heq
  · exact le_antisymm (heq ▸ physOrd2_le_of_coeff_ne hnz) hge
  · exact (hnz rfl).elim

/-- Exact chain rule for `atPhysical2` and `∂_{y₂}`:
`atPhysical2 x r (∂_{y₂} Q) = ∂_{y₂}(atPhysical2 x r Q) + X² * ∂_{y₀}(atPhysical2 x r Q)`. -/
lemma atPhysical2_pderiv2 (x r : L) (Q : Source2) :
    atPhysical2 x r (MvPolynomial.pderiv 2 Q) =
      MvPolynomial.pderiv 2 (atPhysical2 x r Q) +
        MvPolynomial.C ((Polynomial.X (R := SeedPoly)) ^ 2) * MvPolynomial.pderiv 0 (atPhysical2 x r Q) := by
  induction Q using MvPolynomial.induction_on with
  | C p =>
    simp [atPhysical2]
  | add a b ha hb =>
    simp only [map_add, ha, hb]; ring
  | mul_X a i ha =>
    simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, ha]
    fin_cases i
    · have hp0 : MvPolynomial.pderiv (2 : Fin 3) (MvPolynomial.X (0 : Fin 3) : Source2) = 0 :=
        MvPolynomial.pderiv_X_of_ne (by decide)
      have hX0 : atPhysical2 x r (MvPolynomial.X 0) =
          MvPolynomial.C (Polynomial.C (MvPolynomial.C r)) + MvPolynomial.X 0 +
            MvPolynomial.C (Polynomial.X (R := SeedPoly)) * MvPolynomial.X 1 -
            MvPolynomial.C ((Polynomial.X (R := SeedPoly)) ^ 2) * MvPolynomial.X 2 := by
        simp [atPhysical2]
      change atPhysical2 x r a * atPhysical2 x r (MvPolynomial.pderiv 2 (MvPolynomial.X 0)) +
          atPhysical2 x r (MvPolynomial.X 0) *
            (MvPolynomial.pderiv 2 (atPhysical2 x r a) +
              MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.pderiv 0 (atPhysical2 x r a)) =
        atPhysical2 x r a * MvPolynomial.pderiv 2 (atPhysical2 x r (MvPolynomial.X 0)) +
          atPhysical2 x r (MvPolynomial.X 0) * MvPolynomial.pderiv 2 (atPhysical2 x r a) +
          MvPolynomial.C (Polynomial.X ^ 2) *
            (atPhysical2 x r a * MvPolynomial.pderiv 0 (atPhysical2 x r (MvPolynomial.X 0)) +
              atPhysical2 x r (MvPolynomial.X 0) * MvPolynomial.pderiv 0 (atPhysical2 x r a))
      rw [hp0, map_zero, hX0]
      simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_C,
        MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (show (1 : Fin 3) ≠ 2 by decide),
        MvPolynomial.pderiv_X_of_ne (show (0 : Fin 3) ≠ 2 by decide),
        MvPolynomial.pderiv_X_of_ne (show (1 : Fin 3) ≠ 0 by decide),
        MvPolynomial.pderiv_X_of_ne (show (2 : Fin 3) ≠ 0 by decide)]
      ring
    · have hp1 : MvPolynomial.pderiv (2 : Fin 3) (MvPolynomial.X (1 : Fin 3) : Source2) = 0 :=
        MvPolynomial.pderiv_X_of_ne (by decide)
      have hX1 : atPhysical2 x r (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [atPhysical2]
      change atPhysical2 x r a * atPhysical2 x r (MvPolynomial.pderiv 2 (MvPolynomial.X 1)) +
          atPhysical2 x r (MvPolynomial.X 1) *
            (MvPolynomial.pderiv 2 (atPhysical2 x r a) +
              MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.pderiv 0 (atPhysical2 x r a)) =
        atPhysical2 x r a * MvPolynomial.pderiv 2 (atPhysical2 x r (MvPolynomial.X 1)) +
          atPhysical2 x r (MvPolynomial.X 1) * MvPolynomial.pderiv 2 (atPhysical2 x r a) +
          MvPolynomial.C (Polynomial.X ^ 2) *
            (atPhysical2 x r a * MvPolynomial.pderiv 0 (atPhysical2 x r (MvPolynomial.X 1)) +
              atPhysical2 x r (MvPolynomial.X 1) * MvPolynomial.pderiv 0 (atPhysical2 x r a))
      rw [hp1, map_zero, hX1]
      simp only [MvPolynomial.pderiv_X_of_ne (show (1 : Fin 3) ≠ 2 by decide),
        MvPolynomial.pderiv_X_of_ne (show (1 : Fin 3) ≠ 0 by decide)]
      ring
    · have hp2 : MvPolynomial.pderiv (2 : Fin 3) (MvPolynomial.X (2 : Fin 3) : Source2) = 1 :=
        MvPolynomial.pderiv_X_self 2
      have hX2 : atPhysical2 x r (MvPolynomial.X 2) = MvPolynomial.X 2 := by simp [atPhysical2]
      change atPhysical2 x r a * atPhysical2 x r (MvPolynomial.pderiv 2 (MvPolynomial.X 2)) +
          atPhysical2 x r (MvPolynomial.X 2) *
            (MvPolynomial.pderiv 2 (atPhysical2 x r a) +
              MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.pderiv 0 (atPhysical2 x r a)) =
        atPhysical2 x r a * MvPolynomial.pderiv 2 (atPhysical2 x r (MvPolynomial.X 2)) +
          atPhysical2 x r (MvPolynomial.X 2) * MvPolynomial.pderiv 2 (atPhysical2 x r a) +
          MvPolynomial.C (Polynomial.X ^ 2) *
            (atPhysical2 x r a * MvPolynomial.pderiv 0 (atPhysical2 x r (MvPolynomial.X 2)) +
              atPhysical2 x r (MvPolynomial.X 2) * MvPolynomial.pderiv 0 (atPhysical2 x r a))
      rw [hp2, map_one, hX2]
      simp only [MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (show (2 : Fin 3) ≠ 0 by decide)]
      ring

/-- `∂_{y₂}` drops `physOrd2` by at most `1`. -/
theorem physOrd2_pderiv2_ge (x r : L) {Q : Source2} (hQ : MvPolynomial.pderiv 2 Q ≠ 0) :
    physOrd2 x r Q - 1 ≤ physOrd2 x r (MvPolynomial.pderiv 2 Q) := by
  apply physOrd2_ge_of_forall hQ
  intro e a u hlt
  rw [atPhysical2_pderiv2, coeffAt2_add]
  have h1 : coeffAt2 (MvPolynomial.pderiv 2 (atPhysical2 x r Q)) e a u = 0 := by
    change (((MvPolynomial.pderiv 2 (atPhysical2 x r Q)).coeff e).coeff a).coeff u = 0
    rw [MvPolynomial.coeff_pderiv,
      show ((e 2 : Polynomial SeedPoly) + 1) = Polynomial.C (((e 2 + 1 : ℕ) : SeedPoly)) by
        simp [map_add, map_natCast],
      Polynomial.coeff_mul_C,
      show (((e 2 + 1 : ℕ) : SeedPoly)) = MvPolynomial.C (((e 2 + 1 : ℕ) : L)) by
        simp [map_add, map_natCast],
      mul_comm, MvPolynomial.coeff_C_mul]
    have hz : coeffAt2 (atPhysical2 x r Q) (e + Finsupp.single 2 1) a u = 0 :=
      coeff_eq_zero_of_lt_physOrd2 (by unfold physWt at hlt ⊢; simp; omega)
    exact mul_eq_zero_of_right _ hz
  have h2 : coeffAt2 (MvPolynomial.C ((Polynomial.X (R := SeedPoly)) ^ 2) *
      MvPolynomial.pderiv 0 (atPhysical2 x r Q)) e a u = 0 := by
    change ((((MvPolynomial.C ((Polynomial.X (R := SeedPoly)) ^ 2) *
      MvPolynomial.pderiv 0 (atPhysical2 x r Q)).coeff e).coeff a).coeff u) = 0
    rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs with ha2
    · rw [MvPolynomial.coeff_pderiv,
        show ((e 0 : Polynomial SeedPoly) + 1) = Polynomial.C (((e 0 + 1 : ℕ) : SeedPoly)) by
          simp [map_add, map_natCast],
        Polynomial.coeff_mul_C,
        show (((e 0 + 1 : ℕ) : SeedPoly)) = MvPolynomial.C (((e 0 + 1 : ℕ) : L)) by
          simp [map_add, map_natCast],
        mul_comm, MvPolynomial.coeff_C_mul]
      have hz : coeffAt2 (atPhysical2 x r Q) (e + Finsupp.single 0 1) (a - 2) u = 0 :=
        coeff_eq_zero_of_lt_physOrd2 (by unfold physWt at hlt ⊢; simp; omega)
      exact mul_eq_zero_of_right _ hz
    · simp
  rw [h1, h2, add_zero]

/-- Physical divisibility: `(X - C x)^(physOrd2 x r Q) ∣ evalAt2 Q z S` whenever `S.eval (node) = r`. -/
theorem dvd_evalAt2_of_physOrd2 (x r : L) (Q : Source2) (z : K) {S : Polynomial K}
    (hSr : (liftPoly S).eval x = r) :
    (Polynomial.X - Polynomial.C x) ^ physOrd2 x r Q ∣ evalAt2 Q z S := by
  let sL := liftPoly S
  let shift : Polynomial L →ₐ[L] Polynomial L :=
    Polynomial.eval₂AlgHom (Algebra.ofId L (Polynomial L)) (Polynomial.X + Polynomial.C x)
      (fun _ => Commute.all _ _)
  let unshift : Polynomial L →ₐ[L] Polynomial L :=
    Polynomial.eval₂AlgHom (Algebra.ofId L (Polynomial L)) (Polynomial.X - Polynomial.C x)
      (fun _ => Commute.all _ _)
  have hsh_ev : shift (evalAt2 Q z S) =
      MvPolynomial.eval₂Hom (Polynomial.mapRingHom (evalSeedAt z))
        ![shift sL - Polynomial.C r - Polynomial.X * shift sL.derivative +
            Polynomial.X ^ 2 * shift (hasse2 sL),
          shift sL.derivative,
          shift (hasse2 sL)] (atPhysical2 x r Q) := by
    have hevC : ∀ a : L, evalSeedAt z (MvPolynomial.C a) = a := fun a => by
      simp [evalSeedAt]
    have hcomp : ∀ P : Source2,
        shift (evalAt2 P z S) =
          MvPolynomial.eval₂Hom (Polynomial.mapRingHom (evalSeedAt z))
            ![shift sL - Polynomial.C r - Polynomial.X * shift sL.derivative +
                Polynomial.X ^ 2 * shift (hasse2 sL),
              shift sL.derivative,
              shift (hasse2 sL)] (atPhysical2 x r P) := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C p =>
        unfold evalAt2 atPhysical2
        simp only [MvPolynomial.eval₂Hom_C, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
          MvPolynomial.mapAlgHom_apply, MvPolynomial.map_C, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq]
        induction p using Polynomial.induction_on' with
        | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
        | monomial n c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial]
          simp [shift, hevC, Polynomial.eval₂AlgHom_apply, map_mul, map_pow, map_add]
      | add a b ha hb => rw [evalAt2_add, map_add, map_add, map_add, ha, hb]
      | mul_X a i ha =>
        rw [evalAt2_mul, map_mul, map_mul, map_mul, ha]
        refine congrArg (_ * ·) ?_
        fin_cases i
        · change shift (evalAt2 (MvPolynomial.X 0) z S) =
            MvPolynomial.eval₂Hom (Polynomial.mapRingHom (evalSeedAt z))
              ![shift sL - Polynomial.C r - Polynomial.X * shift sL.derivative +
                  Polynomial.X ^ 2 * shift (hasse2 sL),
                shift sL.derivative, shift (hasse2 sL)]
              (atPhysical2 x r (MvPolynomial.X 0))
          have h1 : evalAt2 (MvPolynomial.X 0) z S = sL := by simp [evalAt2, sL]
          have h2 : atPhysical2 x r (MvPolynomial.X 0) =
              MvPolynomial.C (Polynomial.C (MvPolynomial.C r)) + MvPolynomial.X 0 +
                MvPolynomial.C (Polynomial.X (R := SeedPoly)) * MvPolynomial.X 1 -
                MvPolynomial.C ((Polynomial.X (R := SeedPoly)) ^ 2) * MvPolynomial.X 2 := by
            simp [atPhysical2]
          rw [h1, h2]
          simp only [map_add, map_sub, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
            Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
            hevC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          ring
        · change shift (evalAt2 (MvPolynomial.X 1) z S) =
            MvPolynomial.eval₂Hom (Polynomial.mapRingHom (evalSeedAt z))
              ![shift sL - Polynomial.C r - Polynomial.X * shift sL.derivative +
                  Polynomial.X ^ 2 * shift (hasse2 sL),
                shift sL.derivative, shift (hasse2 sL)]
              (atPhysical2 x r (MvPolynomial.X 1))
          have h1 : evalAt2 (MvPolynomial.X 1) z S = sL.derivative := by simp [evalAt2, sL]
          have h2 : atPhysical2 x r (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [atPhysical2]
          rw [h1, h2]; simp
        · change shift (evalAt2 (MvPolynomial.X 2) z S) =
            MvPolynomial.eval₂Hom (Polynomial.mapRingHom (evalSeedAt z))
              ![shift sL - Polynomial.C r - Polynomial.X * shift sL.derivative +
                  Polynomial.X ^ 2 * shift (hasse2 sL),
                shift sL.derivative, shift (hasse2 sL)]
              (atPhysical2 x r (MvPolynomial.X 2))
          have h1 : evalAt2 (MvPolynomial.X 2) z S = hasse2 sL := by simp [evalAt2, sL]
          have h2 : atPhysical2 x r (MvPolynomial.X 2) = MvPolynomial.X 2 := by simp [atPhysical2]
          rw [h1, h2]; simp
    exact hcomp Q
  have hX3 : Polynomial.X ^ 3 ∣
      shift sL - Polynomial.C r - Polynomial.X * shift sL.derivative +
        Polynomial.X ^ 2 * shift (hasse2 sL) := by
    have hcub := cubic_remainder_dvd sL x r hSr
    obtain ⟨q, hq⟩ := hcub
    refine ⟨shift q, ?_⟩
    have h := congrArg shift hq
    have hshX : shift Polynomial.X = Polynomial.X + Polynomial.C x := by
      simp [shift, Polynomial.eval₂AlgHom_apply]
    have hshC : ∀ a : L, shift (Polynomial.C a) = Polynomial.C a := fun a => by
      simp [shift, Polynomial.eval₂AlgHom_apply]
    have hshSub : shift (Polynomial.X - Polynomial.C x) = Polynomial.X := by
      rw [map_sub, hshX, hshC, add_sub_cancel_right]
    rw [map_add, map_sub, map_sub, map_mul, map_mul, map_mul, map_pow, map_pow,
      hshSub, hshC] at h
    exact h
  have hdvd_shift : Polynomial.X ^ physOrd2 x r Q ∣ shift (evalAt2 Q z S) := by
    rw [hsh_ev]
    change Polynomial.X ^ physOrd2 x r Q ∣ MvPolynomial.eval₂ _ _ _
    rw [MvPolynomial.eval₂_eq']
    refine Finset.dvd_sum fun e _ => ?_
    rw [Fin.prod_univ_three]
    set T := atPhysical2 x r Q
    rw [← Polynomial.sum_monomial_eq (T.coeff e)]
    change Polynomial.X ^ physOrd2 x r Q ∣
      (Polynomial.mapRingHom (evalSeedAt z)) (∑ a ∈ (T.coeff e).support, Polynomial.monomial a ((T.coeff e).coeff a)) * _
    rw [map_sum, Finset.sum_mul]
    refine Finset.dvd_sum fun a ha => ?_
    by_cases h0 : (T.coeff e).coeff a = 0
    · simp [h0]
    · obtain ⟨u, hu⟩ := MvPolynomial.support_nonempty.mpr h0
      have hle : physOrd2 x r Q ≤ a + 3 * e 0 := physOrd2_le_of_coeff_ne (MvPolynomial.mem_support_iff.mp hu)
      have hXa : Polynomial.X ^ a ∣ (Polynomial.mapRingHom (evalSeedAt z)) (Polynomial.monomial a ((T.coeff e).coeff a)) := by
        rw [Polynomial.coe_mapRingHom, Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
        exact dvd_mul_left _ _
      have hX3e : Polynomial.X ^ (3 * e 0) ∣
          (shift sL - Polynomial.C r - Polynomial.X * shift sL.derivative +
            Polynomial.X ^ 2 * shift (hasse2 sL)) ^ e 0 := by
        rw [pow_mul]; exact pow_dvd_pow_of_dvd hX3 (e 0)
      have hmul_dvd : Polynomial.X ^ (a + 3 * e 0) ∣
          (Polynomial.mapRingHom (evalSeedAt z)) (Polynomial.monomial a ((T.coeff e).coeff a)) *
            ((shift sL - Polynomial.C r - Polynomial.X * shift sL.derivative +
              Polynomial.X ^ 2 * shift (hasse2 sL)) ^ e 0 *
              shift sL.derivative ^ e 1 * shift (hasse2 sL) ^ e 2) := by
        rw [pow_add]
        have := mul_dvd_mul hXa hX3e
        exact this.trans (by
          refine ⟨shift sL.derivative ^ e 1 * shift (hasse2 sL) ^ e 2, ?_⟩; ring)
      exact (pow_dvd_pow _ hle).trans hmul_dvd
  obtain ⟨q, hq⟩ := hdvd_shift
  refine ⟨unshift q, ?_⟩
  have := congrArg unshift hq
  rw [map_mul, map_pow] at this
  have hcancel : unshift (shift (evalAt2 Q z S)) = evalAt2 Q z S := by
    induction evalAt2 Q z S using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp [unshift, shift, Polynomial.eval₂AlgHom_apply, map_mul, map_pow]
  have hX : unshift Polynomial.X = Polynomial.X - Polynomial.C x := by
    simp [unshift, Polynomial.eval₂AlgHom_apply]
  rwa [hcancel, hX] at this

/-! ### 3. Exact `poleOrd2` Valuation on `Source2` at Monic Irreducible Factors of `D.block i` -/

/-- Exact chain rule for `forward2Gen` and `∂_{y₂}`:
`∂_{Y₂}(forward2Gen H lift Q) = C H * forward2Gen H lift (∂_{y₂} Q)`. -/
lemma pderiv2_forward2Gen (H : Polynomial L) (lift : Polynomial SeedField) (Q : Source2) :
    MvPolynomial.pderiv 2 (forward2Gen H lift Q) =
      MvPolynomial.C (H.map (algebraMap L SeedField)) * forward2Gen H lift (MvPolynomial.pderiv 2 Q) := by
  let h : Polynomial SeedField := H.map (algebraMap L SeedField)
  induction Q using MvPolynomial.induction_on with
  | C p =>
    have hC : forward2Gen H lift (MvPolynomial.C p) =
        MvPolynomial.C (p.map (algebraMap SeedPoly SeedField)) := by
      change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C p) = _
      rw [MvPolynomial.eval₂Hom_C]; rfl
    rw [hC, MvPolynomial.pderiv_C, MvPolynomial.pderiv_C, map_zero, mul_zero]
  | add a b ha hb =>
    simp only [map_add, ha, hb]; ring
  | mul_X a i ha =>
    simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, ha]
    fin_cases i
    · have hX0 : forward2Gen H lift (MvPolynomial.X 0) =
          MvPolynomial.C h * MvPolynomial.X 0 + MvPolynomial.C lift := by
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0) = _
        rw [MvPolynomial.eval₂Hom_X']; rfl
      have hLHS : MvPolynomial.pderiv (2 : Fin 3) (forward2Gen H lift (MvPolynomial.X 0)) = 0 := by
        rw [hX0, map_add, MvPolynomial.pderiv_C, Derivation.leibniz, MvPolynomial.pderiv_C,
          MvPolynomial.pderiv_X_of_ne (show (0 : Fin 3) ≠ 2 by decide)]
        simp
      have hRHS : MvPolynomial.pderiv (2 : Fin 3) (MvPolynomial.X (0 : Fin 3) : Source2) = 0 :=
        MvPolynomial.pderiv_X_of_ne (by decide)
      set F := forward2Gen H lift
      set cH : MvPolynomial (Fin 3) (Polynomial SeedField) := MvPolynomial.C h
      change F a * MvPolynomial.pderiv 2 (F (MvPolynomial.X 0)) + F (MvPolynomial.X 0) * (cH * F (MvPolynomial.pderiv 2 a)) =
        cH * (F a * F (MvPolynomial.pderiv 2 (MvPolynomial.X 0)) + F (MvPolynomial.X 0) * F (MvPolynomial.pderiv 2 a))
      rw [hLHS, hRHS, map_zero]; ring
    · have hX1 : forward2Gen H lift (MvPolynomial.X 1) =
          MvPolynomial.C h * MvPolynomial.X 1 + MvPolynomial.C h.derivative * MvPolynomial.X 0 +
            MvPolynomial.C lift.derivative := by
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1) = _
        rw [MvPolynomial.eval₂Hom_X']; rfl
      have hLHS : MvPolynomial.pderiv (2 : Fin 3) (forward2Gen H lift (MvPolynomial.X 1)) = 0 := by
        rw [hX1, map_add, map_add, MvPolynomial.pderiv_C, Derivation.leibniz, Derivation.leibniz,
          MvPolynomial.pderiv_C, MvPolynomial.pderiv_C,
          MvPolynomial.pderiv_X_of_ne (show (1 : Fin 3) ≠ 2 by decide),
          MvPolynomial.pderiv_X_of_ne (show (0 : Fin 3) ≠ 2 by decide)]
        simp
      have hRHS : MvPolynomial.pderiv (2 : Fin 3) (MvPolynomial.X (1 : Fin 3) : Source2) = 0 :=
        MvPolynomial.pderiv_X_of_ne (by decide)
      set F := forward2Gen H lift
      set cH : MvPolynomial (Fin 3) (Polynomial SeedField) := MvPolynomial.C h
      change F a * MvPolynomial.pderiv 2 (F (MvPolynomial.X 1)) + F (MvPolynomial.X 1) * (cH * F (MvPolynomial.pderiv 2 a)) =
        cH * (F a * F (MvPolynomial.pderiv 2 (MvPolynomial.X 1)) + F (MvPolynomial.X 1) * F (MvPolynomial.pderiv 2 a))
      rw [hLHS, hRHS, map_zero]; ring
    · have hX2 : forward2Gen H lift (MvPolynomial.X 2) =
          MvPolynomial.C h * MvPolynomial.X 2 + MvPolynomial.C h.derivative * MvPolynomial.X 1 +
            MvPolynomial.C (hasse2 h) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 lift) := by
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2) = _
        rw [MvPolynomial.eval₂Hom_X']; rfl
      have hLHS : MvPolynomial.pderiv (2 : Fin 3) (forward2Gen H lift (MvPolynomial.X 2)) =
          MvPolynomial.C h := by
        rw [hX2, map_add, map_add, map_add, MvPolynomial.pderiv_C, Derivation.leibniz,
          Derivation.leibniz, Derivation.leibniz, MvPolynomial.pderiv_C, MvPolynomial.pderiv_C,
          MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_self,
          MvPolynomial.pderiv_X_of_ne (show (1 : Fin 3) ≠ 2 by decide),
          MvPolynomial.pderiv_X_of_ne (show (0 : Fin 3) ≠ 2 by decide)]
        simp
      have hRHS : MvPolynomial.pderiv (2 : Fin 3) (MvPolynomial.X (2 : Fin 3) : Source2) = 1 :=
        MvPolynomial.pderiv_X_self 2
      set F := forward2Gen H lift
      set cH : MvPolynomial (Fin 3) (Polynomial SeedField) := MvPolynomial.C h
      change F a * MvPolynomial.pderiv 2 (F (MvPolynomial.X 2)) + F (MvPolynomial.X 2) * (cH * F (MvPolynomial.pderiv 2 a)) =
        cH * (F a * F (MvPolynomial.pderiv 2 (MvPolynomial.X 2)) + F (MvPolynomial.X 2) * F (MvPolynomial.pderiv 2 a))
      rw [hLHS, hRHS, map_one]; ring

/-- Every irreducible polynomial `p : Polynomial L` maps to a prime element of `RawSource2`. -/
lemma prime_embed_rawSource2 {p : Polynomial L} (hp : Irreducible p) :
    Prime (MvPolynomial.C (p.map (algebraMap L SeedField)) : RawSource2) := by
  let pF : Polynomial SeedField := p.map (algebraMap L SeedField)
  -- Since `L` is a field, `SeedField = Frac(L[u₀,u₁])` is a field extension of `L`?
  -- Note: `p` might factor in `SeedField` if `p` is inseparable? Wait: `L` is a finite field, hence PERFECT!
  -- Actually even simpler: `p` stays irreducible in `L(u₀, u₁)[X]` for ANY field `L`!
  -- Proof: `L[u₀,u₁,X]/(p) = (L[X]/(p))[u₀,u₁]` is a domain, so `(p)` is prime in `L[u₀,u₁][X]`,
  -- and localizing away from `L[u₀,u₁] \ {0}` preserves primality (since `(p) ∩ L[u₀,u₁] = 0`)!
  let R := Polynomial L
  haveI : Ideal.IsMaximal (Ideal.span ({p} : Set R)) := PrincipalIdealRing.isMaximal_of_irreducible hp
  let Fp := R ⧸ Ideal.span ({p} : Set R)
  haveI : Field Fp := Ideal.Quotient.field _
  -- Show `pF` is prime in `Polynomial SeedField` via Gauss / localization of `SeedPoly[X] / (p)`!
  have hpF_prime : Prime pF := by
    let pS : Polynomial SeedPoly := p.map (algebraMap L SeedPoly)
    -- Direct proof using `Ideal.Quotient.isDomain` on `SeedPoly[X] ⧸ ⟨pS⟩ ≃ₐ[L] (MvPolynomial (Fin 2) (Polynomial L)) ⧸ ⟨p⟩`!
    let toMv : Polynomial SeedPoly →+* MvPolynomial (Fin 2) (Polynomial L) :=
      Polynomial.eval₂RingHom
        (MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C) (fun i => MvPolynomial.X i))
        (MvPolynomial.C Polynomial.X)
    let fromMv : MvPolynomial (Fin 2) (Polynomial L) →+* Polynomial SeedPoly :=
      MvPolynomial.eval₂Hom
        (Polynomial.mapRingHom (MvPolynomial.C : L →+* SeedPoly))
        (fun i => Polynomial.C (MvPolynomial.X i))
    let qHom : MvPolynomial (Fin 2) (Polynomial L) →+* MvPolynomial (Fin 2) Fp :=
      MvPolynomial.map (Ideal.Quotient.mk (Ideal.span ({p} : Set R)))
    let φ : Polynomial SeedPoly →+* MvPolynomial (Fin 2) Fp := qHom.comp toMv
    have hφ_pS : φ pS = 0 := by
      dsimp only [φ, pS, qHom, toMv]
      rw [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map,
        Polynomial.eval₂_eq_sum_range]
      simp only [map_sum, map_mul, map_pow, RingHom.comp_apply]
      have : ∀ n, qHom ((MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C) MvPolynomial.X)
          ((algebraMap L SeedPoly) (p.coeff n))) *
          qHom (MvPolynomial.C Polynomial.X) ^ n =
          MvPolynomial.C (Ideal.Quotient.mk (Ideal.span ({p} : Set R)) (Polynomial.C (p.coeff n) * Polynomial.X ^ n)) := by
        intro n
        dsimp only [qHom]
        simp [map_mul, map_pow]
      have hstep1 : ∑ n ∈ Finset.range (p.natDegree + 1),
          qHom ((MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C) MvPolynomial.X)
            ((algebraMap L SeedPoly) (p.coeff n))) *
            qHom (MvPolynomial.C Polynomial.X) ^ n =
          ∑ n ∈ Finset.range (p.natDegree + 1),
            MvPolynomial.C (Ideal.Quotient.mk (Ideal.span ({p} : Set R)) (Polynomial.C (p.coeff n) * Polynomial.X ^ n)) :=
        Finset.sum_congr rfl fun n _ => this n
      rw [hstep1, ← map_sum, ← map_sum]
      have hsum : ∑ n ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff n) * Polynomial.X ^ n = p := by
        conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
      rw [hsum, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self p), map_zero]
    have hker_φ : ∀ f : Polynomial SeedPoly, φ f = 0 → pS ∣ f := by
      intro f hf
      have hmv_eq : ∀ g : MvPolynomial (Fin 2) (Polynomial L), qHom g = 0 →
          ∃ h : MvPolynomial (Fin 2) (Polynomial L), g = MvPolynomial.C p * h := by
        intro g hg
        have hcoeff : ∀ u : Fin 2 →₀ ℕ, p ∣ g.coeff u := fun u => by
          have hc := congrArg (fun r : MvPolynomial (Fin 2) Fp => r.coeff u) hg
          rw [MvPolynomial.coeff_map, show (0 : MvPolynomial (Fin 2) Fp).coeff u = 0 by simp] at hc
          exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hc)
        refine ⟨∑ u ∈ g.support, MvPolynomial.monomial u (hcoeff u).choose, ?_⟩
        rw [Finset.mul_sum]
        conv_lhs => rw [g.as_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [MvPolynomial.C_mul_monomial, ← (hcoeff u).choose_spec]
      obtain ⟨h, hh⟩ := hmv_eq (toMv f) hf
      have hinv_f : fromMv (toMv f) = f := by
        clear hf hh h
        have hcomp : fromMv.comp (toMv.comp Polynomial.C) = Polynomial.C := by
          apply MvPolynomial.ringHom_ext
          · intro a
            change fromMv (toMv (Polynomial.C (MvPolynomial.C a))) = Polynomial.C (MvPolynomial.C a)
            simp [toMv, fromMv]
          · intro i
            change fromMv (toMv (Polynomial.C (MvPolynomial.X i))) = Polynomial.C (MvPolynomial.X i)
            simp [toMv, fromMv]
        have hC : ∀ c : SeedPoly, fromMv (toMv (Polynomial.C c)) = Polynomial.C c :=
          fun c => RingHom.congr_fun hcomp c
        have hX : fromMv (toMv Polynomial.X) = Polynomial.X := by simp [toMv, fromMv]
        induction f using Polynomial.induction_on' with
        | add a b ha hb => rw [map_add, map_add, ha, hb]
        | monomial n c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, hX, hC]
      have hfrom_p : fromMv (MvPolynomial.C p) = pS := by
        simp [fromMv, pS]
      refine ⟨fromMv h, ?_⟩
      rw [← hinv_f, hh, map_mul, hfrom_p]
    have hpS_prime : Prime pS := by
      rw [← Ideal.span_singleton_prime (by
        intro h0
        have : p.map (algebraMap L SeedPoly) = 0 := h0
        exact hp.ne_zero (Polynomial.map_injective (algebraMap L SeedPoly)
          (MvPolynomial.C_injective (Fin 2) L) (by simpa using this)))]
      have hker_eq : Ideal.span ({pS} : Set (Polynomial SeedPoly)) = RingHom.ker φ := by
        ext f; constructor
        · intro hf; obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
          change φ (pS * q) = 0; rw [map_mul, hφ_pS, zero_mul]
        · intro hf; exact Ideal.mem_span_singleton.mpr (hker_φ f hf)
      rw [hker_eq]
      exact RingHom.ker_isPrime φ
    -- Push `pS` prime to `pF` via `IsLocalization.Away`/fraction field `SeedField`!
    have hpF_ne : pF ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap L SeedField).injective).mpr hp.ne_zero
    have hpF_nunit : ¬ IsUnit pF := by
      intro hu
      have hdeg0 : pF.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap L SeedField).injective] at hdeg0
      have huL : IsUnit p := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
        refine (isUnit_iff_ne_zero.mpr ?_).map Polynomial.C
        intro hz; apply hp.ne_zero; rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hz, map_zero]
      exact hp.not_isUnit huL
    refine ⟨hpF_ne, hpF_nunit, fun a b hdvd => ?_⟩
    -- Clear denominators in `SeedPoly`!
    have hclear : ∀ g : Polynomial SeedField, ∃ (s : SeedPoly), s ≠ 0 ∧
        ∃ g0 : Polynomial SeedPoly, g0.map (algebraMap SeedPoly SeedField) =
          Polynomial.C (algebraMap SeedPoly SeedField s) * g := by
      intro g
      induction g using Polynomial.induction_on' with
      | add x y hx hy =>
        obtain ⟨sx, hsx, x0, hx0⟩ := hx
        obtain ⟨sy, hsy, y0, hy0⟩ := hy
        refine ⟨sx * sy, mul_ne_zero hsx hsy, Polynomial.C sy * x0 + Polynomial.C sx * y0, ?_⟩
        rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
          hx0, hy0, map_mul, mul_add]
        congr 1 <;> [rw [map_mul]; rw [map_mul]] <;> ring
      | monomial n c =>
        obtain ⟨⟨num, den⟩, hmk⟩ := IsLocalization.mk'_surjective (nonZeroDivisors SeedPoly) c
        refine ⟨den.1, mem_nonZeroDivisors_iff_ne_zero.mp den.2, Polynomial.monomial n num, ?_⟩
        rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
          ← mul_assoc, ← map_mul]
        congr 2
        rw [← hmk]
        exact (IsLocalization.mk'_spec' SeedField num den).symm
    obtain ⟨q, hq⟩ := hdvd
    obtain ⟨sa, hsa, a0, ha0⟩ := hclear a
    obtain ⟨sb, hsb, b0, hb0⟩ := hclear b
    obtain ⟨sq, hsq, q0, hq0⟩ := hclear q
    have hprod_eq : Polynomial.C sq * (a0 * b0) = pS * (Polynomial.C (sa * sb) * q0) := by
      apply Polynomial.map_injective (algebraMap SeedPoly SeedField)
        (IsFractionRing.injective SeedPoly SeedField)
      simp only [Polynomial.map_mul, Polynomial.map_C, ha0, hb0, hq0,
        show pS.map (algebraMap SeedPoly SeedField) = pF by
          dsimp only [pS, pF]; rw [Polynomial.map_map]; rfl]
      calc Polynomial.C (algebraMap SeedPoly SeedField sq) *
              (Polynomial.C (algebraMap SeedPoly SeedField sa) * a *
                (Polynomial.C (algebraMap SeedPoly SeedField sb) * b))
          = Polynomial.C (algebraMap SeedPoly SeedField sq) *
              Polynomial.C (algebraMap SeedPoly SeedField sa) *
              Polynomial.C (algebraMap SeedPoly SeedField sb) * (a * b) := by ring
        _ = Polynomial.C (algebraMap SeedPoly SeedField sq) *
              Polynomial.C (algebraMap SeedPoly SeedField sa) *
              Polynomial.C (algebraMap SeedPoly SeedField sb) * (pF * q) := by rw [hq]
        _ = pF * (Polynomial.C (algebraMap SeedPoly SeedField (sa * sb)) *
              (Polynomial.C (algebraMap SeedPoly SeedField sq) * q)) := by
            rw [map_mul (algebraMap SeedPoly SeedField) sa sb, map_mul Polynomial.C]; ring
    have hdvd_s : pS ∣ Polynomial.C sq * (a0 * b0) := ⟨Polynomial.C (sa * sb) * q0, hprod_eq⟩
    have hnot_sq : ¬ pS ∣ Polynomial.C sq := by
      intro hd
      obtain ⟨r, hr⟩ := hd
      have hsq_in : φ (Polynomial.C sq) = 0 := by rw [hr, map_mul, hφ_pS, zero_mul]
      have hsq_eq : sq = 0 := by
        -- `p` divides every coeff of `sq`? Wait: `sq` COULD be divisible by `p`? No, `sq ∈ SeedPoly`!
        -- WAIT: `p ∈ L[X]`, `sq ∈ L[u₀, u₁]` — `p` has `deg_X ≥ 1`, so `p` CANNOT divide any nonzero `sq ∈ L[u₀, u₁]`!
        have hp_pos : 0 < p.natDegree := by
          by_contra h0; push Not at h0
          have heq0 : p.natDegree = 0 := Nat.eq_zero_of_le_zero h0
          have hu : IsUnit p := by
            rw [Polynomial.eq_C_of_natDegree_eq_zero heq0]
            refine (isUnit_iff_ne_zero.mpr ?_).map Polynomial.C
            intro hz; apply hp.ne_zero; rw [Polynomial.eq_C_of_natDegree_eq_zero heq0, hz, map_zero]
          exact hp.not_isUnit hu
        have hlc : r = 0 := by
          by_contra hr0
          have hdeg_r : 0 = (pS * r).natDegree := by rw [← hr, Polynomial.natDegree_C]
          rw [Polynomial.natDegree_mul (by
            exact (Polynomial.map_ne_zero_iff (MvPolynomial.C_injective (Fin 2) L)).mpr hp.ne_zero) hr0] at hdeg_r
          have hpS_deg : pS.natDegree = p.natDegree :=
            Polynomial.natDegree_map_eq_of_injective (MvPolynomial.C_injective (Fin 2) L) p
          omega
        rw [hlc, mul_zero] at hr
        exact Polynomial.C_eq_zero.mp hr
      exact hsq hsq_eq
    have hdvd_ab : pS ∣ a0 * b0 := (hpS_prime.dvd_or_dvd hdvd_s).resolve_left hnot_sq
    rcases hpS_prime.dvd_or_dvd hdvd_ab with ⟨ra, hra⟩ | ⟨rb, hrb⟩
    · left
      refine ⟨Polynomial.C (algebraMap SeedPoly SeedField sa)⁻¹ * ra.map (algebraMap SeedPoly SeedField), ?_⟩
      have hsa' : algebraMap SeedPoly SeedField sa ≠ 0 := fun h =>
        hsa (IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm))
      have h1 : Polynomial.C (algebraMap SeedPoly SeedField sa) * a =
          pF * ra.map (algebraMap SeedPoly SeedField) := by
        rw [← ha0, hra, Polynomial.map_mul]; congr 1
        dsimp only [pS, pF]; rw [Polynomial.map_map]; rfl
      calc a = Polynomial.C (algebraMap SeedPoly SeedField sa)⁻¹ *
              (Polynomial.C (algebraMap SeedPoly SeedField sa) * a) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hsa', map_one, one_mul]
        _ = Polynomial.C (algebraMap SeedPoly SeedField sa)⁻¹ *
              (pF * ra.map (algebraMap SeedPoly SeedField)) := by rw [h1]
        _ = pF * (Polynomial.C (algebraMap SeedPoly SeedField sa)⁻¹ *
              ra.map (algebraMap SeedPoly SeedField)) := by ring
    · right
      refine ⟨Polynomial.C (algebraMap SeedPoly SeedField sb)⁻¹ * rb.map (algebraMap SeedPoly SeedField), ?_⟩
      have hsb' : algebraMap SeedPoly SeedField sb ≠ 0 := fun h =>
        hsb (IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm))
      have h1 : Polynomial.C (algebraMap SeedPoly SeedField sb) * b =
          pF * rb.map (algebraMap SeedPoly SeedField) := by
        rw [← hb0, hrb, Polynomial.map_mul]; congr 1
        dsimp only [pS, pF]; rw [Polynomial.map_map]; rfl
      calc b = Polynomial.C (algebraMap SeedPoly SeedField sb)⁻¹ *
              (Polynomial.C (algebraMap SeedPoly SeedField sb) * b) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hsb', map_one, one_mul]
        _ = Polynomial.C (algebraMap SeedPoly SeedField sb)⁻¹ *
              (pF * rb.map (algebraMap SeedPoly SeedField)) := by rw [h1]
        _ = pF * (Polynomial.C (algebraMap SeedPoly SeedField sb)⁻¹ *
              rb.map (algebraMap SeedPoly SeedField)) := by ring
  -- Push `pF` prime from `Polynomial SeedField` to `RawSource2 = MvPolynomial (Fin 3) (Polynomial SeedField)`!
  haveI : Ideal.IsMaximal (Ideal.span ({pF} : Set (Polynomial SeedField))) :=
    PrincipalIdealRing.isMaximal_of_irreducible hpF_prime.irreducible
  let Kp := Polynomial SeedField ⧸ Ideal.span ({pF} : Set (Polynomial SeedField))
  haveI : Field Kp := Ideal.Quotient.field _
  let ψ : RawSource2 →+* MvPolynomial (Fin 3) Kp :=
    MvPolynomial.map (Ideal.Quotient.mk (Ideal.span ({pF} : Set (Polynomial SeedField))))
  rw [← Ideal.span_singleton_prime (by
    intro h0
    have h1 := congrArg (MvPolynomial.constantCoeff (σ := Fin 3) (R := Polynomial SeedField)) h0
    rw [MvPolynomial.constantCoeff_C, map_zero] at h1
    exact hpF_prime.ne_zero h1)]
  have hker_eq : Ideal.span ({MvPolynomial.C pF} : Set RawSource2) = RingHom.ker ψ := by
    ext f; constructor
    · intro hf; obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
      change ψ (MvPolynomial.C pF * q) = 0
      rw [map_mul, MvPolynomial.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self pF),
        map_zero, zero_mul]
    · intro hf
      have hcoeff : ∀ e : Fin 3 →₀ ℕ, pF ∣ f.coeff e := fun e => by
        have hc := congrArg (fun g : MvPolynomial (Fin 3) Kp => g.coeff e) hf
        rw [MvPolynomial.coeff_map, show (0 : MvPolynomial (Fin 3) Kp).coeff e = 0 by simp] at hc
        exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hc)
      refine Ideal.mem_span_singleton.mpr ⟨∑ e ∈ f.support, MvPolynomial.monomial e (hcoeff e).choose, ?_⟩
      rw [Finset.mul_sum]
      conv_lhs => rw [f.as_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [MvPolynomial.C_mul_monomial, ← (hcoeff e).choose_spec]
  rw [hker_eq]
  exact RingHom.ker_isPrime ψ

/-- Pole order of `Q ∈ Source2` at an irreducible factor `p ∈ L[X]` of `D.block i`. -/
def poleOrd2 {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (i : Fin 2) (p : Polynomial L) (Q : Source2) : ℕ :=
  if h : ∃ m : ℕ, ¬ (MvPolynomial.C ((p.map (algebraMap L SeedField)) ^ (m + 1)) : RawSource2) ∣
      forward2Gen (D.block i) (singleLift i Crt) Q
  then Nat.find h else 0

lemma pow_dvd_forward2_of_le_poleOrd2 {h : ℕ} {D : PoleData h} (Crt : CRTLift D)
    (i : Fin 2) (p : Polynomial L) (Q : Source2) {m : ℕ} (hle : m ≤ poleOrd2 Crt i p Q) :
    (MvPolynomial.C ((p.map (algebraMap L SeedField)) ^ m) : RawSource2) ∣
      forward2Gen (D.block i) (singleLift i Crt) Q := by
  by_cases hex : ∃ n : ℕ, ¬ (MvPolynomial.C ((p.map (algebraMap L SeedField)) ^ (n + 1)) : RawSource2) ∣
      forward2Gen (D.block i) (singleLift i Crt) Q
  · unfold poleOrd2 at hle; rw [dif_pos hex] at hle
    cases m with
    | zero => simp
    | succ m =>
      by_contra hnot
      have := Nat.find_min' hex hnot
      omega
  · push Not at hex
    cases m with
    | zero => simp
    | succ m => exact hex m

/-- `forward2Gen H lift` is injective whenever `H ≠ 0`. -/
lemma forward2Gen_ne_zero {H : Polynomial L} (hH : H ≠ 0) (lift : Polynomial SeedField)
    {Q : Source2} (hQ : Q ≠ 0) : forward2Gen H lift Q ≠ 0 := by
  let hF : Polynomial SeedField := H.map (algebraMap L SeedField)
  have hhF : hF ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap L SeedField).injective).mpr hH
  -- Invert `forward2Gen` over `MvPolynomial (Fin 3) (FractionRing (Polynomial SeedField))`!
  let FX := FractionRing (Polynomial SeedField)
  let ι : Polynomial SeedField →+* FX := algebraMap _ _
  let hX : FX := ι hF
  have hhX : hX ≠ 0 := (map_ne_zero_iff ι (IsFractionRing.injective _ _)).mpr hhF
  let y0 : MvPolynomial (Fin 3) FX := MvPolynomial.X 0
  let y1 : MvPolynomial (Fin 3) FX := MvPolynomial.X 1
  let y2 : MvPolynomial (Fin 3) FX := MvPolynomial.X 2
  let back : MvPolynomial (Fin 3) (Polynomial SeedField) →+* MvPolynomial (Fin 3) FX :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp ι)
      ![MvPolynomial.C hX⁻¹ * (y0 - MvPolynomial.C (ι lift)),
        MvPolynomial.C hX⁻¹ * (y1 - MvPolynomial.C (ι lift.derivative) -
          MvPolynomial.C (ι hF.derivative) * (MvPolynomial.C hX⁻¹ * (y0 - MvPolynomial.C (ι lift)))),
        MvPolynomial.C hX⁻¹ * (y2 - MvPolynomial.C (ι (hasse2 lift)) -
          MvPolynomial.C (ι hF.derivative) * (MvPolynomial.C hX⁻¹ * (y1 - MvPolynomial.C (ι lift.derivative) -
            MvPolynomial.C (ι hF.derivative) * (MvPolynomial.C hX⁻¹ * (y0 - MvPolynomial.C (ι lift))))) -
          MvPolynomial.C (ι (hasse2 hF)) * (MvPolynomial.C hX⁻¹ * (y0 - MvPolynomial.C (ι lift))))]
  let emb : Source2 →+* MvPolynomial (Fin 3) FX :=
    MvPolynomial.map (ι.comp (Polynomial.mapRingHom (algebraMap SeedPoly SeedField)))
  have hcomp : ∀ P : Source2, back (forward2Gen H lift P) = emb P := by
    intro P
    have hC : ∀ s : Polynomial SeedPoly,
        forward2Gen H lift (MvPolynomial.C s) =
          MvPolynomial.C (s.map (algebraMap SeedPoly SeedField)) := fun s => by
      change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C s) = _
      rw [MvPolynomial.eval₂Hom_C]; rfl
    have hX0 : forward2Gen H lift (MvPolynomial.X 0) =
        MvPolynomial.C hF * MvPolynomial.X 0 + MvPolynomial.C lift := by
      change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0) = _
      rw [MvPolynomial.eval₂Hom_X']; rfl
    have hX1 : forward2Gen H lift (MvPolynomial.X 1) =
        MvPolynomial.C hF * MvPolynomial.X 1 + MvPolynomial.C hF.derivative * MvPolynomial.X 0 +
          MvPolynomial.C lift.derivative := by
      change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1) = _
      rw [MvPolynomial.eval₂Hom_X']; rfl
    have hX2 : forward2Gen H lift (MvPolynomial.X 2) =
        MvPolynomial.C hF * MvPolynomial.X 2 + MvPolynomial.C hF.derivative * MvPolynomial.X 1 +
          MvPolynomial.C (hasse2 hF) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 lift) := by
      change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2) = _
      rw [MvPolynomial.eval₂Hom_X']; rfl
    induction P using MvPolynomial.induction_on with
    | C p =>
      rw [hC]
      change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C _) = MvPolynomial.map _ (MvPolynomial.C p)
      rw [MvPolynomial.eval₂Hom_C, MvPolynomial.map_C]
      simp [RingHom.comp_apply]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | mul_X a j ha =>
      rw [map_mul, map_mul, map_mul, ha]
      refine congrArg (emb a * ·) ?_
      have hcancel : (MvPolynomial.C hX : MvPolynomial (Fin 3) FX) * MvPolynomial.C hX⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hhX, map_one]
      have hcancel_sq : (MvPolynomial.C hX : MvPolynomial (Fin 3) FX) * MvPolynomial.C hX⁻¹ ^ 2 =
          MvPolynomial.C hX⁻¹ := by
        rw [pow_two, ← mul_assoc, hcancel, one_mul]
      fin_cases j
      · change back (forward2Gen H lift (MvPolynomial.X 0)) = emb (MvPolynomial.X 0)
        rw [hX0]
        simp only [back, emb, map_add, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
          MvPolynomial.map_X, Matrix.cons_val_zero, RingHom.comp_apply, hX, hF, y0]
        linear_combination (MvPolynomial.X 0 - MvPolynomial.C (ι lift)) * hcancel
      · change back (forward2Gen H lift (MvPolynomial.X 1)) = emb (MvPolynomial.X 1)
        rw [hX1]
        simp only [back, emb, map_add, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
          MvPolynomial.map_X, Matrix.cons_val_zero, Matrix.cons_val_one, RingHom.comp_apply, hX, hF, y0, y1]
        linear_combination
          (MvPolynomial.X 1 - MvPolynomial.C (ι lift.derivative)) * hcancel -
          MvPolynomial.C (ι hF.derivative) * (MvPolynomial.X 0 - MvPolynomial.C (ι lift)) * hcancel_sq
      · change back (forward2Gen H lift (MvPolynomial.X 2)) = emb (MvPolynomial.X 2)
        rw [hX2]
        simp only [back, emb, map_add, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
          MvPolynomial.map_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, RingHom.comp_apply, hX, hF, y0, y1, y2]
        linear_combination
          (MvPolynomial.X 2 - MvPolynomial.C (ι (hasse2 lift))) * hcancel -
          MvPolynomial.C (ι hF.derivative) * (MvPolynomial.X 1 - MvPolynomial.C (ι lift.derivative)) * hcancel_sq +
          MvPolynomial.C (ι hF.derivative) ^ 2 * (MvPolynomial.X 0 - MvPolynomial.C (ι lift)) * MvPolynomial.C hX⁻¹ * hcancel_sq -
          MvPolynomial.C (ι (hasse2 hF)) * (MvPolynomial.X 0 - MvPolynomial.C (ι lift)) * hcancel_sq
  intro hz
  have he : emb Q = 0 := by rw [← hcomp Q, hz, map_zero]
  have hinj_base : Function.Injective (ι.comp (Polynomial.mapRingHom (algebraMap SeedPoly SeedField))) :=
    fun a b hab =>
      Polynomial.map_injective (algebraMap SeedPoly SeedField) (IsFractionRing.injective SeedPoly SeedField)
        (IsFractionRing.injective (Polynomial SeedField) FX (by simpa [ι, Polynomial.coe_mapRingHom] using hab))
  exact hQ (MvPolynomial.map_injective _ hinj_base (by simpa [emb] using he))

lemma exists_not_dvd_forward2 {h : ℕ} {D : PoleData h} (Crt : CRTLift D)
    (i : Fin 2) {p : Polynomial L} (hp : Irreducible p) {Q : Source2} (hQ : Q ≠ 0) :
    ∃ m : ℕ, ¬ (MvPolynomial.C ((p.map (algebraMap L SeedField)) ^ (m + 1)) : RawSource2) ∣
      forward2Gen (D.block i) (singleLift i Crt) Q := by
  have hne : forward2Gen (D.block i) (singleLift i Crt) Q ≠ 0 :=
    forward2Gen_ne_zero (D.monic i).ne_zero (singleLift i Crt) hQ
  obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hne
  let c : Polynomial SeedField := (forward2Gen (D.block i) (singleLift i Crt) Q).coeff e
  have hc : c ≠ 0 := MvPolynomial.mem_support_iff.mp he
  refine ⟨c.natDegree, fun hdvd => ?_⟩
  obtain ⟨q, hq⟩ := hdvd
  have hcd : (p.map (algebraMap L SeedField)) ^ (c.natDegree + 1) ∣ c := by
    refine ⟨q.coeff e, ?_⟩
    have := congrArg (fun g : RawSource2 => g.coeff e) hq
    rwa [MvPolynomial.coeff_C_mul] at this
  have hle := Polynomial.natDegree_le_of_dvd hcd hc
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_map_eq_of_injective (algebraMap L SeedField).injective] at hle
  have hp_pos : 1 ≤ p.natDegree := by
    by_contra h0; push Not at h0
    have heq0 : p.natDegree = 0 := Nat.eq_zero_of_le_zero (by omega)
    have hu : IsUnit p := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero heq0]
      refine (isUnit_iff_ne_zero.mpr ?_).map Polynomial.C
      intro hz; apply hp.ne_zero; rw [Polynomial.eq_C_of_natDegree_eq_zero heq0, hz, map_zero]
    exact hp.not_isUnit hu
  nlinarith

lemma poleOrd2_mul {h : ℕ} {D : PoleData h} (Crt : CRTLift D)
    (i : Fin 2) {p : Polynomial L} (hp : Irreducible p)
    {P Q : Source2} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    poleOrd2 Crt i p (P * Q) = poleOrd2 Crt i p P + poleOrd2 Crt i p Q := by
  have hpr : Prime (MvPolynomial.C (p.map (algebraMap L SeedField)) : RawSource2) := prime_embed_rawSource2 hp
  have hdvd_pow : (MvPolynomial.C (p.map (algebraMap L SeedField)) : RawSource2) ^
      (poleOrd2 Crt i p P + poleOrd2 Crt i p Q) ∣
      forward2Gen (D.block i) (singleLift i Crt) (P * Q) := by
    rw [map_mul, pow_add]
    exact mul_dvd_mul
      (by simpa [map_pow] using pow_dvd_forward2_of_le_poleOrd2 Crt i p P le_rfl)
      (by simpa [map_pow] using pow_dvd_forward2_of_le_poleOrd2 Crt i p Q le_rfl)
  have hexP := exists_not_dvd_forward2 Crt i hp hP
  have hexQ := exists_not_dvd_forward2 Crt i hp hQ
  have hexPQ := exists_not_dvd_forward2 Crt i hp (mul_ne_zero hP hQ)
  have hnot_P : ¬ (MvPolynomial.C (p.map (algebraMap L SeedField)) : RawSource2) ^ (poleOrd2 Crt i p P + 1) ∣
      forward2Gen (D.block i) (singleLift i Crt) P := by
    unfold poleOrd2; rw [dif_pos hexP]; simpa [map_pow] using Nat.find_spec hexP
  have hnot_Q : ¬ (MvPolynomial.C (p.map (algebraMap L SeedField)) : RawSource2) ^ (poleOrd2 Crt i p Q + 1) ∣
      forward2Gen (D.block i) (singleLift i Crt) Q := by
    unfold poleOrd2; rw [dif_pos hexQ]; simpa [map_pow] using Nat.find_spec hexQ
  have hnot_PQ : ¬ (MvPolynomial.C (p.map (algebraMap L SeedField)) : RawSource2) ^
      (poleOrd2 Crt i p P + poleOrd2 Crt i p Q + 1) ∣
      forward2Gen (D.block i) (singleLift i Crt) (P * Q) := by
    intro hbad
    rw [map_mul] at hbad
    obtain ⟨uP, huP⟩ := by simpa [map_pow] using pow_dvd_forward2_of_le_poleOrd2 Crt i p P le_rfl
    obtain ⟨uQ, huQ⟩ := by simpa [map_pow] using pow_dvd_forward2_of_le_poleOrd2 Crt i p Q le_rfl
    rw [huP, huQ] at hbad
    obtain ⟨w, hw⟩ := hbad
    have hmul : (MvPolynomial.C (p.map (algebraMap L SeedField)) : RawSource2) ^
        (poleOrd2 Crt i p P + poleOrd2 Crt i p Q) * (uP * uQ) =
        (MvPolynomial.C (p.map (algebraMap L SeedField)) : RawSource2) ^
        (poleOrd2 Crt i p P + poleOrd2 Crt i p Q) *
        (MvPolynomial.C (p.map (algebraMap L SeedField)) * w) := by
      calc _ = (MvPolynomial.C (p.map (algebraMap L SeedField)) : RawSource2) ^ poleOrd2 Crt i p P * uP *
              ((MvPolynomial.C (p.map (algebraMap L SeedField)) : RawSource2) ^ poleOrd2 Crt i p Q * uQ) := by
            rw [pow_add]; ring
        _ = _ := by rw [hw, pow_succ]; ring
    have heq := mul_left_cancel₀ (pow_ne_zero _ hpr.ne_zero) hmul
    rcases hpr.dvd_or_dvd ⟨w, heq⟩ with hP' | hQ'
    · apply hnot_P; rw [huP, pow_succ]; exact mul_dvd_mul_left _ hP'
    · apply hnot_Q; rw [huQ, pow_succ]; exact mul_dvd_mul_left _ hQ'
  have hge : poleOrd2 Crt i p P + poleOrd2 Crt i p Q ≤ poleOrd2 Crt i p (P * Q) := by
    have hpq_eq : poleOrd2 Crt i p (P * Q) = Nat.find hexPQ := by unfold poleOrd2; rw [dif_pos hexPQ]
    rw [hpq_eq]
    by_contra hlt; push Not at hlt
    have hbad := Nat.find_spec hexPQ
    have hle_exp : Nat.find hexPQ + 1 ≤ poleOrd2 Crt i p P + poleOrd2 Crt i p Q := by omega
    have hstep : (MvPolynomial.C (p.map (algebraMap L SeedField)) : RawSource2) ^ (Nat.find hexPQ + 1) ∣
        (MvPolynomial.C (p.map (algebraMap L SeedField)) : RawSource2) ^ (poleOrd2 Crt i p P + poleOrd2 Crt i p Q) :=
      pow_dvd_pow _ hle_exp
    have hres := hstep.trans hdvd_pow
    exact hbad (by rwa [map_pow])
  have hle : poleOrd2 Crt i p (P * Q) ≤ poleOrd2 Crt i p P + poleOrd2 Crt i p Q := by
    have hpq_eq : poleOrd2 Crt i p (P * Q) = Nat.find hexPQ := by unfold poleOrd2; rw [dif_pos hexPQ]
    rw [hpq_eq]
    have hnot' : ¬ (MvPolynomial.C (Polynomial.map (algebraMap L SeedField) p ^ (poleOrd2 Crt i p P + poleOrd2 Crt i p Q + 1)) : RawSource2) ∣
        forward2Gen (D.block i) (singleLift i Crt) (P * Q) := by rwa [map_pow]
    exact Nat.find_min' hexPQ hnot'
  exact le_antisymm hle hge

lemma poleOrd2_ge_of_dvd {h : ℕ} {D : PoleData h} (Crt : CRTLift D)
    (i : Fin 2) {p : Polynomial L} (hp : Irreducible p) {Q : Source2} (hQ : Q ≠ 0) {m : ℕ}
    (hdvd : (MvPolynomial.C ((p.map (algebraMap L SeedField)) ^ m) : RawSource2) ∣
      forward2Gen (D.block i) (singleLift i Crt) Q) :
    m ≤ poleOrd2 Crt i p Q := by
  have hex := exists_not_dvd_forward2 Crt i hp hQ
  unfold poleOrd2; rw [dif_pos hex]
  by_contra hlt; push Not at hlt
  have hbad := Nat.find_spec hex
  have hle_m : Nat.find hex + 1 ≤ m := by omega
  have hpow : (MvPolynomial.C ((p.map (algebraMap L SeedField)) ^ (Nat.find hex + 1)) : RawSource2) ∣
      (MvPolynomial.C ((p.map (algebraMap L SeedField)) ^ m) : RawSource2) := by
    rw [map_pow, map_pow]; exact pow_dvd_pow _ hle_m
  exact hbad (hpow.trans hdvd)

/-- `∂_{y₂}` drops `poleOrd2 Crt i p` by at most `multiplicity p (D.block i)`. -/
theorem poleOrd2_pderiv2_ge {h : ℕ} {D : PoleData h} (Crt : CRTLift D)
    (i : Fin 2) {p : Polynomial L} (hp : Irreducible p) {Q : Source2}
    (hQ2 : MvPolynomial.pderiv 2 Q ≠ 0) :
    poleOrd2 Crt i p Q - multiplicity p (D.block i) ≤ poleOrd2 Crt i p (MvPolynomial.pderiv 2 Q) := by
  set m := poleOrd2 Crt i p Q
  set a := multiplicity p (D.block i)
  by_cases hma : m ≤ a
  · omega
  push Not at hma
  have hpr : Prime (MvPolynomial.C (p.map (algebraMap L SeedField)) : RawSource2) := prime_embed_rawSource2 hp
  have hdvd_m : (MvPolynomial.C (p.map (algebraMap L SeedField)) : RawSource2) ^ m ∣
      forward2Gen (D.block i) (singleLift i Crt) Q := by
    simpa [map_pow] using pow_dvd_forward2_of_le_poleOrd2 Crt i p Q le_rfl
  obtain ⟨u, hu⟩ := hdvd_m
  have hder : (MvPolynomial.C (p.map (algebraMap L SeedField)) : RawSource2) ^ m ∣
      MvPolynomial.C ((D.block i).map (algebraMap L SeedField)) *
        forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.pderiv 2 Q) := by
    rw [← pderiv2_forward2Gen, hu, Derivation.leibniz, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_C, mul_zero, smul_zero, smul_eq_mul, add_zero]
    exact dvd_mul_right _ _
  have hblk_fac : ∃ B : Polynomial L, D.block i = p ^ a * B ∧ ¬ p ∣ B := by
    have hfin : FiniteMultiplicity p (D.block i) :=
      FiniteMultiplicity.of_not_isUnit hp.not_isUnit (D.monic i).ne_zero
    obtain ⟨B, hB⟩ := pow_multiplicity_dvd p (D.block i)
    refine ⟨B, hB, fun hpd => ?_⟩
    obtain ⟨B', hB'⟩ := hpd
    have : p ^ (a + 1) ∣ D.block i := ⟨B', by rw [hB, hB', pow_succ]; ring⟩
    exact hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self a) this
  obtain ⟨B, hB, hpB⟩ := hblk_fac
  have hB_ndvd : ¬ (MvPolynomial.C (p.map (algebraMap L SeedField)) : RawSource2) ∣
      MvPolynomial.C (B.map (algebraMap L SeedField)) := by
    intro hd
    obtain ⟨q, hq⟩ := hd
    have hpd : p.map (algebraMap L SeedField) ∣ B.map (algebraMap L SeedField) := by
      refine ⟨q.coeff 0, ?_⟩
      have := congrArg (fun g : RawSource2 => g.coeff 0) hq
      simpa [MvPolynomial.coeff_C_mul] using this
    -- Use `modByMonic` to descend divisibility from `SeedField[X]` to `L[X]`!
    have hpm : p ∣ B := by
      obtain ⟨r, hr⟩ := hpd
      have hne_u : ∃ qL : Polynomial L, B = p * qL := by
        -- Normalize `p` to monic `c⁻¹ * p`!
        let c := p.leadingCoeff
        have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp.ne_zero
        let pm := Polynomial.C c⁻¹ * p
        have hpm_monic : pm.Monic := by
          rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
            inv_mul_cancel₀ hc]
        have hrem_zero : (B %ₘ pm).map (algebraMap L SeedField) = 0 := by
          rw [Polynomial.map_modByMonic _ hpm_monic]
          have hd_pm : pm.map (algebraMap L SeedField) ∣ B.map (algebraMap L SeedField) := by
            refine ⟨Polynomial.C (algebraMap L SeedField c) * r, ?_⟩
            rw [hr]; dsimp only [pm]; rw [Polynomial.map_mul, Polynomial.map_C]
            calc p.map (algebraMap L SeedField) * r
                = Polynomial.C (algebraMap L SeedField c⁻¹ * algebraMap L SeedField c) *
                    (p.map (algebraMap L SeedField) * r) := by
                  rw [← map_mul, inv_mul_cancel₀ hc, map_one, map_one, one_mul]
              _ = _ := by rw [map_mul]; ring
          exact (Polynomial.modByMonic_eq_zero_iff_dvd (hpm_monic.map _)).mpr hd_pm
        have hrem_L : B %ₘ pm = 0 :=
          Polynomial.map_injective _ (algebraMap L SeedField).injective (by simpa using hrem_zero)
        obtain ⟨qL, hqL⟩ := (Polynomial.modByMonic_eq_zero_iff_dvd hpm_monic).mp hrem_L
        exact ⟨Polynomial.C c⁻¹ * qL, by rw [hqL]; dsimp only [pm]; ring⟩
      exact hne_u
    exact hpB hpm
  have hcancel : (MvPolynomial.C (p.map (algebraMap L SeedField)) : RawSource2) ^ (m - a) ∣
      MvPolynomial.C (B.map (algebraMap L SeedField)) *
        forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.pderiv 2 Q) := by
    obtain ⟨w, hw⟩ := hder
    have hD_eq : MvPolynomial.C ((D.block i).map (algebraMap L SeedField)) =
        (MvPolynomial.C (p.map (algebraMap L SeedField)) : RawSource2) ^ a *
          MvPolynomial.C (B.map (algebraMap L SeedField)) := by
      rw [hB, Polynomial.map_mul, Polynomial.map_pow, map_mul, map_pow]
    rw [hD_eq, mul_assoc] at hw
    have hm_split : (MvPolynomial.C (p.map (algebraMap L SeedField)) : RawSource2) ^ m =
        (MvPolynomial.C (p.map (algebraMap L SeedField)) : RawSource2) ^ a *
          (MvPolynomial.C (p.map (algebraMap L SeedField)) : RawSource2) ^ (m - a) := by
      rw [← pow_add, Nat.add_sub_cancel' hma.le]
    rw [hm_split, mul_assoc] at hw
    exact ⟨w, mul_left_cancel₀ (pow_ne_zero a hpr.ne_zero) hw⟩
  have hres : (MvPolynomial.C (p.map (algebraMap L SeedField)) : RawSource2) ^ (m - a) ∣
      forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.pderiv 2 Q) := by
    have hcop : IsCoprime (MvPolynomial.C (p.map (algebraMap L SeedField)) : RawSource2)
        (MvPolynomial.C (B.map (algebraMap L SeedField))) := by
      have hpL : IsCoprime p B := (Irreducible.coprime_iff_not_dvd hp).mpr hpB
      obtain ⟨u, v, huv⟩ := hpL
      refine ⟨MvPolynomial.C (u.map (algebraMap L SeedField)),
        MvPolynomial.C (v.map (algebraMap L SeedField)), ?_⟩
      rw [← map_mul, ← map_mul, ← map_add, ← Polynomial.map_mul, ← Polynomial.map_mul,
        ← Polynomial.map_add, huv, Polynomial.map_one, map_one]
    exact (hcop.pow_left (m := m - a)).dvd_of_dvd_mul_left hcancel
  exact poleOrd2_ge_of_dvd Crt i hp hQ2 (by simpa [map_pow] using hres)

/-! ### 4. Pole Descent, `excess2`, Dichotomy, and Static Excess Product Bound -/

/-- Exact pole descent from `poleOrd2` to `evalAt2`:
if `m ≤ poleOrd2 Crt i p Q`, `MarkResidues D z S`, and `(Crt.denominator i).eval (seedPair z i) ≠ 0`,
then `p ^ m ∣ evalAt2 Q z S` in `Polynomial L`. -/
theorem dvd_evalAt2_of_poleOrd2 {h : ℕ} {D : PoleData h} (Crt : CRTLift D)
    (i : Fin 2) {p : Polynomial L} (hp : Irreducible p)
    {Q : Source2} {m : ℕ} (hm : m ≤ poleOrd2 Crt i p Q)
    {z : K} {S : Polynomial K}
    (hres : MarkResidues D z S)
    (hdvd_den : (Crt.denominator i).eval (seedPair z i) ≠ 0) :
    p ^ m ∣ evalAt2 Q z S := by
  classical
  -- Mirror `Plucker25P.lean:2575-2879` with monic normalizer `pm` of `p`!
  let evSingle : Polynomial L :=
    ((Crt.denominator i).eval (seedPair z i))⁻¹ •
      (Crt.numerator i).map (Polynomial.evalRingHom (seedPair z i))
  have hcop : IsCoprime (residueAt D i (seedPair z i)) (D.block i) := (hres i).1
  have hcong : D.block i ∣ liftPoly S - evSingle := by
    have hcr := Crt.congruence i
    have hcr' : D.block i ∣
        residueAt D i (seedPair z i) * (Crt.numerator i).map (Polynomial.evalRingHom (seedPair z i)) +
          Polynomial.C ((Crt.denominator i).eval (seedPair z i) * seedPair z i) * D.offset i := by
      obtain ⟨q, hq⟩ := hcr
      refine ⟨q.map (Polynomial.evalRingHom (seedPair z i)), ?_⟩
      have h1 := congrArg (Polynomial.map (Polynomial.evalRingHom (seedPair z i))) hq
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map, Polynomial.map_C] at h1
      have hfix : (Polynomial.evalRingHom (seedPair z i)).comp Polynomial.C = RingHom.id L := by
        ext a; simp
      simpa [residueAt, hfix] using h1
    have hscaled : D.block i ∣ residueAt D i (seedPair z i) *
        (Polynomial.C ((Crt.denominator i).eval (seedPair z i)) * liftPoly S -
          (Crt.numerator i).map (Polynomial.evalRingHom (seedPair z i))) := by
      have hi := (hres i).2
      have hmul := dvd_mul_of_dvd_right hi (Polynomial.C ((Crt.denominator i).eval (seedPair z i)))
      have hsub := dvd_sub hmul hcr'
      have hring : residueAt D i (seedPair z i) *
          (Polynomial.C ((Crt.denominator i).eval (seedPair z i)) * liftPoly S -
            (Crt.numerator i).map (Polynomial.evalRingHom (seedPair z i))) =
          Polynomial.C ((Crt.denominator i).eval (seedPair z i)) *
            (residueAt D i (seedPair z i) * liftPoly S + Polynomial.C (seedPair z i) * D.offset i) -
          (residueAt D i (seedPair z i) * (Crt.numerator i).map (Polynomial.evalRingHom (seedPair z i)) +
            Polynomial.C ((Crt.denominator i).eval (seedPair z i) * seedPair z i) * D.offset i) := by
        rw [map_mul]; ring
      rw [hring]; exact hsub
    have hmuli := hcop.symm.dvd_of_dvd_mul_left hscaled
    have hinv := dvd_mul_of_dvd_right hmuli (Polynomial.C ((Crt.denominator i).eval (seedPair z i))⁻¹)
    have heq : liftPoly S - evSingle =
        Polynomial.C ((Crt.denominator i).eval (seedPair z i))⁻¹ *
          (Polynomial.C ((Crt.denominator i).eval (seedPair z i)) * liftPoly S -
            (Crt.numerator i).map (Polynomial.evalRingHom (seedPair z i))) := by
      dsimp only [evSingle]
      rw [Polynomial.smul_eq_C_mul, mul_sub, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hdvd_den,
        map_one, one_mul]
    rw [heq]; exact hinv
  obtain ⟨qS, hqS⟩ := hcong
  have hsL : liftPoly S = D.block i * qS + evSingle := by rw [← hqS, sub_add_cancel]
  -- Local ring `Rz` of fractions in `SeedField` regular at `seedPair z`.
  let Rz : Subring SeedField :=
    { carrier := {x | ∃ a b : SeedPoly, evalSeedAt z b ≠ 0 ∧
        x = algebraMap SeedPoly SeedField a / algebraMap SeedPoly SeedField b}
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        exact ⟨a₁ * a₂, b₁ * b₂, by rw [map_mul]; exact mul_ne_zero hb₁ hb₂,
          by rw [map_mul, map_mul]; ring⟩
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        have hb₁' : algebraMap SeedPoly SeedField b₁ ≠ 0 := fun h =>
          hb₁ (by have := IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm); simp [this])
        have hb₂' : algebraMap SeedPoly SeedField b₂ ≠ 0 := fun h =>
          hb₂ (by have := IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm); simp [this])
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, by rw [map_mul]; exact mul_ne_zero hb₁ hb₂, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul]; field_simp [hb₁', hb₂']
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      neg_mem' := by
        rintro _ ⟨a, b, hb, rfl⟩
        exact ⟨-a, b, hb, by rw [map_neg, neg_div]⟩ }
  have hspec_wd (a₁ b₁ a₂ b₂ : SeedPoly) (hb₁ : evalSeedAt z b₁ ≠ 0) (hb₂ : evalSeedAt z b₂ ≠ 0)
      (heq : algebraMap SeedPoly SeedField a₁ / algebraMap SeedPoly SeedField b₁ =
        algebraMap SeedPoly SeedField a₂ / algebraMap SeedPoly SeedField b₂) :
      evalSeedAt z a₁ / evalSeedAt z b₁ = evalSeedAt z a₂ / evalSeedAt z b₂ := by
    have hb₁' : algebraMap SeedPoly SeedField b₁ ≠ 0 := fun h =>
      hb₁ (by have := IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm); simp [this])
    have hb₂' : algebraMap SeedPoly SeedField b₂ ≠ 0 := fun h =>
      hb₂ (by have := IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm); simp [this])
    have hmul : algebraMap SeedPoly SeedField (a₁ * b₂) = algebraMap SeedPoly SeedField (a₂ * b₁) := by
      rw [map_mul, map_mul]; exact (div_eq_div_iff hb₁' hb₂').mp heq
    have hpoly : a₁ * b₂ = a₂ * b₁ := IsFractionRing.injective SeedPoly SeedField hmul
    have hev : evalSeedAt z a₁ * evalSeedAt z b₂ = evalSeedAt z a₂ * evalSeedAt z b₁ := by
      simpa [map_mul] using congrArg (evalSeedAt z) hpoly
    exact (div_eq_div_iff hb₁ hb₂).mpr hev
  let specZ : Rz →+* L :=
    { toFun := fun x => evalSeedAt z x.2.choose / evalSeedAt z x.2.choose_spec.choose
      map_one' := by
        simpa using hspec_wd _ _ 1 1 (one_mem Rz).choose_spec.choose_spec.1 (by simp)
          ((one_mem Rz).choose_spec.choose_spec.2.symm.trans (by simp))
      map_mul' := fun x y => by
        have h := hspec_wd _ _ (x.2.choose * y.2.choose)
          (x.2.choose_spec.choose * y.2.choose_spec.choose)
          (mul_mem x.2 y.2).choose_spec.choose_spec.1
          (by rw [map_mul]; exact mul_ne_zero x.2.choose_spec.choose_spec.1 y.2.choose_spec.choose_spec.1)
          ((mul_mem x.2 y.2).choose_spec.choose_spec.2.symm.trans (by
            have hx := x.2.choose_spec.choose_spec.2
            have hy := y.2.choose_spec.choose_spec.2
            calc (x : SeedField) * (y : SeedField)
                = (algebraMap SeedPoly SeedField x.2.choose / algebraMap SeedPoly SeedField x.2.choose_spec.choose) *
                  (algebraMap SeedPoly SeedField y.2.choose / algebraMap SeedPoly SeedField y.2.choose_spec.choose) :=
                    congrArg₂ (· * ·) hx hy
              _ = _ := by rw [map_mul, map_mul]; ring))
        simpa [map_mul, div_mul_div_comm] using h
      map_zero' := by
        simpa using hspec_wd _ _ 0 1 (zero_mem Rz).choose_spec.choose_spec.1 (by simp)
          ((zero_mem Rz).choose_spec.choose_spec.2.symm.trans (by simp))
      map_add' := fun x y => by
        have hb₁ := x.2.choose_spec.choose_spec.1
        have hb₂ := y.2.choose_spec.choose_spec.1
        have hb₁' : algebraMap SeedPoly SeedField x.2.choose_spec.choose ≠ 0 := fun h =>
          hb₁ (by have := IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm); simp [this])
        have hb₂' : algebraMap SeedPoly SeedField y.2.choose_spec.choose ≠ 0 := fun h =>
          hb₂ (by have := IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm); simp [this])
        have h := hspec_wd _ _
          (x.2.choose * y.2.choose_spec.choose + y.2.choose * x.2.choose_spec.choose)
          (x.2.choose_spec.choose * y.2.choose_spec.choose)
          (add_mem x.2 y.2).choose_spec.choose_spec.1
          (by rw [map_mul]; exact mul_ne_zero hb₁ hb₂)
          ((add_mem x.2 y.2).choose_spec.choose_spec.2.symm.trans (by
            have hx := x.2.choose_spec.choose_spec.2
            have hy := y.2.choose_spec.choose_spec.2
            calc (x : SeedField) + (y : SeedField)
                = (algebraMap SeedPoly SeedField x.2.choose / algebraMap SeedPoly SeedField x.2.choose_spec.choose) +
                  (algebraMap SeedPoly SeedField y.2.choose / algebraMap SeedPoly SeedField y.2.choose_spec.choose) :=
                    congrArg₂ (· + ·) hx hy
              _ = _ := by rw [map_add, map_mul, map_mul, map_mul]; field_simp [hb₁', hb₂']))
        rw [h, map_add, map_mul, map_mul, map_mul]; field_simp [hb₁, hb₂] }
  let toRzSeed : SeedPoly →+* Rz :=
    { toFun := fun a => ⟨algebraMap SeedPoly SeedField a, ⟨a, 1, by simp, by simp⟩⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := fun _ _ => by apply Subtype.ext; simp
      map_zero' := by apply Subtype.ext; simp
      map_add' := fun _ _ => by apply Subtype.ext; simp }
  let toRzL : L →+* Rz := toRzSeed.comp MvPolynomial.C
  have hspec_alg (a : SeedPoly) : specZ (toRzSeed a) = evalSeedAt z a := by
    have h := hspec_wd _ _ a 1 (toRzSeed a).2.choose_spec.choose_spec.1 (by simp)
      ((toRzSeed a).2.choose_spec.choose_spec.2.symm.trans (by simp [toRzSeed]))
    change evalSeedAt z _ / evalSeedAt z _ = evalSeedAt z a
    simpa using h
  have hspec_L (c : L) : specZ (toRzL c) = c := by
    simpa [toRzL, evalSeedAt] using hspec_alg (MvPolynomial.C c)
  have hden_mem : (seedInField i (Crt.denominator i))⁻¹ ∈ Rz := by
    refine ⟨1, (Crt.denominator i).eval₂ MvPolynomial.C (MvPolynomial.X i), ?_, ?_⟩
    · rw [evalSeedAt, Polynomial.hom_eval₂]
      have h1 : (MvPolynomial.aeval (seedPair z)).toRingHom.comp MvPolynomial.C = RingHom.id L := by
        ext c; simp
      have h2 : (MvPolynomial.aeval (seedPair z)).toRingHom (MvPolynomial.X i : SeedPoly) = seedPair z i := by
        simp
      rw [h1, h2]; exact hdvd_den
    · rw [map_one, one_div]; congr 1
      rw [seedInField, Polynomial.aeval_def, Polynomial.hom_eval₂]
      have hcomp : (algebraMap SeedPoly SeedField).comp MvPolynomial.C = algebraMap L SeedField := by
        ext c; exact (IsScalarTower.algebraMap_apply L SeedPoly SeedField c).symm
      rw [hcomp]
  let HRz : Polynomial Rz := (D.block i).map toRzL
  let liftRz : Polynomial Rz :=
    (⟨(seedInField i (Crt.denominator i))⁻¹, hden_mem⟩ : Rz) •
      (Crt.numerator i).map (Polynomial.eval₂RingHom toRzL (toRzSeed (MvPolynomial.X i)))
  have hHRz_map : HRz.map Rz.subtype = (D.block i).map (algebraMap L SeedField) := by
    rw [Polynomial.map_map]
    apply congrArg (fun φ : L →+* SeedField => (D.block i).map φ)
    ext c; exact (IsScalarTower.algebraMap_apply L SeedPoly SeedField c).symm
  have hHRz_spec : HRz.map specZ = D.block i := by
    rw [Polynomial.map_map, show specZ.comp toRzL = RingHom.id L from RingHom.ext hspec_L, Polynomial.map_id]
  have hliftRz_map : liftRz.map Rz.subtype = singleLift i Crt := by
    simp only [liftRz, singleLift, Polynomial.map_smul, Polynomial.map_map]
    congr 1
    exact congrArg (fun φ : Polynomial L →+* SeedField => (Crt.numerator i).map φ) (RingHom.ext fun f => by
      change Rz.subtype (f.eval₂ toRzL (toRzSeed (MvPolynomial.X i))) = seedInField i f
      rw [Polynomial.hom_eval₂, seedInField, Polynomial.aeval_def]; rfl)
  have hliftRz_spec : liftRz.map specZ = evSingle := by
    simp only [liftRz, evSingle, Polynomial.map_smul, Polynomial.map_map]
    congr 1
    · have hsf : seedInField i (Crt.denominator i) =
          algebraMap SeedPoly SeedField ((Crt.denominator i).eval₂ MvPolynomial.C (MvPolynomial.X i)) := by
        rw [seedInField, Polynomial.aeval_def, Polynomial.hom_eval₂]
        have hcomp : (algebraMap SeedPoly SeedField).comp MvPolynomial.C = algebraMap L SeedField := by
          ext c; exact (IsScalarTower.algebraMap_apply L SeedPoly SeedField c).symm
        rw [hcomp]
      have hev : evalSeedAt z ((Crt.denominator i).eval₂ MvPolynomial.C (MvPolynomial.X i)) =
          (Crt.denominator i).eval (seedPair z i) := by
        rw [evalSeedAt, Polynomial.hom_eval₂]
        have h1 : (MvPolynomial.aeval (seedPair z)).toRingHom.comp MvPolynomial.C = RingHom.id L := by
          ext c; simp
        have h2 : (MvPolynomial.aeval (seedPair z)).toRingHom (MvPolynomial.X i : SeedPoly) = seedPair z i := by
          simp
        rw [h1, h2]; rfl
      have h1 := hspec_wd _ _ 1 ((Crt.denominator i).eval₂ MvPolynomial.C (MvPolynomial.X i))
        hden_mem.choose_spec.choose_spec.1 (by rw [hev]; exact hdvd_den)
        (hden_mem.choose_spec.choose_spec.2.symm.trans (by rw [hsf, map_one, one_div]))
      change evalSeedAt z _ / evalSeedAt z _ = _
      simpa [hev] using h1
    · exact congrArg (fun φ : Polynomial L →+* L => (Crt.numerator i).map φ) (RingHom.ext fun f => by
        change specZ (f.eval₂ toRzL (toRzSeed (MvPolynomial.X i))) = f.eval (seedPair z i)
        rw [Polynomial.hom_eval₂]
        have h1 : specZ.comp toRzL = RingHom.id L := RingHom.ext hspec_L
        have h2 : specZ (toRzSeed (MvPolynomial.X i)) = seedPair z i := by
          simpa [toRzSeed, evalSeedAt] using hspec_alg (MvPolynomial.X i)
        rw [h1, h2]; rfl)
  let PRz : MvPolynomial (Fin 3) (Polynomial Rz) :=
    Koala6971.Order2.forward2Raw HRz liftRz (MvPolynomial.map (Polynomial.mapRingHom toRzSeed) Q)
  have hPRz_map : MvPolynomial.map (Polynomial.mapRingHom Rz.subtype) PRz =
      forward2Gen (D.block i) (singleLift i Crt) Q := by
    have hhom : ((MvPolynomial.map (Polynomial.mapRingHom Rz.subtype)).comp
          ((Koala6971.Order2.forward2Raw HRz liftRz).toRingHom.comp
            (MvPolynomial.map (Polynomial.mapRingHom toRzSeed)))) =
        (forward2Gen (D.block i) (singleLift i Crt)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro f
        rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_C]
        change MvPolynomial.map (Polynomial.mapRingHom Rz.subtype)
            (Koala6971.Order2.forward2Raw HRz liftRz (MvPolynomial.C ((Polynomial.mapRingHom toRzSeed) f))) =
          forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.C f)
        have h1 : Koala6971.Order2.forward2Raw HRz liftRz (MvPolynomial.C ((Polynomial.mapRingHom toRzSeed) f)) =
            MvPolynomial.C ((Polynomial.mapRingHom toRzSeed) f) := by
          unfold Koala6971.Order2.forward2Raw; rw [MvPolynomial.aeval_C]; rfl
        have h2 : forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.C f) =
            MvPolynomial.C (f.map (algebraMap SeedPoly SeedField)) := by
          change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C f) = _; rw [MvPolynomial.eval₂Hom_C]; rfl
        rw [h1, h2, MvPolynomial.map_C]
        exact congrArg MvPolynomial.C (by
          change (f.map toRzSeed).map Rz.subtype = f.map (algebraMap SeedPoly SeedField)
          rw [Polynomial.map_map]
          exact congrArg (fun φ : SeedPoly →+* SeedField => f.map φ) (RingHom.ext fun _ => rfl))
      · intro j
        rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_X]
        change MvPolynomial.map (Polynomial.mapRingHom Rz.subtype)
            (Koala6971.Order2.forward2Raw HRz liftRz (MvPolynomial.X j)) =
          forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.X j)
        fin_cases j
        · change MvPolynomial.map (Polynomial.mapRingHom Rz.subtype)
              (Koala6971.Order2.forward2Raw HRz liftRz (MvPolynomial.X 0)) =
            forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.X 0)
          have h1 : Koala6971.Order2.forward2Raw HRz liftRz (MvPolynomial.X 0) =
              MvPolynomial.C HRz * MvPolynomial.X 0 + MvPolynomial.C liftRz := by
            unfold Koala6971.Order2.forward2Raw; rw [MvPolynomial.aeval_X]; rfl
          have h2 : forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.X 0) =
              MvPolynomial.C ((D.block i).map (algebraMap L SeedField)) * MvPolynomial.X 0 +
                MvPolynomial.C (singleLift i Crt) := by
            change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
          rw [h1, h2, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.map_X,
            Polynomial.coe_mapRingHom, hHRz_map, hliftRz_map]
        · change MvPolynomial.map (Polynomial.mapRingHom Rz.subtype)
              (Koala6971.Order2.forward2Raw HRz liftRz (MvPolynomial.X 1)) =
            forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.X 1)
          have h1 : Koala6971.Order2.forward2Raw HRz liftRz (MvPolynomial.X 1) =
              MvPolynomial.C HRz * MvPolynomial.X 1 + MvPolynomial.C HRz.derivative * MvPolynomial.X 0 +
                MvPolynomial.C liftRz.derivative := by
            unfold Koala6971.Order2.forward2Raw; rw [MvPolynomial.aeval_X]; rfl
          have h2 : forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.X 1) =
              MvPolynomial.C ((D.block i).map (algebraMap L SeedField)) * MvPolynomial.X 1 +
                MvPolynomial.C ((D.block i).map (algebraMap L SeedField)).derivative * MvPolynomial.X 0 +
                MvPolynomial.C (singleLift i Crt).derivative := by
            change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
          rw [h1, h2, map_add, map_add, map_mul, map_mul, MvPolynomial.map_C, MvPolynomial.map_C,
            MvPolynomial.map_C, MvPolynomial.map_X, MvPolynomial.map_X, Polynomial.coe_mapRingHom,
            ← Polynomial.derivative_map, ← Polynomial.derivative_map, hHRz_map, hliftRz_map]
        · change MvPolynomial.map (Polynomial.mapRingHom Rz.subtype)
              (Koala6971.Order2.forward2Raw HRz liftRz (MvPolynomial.X 2)) =
            forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.X 2)
          have h1 : Koala6971.Order2.forward2Raw HRz liftRz (MvPolynomial.X 2) =
              MvPolynomial.C HRz * MvPolynomial.X 2 + MvPolynomial.C HRz.derivative * MvPolynomial.X 1 +
                MvPolynomial.C (hasse2 HRz) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 liftRz) := by
            unfold Koala6971.Order2.forward2Raw; rw [MvPolynomial.aeval_X]; rfl
          have h2 : forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.X 2) =
              MvPolynomial.C ((D.block i).map (algebraMap L SeedField)) * MvPolynomial.X 2 +
                MvPolynomial.C ((D.block i).map (algebraMap L SeedField)).derivative * MvPolynomial.X 1 +
                MvPolynomial.C (hasse2 ((D.block i).map (algebraMap L SeedField))) * MvPolynomial.X 0 +
                MvPolynomial.C (hasse2 (singleLift i Crt)) := by
            change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
          rw [h1, h2, map_add, map_add, map_add, map_mul, map_mul, map_mul, MvPolynomial.map_C,
            MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.map_X,
            MvPolynomial.map_X, MvPolynomial.map_X, Polynomial.coe_mapRingHom,
            ← Polynomial.derivative_map, ← Koala6971.Order2.hasse2_map,
            ← Koala6971.Order2.hasse2_map, hHRz_map, hliftRz_map]
    exact RingHom.congr_fun hhom Q
  -- Normalize `p` to monic `pm = C lc⁻¹ * p` so `modByMonic` descends from `SeedField[X]` to `Rz[X]`!
  let lc := p.leadingCoeff
  have hlc : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp.ne_zero
  let pm : Polynomial L := Polynomial.C lc⁻¹ * p
  have hpm_monic : pm.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hlc]
  let pRz : Polynomial Rz := pm.map toRzL
  have hpRz_monic : (pRz ^ m).Monic := (hpm_monic.map toRzL).pow m
  have hpRz_map : pRz.map Rz.subtype = pm.map (algebraMap L SeedField) := by
    rw [Polynomial.map_map]
    apply congrArg (fun φ : L →+* SeedField => pm.map φ)
    ext c; exact (IsScalarTower.algebraMap_apply L SeedPoly SeedField c).symm
  have hpRz_spec : pRz.map specZ = pm := by
    rw [Polynomial.map_map, show specZ.comp toRzL = RingHom.id L from RingHom.ext hspec_L, Polynomial.map_id]
  have hdvd_F : (MvPolynomial.C ((pm.map (algebraMap L SeedField)) ^ m) : RawSource2) ∣
      forward2Gen (D.block i) (singleLift i Crt) Q := by
    have h0 := pow_dvd_forward2_of_le_poleOrd2 Crt i p Q hm
    have hpm_dvd : (pm.map (algebraMap L SeedField)) ^ m ∣ (p.map (algebraMap L SeedField)) ^ m := by
      refine pow_dvd_pow_of_dvd ⟨Polynomial.C (algebraMap L SeedField lc), ?_⟩ m
      dsimp only [pm]; rw [Polynomial.map_mul, Polynomial.map_C]
      calc p.map (algebraMap L SeedField)
          = Polynomial.C (algebraMap L SeedField lc⁻¹ * algebraMap L SeedField lc) *
              p.map (algebraMap L SeedField) := by
            rw [← map_mul, inv_mul_cancel₀ hlc, map_one, map_one, one_mul]
        _ = _ := by rw [map_mul]; ring
    obtain ⟨w, hw⟩ := hpm_dvd
    have hc : (MvPolynomial.C ((pm.map (algebraMap L SeedField)) ^ m) : RawSource2) ∣
        MvPolynomial.C ((p.map (algebraMap L SeedField)) ^ m) :=
      ⟨MvPolynomial.C w, by rw [← map_mul, hw]⟩
    exact hc.trans h0
  have hdvd_Rz : MvPolynomial.C (pRz ^ m) ∣ PRz := by
    have hcoeff : ∀ e, pRz ^ m ∣ PRz.coeff e := by
      intro e
      obtain ⟨W0, hW0⟩ := hdvd_F
      have hsf : (pm.map (algebraMap L SeedField)) ^ m ∣
          (forward2Gen (D.block i) (singleLift i Crt) Q).coeff e := by
        rw [hW0, MvPolynomial.coeff_C_mul]; exact dvd_mul_right _ _
      rw [← hPRz_map, MvPolynomial.coeff_map] at hsf
      have hrem : (PRz.coeff e) %ₘ (pRz ^ m) = 0 := by
        apply Polynomial.map_injective Rz.subtype Subtype.val_injective
        rw [Polynomial.map_zero, Polynomial.map_modByMonic _ hpRz_monic, Polynomial.map_pow, hpRz_map]
        exact (Polynomial.modByMonic_eq_zero_iff_dvd ((hpm_monic.map (algebraMap L SeedField)).pow m)).mpr hsf
      exact (Polynomial.modByMonic_eq_zero_iff_dvd hpRz_monic).mp hrem
    refine ⟨∑ e ∈ PRz.support, MvPolynomial.monomial e ((PRz.coeff e) /ₘ (pRz ^ m)), ?_⟩
    apply MvPolynomial.ext; intro e
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
    split_ifs with he
    · have hd := (Polynomial.modByMonic_eq_zero_iff_dvd hpRz_monic).mpr (hcoeff e)
      have hdiv := Polynomial.modByMonic_add_div (PRz.coeff e) (pRz ^ m)
      rw [hd, zero_add] at hdiv; exact hdiv.symm
    · simp [show PRz.coeff e = 0 by simpa using he]
  let evQ : MvPolynomial (Fin 3) (Polynomial Rz) →+* Polynomial L :=
    MvPolynomial.eval₂Hom (Polynomial.mapRingHom specZ) ![qS, qS.derivative, hasse2 qS]
  have hevQ_PRz : evQ PRz = evalAt2 Q z S := by
    have hhom : evQ.comp ((Koala6971.Order2.forward2Raw HRz liftRz).toRingHom.comp
          (MvPolynomial.map (Polynomial.mapRingHom toRzSeed))) =
        MvPolynomial.eval₂Hom (Polynomial.mapRingHom (evalSeedAt z))
          ![liftPoly S, (liftPoly S).derivative, hasse2 (liftPoly S)] := by
      apply MvPolynomial.ringHom_ext
      · intro f
        rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_C]
        have h1 : Koala6971.Order2.forward2Raw HRz liftRz (MvPolynomial.C ((Polynomial.mapRingHom toRzSeed) f)) =
            MvPolynomial.C ((Polynomial.mapRingHom toRzSeed) f) := by
          unfold Koala6971.Order2.forward2Raw; rw [MvPolynomial.aeval_C]; rfl
        change evQ (Koala6971.Order2.forward2Raw HRz liftRz (MvPolynomial.C ((Polynomial.mapRingHom toRzSeed) f))) =
          MvPolynomial.eval₂Hom (Polynomial.mapRingHom (evalSeedAt z))
            ![liftPoly S, (liftPoly S).derivative, hasse2 (liftPoly S)] (MvPolynomial.C f)
        rw [h1, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C, Polynomial.coe_mapRingHom,
          Polynomial.coe_mapRingHom, Polynomial.coe_mapRingHom, Polynomial.map_map]
        exact congrArg (fun φ : SeedPoly →+* L => f.map φ) (RingHom.ext fun a => hspec_alg a)
      · intro j
        fin_cases j
        · simp [Koala6971.Order2.forward2Raw, evQ, hHRz_spec, hliftRz_spec, hsL]
        · simp [Koala6971.Order2.forward2Raw, evQ, ← Polynomial.derivative_map, hHRz_spec, hliftRz_spec, hsL,
            Polynomial.derivative_add, Polynomial.derivative_mul]; ring
        · simp [Koala6971.Order2.forward2Raw, evQ, ← Polynomial.derivative_map,
            ← Koala6971.Order2.hasse2_map, hHRz_spec, hliftRz_spec, hsL,
            Koala6971.Order2.hasse2_add, Koala6971.Order2.hasse2_mul]
    exact RingHom.congr_fun hhom Q
  rw [← hevQ_PRz]
  have hpm_res : pm ^ m ∣ evQ PRz := by
    have hd := map_dvd evQ hdvd_Rz
    simpa [evQ, Polynomial.map_pow, hpRz_spec] using hd
  have hp_dvd_pm : p ^ m ∣ pm ^ m := pow_dvd_pow_of_dvd ⟨Polynomial.C lc⁻¹, by dsimp only [pm]; ring⟩ m
  exact hp_dvd_pm.trans hpm_res

/-- Total weighted positive valuation of `Q` over physical points `A'` and pole blocks `poles`. -/
def posVal2 {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (poles : Finset (Fin 2))
    (word : I → L) (A' : Finset I) (Q : Source2) : ℕ :=
  (∑ j ∈ A', physOrd2 (nodeL j) (word j) Q) +
  ∑ i ∈ poles, ∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors (D.block i)).toFinset,
    p.natDegree * poleOrd2 Crt i p Q

/-- Exact additive excess valuation `E(Q, A') = posVal2(Q, A') - degA(k, Q)`. -/
def excess2 {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (poles : Finset (Fin 2))
    (word : I → L) (A' : Finset I) (k : ℕ) (Q : Source2) : ℤ :=
  (posVal2 Crt poles word A' Q : ℤ) - (degA k Q : ℤ)

theorem excess2_mul {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (poles : Finset (Fin 2))
    (word : I → L) (A' : Finset I) {k : ℕ} (hk : 2 ≤ k)
    {P Q : Source2} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    excess2 Crt poles word A' k (P * Q) =
      excess2 Crt poles word A' k P + excess2 Crt poles word A' k Q := by
  have hpos : posVal2 Crt poles word A' (P * Q) =
      posVal2 Crt poles word A' P + posVal2 Crt poles word A' Q := by
    unfold posVal2
    have h1 : ∑ j ∈ A', physOrd2 (nodeL j) (word j) (P * Q) =
        (∑ j ∈ A', physOrd2 (nodeL j) (word j) P) +
        (∑ j ∈ A', physOrd2 (nodeL j) (word j) Q) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => physOrd2_mul (nodeL j) (word j) hP hQ
    have h2 : ∑ i ∈ poles, ∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors (D.block i)).toFinset,
          p.natDegree * poleOrd2 Crt i p (P * Q) =
        (∑ i ∈ poles, ∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors (D.block i)).toFinset,
          p.natDegree * poleOrd2 Crt i p P) +
        (∑ i ∈ poles, ∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors (D.block i)).toFinset,
          p.natDegree * poleOrd2 Crt i p Q) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hirr : Irreducible p :=
        UniqueFactorizationMonoid.irreducible_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
      rw [poleOrd2_mul Crt i hirr hP hQ, mul_add]
    rw [h1, h2]; omega
  unfold excess2
  rw [hpos, degA_mul hk hP hQ]
  push_cast; ring

/-- Key lower bound: the `|poles| * h * Lpole` pole term cancels EXACTLY in `excess2`! -/
theorem excess2_ge_of_mem {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (poles : Finset (Fin 2))
    {word : I → L} {S Lpole D0 w t u A₀ A₁ k W : ℕ} (hk : 2 ≤ k)
    (A' : Finset I) {Q : Source2} (hQ : Q ≠ 0)
    (hamb : Q ∈ TriWeightedAmbient D0 w t u A₀ A₁ k W)
    (hphys : Q ∈ Koala6971.Order2.physical2 word S)
    (hpole : ∀ i ∈ poles, Q ∈ singleBlockPoleSpace Crt i Lpole 0) :
    ((S * A'.card + poles.card * h * Lpole : ℕ) : ℤ) - (W : ℤ) ≤
      excess2 Crt poles word A' k Q := by
  have h1 : S * A'.card ≤ ∑ j ∈ A', physOrd2 (nodeL j) (word j) Q := by
    calc S * A'.card = ∑ _j ∈ A', S := by simp [mul_comm]
      _ ≤ ∑ j ∈ A', physOrd2 (nodeL j) (word j) Q := Finset.sum_le_sum fun j _ =>
        physOrd2_ge_of_forall hQ (fun a e ha => by
          have := hphys j a e ha
          exact this)
  have h2 : poles.card * (h * Lpole) ≤
      ∑ i ∈ poles, ∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors (D.block i)).toFinset,
        p.natDegree * poleOrd2 Crt i p Q := by
    calc poles.card * (h * Lpole) = ∑ _i ∈ poles, h * Lpole := by simp
      _ ≤ ∑ i ∈ poles, ∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors (D.block i)).toFinset,
            p.natDegree * poleOrd2 Crt i p Q := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hblock_dvd : (MvPolynomial.C (((D.block i).map (algebraMap L SeedField)) ^ Lpole) : RawSource2) ∣
            forward2Gen (D.block i) (singleLift i Crt) Q := by
          obtain ⟨w0, hw0⟩ := hpole i hi 0 le_rfl
          rw [sourceHasse2_zero_eq] at hw0
          exact ⟨w0, by simpa [map_pow] using hw0⟩
        have hdeg_sum : ∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors (D.block i)).toFinset,
            p.natDegree * multiplicity p (D.block i) = (D.block i).natDegree := by
          have hne := (D.monic i).ne_zero
          have hassoc : Associated (UniqueFactorizationMonoid.normalizedFactors (D.block i)).prod (D.block i) :=
            UniqueFactorizationMonoid.prod_normalizedFactors hne
          have hdeg_eq : (UniqueFactorizationMonoid.normalizedFactors (D.block i)).prod.natDegree =
              (D.block i).natDegree := by
            obtain ⟨u, hu⟩ := hassoc
            have := congrArg Polynomial.natDegree hu
            rw [Polynomial.natDegree_mul (by
              intro h0; apply hne; rw [← hu, h0, zero_mul]) (u.isUnit.ne_zero),
              Polynomial.natDegree_eq_zero_of_isUnit u.isUnit, add_zero] at this
            exact this
          rw [← hdeg_eq, Polynomial.natDegree_multiset_prod _ (fun h0 => by
            have := UniqueFactorizationMonoid.irreducible_of_normalized_factor 0 h0
            exact this.ne_zero rfl)]
          rw [Finset.sum_multiset_map_count]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [mul_comm]
          congr 1
          have hmem := Multiset.mem_toFinset.mp hp
          have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor p hmem
          have hcnt : (UniqueFactorizationMonoid.normalizedFactors (D.block i)).count p =
              multiplicity p (D.block i) := by
            have hfin : FiniteMultiplicity p (D.block i) :=
              FiniteMultiplicity.of_not_isUnit hirr.not_isUnit hne
            have heq_m := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hirr hne
            have hnorm : normalize p = p :=
              UniqueFactorizationMonoid.normalize_normalized_factor p hmem
            have := congrArg ENat.toNat heq_m
            rw [hnorm] at this
            simpa [hfin.emultiplicity_eq_multiplicity] using this.symm
          exact hcnt.symm
        calc h * Lpole = (D.block i).natDegree * Lpole := by rw [D.degree i]
          _ = (∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors (D.block i)).toFinset,
                p.natDegree * multiplicity p (D.block i)) * Lpole := by rw [hdeg_sum]
          _ = ∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors (D.block i)).toFinset,
                p.natDegree * (multiplicity p (D.block i) * Lpole) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => by ring
          _ ≤ ∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors (D.block i)).toFinset,
                p.natDegree * poleOrd2 Crt i p Q := by
              refine Finset.sum_le_sum fun p hp => Nat.mul_le_mul_left _ ?_
              have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor p
                (Multiset.mem_toFinset.mp hp)
              have hd_p : p ^ (multiplicity p (D.block i) * Lpole) ∣ (D.block i) ^ Lpole := by
                rw [pow_mul]; exact pow_dvd_pow_of_dvd (pow_multiplicity_dvd p (D.block i)) Lpole
              obtain ⟨q0, hq0⟩ := hd_p
              have hc : (MvPolynomial.C ((p.map (algebraMap L SeedField)) ^ (multiplicity p (D.block i) * Lpole)) : RawSource2) ∣
                  MvPolynomial.C (((D.block i).map (algebraMap L SeedField)) ^ Lpole) :=
                ⟨MvPolynomial.C (q0.map (algebraMap L SeedField)), by
                  rw [← map_mul, ← Polynomial.map_pow, ← Polynomial.map_pow, ← Polynomial.map_mul, ← hq0]⟩
              exact poleOrd2_ge_of_dvd Crt i hirr hQ (hc.trans hblock_dvd)
  have hdeg : degA k Q ≤ W := degA_le_of_triWeighted hk hamb
  unfold excess2 posVal2
  have hmul : poles.card * h * Lpole = poles.card * (h * Lpole) := by ring
  omega

/-- Exact `∂_{y₂}` drop bound on `excess2`:
at most `A'.card - k + 2 + poles.card * h`! -/
theorem excess2_pderiv2_ge {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (poles : Finset (Fin 2))
    (word : I → L) (A' : Finset I) {k : ℕ} (hk : 2 ≤ k)
    {Q : Source2} (hQ2 : MvPolynomial.pderiv 2 Q ≠ 0) :
    excess2 Crt poles word A' k Q - ((A'.card + 2 + poles.card * h : ℕ) : ℤ) + (k : ℤ) ≤
      excess2 Crt poles word A' k (MvPolynomial.pderiv 2 Q) := by
  have h1 : (∑ j ∈ A', physOrd2 (nodeL j) (word j) Q : ℤ) - (A'.card : ℤ) ≤
      (∑ j ∈ A', physOrd2 (nodeL j) (word j) (MvPolynomial.pderiv 2 Q) : ℤ) := by
    have : ∑ j ∈ A', ((physOrd2 (nodeL j) (word j) Q : ℤ) - 1) ≤
        ∑ j ∈ A', (physOrd2 (nodeL j) (word j) (MvPolynomial.pderiv 2 Q) : ℤ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hd := physOrd2_pderiv2_ge (nodeL j) (word j) hQ2
      omega
    simpa [Finset.sum_sub_distrib] using this
  have h2 : (∑ i ∈ poles, ∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors (D.block i)).toFinset,
          p.natDegree * poleOrd2 Crt i p Q : ℤ) - (poles.card * h : ℤ) ≤
      (∑ i ∈ poles, ∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors (D.block i)).toFinset,
          p.natDegree * poleOrd2 Crt i p (MvPolynomial.pderiv 2 Q) : ℤ) := by
    have hblk : ∀ i ∈ poles,
        (∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors (D.block i)).toFinset,
          p.natDegree * poleOrd2 Crt i p Q : ℤ) - (h : ℤ) ≤
        (∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors (D.block i)).toFinset,
          p.natDegree * poleOrd2 Crt i p (MvPolynomial.pderiv 2 Q) : ℤ) := by
      intro i _
      have hdeg_sum : ∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors (D.block i)).toFinset,
          p.natDegree * multiplicity p (D.block i) = h := by
        have hne := (D.monic i).ne_zero
        have hassoc : Associated (UniqueFactorizationMonoid.normalizedFactors (D.block i)).prod (D.block i) :=
          UniqueFactorizationMonoid.prod_normalizedFactors hne
        have hdeg_eq : (UniqueFactorizationMonoid.normalizedFactors (D.block i)).prod.natDegree =
            (D.block i).natDegree := by
          obtain ⟨u, hu⟩ := hassoc
          have := congrArg Polynomial.natDegree hu
          rw [Polynomial.natDegree_mul (by
            intro h0; apply hne; rw [← hu, h0, zero_mul]) (u.isUnit.ne_zero),
            Polynomial.natDegree_eq_zero_of_isUnit u.isUnit, add_zero] at this
          exact this
        have hhd := D.degree i
        calc ∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors (D.block i)).toFinset,
              p.natDegree * multiplicity p (D.block i)
            = (UniqueFactorizationMonoid.normalizedFactors (D.block i)).prod.natDegree := by
                rw [Polynomial.natDegree_multiset_prod _ (fun h0 =>
                  (UniqueFactorizationMonoid.irreducible_of_normalized_factor 0 h0).ne_zero rfl),
                  Finset.sum_multiset_map_count]
                refine Finset.sum_congr rfl fun p hp => ?_
                rw [mul_comm]; congr 1
                have hmem := Multiset.mem_toFinset.mp hp
                have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor p hmem
                have hfin := FiniteMultiplicity.of_not_isUnit hirr.not_isUnit hne
                have heq_m := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hirr hne
                have hnorm := UniqueFactorizationMonoid.normalize_normalized_factor p hmem
                have := congrArg ENat.toNat heq_m
                rw [hnorm] at this
                simpa [hfin.emultiplicity_eq_multiplicity] using this
          _ = (D.block i).natDegree := hdeg_eq
          _ = h := hhd
      have hsum_step : ∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors (D.block i)).toFinset,
            ((p.natDegree * poleOrd2 Crt i p Q : ℤ) - (p.natDegree * multiplicity p (D.block i) : ℤ)) ≤
          ∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors (D.block i)).toFinset,
            (p.natDegree * poleOrd2 Crt i p (MvPolynomial.pderiv 2 Q) : ℤ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
        have hd := poleOrd2_pderiv2_ge Crt i hirr hQ2
        have hdZ : (poleOrd2 Crt i p Q : ℤ) - (multiplicity p (D.block i) : ℤ) ≤
            (poleOrd2 Crt i p (MvPolynomial.pderiv 2 Q) : ℤ) := by omega
        have hmul := mul_le_mul_of_nonneg_left hdZ (Int.natCast_nonneg p.natDegree)
        linarith
      rw [Finset.sum_sub_distrib] at hsum_step
      have hcast : (∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors (D.block i)).toFinset,
          (p.natDegree * multiplicity p (D.block i) : ℤ)) = (h : ℤ) := by
        exact_mod_cast hdeg_sum
      omega
    have hsum := Finset.sum_le_sum hblk
    simpa [Finset.sum_sub_distrib] using hsum
  have hdeg := degA_pderiv2_le_sub hk Q
  have hQ_ge : k - 2 ≤ degA k Q := by
    obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hQ2
    have hne_c : (MvPolynomial.pderiv 2 Q).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    rw [MvPolynomial.coeff_pderiv] at hne_c
    have hq_ne : Q.coeff (e + Finsupp.single 2 1) ≠ 0 := fun h0 => hne_c (by rw [h0, zero_mul])
    obtain ⟨a, ha⟩ := Polynomial.support_nonempty.mpr hq_ne
    obtain ⟨u, hu⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp ha)
    have hle := ambWt_le_degA (k := k) (MvPolynomial.mem_support_iff.mp hu)
    have hg : 1 ≤ grade2 (e + Finsupp.single 2 1) := by
      unfold grade2; simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true]; omega
    have hj : jetOrder2 (e + Finsupp.single 2 1) = jetOrder2 e + 2 := by
      unfold jetOrder2; simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true, Fin.reduceEq, ite_false]; omega
    have hg' : grade2 (e + Finsupp.single 2 1) = grade2 e + 1 := by
      unfold grade2; simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true, Fin.reduceEq, ite_false]; omega
    have hje : jetOrder2 e ≤ k * grade2 e := by unfold jetOrder2 grade2; nlinarith
    have hadd : k * (grade2 e + 1) = k * grade2 e + k := by ring
    have : k - 2 ≤ ambWt k (e + Finsupp.single 2 1) a := by
      unfold ambWt; rw [hg', hj, hadd]; omega
    exact this.trans hle
  unfold excess2 posVal2
  push_cast at h1 h2 ⊢
  omega

private lemma isCoprime_of_irred_not_dvd {p q : Polynomial L} (hp : Irreducible p) (hndvd : ¬ p ∣ q) :
    IsCoprime p q := by
  have hmax : (Ideal.span ({p} : Set (Polynomial L))).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hp
  have hnot : q ∉ Ideal.span ({p} : Set (Polynomial L)) := by
    simpa [Ideal.mem_span_singleton] using hndvd
  have htop : Ideal.span ({p} : Set (Polynomial L)) ⊔ Ideal.span ({q} : Set (Polynomial L)) = ⊤ := by
    by_contra hne
    have hle := hmax.eq_of_le hne le_sup_left
    have hq_mem : q ∈ Ideal.span ({p} : Set (Polynomial L)) := by
      rw [hle]; exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self q)
    exact hnot hq_mem
  have h1 : (1 : Polynomial L) ∈ Ideal.span ({p} : Set (Polynomial L)) ⊔ Ideal.span ({q} : Set (Polynomial L)) := by
    rw [htop]; trivial
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h1
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hu
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hv
  exact ⟨a, b, by rw [mul_comm a p, mul_comm b q]; exact huv⟩

private lemma isCoprime_linear_pow {x y : L} (hne : x ≠ y) (m n : ℕ) :
    IsCoprime ((Polynomial.X - Polynomial.C x) ^ m) ((Polynomial.X - Polynomial.C y) ^ n) := by
  have hd : y - x ≠ 0 := sub_ne_zero.mpr hne.symm
  have hlin : IsCoprime (Polynomial.X - Polynomial.C x) (Polynomial.X - Polynomial.C y) :=
    ⟨Polynomial.C (y - x)⁻¹, -Polynomial.C (y - x)⁻¹, by
      calc Polynomial.C (y - x)⁻¹ * (Polynomial.X - Polynomial.C x) +
              -Polynomial.C (y - x)⁻¹ * (Polynomial.X - Polynomial.C y)
          = Polynomial.C (y - x)⁻¹ * (Polynomial.C y - Polynomial.C x) := by ring
        _ = Polynomial.C ((y - x)⁻¹ * (y - x)) := by rw [← map_sub, ← map_mul]
        _ = 1 := by rw [inv_mul_cancel₀ hd, map_one]⟩
  exact hlin.pow

/-- Vanishing criterion: `excess2 > 0` implies `evalAt2 Q z S = 0` identically in `Polynomial L`! -/
theorem evalAt2_eq_zero_of_excess2_pos {h : ℕ} {D : PoleData h} (Crt : CRTLift D)
    (poles : Finset (Fin 2)) (word : I → L) (A' : Finset I) {k : ℕ} (hk : 2 ≤ k)
    {Q : Source2} {z : K} {S : Polynomial K}
    (hex : 0 < excess2 Crt poles word A' k Q)
    (hres : MarkResidues D z S)
    (hnode : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (hdvd_den : ∀ i ∈ poles, (Crt.denominator i).eval (seedPair z i) ≠ 0)
    (hdeg : (liftPoly S).natDegree ≤ k)
    (hhits : ∀ j ∈ A', (liftPoly S).eval (nodeL j) = word j) :
    evalAt2 Q z S = 0 := by
  classical
  by_contra hnz
  -- Build the coprime divisor `G_phys * G_pole` dividing `evalAt2 Q z S`!
  let fPhys : I → Polynomial L := fun j => (Polynomial.X - Polynomial.C (nodeL j)) ^ physOrd2 (nodeL j) (word j) Q
  let fPole : Fin 2 → Polynomial L := fun i =>
    ∏ p ∈ (UniqueFactorizationMonoid.normalizedFactors (D.block i)).toFinset, p ^ poleOrd2 Crt i p Q
  let Gphys : Polynomial L := ∏ j ∈ A', fPhys j
  let Gpole : Polynomial L := ∏ i ∈ poles, fPole i
  have hGphys_dvd : Gphys ∣ evalAt2 Q z S := by
    have hcop_phys : ∀ j₁ ∈ A', ∀ j₂ ∈ A', j₁ ≠ j₂ → IsCoprime (fPhys j₁) (fPhys j₂) :=
      fun j₁ _ j₂ _ hne => isCoprime_linear_pow
        (fun heq => hne (node.injective ((algebraMap K L).injective heq))) _ _
    have hdvd_phys : ∀ j ∈ A', fPhys j ∣ evalAt2 Q z S := fun j hj =>
      dvd_evalAt2_of_physOrd2 (nodeL j) (word j) Q z (hhits j hj)
    exact Finset.prod_dvd_of_coprime hcop_phys hdvd_phys
  have hfPole_dvd : ∀ i ∈ poles, fPole i ∣ evalAt2 Q z S := fun i hi => by
    refine Finset.prod_dvd_of_coprime ?_ (fun p hp => ?_)
    · intro p₁ hp₁ p₂ hp₂ hne
      have hirr₁ := UniqueFactorizationMonoid.irreducible_of_normalized_factor p₁ (Multiset.mem_toFinset.mp hp₁)
      have hirr₂ := UniqueFactorizationMonoid.irreducible_of_normalized_factor p₂ (Multiset.mem_toFinset.mp hp₂)
      have hndvd : ¬ p₁ ∣ p₂ := fun hd => by
        have hassoc := hirr₁.associated_of_dvd hirr₂ hd
        have heq_norm : normalize p₁ = normalize p₂ :=
          normalize_eq_normalize_iff.mpr (dvd_dvd_iff_associated.mpr hassoc)
        rw [UniqueFactorizationMonoid.normalize_normalized_factor p₁ (Multiset.mem_toFinset.mp hp₁),
          UniqueFactorizationMonoid.normalize_normalized_factor p₂ (Multiset.mem_toFinset.mp hp₂)] at heq_norm
        exact hne heq_norm
      have hcop : IsCoprime p₁ p₂ := isCoprime_of_irred_not_dvd hirr₁ hndvd
      exact hcop.pow
    · have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
      exact dvd_evalAt2_of_poleOrd2 Crt i hirr le_rfl hres (hdvd_den i hi)
  have hGpole_dvd : Gpole ∣ evalAt2 Q z S := by
    refine Finset.prod_dvd_of_coprime ?_ hfPole_dvd
    intro i₁ _ i₂ _ hne
    have hcop : IsCoprime (D.block i₁) (D.block i₂) := by
      fin_cases i₁ <;> fin_cases i₂
      · exact (hne rfl).elim
      · exact D.coprime
      · exact D.coprime.symm
      · exact (hne rfl).elim
    refine IsCoprime.prod_left fun p₁ hp₁ => IsCoprime.prod_right fun p₂ hp₂ => ?_
    have hd₁ : p₁ ∣ D.block i₁ :=
      (Multiset.dvd_prod (Multiset.mem_toFinset.mp hp₁)).trans
        (UniqueFactorizationMonoid.prod_normalizedFactors (D.monic i₁).ne_zero).dvd
    have hd₂ : p₂ ∣ D.block i₂ :=
      (Multiset.dvd_prod (Multiset.mem_toFinset.mp hp₂)).trans
        (UniqueFactorizationMonoid.prod_normalizedFactors (D.monic i₂).ne_zero).dvd
    exact (hcop.of_isCoprime_of_dvd_left hd₁ |>.of_isCoprime_of_dvd_right hd₂).pow
  have hcop_phys_pole : IsCoprime Gphys Gpole := by
    refine IsCoprime.prod_left fun j _ => IsCoprime.prod_right fun i _ => ?_
    refine IsCoprime.prod_right fun p hp => ?_
    have hd : p ∣ D.block i :=
      (Multiset.dvd_prod (Multiset.mem_toFinset.mp hp)).trans
        (UniqueFactorizationMonoid.prod_normalizedFactors (D.monic i).ne_zero).dvd
    have hp_ev : p.eval (nodeL j) ≠ 0 := fun h0 => by
      obtain ⟨q, hq⟩ := hd
      apply hnode i j; rw [hq, Polynomial.eval_mul, h0, zero_mul]
    have hlin_p : IsCoprime (Polynomial.X - Polynomial.C (nodeL j)) p := by
      have hpr := Polynomial.irreducible_X_sub_C (nodeL j)
      have hndvd : ¬ (Polynomial.X - Polynomial.C (nodeL j)) ∣ p := fun hdvd =>
        hp_ev (Polynomial.dvd_iff_isRoot.mp hdvd)
      exact isCoprime_of_irred_not_dvd hpr hndvd
    exact hlin_p.pow
  have hprod_dvd : Gphys * Gpole ∣ evalAt2 Q z S := hcop_phys_pole.mul_dvd hGphys_dvd hGpole_dvd
  have hdeg_Gphys : Gphys.natDegree = ∑ j ∈ A', physOrd2 (nodeL j) (word j) Q := by
    rw [Polynomial.natDegree_prod _ _ (fun j _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [fPhys, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
  have hdeg_Gpole : Gpole.natDegree =
      ∑ i ∈ poles, ∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors (D.block i)).toFinset,
        p.natDegree * poleOrd2 Crt i p Q := by
    rw [Polynomial.natDegree_prod _ _ (fun i _ =>
      Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _
        (UniqueFactorizationMonoid.irreducible_of_normalized_factor p (Multiset.mem_toFinset.mp hp)).ne_zero)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.natDegree_prod _ _ (fun p hp => pow_ne_zero _
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor p (Multiset.mem_toFinset.mp hp)).ne_zero)]
    refine Finset.sum_congr rfl fun p _ => by rw [Polynomial.natDegree_pow, mul_comm]
  have hdeg_le := Polynomial.natDegree_le_of_dvd hprod_dvd hnz
  rw [Polynomial.natDegree_mul
      (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
      (Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _
        (UniqueFactorizationMonoid.irreducible_of_normalized_factor p (Multiset.mem_toFinset.mp hp)).ne_zero),
    hdeg_Gphys, hdeg_Gpole] at hdeg_le
  have hdeg_ev : (evalAt2 Q z S).natDegree ≤ degA k Q := by
    rw [liftPoly, Polynomial.natDegree_map] at hdeg
    exact evalAt2_natDegree_le_degA hk Q z hdeg
  unfold excess2 posVal2 at hex
  omega

/-- **Core Dichotomy (`excess_dichotomy_source2`):**
If `P = R^e * H_rest` with `e ≤ e_kill`, `excess2(P) > e_kill * gap`, and `∂_{y₂} R ≠ 0`,
then for every `γ` with `MarkResidues`, non-vanishing CRT denominators, `natDegree ≤ k`,
and `hits` on `A'`:
either `evalAt2 (∂_{y₂} R) z S = 0` OR `evalAt2 H_rest z S = 0`! -/
theorem excess_dichotomy_source2 {h : ℕ} {D : PoleData h} (Crt : CRTLift D)
    (poles : Finset (Fin 2)) (word : I → L) (A' : Finset I) {k e e_kill : ℕ}
    (hk : 2 ≤ k) (hgap : k ≤ A'.card + 2 + poles.card * h)
    {R H_rest : Source2} (hR : R ≠ 0) (hH : H_rest ≠ 0) (hR2 : MvPolynomial.pderiv 2 R ≠ 0)
    (he : e ≤ e_kill)
    (hexP : (e_kill : ℤ) * (((A'.card + 2 + poles.card * h : ℕ) : ℤ) - (k : ℤ)) <
      excess2 Crt poles word A' k (R ^ e * H_rest))
    {z : K} {S : Polynomial K}
    (hres : MarkResidues D z S)
    (hnode : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (hdvd_den : ∀ i ∈ poles, (Crt.denominator i).eval (seedPair z i) ≠ 0)
    (hdeg : (liftPoly S).natDegree ≤ k)
    (hhits : ∀ j ∈ A', (liftPoly S).eval (nodeL j) = word j) :
    evalAt2 (MvPolynomial.pderiv 2 R) z S = 0 ∨ evalAt2 H_rest z S = 0 := by
  set gap : ℤ := ((A'.card + 2 + poles.card * h : ℕ) : ℤ) - (k : ℤ)
  have hgnn : 0 ≤ gap := by dsimp [gap]; omega
  have hadd_pow : ∀ n : ℕ, excess2 Crt poles word A' k (R ^ n) =
      (n : ℤ) * excess2 Crt poles word A' k R := by
    intro n; induction n with
    | zero =>
      have : excess2 Crt poles word A' k 1 = 0 := by
        have hm := excess2_mul Crt poles word A' hk one_ne_zero one_ne_zero
        rw [one_mul] at hm; omega
      simp [this]
    | succ n ih =>
      rw [pow_succ, excess2_mul Crt poles word A' hk (pow_ne_zero n hR) hR, ih]
      push_cast; ring
  have hsplit : excess2 Crt poles word A' k (R ^ e * H_rest) =
      (e : ℤ) * excess2 Crt poles word A' k R + excess2 Crt poles word A' k H_rest := by
    rw [excess2_mul Crt poles word A' hk (pow_ne_zero e hR) hH, hadd_pow e]
  by_cases hbig : gap < excess2 Crt poles word A' k R
  · left
    have hpos : 0 < excess2 Crt poles word A' k (MvPolynomial.pderiv 2 R) := by
      have hd := excess2_pderiv2_ge Crt poles word A' hk hR2
      omega
    exact evalAt2_eq_zero_of_excess2_pos Crt poles word A' hk hpos hres hnode hdvd_den hdeg hhits
  · right
    push Not at hbig
    have hle : (e : ℤ) * excess2 Crt poles word A' k R ≤ (e_kill : ℤ) * gap := by
      by_cases hRnn : 0 ≤ excess2 Crt poles word A' k R
      · exact mul_le_mul (by exact_mod_cast he) hbig hRnn (Nat.cast_nonneg _)
      · push Not at hRnn
        have : (e : ℤ) * excess2 Crt poles word A' k R ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hRnn.le
        exact this.trans (mul_nonneg (Nat.cast_nonneg _) hgnn)
    have hpos : 0 < excess2 Crt poles word A' k H_rest := by omega
    exact evalAt2_eq_zero_of_excess2_pos Crt poles word A' hk hpos hres hnode hdvd_den hdeg hhits

/-- General 1D curve-pair bound: for ANY irreducible `z`-free `R ∈ Poly4` (cap `(P_R, 0)`) and
ANY `z`-free `G ∈ Poly4` (cap `(Q, 0)`) with `R ∤ G`,
`|Γ ∩ {R = 0, G = 0}| ≤ Cstat k * M4 P_R P_R Q`. -/
theorem curve_pair_bound {u del} (M : P1.ModelAt 35193 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 151 ≤ M.overhead) (hhi : M.overhead ≤ 4040)
    {P_R Q : Cap4} (hChR : Chamber4 P_R) (hChQ : Chamber4 Q)
    (hd1 : 1 ≤ P_R.1) (ht1 : 1 ≤ P_R.2.1) (hu1 : 1 ≤ P_R.2.2.1) (hw2 : 2 ≤ P_R.2.2.2)
    (hPlt : P_R.1 < p7000)
    {R G : Poly4} (hRirr : Irreducible R) (hRcap : HasCap4 R (P_R, 0))
    (hGcap : HasCap4 G (Q, 0)) (hndvd : ¬ R ∣ G)
    {Γ_C : Finset K} (hsub : Γ_C ⊆ Γ)
    (honR : ∀ γ ∈ Γ_C, MvPolynomial.eval (staticJetPoint M F γ) R = 0)
    (honG : ∀ γ ∈ Γ_C, MvPolynomial.eval (staticJetPoint M F γ) G = 0) :
    (Γ_C.card : ℚ) ≤ (Cstat (b7000 + M.overhead.toNat) : ℚ) * (M4 P_R P_R Q : ℚ) := by
  classical
  set k := b7000 + M.overhead.toNat
  have hRZ : IsZFree R := isZFree_of_hasCap4 hRcap
  have hGZ : IsZFree G := isZFree_of_hasCap4 hGcap
  have hw1 : 1 ≤ P_R.2.2.2 := by omega
  have hCstat_nn : (0 : ℚ) ≤ (Cstat k : ℚ) := Nat.cast_nonneg _
  have hCstat_pos : (1 : ℚ) ≤ (Cstat k : ℚ) := by
    have : 4 * k ≤ Cstat k := le_max_left _ _
    have hk : 1 ≤ k := by dsimp [k, b7000]; omega
    exact_mod_cast (show 1 ≤ Cstat k by omega)
  obtain ⟨hSR_prime, hSR_dim, hSR_dimLE, _⟩ := staticSurfaceIdeal_isPrime_and_dim hRirr hRZ
  let SR := staticSurfaceIdeal R
  have hG_not_SR : G ∉ SR := by
    intro hmem
    let ev3 : Poly4 →ₐ[BaseField] Poly4 :=
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0]
    have hev3_zf : ∀ f : Poly4, IsZFree f → ev3 f = f := fun f hf => by
      conv_rhs => rw [← f.support_sum_monomial_coeff]
      conv_lhs => rw [← f.support_sum_monomial_coeff, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        Fin.prod_univ_four, hf m hm, pow_zero, mul_one]; simp [ev3]
    rw [show SR = Ideal.span {R, MvPolynomial.X 3} from rfl, Ideal.mem_span_pair] at hmem
    obtain ⟨a, b, hab⟩ := hmem
    have hdiv := congrArg ev3 hab
    rw [hev3_zf G hGZ, map_add, map_mul, map_mul, hev3_zf R hRZ,
      show ev3 (MvPolynomial.X 3) = 0 by simp [ev3], mul_zero, add_zero] at hdiv
    exact hndvd ⟨ev3 a, by rw [← hdiv, mul_comm]⟩
  let J := SR ⊔ Ideal.span {G}
  let Ts := J.minimalPrimesFinset
  have hcov : Γ_C ⊆ Ts.biUnion fun C => Γ_C.filter fun γ => C ≤ pointKer4 (staticJetPoint M F γ) := by
    intro γ hγ
    have honSR : SR ≤ pointKer4 (staticJetPoint M F γ) := by
      refine Ideal.span_le.mpr ?_
      intro f hf
      rcases hf with rfl | rfl
      · exact RingHom.mem_ker.mpr (honR γ hγ)
      · change MvPolynomial.eval (staticJetPoint M F γ) (MvPolynomial.X 3) = 0
        simp [staticJetPoint, polyJetPoint]
    have hle : J ≤ pointKer4 (staticJetPoint M F γ) :=
      sup_le honSR ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr (honG γ hγ)))
    have : (pointKer4 (staticJetPoint M F γ)).IsPrime := RingHom.ker_isPrime _
    obtain ⟨C, hCmin, hCle⟩ := Ideal.exists_minimalPrimes_le hle
    exact Finset.mem_biUnion.mpr ⟨C, Ideal.mem_minimalPrimesFinset.mpr hCmin, Finset.mem_filter.mpr ⟨hγ, hCle⟩⟩
  have hcard_le : (Γ_C.card : ℚ) ≤
      ∑ C ∈ Ts, ((Γ_C.filter fun γ => C ≤ pointKer4 (staticJetPoint M F γ)).card : ℚ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  let cs : Fin 4 → Class4 := ![(P_R, 0), (P_R, 0), (Q, 0), UClass4]
  have hcs_ch : ∀ i, Chamber4 (cs i).1 := fun i => by
    fin_cases i
    · exact hChR
    · exact hChR
    · exact hChQ
    · exact chamber4_U
  have hcs_cov : CoversCoords4 cs :=
    ⟨⟨0, hd1⟩, ⟨0, ht1, hw1, hd1⟩, ⟨0, hu1, ht1, hw1, hd1⟩, ⟨3, by simp [cs, UClass4]⟩⟩
  have hdiv := divisorBound4_poly4 hcs_cov SR {1} 2 hSR_prime (by decide) hSR_dimLE
    G (by simpa [cs] using hGcap) hG_not_SR Ts id (fun _ => (1 : ℕ)) (Set.injOn_id _)
    (fun C hC => ⟨Ideal.mem_minimalPrimesFinset.mp hC, one_le_lengthAt4 (Ideal.mem_minimalPrimesFinset.mp hC)⟩)
  have hsurf := mixedDeg4_staticSurfaceIdeal_le hcs_ch hRirr hRZ (by simpa [cs] using hRcap)
    (by simpa [cs] using hasCap4_X_3)
  have hI4_eq : (I4 (cs 0) (cs 1) (cs 2) (cs 3) : ℚ) = (M4 P_R P_R Q : ℚ) := by
    change (I4 (P_R, 0) (P_R, 0) (Q, 0) UClass4 : ℚ) = (M4 P_R P_R Q : ℚ)
    exact_mod_cast (show I4 (P_R, 0) (P_R, 0) (Q, 0) UClass4 = M4 P_R P_R Q by
      simp [I4, UClass4, M4, M4Z, cap4Z])
  have hsum_deg : ∑ C ∈ Ts, (curveDeg4 C (P_R, 0) : ℚ) ≤ (M4 P_R P_R Q : ℚ) := by
    have h1 : ∑ C ∈ Ts, ((1 : ℕ) : ℚ) * mixedDeg4 cs C {1} = ∑ C ∈ Ts, (curveDeg4 C (P_R, 0) : ℚ) := by
      refine Finset.sum_congr rfl fun C hC => ?_
      have hCm := Ideal.mem_minimalPrimesFinset.mp hC
      have hcut := natDegree_ext5_principalCut hSR_prime hG_not_SR hCm
      rw [natDegree_affineHilbertPolynomial_ext5_eq SR, hSR_dim] at hcut
      have hdimC : DimLE4 C 1 := (dimLE4_iff_hilbert_le hCm.isPrime.ne_top 1).mpr (by omega)
      rw [Nat.cast_one, one_mul, mixedDeg4_curve_eq_curveDeg4_at hdimC hcs_ch (i := 1) (by
        have hsum : (let e := Equiv.swap (0 : Fin 4) 1
            addClass4 (cs (e 1)) (addClass4 (cs (e 2)) (cs (e 3)))) =
            ((P_R.1 + Q.1, P_R.2.1 + Q.2.1, P_R.2.2.1 + Q.2.2.1, P_R.2.2.2 + Q.2.2.2), 1) := by
          dsimp only [cs, addClass4, addCap4, UClass4]
          simp [Equiv.swap_apply_def]
        rw [hsum]
        dsimp only [leClass4, leCap4, unitClass4, unitCap4]
        exact ⟨⟨by omega, by omega, by omega, by omega⟩, le_rfl⟩)]
      simp only [cs, Matrix.cons_val_one]; rfl
    simp only [id_eq] at hdiv
    rw [h1] at hdiv
    have hset : insert (2 : Fin 4) ({1} : Finset (Fin 4)) = {1, 2} := by decide
    rw [hset] at hdiv
    exact hdiv.trans (hsurf.trans (le_of_eq hI4_eq))
  refine hcard_le.trans ?_
  calc ∑ C ∈ Ts, ((Γ_C.filter fun γ => C ≤ pointKer4 (staticJetPoint M F γ)).card : ℚ)
      ≤ ∑ C ∈ Ts, (Cstat k : ℚ) * (curveDeg4 C (P_R, 0) : ℚ) := by
        refine Finset.sum_le_sum fun C hC => ?_
        have hCm := Ideal.mem_minimalPrimesFinset.mp hC
        have hcut := natDegree_ext5_principalCut hSR_prime hG_not_SR hCm
        rw [natDegree_affineHilbertPolynomial_ext5_eq SR, hSR_dim] at hcut
        have hdimC : DimLE4 C 1 := (dimLE4_iff_hilbert_le hCm.isPrime.ne_top 1).mpr (by omega)
        let Γ0 := Γ_C.filter fun γ => C ≤ pointKer4 (staticJetPoint M F γ)
        by_cases hdim0 : DimLE4 C 0
        · exfalso
          have h0 := (dimLE4_iff_hilbert_le hCm.isPrime.ne_top 0).mp hdim0
          omega
        · by_cases hemp : Γ0 = ∅
          · change (Γ0.card : ℚ) ≤ _
            rw [hemp, Finset.card_empty, Nat.cast_zero]
            exact mul_nonneg hCstat_nn (by
              have : (0 : ℚ) ≤ curveDeg4 C (P_R, 0) :=
                mixedDeg4_nonneg ![(P_R, 0), unitClass4, unitClass4, unitClass4] C {0} hdimC
              exact this)
          · obtain ⟨γ0, hγ0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
            have hdeg1 : 1 ≤ curveDeg4 C (P_R, 0) := by
              have hJ0 : 1 ≤ curveDeg4 C J0Class4 :=
                one_le_curveDeg4_J0_of_vertical hCm.isPrime hdimC hdim0 (Finset.mem_filter.mp hγ0).2 (by
                  have hX3 : MvPolynomial.X 3 ∈ C :=
                    hCm.1.2 (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
                  simpa [staticJetPoint, polyJetPoint] using hX3)
              exact hJ0.trans (curveDeg4_mono hdimC chamber4_J0 hChR (leClass4_mk hd1 ht1 hu1 hw2 le_rfl))
            exact static_curve_count_of_mem M F hlo hhi hCm.isPrime hdimC hChR hPlt hdeg1 hRirr.ne_zero
              hRcap (hCm.1.2 (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert _ _))))
              ((Finset.filter_subset _ _).trans hsub)
              (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    _ = (Cstat k : ℚ) * ∑ C ∈ Ts, (curveDeg4 C (P_R, 0) : ℚ) := (Finset.mul_sum _ _ _).symm
    _ ≤ (Cstat k : ℚ) * (M4 P_R P_R Q : ℚ) := mul_le_mul_of_nonneg_left hsum_deg hCstat_nn

/-! ### 5. Superadditivity, `excessTotal`, and `static_excess_product_count` -/

/-- Superadditivity of `J4` on `Chamber4`. -/
lemma J4_add_ge {x y : Cap4} (hx : Chamber4 x) (hy : Chamber4 y) :
    J4 x + J4 y ≤ J4 (addCap4 x y) := by
  have h1 : J4 (addCap4 x y) = M4 x x x + 3 * M4 x x y + 3 * M4 x y y + M4 y y y := by
    rw [← M4_diag, M4_add_left]
    rw [M4_symm12 x (addCap4 x y) (addCap4 x y), M4_add_left,
      M4_symm12 y (addCap4 x y) (addCap4 x y), M4_add_left]
    have hxyx : M4 x x (addCap4 x y) = M4 x x x + M4 x x y := by
      rw [M4_symm23, M4_symm12, M4_add_left, M4_symm12, M4_symm23,
        M4_symm12 y x x, M4_symm23 x y x]
    have hxyy : M4 y x (addCap4 x y) = M4 x x y + M4 x y y := by
      rw [M4_symm12, M4_symm23, M4_symm12, M4_add_left, M4_symm12, M4_symm23,
        M4_symm12 y x y, M4_symm23 x y y]
    have hyxy : M4 x y (addCap4 x y) = M4 x x y + M4 x y y := by
      rw [M4_symm12, hxyy]
    have hyyy : M4 y y (addCap4 x y) = M4 x y y + M4 y y y := by
      rw [M4_symm23, M4_symm12, M4_add_left, M4_symm12, M4_symm23,
        M4_symm12 y y y]
    rw [hxyx, hxyy, hyxy, hyyy]; ring
  rw [h1, M4_diag, M4_diag]
  have hxxy := M4_nonneg hx hx hy
  have hxyy := M4_nonneg hx hy hy
  omega

/-- Superadditivity of `M4 · · ray3` on `Chamber4`. -/
lemma M4_ray3_add_ge {x y : Cap4} (hx : Chamber4 x) (hy : Chamber4 y) :
    M4 x x ray3 + M4 y y ray3 ≤ M4 (addCap4 x y) (addCap4 x y) ray3 := by
  have h1 : M4 (addCap4 x y) (addCap4 x y) ray3 =
      M4 x x ray3 + 2 * M4 x y ray3 + M4 y y ray3 := by
    rw [M4_add_left, M4_symm12 x (addCap4 x y), M4_add_left,
      M4_symm12 y (addCap4 x y), M4_add_left, M4_symm12 y x]
    ring
  rw [h1]
  have hxy := M4_nonneg hx hy chamber4_ray3
  omega

lemma chamber4_addCap4 {x y : Cap4} (hx : Chamber4 x) (hy : Chamber4 y) :
    Chamber4 (addCap4 x y) := by
  rcases x with ⟨d₁, t₁, u₁, w₁⟩; rcases y with ⟨d₂, t₂, u₂, w₂⟩
  change u₁ ≤ t₁ ∧ t₁ ≤ d₁ ∧ max t₁ (2 * u₁) ≤ w₁ ∧ w₁ ≤ t₁ + u₁ at hx
  change u₂ ≤ t₂ ∧ t₂ ≤ d₂ ∧ max t₂ (2 * u₂) ≤ w₂ ∧ w₂ ≤ t₂ + u₂ at hy
  change u₁ + u₂ ≤ t₁ + t₂ ∧ t₁ + t₂ ≤ d₁ + d₂ ∧
    max (t₁ + t₂) (2 * (u₁ + u₂)) ≤ w₁ + w₂ ∧ w₁ + w₂ ≤ (t₁ + t₂) + (u₁ + u₂)
  refine ⟨by omega, by omega, max_le (by omega) (by omega), by omega⟩

private local instance : Std.Commutative addCap4 where
  comm x y := by
    rcases x with ⟨d₁, t₁, u₁, w₁⟩; rcases y with ⟨d₂, t₂, u₂, w₂⟩
    simp [addCap4, Nat.add_comm]

private local instance : Std.Associative addCap4 where
  assoc x y z := by
    rcases x with ⟨d₁, t₁, u₁, w₁⟩; rcases y with ⟨d₂, t₂, u₂, w₂⟩; rcases z with ⟨d₃, t₃, u₃, w₃⟩
    simp [addCap4, Nat.add_assoc]

lemma chamber4_sum {α : Type*} (s : Finset α) (f : α → Cap4)
    (hf : ∀ a ∈ s, Chamber4 (f a)) : Chamber4 (s.fold addCap4 (0, 0, 0, 0) f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Chamber4]
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact chamber4_addCap4 (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

lemma J4_sum_le {α : Type*} (s : Finset α) (f : α → Cap4)
    (hf : ∀ a ∈ s, Chamber4 (f a)) :
    ∑ a ∈ s, J4 (f a) ≤ J4 (s.fold addCap4 (0, 0, 0, 0) f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [J4, J4Z, cap4Z]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.fold_insert ha]
    have hmem : ∀ b ∈ s, Chamber4 (f b) := fun b hb => hf b (Finset.mem_insert_of_mem hb)
    exact (add_le_add_right (ih hmem) _).trans
      (J4_add_ge (hf a (Finset.mem_insert_self a s)) (chamber4_sum s f hmem))

lemma M4_ray3_sum_le {α : Type*} (s : Finset α) (f : α → Cap4)
    (hf : ∀ a ∈ s, Chamber4 (f a)) :
    ∑ a ∈ s, M4 (f a) (f a) ray3 ≤
      M4 (s.fold addCap4 (0, 0, 0, 0) f) (s.fold addCap4 (0, 0, 0, 0) f) ray3 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [M4, M4Z, cap4Z]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.fold_insert ha]
    have hmem : ∀ b ∈ s, Chamber4 (f b) := fun b hb => hf b (Finset.mem_insert_of_mem hb)
    exact (add_le_add_right (ih hmem) _).trans
      (M4_ray3_add_ge (hf a (Finset.mem_insert_self a s)) (chamber4_sum s f hmem))

lemma M4_left_sum {α : Type*} (s : Finset α) (f : α → Cap4) (y z : Cap4) :
    ∑ a ∈ s, M4 (f a) y z = M4 (s.fold addCap4 (0, 0, 0, 0) f) y z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [M4, M4Z, cap4Z]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.fold_insert ha, M4_add_left, ih]

lemma J4_scale (n : ℕ) (x : Cap4) : J4 (scaleCap4 n x) = (n : ℤ) ^ 3 * J4 x := by
  rw [← M4_diag, M4_scale_left, M4_symm12 x (scaleCap4 n x) (scaleCap4 n x), M4_scale_left,
    M4_symm23 x x (scaleCap4 n x), M4_symm12 x (scaleCap4 n x) x, M4_scale_left,
    M4_symm12 x x x, M4_symm23 x x x, M4_diag]
  ring

lemma M4_ray3_scale (n : ℕ) (x : Cap4) :
    M4 (scaleCap4 n x) (scaleCap4 n x) ray3 = (n : ℤ) ^ 2 * M4 x x ray3 := by
  rw [M4_scale_left, M4_symm12, M4_scale_left, M4_symm12]; ring

/-- Total static excess surface cost bound for a product of cap `P₀` with threshold `e_kill`:
- `cpConst k * P₀.1^2` for `deg_{y₂} = 0` factors,
- `2 * Cstat k * J4 P₀` for `e ≤ e_kill` factors (via `excess_dichotomy_source2` + `curve_pair_bound`),
- `GraphSurface7044.total` divided by `(e_kill + 1)^3` on `J4` and `(e_kill + 1)^2` on `M4(P₀, P₀, ray3)`
  for `e ≥ e_kill + 1` factors! -/
def excessTotal (P₀ : Cap4) (k e_kill : ℕ) : ℚ :=
  (cpConst k : ℚ) * (P₀.1 : ℚ) ^ 2 +
  2 * (Cstat k : ℚ) * (J4 P₀ : ℚ) +
  ((5 * Cstat k + 3 * ((k + 1) * k) : ℕ) : ℚ) / (((e_kill + 1) ^ 3 : ℕ) : ℚ) * (J4 P₀ : ℚ) +
  ((2 * ((k + 1) * k) : ℕ) : ℚ) / (((e_kill + 1) ^ 2 : ℕ) : ℚ) * (M4 P₀ P₀ ray3 : ℚ)

/-- Predicate saying `Q ∈ Source2` is independent of the seed variables `(u₀, u₁)`. -/
def IsZFreeSource2 (Q : Source2) : Prop :=
  ∀ e a u, coeffAt2 Q e a u ≠ 0 → u = 0

lemma isZFreeSource2_isOnePole {Q : Source2} (hQ : IsZFreeSource2 Q) :
    Koala7000.Anchor25Q.IsOnePole Q :=
  fun e a u hnz => by rw [hQ e a u hnz]; rfl

lemma sourceToPoly4_eq_of_zFree {R : Source2} (hR : IsZFreeSource2 R) :
    Koala7000.Anchor25Q.toPoly4 R =
      ∑ e ∈ R.support, MvPolynomial.monomial (Finsupp.embDomain Fin.castSuccEmb e)
        (∑ a ∈ (R.coeff e).support, Polynomial.monomial a (((R.coeff e).coeff a).coeff 0)) := by
  conv_lhs => rw [← mvPoly_sum_monomial_coeff R]
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [MvPolynomial.monomial_eq, map_mul]
  have hc : Koala7000.Anchor25Q.toPoly4 (MvPolynomial.C (R.coeff e)) =
      MvPolynomial.C (∑ a ∈ (R.coeff e).support, Polynomial.monomial a (((R.coeff e).coeff a).coeff 0)) := by
    unfold Koala7000.Anchor25Q.toPoly4
    rw [MvPolynomial.eval₂Hom_C]
    conv_lhs => rw [← poly_sum_monomial_coeff (R.coeff e)]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X, ← map_pow]
    congr 1
    have hseed_c : Koala7000.Anchor25Q.seedToPoly4 ((R.coeff e).coeff a) =
        MvPolynomial.C (Polynomial.C (((R.coeff e).coeff a).coeff 0)) := by
      unfold Koala7000.Anchor25Q.seedToPoly4
      conv_lhs => rw [← mvPoly_sum_monomial_coeff ((R.coeff e).coeff a)]
      rw [map_sum]
      by_cases h0 : (0 : Fin 2 →₀ ℕ) ∈ ((R.coeff e).coeff a).support
      · rw [Finset.sum_eq_single 0]
        · simp [MvPolynomial.monomial_eq]
        · intro u hu hne; exfalso; exact hne (hR e a u (MvPolynomial.mem_support_iff.mp hu))
        · intro hn; exact (hn h0).elim
      · have hz : ((R.coeff e).coeff a).coeff 0 = 0 := MvPolynomial.notMem_support_iff.mp h0
        rw [hz, map_zero, map_zero]
        refine Finset.sum_eq_zero fun u hu => ?_
        exfalso; exact h0 (hR e a u (MvPolynomial.mem_support_iff.mp hu) ▸ hu)
    rw [hseed_c, ← map_mul]
    exact congrArg MvPolynomial.C Polynomial.C_mul_X_pow_eq_monomial
  have hX : Koala7000.Anchor25Q.toPoly4 (e.prod fun i n => MvPolynomial.X i ^ n) =
      MvPolynomial.monomial (Finsupp.embDomain Fin.castSuccEmb e) 1 := by
    rw [Finsupp.prod_of_support_subset e (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      map_prod, MvPolynomial.monomial_eq, map_one, one_mul,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Fin.prod_univ_three, Fin.prod_univ_four]
    have h0 : (Finsupp.embDomain Fin.castSuccEmb e) 0 = e 0 :=
      Finsupp.embDomain_apply_self Fin.castSuccEmb e 0
    have h1 : (Finsupp.embDomain Fin.castSuccEmb e) 1 = e 1 :=
      Finsupp.embDomain_apply_self Fin.castSuccEmb e 1
    have h2 : (Finsupp.embDomain Fin.castSuccEmb e) 2 = e 2 :=
      Finsupp.embDomain_apply_self Fin.castSuccEmb e 2
    have h3 : (Finsupp.embDomain Fin.castSuccEmb e) 3 = 0 := by simp [Finsupp.embDomain_notin_range]
    rw [h0, h1, h2, h3, pow_zero, mul_one]
    simp [Koala7000.Anchor25Q.toPoly4]
  rw [hc, hX, MvPolynomial.C_mul_monomial, mul_one]

lemma sourceToPoly4_isZFree {Q : Source2} (hQ : IsZFreeSource2 Q) :
    IsZFree (sourceToPoly4 Q) := by
  intro m hm
  have hm' := MvPolynomial.support_map_subset _ _ hm
  rw [sourceToPoly4_eq_of_zFree hQ] at hm'
  obtain ⟨e, _, hme⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm')
  have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hme)
  subst heq
  simp [Finsupp.embDomain_notin_range]

lemma evalAt2_eq_zero_iff_staticJetPoint {u del} (M : P1.ModelAt 35193 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) {γ : K} {Q : Source2} (hQ : IsZFreeSource2 Q) :
    evalAt2 Q (M.label γ) (F.scalar γ) = 0 ↔
      MvPolynomial.eval (staticJetPoint M F γ) (sourceToPoly4 Q) = 0 := by
  have h1 := aeval_jetPoint_sourceToPoly4 M F γ (isZFreeSource2_isOnePole hQ)
  have h2 := eval_staticJetPoint_eq_jetPoint M F γ (sourceToPoly4_isZFree hQ)
  constructor
  · intro hz; rw [h2]; change MvPolynomial.aeval (jetPoint M F γ) (sourceToPoly4 Q) = 0
    rw [h1, hz, map_zero]
  · intro hz; rw [h2] at hz; change MvPolynomial.aeval (jetPoint M F γ) (sourceToPoly4 Q) = 0 at hz
    rw [h1] at hz
    exact (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).mp hz

lemma isZFreeSource2_one : IsZFreeSource2 1 := by
  intro e a u hnz
  by_contra hu
  apply hnz
  change (((1 : Source2).coeff e).coeff a).coeff u = 0
  rw [MvPolynomial.coeff_one]
  split_ifs with he
  · rw [Polynomial.coeff_one]
    split_ifs with ha
    · rw [MvPolynomial.coeff_one, ite_eq_right (Ne.symm hu)]
    · simp
  · simp

lemma isZFreeSource2_mul {P Q : Source2} (hP : IsZFreeSource2 P) (hQ : IsZFreeSource2 Q) :
    IsZFreeSource2 (P * Q) := by
  intro e a u hnz
  change (((P * Q).coeff e).coeff a).coeff u ≠ 0 at hnz
  rw [MvPolynomial.coeff_mul, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum] at hnz
  obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  rw [Polynomial.coeff_mul, MvPolynomial.coeff_sum] at hp
  obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  rw [MvPolynomial.coeff_mul] at hq
  obtain ⟨r, hr, hrne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  have hr1 : r.1 = 0 := hP p.1 q.1 r.1 (left_ne_zero_of_mul hrne)
  have hr2 : r.2 = 0 := hQ p.2 q.2 r.2 (right_ne_zero_of_mul hrne)
  have hsum := Finset.mem_antidiagonal.mp hr
  rw [← hsum, hr1, hr2, add_zero]

/-- If `P ∣ Q` with `Q ≠ 0` and `IsZFreeSource2 Q`, then `IsZFreeSource2 P`. -/
lemma isZFreeSource2_of_dvd_ne {P Q : Source2} (hQne : Q ≠ 0) (hQ : IsZFreeSource2 Q)
    (hd : P ∣ Q) : IsZFreeSource2 P := by
  obtain ⟨B, hB⟩ := hd
  have hPne : P ≠ 0 := fun h0 => hQne (by rw [hB, h0, zero_mul])
  have hBne : B ≠ 0 := fun h0 => hQne (by rw [hB, h0, mul_zero])
  -- Degree in seed variable `u_j` of any `R : Source2`.
  let uMax (j : Fin 2) (R : Source2) : ℕ :=
    R.support.sup fun e => (R.coeff e).support.sup fun a => ((R.coeff e).coeff a).degreeOf j
  have hu_le_Q : ∀ j : Fin 2, uMax j Q = 0 := fun j =>
    Nat.eq_zero_of_le_zero <| Finset.sup_le fun e _ => Finset.sup_le fun a _ => by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.sup_le fun u hu => by rw [hQ e a u (MvPolynomial.mem_support_iff.mp hu)]; simp
  have hu_le_iff (j : Fin 2) (R : Source2) (M : ℕ) :
      uMax j R ≤ M ↔ ∀ e a u, coeffAt2 R e a u ≠ 0 → u j ≤ M := by
    constructor
    · intro h e a u hnz
      have hu_mem : u ∈ ((R.coeff e).coeff a).support := MvPolynomial.mem_support_iff.mpr hnz
      have ha_mem : a ∈ (R.coeff e).support := Polynomial.mem_support_iff.mpr fun h0 => by
        rw [h0] at hu_mem; simp at hu_mem
      have he_mem : e ∈ R.support := MvPolynomial.mem_support_iff.mpr fun h0 => by
        rw [h0] at ha_mem; simp at ha_mem
      exact (((Finset.le_sup (f := fun v : Fin 2 →₀ ℕ => v j) hu_mem).trans
        (by rw [← MvPolynomial.degreeOf_eq_sup]
            exact Finset.le_sup (f := fun a' => ((R.coeff e).coeff a').degreeOf j) ha_mem)).trans
        (Finset.le_sup (f := fun e' => (R.coeff e').support.sup fun a' =>
          ((R.coeff e').coeff a').degreeOf j) he_mem)).trans h
    · intro h
      refine Finset.sup_le fun e _ => Finset.sup_le fun a _ => ?_
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.sup_le fun u hu => h e a u (MvPolynomial.mem_support_iff.mp hu)
  -- Top `u_j`-degree slice of `R : Source2` is additive on products (since `Source2` is a domain).
  let uTop (j : Fin 2) (d : ℕ) (R : Source2) : Source2 :=
    ∑ e ∈ R.support, MvPolynomial.monomial e
      (∑ a ∈ (R.coeff e).support, Polynomial.monomial a
        (∑ u ∈ ((R.coeff e).coeff a).support.filter (fun u => u j = d),
          MvPolynomial.monomial u (((R.coeff e).coeff a).coeff u)))
  have coeff_uTop (j : Fin 2) (d : ℕ) (R : Source2) (e : Fin 3 →₀ ℕ) (a : ℕ) (u : Fin 2 →₀ ℕ) :
      coeffAt2 (uTop j d R) e a u = if u j = d then coeffAt2 R e a u else 0 := by
    unfold uTop coeffAt2
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases he : e ∈ R.support
    · rw [Finset.sum_eq_single e]
      · simp only [↓reduceIte, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        by_cases ha : a ∈ (R.coeff e).support
        · rw [Finset.sum_eq_single a]
          · simp only [Finsupp.single_eq_same, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
            by_cases hdj : u j = d
            · rw [ite_eq_left hdj]
              by_cases hu : u ∈ ((R.coeff e).coeff a).support
              · rw [Finset.sum_eq_single u]
                · simp
                · intro u' _ hne; exact ite_eq_right hne
                · intro hn; exact (hn (Finset.mem_filter.mpr ⟨hu, hdj⟩)).elim
              · rw [Finset.sum_eq_zero]
                · exact (MvPolynomial.notMem_support_iff.mp hu).symm
                · intro u' hu'; exact ite_eq_right (fun h : u' = u => hu (h ▸ (Finset.mem_filter.mp hu').1))
            · rw [ite_eq_right hdj, Finset.sum_eq_zero]
              intro u' hu'; exact ite_eq_right (fun h : u' = u => hdj (h ▸ (Finset.mem_filter.mp hu').2))
          · intro a' _ hne; exact Finsupp.single_eq_of_ne hne.symm
          · intro hn; exact (hn ha).elim
        · have hz : (R.coeff e).coeff a = 0 := Polynomial.notMem_support_iff.mp ha
          rw [Finset.sum_eq_zero]
          · simp [hz]
          · intro a' ha'; exact Finsupp.single_eq_of_ne (fun h : a = a' => ha (h ▸ ha'))
      · intro e' _ hne; exact ite_eq_right hne
      · intro hn; exact (hn he).elim
    · rw [Finset.sum_eq_zero]
      · have hz : R.coeff e = 0 := MvPolynomial.notMem_support_iff.mp he
        simp [hz]
      · intro e' he'; exact ite_eq_right (fun h : e' = e => he (h ▸ he'))
  have uTop_mul (j : Fin 2) (d₁ d₂ : ℕ) (A C : Source2)
      (hA : ∀ e a u, coeffAt2 A e a u ≠ 0 → u j ≤ d₁)
      (hC : ∀ e a u, coeffAt2 C e a u ≠ 0 → u j ≤ d₂) :
      uTop j (d₁ + d₂) (A * C) = uTop j d₁ A * uTop j d₂ C := by
    have cmul : ∀ (U V : Source2) (e : Fin 3 →₀ ℕ) (a : ℕ) (u : Fin 2 →₀ ℕ),
        coeffAt2 (U * V) e a u =
          ∑ p ∈ Finset.antidiagonal e, ∑ q ∈ Finset.antidiagonal a, ∑ r ∈ Finset.antidiagonal u,
            coeffAt2 U p.1 q.1 r.1 * coeffAt2 V p.2 q.2 r.2 := by
      intro U V e a u
      unfold coeffAt2
      rw [MvPolynomial.coeff_mul, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Polynomial.coeff_mul, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [MvPolynomial.coeff_mul]
    apply MvPolynomial.ext; intro e
    apply Polynomial.ext; intro a
    apply MvPolynomial.ext; intro u
    change coeffAt2 (uTop j (d₁ + d₂) (A * C)) e a u = coeffAt2 (uTop j d₁ A * uTop j d₂ C) e a u
    rw [coeff_uTop, cmul A C, cmul (uTop j d₁ A) (uTop j d₂ C)]
    by_cases hdj : u j = d₁ + d₂
    · rw [if_pos hdj]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
        Finset.sum_congr rfl fun r hr => ?_
      rw [coeff_uTop, coeff_uTop]
      have hrs : r.1 j + r.2 j = u j := by
        have := congrArg (fun v : Fin 2 →₀ ℕ => v j) (Finset.mem_antidiagonal.mp hr)
        simpa [Finsupp.add_apply] using this
      by_cases h10 : coeffAt2 A p.1 q.1 r.1 = 0
      · simp [h10]
      · by_cases h20 : coeffAt2 C p.2 q.2 r.2 = 0
        · simp [h20]
        · have hle1 := hA p.1 q.1 r.1 h10
          have hle2 := hC p.2 q.2 r.2 h20
          have he1 : r.1 j = d₁ := by omega
          have he2 : r.2 j = d₂ := by omega
          simp [he1, he2]
    · rw [if_neg hdj]
      symm
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ =>
        Finset.sum_eq_zero fun r hr => ?_
      rw [coeff_uTop, coeff_uTop]
      have hrs : r.1 j + r.2 j = u j := by
        have := congrArg (fun v : Fin 2 →₀ ℕ => v j) (Finset.mem_antidiagonal.mp hr)
        simpa [Finsupp.add_apply] using this
      split_ifs with h1 h2
      · exfalso; apply hdj; omega
      · simp
      · simp
      · simp
  have uTop_ne (j : Fin 2) (R : Source2) (hR : R ≠ 0) : uTop j (uMax j R) R ≠ 0 := by
    obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hR
    have hne : R.support.Nonempty := ⟨e, he⟩
    obtain ⟨e0, he0, hmaxe⟩ := Finset.exists_mem_eq_sup' hne
      (fun e' => (R.coeff e').support.sup fun a' => ((R.coeff e').coeff a').degreeOf j)
    have ha_ne : (R.coeff e0).support.Nonempty := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp he0)
    obtain ⟨a0, ha0, hmaxa⟩ := Finset.exists_mem_eq_sup' ha_ne
      (fun a' => ((R.coeff e0).coeff a').degreeOf j)
    have hu_ne : ((R.coeff e0).coeff a0).support.Nonempty := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp ha0)
    obtain ⟨u0, hu0, hmaxu⟩ := Finset.exists_mem_eq_sup' hu_ne (fun u' : Fin 2 →₀ ℕ => u' j)
    have heq : u0 j = uMax j R := by
      have h1 : u0 j = ((R.coeff e0).coeff a0).degreeOf j := by
        rw [MvPolynomial.degreeOf_eq_sup, ← Finset.sup'_eq_sup hu_ne]; exact hmaxu.symm
      have h2 : ((R.coeff e0).coeff a0).degreeOf j = (R.coeff e0).support.sup fun a' => ((R.coeff e0).coeff a').degreeOf j := by
        rw [← Finset.sup'_eq_sup ha_ne]; exact hmaxa.symm
      have h3 : (R.coeff e0).support.sup (fun a' => ((R.coeff e0).coeff a').degreeOf j) = uMax j R := by
        change _ = R.support.sup _
        rw [← Finset.sup'_eq_sup hne]; exact hmaxe.symm
      exact h1.trans (h2.trans h3)
    intro hz
    have := congrArg (fun S => coeffAt2 S e0 a0 u0) hz
    rw [coeff_uTop, if_pos heq, coeffAt2_zero] at this
    exact (MvPolynomial.mem_support_iff.mp hu0) this
  have hu_mul (j : Fin 2) : uMax j (P * B) = uMax j P + uMax j B := by
    have hle : uMax j (P * B) ≤ uMax j P + uMax j B := by
      rw [hu_le_iff]
      intro e a u hnz
      change (((P * B).coeff e).coeff a).coeff u ≠ 0 at hnz
      rw [MvPolynomial.coeff_mul, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum] at hnz
      obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
      rw [Polynomial.coeff_mul, MvPolynomial.coeff_sum] at hp
      obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
      rw [MvPolynomial.coeff_mul] at hq
      obtain ⟨r, hr, hrne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
      have hsum := congrArg (fun v : Fin 2 →₀ ℕ => v j) (Finset.mem_antidiagonal.mp hr)
      simp only [Finsupp.add_apply] at hsum
      rw [← hsum]
      exact Nat.add_le_add
        ((hu_le_iff j P (uMax j P)).mp le_rfl p.1 q.1 r.1 (left_ne_zero_of_mul hrne))
        ((hu_le_iff j B (uMax j B)).mp le_rfl p.2 q.2 r.2 (right_ne_zero_of_mul hrne))
    have hne : uTop j (uMax j P + uMax j B) (P * B) ≠ 0 := by
      rw [uTop_mul j (uMax j P) (uMax j B) P B
        ((hu_le_iff j P _).mp le_rfl) ((hu_le_iff j B _).mp le_rfl)]
      exact mul_ne_zero (uTop_ne j P hPne) (uTop_ne j B hBne)
    have hge : uMax j P + uMax j B ≤ uMax j (P * B) := by
      obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hne
      obtain ⟨a, ha⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp he)
      obtain ⟨u, hu⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp ha)
      have hnz := MvPolynomial.mem_support_iff.mp hu
      change coeffAt2 (uTop j (uMax j P + uMax j B) (P * B)) e a u ≠ 0 at hnz
      rw [coeff_uTop] at hnz
      split_ifs at hnz with hdj
      · rw [← hdj]; exact (hu_le_iff j (P * B) _).mp le_rfl e a u hnz
      · exact (hnz rfl).elim
    exact le_antisymm hle hge
  intro e a u hnz
  ext j
  have h0 : uMax j P = 0 := by
    have := hu_mul j
    rw [← hB, hu_le_Q j] at this
    omega
  have := (hu_le_iff j P 0).mp h0.le e a u hnz
  simp; omega

/-- Excess tariff on `Q` for `static_excess_product_count`:
uses `GraphFee7044.axes_bound` with exact ceiling division on `(e_kill + 1)^3` and `(e_kill + 1)^2`. -/
def excessTariff (k e_kill : ℕ) (Q : Class4) (i : Fin 5) : ℕ :=
  let m3 := (e_kill + 1) ^ 3
  let m2 := (e_kill + 1) ^ 2
  let jTerm := 2 * Cstat k + (5 * Cstat k + 3 * ((k + 1) * k) + m3 - 1) / m3
  let mTerm := (2 * ((k + 1) * k) + m2 - 1) / m2
  jTerm * (M4 (eAxis i).1 Q.1 Q.1).toNat + mTerm * (M4 (eAxis i).1 Q.1 ray3).toNat

lemma excess_axes_bound {k e_kill : ℕ} {P Q : Class4}
    (hp : Chamber4 P.1) (hq : Chamber4 Q.1) (hpq : leCap4 P.1 Q.1) :
    excessTotal P.1 k e_kill ≤
      (cpConst k : ℚ) * (P.1.1 : ℚ) ^ 2 +
      ∑ i : Fin 5, (excessTariff k e_kill Q i : ℚ) * (coord5 P i : ℚ) := by
  have hj : (J4 P.1 : ℚ) ≤ ∑ i : Fin 5,
      ((M4 (eAxis i).1 Q.1 Q.1).toNat : ℚ) * (coord5 P i : ℚ) := by
    rw [← M4_diag]
    have hmono : M4 P.1 P.1 P.1 ≤ M4 P.1 Q.1 Q.1 :=
      M4_mono hp hp hp hq hp hq (leCap4_refl _) hpq hpq
    exact (Int.cast_le.mpr hmono).trans (Koala7044.Graph.axes_bound P _ _)
  have hm : (M4 P.1 P.1 ray3 : ℚ) ≤ ∑ i : Fin 5,
      ((M4 (eAxis i).1 Q.1 ray3).toNat : ℚ) * (coord5 P i : ℚ) := by
    have hmono : M4 P.1 P.1 ray3 ≤ M4 P.1 Q.1 ray3 :=
      M4_mono hp hp hp hq chamber4_ray3 chamber4_ray3 (leCap4_refl _) hpq (leCap4_refl _)
    exact (Int.cast_le.mpr hmono).trans (Koala7044.Graph.axes_bound P _ _)
  have hJ : (0 : ℚ) ≤ J4 P.1 := by exact_mod_cast J4_nonneg hp
  have hM : (0 : ℚ) ≤ M4 P.1 P.1 ray3 := by exact_mod_cast M4_nonneg hp hp chamber4_ray3
  let m3 := (e_kill + 1) ^ 3
  let m2 := (e_kill + 1) ^ 2
  have hm3_pos : 0 < m3 := pow_pos (Nat.succ_pos _) 3
  have hm2_pos : 0 < m2 := pow_pos (Nat.succ_pos _) 2
  have hceil3 : ((5 * Cstat k + 3 * ((k + 1) * k) : ℕ) : ℚ) / (m3 : ℚ) ≤
      (((5 * Cstat k + 3 * ((k + 1) * k) + m3 - 1) / m3 : ℕ) : ℚ) := by
    rw [div_le_iff₀ (by exact_mod_cast hm3_pos)]
    exact_mod_cast (by
      have hdiv := Nat.div_add_mod (5 * Cstat k + 3 * ((k + 1) * k) + m3 - 1) m3
      have hmod := Nat.mod_lt (5 * Cstat k + 3 * ((k + 1) * k) + m3 - 1) hm3_pos
      have hcomm : m3 * ((5 * Cstat k + 3 * ((k + 1) * k) + m3 - 1) / m3) =
          ((5 * Cstat k + 3 * ((k + 1) * k) + m3 - 1) / m3) * m3 := Nat.mul_comm _ _
      omega : 5 * Cstat k + 3 * ((k + 1) * k) ≤
        ((5 * Cstat k + 3 * ((k + 1) * k) + m3 - 1) / m3) * m3)
  have hceil2 : ((2 * ((k + 1) * k) : ℕ) : ℚ) / (m2 : ℚ) ≤
      (((2 * ((k + 1) * k) + m2 - 1) / m2 : ℕ) : ℚ) := by
    rw [div_le_iff₀ (by exact_mod_cast hm2_pos)]
    exact_mod_cast (by
      have hdiv := Nat.div_add_mod (2 * ((k + 1) * k) + m2 - 1) m2
      have hmod := Nat.mod_lt (2 * ((k + 1) * k) + m2 - 1) hm2_pos
      have hcomm : m2 * ((2 * ((k + 1) * k) + m2 - 1) / m2) =
          ((2 * ((k + 1) * k) + m2 - 1) / m2) * m2 := Nat.mul_comm _ _
      omega : 2 * ((k + 1) * k) ≤
        ((2 * ((k + 1) * k) + m2 - 1) / m2) * m2)
  let jTerm := 2 * Cstat k + (5 * Cstat k + 3 * ((k + 1) * k) + m3 - 1) / m3
  let mTerm := (2 * ((k + 1) * k) + m2 - 1) / m2
  have hA : 2 * (Cstat k : ℚ) + ((5 * Cstat k + 3 * ((k + 1) * k) : ℕ) : ℚ) / (m3 : ℚ) ≤ (jTerm : ℚ) := by
    have h1 := add_le_add_left hceil3 (2 * (Cstat k : ℚ))
    dsimp [jTerm]
    rw [show ((2 * Cstat k + (5 * Cstat k + 3 * ((k + 1) * k) + m3 - 1) / m3 : ℕ) : ℚ) =
      2 * (Cstat k : ℚ) + (((5 * Cstat k + 3 * ((k + 1) * k) + m3 - 1) / m3 : ℕ) : ℚ) by push_cast; ring]
    linarith [h1]
  have hB : ((2 * ((k + 1) * k) : ℕ) : ℚ) / (m2 : ℚ) ≤ (mTerm : ℚ) := hceil2
  unfold excessTotal
  have hrew : 2 * (Cstat k : ℚ) * (J4 P.1 : ℚ) +
        ((5 * Cstat k + 3 * ((k + 1) * k) : ℕ) : ℚ) / (m3 : ℚ) * (J4 P.1 : ℚ) =
      (2 * (Cstat k : ℚ) + ((5 * Cstat k + 3 * ((k + 1) * k) : ℕ) : ℚ) / (m3 : ℚ)) * (J4 P.1 : ℚ) := by ring
  have hsum : (jTerm : ℚ) * ∑ i : Fin 5, ((M4 (eAxis i).1 Q.1 Q.1).toNat : ℚ) * (coord5 P i : ℚ) +
        (mTerm : ℚ) * ∑ i : Fin 5, ((M4 (eAxis i).1 Q.1 ray3).toNat : ℚ) * (coord5 P i : ℚ) =
      ∑ i : Fin 5, (excessTariff k e_kill Q i : ℚ) * (coord5 P i : ℚ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [excessTariff, jTerm, mTerm, m3, m2]; push_cast; ring
  calc (cpConst k : ℚ) * (P.1.1 : ℚ) ^ 2 +
          2 * (Cstat k : ℚ) * (J4 P.1 : ℚ) +
          ((5 * Cstat k + 3 * ((k + 1) * k) : ℕ) : ℚ) / (m3 : ℚ) * (J4 P.1 : ℚ) +
          ((2 * ((k + 1) * k) : ℕ) : ℚ) / (m2 : ℚ) * (M4 P.1 P.1 ray3 : ℚ)
      = (cpConst k : ℚ) * (P.1.1 : ℚ) ^ 2 +
          ((2 * (Cstat k : ℚ) + ((5 * Cstat k + 3 * ((k + 1) * k) : ℕ) : ℚ) / (m3 : ℚ)) * (J4 P.1 : ℚ) +
          ((2 * ((k + 1) * k) : ℕ) : ℚ) / (m2 : ℚ) * (M4 P.1 P.1 ray3 : ℚ)) := by ring
    _ ≤ (cpConst k : ℚ) * (P.1.1 : ℚ) ^ 2 +
          ((jTerm : ℚ) * ∑ i : Fin 5, ((M4 (eAxis i).1 Q.1 Q.1).toNat : ℚ) * (coord5 P i : ℚ) +
          (mTerm : ℚ) * ∑ i : Fin 5, ((M4 (eAxis i).1 Q.1 ray3).toNat : ℚ) * (coord5 P i : ℚ)) := by
        linarith [mul_le_mul hA hj hJ (Nat.cast_nonneg _), mul_le_mul hB hm hM (Nat.cast_nonneg _)]
    _ = (cpConst k : ℚ) * (P.1.1 : ℚ) ^ 2 +
          ∑ i : Fin 5, (excessTariff k e_kill Q i : ℚ) * (coord5 P i : ℚ) := by linarith [hsum]
lemma isZFreeSource2_pderiv2 {R : Source2} (hR : IsZFreeSource2 R) :
    IsZFreeSource2 (MvPolynomial.pderiv 2 R) := by
  intro e a u hnz
  have hc : coeffAt2 (MvPolynomial.pderiv 2 R) e a u =
      ((e 2 + 1 : ℕ) : L) * coeffAt2 R (e + Finsupp.single (2 : Fin 3) 1) a u := by
    unfold coeffAt2
    rw [MvPolynomial.coeff_pderiv]
    rw [show (↑(e 2) + 1 : Polynomial SeedPoly) = Polynomial.C ((e 2 + 1 : ℕ) : SeedPoly) by
      rw [Polynomial.C_eq_natCast, Nat.cast_add, Nat.cast_one],
      mul_comm, Polynomial.coeff_C_mul,
      show ((e 2 + 1 : ℕ) : SeedPoly) = MvPolynomial.C ((e 2 + 1 : ℕ) : L) by simp,
      MvPolynomial.coeff_C_mul]
  rw [hc] at hnz
  exact hR (e + Finsupp.single (2 : Fin 3) 1) a u (right_ne_zero_of_mul hnz)

lemma sourceToPoly4_degreeOf_eq {R : Source2} (hR : IsZFreeSource2 R) (j : Fin 3) :
    (sourceToPoly4 R).degreeOf (Fin.castSucc j) = R.degreeOf j := by
  have hsub : ∀ m ∈ (sourceToPoly4 R).support, ∃ e ∈ R.support, m = Finsupp.embDomain Fin.castSuccEmb e := by
    intro m hm
    have hm' := MvPolynomial.support_map_subset _ _ hm
    rw [sourceToPoly4_eq_of_zFree hR] at hm'
    obtain ⟨e, he, hme⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm')
    exact ⟨e, he, Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hme)⟩
  apply le_antisymm
  · rw [MvPolynomial.degreeOf_eq_sup]
    refine Finset.sup_le fun m hm => ?_
    obtain ⟨e, he, rfl⟩ := hsub m hm
    rw [show (Finsupp.embDomain Fin.castSuccEmb e) (Fin.castSucc j) = e j by simp [Finsupp.embDomain_apply],
      MvPolynomial.degreeOf_eq_sup]
    exact Finset.le_sup (f := fun e' : Fin 3 →₀ ℕ => e' j) he
  · rw [MvPolynomial.degreeOf_eq_sup]
    refine Finset.sup_le fun e he => ?_
    obtain ⟨a, ha⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp he)
    have hcoeff0 : (((R.coeff e).coeff a).coeff 0) ≠ 0 := by
      obtain ⟨u, hu⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp ha)
      rw [hR e a u (MvPolynomial.mem_support_iff.mp hu)] at hu
      exact MvPolynomial.mem_support_iff.mp hu
    have hmem_to4 : Finsupp.embDomain Fin.castSuccEmb e ∈ (Koala7000.Anchor25Q.toPoly4 R).support := by
      rw [MvPolynomial.mem_support_iff, sourceToPoly4_eq_of_zFree hR, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single e]
      · rw [MvPolynomial.coeff_monomial, if_pos rfl]
        intro hz
        have hc := congrArg (fun p : Polynomial L => p.coeff a) hz
        rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hc
        rw [Finset.sum_eq_single a] at hc
        · rw [Polynomial.coeff_monomial, Finsupp.single_eq_same] at hc; exact hcoeff0 hc
        · intro a' _ hne; rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne hne.symm]
        · intro hn; exact (hn ha).elim
      · intro e' _ hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun heq => hne (Finsupp.embDomain_injective Fin.castSuccEmb heq))]
      · intro hn; exact (hn he).elim
    have hmemB : Finsupp.embDomain Fin.castSuccEmb e ∈ (sourceToPoly4 R).support := by
      rw [MvPolynomial.mem_support_iff]; unfold sourceToPoly4; rw [MvPolynomial.coeff_map]
      exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).mpr
        (MvPolynomial.mem_support_iff.mp hmem_to4)
    have hle : (Finsupp.embDomain Fin.castSuccEmb e) (Fin.castSucc j) ≤ (sourceToPoly4 R).degreeOf (Fin.castSucc j) := by
      rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun m : Fin 4 →₀ ℕ => m (Fin.castSucc j)) hmemB
    simpa [Finsupp.embDomain_apply] using hle

lemma isPrimitiveX_of_irred_zFree {R : Source2} (hRirr : Irreducible R)
    (hRZ : IsZFreeSource2 R) (hRpos : ∃ j : Fin 3, 0 < R.degreeOf j) :
    Koala7000.Anchor25Q.IsPrimitiveX R := by
  have hR1 : Koala7000.Anchor25Q.IsOnePole R := isZFreeSource2_isOnePole hRZ
  refine ⟨hRirr.ne_zero, fun q hq hd => ?_⟩
  obtain ⟨Q4, hQ4⟩ := hd
  let Q := Koala7000.Anchor25Q.ofPoly4 Q4
  let qS : Source2 := MvPolynomial.C (q.map MvPolynomial.C)
  have hqS1 : Koala7000.Anchor25Q.IsOnePole qS := by
    intro e a u hnz; by_contra hu; apply hnz
    have hc : (qS.coeff e).coeff a = if e = 0 then MvPolynomial.C (q.coeff a) else 0 := by
      dsimp [qS]; rw [MvPolynomial.coeff_C]
      by_cases he : e = 0
      · rw [he, ite_eq_left rfl, ite_eq_left rfl, Polynomial.coeff_map]
      · rw [ite_eq_right he, ite_eq_right (Ne.symm he), Polynomial.coeff_zero]
    change ((qS.coeff e).coeff a).coeff u = 0; rw [hc]
    split_ifs
    · rw [MvPolynomial.coeff_C, ite_eq_right (fun h : (0 : Fin 2 →₀ ℕ) = u => hu (by rw [← h]; rfl))]
    · simp
  have hqS_to4 : Koala7000.Anchor25Q.toPoly4 qS = MvPolynomial.C q := by
    have hgen : ∀ r : Polynomial L,
        Polynomial.eval₂RingHom Koala7000.Anchor25Q.seedToPoly4 (MvPolynomial.C Polynomial.X)
          (r.map MvPolynomial.C) = MvPolynomial.C r := by
      intro r
      induction r using Polynomial.induction_on' with
      | add a b ha hb => rw [Polynomial.map_add, map_add, ha, hb, map_add]
      | monomial n c =>
        rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
          map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]
        simp [Koala7000.Anchor25Q.seedToPoly4]
    unfold Koala7000.Anchor25Q.toPoly4 qS; rw [MvPolynomial.eval₂Hom_C]
    exact hgen q
  have hfac : R = qS * Q := by
    have := congrArg Koala7000.Anchor25Q.ofPoly4 hQ4
    rw [Koala7000.Anchor25Q.ofPoly4_toPoly4 hR1, map_mul, ← hqS_to4,
      Koala7000.Anchor25Q.ofPoly4_toPoly4 hqS1] at this
    exact this
  rcases hRirr.isUnit_or_isUnit hfac with hqu | hQu
  · have hq_unit : IsUnit q := by
      have h1 := hqu.map Koala7000.Anchor25Q.toPoly4
      rw [hqS_to4] at h1
      have h2 := h1.map (MvPolynomial.constantCoeff (σ := Fin 4) (R := Polynomial L))
      rw [MvPolynomial.constantCoeff_C] at h2
      exact h2
    exact hq.not_isUnit hq_unit
  · obtain ⟨j, hj⟩ := hRpos
    have hqS_ne : qS ≠ 0 := fun h => hq.ne_zero (by
      have := congrArg Koala7000.Anchor25Q.toPoly4 h
      rw [hqS_to4, map_zero] at this; exact MvPolynomial.C_eq_zero.mp this)
    have hQ_ne : Q ≠ 0 := fun h => hRirr.ne_zero (by rw [hfac, h, mul_zero])
    have hR_eq0 : R.degreeOf j = 0 := by
      rw [hfac, MvPolynomial.degreeOf_mul_eq hqS_ne hQ_ne]
      obtain ⟨cQ, _, hcQ⟩ := isUnit_mvPoly_eq_C hQu
      rw [hcQ, MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_C]
    omega

lemma excess2_unit_eq_zero {h : ℕ} {D : PoleData h} (Crt : CRTLift D)
    (poles : Finset (Fin 2)) (word : I → L) (A' : Finset I) {k : ℕ} (hk : 2 ≤ k)
    (u : Source2ˣ) :
    excess2 Crt poles word A' k (u : Source2) = 0 := by
  have h1 : ∀ v : Source2, IsUnit v → ∃ c : L, c ≠ 0 ∧ v = MvPolynomial.C (Polynomial.C (MvPolynomial.C c)) := by
    intro v hv
    obtain ⟨p, hp_u, hp⟩ := isUnit_mvPoly_eq_C hv
    have htd : p.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hp_u
    have hs_u : IsUnit (p.coeff 0) := by
      have := hp_u.map (Polynomial.evalRingHom 0)
      rw [Polynomial.eq_C_of_natDegree_eq_zero htd] at this
      simpa using this
    obtain ⟨c, hc_u, hc⟩ := isUnit_mvPoly_eq_C hs_u
    exact ⟨c, hc_u.ne_zero, by rw [hp, Polynomial.eq_C_of_natDegree_eq_zero htd, hc]⟩
  obtain ⟨c, hcnz, huc⟩ := h1 u.1 u.isUnit
  have hphys : ∀ j, physOrd2 (nodeL j) (word j) (u : Source2) = 0 := fun j => by
    apply Nat.eq_zero_of_le_zero
    by_contra hpos; push Not at hpos
    have hnz : coeffAt2 (atPhysical2 (nodeL j) (word j) (u : Source2)) 0 0 0 ≠ 0 := by
      rw [huc]
      have ha : atPhysical2 (nodeL j) (word j) (MvPolynomial.C (Polynomial.C (MvPolynomial.C c))) =
          MvPolynomial.C (Polynomial.C (MvPolynomial.C c)) := by simp [atPhysical2]
      rw [ha]; unfold coeffAt2; simpa using hcnz
    have hge := physOrd2_le_of_coeff_ne hnz
    have h0 : physWt (0 : Fin 3 →₀ ℕ) 0 = 0 := by
      change 0 + 3 * (0 : ℕ) - (0 : ℕ) = 0; omega
    rw [h0] at hge; omega
  have hpole : ∀ i p, Irreducible p → poleOrd2 Crt i p (u : Source2) = 0 := fun i p hp => by
    apply Nat.eq_zero_of_le_zero
    by_contra hpos; push Not at hpos
    have hd := pow_dvd_forward2_of_le_poleOrd2 Crt i p (u : Source2) (Nat.succ_le_of_lt hpos)
    rw [huc] at hd
    obtain ⟨w, hw⟩ := hd
    have hc_eq : (p.map (algebraMap L SeedField)) ^ 1 ∣ Polynomial.C (algebraMap L SeedField c) := by
      refine ⟨w.coeff 0, ?_⟩
      have h0 := congrArg (fun g : RawSource2 => g.coeff 0) hw
      rw [MvPolynomial.coeff_C_mul] at h0
      have hl : (forward2Gen (D.block i) (singleLift i Crt)
          (MvPolynomial.C (Polynomial.C (MvPolynomial.C c)))).coeff 0 =
          Polynomial.C (algebraMap L SeedField c) := by
        have hC : forward2Gen (D.block i) (singleLift i Crt)
            (MvPolynomial.C (Polynomial.C (MvPolynomial.C c))) =
            MvPolynomial.C (Polynomial.C (algebraMap L SeedField c)) := by
          change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C _) = _
          rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C]
          rfl
        rw [hC, MvPolynomial.coeff_C, ite_eq_left rfl]
      rw [hl] at h0; exact h0
    rw [pow_one] at hc_eq
    have hdeg := Polynomial.natDegree_le_of_dvd hc_eq (by
      simpa using (map_ne_zero_iff _ (algebraMap L SeedField).injective).mpr hcnz)
    rw [Polynomial.natDegree_C, Polynomial.natDegree_map_eq_of_injective (algebraMap L SeedField).injective] at hdeg
    have hp_pos : 1 ≤ p.natDegree := by
      by_contra h0; push Not at h0
      have h0' : p.natDegree = 0 := Nat.eq_zero_of_le_zero (by omega)
      apply hp.not_isUnit; rw [Polynomial.eq_C_of_natDegree_eq_zero h0']
      refine (isUnit_iff_ne_zero.mpr fun hz => hp.ne_zero (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0', hz, map_zero])).map Polynomial.C
    omega
  have hdeg0 : degA k (u : Source2) = 0 := by
    apply Nat.eq_zero_of_le_zero; rw [degA_le_iff]
    intro e a s hnz; rw [huc] at hnz
    unfold coeffAt2 at hnz; rw [MvPolynomial.coeff_C] at hnz
    split_ifs at hnz with he
    · rw [Polynomial.coeff_C] at hnz
      split_ifs at hnz with ha
      · rw [← he, ← ha]; simp [ambWt, grade2, jetOrder2]
      · exact (hnz rfl).elim
    · exact (hnz (by simp)).elim
  unfold excess2 posVal2
  have h1s : ∑ j ∈ A', physOrd2 (nodeL j) (word j) (u : Source2) = 0 := Finset.sum_eq_zero fun j _ => hphys j
  have h2s : ∑ i ∈ poles, ∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors (D.block i)).toFinset,
      p.natDegree * poleOrd2 Crt i p (u : Source2) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun p hp => by
      rw [hpole i p (UniqueFactorizationMonoid.irreducible_of_normalized_factor p (Multiset.mem_toFinset.mp hp)), mul_zero]
  rw [h1s, h2s, hdeg0]; simp

private lemma exists_primitive_source2_of_poly4 {θ : Poly4} (hθ_ne : θ ≠ 0) :
    ∃ (θ0 : Source2) (c : BaseField),
      c ≠ 0 ∧ Koala7000.Anchor25Q.IsOnePole θ0 ∧ Koala7000.Anchor25Q.IsPrimitiveX θ0 ∧
      sourceToPoly4 θ0 = MvPolynomial.C c * θ := by
  classical
  let inc : Polynomial L →+* BaseField := algebraMap (Polynomial L) BaseField
  have hclear : ∀ S : Finset (Fin 4 →₀ ℕ),
      ∃ (d : Polynomial L) (Q0 : MvPolynomial (Fin 4) (Polynomial L)),
        d ≠ 0 ∧ ∀ m ∈ S, inc d * θ.coeff m = inc (Q0.coeff m) := by
    intro S; induction S using Finset.induction_on with
    | empty => exact ⟨1, 0, one_ne_zero, fun _ h => by simp at h⟩
    | insert m0 S hm0 ih =>
      obtain ⟨d1, Q1, hd1, h1⟩ := ih
      obtain ⟨a0, b0, hb0_mem, hq0⟩ := IsFractionRing.div_surjective (A := Polynomial L) (θ.coeff m0)
      have hb0 : b0 ≠ 0 := nonZeroDivisors.ne_zero hb0_mem
      refine ⟨d1 * b0, MvPolynomial.C b0 * Q1 + MvPolynomial.monomial m0 (d1 * a0 - b0 * Q1.coeff m0),
        mul_ne_zero hd1 hb0, fun m hm => ?_⟩
      rcases Finset.mem_insert.mp hm with rfl | hmS
      · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, ite_eq_left rfl]
        have hba : inc b0 * θ.coeff m = inc a0 := by
          rw [← hq0, mul_div_cancel₀ _ ((map_ne_zero_iff inc (IsFractionRing.injective (Polynomial L) BaseField)).mpr hb0)]
        simp only [map_mul, map_add, map_sub]; linear_combination inc d1 * hba
      · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
          ite_eq_right (fun h : m0 = m => hm0 (h ▸ hmS)), add_zero, map_mul, map_mul]
        linear_combination inc b0 * h1 m hmS
  obtain ⟨d, Q0, hd_ne, hQ0⟩ := hclear θ.support
  let Q1 : MvPolynomial (Fin 4) (Polynomial L) := ∑ m ∈ θ.support, MvPolynomial.monomial m (Q0.coeff m)
  have hQ1_eq : MvPolynomial.map inc Q1 = MvPolynomial.C (inc d) * θ := by
    apply MvPolynomial.ext; intro m
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
    dsimp only [Q1]; rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ θ.support
    · rw [Finset.sum_eq_single m (fun _ _ h => ite_eq_right h) (fun h => (h hm).elim), ite_eq_left rfl, hQ0 m hm]
    · rw [Finset.sum_eq_zero fun m' hm' => ite_eq_right (fun h : m' = m => hm (h ▸ hm')), map_zero,
        MvPolynomial.notMem_support_iff.mp hm, mul_zero]
  have hQ1_ne : Q1 ≠ 0 := fun h0 => mul_ne_zero
    ((map_ne_zero_iff MvPolynomial.C (MvPolynomial.C_injective (Fin 4) BaseField)).mpr
      ((map_ne_zero_iff inc (IsFractionRing.injective (Polynomial L) BaseField)).mpr hd_ne)) hθ_ne
    (by rw [← hQ1_eq, h0, map_zero])
  let g : Polynomial L := Q1.support.gcd fun m => Q1.coeff m
  have hg_ne : g ≠ 0 := by
    obtain ⟨m0, hm0⟩ := MvPolynomial.support_nonempty.mpr hQ1_ne
    intro h0
    have hdvd : g ∣ Q1.coeff m0 := Finset.gcd_dvd hm0
    rw [h0, zero_dvd_iff] at hdvd
    exact MvPolynomial.mem_support_iff.mp hm0 hdvd
  have hdiv_all : ∀ m ∈ Q1.support, ∃ r : Polynomial L, Q1.coeff m = g * r := fun m hm => Finset.gcd_dvd hm
  choose rOf hrOf using hdiv_all
  let Q2 : MvPolynomial (Fin 4) (Polynomial L) := ∑ m ∈ Q1.support.attach, MvPolynomial.monomial m.1 (rOf m.1 m.2)
  have hQ1_fac : Q1 = MvPolynomial.C g * Q2 := by
    apply MvPolynomial.ext; intro m
    rw [MvPolynomial.coeff_C_mul]
    conv_rhs => dsimp only [Q2]; rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ Q1.support
    · rw [Finset.sum_eq_single ⟨m, hm⟩ (fun a _ h => ite_eq_right fun heq => h (Subtype.ext heq))
        (fun h => (h (Finset.mem_attach _ _)).elim), ite_eq_left rfl, hrOf m hm]
    · rw [Finset.sum_eq_zero fun a _ => ite_eq_right fun (heq : a.1 = m) => hm (heq ▸ a.2), mul_zero,
        MvPolynomial.notMem_support_iff.mp hm]
  have hQ2_prim : ∀ q : Polynomial L, Irreducible q → ∃ m, ¬ (q ∣ Q2.coeff m) := by
    intro q hq_irr; by_contra! hall
    have hqg_dvd : q * g ∣ g := by
      refine Finset.dvd_gcd fun m hm => ?_
      obtain ⟨r, hr⟩ := hall m
      have hcm : Q1.coeff m = g * Q2.coeff m := by rw [hQ1_fac, MvPolynomial.coeff_C_mul]
      exact ⟨r, by rw [hcm, hr]; ring⟩
    obtain ⟨u, hu⟩ := hqg_dvd
    have h1 : q * u = 1 := mul_right_cancel₀ hg_ne (by linear_combination hu.symm)
    exact hq_irr.not_isUnit (isUnit_iff_exists_inv.mpr ⟨u, h1⟩)
  let θ0 : Source2 := Koala7000.Anchor25Q.ofPoly4 Q2
  have hθ0_1p : Koala7000.Anchor25Q.IsOnePole θ0 := Koala7000.Anchor25Q.isOnePole_ofPoly4 Q2
  have hto4 : Koala7000.Anchor25Q.toPoly4 θ0 = Q2 := Koala7000.Anchor25Q.toPoly4_ofPoly4 Q2
  have hθ0_prim : Koala7000.Anchor25Q.IsPrimitiveX θ0 := by
    refine ⟨fun h0 => hQ1_ne (by rw [hQ1_fac, ← hto4, h0, map_zero, mul_zero]), fun q hq_irr ⟨R, hR⟩ => ?_⟩
    obtain ⟨m, hm_ndvd⟩ := hQ2_prim q hq_irr
    apply hm_ndvd
    rw [← hto4, hR, MvPolynomial.coeff_C_mul]
    exact dvd_mul_right q (R.coeff m)
  have hg_inc_ne : inc g ≠ 0 := (map_ne_zero_iff inc (IsFractionRing.injective (Polynomial L) BaseField)).mpr hg_ne
  have hd_inc_ne : inc d ≠ 0 := (map_ne_zero_iff inc (IsFractionRing.injective (Polynomial L) BaseField)).mpr hd_ne
  refine ⟨θ0, inc d / inc g, div_ne_zero hd_inc_ne hg_inc_ne, hθ0_1p, hθ0_prim, ?_⟩
  unfold sourceToPoly4; rw [hto4]
  have hmap_fac : MvPolynomial.map inc Q1 = MvPolynomial.C (inc g) * MvPolynomial.map inc Q2 := by
    rw [hQ1_fac, map_mul, MvPolynomial.map_C]
  rw [hQ1_eq] at hmap_fac
  have hC_ne : MvPolynomial.C (inc g) ≠ (0 : Poly4) :=
    (map_ne_zero_iff MvPolynomial.C (MvPolynomial.C_injective (Fin 4) BaseField)).mpr hg_inc_ne
  apply mul_left_cancel₀ hC_ne
  rw [← hmap_fac, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hg_inc_ne]

/-- Gauss's Lemma transfer: any irreducible `z`-free `R ∈ Source2` with positive `y`-degree
stays irreducible under `sourceToPoly4 : Source2 →+* Poly4`. -/
lemma sourceToPoly4_irreducible_of_zFree {R : Source2} (hRirr : Irreducible R)
    (hRZ : IsZFreeSource2 R) (hRpos : ∃ j : Fin 3, 0 < R.degreeOf j) :
    Irreducible (sourceToPoly4 R) := by
  classical
  have hR1 : Koala7000.Anchor25Q.IsOnePole R := isZFreeSource2_isOnePole hRZ
  have hR_to4_ne : Koala7000.Anchor25Q.toPoly4 R ≠ 0 :=
    fun hz => hRirr.ne_zero (by rw [← Koala7000.Anchor25Q.ofPoly4_toPoly4 hR1, hz, map_zero])
  have hR_ne : sourceToPoly4 R ≠ 0 := by
    unfold sourceToPoly4
    exact (map_ne_zero_iff _ (MvPolynomial.map_injective _ (IsFractionRing.injective (Polynomial L) BaseField))).mpr hR_to4_ne
  have hdeg_pos : ∃ j : Fin 3, 0 < (sourceToPoly4 R).degreeOf (Fin.castSucc j) := by
    obtain ⟨j, hj⟩ := hRpos
    exact ⟨j, by rw [sourceToPoly4_degreeOf_eq hRZ j]; exact hj⟩
  have hnot_unit : ¬ IsUnit (sourceToPoly4 R) := by
    intro hu
    obtain ⟨c, _, hc⟩ := isUnit_mvPoly_eq_C hu
    obtain ⟨j, hj⟩ := hdeg_pos
    rw [hc, MvPolynomial.degreeOf_C] at hj; omega
  have hprim : Koala7000.Anchor25Q.IsPrimitiveX R := isPrimitiveX_of_irred_zFree hRirr hRZ hRpos
  refine ⟨hnot_unit, fun f g hfg => ?_⟩
  have hf_ne : f ≠ 0 := fun h => hR_ne (by rw [hfg, h, zero_mul])
  have hg_ne : g ≠ 0 := fun h => hR_ne (by rw [hfg, h, mul_zero])
  have hf_zf : IsZFree f := fun m hm => by
    have hle : f.degreeOf 3 ≤ (sourceToPoly4 R).degreeOf 3 := by
      rw [hfg, MvPolynomial.degreeOf_mul_eq hf_ne hg_ne]; omega
    have h0 : (sourceToPoly4 R).degreeOf 3 = 0 := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs => by rw [sourceToPoly4_isZFree hRZ s hs])
    have hm3 : m 3 ≤ f.degreeOf 3 := by
      rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) hm
    omega
  -- Clear denominators of `f` to get a primitive `F₀ ∈ Source2` with `toPoly4 F₀ ∣ toPoly4 R` over `BaseField`.
  obtain ⟨F₀, cF, hcF, hF1, hFprim, hF_eq⟩ := exists_primitive_source2_of_poly4 hf_ne
  have hdvd_frac : MvPolynomial.map (algebraMap (Polynomial L) BaseField) (Koala7000.Anchor25Q.toPoly4 F₀) ∣
      MvPolynomial.map (algebraMap (Polynomial L) BaseField) (Koala7000.Anchor25Q.toPoly4 R) := by
    refine ⟨MvPolynomial.C cF⁻¹ * g, ?_⟩
    show sourceToPoly4 R = sourceToPoly4 F₀ * (MvPolynomial.C cF⁻¹ * g)
    rw [hfg, hF_eq]
    calc f * g = (MvPolynomial.C cF⁻¹ * MvPolynomial.C cF) * f * g := by
            rw [← map_mul, inv_mul_cancel₀ hcF, map_one, one_mul]
      _ = MvPolynomial.C cF * f * (MvPolynomial.C cF⁻¹ * g) := by ring
  obtain ⟨G₀, hG1, hRG⟩ := Koala7000.Anchor25Q.gauss_lemma_onePole hF1 hR1 hFprim hdvd_frac
  rcases hRirr.isUnit_or_isUnit hRG with hFu | hGu
  · left
    have hF_u : IsUnit (sourceToPoly4 F₀) := by rw [sourceToPoly4_eq_hom]; exact hFu.map sourceToPoly4Hom
    have hc_u : IsUnit (MvPolynomial.C cF : Poly4) := (isUnit_iff_ne_zero.mpr hcF).map MvPolynomial.C
    have heq : f = MvPolynomial.C cF⁻¹ * sourceToPoly4 F₀ := by
      rw [hF_eq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hcF, map_one, one_mul]
    rw [heq]
    exact ((isUnit_iff_ne_zero.mpr (inv_ne_zero hcF)).map MvPolynomial.C).mul hF_u
  · right
    have hG_u : IsUnit (sourceToPoly4 G₀) := by rw [sourceToPoly4_eq_hom]; exact hGu.map sourceToPoly4Hom
    have heq : g = MvPolynomial.C cF * sourceToPoly4 G₀ := by
      have hmul : sourceToPoly4 R = MvPolynomial.C cF * f * sourceToPoly4 G₀ := by
        rw [hRG, sourceToPoly4_eq_hom, map_mul, ← sourceToPoly4_eq_hom, ← sourceToPoly4_eq_hom, hF_eq]
      have hfg' : f * g = f * (MvPolynomial.C cF * sourceToPoly4 G₀) := by
        calc f * g = sourceToPoly4 R := hfg.symm
          _ = MvPolynomial.C cF * f * sourceToPoly4 G₀ := hmul
          _ = f * (MvPolynomial.C cF * sourceToPoly4 G₀) := by ring
      exact mul_left_cancel₀ hf_ne hfg'
    rw [heq]
    exact ((isUnit_iff_ne_zero.mpr hcF).map MvPolynomial.C).mul hG_u

/-- **Top-Level Static Excess Product Bound (`static_excess_product_count`):**
Given `P = P_stat * P_mov` in `Source2` with:
- `P ∈ TriWeightedAmbient ... k W`, `P ∈ physical2 word S`, `∀ i ∈ poles, P ∈ singleBlockPoleSpace Crt i Lpole 0`,
- `IsZFreeSource2 P_stat`, `∀ γ ∈ Γ_stat, evalAt2 P_mov (M.label γ) (F.scalar γ) ≠ 0`,
- `e_kill * (T - k + 2 + poles.card * h) < S * T + poles.card * h * Lpole - W`,
- `HasCap4 (sourceToPoly4 P_stat) (P₀, 0)` with `Chamber4 P₀`, `P₀.1 < p7000`, `TrueWeightLT (sourceToPoly4 P_stat) k p7000`,
then the number of retained shifts in `Γ_stat` vanishing on `P_stat` is at most
`excessTotal P₀ k e_kill`! -/
theorem static_excess_product_count {h D0 w t u A₀ A₁ S Lpole W e_kill : ℕ}
    {D : PoleData h} (Crt : CRTLift D) (poles : Finset (Fin 2))
    {u0 del} (M : P1.ModelAt 35193 u0 del) {Γ Γ_stat : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 151 ≤ M.overhead) (hhi : M.overhead ≤ 4040)
    (hsub : Γ_stat ⊆ Γ)
    (hres : ∀ γ ∈ Γ_stat, MarkResidues D (M.label γ) (F.scalar γ))
    (hnode : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (hdvd_den : ∀ γ ∈ Γ_stat, ∀ i ∈ poles, (Crt.denominator i).eval (seedPair (M.label γ) i) ≠ 0)
    {P_stat P_mov : Source2} (hP_stat_ne : P_stat ≠ 0) (hP_mov_ne : P_mov ≠ 0)
    (hP_stat_Z : IsZFreeSource2 P_stat)
    (hno_mov : ∀ γ ∈ Γ_stat, evalAt2 P_mov (M.label γ) (F.scalar γ) ≠ 0)
    (hamb : P_stat * P_mov ∈ TriWeightedAmbient D0 w t u A₀ A₁ (b7000 + M.overhead.toNat) W)
    (hphys : P_stat * P_mov ∈ Koala6971.Order2.physical2 (fun i => algebraMap K L (M.word i)) S)
    (hpole : ∀ i ∈ poles, P_stat * P_mov ∈ singleBlockPoleSpace Crt i Lpole 0)
    (hex_gap : (e_kill : ℤ) * (((T7000 + 2 + poles.card * h : ℕ) : ℤ) - ((b7000 + M.overhead.toNat : ℕ) : ℤ)) <
      ((S * T7000 + poles.card * h * Lpole : ℕ) : ℤ) - (W : ℤ))
    {P₀ : Cap4} (hCh₀ : Chamber4 P₀) (hPlt : P₀.1 < p7000)
    (hcap₀ : HasCap4 (sourceToPoly4 P_stat) (P₀, 0))
    (hwt₀ : TrueWeightLT (sourceToPoly4 P_stat) (b7000 + M.overhead.toNat) p7000)
    (hon : ∀ γ ∈ Γ_stat, evalAt2 P_stat (M.label γ) (F.scalar γ) = 0) :
    (Γ_stat.card : ℚ) ≤ excessTotal P₀ (b7000 + M.overhead.toNat) e_kill := by
  classical
  set k := b7000 + M.overhead.toNat
  set wordL : I → L := fun i => algebraMap K L (M.word i)
  have hk2 : 2 ≤ k := by dsimp [k, b7000]; omega
  have hgap_nn : k ≤ T7000 + 2 + poles.card * h := by dsimp [k, b7000, T7000]; omega
  have hdeg_le : ∀ γ ∈ Γ, (liftPoly (F.scalar γ)).natDegree ≤ k := fun γ hγ => by
    have hm := (F.mark γ hγ).scalar_degree
    rw [liftPoly, Polynomial.natDegree_map]
    rcases hm with h0 | hle
    · simp [h0]
    · have hk_val : (P1.k : ℤ) - 1 = (b7000 : ℤ) := by decide
      omega
  have hP_ne : P_stat * P_mov ≠ 0 := mul_ne_zero hP_stat_ne hP_mov_ne
  let _ : StrongNormalizationMonoid Source2 := UniqueFactorizationMonoid.strongNormalizationMonoid
  -- Factor `P_stat` into normalized irreducibles in `Source2`!
  let fac : Multiset Source2 := UniqueFactorizationMonoid.normalizedFactors P_stat
  let fs : Finset Source2 := fac.toFinset
  have hfac_prod : Associated fac.prod P_stat := UniqueFactorizationMonoid.prod_normalizedFactors hP_stat_ne
  have hfs_irr : ∀ R ∈ fs, Irreducible R := fun R hR =>
    UniqueFactorizationMonoid.irreducible_of_normalized_factor R (Multiset.mem_toFinset.mp hR)
  have hfs_Z : ∀ R ∈ fs, IsZFreeSource2 R := fun R hR =>
    isZFreeSource2_of_dvd_ne hP_stat_ne hP_stat_Z
      ((Multiset.dvd_prod (Multiset.mem_toFinset.mp hR)).trans hfac_prod.dvd)
  have hcover : Γ_stat ⊆ fs.biUnion fun R => Γ_stat.filter fun γ => evalAt2 R (M.label γ) (F.scalar γ) = 0 := by
    intro γ hγ
    have hprod_z : evalAt2 fac.prod (M.label γ) (F.scalar γ) = 0 := by
      obtain ⟨uP, huP⟩ := hfac_prod
      have h0 : evalAt2 P_stat (M.label γ) (F.scalar γ) = 0 := hon γ hγ
      rw [← huP, evalAt2_mul] at h0
      rcases mul_eq_zero.mp h0 with hp | hu
      · exact hp
      · exfalso
        have hu_eval : IsUnit (evalAt2 (uP : Source2) (M.label γ) (F.scalar γ)) :=
          uP.isUnit.map (MvPolynomial.eval₂Hom (Polynomial.mapRingHom (evalSeedAt (M.label γ)))
            ![liftPoly (F.scalar γ), (liftPoly (F.scalar γ)).derivative, hasse2 (liftPoly (F.scalar γ))])
        exact hu_eval.ne_zero hu
    let evγ : Source2 →+* Polynomial L :=
      MvPolynomial.eval₂Hom (Polynomial.mapRingHom (evalSeedAt (M.label γ)))
        ![liftPoly (F.scalar γ), (liftPoly (F.scalar γ)).derivative, hasse2 (liftPoly (F.scalar γ))]
    have hpz : (fac.map (fun R => evγ R)).prod = 0 := by
      rw [← map_multiset_prod evγ fac]
      exact hprod_z
    have hmem0 := Multiset.prod_eq_zero_iff.mp hpz
    obtain ⟨R, hR, hz⟩ := Multiset.mem_map.mp hmem0
    exact Finset.mem_biUnion.mpr ⟨R, Multiset.mem_toFinset.mpr hR, Finset.mem_filter.mpr ⟨hγ, hz⟩⟩
  -- Partition `fs` into `deg_{y₂} = 0` (`fs_lo`), `e ≤ e_kill` (`fs_sm`), `e ≥ e_kill + 1` (`fs_big`)!
  let mult : Source2 → ℕ := fun R => fac.count R
  let fs_y : Finset Source2 := fs.filter fun R => ∃ j : Fin 3, 0 < R.degreeOf j
  let fs_lo : Finset Source2 := fs_y.filter fun R => R.degreeOf 2 = 0
  let fs_sm : Finset Source2 := fs_y.filter fun R => 0 < R.degreeOf 2 ∧ mult R ≤ e_kill
  let fs_big : Finset Source2 := fs_y.filter fun R => 0 < R.degreeOf 2 ∧ e_kill < mult R
  have hdrop : ∀ R ∈ fs, R ∉ fs_y → ∀ γ ∈ Γ_stat, evalAt2 R (M.label γ) (F.scalar γ) ≠ 0 := by
    intro R hR hny γ _ hz
    have hall : ∀ j : Fin 3, R.degreeOf j = 0 := by
      intro j; by_contra hj; exact hny (Finset.mem_filter.mpr ⟨hR, j, Nat.pos_of_ne_zero hj⟩)
    have hR_C : R = MvPolynomial.C (R.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by
        apply Nat.eq_zero_of_le_zero
        unfold MvPolynomial.totalDegree
        refine Finset.sup_le fun e he => ?_
        have hsum_e : e.sum (fun _ n => n) = ∑ j : Fin 3, e j :=
          Finsupp.sum_fintype e _ (fun _ => rfl)
        rw [hsum_e]
        exact le_of_eq (by
          rw [show (0 : ℕ) = ∑ _j : Fin 3, 0 by simp]
          exact Finset.sum_congr rfl fun j _ => by
            apply Nat.eq_zero_of_le_zero
            rw [← hall j, MvPolynomial.degreeOf_eq_sup]
            exact Finset.le_sup (f := fun e' : Fin 3 →₀ ℕ => e' j) he))
    have hZ := hfs_Z R hR
    have hc_nz : R.coeff 0 ≠ 0 := fun h0 => (hfs_irr R hR).ne_zero (by rw [hR_C, h0, map_zero])
    have hev_nz : Polynomial.map (evalSeedAt (M.label γ)) (R.coeff 0) ≠ 0 := by
      intro h0
      obtain ⟨a, ha⟩ := Polynomial.support_nonempty.mpr hc_nz
      have hc := congrArg (fun p : Polynomial L => p.coeff a) h0
      rw [Polynomial.coeff_zero, Polynomial.coeff_map] at hc
      have hu_nz := Polynomial.mem_support_iff.mp ha
      obtain ⟨u', hu'⟩ := MvPolynomial.support_nonempty.mpr hu_nz
      have hu0 : u' = 0 := hZ 0 a u' (by change ((R.coeff 0).coeff a).coeff u' ≠ 0; exact MvPolynomial.mem_support_iff.mp hu')
      rw [hu0] at hu'
      have hseed_c : (R.coeff 0).coeff a = MvPolynomial.C (((R.coeff 0).coeff a).coeff 0) := by
        rw [← mvPoly_sum_monomial_coeff ((R.coeff 0).coeff a)]
        rw [Finset.sum_eq_single 0]
        · simp [MvPolynomial.monomial_eq]
        · intro v hv hne; exfalso; exact hne (hZ 0 a v (MvPolynomial.mem_support_iff.mp hv))
        · intro hn; exact (hn hu').elim
      rw [hseed_c] at hc
      have hevC : evalSeedAt (M.label γ) (MvPolynomial.C (((R.coeff 0).coeff a).coeff 0)) =
          (((R.coeff 0).coeff a).coeff 0) := by
        change MvPolynomial.aeval (seedPair (M.label γ)) (MvPolynomial.C _) = _
        rw [MvPolynomial.aeval_C]; rfl
      rw [hevC] at hc
      exact (MvPolynomial.mem_support_iff.mp hu') hc
    exact hev_nz (by
      have h0 : evalAt2 (MvPolynomial.C (R.coeff 0)) (M.label γ) (F.scalar γ) =
          Polynomial.map (evalSeedAt (M.label γ)) (R.coeff 0) := by
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C _) = _
        rw [MvPolynomial.eval₂Hom_C, Polynomial.coe_mapRingHom]
      rw [hR_C, h0] at hz; exact hz)
  -- Cap of each factor `R ∈ fs_y`:
  let pCap : Source2 → Cap4 := fun R => exactCap4 (sourceToPoly4 R)
  have hP4_ne : sourceToPoly4 P_stat ≠ 0 := by
    have : (sourceToPoly4 P_stat).support.Nonempty ∨ sourceToPoly4 P_stat = 0 := by
      by_cases hz : sourceToPoly4 P_stat = 0
      · exact Or.inr hz
      · exact Or.inl (MvPolynomial.support_nonempty.mpr hz)
    have hP1 := isZFreeSource2_isOnePole hP_stat_Z
    intro hz
    have ht0 : Koala7000.Anchor25Q.toPoly4 P_stat = 0 :=
      MvPolynomial.map_injective _ (IsFractionRing.injective (Polynomial L) BaseField) (by simpa [sourceToPoly4] using hz)
    exact hP_stat_ne (by rw [← Koala7000.Anchor25Q.ofPoly4_toPoly4 hP1, ht0, map_zero])
  have hR4_ne : ∀ R ∈ fs, sourceToPoly4 R ≠ 0 := fun R hR hz => by
    have hR1 := isZFreeSource2_isOnePole (hfs_Z R hR)
    have ht0 : Koala7000.Anchor25Q.toPoly4 R = 0 :=
      MvPolynomial.map_injective _ (IsFractionRing.injective (Polynomial L) BaseField) (by simpa [sourceToPoly4] using hz)
    exact (hfs_irr R hR).ne_zero (by rw [← Koala7000.Anchor25Q.ofPoly4_toPoly4 hR1, ht0, map_zero])
  have hR4_irr : ∀ R ∈ fs_y, Irreducible (sourceToPoly4 R) := fun R hR =>
    sourceToPoly4_irreducible_of_zFree (hfs_irr R (Finset.mem_filter.mp hR).1)
      (hfs_Z R (Finset.mem_filter.mp hR).1) (Finset.mem_filter.mp hR).2
  have hR4_cap : ∀ R ∈ fs, HasCap4 (sourceToPoly4 R) (pCap R, 0) := fun R hR =>
    hasCap4_exactCap4 (sourceToPoly4_isZFree (hfs_Z R hR))
  have hR4_ch : ∀ R ∈ fs, Chamber4 (pCap R) := fun R _ => chamber4_exactCap4 _
  have hsum_cap_le : ∀ (s : Finset Source2) (c : ℕ), s ⊆ fs → (∀ R ∈ s, c ≤ mult R) →
      leCap4 (scaleCap4 c (s.fold addCap4 (0, 0, 0, 0) pCap)) P₀ := by
    intro s c hs hcm
    have hdvd : (∏ R ∈ s, R ^ c) ∣ P_stat := by
      have h1 : (∏ R ∈ s, R ^ c) ∣ (∏ R ∈ s, R ^ mult R) :=
        Finset.prod_dvd_prod_of_dvd _ _ fun R hR => pow_dvd_pow R (hcm R hR)
      have h2 : (∏ R ∈ s, R ^ mult R) ∣ fac.prod := by
        rw [Finset.prod_multiset_count fac]
        exact Finset.prod_dvd_prod_of_subset _ _ _ hs
      exact h1.trans (h2.trans hfac_prod.dvd)
    have hdvd4 : sourceToPoly4 (∏ R ∈ s, R ^ c) ∣ sourceToPoly4 P_stat := by
      rw [sourceToPoly4_eq_hom, sourceToPoly4_eq_hom]
      exact map_dvd sourceToPoly4Hom hdvd
    obtain ⟨Q4, hQ4⟩ := hdvd4
    have hprod_ne : sourceToPoly4 (∏ R ∈ s, R ^ c) ≠ 0 := by
      rw [sourceToPoly4_eq_hom, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun R hR => by
        rw [map_pow, ← sourceToPoly4_eq_hom]; exact pow_ne_zero _ (hR4_ne R (hs hR))
    have hQ4_ne : Q4 ≠ 0 := fun h0 => hP4_ne (by rw [hQ4, h0, mul_zero])
    have hex_prod : exactCap4 (sourceToPoly4 (∏ R ∈ s, R ^ c)) =
        scaleCap4 c (s.fold addCap4 (0, 0, 0, 0) pCap) := by
      rw [sourceToPoly4_eq_hom, map_prod]
      clear hdvd hQ4 hQ4_ne hprod_ne hcm
      induction s using Finset.induction_on with
      | empty => simp [exactCap4, scaleCap4]
      | insert R s hRs ih =>
        have hRne : sourceToPoly4Hom R ≠ 0 := hR4_ne R (hs (Finset.mem_insert_self R s))
        have hsp : (∏ x ∈ s, sourceToPoly4Hom x ^ c) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun x hx => by
            exact pow_ne_zero _ (hR4_ne x (hs (Finset.mem_insert_of_mem hx)))
        rw [Finset.prod_insert hRs, Finset.fold_insert hRs, map_pow]
        have hrew_p : (∏ x ∈ s, sourceToPoly4Hom (x ^ c)) = ∏ x ∈ s, sourceToPoly4Hom x ^ c :=
          Finset.prod_congr rfl fun x _ => map_pow sourceToPoly4Hom x c
        rw [hrew_p, exactCap4_mul (pow_ne_zero c hRne) hsp, ← hrew_p,
          ih (fun x hx => hs (Finset.mem_insert_of_mem hx))]
        have hpow : ∀ n : ℕ, exactCap4 (sourceToPoly4Hom R ^ n) = scaleCap4 n (pCap R) := by
          intro n; induction n with
          | zero => simp [exactCap4, scaleCap4]
          | succ n ihn =>
            rw [pow_succ, exactCap4_mul (pow_ne_zero n hRne) hRne, ihn]
            change addCap4 (scaleCap4 n (pCap R)) (pCap R) = scaleCap4 (n + 1) (pCap R)
            rcases pCap R with ⟨d, t', u', w'⟩
            simp [addCap4, scaleCap4]
            exact ⟨by ring, by ring, by ring, by ring⟩
        rw [hpow c]
        rcases pCap R with ⟨d1, t1, u1, w1⟩
        rcases s.fold addCap4 (0, 0, 0, 0) pCap with ⟨d2, t2, u2, w2⟩
        simp [addCap4, scaleCap4]; exact ⟨by ring, by ring, by ring, by ring⟩
    have hle_P : leCap4 (exactCap4 (sourceToPoly4 P_stat)) P₀ := leCap4_exactCap4_of_hasCap4 hcap₀
    rw [← hex_prod]
    have hle_prod : leCap4 (exactCap4 (sourceToPoly4 (∏ R ∈ s, R ^ c))) (exactCap4 (sourceToPoly4 P_stat)) := by
      rw [hQ4, exactCap4_mul hprod_ne hQ4_ne]
      exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
    exact ⟨hle_prod.1.trans hle_P.1, hle_prod.2.1.trans hle_P.2.1,
      hle_prod.2.2.1.trans hle_P.2.2.1, hle_prod.2.2.2.trans hle_P.2.2.2⟩
  -- Bound each of the 3 disjoint families `fs_lo`, `fs_sm`, `fs_big`!
  have hcard_split : (Γ_stat.card : ℚ) ≤
      (∑ R ∈ fs_lo, ((Γ_stat.filter fun γ => evalAt2 R (M.label γ) (F.scalar γ) = 0).card : ℚ)) +
      (∑ R ∈ fs_sm, ((Γ_stat.filter fun γ => evalAt2 R (M.label γ) (F.scalar γ) = 0).card : ℚ)) +
      (∑ R ∈ fs_big, ((Γ_stat.filter fun γ => evalAt2 R (M.label γ) (F.scalar γ) = 0).card : ℚ)) := by
    have hcov_y : Γ_stat ⊆ fs_y.biUnion fun R => Γ_stat.filter fun γ => evalAt2 R (M.label γ) (F.scalar γ) = 0 := by
      intro γ hγ
      obtain ⟨R, hR, hRγ⟩ := Finset.mem_biUnion.mp (hcover hγ)
      by_cases hy : R ∈ fs_y
      · exact Finset.mem_biUnion.mpr ⟨R, hy, hRγ⟩
      · exact (hdrop R hR hy γ hγ (Finset.mem_filter.mp hRγ).2).elim
    have h1 : (Γ_stat.card : ℚ) ≤ ∑ R ∈ fs_y, ((Γ_stat.filter fun γ => evalAt2 R (M.label γ) (F.scalar γ) = 0).card : ℚ) := by
      exact_mod_cast (Finset.card_le_card hcov_y).trans Finset.card_biUnion_le
    have hpart : fs_y = fs_lo ∪ (fs_sm ∪ fs_big) := by
      ext R; simp only [fs_lo, fs_sm, fs_big, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hR; by_cases h2 : R.degreeOf 2 = 0
        · exact Or.inl ⟨hR, h2⟩
        · by_cases hm : mult R ≤ e_kill
          · exact Or.inr (Or.inl ⟨hR, Nat.pos_of_ne_zero h2, hm⟩)
          · exact Or.inr (Or.inr ⟨hR, Nat.pos_of_ne_zero h2, Nat.lt_of_not_ge hm⟩)
      · rintro (⟨hR, _⟩ | ⟨hR, _⟩ | ⟨hR, _⟩) <;> exact hR
    have hdis1 : Disjoint fs_lo (fs_sm ∪ fs_big) := by
      rw [Finset.disjoint_left]; intro R hR1 hR2
      have h0 := (Finset.mem_filter.mp hR1).2
      rcases Finset.mem_union.mp hR2 with hs | hb
      · have hpos := (Finset.mem_filter.mp hs).2.1; omega
      · have hpos := (Finset.mem_filter.mp hb).2.1; omega
    have hdis2 : Disjoint fs_sm fs_big := by
      rw [Finset.disjoint_left]; intro R hR1 hR2
      have h1 := (Finset.mem_filter.mp hR1).2.2
      have h2 := (Finset.mem_filter.mp hR2).2.2
      omega
    rw [hpart, Finset.sum_union hdis1, Finset.sum_union hdis2] at h1
    linarith
  -- 1. `fs_lo`: `static_lower_count` -> `cpConst k * P₀.1^2`!
  have hb_lo : ∑ R ∈ fs_lo, ((Γ_stat.filter fun γ => evalAt2 R (M.label γ) (F.scalar γ) = 0).card : ℚ) ≤
      (cpConst k : ℚ) * (P₀.1 : ℚ) ^ 2 := by
    have hsum_d : ∑ R ∈ fs_lo, (pCap R).1 ≤ P₀.1 := by
      have hle := (hsum_cap_le fs_lo 1
        (fun R hR => (Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).1)
        (fun R hR => Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).1))).1
      have hfold : (fs_lo.fold addCap4 (0, 0, 0, 0) pCap).1 = ∑ R ∈ fs_lo, (pCap R).1 := by
        induction fs_lo using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.fold_insert ha, Finset.sum_insert ha, addCap4]; dsimp; rw [ih]
      simpa [scaleCap4, hfold] using hle
    calc ∑ R ∈ fs_lo, ((Γ_stat.filter fun γ => evalAt2 R (M.label γ) (F.scalar γ) = 0).card : ℚ)
        ≤ ∑ R ∈ fs_lo, (cpConst k : ℚ) * ((pCap R).1 : ℚ) ^ 2 := by
          refine Finset.sum_le_sum fun R hR => ?_
          have hRy := (Finset.mem_filter.mp hR).1
          have hRfs := (Finset.mem_filter.mp hRy).1
          have hRZ := hfs_Z R hRfs
          have hR_d2 : (sourceToPoly4 R).degreeOf 2 = 0 := by
            change (sourceToPoly4 R).degreeOf (Fin.castSucc (2 : Fin 3)) = 0
            rw [sourceToPoly4_degreeOf_eq hRZ, (Finset.mem_filter.mp hR).2]
          have hPR_le : (pCap R).1 ≤ P₀.1 := by
            have := Finset.single_le_sum (f := fun x => (pCap x).1) (fun _ _ => Nat.zero_le _) hR
            omega
          have hcap_lo : HasCap4 (sourceToPoly4 R) (((pCap R).1, (pCap R).1, 0, (pCap R).1), 0) := by
            intro m hm
            have hm_ex := hR4_cap R hRfs m hm
            have hle2 : m 2 ≤ (sourceToPoly4 R).degreeOf 2 := by
              rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 2) hm
            have hCh := hR4_ch R hRfs
            simp only [Support4Cap, Set.mem_ofPred_eq] at hm_ex ⊢
            have htd : (pCap R).2.1 ≤ (pCap R).1 := hCh.2.1
            omega
          exact static_lower_count M F hlo hhi (lt_of_le_of_lt hPR_le hPlt) (hR4_ne R hRfs) hcap_lo
            ((Finset.filter_subset _ _).trans hsub)
            (fun γ hγ => (evalAt2_eq_zero_iff_staticJetPoint M F hRZ).mp (Finset.mem_filter.mp hγ).2)
      _ = (cpConst k : ℚ) * ∑ R ∈ fs_lo, ((pCap R).1 : ℚ) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (cpConst k : ℚ) * (P₀.1 : ℚ) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hsq : ∑ R ∈ fs_lo, (pCap R).1 ^ 2 ≤ (∑ R ∈ fs_lo, (pCap R).1) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => Nat.zero_le _
          exact_mod_cast hsq.trans (Nat.pow_le_pow_left hsum_d 2)
  -- 2. `fs_sm`: `excess_dichotomy_source2` + `curve_pair_bound` -> `2 * Cstat k * J4 P₀`!
  have hb_sm : ∑ R ∈ fs_sm, ((Γ_stat.filter fun γ => evalAt2 R (M.label γ) (F.scalar γ) = 0).card : ℚ) ≤
      2 * (Cstat k : ℚ) * (J4 P₀ : ℚ) := by
    have hsum_le_P0 : leCap4 (fs_sm.fold addCap4 (0, 0, 0, 0) pCap) P₀ := by
      simpa [scaleCap4] using hsum_cap_le fs_sm 1
        (fun R hR => (Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).1)
        (fun R hR => Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).1))
    calc ∑ R ∈ fs_sm, ((Γ_stat.filter fun γ => evalAt2 R (M.label γ) (F.scalar γ) = 0).card : ℚ)
        ≤ ∑ R ∈ fs_sm, 2 * (Cstat k : ℚ) * (M4 (pCap R) P₀ P₀ : ℚ) := by
          refine Finset.sum_le_sum fun R hR => ?_
          have hRy := (Finset.mem_filter.mp hR).1
          have hRfs := (Finset.mem_filter.mp hRy).1
          have hRd2 := (Finset.mem_filter.mp hR).2.1
          have hRe := (Finset.mem_filter.mp hR).2.2
          have hRZ := hfs_Z R hRfs
          have hR4i := hR4_irr R hRy
          have hR4n := hR4_ne R hRfs
          have hChR := hR4_ch R hRfs
          have hR_le_P0 : leCap4 (pCap R) P₀ := by
            have := hsum_cap_le {R} 1 (Finset.singleton_subset_iff.mpr hRfs)
              (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hRfs))
            simpa [scaleCap4, addCap4] using this
          -- `R^e * H_stat = P_stat` (`R ∤ H_stat`):
          let e := mult R
          have hfac_eq : ∃ H_stat : Source2, H_stat ≠ 0 ∧ IsZFreeSource2 H_stat ∧
              ¬ R ∣ H_stat ∧ Associated (R ^ e * H_stat) P_stat := by
            let rest := fac.filter (· ≠ R)
            have he_split : fac = Multiset.replicate e R + rest := by
              symm
              exact Multiset.filter_add_not (· = R) fac |>.symm ▸ by
                congr 1; exact (Multiset.filter_eq' fac R).symm
            refine ⟨rest.prod, fun hz => ?_, ?_, ?_, ?_⟩
            · have : fac.prod = 0 := by rw [he_split, Multiset.prod_add, hz, mul_zero]
              exact hP_stat_ne (by obtain ⟨u, hu⟩ := hfac_prod.dvd; rw [this, zero_mul] at hu; exact hu)
            · exact isZFreeSource2_of_dvd_ne hP_stat_ne hP_stat_Z
                (dvd_trans (by rw [he_split, Multiset.prod_add]; exact dvd_mul_left _ _) hfac_prod.dvd)
            · intro hdiv
              have hpr : Prime R := (hfs_irr R hRfs).prime
              obtain ⟨q, hq, hq_dvd⟩ := hpr.exists_mem_multiset_dvd hdiv
              have hq_ne : q ≠ R := (Multiset.mem_filter.mp hq).2
              have hq_mem : q ∈ fac := (Multiset.mem_filter.mp hq).1
              have hq_irr := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq_mem
              have hassoc := (hfs_irr R hRfs).associated_of_dvd hq_irr hq_dvd
              have heq_n := normalize_eq_normalize_iff.mpr (dvd_dvd_iff_associated.mpr hassoc)
              rw [UniqueFactorizationMonoid.normalize_normalized_factor R (Multiset.mem_toFinset.mp hRfs),
                UniqueFactorizationMonoid.normalize_normalized_factor q hq_mem] at heq_n
              exact hq_ne heq_n.symm
            · rw [← Multiset.prod_replicate e R, ← Multiset.prod_add, ← he_split]
              exact hfac_prod
          obtain ⟨H_stat, hH_ne, hH_Z, hR_ndvd_H, hH_assoc⟩ := hfac_eq
          obtain ⟨u_unit, hu_eq⟩ := hH_assoc
          -- Check `1 ≤ (sourceToPoly4 R).degreeOf 2 < p7000` and `pderiv 2 R ≠ 0`:
          have hRE : 1 ≤ (sourceToPoly4 R).degreeOf 2 := by
            change 1 ≤ (sourceToPoly4 R).degreeOf (Fin.castSucc (2 : Fin 3))
            rw [sourceToPoly4_degreeOf_eq hRZ]; exact hRd2
          have hu1 : 1 ≤ (pCap R).2.2.1 := by
            rw [MvPolynomial.degreeOf_eq_sup] at hRE
            obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup' (MvPolynomial.support_nonempty.mpr hR4n) (fun m : Fin 4 →₀ ℕ => m 2)
            have hm2 : 1 ≤ m 2 := by
              have : m 2 = (sourceToPoly4 R).support.sup (fun s : Fin 4 →₀ ℕ => s 2) := by
                rw [← Finset.sup'_eq_sup]; exact hmax.symm
              omega
            exact hm2.trans (hR4_cap R hRfs m hm).2.1
          have hd1 : 1 ≤ (pCap R).1 := by
            have := hChR; rcases hpc : pCap R with ⟨d, t', u', w'⟩
            rw [hpc] at hu1 this; change u' ≤ t' ∧ t' ≤ d ∧ _ at this; dsimp at hu1 ⊢; omega
          have ht1 : 1 ≤ (pCap R).2.1 := by
            have := hChR; rcases hpc : pCap R with ⟨d, t', u', w'⟩
            rw [hpc] at hu1 this; change u' ≤ t' ∧ t' ≤ d ∧ _ at this; dsimp at hu1 ⊢; omega
          have hw2 : 2 ≤ (pCap R).2.2.2 := by
            have := hChR; rcases hpc : pCap R with ⟨d, t', u', w'⟩
            rw [hpc] at hu1 this; change u' ≤ t' ∧ t' ≤ d ∧ max t' (2 * u') ≤ w' ∧ _ at this; dsimp at hu1 ⊢; omega
          have hR2_lt : R.degreeOf 2 < p7000 := by
            have h1 : R.degreeOf 2 = (sourceToPoly4 R).degreeOf (Fin.castSucc (2 : Fin 3)) :=
              (sourceToPoly4_degreeOf_eq hRZ 2).symm
            have h2 : (sourceToPoly4 R).degreeOf 2 ≤ (pCap R).2.2.1 := by
              rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.sup_le fun m hm => (hR4_cap R hRfs m hm).2.1
            have h3 : (pCap R).2.2.1 ≤ (pCap R).1 := by
              have := hChR; rcases hpc : pCap R with ⟨d, t', u', w'⟩
              rw [hpc] at this; change u' ≤ t' ∧ t' ≤ d ∧ _ at this; dsimp at *; omega
            have h4 : (pCap R).1 ≤ P₀.1 := hR_le_P0.1
            change R.degreeOf 2 = (sourceToPoly4 R).degreeOf 2 at h1
            omega
          have hR2_ne : MvPolynomial.pderiv 2 R ≠ 0 := by
            have hK : CharP K p7000 := by unfold p7000; infer_instance
            have hL : CharP L p7000 := charP_of_injective_algebraMap (algebraMap K L).injective p7000
            have hSP : CharP SeedPoly p7000 := inferInstance
            have hPSP : CharP (Polynomial SeedPoly) p7000 := inferInstance
            obtain ⟨e0, he0, hmax⟩ := Finset.exists_mem_eq_sup' (MvPolynomial.support_nonempty.mpr (hfs_irr R hRfs).ne_zero)
              (fun e' : Fin 3 →₀ ℕ => e' 2)
            have he2 : e0 2 = R.degreeOf 2 := by rw [MvPolynomial.degreeOf_eq_sup, ← Finset.sup'_eq_sup]; exact hmax.symm
            intro h0
            have hc := congrArg (fun p : Source2 => p.coeff (e0 - Finsupp.single 2 1)) h0
            rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_pderiv] at hc
            have hsub_e : e0 - Finsupp.single 2 1 + Finsupp.single 2 1 = e0 := by
              ext j; fin_cases j <;> simp <;> omega
            rw [hsub_e] at hc
            have hne_c : R.coeff e0 ≠ 0 := MvPolynomial.mem_support_iff.mp he0
            have hnat_ne : (((e0 - Finsupp.single (2 : Fin 3) 1 : Fin 3 →₀ ℕ) 2 : ℕ) + 1 : Polynomial SeedPoly) ≠ 0 := by
              have hval : (e0 - Finsupp.single (2 : Fin 3) 1 : Fin 3 →₀ ℕ) 2 + 1 = e0 2 := by
                have := congrArg (fun f : Fin 3 →₀ ℕ => f 2) hsub_e
                simpa [Finsupp.add_apply, Finsupp.single_apply] using this
              rw [← Nat.cast_add_one, hval]
              intro hz
              have hdiv : p7000 ∣ e0 2 := (CharP.cast_eq_zero_iff (Polynomial SeedPoly) p7000 (e0 2)).mp hz
              have := Nat.le_of_dvd (by omega) hdiv
              omega
            exact mul_ne_zero hne_c hnat_ne hc
          let Γ_R := Γ_stat.filter fun γ => evalAt2 R (M.label γ) (F.scalar γ) = 0
          let Γ_d := Γ_R.filter fun γ => evalAt2 (MvPolynomial.pderiv 2 R) (M.label γ) (F.scalar γ) = 0
          let Γ_h := Γ_R.filter fun γ => evalAt2 H_stat (M.label γ) (F.scalar γ) = 0
          have hcov_R : Γ_R ⊆ Γ_d ∪ Γ_h := by
            intro γ hγ
            have hγS := (Finset.mem_filter.mp hγ).1
            let hA : Finset I := (F.mark γ (hsub hγS)).bad.support
            have hA_card : T7000 ≤ hA.card := (F.mark γ (hsub hγS)).bad.agreement
            obtain ⟨A', hA'_sub, hA'_card⟩ := Finset.exists_subset_card_eq hA_card
            have hexP : (e_kill : ℤ) * (((A'.card + 2 + poles.card * h : ℕ) : ℤ) - (k : ℤ)) <
                excess2 Crt poles wordL A' k (R ^ e * (H_stat * P_mov)) := by
              have hunit_mul : R ^ e * (H_stat * P_mov) = (u_unit⁻¹ : Source2ˣ) * (P_stat * P_mov) := by
                calc R ^ e * (H_stat * P_mov)
                    = ((u_unit⁻¹ : Source2ˣ) * (u_unit : Source2ˣ)) * (R ^ e * H_stat) * P_mov := by
                        rw [Units.inv_mul, one_mul, mul_assoc]
                  _ = (u_unit⁻¹ : Source2ˣ) * ((R ^ e * H_stat * (u_unit : Source2ˣ)) * P_mov) := by ring
                  _ = (u_unit⁻¹ : Source2ˣ) * (P_stat * P_mov) := by rw [hu_eq]
              have heq_ex : excess2 Crt poles wordL A' k (R ^ e * (H_stat * P_mov)) =
                  excess2 Crt poles wordL A' k (P_stat * P_mov) := by
                have hadd := excess2_mul Crt poles wordL A' hk2 (u_unit⁻¹.ne_zero) hP_ne
                have hu0 : excess2 Crt poles wordL A' k (u_unit⁻¹ : Source2ˣ) = 0 :=
                  excess2_unit_eq_zero Crt poles wordL A' hk2 u_unit⁻¹
                rw [hunit_mul, hadd, hu0, zero_add]
              rw [heq_ex]
              have hge := excess2_ge_of_mem Crt poles hk2 A' hP_ne hamb hphys hpole
              rw [hA'_card] at hge ⊢
              exact lt_of_lt_of_le hex_gap hge
            have hdic := excess_dichotomy_source2 Crt poles wordL A' hk2 (by rw [hA'_card]; exact hgap_nn)
              (hfs_irr R hRfs).ne_zero (mul_ne_zero hH_ne hP_mov_ne) hR2_ne hRe hexP
              (hres γ hγS) hnode (hdvd_den γ hγS) (hdeg_le γ (hsub hγS))
              (fun j hj => by
                have hh := (F.mark γ (hsub hγS)).scalar_hits j (hA'_sub hj)
                have hlift : (liftPoly (F.scalar γ)).eval (nodeL j) =
                    algebraMap K L ((F.scalar γ).eval (node j)) := by
                  rw [liftPoly, nodeL, Polynomial.eval_map, Polynomial.eval₂_at_apply]
                rw [hlift, hh])
            rcases hdic with hd | hh
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, hd⟩)
            · rw [evalAt2_mul] at hh
              exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, (mul_eq_zero.mp hh).resolve_right (hno_mov γ hγS)⟩)
          have hcard_R : (Γ_R.card : ℚ) ≤ (Γ_d.card : ℚ) + (Γ_h.card : ℚ) := by
            exact_mod_cast (Finset.card_le_card hcov_R).trans (Finset.card_union_le _ _)
          have hR2_Z : IsZFreeSource2 (MvPolynomial.pderiv 2 R) := isZFreeSource2_pderiv2 hRZ
          have hR2_to4_eq : sourceToPoly4 (MvPolynomial.pderiv 2 R) = MvPolynomial.pderiv 2 (sourceToPoly4 R) := by
            have hdeg_le_p : ∀ e ∈ R.support, e 2 < p7000 := fun e he => by
              have : e 2 ≤ R.degreeOf 2 := by
                rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun e' : Fin 3 →₀ ℕ => e' 2) he
              omega
            have hcoeff_zf : ∀ (S : Source2), IsZFreeSource2 S → ∀ (m : Fin 4 →₀ ℕ),
                (sourceToPoly4 S).coeff m =
                  if m 3 = 0 then
                    algebraMap (Polynomial L) BaseField
                      (∑ a ∈ (S.coeff (Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2])).support,
                        Polynomial.monomial a (((S.coeff (Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2])).coeff a).coeff 0))
                  else 0 := by
              intro S hS m
              change (MvPolynomial.map (algebraMap (Polynomial L) BaseField) (Koala7000.Anchor25Q.toPoly4 S)).coeff m = _
              rw [MvPolynomial.coeff_map, sourceToPoly4_eq_of_zFree hS, MvPolynomial.coeff_sum]
              by_cases hm3 : m 3 = 0
              · rw [ite_eq_left hm3]
                let e : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2]
                have he_emb : Finsupp.embDomain Fin.castSuccEmb e = m := by
                  ext k; fin_cases k
                  · exact Finsupp.embDomain_apply_self Fin.castSuccEmb e 0
                  · exact Finsupp.embDomain_apply_self Fin.castSuccEmb e 1
                  · exact Finsupp.embDomain_apply_self Fin.castSuccEmb e 2
                  · simp [Finsupp.embDomain_notin_range, hm3]
                by_cases he : e ∈ S.support
                · rw [Finset.sum_eq_single e]
                  · rw [MvPolynomial.coeff_monomial, ite_eq_left he_emb]
                  · intro e' _ hne; rw [MvPolynomial.coeff_monomial,
                      ite_eq_right (fun heq => hne (Finsupp.embDomain_injective Fin.castSuccEmb (heq.trans he_emb.symm)))]
                  · intro hn; exact (hn he).elim
                · have hzero : S.coeff e = 0 := MvPolynomial.notMem_support_iff.mp he
                  rw [Finset.sum_eq_zero fun e' he' => by
                    rw [MvPolynomial.coeff_monomial,
                      ite_eq_right (fun heq => he (by
                        have : e' = e := Finsupp.embDomain_injective Fin.castSuccEmb (heq.trans he_emb.symm)
                        exact this ▸ he'))]]
                  simp [e, hzero]
              · rw [ite_eq_right hm3]
                rw [Finset.sum_eq_zero fun e' _ => by
                  rw [MvPolynomial.coeff_monomial, ite_eq_right (fun heq => hm3 (by
                    rw [← heq]; simp [Finsupp.embDomain_notin_range]))], map_zero]
            have hK : CharP K p7000 := by unfold p7000; infer_instance
            have hL : CharP L p7000 := charP_of_injective_algebraMap (algebraMap K L).injective p7000
            have hSP : CharP SeedPoly p7000 := inferInstance
            have hPSP : CharP (Polynomial SeedPoly) p7000 := inferInstance
            apply MvPolynomial.ext; intro m
            rw [MvPolynomial.coeff_pderiv, hcoeff_zf _ hR2_Z m, hcoeff_zf _ hRZ (m + Finsupp.single (2 : Fin 4) 1)]
            by_cases hm3 : m 3 = 0
            · have hm3' : (m + Finsupp.single (2 : Fin 4) 1 : Fin 4 →₀ ℕ) 3 = 0 := by
                simp [Finsupp.add_apply, Finsupp.single_apply, hm3]
              rw [ite_eq_left hm3, ite_eq_left hm3']
              set e : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2]
              have he1 : Finsupp.equivFunOnFinite.symm
                  ![(m + Finsupp.single (2 : Fin 4) 1 : Fin 4 →₀ ℕ) 0,
                    (m + Finsupp.single (2 : Fin 4) 1 : Fin 4 →₀ ℕ) 1,
                    (m + Finsupp.single (2 : Fin 4) 1 : Fin 4 →₀ ℕ) 2] =
                  e + Finsupp.single (2 : Fin 3) 1 := by
                ext j; fin_cases j <;> simp [e, Finsupp.add_apply, Finsupp.single_apply]
              rw [he1]
              have hpoly_eq : (∑ a ∈ ((MvPolynomial.pderiv 2 R).coeff e).support,
                    Polynomial.monomial a ((((MvPolynomial.pderiv 2 R).coeff e).coeff a).coeff 0)) =
                  (∑ a ∈ (R.coeff (e + Finsupp.single (2 : Fin 3) 1)).support,
                    Polynomial.monomial a (((R.coeff (e + Finsupp.single (2 : Fin 3) 1)).coeff a).coeff 0)) *
                    ((m 2 + 1 : ℕ) : Polynomial L) := by
                apply Polynomial.ext; intro a
                rw [Polynomial.finsetSum_coeff, ← Polynomial.C_eq_natCast, mul_comm,
                  Polynomial.coeff_C_mul, mul_comm, Polynomial.finsetSum_coeff]
                have hc2 : (((MvPolynomial.pderiv 2 R).coeff e).coeff a).coeff 0 =
                    (((R.coeff (e + Finsupp.single (2 : Fin 3) 1)).coeff a).coeff 0) * ((m 2 + 1 : ℕ) : L) := by
                  rw [MvPolynomial.coeff_pderiv,
                    show (↑(e 2) + 1 : Polynomial SeedPoly) = Polynomial.C ((m 2 + 1 : ℕ) : SeedPoly) by
                      have he2 : e 2 = m 2 := by simp [e]
                      rw [he2, Polynomial.C_eq_natCast, Nat.cast_add, Nat.cast_one],
                    mul_comm, Polynomial.coeff_C_mul,
                    show ((m 2 + 1 : ℕ) : SeedPoly) = MvPolynomial.C ((m 2 + 1 : ℕ) : L) by simp,
                    MvPolynomial.coeff_C_mul, mul_comm]
                by_cases ha : a ∈ (R.coeff (e + Finsupp.single (2 : Fin 3) 1)).support
                · have ha_d : a ∈ ((MvPolynomial.pderiv 2 R).coeff e).support := by
                    by_contra hnot
                    have hzero := Polynomial.notMem_support_iff.mp hnot
                    rw [MvPolynomial.coeff_pderiv,
                      show (↑(e 2) + 1 : Polynomial SeedPoly) = Polynomial.C ((m 2 + 1 : ℕ) : SeedPoly) by
                        have he2 : e 2 = m 2 := by simp [e]
                        rw [he2, Polynomial.C_eq_natCast, Nat.cast_add, Nat.cast_one],
                      mul_comm, Polynomial.coeff_C_mul] at hzero
                    have hlt : m 2 + 1 < p7000 := by
                      by_cases hmem : e + Finsupp.single (2 : Fin 3) 1 ∈ R.support
                      · have := hdeg_le_p _ hmem
                        simp [e, Finsupp.add_apply, Finsupp.single_apply] at this; exact this
                      · exact absurd (MvPolynomial.notMem_support_iff.mp hmem ▸ ha) (by simp)
                    have hnat_ne : ((m 2 + 1 : ℕ) : SeedPoly) ≠ 0 := fun hz => by
                      have hdiv := (CharP.cast_eq_zero_iff SeedPoly p7000 (m 2 + 1)).mp hz
                      have := Nat.le_of_dvd (Nat.succ_pos _) hdiv; omega
                    exact mul_ne_zero hnat_ne (Polynomial.mem_support_iff.mp ha) hzero
                  rw [Finset.sum_eq_single a (fun a' _ hne => by rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne hne.symm])
                      (fun hn => (hn ha_d).elim),
                    Finset.sum_eq_single a (fun a' _ hne => by rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne hne.symm])
                      (fun hn => (hn ha).elim),
                    Polynomial.coeff_monomial, Polynomial.coeff_monomial,
                    Finsupp.single_eq_same, Finsupp.single_eq_same, hc2]
                · rw [Finset.sum_eq_zero fun a' ha' => by
                      by_cases h : a' = a
                      · subst h
                        exfalso; apply ha; rw [Polynomial.mem_support_iff]
                        intro hz; apply Polynomial.mem_support_iff.mp ha'
                        rw [MvPolynomial.coeff_pderiv,
                          show (↑(e 2) + 1 : Polynomial SeedPoly) = Polynomial.C ((m 2 + 1 : ℕ) : SeedPoly) by
                            have he2 : e 2 = m 2 := by simp [e]
                            rw [he2, Polynomial.C_eq_natCast, Nat.cast_add, Nat.cast_one],
                          mul_comm, Polynomial.coeff_C_mul, hz, mul_zero]
                      · rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (Ne.symm h)],
                    Finset.sum_eq_zero fun a' ha' => by
                      rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (fun h : a = a' => ha (h ▸ ha'))],
                    zero_mul]
              rw [hpoly_eq, map_mul, map_natCast]
              push_cast; ring
            · have hm3' : (m + Finsupp.single (2 : Fin 4) 1 : Fin 4 →₀ ℕ) 3 ≠ 0 := by
                simp [Finsupp.add_apply, Finsupp.single_apply, hm3]
              rw [ite_eq_right hm3, ite_eq_right hm3', zero_mul]
          have hR2_cap : HasCap4 (sourceToPoly4 (MvPolynomial.pderiv 2 R)) (pCap R, 0) := by
            rw [hR2_to4_eq]
            intro m hm
            rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
            have hsp : m + Finsupp.single 2 1 ∈ (sourceToPoly4 R).support :=
              MvPolynomial.mem_support_iff.mpr fun h0 => hm (by rw [h0, zero_mul])
            have hc := hR4_cap R hRfs (m + Finsupp.single 2 1) hsp
            simp only [Support4Cap, Set.mem_ofPred_eq, Finsupp.add_apply, Finsupp.single_apply] at hc ⊢
            refine ⟨by omega, by omega, by omega, by omega⟩
          have hR2_ndvd : ¬ sourceToPoly4 R ∣ sourceToPoly4 (MvPolynomial.pderiv 2 R) := by
            intro hd
            have hR2_4_ne : sourceToPoly4 (MvPolynomial.pderiv 2 R) ≠ 0 := fun hz => by
              have h1 := isZFreeSource2_isOnePole hR2_Z
              have ht0 : Koala7000.Anchor25Q.toPoly4 (MvPolynomial.pderiv 2 R) = 0 :=
                MvPolynomial.map_injective _ (IsFractionRing.injective (Polynomial L) BaseField) (by simpa [sourceToPoly4] using hz)
              exact hR2_ne (by rw [← Koala7000.Anchor25Q.ofPoly4_toPoly4 h1, ht0, map_zero])
            obtain ⟨Q4, hQ4⟩ := hd
            have hQ4_ne : Q4 ≠ 0 := fun h0 => hR2_4_ne (by rw [hQ4, h0, mul_zero])
            have hdeg_le := MvPolynomial.degreeOf_mul_eq (n := (2 : Fin 4)) hR4n hQ4_ne
            rw [← hQ4] at hdeg_le
            have hdeg_lt : (sourceToPoly4 (MvPolynomial.pderiv 2 R)).degreeOf 2 < (sourceToPoly4 R).degreeOf 2 := by
              rw [hR2_to4_eq, MvPolynomial.degreeOf_eq_sup]
              have hne_s := MvPolynomial.support_nonempty.mpr (hR2_to4_eq ▸ hR2_4_ne)
              obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup' hne_s (fun m : Fin 4 →₀ ℕ => m 2)
              have hm_eq : m 2 = (MvPolynomial.pderiv 2 (sourceToPoly4 R)).support.sup (fun s : Fin 4 →₀ ℕ => s 2) := by
                rw [← Finset.sup'_eq_sup]; exact hmax.symm
              rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
              have hsp : m + Finsupp.single 2 1 ∈ (sourceToPoly4 R).support :=
                MvPolynomial.mem_support_iff.mpr fun h0 => hm (by rw [h0, zero_mul])
              have hle_s : (m + Finsupp.single (2 : Fin 4) 1 : Fin 4 →₀ ℕ) 2 ≤ (sourceToPoly4 R).degreeOf 2 := by
                rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 2) hsp
              simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte] at hle_s
              omega
            omega
          have hH_cap : HasCap4 (sourceToPoly4 H_stat) (P₀, 0) := by
            have hdvdH : sourceToPoly4 H_stat ∣ sourceToPoly4 P_stat := by
              have h1 : H_stat ∣ P_stat := ⟨R ^ e * (u_unit : Source2), by rw [← hu_eq]; ring⟩
              rw [sourceToPoly4_eq_hom, sourceToPoly4_eq_hom]
              exact map_dvd sourceToPoly4Hom h1
            obtain ⟨Q4, hQ4⟩ := hdvdH
            have hH4_ne : sourceToPoly4 H_stat ≠ 0 := fun hz => by
              have h1 := isZFreeSource2_isOnePole hH_Z
              have ht0 : Koala7000.Anchor25Q.toPoly4 H_stat = 0 :=
                MvPolynomial.map_injective _ (IsFractionRing.injective (Polynomial L) BaseField) (by simpa [sourceToPoly4] using hz)
              exact hH_ne (by rw [← Koala7000.Anchor25Q.ofPoly4_toPoly4 h1, ht0, map_zero])
            have hQ4_ne : Q4 ≠ 0 := fun h0 => hP4_ne (by rw [hQ4, h0, mul_zero])
            have hle_H : leCap4 (exactCap4 (sourceToPoly4 H_stat)) P₀ := by
              have h1 : leCap4 (exactCap4 (sourceToPoly4 H_stat)) (exactCap4 (sourceToPoly4 P_stat)) := by
                rw [hQ4, exactCap4_mul hH4_ne hQ4_ne]
                exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
              have h2 := leCap4_exactCap4_of_hasCap4 hcap₀
              exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩
            exact hasCap4_mono (leClass4_mk hle_H.1 hle_H.2.1 hle_H.2.2.1 hle_H.2.2.2 le_rfl)
              (hasCap4_exactCap4 (sourceToPoly4_isZFree hH_Z))
          have hH_ndvd : ¬ sourceToPoly4 R ∣ sourceToPoly4 H_stat := by
            intro hd
            have hprim := isPrimitiveX_of_irred_zFree (hfs_irr R hRfs) hRZ (Finset.mem_filter.mp hRy).2
            obtain ⟨G0, _, hG0⟩ := Koala7000.Anchor25Q.gauss_lemma_onePole
              (isZFreeSource2_isOnePole hRZ) (isZFreeSource2_isOnePole hH_Z) hprim hd
            exact hR_ndvd_H ⟨G0, hG0⟩
          have hbd_d : (Γ_d.card : ℚ) ≤ (Cstat k : ℚ) * (M4 (pCap R) P₀ P₀ : ℚ) := by
            have h1 := curve_pair_bound M F hlo hhi hChR hChR hd1 ht1 hu1 hw2
              (lt_of_le_of_lt hR_le_P0.1 hPlt) hR4i (hR4_cap R hRfs) hR2_cap hR2_ndvd
              ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hsub))
              (fun γ hγ => (evalAt2_eq_zero_iff_staticJetPoint M F hRZ).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2)
              (fun γ hγ => (evalAt2_eq_zero_iff_staticJetPoint M F hR2_Z).mp (Finset.mem_filter.mp hγ).2)
            have hmono : M4 (pCap R) (pCap R) (pCap R) ≤ M4 (pCap R) P₀ P₀ :=
              M4_mono hChR hChR hChR hCh₀ hChR hCh₀ (leCap4_refl _) hR_le_P0 hR_le_P0
            exact h1.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hmono) (Nat.cast_nonneg _))
          have hbd_h : (Γ_h.card : ℚ) ≤ (Cstat k : ℚ) * (M4 (pCap R) P₀ P₀ : ℚ) := by
            have h1 := curve_pair_bound M F hlo hhi hChR hCh₀ hd1 ht1 hu1 hw2
              (lt_of_le_of_lt hR_le_P0.1 hPlt) hR4i (hR4_cap R hRfs) hH_cap hH_ndvd
              ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hsub))
              (fun γ hγ => (evalAt2_eq_zero_iff_staticJetPoint M F hRZ).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2)
              (fun γ hγ => (evalAt2_eq_zero_iff_staticJetPoint M F hH_Z).mp (Finset.mem_filter.mp hγ).2)
            have hmono : M4 (pCap R) (pCap R) P₀ ≤ M4 (pCap R) P₀ P₀ :=
              M4_mono hChR hChR hChR hCh₀ hCh₀ hCh₀ (leCap4_refl _) hR_le_P0 (leCap4_refl _)
            exact h1.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hmono) (Nat.cast_nonneg _))
          linarith
      _ = 2 * (Cstat k : ℚ) * ∑ R ∈ fs_sm, (M4 (pCap R) P₀ P₀ : ℚ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (Cstat k : ℚ) * (J4 P₀ : ℚ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsum_m : ∑ R ∈ fs_sm, M4 (pCap R) P₀ P₀ = M4 (fs_sm.fold addCap4 (0, 0, 0, 0) pCap) P₀ P₀ :=
            M4_left_sum fs_sm pCap P₀ P₀
          have hle_j : M4 (fs_sm.fold addCap4 (0, 0, 0, 0) pCap) P₀ P₀ ≤ J4 P₀ := by
            rw [← M4_diag]
            exact M4_mono (chamber4_sum fs_sm pCap fun R hR => hR4_ch R (Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).1)
              hCh₀ hCh₀ hCh₀ hCh₀ hCh₀ hsum_le_P0 (leCap4_refl _) (leCap4_refl _)
          exact_mod_cast hsum_m.symm ▸ hle_j
  -- 3. `fs_big`: `GraphSurface7044.graph_surface_bound` + superadditivity scaled by `(e_kill + 1)`!
  have hb_big : ∑ R ∈ fs_big, ((Γ_stat.filter fun γ => evalAt2 R (M.label γ) (F.scalar γ) = 0).card : ℚ) ≤
      ((5 * Cstat k + 3 * ((k + 1) * k) : ℕ) : ℚ) / (((e_kill + 1) ^ 3 : ℕ) : ℚ) * (J4 P₀ : ℚ) +
      ((2 * ((k + 1) * k) : ℕ) : ℚ) / (((e_kill + 1) ^ 2 : ℕ) : ℚ) * (M4 P₀ P₀ ray3 : ℚ) := by
    have hscale_le : leCap4 (scaleCap4 (e_kill + 1) (fs_big.fold addCap4 (0, 0, 0, 0) pCap)) P₀ :=
      hsum_cap_le fs_big (e_kill + 1)
        (fun R hR => (Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).1)
        (fun R hR => (Finset.mem_filter.mp hR).2.2)
    have hJ_big : ((e_kill + 1 : ℕ) : ℤ) ^ 3 * ∑ R ∈ fs_big, J4 (pCap R) ≤ J4 P₀ := by
      have h1 := J4_sum_le fs_big pCap fun R hR => hR4_ch R (Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).1
      have h2 := J4_scale (e_kill + 1) (fs_big.fold addCap4 (0, 0, 0, 0) pCap)
      have h3 := J4_mono (chamber4_scale (chamber4_sum fs_big pCap fun R hR => hR4_ch R (Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).1) _)
        hCh₀ hscale_le
      calc ((e_kill + 1 : ℕ) : ℤ) ^ 3 * ∑ R ∈ fs_big, J4 (pCap R)
          ≤ ((e_kill + 1 : ℕ) : ℤ) ^ 3 * J4 (fs_big.fold addCap4 (0, 0, 0, 0) pCap) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = J4 (scaleCap4 (e_kill + 1) (fs_big.fold addCap4 (0, 0, 0, 0) pCap)) := h2.symm
        _ ≤ J4 P₀ := h3
    have hM_big : ((e_kill + 1 : ℕ) : ℤ) ^ 2 * ∑ R ∈ fs_big, M4 (pCap R) (pCap R) ray3 ≤ M4 P₀ P₀ ray3 := by
      have h1 := M4_ray3_sum_le fs_big pCap fun R hR => hR4_ch R (Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).1
      have h2 := M4_ray3_scale (e_kill + 1) (fs_big.fold addCap4 (0, 0, 0, 0) pCap)
      have h3 := M4_mono (chamber4_scale (chamber4_sum fs_big pCap fun R hR => hR4_ch R (Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).1) _)
        hCh₀ (chamber4_scale (chamber4_sum fs_big pCap fun R hR => hR4_ch R (Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).1) _)
        hCh₀ chamber4_ray3 chamber4_ray3 hscale_le hscale_le (leCap4_refl _)
      calc ((e_kill + 1 : ℕ) : ℤ) ^ 2 * ∑ R ∈ fs_big, M4 (pCap R) (pCap R) ray3
          ≤ ((e_kill + 1 : ℕ) : ℤ) ^ 2 * M4 (fs_big.fold addCap4 (0, 0, 0, 0) pCap) (fs_big.fold addCap4 (0, 0, 0, 0) pCap) ray3 :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = M4 (scaleCap4 (e_kill + 1) (fs_big.fold addCap4 (0, 0, 0, 0) pCap)) (scaleCap4 (e_kill + 1) (fs_big.fold addCap4 (0, 0, 0, 0) pCap)) ray3 := h2.symm
        _ ≤ M4 P₀ P₀ ray3 := h3
    have hsum_graph : ∑ R ∈ fs_big, ((Γ_stat.filter fun γ => evalAt2 R (M.label γ) (F.scalar γ) = 0).card : ℚ) ≤
        ((5 * Cstat k + 3 * ((k + 1) * k) : ℕ) : ℚ) * (∑ R ∈ fs_big, (J4 (pCap R) : ℚ)) +
        ((2 * ((k + 1) * k) : ℕ) : ℚ) * (∑ R ∈ fs_big, (M4 (pCap R) (pCap R) ray3 : ℚ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun R hR => ?_
      have hRy := (Finset.mem_filter.mp hR).1
      have hRfs := (Finset.mem_filter.mp hRy).1
      have hRZ := hfs_Z R hRfs
      have hRE : 1 ≤ (sourceToPoly4 R).degreeOf 2 := by
        change 1 ≤ (sourceToPoly4 R).degreeOf (Fin.castSucc (2 : Fin 3))
        rw [sourceToPoly4_degreeOf_eq hRZ]; exact (Finset.mem_filter.mp hR).2.1
      have hu1 : 1 ≤ (pCap R).2.2.1 := by
        rw [MvPolynomial.degreeOf_eq_sup] at hRE
        obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup' (MvPolynomial.support_nonempty.mpr (hR4_ne R hRfs)) (fun m : Fin 4 →₀ ℕ => m 2)
        have hm2 : 1 ≤ m 2 := by
          have : m 2 = (sourceToPoly4 R).support.sup (fun s : Fin 4 →₀ ℕ => s 2) := by
            rw [← Finset.sup'_eq_sup]; exact hmax.symm
          omega
        exact hm2.trans (hR4_cap R hRfs m hm).2.1
      have hPR_le : (pCap R).1 ≤ P₀.1 := by
        have := hsum_cap_le {R} 1 (Finset.singleton_subset_iff.mpr hRfs)
          (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hRfs))
        simpa [scaleCap4, addCap4] using this.1
      have hwtR : TrueWeightLT (sourceToPoly4 R) k p7000 := by
        have hdvd4 : sourceToPoly4 R ∣ sourceToPoly4 P_stat := by
          rw [sourceToPoly4_eq_hom, sourceToPoly4_eq_hom]
          exact map_dvd sourceToPoly4Hom ((Multiset.dvd_prod (Multiset.mem_toFinset.mp hRfs)).trans hfac_prod.dvd)
        obtain ⟨Q4, hQ4⟩ := hdvd4
        have hQ4_ne : Q4 ≠ 0 := fun h0 => hP4_ne (by rw [hQ4, h0, mul_zero])
        have hQ4_Z : IsZFree Q4 := fun m hm => by
          have hle : Q4.degreeOf 3 ≤ (sourceToPoly4 P_stat).degreeOf 3 := by
            rw [hQ4, MvPolynomial.degreeOf_mul_eq (hR4_ne R hRfs) hQ4_ne]; omega
          have h0 : (sourceToPoly4 P_stat).degreeOf 3 = 0 := by
            rw [MvPolynomial.degreeOf_eq_sup]
            exact Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs => by rw [sourceToPoly4_isZFree hP_stat_Z s hs])
          have hm3 : m 3 ≤ Q4.degreeOf 3 := by
            rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) hm
          omega
        exact (Koala7000.StaticSurface.trueWeightLT_of_dvd (sourceToPoly4_isZFree hRZ) hQ4_Z
          (hR4_ne R hRfs) hQ4_ne (hQ4 ▸ hwt₀)).1
      have hgb := Koala7044.Graph.graph_surface_bound M F hlo hhi (hR4_ch R hRfs) hu1
        (lt_of_le_of_lt hPR_le hPlt) (hR4_irr R hRy) (hR4_cap R hRfs) hRE hwtR
        ((Finset.filter_subset _ _).trans hsub)
        (fun γ hγ => (evalAt2_eq_zero_iff_staticJetPoint M F hRZ).mp (Finset.mem_filter.mp hγ).2)
      have htot : Koala7044.Graph.total (pCap R) k =
          ((5 * Cstat k + 3 * ((k + 1) * k) : ℕ) : ℚ) * (J4 (pCap R) : ℚ) +
          ((2 * ((k + 1) * k) : ℕ) : ℚ) * (M4 (pCap R) (pCap R) ray3 : ℚ) := by
        unfold Koala7044.Graph.total Koala7044.Graph.mix
        push_cast; ring
      exact hgb.trans (le_of_eq htot)
    have hm3_pos : (0 : ℚ) < (((e_kill + 1) ^ 3 : ℕ) : ℚ) := by positivity
    have hm2_pos : (0 : ℚ) < (((e_kill + 1) ^ 2 : ℕ) : ℚ) := by positivity
    have hJq : ∑ R ∈ fs_big, (J4 (pCap R) : ℚ) ≤ (J4 P₀ : ℚ) / (((e_kill + 1) ^ 3 : ℕ) : ℚ) := by
      rw [le_div_iff₀ hm3_pos]
      have hcast : (∑ R ∈ fs_big, (J4 (pCap R) : ℚ)) * (((e_kill + 1) ^ 3 : ℕ) : ℚ) =
          ((((e_kill + 1 : ℕ) : ℤ) ^ 3 * ∑ R ∈ fs_big, J4 (pCap R) : ℤ) : ℚ) := by push_cast; ring
      rw [hcast]
      exact_mod_cast hJ_big
    have hMq : ∑ R ∈ fs_big, (M4 (pCap R) (pCap R) ray3 : ℚ) ≤ (M4 P₀ P₀ ray3 : ℚ) / (((e_kill + 1) ^ 2 : ℕ) : ℚ) := by
      rw [le_div_iff₀ hm2_pos]
      have hcast : (∑ R ∈ fs_big, (M4 (pCap R) (pCap R) ray3 : ℚ)) * (((e_kill + 1) ^ 2 : ℕ) : ℚ) =
          ((((e_kill + 1 : ℕ) : ℤ) ^ 2 * ∑ R ∈ fs_big, M4 (pCap R) (pCap R) ray3 : ℤ) : ℚ) := by push_cast; ring
      rw [hcast]
      exact_mod_cast hM_big
    have h1 := mul_le_mul_of_nonneg_left hJq (Nat.cast_nonneg (5 * Cstat k + 3 * ((k + 1) * k)))
    have h2 := mul_le_mul_of_nonneg_left hMq (Nat.cast_nonneg (2 * ((k + 1) * k)))
    have hdiv1 : ((5 * Cstat k + 3 * ((k + 1) * k) : ℕ) : ℚ) * ((J4 P₀ : ℚ) / (((e_kill + 1) ^ 3 : ℕ) : ℚ)) =
        ((5 * Cstat k + 3 * ((k + 1) * k) : ℕ) : ℚ) / (((e_kill + 1) ^ 3 : ℕ) : ℚ) * (J4 P₀ : ℚ) := by ring
    have hdiv2 : ((2 * ((k + 1) * k) : ℕ) : ℚ) * ((M4 P₀ P₀ ray3 : ℚ) / (((e_kill + 1) ^ 2 : ℕ) : ℚ)) =
        ((2 * ((k + 1) * k) : ℕ) : ℚ) / (((e_kill + 1) ^ 2 : ℕ) : ℚ) * (M4 P₀ P₀ ray3 : ℚ) := by ring
    linarith
  unfold excessTotal
  linarith

end
end Koala7060.StaticExcess
