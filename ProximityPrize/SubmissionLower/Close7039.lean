import ProximityPrize.SubmissionLower.Mount7039
import ProximityPrize.SubmissionLower.MasterBridge7060
import ProximityPrize.SubmissionLower.StaticExcess7060

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleWindow7000

open Koala7060.Protocol
open Koala7000.MiddleBanks (WindowCert MiddleBanksData rowGap)
open Koala7014.Bezout4Cap (Cap4 Chamber4 addCap4 leCap4 leCap4_refl leCap4_trans
  cap4OfRow HasCap4 hasCap4_mono J4 M4 J4_nonneg M4_nonneg chamber4_ray3)
open Koala7000.StaticDiff (IsZFree zCoeff b7000 Cstat csConst cpConst isZFree_C
  isZFree_zCoeff hasCap4_zCoeff exists_zCoeff_ne_zero)
open Koala7000.MiddleBanks (T7000)
open Koala7000.StaticSurface (TrueWeightLT exactCap4 hasCap4_exactCap4 chamber4_exactCap4
  embedL4 exactCap4_mul leCap4_exactCap4_of_hasCap4 trueWeightLT_of_dvd_zvCoeff4
  static_surface_product_count)
open Koala7000.FloorBeforeFrob (Poly3 Poly5 emb34 proj43 hasseZ5 sourceToPoly5 specFrob
  cap4OfPoly5 chamber4_cap4OfPoly5 hasseZ5_C_mul_of_isZFree sourceToPoly5_hasseZ
  sourceToPoly5_hasseV sourceToPoly5_ne_zero sourceToPoly5_caps aeval_jetPoint_specFrob
  coeff_zCoeff coeff_zCoeff_self zCoeff_coeff_sourceToPoly5
  emb34_coeff_poly4EquivPolyZ emb34_proj43_of_isZFree poly4EquivPolyZ_emb34
  hasCap4_cap4OfPoly5)
open Koala7000.Cascade26A (cascade_reverse_bound Budget39 wt2_mono)
open Koala7000.IsolatedJet22J (BaseField p7000 Poly4 jetPoint)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7014.ReverseCheck (rowClass4 staticPrice excessPriceNat)
open Koala7060.Closing (MiddleWindow3215 midBudget7000)
open Koala6971.Order2 (Source2 evalAt2 sourceHasse2 coeffAt2 atPhysical2 evalAt2_mul)
open Koala7000.Plucker (sourceHasse2_other_mem_singleBlockPoleSliceSpace
  mem_singleBlockPoleSpace_of_sliceSpace sourceHasse2_comm
  sourceHasse2_mem_triWeightedAmbient mem_physical2_sourceHasse2)
open Koala7060.StaticExcess (IsZFreeSource2 excess2 excessTotal
  excess2_mul excess2_ge_of_mem evalAt2_eq_zero_of_excess2_pos
  static_excess_product_count_of_pointwise_at isZFreeSource2_isOnePole)
open scoped Polynomial BigOperators Classical

noncomputable section

abbrev K := K1.K
abbrev L := K1_14.L

private lemma trueWeightLT_mono {R : Poly4} {k M1 M2 : ℕ}
    (h1 : TrueWeightLT R k M1) (hle : M1 ≤ M2) : TrueWeightLT R k M2 := by
  rcases h1 with ⟨R0, c, hc, hR, hwt⟩
  exact ⟨R0, c, hc, hR, fun m hm => lt_of_lt_of_le (hwt m hm) hle⟩

private lemma hasseDeriv_C_mul_poly5 (r : ℕ) (S : Poly4) (H : Poly5) :
    Polynomial.hasseDeriv r (Polynomial.C S * H) = Polynomial.C S * Polynomial.hasseDeriv r H := by
  rw [← Polynomial.smul_eq_C_mul, ← Polynomial.smul_eq_C_mul, map_smul]

private lemma specFrob_C_mul (S : Poly4) (H : Poly5) :
    specFrob (Polynomial.C S * H) = S * specFrob H := by
  rw [map_mul]; congr 1; simp [specFrob]

private lemma sourceHasse2_of_isZFreeSource2 (i : Fin 2) (r : ℕ) {Q : Source2}
    (hQ : IsZFreeSource2 Q) :
    sourceHasse2 i r Q = if r = 0 then Q else 0 := by
  apply MvPolynomial.ext; intro e
  apply Polynomial.ext; intro a
  apply MvPolynomial.ext; intro u
  change coeffAt2 (sourceHasse2 i r Q) e a u = coeffAt2 (if r = 0 then Q else 0) e a u
  rw [Koala6971.Order2.coeffAt2_sourceHasse2, Koala6971.Order2.seedCoeff_coeff_eq]
  split_ifs with hr
  · subst hr; simp [coeffAt2]
  · simp only [MvPolynomial.coeff_zero, Polynomial.coeff_zero, coeffAt2]
    have hz : coeffAt2 Q e a (u + Finsupp.single i r) = 0 := by
      by_contra hnz
      have hi := congrArg (fun f : Fin 2 →₀ ℕ => f i) (hQ e a (u + Finsupp.single i r) hnz)
      simp [Finsupp.add_apply, Finsupp.single_apply, hr] at hi
    change ((u i + r).choose r : L) * coeffAt2 Q e a (u + Finsupp.single i r) = 0
    rw [hz, mul_zero]

private lemma sourceHasse2_mul_zFree (i : Fin 2) (r : ℕ) {S Q : Source2}
    (hS : IsZFreeSource2 S) :
    sourceHasse2 i r (S * Q) = S * sourceHasse2 i r Q := by
  apply MvPolynomial.ext; intro e
  apply Polynomial.ext; intro a
  apply MvPolynomial.ext; intro u
  change coeffAt2 (sourceHasse2 i r (S * Q)) e a u = coeffAt2 (S * sourceHasse2 i r Q) e a u
  rw [Koala6971.Order2.coeffAt2_sourceHasse2, Koala6971.Order2.seedCoeff_coeff_eq]
  have hmul (A B : Source2) (w : Fin 2 →₀ ℕ) :
      coeffAt2 (A * B) e a w =
        ∑ p ∈ Finset.antidiagonal e, ∑ q ∈ Finset.antidiagonal a,
          ∑ v ∈ Finset.antidiagonal w, coeffAt2 A p.1 q.1 v.1 * coeffAt2 B p.2 q.2 v.2 := by
    change (((A * B).coeff e).coeff a).coeff w = _
    rw [MvPolynomial.coeff_mul, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Polynomial.coeff_mul, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    exact MvPolynomial.coeff_mul _ _ _
  change ((u i + r).choose r : L) * coeffAt2 (S * Q) e a (u + Finsupp.single i r) = _
  rw [hmul S Q, hmul S (sourceHasse2 i r Q), Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hs0 : ∀ v : Fin 2 →₀ ℕ, v ≠ 0 → coeffAt2 S p.1 q.1 v = 0 := fun v hv => by
    by_contra hnz; exact hv (hS p.1 q.1 v hnz)
  have hl : ∑ v ∈ Finset.antidiagonal (u + Finsupp.single i r),
      coeffAt2 S p.1 q.1 v.1 * coeffAt2 Q p.2 q.2 v.2 =
      coeffAt2 S p.1 q.1 0 * coeffAt2 Q p.2 q.2 (u + Finsupp.single i r) := by
    rw [Finset.sum_eq_single (0, u + Finsupp.single i r)]
    · intro v _ hne
      by_cases hv1 : v.1 = 0
      · exfalso; apply hne
        have hv2 : v.2 = u + Finsupp.single i r := by
          have := Finset.mem_antidiagonal.mp ‹_›; rwa [hv1, zero_add] at this
        exact Prod.ext hv1 hv2
      · rw [hs0 v.1 hv1, zero_mul]
    · intro hn; exact (hn (Finset.mem_antidiagonal.mpr (zero_add _))).elim
  have hr : ∑ v ∈ Finset.antidiagonal u,
      coeffAt2 S p.1 q.1 v.1 * coeffAt2 (sourceHasse2 i r Q) p.2 q.2 v.2 =
      coeffAt2 S p.1 q.1 0 * coeffAt2 (sourceHasse2 i r Q) p.2 q.2 u := by
    rw [Finset.sum_eq_single (0, u)]
    · intro v _ hne
      by_cases hv1 : v.1 = 0
      · exfalso; apply hne
        have hv2 : v.2 = u := by
          have := Finset.mem_antidiagonal.mp ‹_›; rwa [hv1, zero_add] at this
        exact Prod.ext hv1 hv2
      · rw [hs0 v.1 hv1, zero_mul]
    · intro hn; exact (hn (Finset.mem_antidiagonal.mpr (zero_add _))).elim
  rw [hl, hr, Koala6971.Order2.coeffAt2_sourceHasse2, Koala6971.Order2.seedCoeff_coeff_eq]
  change ((u i + r).choose r : L) * (coeffAt2 S p.1 q.1 0 * coeffAt2 Q p.2 q.2 (u + Finsupp.single i r)) =
    coeffAt2 S p.1 q.1 0 * (((u i + r).choose r : L) * coeffAt2 Q p.2 q.2 (u + Finsupp.single i r))
  ring

private lemma sourceToPoly5_of_zFreeSource2 {S : Source2} (hS : IsZFreeSource2 S) :
    sourceToPoly5 S = Polynomial.C (Koala7000.Bezout3Cap.sourceToPoly4 S) := by
  classical
  have hterm : ∀ (e : Fin 3 →₀ ℕ) (a : ℕ) (u : Fin 2 →₀ ℕ),
      coeffAt2 S e a u ≠ 0 → u = 0 := fun e a u h => hS e a u h
  conv_lhs => rw [S.as_sum]
  rw [map_sum]
  have hsum4 : Koala7000.Bezout3Cap.sourceToPoly4 S =
      ∑ e ∈ S.support, MvPolynomial.monomial (Finsupp.embDomain Fin.castSuccEmb e)
        (algebraMap (Polynomial L) BaseField
          (∑ a ∈ (S.coeff e).support, Polynomial.monomial a (((S.coeff e).coeff a).coeff 0))) := by
    change MvPolynomial.map (algebraMap (Polynomial L) BaseField) (Koala7000.Anchor25Q.toPoly4 S) = _
    rw [Koala7060.StaticExcess.sourceToPoly4_eq_of_zFree hS, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [MvPolynomial.map_monomial]
  rw [hsum4, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [MvPolynomial.monomial_eq, map_mul]
  have hc : Koala7000.FloorBeforeFrob.polySeedToPoly5 (S.coeff e) =
      Polynomial.C (MvPolynomial.C (algebraMap (Polynomial L) BaseField
        (∑ a ∈ (S.coeff e).support, Polynomial.monomial a (((S.coeff e).coeff a).coeff 0)))) := by
    conv_lhs => rw [(S.coeff e).as_sum_support]
    rw [map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hpa : (S.coeff e).coeff a = MvPolynomial.C (((S.coeff e).coeff a).coeff 0) := by
      apply MvPolynomial.ext; intro u
      by_cases hu : u = 0
      · subst hu; simp
      · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hu)]
        by_contra hnz; exact hu (hS e a u hnz)
    rw [hpa]
    have hsC (c : L) : Koala7000.FloorBeforeFrob.seedToPoly5 (MvPolynomial.C c) =
        Polynomial.C (MvPolynomial.C (algebraMap (Polynomial L) BaseField (Polynomial.C c))) := by
      unfold Koala7000.FloorBeforeFrob.seedToPoly5
      rw [MvPolynomial.eval₂Hom_C]
      rfl
    have hev (n : ℕ) (c : L) :
        Koala7000.FloorBeforeFrob.polySeedToPoly5 (Polynomial.monomial n (MvPolynomial.C c)) =
          Polynomial.C (MvPolynomial.C (algebraMap (Polynomial L) BaseField (Polynomial.monomial n c))) := by
      unfold Koala7000.FloorBeforeFrob.polySeedToPoly5
      change Polynomial.eval₂ Koala7000.FloorBeforeFrob.seedToPoly5
          (Polynomial.C (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X)))
          (Polynomial.monomial n (MvPolynomial.C c)) = _
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X_pow, hsC, ← Polynomial.C_mul_X_pow_eq_monomial,
        map_mul, map_pow, map_mul, map_pow, map_mul, map_pow]
    rw [hev]
    congr 4
    exact (MvPolynomial.coeff_C 0 _).trans (ite_eq_left rfl) |> Eq.symm
  have hm : (MvPolynomial.eval₂Hom Koala7000.FloorBeforeFrob.polySeedToPoly5
      ![Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1), Polynomial.C (MvPolynomial.X 2)])
      (e.prod fun i k => MvPolynomial.X i ^ k) =
      Polynomial.C (MvPolynomial.monomial (Finsupp.embDomain Fin.castSuccEmb e) (1 : BaseField)) := by
    have he0 : (Finsupp.embDomain Fin.castSuccEmb e) (0 : Fin 4) = e 0 :=
      Finsupp.embDomain_apply_self Fin.castSuccEmb e 0
    have he1 : (Finsupp.embDomain Fin.castSuccEmb e) (1 : Fin 4) = e 1 :=
      Finsupp.embDomain_apply_self Fin.castSuccEmb e 1
    have he2 : (Finsupp.embDomain Fin.castSuccEmb e) (2 : Fin 4) = e 2 :=
      Finsupp.embDomain_apply_self Fin.castSuccEmb e 2
    have he3 : (Finsupp.embDomain Fin.castSuccEmb e) (3 : Fin 4) = 0 := by
      apply Finsupp.embDomain_of_notMem_range
      rintro ⟨i, hi⟩
      fin_cases i <;> simp at hi
    rw [MvPolynomial.monomial_eq, map_one, one_mul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_three, Fin.prod_univ_four]
    simp only [map_mul, map_pow, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, he0, he1, he2, he3, pow_zero, mul_one]
  rw [sourceToPoly5, MvPolynomial.eval₂Hom_C]
  rw [hc, hm, ← map_mul, MvPolynomial.C_mul_monomial, mul_one]

private lemma stripped_hasse_vanishing {u del} (M : P1.ModelAt 35505 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) {H : Source2} {S_stat : Poly4} {H' : Poly5} {g : ℕ}
    (hSZ : IsZFree S_stat) (hfac : sourceToPoly5 H = Polynomial.C S_stat * H')
    (hzero : ∀ γ ∈ Γ, ∀ r0 ≤ g, ∀ r1 ≤ g,
      evalAt2 (sourceHasse2 1 r1 (sourceHasse2 0 r0 H)) (M.label γ) (F.scalar γ) = 0) :
    ∀ γ ∈ Γ, MvPolynomial.eval (jetPoint M F γ) S_stat ≠ 0 →
      ∀ r0 ≤ g, ∀ r1 ≤ g,
        MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H'))) = 0 := by
  intro γ hγ hS_nz r0 hr0 r1 hr1
  have hprod0 : MvPolynomial.eval (jetPoint M F γ) S_stat *
      MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H'))) = 0 := by
    rw [← map_mul, ← specFrob_C_mul, ← hasseDeriv_C_mul_poly5, ← hasseZ5_C_mul_of_isZFree r0 hSZ,
      ← hfac, ← sourceToPoly5_hasseZ, ← sourceToPoly5_hasseV]
    change MvPolynomial.aeval (jetPoint M F γ)
      (specFrob (sourceToPoly5 (sourceHasse2 1 r1 (sourceHasse2 0 r0 H)))) = 0
    rw [aeval_jetPoint_specFrob, hzero γ hγ r0 hr0 r1 hr1, map_zero]
  exact (mul_eq_zero.mp hprod0).resolve_left hS_nz

private lemma separate {a b c : Cap4} (h : leCap4 (addCap4 a b) c) :
    leCap4 a c ∧ leCap4 b c := by
  unfold leCap4 addCap4 at *
  dsimp only at *
  omega

private lemma ceil_div_mono {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d) (hac : a ≤ c) (hdb : d ≤ b) :
    (a + b - 1) / b ≤ (c + d - 1) / d := by
  have q1 : (a + b - 1) / b ≤ (a + d - 1) / d := by
    by_cases ha : a = 0
    · subst ha
      have h1 : (0 + b - 1) / b = 0 := Nat.div_eq_of_lt (by omega)
      rw [h1]; exact Nat.zero_le _
    · have hle : a ≤ (a + d - 1) / d * d := by
        have h1 := Nat.div_add_mod (a + d - 1) d
        have h2 := Nat.mod_lt (a + d - 1) hd
        rw [Nat.mul_comm] at h1; omega
      have hmul : (a + d - 1) / d * d ≤ (a + d - 1) / d * b := Nat.mul_le_mul_left _ hdb
      have hlt : (a + b - 1) < ((a + d - 1) / d + 1) * b := by
        rw [Nat.add_mul, one_mul]; omega
      have hle2 := (Nat.div_lt_iff_lt_mul hb).mpr hlt
      omega
  exact q1.trans (Nat.div_le_div_right (by omega))

private lemma Cstat_mono {k1 k2 : ℕ} (h : k1 ≤ k2) (hk2 : k2 < Koala7000.StaticDiff.T7000) :
    Cstat k1 ≤ Cstat k2 := by
  unfold Cstat
  refine max_le_max (by omega) (Nat.add_le_add_left ?_ 2)
  exact ceil_div_mono (by omega) (by omega) (Nat.mul_le_mul_right _ (by omega)) (by omega)

private lemma cpConst_mono {k1 k2 : ℕ} (h : k1 ≤ k2) (hk2 : k2 < Koala7000.StaticDiff.T7000) :
    cpConst k1 ≤ cpConst k2 := by
  unfold cpConst
  refine max_le_max le_rfl (max_le_max (by omega) (Nat.add_le_add_left ?_ 12))
  exact ceil_div_mono (by omega) (by omega) (Nat.mul_le_mul_right _ (by omega)) (by omega)

private lemma ceil_div_le_nat {a b : ℕ} (hb : 0 < b) :
    (a : ℚ) / (b : ℚ) ≤ (((a + b - 1) / b : ℕ) : ℚ) := by
  have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbQ]
  have hnat : a ≤ (a + b - 1) / b * b := by
    by_cases ha : a = 0
    · subst ha; omega
    · have h1 := Nat.div_add_mod (a + b - 1) b
      have h2 := Nat.mod_lt (a + b - 1) hb
      have h3 : (a + b - 1) % b ≤ b - 1 := by omega
      rw [Nat.mul_comm] at h1; omega
  exact_mod_cast hnat

private lemma excessTotal_le_excessPriceNat {P₀ : Cap4} {kM kW ek : ℕ}
    (hCh : Chamber4 P₀) (hk : kM ≤ kW) (hkW : kW < Koala7000.StaticDiff.T7000) :
    excessTotal P₀ kM ek ≤ (excessPriceNat P₀ kW ek : ℚ) := by
  have hJ : 0 ≤ J4 P₀ := J4_nonneg hCh
  have hM : 0 ≤ M4 P₀ P₀ Koala7014.Bezout4Cap.ray3 := M4_nonneg hCh hCh chamber4_ray3
  have hC : Cstat kM ≤ Cstat kW := Cstat_mono hk hkW
  have hcp : cpConst kM ≤ cpConst kW := cpConst_mono hk hkW
  have hkk : (kM + 1) * kM ≤ (kW + 1) * kW := Nat.mul_le_mul (by omega) hk
  have hJ_eq : ((J4 P₀).toNat : ℤ) = J4 P₀ := Int.toNat_of_nonneg hJ
  have hM_eq : ((M4 P₀ P₀ Koala7014.Bezout4Cap.ray3).toNat : ℤ) = M4 P₀ P₀ Koala7014.Bezout4Cap.ray3 :=
    Int.toNat_of_nonneg hM
  set j := (J4 P₀).toNat
  set m := (M4 P₀ P₀ Koala7014.Bezout4Cap.ray3).toNat
  set e1 := ek + 1
  set d3 := e1 * e1 * e1
  set d2 := e1 * e1
  have hd3_pos : 0 < d3 := by positivity
  have hd2_pos : 0 < d2 := by positivity
  have he3 : (((ek + 1 : ℕ) ^ 3 : ℕ) : ℚ) = (d3 : ℚ) := by exact_mod_cast (show (ek + 1) ^ 3 = d3 by dsimp [d3, e1]; ring)
  have he2 : (((ek + 1 : ℕ) ^ 2 : ℕ) : ℚ) = (d2 : ℚ) := by exact_mod_cast (show (ek + 1) ^ 2 = d2 by dsimp [d2, e1]; ring)
  have hJq : (J4 P₀ : ℚ) = (j : ℚ) := by exact_mod_cast hJ_eq.symm
  have hMq : (M4 P₀ P₀ Koala7014.Bezout4Cap.ray3 : ℚ) = (m : ℚ) := by exact_mod_cast hM_eq.symm
  unfold excessTotal excessPriceNat
  rw [hJq, hMq]
  push_cast
  have hterm1 : (cpConst kM : ℚ) * (P₀.1 : ℚ) ^ 2 ≤ (cpConst kW : ℚ) * ((P₀.1 : ℚ) * (P₀.1 : ℚ)) := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcp) (by positivity)
  have hterm2 : 2 * (Cstat kM : ℚ) * (j : ℚ) ≤ 2 * (Cstat kW : ℚ) * (j : ℚ) := by
    gcongr
  have hterm3 : ((5 * Cstat kM + 3 * ((kM + 1) * kM) : ℕ) : ℚ) / (d3 : ℚ) * (j : ℚ) ≤
      (((5 * Cstat kW + 3 * ((kW + 1) * kW)) * j + d3 - 1) / d3 : ℕ) := by
    have hle1 : ((5 * Cstat kM + 3 * ((kM + 1) * kM) : ℕ) : ℚ) * (j : ℚ) ≤
        (((5 * Cstat kW + 3 * ((kW + 1) * kW)) * j : ℕ) : ℚ) := by
      exact_mod_cast Nat.mul_le_mul_right j (by omega)
    calc ((5 * Cstat kM + 3 * ((kM + 1) * kM) : ℕ) : ℚ) / (d3 : ℚ) * (j : ℚ)
        = (((5 * Cstat kM + 3 * ((kM + 1) * kM) : ℕ) : ℚ) * (j : ℚ)) / (d3 : ℚ) := by ring
      _ ≤ (((5 * Cstat kW + 3 * ((kW + 1) * kW)) * j : ℕ) : ℚ) / (d3 : ℚ) :=
          div_le_div_of_nonneg_right hle1 (by positivity)
      _ ≤ _ := ceil_div_le_nat hd3_pos
  have hterm4 : ((2 * ((kM + 1) * kM) : ℕ) : ℚ) / (d2 : ℚ) * (m : ℚ) ≤
      (((2 * ((kW + 1) * kW)) * m + d2 - 1) / d2 : ℕ) := by
    have hle1 : ((2 * ((kM + 1) * kM) : ℕ) : ℚ) * (m : ℚ) ≤
        (((2 * ((kW + 1) * kW)) * m : ℕ) : ℚ) := by
      exact_mod_cast Nat.mul_le_mul_right m (by omega)
    calc ((2 * ((kM + 1) * kM) : ℕ) : ℚ) / (d2 : ℚ) * (m : ℚ)
        = (((2 * ((kM + 1) * kM) : ℕ) : ℚ) * (m : ℚ)) / (d2 : ℚ) := by ring
      _ ≤ (((2 * ((kW + 1) * kW)) * m : ℕ) : ℚ) / (d2 : ℚ) :=
          div_le_div_of_nonneg_right hle1 (by positivity)
      _ ≤ _ := ceil_div_le_nat hd2_pos
  have h3c : (5 * (Cstat kM : ℚ) + 3 * (((kM : ℚ) + 1) * (kM : ℚ))) =
      ((5 * Cstat kM + 3 * ((kM + 1) * kM) : ℕ) : ℚ) := by push_cast; ring
  have h4c : 2 * (((kM : ℚ) + 1) * (kM : ℚ)) = ((2 * ((kM + 1) * kM) : ℕ) : ℚ) := by push_cast; ring
  have hd3c : ((ek : ℚ) + 1) ^ 3 = (d3 : ℚ) := by push_cast [d3, e1]; ring
  have hd2c : ((ek : ℚ) + 1) ^ 2 = (d2 : ℚ) := by push_cast [d2, e1]; ring
  rw [h3c, h4c, hd3c, hd2c]
  linarith

/-- Gauss's lemma for `MvPolynomial (Fin 3) (Polynomial L)` into `Poly3 = MvPolynomial (Fin 3) BaseField`. -/
private lemma dvd_of_map_dvd_poly3 {q f : MvPolynomial (Fin 3) (Polynomial L)}
    (hq_ne : q ≠ 0)
    (hq_prim : ∀ π : Polynomial L, Irreducible π → ¬ ∀ m, π ∣ q.coeff m)
    (hdvd : MvPolynomial.map (algebraMap (Polynomial L) BaseField) q ∣
      MvPolynomial.map (algebraMap (Polynomial L) BaseField) f) :
    q ∣ f := by
  obtain ⟨g, hg⟩ := hdvd
  -- Clear denominators of `g` into `d : Polynomial L`, `g0 : MvPolynomial (Fin 3) (Polynomial L)`.
  have hcf : ∀ m ∈ g.support, ∃ num den : Polynomial L, den ≠ 0 ∧
      algebraMap (Polynomial L) BaseField den * g.coeff m =
        algebraMap (Polynomial L) BaseField num := fun m _ => by
    obtain ⟨⟨num, den, hden⟩, hmk⟩ :=
      IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial L)) (g.coeff m)
    refine ⟨num, den, mem_nonZeroDivisors_iff_ne_zero.mp hden, ?_⟩
    rw [← hmk]
    simpa [mul_comm] using (IsLocalization.mk'_spec' (FractionRing (Polynomial L)) num ⟨den, hden⟩)
  choose! numFn denFn hden_ne hden_eq using hcf
  let d : Polynomial L := ∏ m ∈ g.support, denFn m
  have hd_ne : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m hm => hden_ne m hm
  let g0 : MvPolynomial (Fin 3) (Polynomial L) :=
    ∑ m ∈ g.support, MvPolynomial.monomial m
      (numFn m * ∏ m' ∈ g.support.erase m, denFn m')
  have hg0_eq : MvPolynomial.C (algebraMap (Polynomial L) BaseField d) * g =
      MvPolynomial.map (algebraMap (Polynomial L) BaseField) g0 := by
    apply MvPolynomial.ext; intro m
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ g.support
    · rw [Finset.sum_eq_single m]
      · simp only [↓reduceIte, map_mul, map_prod]
        have hsplit : d = denFn m * ∏ m' ∈ g.support.erase m, denFn m' :=
          (Finset.mul_prod_erase g.support denFn hm).symm
        rw [hsplit, map_mul]
        calc algebraMap (Polynomial L) BaseField (denFn m) *
              algebraMap (Polynomial L) BaseField (∏ x ∈ g.support.erase m, denFn x) * g.coeff m
            = (algebraMap (Polynomial L) BaseField (denFn m) * g.coeff m) *
              algebraMap (Polynomial L) BaseField (∏ x ∈ g.support.erase m, denFn x) := by ring
          _ = algebraMap (Polynomial L) BaseField (numFn m) *
              algebraMap (Polynomial L) BaseField (∏ x ∈ g.support.erase m, denFn x) := by
              rw [hden_eq m hm]
          _ = algebraMap (Polynomial L) BaseField (numFn m) *
              ∏ x ∈ g.support.erase m, algebraMap (Polynomial L) BaseField (denFn x) := by
              rw [map_prod]
      · intro m' _ hne; exact by simp [hne]
      · intro hn; exact (hn hm).elim
    · rw [Finset.sum_eq_zero fun m' hm' => by simp [show m' ≠ m from fun h => hm (h ▸ hm')],
        MvPolynomial.notMem_support_iff.mp hm, mul_zero, map_zero]
  have hmul_eq : MvPolynomial.C d * f = q * g0 := by
    apply MvPolynomial.map_injective (algebraMap (Polynomial L) BaseField)
      (IsFractionRing.injective (Polynomial L) BaseField)
    rw [map_mul, map_mul, MvPolynomial.map_C, ← hg0_eq]
    calc MvPolynomial.C (algebraMap (Polynomial L) BaseField d) *
          MvPolynomial.map (algebraMap (Polynomial L) BaseField) f
        = MvPolynomial.C (algebraMap (Polynomial L) BaseField d) *
          (MvPolynomial.map (algebraMap (Polynomial L) BaseField) q * g) := by rw [hg]
      _ = MvPolynomial.map (algebraMap (Polynomial L) BaseField) q *
          (MvPolynomial.C (algebraMap (Polynomial L) BaseField d) * g) := by ring
  -- Cancel irreducible factors of `d` in `Polynomial L` by induction on `d.natDegree`.
  suffices hcancel : ∀ (n : ℕ) (d' : Polynomial L) (g' : MvPolynomial (Fin 3) (Polynomial L)),
      d' ≠ 0 → d'.natDegree ≤ n → MvPolynomial.C d' * f = q * g' → q ∣ f from
    hcancel d.natDegree d g0 hd_ne le_rfl hmul_eq
  intro n
  induction n with
  | zero =>
    intro d' g' hd' hdeg heq
    have hunit : IsUnit d' := Polynomial.isUnit_iff.mpr
      ⟨d'.coeff 0, by
        have hd0 : d'.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
        have hne0 : d'.coeff 0 ≠ 0 := fun hz => hd' (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, hz, map_zero])
        exact hne0.isUnit,
        (Polynomial.eq_C_of_natDegree_eq_zero (p := d') (Nat.eq_zero_of_le_zero hdeg)).symm⟩
    obtain ⟨u, hu⟩ := hunit
    refine ⟨MvPolynomial.C ((u⁻¹ : (Polynomial L)ˣ) : Polynomial L) * g', ?_⟩
    calc f = MvPolynomial.C (((u⁻¹ : (Polynomial L)ˣ) : Polynomial L) * ((u : (Polynomial L)ˣ) : Polynomial L)) * f := by
            rw [Units.inv_mul, map_one, one_mul]
      _ = MvPolynomial.C ((u⁻¹ : (Polynomial L)ˣ) : Polynomial L) * (MvPolynomial.C d' * f) := by
            rw [map_mul, hu, mul_assoc]
      _ = MvPolynomial.C ((u⁻¹ : (Polynomial L)ˣ) : Polynomial L) * (q * g') := by rw [heq]
      _ = q * (MvPolynomial.C ((u⁻¹ : (Polynomial L)ˣ) : Polynomial L) * g') := by ring
  | succ n ih =>
    intro d' g' hd' hdeg heq
    by_cases hd0 : d'.natDegree = 0
    · exact ih d' g' hd' (by omega) heq
    · have hnu : ¬ IsUnit d' := fun hu => hd0 (Polynomial.natDegree_eq_zero_of_isUnit hu)
      obtain ⟨π, hπ_irr, hπ_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hd'
      obtain ⟨d'', hd''⟩ := hπ_dvd
      have hπ_ne : π ≠ 0 := hπ_irr.ne_zero
      have hd''_ne : d'' ≠ 0 := fun h0 => hd' (by rw [hd'', h0, mul_zero])
      have hdeg_lt : d''.natDegree ≤ n := by
        have hm := Polynomial.natDegree_mul hπ_ne hd''_ne
        have hp : 1 ≤ π.natDegree := by
          by_contra h0
          have hπ0 : π.natDegree = 0 := by omega
          have hπC : π = Polynomial.C (π.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hπ0
          exact hπ_irr.not_isUnit (Polynomial.isUnit_iff.mpr
            ⟨π.coeff 0, (by intro hz; exact hπ_ne (by rw [hπC, hz, map_zero]) : π.coeff 0 ≠ 0).isUnit, hπC.symm⟩)
        rw [← hd''] at hm; omega
      have : (Ideal.span ({π} : Set (Polynomial L))).IsPrime :=
        (Ideal.span_singleton_prime hπ_ne).mpr hπ_irr.prime
      let R := (Polynomial L) ⧸ Ideal.span ({π} : Set (Polynomial L))
      let mk : Polynomial L →+* R := Ideal.Quotient.mk _
      have hmod : MvPolynomial.map mk q * MvPolynomial.map mk g' = 0 := by
        rw [← map_mul, ← heq, map_mul, MvPolynomial.map_C, hd'', map_mul]
        have hz : mk π = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton π))
        simp [hz]
      have hq_mod_ne : MvPolynomial.map mk q ≠ 0 := by
        intro hz
        apply hq_prim π hπ_irr
        intro m
        have := congrArg (fun p : MvPolynomial (Fin 3) R => p.coeff m) hz
        rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
        exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp this)
      have hg_mod_z : MvPolynomial.map mk g' = 0 :=
        (mul_eq_zero.mp hmod).resolve_left hq_mod_ne
      have hπ_g : ∀ m, π ∣ g'.coeff m := fun m => by
        have := congrArg (fun p : MvPolynomial (Fin 3) R => p.coeff m) hg_mod_z
        rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
        exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp this)
      let g'' : MvPolynomial (Fin 3) (Polynomial L) :=
        ∑ m ∈ g'.support, MvPolynomial.monomial m (Classical.choose (hπ_g m))
      have hg'_eq : g' = MvPolynomial.C π * g'' := by
        apply MvPolynomial.ext; intro m
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
        simp_rw [MvPolynomial.coeff_monomial]
        by_cases hm : m ∈ g'.support
        · rw [Finset.sum_eq_single m]
          · simp only [↓reduceIte]; exact Classical.choose_spec (hπ_g m)
          · intro m' _ hne; exact by simp [hne]
          · intro hn; exact (hn hm).elim
        · rw [Finset.sum_eq_zero fun m' hm' => by simp [show m' ≠ m from fun h => hm (h ▸ hm')],
            MvPolynomial.notMem_support_iff.mp hm, mul_zero]
      have hnext : MvPolynomial.C d'' * f = q * g'' := by
        apply mul_left_cancel₀ (show (MvPolynomial.C π : MvPolynomial (Fin 3) (Polynomial L)) ≠ 0 from by
          rw [ne_eq, MvPolynomial.C_eq_zero]; exact hπ_ne)
        calc MvPolynomial.C π * (MvPolynomial.C d'' * f)
            = MvPolynomial.C d' * f := by rw [hd'', map_mul, mul_assoc]
          _ = q * g' := heq
          _ = MvPolynomial.C π * (q * g'') := by rw [hg'_eq]; ring
      exact ih d'' g'' hd''_ne hdeg_lt hnext

/-- Embed `MvPolynomial (Fin 3) (Polynomial L)` into `Source2` as a `z`-free polynomial. -/
private def liftZFree : MvPolynomial (Fin 3) (Polynomial L) →+* Source2 :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom (MvPolynomial.C (σ := Fin 2) (R := L))))
    ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2]

private lemma liftZFree_eq_sum (q : MvPolynomial (Fin 3) (Polynomial L)) :
    liftZFree q =
      ∑ m ∈ q.support, MvPolynomial.monomial m ((q.coeff m).map (MvPolynomial.C (σ := Fin 2) (R := L))) := by
  unfold liftZFree
  conv_lhs => rw [q.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.monomial_eq]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_three, Fin.prod_univ_three]
  simp [map_mul, map_pow]

private lemma coeff_liftZFree (q : MvPolynomial (Fin 3) (Polynomial L)) (e : Fin 3 →₀ ℕ) :
    (liftZFree q).coeff e = (q.coeff e).map (MvPolynomial.C (σ := Fin 2) (R := L)) := by
  rw [liftZFree_eq_sum, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases he : e ∈ q.support
  · rw [Finset.sum_eq_single e]
    · simp
    · intro m _ hne; simp [hne]
    · intro hn; exact (hn he).elim
  · rw [Finset.sum_eq_zero fun m hm => by simp [show m ≠ e from fun h => he (h ▸ hm)],
      MvPolynomial.notMem_support_iff.mp he, Polynomial.map_zero]

private lemma isZFreeSource2_liftZFree (q : MvPolynomial (Fin 3) (Polynomial L)) :
    IsZFreeSource2 (liftZFree q) := by
  intro e a u hnz
  change (((liftZFree q).coeff e).coeff a).coeff u ≠ 0 at hnz
  rw [coeff_liftZFree, Polynomial.coeff_map] at hnz
  by_contra hu
  rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hu)] at hnz
  exact hnz rfl

private lemma proj43_embedL4_zvCoeff4 (P : Source2) (u : Fin 2 →₀ ℕ)
    (part_u : MvPolynomial (Fin 3) (Polynomial L))
    (hpart : ∀ e : Fin 3 →₀ ℕ, ∀ a : ℕ, (part_u.coeff e).coeff a = coeffAt2 P e a u) :
    proj43 (embedL4 (Koala7000.StaticSurface.zvCoeff4 P (u 0) (u 1))) =
      MvPolynomial.map (algebraMap (Polynomial L) BaseField) part_u := by
  classical
  have hsu : Finsupp.single (0 : Fin 2) (u 0) + Finsupp.single (1 : Fin 2) (u 1) = u := by
    ext k; fin_cases k <;> simp [Finsupp.add_apply]
  have hterm (x : Fin 3 →₀ ℕ) (a : ℕ) (c : L) :
      proj43 (embedL4 (MvPolynomial.monomial
        (Finsupp.single (0 : Fin 4) (x 0) + Finsupp.single (1 : Fin 4) (x 1) +
         Finsupp.single (2 : Fin 4) (x 2) + Finsupp.single (3 : Fin 4) a) c)) =
      MvPolynomial.monomial x (algebraMap (Polynomial L) BaseField (Polynomial.monomial a c)) := by
    rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul, map_mul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_four, Fin.prod_univ_three]
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      add_zero, zero_add, map_mul, map_pow, embedL4, proj43, MvPolynomial.eval₂Hom_C,
      MvPolynomial.eval₂Hom_X', MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ← Polynomial.C_mul_X_pow_eq_monomial, RingHom.comp_apply, Polynomial.algebraMap_eq]
    change MvPolynomial.C (algebraMap (Polynomial L) BaseField (Polynomial.C c)) *
      (MvPolynomial.X 0 ^ x 0 * MvPolynomial.X 1 ^ x 1 * MvPolynomial.X 2 ^ x 2 *
        MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X) ^ a) =
      MvPolynomial.C (algebraMap (Polynomial L) BaseField (Polynomial.C c)) *
        MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X) ^ a *
        (MvPolynomial.X 0 ^ x 0 * MvPolynomial.X 1 ^ x 1 * MvPolynomial.X 2 ^ x 2)
    ring
  unfold Koala7000.StaticSurface.zvCoeff4
  simp only [map_sum, hsu, hterm]
  apply MvPolynomial.ext; intro e
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_map,
    show part_u.coeff e = ∑ a ∈ (part_u.coeff e).support, Polynomial.monomial a ((part_u.coeff e).coeff a) from
      (part_u.coeff e).as_sum_support]
  simp only [map_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases he : e ∈ P.support
  · rw [Finset.sum_eq_single e]
    · simp only [↓reduceIte]
      have hsub : (part_u.coeff e).support ⊆ (P.coeff e).support := by
        intro a ha
        have hnz := Polynomial.mem_support_iff.mp ha
        rw [hpart] at hnz
        exact Polynomial.mem_support_iff.mpr fun h0 => hnz (by change ((P.coeff e).coeff a).coeff u = 0; simp [h0])
      refine (Finset.sum_subset hsub fun a _ hna => ?_).symm.trans ?_
      · have hz : (part_u.coeff e).coeff a = 0 := Polynomial.notMem_support_iff.mp hna
        rw [hpart] at hz
        change algebraMap (Polynomial L) BaseField (Polynomial.monomial a (coeffAt2 P e a u)) = 0
        rw [hz, map_zero, map_zero]
      · exact Finset.sum_congr rfl fun a _ => by rw [hpart]; rfl
    · intro x _ hne; exact Finset.sum_eq_zero fun a _ => by simp [hne]
    · intro hn; exact (hn he).elim
  · rw [Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun a _ => by
      simp [show x ≠ e from fun h => he (h ▸ hx)]]
    exact (Finset.sum_eq_zero fun a ha => by
      have hnz := Polynomial.mem_support_iff.mp ha
      rw [hpart] at hnz
      have hce : P.coeff e = 0 := MvPolynomial.notMem_support_iff.mp he
      exact (hnz (by change ((P.coeff e).coeff a).coeff u = 0; simp [hce])).elim).symm

private lemma liftZFree_dvd_of_emb34_dvd_zCoeff {q : MvPolynomial (Fin 3) (Polynomial L)}
    (hq_ne : q ≠ 0)
    (hq_prim : ∀ π : Polynomial L, Irreducible π → ¬ ∀ m, π ∣ q.coeff m)
    {P : Source2}
    (hall : ∀ j i, emb34 (MvPolynomial.map (algebraMap (Polynomial L) BaseField) q) ∣
      zCoeff i ((sourceToPoly5 P).coeff j)) :
    liftZFree q ∣ P := by
  classical
  -- Express `P` as a finite sum over seed monomials `(i, j)` of `liftZFree (P_ij) * z0^i * z1^j`.
  let toSeed : (Fin 2 →₀ ℕ) → Source2 := fun u =>
    MvPolynomial.C (Polynomial.C (MvPolynomial.monomial u (1 : L)))
  let part (u : Fin 2 →₀ ℕ) : MvPolynomial (Fin 3) (Polynomial L) :=
    ∑ e ∈ P.support, MvPolynomial.monomial e
      (∑ a ∈ (P.coeff e).support, Polynomial.monomial a (((P.coeff e).coeff a).coeff u))
  let U : Finset (Fin 2 →₀ ℕ) :=
    P.support.biUnion fun e => (P.coeff e).support.biUnion fun a => ((P.coeff e).coeff a).support
  have hP_sum : P = ∑ u ∈ U, toSeed u * liftZFree (part u) := by
    apply MvPolynomial.ext; intro e
    apply Polynomial.ext; intro a
    apply MvPolynomial.ext; intro u
    change coeffAt2 P e a u = coeffAt2 (∑ v ∈ U, toSeed v * liftZFree (part v)) e a u
    have hcoeff_term : ∀ v : Fin 2 →₀ ℕ,
        coeffAt2 (toSeed v * liftZFree (part v)) e a u =
          if u = v then coeffAt2 P e a v else 0 := by
      intro v
      have hlz : liftZFree (part v) =
          ∑ e' ∈ (part v).support, MvPolynomial.monomial e' (((part v).coeff e').map MvPolynomial.C) :=
        liftZFree_eq_sum (part v)
      rw [hlz]
      change (((MvPolynomial.C (Polynomial.C (MvPolynomial.monomial v 1)) *
        ∑ e' ∈ (part v).support, MvPolynomial.monomial e' (((part v).coeff e').map MvPolynomial.C)).coeff e).coeff a).coeff u = _
      rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul, MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_monomial]
      by_cases he : e ∈ (part v).support
      · rw [Finset.sum_eq_single e]
        · simp only [↓reduceIte, Polynomial.coeff_map, MvPolynomial.coeff_monomial_mul']
          have hpv : ((part v).coeff e).coeff a = coeffAt2 P e a v := by
            dsimp [part]
            rw [MvPolynomial.coeff_sum]
            simp_rw [MvPolynomial.coeff_monomial]
            by_cases heP : e ∈ P.support
            · rw [Finset.sum_eq_single e]
              · simp only [↓reduceIte, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
                by_cases haP : a ∈ (P.coeff e).support
                · rw [Finset.sum_eq_single a]
                  · simp [coeffAt2]
                  · intro a' _ hne; exact Finsupp.single_eq_of_ne hne.symm
                  · intro hn; exact (hn haP).elim
                · rw [Finset.sum_eq_zero fun a' ha' => Finsupp.single_eq_of_ne (show a' ≠ a from fun h => haP (h ▸ ha')).symm]
                  have hz : (P.coeff e).coeff a = 0 := Polynomial.notMem_support_iff.mp haP
                  simp [coeffAt2, hz]
              · intro e' _ hne; simp [hne]
              · intro hn; exact (hn heP).elim
            · rw [Finset.sum_eq_zero fun e' he' => by simp [show e' ≠ e from fun h => heP (h ▸ he')]]
              have hz : P.coeff e = 0 := MvPolynomial.notMem_support_iff.mp heP
              simp [coeffAt2, hz]
          rw [hpv]
          by_cases hv : v ≤ u
          · rw [ite_eq_left hv, MvPolynomial.coeff_C, one_mul]
            by_cases huv : u = v
            · subst huv; simp
            · have hne : u - v ≠ 0 := by
                intro h0; apply huv; ext k
                have h1 := hv k; have h2 := congrArg (fun f : Fin 2 →₀ ℕ => f k) h0
                simp [Finsupp.tsub_apply] at h2; omega
              simp [huv, hne.symm]
          · rw [ite_eq_right hv]
            have huv : u ≠ v := fun h => hv (h ▸ le_rfl)
            simp [huv]
        · intro e' _ hne; simp [hne]
        · intro hn; exact (hn he).elim
      · rw [Finset.sum_eq_zero fun e' he' => by simp [show e' ≠ e from fun h => he (h ▸ he')]]
        have hz : ((part v).coeff e).coeff a = 0 := by
          rw [MvPolynomial.notMem_support_iff.mp he]; simp
        have hzero : coeffAt2 P e a v = 0 := by
          dsimp [part] at hz
          rw [MvPolynomial.coeff_sum] at hz
          simp_rw [MvPolynomial.coeff_monomial] at hz
          by_cases heP : e ∈ P.support
          · rw [Finset.sum_eq_single e] at hz
            · simp only [↓reduceIte, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial] at hz
              by_cases haP : a ∈ (P.coeff e).support
              · rw [Finset.sum_eq_single a] at hz
                · simpa [coeffAt2] using hz
                · intro a' _ hne; exact Finsupp.single_eq_of_ne hne.symm
                · intro hn; exact (hn haP).elim
              · have := Polynomial.notMem_support_iff.mp haP; simp [coeffAt2, this]
            · intro e' _ hne; simp [hne]
            · intro hn; exact (hn heP).elim
          · have := MvPolynomial.notMem_support_iff.mp heP; simp [coeffAt2, this]
        simp [hzero]
    change (((P.coeff e).coeff a).coeff u) =
      (((∑ v ∈ U, toSeed v * liftZFree (part v)).coeff e).coeff a).coeff u
    rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
    change coeffAt2 P e a u = ∑ v ∈ U, coeffAt2 (toSeed v * liftZFree (part v)) e a u
    simp_rw [hcoeff_term]
    by_cases hu : u ∈ U
    · rw [Finset.sum_eq_single u]
      · simp
      · intro v _ hne; simp [hne.symm]
      · intro hn; exact (hn hu).elim
    · rw [Finset.sum_eq_zero fun v hv => by simp [show u ≠ v from fun h => hu (h ▸ hv)]]
      by_contra hnz
      apply hu
      have haP : a ∈ (P.coeff e).support := by
        rw [Polynomial.mem_support_iff]; intro hz; apply hnz; change ((P.coeff e).coeff a).coeff u = 0; simp [hz]
      have heP : e ∈ P.support := by
        rw [MvPolynomial.mem_support_iff]; intro hz; rw [hz] at haP; simp at haP
      exact Finset.mem_biUnion.mpr ⟨e, heP, Finset.mem_biUnion.mpr ⟨a, haP, MvPolynomial.mem_support_iff.mpr hnz⟩⟩
  rw [hP_sum]
  refine Finset.dvd_sum fun u _ => dvd_mul_of_dvd_right ?_ _
  have hmap_dvd : MvPolynomial.map (algebraMap (Polynomial L) BaseField) q ∣
      MvPolynomial.map (algebraMap (Polynomial L) BaseField) (part u) := by
    obtain ⟨c, hc⟩ := hall (u 1) (u 0)
    rw [zCoeff_coeff_sourceToPoly5] at hc
    have heq_part : proj43 (embedL4 (Koala7000.StaticSurface.zvCoeff4 P (u 0) (u 1))) =
        MvPolynomial.map (algebraMap (Polynomial L) BaseField) (part u) :=
      proj43_embedL4_zvCoeff4 P u (part u) fun e a => by
        dsimp [part]
        rw [MvPolynomial.coeff_sum]
        simp_rw [MvPolynomial.coeff_monomial]
        by_cases heP : e ∈ P.support
        · rw [Finset.sum_eq_single e]
          · simp only [↓reduceIte, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
            by_cases haP : a ∈ (P.coeff e).support
            · rw [Finset.sum_eq_single a]
              · simp [coeffAt2]
              · intro a' _ hne; exact Finsupp.single_eq_of_ne hne.symm
              · intro hn; exact (hn haP).elim
            · rw [Finset.sum_eq_zero fun a' ha' => Finsupp.single_eq_of_ne (show a' ≠ a from fun h => haP (h ▸ ha')).symm]
              have hz : (P.coeff e).coeff a = 0 := Polynomial.notMem_support_iff.mp haP
              simp [coeffAt2, hz]
          · intro e' _ hne; simp [hne]
          · intro hn; exact (hn heP).elim
        · rw [Finset.sum_eq_zero fun e' he' => by simp [show e' ≠ e from fun h => heP (h ▸ he')]]
          have hz : P.coeff e = 0 := MvPolynomial.notMem_support_iff.mp heP
          simp [coeffAt2, hz]
    have hpr := congrArg proj43 hc
    rw [heq_part, map_mul, Koala7000.FloorBeforeFrob.proj43_emb34] at hpr
    exact ⟨proj43 c, hpr⟩
  exact map_dvd liftZFree (dvd_of_map_dvd_poly3 hq_ne hq_prim hmap_dvd)

private lemma exists_primitive_poly3 (p : Poly3) (hp : Irreducible p) :
    ∃ q : MvPolynomial (Fin 3) (Polynomial L),
      q ≠ 0 ∧ (¬ IsUnit q) ∧
      (∀ π : Polynomial L, Irreducible π → ¬ ∀ m, π ∣ q.coeff m) ∧
      Associated (MvPolynomial.map (algebraMap (Polynomial L) BaseField) q) p := by
  classical
  have hp_ne : p ≠ 0 := hp.ne_zero
  -- Clear denominators into `p0 ≠ 0`.
  have hcf : ∀ m ∈ p.support, ∃ num den : Polynomial L, den ≠ 0 ∧
      algebraMap (Polynomial L) BaseField den * p.coeff m =
        algebraMap (Polynomial L) BaseField num := fun m _ => by
    obtain ⟨⟨num, den, hden⟩, hmk⟩ :=
      IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial L)) (p.coeff m)
    refine ⟨num, den, mem_nonZeroDivisors_iff_ne_zero.mp hden, ?_⟩
    rw [← hmk]
    simpa [mul_comm] using (IsLocalization.mk'_spec' (FractionRing (Polynomial L)) num ⟨den, hden⟩)
  choose! numFn denFn hden_ne hden_eq using hcf
  let d : Polynomial L := ∏ m ∈ p.support, denFn m
  have hd_ne : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m hm => hden_ne m hm
  let p0 : MvPolynomial (Fin 3) (Polynomial L) :=
    ∑ m ∈ p.support, MvPolynomial.monomial m
      (numFn m * ∏ m' ∈ p.support.erase m, denFn m')
  have hp0_eq : MvPolynomial.map (algebraMap (Polynomial L) BaseField) p0 =
      MvPolynomial.C (algebraMap (Polynomial L) BaseField d) * p := by
    apply MvPolynomial.ext; intro m
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ p.support
    · rw [Finset.sum_eq_single m]
      · simp only [↓reduceIte, map_mul, map_prod]
        have hsplit : d = denFn m * ∏ m' ∈ p.support.erase m, denFn m' :=
          (Finset.mul_prod_erase p.support denFn hm).symm
        rw [hsplit, map_mul, ← map_prod]
        calc algebraMap (Polynomial L) BaseField (numFn m) *
              (algebraMap (Polynomial L) BaseField) (∏ m' ∈ p.support.erase m, denFn m')
            = (algebraMap (Polynomial L) BaseField (denFn m) * p.coeff m) *
              (algebraMap (Polynomial L) BaseField) (∏ m' ∈ p.support.erase m, denFn m') := by
              rw [hden_eq m hm]
          _ = _ := by ring
      · intro m' _ hne; exact by simp [hne]
      · intro hn; exact (hn hm).elim
    · rw [Finset.sum_eq_zero fun m' hm' => by simp [show m' ≠ m from fun h => hm (h ▸ hm')],
        MvPolynomial.notMem_support_iff.mp hm, mul_zero, map_zero]
  have hd_neB : algebraMap (Polynomial L) BaseField d ≠ 0 := fun h0 =>
    hd_ne (IsFractionRing.injective (Polynomial L) BaseField (by simpa using h0))
  have hp0_assoc : Associated (MvPolynomial.map (algebraMap (Polynomial L) BaseField) p0) p := by
    have hu : IsUnit (MvPolynomial.C (σ := Fin 3) (algebraMap (Polynomial L) BaseField d)⁻¹) :=
      (isUnit_iff_ne_zero.mpr (inv_ne_zero hd_neB)).map MvPolynomial.C
    refine ⟨hu.unit, ?_⟩
    rw [hp0_eq, IsUnit.unit_spec, mul_right_comm, ← map_mul,
      mul_inv_cancel₀ hd_neB, map_one, one_mul]
  -- Strip irreducible common factors from `p0` by induction on `(p0.coeff m0).natDegree`.
  obtain ⟨m0, hm0⟩ := MvPolynomial.support_nonempty.mpr (show p0 ≠ 0 from fun h0 =>
    hp_ne (by
      have hz := hp0_assoc.eq_zero_iff.mp (by rw [h0, map_zero])
      exact hz))
  have hm0_ne : p0.coeff m0 ≠ 0 := MvPolynomial.mem_support_iff.mp hm0
  suffices hstrip : ∀ (n : ℕ) (r : MvPolynomial (Fin 3) (Polynomial L)),
      r ≠ 0 → r.coeff m0 ≠ 0 → (r.coeff m0).natDegree ≤ n →
      Associated (MvPolynomial.map (algebraMap (Polynomial L) BaseField) r) p →
      ∃ q : MvPolynomial (Fin 3) (Polynomial L),
        q ≠ 0 ∧ (¬ IsUnit q) ∧
        (∀ π : Polynomial L, Irreducible π → ¬ ∀ m, π ∣ q.coeff m) ∧
        Associated (MvPolynomial.map (algebraMap (Polynomial L) BaseField) q) p from
    hstrip (p0.coeff m0).natDegree p0 (fun h0 => hm0_ne (by simp [h0])) hm0_ne le_rfl hp0_assoc
  intro n
  induction n with
  | zero =>
    intro r hr_ne hrm0 hdeg hass
    have hprim : ∀ π : Polynomial L, Irreducible π → ¬ ∀ m, π ∣ r.coeff m := by
      intro π hπ hall
      have hdiv := hall m0
      obtain ⟨c, hc⟩ := hdiv
      have hc_ne : c ≠ 0 := fun h0 => hrm0 (by rw [hc, h0, mul_zero])
      have hm := Polynomial.natDegree_mul hπ.ne_zero hc_ne
      have hp1 : 1 ≤ π.natDegree := by
        by_contra h0
        have hπ0 : π.natDegree = 0 := by omega
        have hπC : π = Polynomial.C (π.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hπ0
        exact hπ.not_isUnit (Polynomial.isUnit_iff.mpr
          ⟨π.coeff 0, (by intro hz; exact hπ.ne_zero (by rw [hπC, hz, map_zero]) : π.coeff 0 ≠ 0).isUnit, hπC.symm⟩)
      rw [← hc] at hm; omega
    have hnu : ¬ IsUnit r := fun hu =>
      hp.not_isUnit (hass.isUnit_iff.mp (hu.map _))
    exact ⟨r, hr_ne, hnu, hprim, hass⟩
  | succ n ih =>
    intro r hr_ne hrm0 hdeg hass
    by_cases hprim : ∀ π : Polynomial L, Irreducible π → ¬ ∀ m, π ∣ r.coeff m
    · exact ⟨r, hr_ne, fun hu => hp.not_isUnit (hass.isUnit_iff.mp (hu.map _)), hprim, hass⟩
    · push Not at hprim
      obtain ⟨π, hπ, hall⟩ := hprim
      let r' : MvPolynomial (Fin 3) (Polynomial L) :=
        ∑ m ∈ r.support, MvPolynomial.monomial m (Classical.choose (hall m))
      have hr_eq : r = MvPolynomial.C π * r' := by
        apply MvPolynomial.ext; intro m
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
        simp_rw [MvPolynomial.coeff_monomial]
        by_cases hm : m ∈ r.support
        · rw [Finset.sum_eq_single m]
          · simp only [↓reduceIte]; exact Classical.choose_spec (hall m)
          · intro m' _ hne; exact by simp [hne]
          · intro hn; exact (hn hm).elim
        · rw [Finset.sum_eq_zero fun m' hm' => by simp [show m' ≠ m from fun h => hm (h ▸ hm')],
            MvPolynomial.notMem_support_iff.mp hm, mul_zero]
      have hr'_ne : r' ≠ 0 := fun h0 => hr_ne (by rw [hr_eq, h0, mul_zero])
      have hrm0' : r'.coeff m0 ≠ 0 := fun h0 => hrm0 (by rw [hr_eq, MvPolynomial.coeff_C_mul, h0, mul_zero])
      have hπ_neB : algebraMap (Polynomial L) BaseField π ≠ 0 := fun h0 =>
        hπ.ne_zero (IsFractionRing.injective (Polynomial L) BaseField (by simpa using h0))
      have hdeg' : (r'.coeff m0).natDegree ≤ n := by
        have hcm : r.coeff m0 = π * r'.coeff m0 := by rw [hr_eq, MvPolynomial.coeff_C_mul]
        have hm := Polynomial.natDegree_mul hπ.ne_zero hrm0'
        have hp1 : 1 ≤ π.natDegree := by
          by_contra h0
          have hπ0 : π.natDegree = 0 := by omega
          have hπC : π = Polynomial.C (π.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hπ0
          exact hπ.not_isUnit (Polynomial.isUnit_iff.mpr
            ⟨π.coeff 0, (by intro hz; exact hπ.ne_zero (by rw [hπC, hz, map_zero]) : π.coeff 0 ≠ 0).isUnit, hπC.symm⟩)
        rw [← hcm] at hm; omega
      have hass' : Associated (MvPolynomial.map (algebraMap (Polynomial L) BaseField) r') p := by
        have hu : IsUnit (MvPolynomial.C (σ := Fin 3) (algebraMap (Polynomial L) BaseField π)) :=
          (isUnit_iff_ne_zero.mpr hπ_neB).map MvPolynomial.C
        have h1 : Associated (MvPolynomial.map (algebraMap (Polynomial L) BaseField) r')
            (MvPolynomial.map (algebraMap (Polynomial L) BaseField) r) := by
          refine ⟨hu.unit, ?_⟩
          rw [hr_eq, map_mul, MvPolynomial.map_C, IsUnit.unit_spec, mul_comm]
        exact h1.trans hass
      exact ih r' hr'_ne hrm0' hdeg' hass'

private def famMono7050 {u del} {M : P1.ModelAt 35505 u del} {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) : P1.FamilyAt Koala7000.StaticDiff.T7000 M Γ where
  scalar := F.scalar
  distinct := F.distinct
  mark γ hγ :=
    let mk := F.mark γ hγ
    { bad := { support := mk.bad.support
               decoder := mk.bad.decoder
               agreement := (by decide : Koala7000.StaticDiff.T7000 ≤ T7000).trans mk.bad.agreement
               degree := mk.bad.degree
               hits := mk.bad.hits
               nonjoint := mk.bad.nonjoint }
      avoids_deleted := mk.avoids_deleted
      scalar_fixed := mk.scalar_fixed
      scalar_degree := mk.scalar_degree
      scalar_hits := mk.scalar_hits
      pole_unit := mk.pole_unit
      identity := mk.identity }

theorem middle_from_banks (cov : Koala7000.Cascade26A.Coverage44)
    (h22J : IsolatedJet22JSpec7014) {u del} (M : P1.ModelAt 35505 u del) {Γ : Finset K}
    (hFam : P1.FamilyAt T7000 M Γ) (hlo : 1 ≤ M.overhead) (hhi : M.overhead ≤ 3429)
    (W : WindowCert) (banks : MiddleBanksData M hFam W) (b : Budget39 W)
    (hW_ub : W.hi < 47784) : Γ.card ≤ midBudget7000 := by
  classical
  let hFam0 : P1.FamilyAt Koala7000.StaticDiff.T7000 M Γ := famMono7050 hFam
  have hk2 : 2 ≤ b7000 + M.overhead.toNat := by unfold b7000; omega
  have hW_hi : M.overhead.toNat ≤ W.hi := banks.hhi
  have hW_lo : W.lo ≤ M.overhead.toNat := banks.hlo
  have hkM_le : b7000 + M.overhead.toNat ≤ b7000 + W.hi := Nat.add_le_add_left hW_hi b7000
  have hwt_hi := b.sizes
  let kM := b7000 + M.overhead.toNat
  let kW := b7000 + W.hi
  -- Factor `H0 = P_stat * P_mov` in `Source2` by splitting `normalizedFactors H0` into `z`-free vs not.
  let _ : StrongNormalizationMonoid Source2 := UniqueFactorizationMonoid.strongNormalizationMonoid
  let fac : Multiset Source2 := UniqueFactorizationMonoid.normalizedFactors banks.H0
  let fac_s : Multiset Source2 := fac.filter (fun R => IsZFreeSource2 R)
  let fac_m : Multiset Source2 := fac.filter (fun R => ¬ IsZFreeSource2 R)
  obtain ⟨uH, huH⟩ := UniqueFactorizationMonoid.prod_normalizedFactors banks.H0_ne
  let P_stat : Source2 := fac_s.prod
  let P_mov : Source2 := (uH : Source2) * fac_m.prod
  have hH0_fac : banks.H0 = P_stat * P_mov := by
    have hsplit : fac_s.prod * fac_m.prod = fac.prod := by
      rw [← Multiset.prod_add, Multiset.filter_add_not]
    calc banks.H0 = fac.prod * (uH : Source2) := huH.symm
      _ = (fac_s.prod * fac_m.prod) * (uH : Source2) := by rw [hsplit]
      _ = P_stat * P_mov := by dsimp [P_stat, P_mov]; ring
  have hP_stat_ne : P_stat ≠ 0 := fun h0 => banks.H0_ne (by rw [hH0_fac, h0, zero_mul])
  have hP_mov_ne : P_mov ≠ 0 := fun h0 => banks.H0_ne (by rw [hH0_fac, h0, mul_zero])
  have hP_stat_Z : IsZFreeSource2 P_stat := by
    dsimp [P_stat]
    have hprod_Z : ∀ s : Multiset Source2, (∀ R ∈ s, IsZFreeSource2 R) → IsZFreeSource2 s.prod := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty =>
        intro e a u hnz
        change coeffAt2 (1 : Source2) e a u ≠ 0 at hnz
        by_contra hu
        have : coeffAt2 (1 : Source2) e a u = 0 := by
          unfold coeffAt2
          rw [MvPolynomial.coeff_one]
          split_ifs with he
          · rw [Polynomial.coeff_one]
            split_ifs with ha
            · rw [MvPolynomial.coeff_one, ite_eq_right (Ne.symm hu)]
            · simp
          · simp
        exact hnz this
      | cons a s ih =>
        rw [Multiset.prod_cons]
        have ha : IsZFreeSource2 a := hs a (Multiset.mem_cons_self a s)
        have hsr : IsZFreeSource2 s.prod := ih (fun R hR => hs R (Multiset.mem_cons_of_mem hR))
        intro e a0 u hnz
        have hmul_c : coeffAt2 (a * s.prod) e a0 u =
            ∑ p ∈ Finset.antidiagonal e, ∑ q ∈ Finset.antidiagonal a0,
              ∑ v ∈ Finset.antidiagonal u, coeffAt2 a p.1 q.1 v.1 * coeffAt2 s.prod p.2 q.2 v.2 := by
          change (((a * s.prod).coeff e).coeff a0).coeff u = _
          rw [MvPolynomial.coeff_mul, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Polynomial.coeff_mul, MvPolynomial.coeff_sum]
          refine Finset.sum_congr rfl fun q _ => MvPolynomial.coeff_mul _ _ _
        rw [hmul_c] at hnz
        by_contra hu
        apply hnz
        refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun v hv => ?_
        have hsum : v.1 + v.2 = u := Finset.mem_antidiagonal.mp hv
        by_cases hv1 : v.1 = 0
        · have hv2 : v.2 ≠ 0 := fun h => hu (by rw [← hsum, hv1, h, add_zero])
          have hz : coeffAt2 s.prod p.2 q.2 v.2 = 0 := by
            by_contra hc; exact hv2 (hsr p.2 q.2 v.2 hc)
          rw [hz, mul_zero]
        · have hz : coeffAt2 a p.1 q.1 v.1 = 0 := by
            by_contra hc; exact hv1 (ha p.1 q.1 v.1 hc)
          rw [hz, zero_mul]
    exact hprod_Z fac_s fun R hR => (Multiset.mem_filter.mp hR).2
  let S0_stat : Poly4 := Koala7000.Bezout3Cap.sourceToPoly4 P_stat
  let H0' : Poly5 := sourceToPoly5 P_mov
  have hfac0 : sourceToPoly5 banks.H0 = Polynomial.C S0_stat * H0' := by
    rw [hH0_fac, map_mul, sourceToPoly5_of_zFreeSource2 hP_stat_Z]
  have hS0_ne : S0_stat ≠ 0 := by
    intro h0; apply sourceToPoly5_ne_zero hP_stat_ne
    rw [sourceToPoly5_of_zFreeSource2 hP_stat_Z]
    change Polynomial.C S0_stat = 0; rw [h0, map_zero]
  have hH0'_ne : H0' ≠ 0 := sourceToPoly5_ne_zero hP_mov_ne
  have hS0_Z : IsZFree S0_stat := by
    intro m hm
    by_contra hm3
    have hcoeff_z : S0_stat.coeff m = 0 := by
      have : m 3 = 0 := by
        have hc := Koala7060.StaticExcess.sourceToPoly4_isZFree hP_stat_Z m hm
        exact hc
      exact (hm3 this).elim
    exact MvPolynomial.mem_support_iff.mp hm hcoeff_z
  have hH0'_prim : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H0'.coeff j) := by
    intro p hp hall
    obtain ⟨q, hq_ne, hq_nu, hq_prim, hq_ass⟩ := exists_primitive_poly3 p hp
    have hdvd_pmov : liftZFree q ∣ P_mov :=
      liftZFree_dvd_of_emb34_dvd_zCoeff hq_ne hq_prim fun j i =>
        (emb34.toRingHom.map_dvd hq_ass.dvd).trans (hall j i)
    have hlz_ne : liftZFree q ≠ 0 := fun h0 => hP_mov_ne (by
      obtain ⟨c, hc⟩ := hdvd_pmov; rw [hc, h0, zero_mul])
    have hlz_nu : ¬ IsUnit (liftZFree q) := fun hu => by
      have hsum_deg : q.totalDegree = 0 := by
        have h1 : (liftZFree q).totalDegree = 0 := by
          obtain ⟨u1, hu1⟩ := hu
          have hmul := MvPolynomial.totalDegree_mul_of_isDomain u1.ne_zero u1⁻¹.ne_zero
          rw [Units.mul_inv, MvPolynomial.totalDegree_one] at hmul
          have h0 : (u1 : Source2).totalDegree = 0 := by omega
          rwa [hu1] at h0
        by_contra hpos
        have hpos' : 0 < q.totalDegree := Nat.pos_of_ne_zero hpos
        have hdef : q.totalDegree = q.support.sup (fun s : Fin 3 →₀ ℕ => s.sum fun _ e => e) := rfl
        rw [hdef] at hpos'
        obtain ⟨m, hm, hdeg⟩ := Finset.exists_mem_eq_sup' (MvPolynomial.support_nonempty.mpr hq_ne)
          (fun m : Fin 3 →₀ ℕ => m.sum fun _ e => e)
        have hm_pos : 0 < m.sum (fun _ e => e) := by
          rw [Finset.sup'_eq_sup] at hdeg; omega
        have hcoeff_ne : ((liftZFree q).coeff m) ≠ 0 := by
          rw [coeff_liftZFree]; intro hz
          apply MvPolynomial.mem_support_iff.mp hm
          exact Polynomial.map_injective (MvPolynomial.C (σ := Fin 2) (R := L))
            (MvPolynomial.C_injective _ _) (by simpa using hz)
        have hm_in : m ∈ (liftZFree q).support := MvPolynomial.mem_support_iff.mpr hcoeff_ne
        have hle := Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum fun _ e => e) hm_in
        change (liftZFree q).totalDegree ≥ m.sum (fun _ e => e) at hle
        omega
      have hqC : q = MvPolynomial.C (q.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hsum_deg
      have hc_nu : ¬ IsUnit (q.coeff 0) := fun hu' => hq_nu (hqC ▸ hu'.map MvPolynomial.C)
      have hcu : IsUnit ((liftZFree q).coeff 0) := by
        have hconst := hu.map (MvPolynomial.constantCoeff (σ := Fin 3) (R := Polynomial (MvPolynomial (Fin 2) L)))
        rwa [MvPolynomial.constantCoeff_eq] at hconst
      have hcu' : IsUnit (q.coeff 0) := by
        rw [coeff_liftZFree] at hcu
        have h2 := hcu.map (Polynomial.mapRingHom (MvPolynomial.constantCoeff (σ := Fin 2) (R := L)))
        have hinv : ((q.coeff 0).map (MvPolynomial.C (σ := Fin 2) (R := L))).map
            (MvPolynomial.constantCoeff (σ := Fin 2) (R := L)) = q.coeff 0 := by
          rw [Polynomial.map_map]; simp [RingHom.comp_apply]
        change IsUnit (Polynomial.map (MvPolynomial.constantCoeff (σ := Fin 2) (R := L))
          (Polynomial.map (MvPolynomial.C (σ := Fin 2) (R := L)) (q.coeff 0))) at h2
        rwa [hinv] at h2
      exact hc_nu hcu'
    obtain ⟨R, hR_irr, hR_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hlz_nu hlz_ne
    have hR_Z : IsZFreeSource2 R :=
      Koala7060.StaticExcess.isZFreeSource2_of_dvd_ne hlz_ne (isZFreeSource2_liftZFree q) hR_dvd
    have hR_pmov : R ∣ fac_m.prod :=
      uH.isUnit.dvd_mul_left.mp (hR_dvd.trans hdvd_pmov)
    have hR_mem : ∃ S ∈ fac_m, Associated R S := by
      have hdvd_ms : ∀ s : Multiset Source2, R ∣ s.prod → ∃ S ∈ s, R ∣ S := by
        intro s
        induction s using Multiset.induction_on with
        | empty =>
          intro h1; exfalso; exact hR_irr.not_isUnit (isUnit_of_dvd_one h1)
        | cons a s ih =>
          rw [Multiset.prod_cons]
          intro h1
          rcases hR_irr.prime.dvd_or_dvd h1 with ha | hs
          · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
          · obtain ⟨S, hS, hRS⟩ := ih hs; exact ⟨S, Multiset.mem_cons_of_mem hS, hRS⟩
      obtain ⟨S, hS, hRS⟩ := hdvd_ms fac_m hR_pmov
      have hS_irr := UniqueFactorizationMonoid.irreducible_of_normalized_factor S
        (Multiset.mem_filter.mp hS).1
      exact ⟨S, hS, hR_irr.associated_of_dvd hS_irr hRS⟩
    obtain ⟨S, hS, hRS⟩ := hR_mem
    have hS_Z : IsZFreeSource2 S := by
      obtain ⟨uS, huS⟩ := hRS
      have h1 : S ∣ R := ⟨(uS⁻¹ : Source2ˣ), by rw [← huS, mul_assoc, Units.mul_inv, mul_one]⟩
      exact Koala7060.StaticExcess.isZFreeSource2_of_dvd_ne hR_irr.ne_zero hR_Z h1
    exact (Multiset.mem_filter.mp hS).2 hS_Z
  have ⟨hH5_deg, hH5_cap⟩ :=
    sourceToPoly5_caps (Koala7000.Plucker.triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ banks.H0_amb)
  have hH0'_deg : H0'.natDegree ≤ W.h0.A := by
    have hm := Polynomial.natDegree_C_mul hS0_ne (p := H0')
    rw [← hfac0] at hm; omega
  have hcoeff_eq : ∀ j i, zCoeff i ((sourceToPoly5 banks.H0).coeff j) = S0_stat * zCoeff i (H0'.coeff j) := fun j i => by
    rw [hfac0, Polynomial.coeff_C_mul, ← emb34_coeff_poly4EquivPolyZ, ← emb34_coeff_poly4EquivPolyZ,
      map_mul, ← emb34_proj43_of_isZFree hS0_Z, poly4EquivPolyZ_emb34, Polynomial.coeff_C_mul, map_mul]
  have hdegZ : ∀ j, ∀ m ∈ (H0'.coeff j).support, m 3 ≤ W.h0.A := by
    intro j m hm
    have hnz : zCoeff (m 3) (H0'.coeff j) ≠ 0 := by
      intro hz; apply MvPolynomial.mem_support_iff.mp hm
      rw [← coeff_zCoeff_self, hz]; simp
    have hmul_ne : zCoeff (m 3) ((sourceToPoly5 banks.H0).coeff j) ≠ 0 := by
      rw [hcoeff_eq]; exact mul_ne_zero hS0_ne hnz
    obtain ⟨m', hm'⟩ := MvPolynomial.support_nonempty.mpr hmul_ne
    rw [MvPolynomial.mem_support_iff, coeff_zCoeff] at hm'
    split_ifs at hm' with hm'3
    · have hmem5 : m' + Finsupp.single (3 : Fin 4) (m 3) ∈ ((sourceToPoly5 banks.H0).coeff j).support :=
        MvPolynomial.mem_support_iff.mpr hm'
      have hle := (hH5_cap j _ hmem5).1
      simp [hm'3] at hle; exact hle
    · exact (hm' rfl).elim
  have hcap0_le : leCap4 (addCap4 (exactCap4 S0_stat) (cap4OfPoly5 H0')) (cap4OfRow W.h0.D W.h0.w W.h0.t W.h0.u) := by
    have hper : ∀ j ∈ H0'.support, ∀ m ∈ (H0'.coeff j).support,
        (exactCap4 S0_stat).1 + (m 0 + m 1 + m 2) ≤ W.h0.D ∧
        (exactCap4 S0_stat).2.1 + (m 1 + m 2) ≤ W.h0.t ∧
        (exactCap4 S0_stat).2.2.1 + m 2 ≤ W.h0.u ∧
        (exactCap4 S0_stat).2.2.2 + (m 1 + 2 * m 2) ≤ min W.h0.w (W.h0.t + W.h0.u) := by
      intro j _ m hm
      have hm_z : m - Finsupp.single (3 : Fin 4) (m 3) ∈ (zCoeff (m 3) (H0'.coeff j)).support := by
        rw [MvPolynomial.mem_support_iff, coeff_zCoeff_self]; exact MvPolynomial.mem_support_iff.mp hm
      have hnz : zCoeff (m 3) (H0'.coeff j) ≠ 0 := MvPolynomial.support_nonempty.mp ⟨_, hm_z⟩
      have hex_mul := exactCap4_mul hS0_ne hnz
      rw [← hcoeff_eq] at hex_mul
      have hle5 := leCap4_exactCap4_of_hasCap4 (hasCap4_zCoeff (hH5_cap j) (m 3))
      rw [hex_mul] at hle5
      have hm_le := hasCap4_exactCap4 (isZFree_zCoeff (m 3) (H0'.coeff j)) _ hm_z
      dsimp only [addCap4, leCap4, cap4OfRow] at hle5
      have h0s : (m - Finsupp.single (3 : Fin 4) (m 3)) 0 = m 0 := by simp
      have h1s : (m - Finsupp.single (3 : Fin 4) (m 3)) 1 = m 1 := by simp
      have h2s : (m - Finsupp.single (3 : Fin 4) (m 3)) 2 = m 2 := by simp
      rcases hm_le with ⟨_, h3, h2, h4, h1⟩
      rw [h0s, h1s, h2s] at h1; rw [h1s, h2s] at h2 h4; rw [h2s] at h3
      dsimp only at h1 h2 h3 h4; omega
    obtain ⟨j0, hj0⟩ := Polynomial.support_nonempty.mpr hH0'_ne
    obtain ⟨m0, hm0⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hj0)
    have hS_le := hper j0 hj0 m0 hm0
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (exactCap4 S0_stat).1 + (cap4OfPoly5 H0').1 ≤ W.h0.D
      suffices h : (cap4OfPoly5 H0').1 ≤ W.h0.D - (exactCap4 S0_stat).1 by omega
      exact Finset.sup_le fun j hj => Finset.sup_le fun m hm => by have := (hper j hj m hm).1; omega
    · change (exactCap4 S0_stat).2.1 + (cap4OfPoly5 H0').2.1 ≤ W.h0.t
      suffices h : (cap4OfPoly5 H0').2.1 ≤ W.h0.t - (exactCap4 S0_stat).2.1 by omega
      exact Finset.sup_le fun j hj => Finset.sup_le fun m hm => by have := (hper j hj m hm).2.1; omega
    · change (exactCap4 S0_stat).2.2.1 + (cap4OfPoly5 H0').2.2.1 ≤ W.h0.u
      suffices h : (cap4OfPoly5 H0').2.2.1 ≤ W.h0.u - (exactCap4 S0_stat).2.2.1 by omega
      exact Finset.sup_le fun j hj => Finset.sup_le fun m hm => by have := (hper j hj m hm).2.2.1; omega
    · change (exactCap4 S0_stat).2.2.2 + (cap4OfPoly5 H0').2.2.2 ≤ min W.h0.w (W.h0.t + W.h0.u)
      suffices h : (cap4OfPoly5 H0').2.2.2 ≤ min W.h0.w (W.h0.t + W.h0.u) - (exactCap4 S0_stat).2.2.2 by omega
      exact Finset.sup_le fun j hj => Finset.sup_le fun m hm => by have := (hper j hj m hm).2.2.2; omega
  obtain ⟨hs, hm⟩ := separate hcap0_le
  have hS0_cap : HasCap4 S0_stat ((rowClass4 W.h0).1, 0) :=
    hasCap4_mono (c1 := (exactCap4 S0_stat, 0)) ⟨hs, le_rfl⟩ (hasCap4_exactCap4 hS0_Z)
  have hH0'_cap : ∀ j, HasCap4 (H0'.coeff j) (rowClass4 W.h0) := fun j =>
    hasCap4_mono (c1 := (cap4OfPoly5 H0', W.h0.A)) ⟨hm, le_rfl⟩ (hasCap4_cap4OfPoly5 hdegZ j)
  have hS0_wt : TrueWeightLT S0_stat kM p7000 := by
    obtain ⟨j0, hj0⟩ := Polynomial.support_nonempty.mpr (sourceToPoly5_ne_zero banks.H0_ne)
    obtain ⟨i0, hi0⟩ := exists_zCoeff_ne_zero (Polynomial.mem_support_iff.mp hj0)
    have hzv_ne : Koala7000.StaticSurface.zvCoeff4 banks.H0 i0 j0 ≠ 0 := fun h0 => hi0 (by
      rw [zCoeff_coeff_sourceToPoly5, h0, map_zero])
    have hdvd : S0_stat ∣ embedL4 (Koala7000.StaticSurface.zvCoeff4 banks.H0 i0 j0) := by
      rw [← zCoeff_coeff_sourceToPoly5]; exact ⟨zCoeff i0 (H0'.coeff j0), hcoeff_eq j0 i0⟩
    have hwt0 := trueWeightLT_of_dvd_zvCoeff4 hk2 banks.H0_amb hzv_ne hS0_Z hS0_ne hdvd
    exact trueWeightLT_mono hwt0 (by
      have h1 := wt2_mono W.h0 banks.hhi
      have h2 := hwt_hi.1
      have hsub := Nat.sub_le (W.h0.S * T7000 + 2 * M.overhead.toNat * (W.h0.D + W.h0.w))
        (rowGap 2 M.overhead.toNat W.h0.ek)
      exact hsub.trans (h1.trans h2))
  -- Case split on `W.h0.ek`:
  by_cases hek0 : W.h0.ek = 0
  · let Γ_s0 : Finset K := Γ.filter fun γ => MvPolynomial.eval (jetPoint M hFam γ) S0_stat = 0
    have hstatic : Γ_s0.card ≤ staticPrice W := by
      have hCh₀ : Chamber4 (rowClass4 W.h0).1 := Koala7014.ReverseCheck.ch_row b.init.1
      have hPlt : (rowClass4 W.h0).1.1 < p7000 := b.init.1.2.2.2.2
      have hbd := static_surface_product_count M hFam0 (by omega) (by omega)
        hCh₀ hPlt hS0_ne hS0_cap hS0_wt (Finset.filter_subset _ _) (fun γ hγ => by
          rw [Koala7000.StaticDiff.eval_staticJetPoint_eq_jetPoint M hFam0 γ hS0_Z]
          exact (Finset.mem_filter.mp hγ).2)
      have hC_le : csConst kM ≤ csConst kW :=
        Nat.mul_le_mul (by omega) (Cstat_mono hkM_le (by dsimp [kW, b7000, Koala7000.StaticDiff.T7000]; omega))
      have hcp_le : cpConst kM ≤ cpConst kW :=
        cpConst_mono hkM_le (by dsimp [kW, b7000, Koala7000.StaticDiff.T7000]; omega)
      have hsp : staticPrice W = csConst kW * (J4 (rowClass4 W.h0).1).toNat +
          cpConst kW * ((rowClass4 W.h0).1.1 * (rowClass4 W.h0).1.1) := by
        simp [staticPrice, hek0, kW]
      rw [hsp]
      have hJ : 0 ≤ J4 (rowClass4 W.h0).1 := J4_nonneg hCh₀
      have hJq : (J4 (rowClass4 W.h0).1 : ℚ) = ((J4 (rowClass4 W.h0).1).toNat : ℚ) := by
        exact_mod_cast (Int.toNat_of_nonneg hJ).symm
      rw [hJq] at hbd
      have hC_leQ : (csConst kM : ℚ) ≤ (csConst kW : ℚ) := by exact_mod_cast hC_le
      have hcp_leQ : (cpConst kM : ℚ) ≤ (cpConst kW : ℚ) := by exact_mod_cast hcp_le
      have hJ_nn : (0 : ℚ) ≤ ((J4 (rowClass4 W.h0).1).toNat : ℚ) := by positivity
      have hleQ : (Γ_s0.card : ℚ) ≤ ((csConst kW * (J4 (rowClass4 W.h0).1).toNat +
          cpConst kW * ((rowClass4 W.h0).1.1 * (rowClass4 W.h0).1.1) : ℕ) : ℚ) := by
        have h1 : (csConst kM : ℚ) * ((J4 (rowClass4 W.h0).1).toNat : ℚ) ≤
            (csConst kW : ℚ) * ((J4 (rowClass4 W.h0).1).toNat : ℚ) :=
          mul_le_mul_of_nonneg_right hC_leQ hJ_nn
        have h2 : (cpConst kM : ℚ) * ((rowClass4 W.h0).1.1 * (rowClass4 W.h0).1.1 : ℚ) ≤
            (cpConst kW : ℚ) * ((rowClass4 W.h0).1.1 * (rowClass4 W.h0).1.1 : ℚ) :=
          mul_le_mul_of_nonneg_right hcp_leQ (mul_self_nonneg _)
        have hjp : ∀ γ, jetPoint M hFam0 γ = jetPoint M hFam γ := fun _ => rfl
        have hbd' : (Γ_s0.card : ℚ) ≤
            (cpConst kM : ℚ) * ((rowClass4 W.h0).1.1 * (rowClass4 W.h0).1.1 : ℚ) +
            (csConst kM : ℚ) * ((J4 (rowClass4 W.h0).1).toNat : ℚ) := by
          simpa only [hjp, sq, kM] using hbd
        push_cast
        linarith
      exact_mod_cast hleQ
    have hH0_van : ∀ γ ∈ Γ, γ ∉ Γ_s0 → ∀ r0 ≤ W.h0.g, ∀ r1 ≤ W.h0.g,
        MvPolynomial.eval (jetPoint M hFam γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H0'))) = 0 :=
      fun γ hγ hnot =>
        stripped_hasse_vanishing M hFam hS0_Z hfac0 banks.H0_zero γ hγ
          (fun h0 => hnot (Finset.mem_filter.mpr ⟨hγ, h0⟩))
    exact (cascade_reverse_bound cov M hFam0 (by omega) hhi h22J W
      banks.hlo banks.hhi banks.Dpole banks.hres banks.P1 banks.P1_ne banks.P1_amb banks.P1_zero
      banks.tests hS0_ne hS0_Z hS0_cap hS0_wt hH0'_ne hH0'_prim hH0'_deg hH0'_cap Γ_s0 hH0_van hstatic b).trans
      (by decide)
  · -- `W.h0.ek ≥ 1`: ZERO-`Γ_bad` pointwise static excess dichotomy!
    let wordL : K1.I → L := fun i => algebraMap K L (M.word i)
    let gapZ : ℤ := ((T7000 + 2 + 2 * M.overhead.toNat : ℕ) : ℤ) - (kM : ℤ)
    let isBad (γ : K) : Prop :=
      evalAt2 P_stat (M.label γ) (hFam.scalar γ) = 0 ∧
      ∃ A' : Finset K1.I, ∃ (hγG : γ ∈ Γ), A' ⊆ (hFam.mark γ hγG).bad.support ∧
        A'.card = T7000 ∧ (W.h0.ek : ℤ) * gapZ < excess2 banks.Crt Finset.univ wordL A' kM P_stat
    let Γ_s0 : Finset K := Γ.filter isBad
    have hstatic : Γ_s0.card ≤ staticPrice W := by
      have hCh₀ : Chamber4 (rowClass4 W.h0).1 := Koala7014.ReverseCheck.ch_row b.init.1
      have hPlt : (rowClass4 W.h0).1.1 < p7000 := b.init.1.2.2.2.2
      have hbd := static_excess_product_count_of_pointwise_at (e_kill := W.h0.ek) (T := T7000) banks.Crt Finset.univ M hFam0
        (by omega) (by omega) (by decide) (Finset.filter_subset _ _)
        (fun γ hγ => banks.hres γ (Finset.mem_filter.mp hγ).1)
        banks.hnode
        (fun γ hγ i _ => banks.Crt.regular i (K1_14_1.seedPair (M.label γ) i)
          ((banks.hres γ (Finset.mem_filter.mp hγ).1) i).1)
        hP_stat_ne hP_stat_Z
        (fun γ hγ => by
          have hm : isBad γ := (Finset.mem_filter.mp hγ).2
          obtain ⟨A', _, hsub', hcard', hex'⟩ := hm.2
          exact ⟨A', hsub', hcard', by simpa [Finset.card_univ, Fintype.card_fin, gapZ, kM, wordL] using hex'⟩)
        hCh₀ hPlt hS0_cap hS0_wt
        (fun γ hγ => ((Finset.mem_filter.mp hγ).2 : isBad γ).1)
      have hmono := excessTotal_le_excessPriceNat (ek := W.h0.ek) hCh₀ hkM_le (by dsimp [kW, b7000, Koala7000.StaticDiff.T7000]; have := banks.hhi; omega)
      have hsp : staticPrice W = excessPriceNat (rowClass4 W.h0).1 kW W.h0.ek := by
        simp [staticPrice, hek0, kW]
      rw [hsp]
      exact_mod_cast hbd.trans hmono
    have hH0_van : ∀ γ ∈ Γ, γ ∉ Γ_s0 → ∀ r0 ≤ W.h0.g, ∀ r1 ≤ W.h0.g,
        MvPolynomial.eval (jetPoint M hFam γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H0'))) = 0 := by
      have hz0 (i : Fin 2) (P : Source2) : sourceHasse2 i 0 P = P := by
        apply MvPolynomial.ext; intro e
        apply Polynomial.ext; intro a
        apply MvPolynomial.ext; intro u
        change coeffAt2 (sourceHasse2 i 0 P) e a u = coeffAt2 P e a u
        rw [Koala6971.Order2.coeffAt2_sourceHasse2, Koala6971.Order2.seedCoeff_coeff_eq]
        simp [coeffAt2]
      intro γ hγ hnot r0 hr0 r1 hr1
      by_cases hS : MvPolynomial.eval (jetPoint M hFam γ) S0_stat = 0
      · -- Pointwise `excess2` on `Q := sourceHasse2 1 r1 (sourceHasse2 0 r0 P_mov)` is `≥ 1`!
        let Q : Source2 := sourceHasse2 1 r1 (sourceHasse2 0 r0 P_mov)
        have hQ_eq : MvPolynomial.eval (jetPoint M hFam γ)
            (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H0'))) = 0 ↔
            evalAt2 Q (M.label γ) (hFam.scalar γ) = 0 := by
          rw [← sourceToPoly5_hasseZ, ← sourceToPoly5_hasseV]
          change MvPolynomial.aeval (jetPoint M hFam γ) (specFrob (sourceToPoly5 Q)) = 0 ↔ _
          rw [aeval_jetPoint_specFrob]
          exact ⟨fun h => IsFractionRing.injective (Polynomial L) BaseField (by simpa using h),
            fun h => by rw [h, map_zero]⟩
        rw [hQ_eq]
        by_cases hQ0 : Q = 0
        · simp [hQ0, evalAt2]
        · have hPQ_eq : P_stat * Q = sourceHasse2 1 r1 (sourceHasse2 0 r0 banks.H0) := by
            rw [hH0_fac, sourceHasse2_mul_zFree 0 r0 hP_stat_Z, sourceHasse2_mul_zFree 1 r1 hP_stat_Z]
          have hPQ_ne : P_stat * Q ≠ 0 := mul_ne_zero hP_stat_ne hQ0
          have hPQ_amb : P_stat * Q ∈ Koala7000.Plucker.TriWeightedAmbient W.h0.D W.h0.w W.h0.t W.h0.u
              W.h0.A W.h0.A kM (W.h0.S * T7000 + 2 * M.overhead.toNat * (W.h0.D + W.h0.w) -
                rowGap 2 M.overhead.toNat W.h0.ek) := by
            rw [hPQ_eq]
            exact sourceHasse2_mem_triWeightedAmbient 1 r1
              (sourceHasse2_mem_triWeightedAmbient 0 r0 banks.H0_amb)
          have hPQ_phys : P_stat * Q ∈ Koala6971.Order2.physical2 wordL W.h0.S := by
            rw [hPQ_eq]
            exact mem_physical2_sourceHasse2 wordL W.h0.S 1 r1
              (mem_physical2_sourceHasse2 wordL W.h0.S 0 r0 banks.H0_phys)
          have hPQ_pole : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
              P_stat * Q ∈ Koala7000.Plucker.singleBlockPoleSpace banks.Crt i (W.h0.D + W.h0.w) 0 := by
            intro i _
            fin_cases i
            · have hp0 := sourceHasse2_other_mem_singleBlockPoleSliceSpace banks.Crt 0 (W.h0.D + W.h0.w) W.h0.g r1 banks.H0_pole0
              have hc : P_stat * Q = sourceHasse2 0 r0 (sourceHasse2 1 r1 banks.H0) := by
                rw [hPQ_eq]; exact sourceHasse2_comm 1 0 r1 r0 banks.H0
              rw [hc]
              intro r hr
              have hr0' : r = 0 := Nat.eq_zero_of_le_zero hr
              subst hr0'
              rw [hz0]
              exact mem_singleBlockPoleSpace_of_sliceSpace banks.Crt 0 (W.h0.D + W.h0.w) W.h0.g hp0 r0 hr0
            · have hp1 := sourceHasse2_other_mem_singleBlockPoleSliceSpace banks.Crt 1 (W.h0.D + W.h0.w) W.h0.g r0 banks.H0_pole1
              rw [hPQ_eq]
              intro r hr
              have hr0' : r = 0 := Nat.eq_zero_of_le_zero hr
              subst hr0'
              rw [hz0]
              exact mem_singleBlockPoleSpace_of_sliceSpace banks.Crt 1 (W.h0.D + W.h0.w) W.h0.g hp1 r1 hr1
          obtain ⟨A', hA'_sub, hA'_card⟩ := Finset.exists_subset_card_eq (hFam.mark γ hγ).bad.agreement
          have hge := excess2_ge_of_mem banks.Crt Finset.univ hk2 A' hPQ_ne hPQ_amb hPQ_phys hPQ_pole
          have hadd := excess2_mul banks.Crt Finset.univ wordL A' hk2 hP_stat_ne hQ0
          have hstat_ev : evalAt2 P_stat (M.label γ) (hFam.scalar γ) = 0 := by
            have ha := aeval_jetPoint_specFrob M hFam γ P_stat
            rw [sourceToPoly5_of_zFreeSource2 hP_stat_Z, show specFrob (Polynomial.C S0_stat) = S0_stat by simp [specFrob]] at ha
            have h0 : algebraMap (Polynomial L) BaseField (evalAt2 P_stat (M.label γ) (hFam.scalar γ)) = 0 := by
              rw [← ha]; exact hS
            exact IsFractionRing.injective (Polynomial L) BaseField (by simpa using h0)
          have hle_stat : excess2 banks.Crt Finset.univ wordL A' kM P_stat ≤ (W.h0.ek : ℤ) * gapZ := by
            by_contra hgt
            exact hnot (Finset.mem_filter.mpr ⟨hγ, hstat_ev, A', hγ, hA'_sub, hA'_card, lt_of_not_ge hgt⟩)
          have hpos_Q : 0 < excess2 banks.Crt Finset.univ wordL A' kM Q := by
            have hgap_eq : rowGap 2 M.overhead.toNat W.h0.ek ≤ W.h0.S * T7000 + 2 * M.overhead.toNat * (W.h0.D + W.h0.w) :=
              banks.H0_gap
            rw [hA'_card] at hge
            simp only [Finset.card_univ, Fintype.card_fin] at hge
            have hsub : ((W.h0.S * T7000 + 2 * M.overhead.toNat * (W.h0.D + W.h0.w) : ℕ) : ℤ) -
                ((W.h0.S * T7000 + 2 * M.overhead.toNat * (W.h0.D + W.h0.w) - rowGap 2 M.overhead.toNat W.h0.ek : ℕ) : ℤ) =
                (rowGap 2 M.overhead.toNat W.h0.ek : ℤ) := by
              rw [Nat.cast_sub hgap_eq]; ring
            have hrg : (rowGap 2 M.overhead.toNat W.h0.ek : ℤ) = (W.h0.ek : ℤ) * gapZ + 1 := by
              unfold rowGap
              rw [ite_eq_right hek0]
              dsimp only [gapZ, kM, Koala7000.MiddleBanks.T7000, Koala7000.MiddleBanks.b7000,
                Koala7000.StaticDiff.T7000, Koala7000.StaticDiff.b7000]
              push_cast
              have : 131071 + M.overhead.toNat ≤ 178955 + 2 * M.overhead.toNat := by omega
              rw [Nat.cast_sub this]; push_cast; ring
            linarith
          exact evalAt2_eq_zero_of_excess2_pos banks.Crt Finset.univ wordL A' hk2 hpos_Q
            (banks.hres γ hγ) banks.hnode
            (fun i _ => banks.Crt.regular i (K1_14_1.seedPair (M.label γ) i) ((banks.hres γ hγ) i).1)
            (by
              have hm := (hFam.mark γ hγ).scalar_degree
              rw [K1_14.liftPoly, Polynomial.natDegree_map]
              rcases hm with h0 | hle
              · simp [h0]
              · have hk_val : (P1.k : ℤ) - 1 = (b7000 : ℤ) := by decide
                omega)
            (fun j hj => by
              have hh := (hFam.mark γ hγ).scalar_hits j (hA'_sub hj)
              rw [K1_14.liftPoly, K1_14_1.nodeL, Polynomial.eval_map, Polynomial.eval₂_at_apply, hh])
      · exact stripped_hasse_vanishing M hFam hS0_Z hfac0 banks.H0_zero γ hγ hS r0 hr0 r1 hr1
    exact (cascade_reverse_bound cov M hFam0 (by omega) hhi h22J W
      banks.hlo banks.hhi banks.Dpole banks.hres banks.P1 banks.P1_ne banks.P1_amb banks.P1_zero
      banks.tests hS0_ne hS0_Z hS0_cap hS0_wt hH0'_ne hH0'_prim hH0'_deg hH0'_cap Γ_s0 hH0_van hstatic b).trans
      (by decide)

end
end Koala7000.MiddleWindow7000
