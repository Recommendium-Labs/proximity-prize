import ProximityPrize.SubmissionLower.Asymmetric7029
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7000.MiddleBanks

open Polynomial Finset
open K1 (I K)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open Koala6971.Order2 (Source2 physical2 sourceHasse2 evalAt2)
open Koala7000.TriNodeRank (TriRectAmbient triLayerCount triLayerIndex triCount triDegreeSum triIndexSum
  triLayerRank triRank triLayerFast triRankFast triRank_eq_fast)
open Koala7000.Plucker (cCount rCount uCount gradeU gradeNum gradeG pluckerU pluckerG
  triSum cCountNat rCountNat uCountNat gradeUNat gradeNumNat gradeGNat pluckerUNat pluckerGNat
  cCount_eq_nat rCount_eq_nat pluckerU_eq_nat pluckerG_eq_nat greedyFill greedyFillGo
  TriWeightedAmbient singleBlockPoleSliceSpace triWeightedAmbient_le_rect
  exists_one_pole_donor exists_two_pole_donor evalAt2_zero_of_one_pole evalAt2_zero_of_two_pole
  postgraph2 postgraph2_ne_zero exists_rectangular_donor evalAt2_zero_of_rectangular)
open scoped Polynomial BigOperators

private lemma rowCheck_implies {lo hi l h : ℕ} {r : BankRow}
    (hok : rowCheck lo hi l r = true) (hlo : lo ≤ h) (hhi : h ≤ hi) :
    r.A < K1.p ∧
    0 < r.S * T7000 + l * h * (r.D + r.w) ∧
    r.S * T7000 + l * h * (r.D + r.w) < K1.p ∧
    0 < ((r.A + 1 : ℤ) * ((r.S : ℤ) * T7000 * triCount r.D r.w r.t r.u -
          ((b7000 + h : ℕ) : ℤ) * triDegreeSum r.D r.w r.t r.u +
          triIndexSum r.D r.w r.t r.u - (Fintype.card I : ℤ) * triRank r.S r.D r.w r.t r.u -
          (rowGap l h r.ek : ℤ) * triCount r.D r.w r.t r.u) +
        (l : ℤ) * (h : ℤ) * ((r.A + 1 : ℤ) * pluckerU r.D r.w r.t r.u (r.D + r.w) r.g -
          pluckerG r.D r.w r.t r.u (r.D + r.w) r.g)) := by
  unfold rowCheck at hok
  simp only [Bool.and_eq_true, Nat.ble_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨hD, hfuel⟩, hA⟩, hWlo⟩, _hglo⟩, _hghi⟩, hWhi⟩, hSloN⟩, hShiN⟩
  have hstats := triStatsFast_eq r.D r.w r.t r.u
  have hrank := triRankFastB_eq r.S r.D r.w r.t r.u
  have hug := pluckerUGFast_eq r.D r.w r.t r.u (r.D + r.w) r.g (by omega) hfuel
  rw [hstats, hrank, hug] at hSloN hShiN
  have hSlo : 0 < ((r.A + 1 : ℤ) * ((r.S : ℤ) * T7000 * triCount r.D r.w r.t r.u -
        ((b7000 + lo : ℕ) : ℤ) * triDegreeSum r.D r.w r.t r.u +
        triIndexSum r.D r.w r.t r.u - (n7000 : ℤ) * triRank r.S r.D r.w r.t r.u -
        (rowGap l lo r.ek : ℤ) * triCount r.D r.w r.t r.u) +
      (l : ℤ) * (lo : ℤ) * ((r.A + 1 : ℤ) * pluckerU r.D r.w r.t r.u (r.D + r.w) r.g -
        pluckerG r.D r.w r.t r.u (r.D + r.w) r.g)) := by
    have hZ : (((r.A + 1) * ((b7000 + lo) * triDegreeSum r.D r.w r.t r.u + n7000 * triRank r.S r.D r.w r.t r.u +
        rowGap l lo r.ek * triCount r.D r.w r.t r.u) +
        l * lo * pluckerG r.D r.w r.t r.u (r.D + r.w) r.g + 1 : ℕ) : ℤ) ≤
      (((r.A + 1) * (r.S * T7000 * triCount r.D r.w r.t r.u + triIndexSum r.D r.w r.t r.u) +
        l * lo * ((r.A + 1) * pluckerU r.D r.w r.t r.u (r.D + r.w) r.g) : ℕ) : ℤ) := by exact_mod_cast hSloN
    push_cast at hZ ⊢; linarith
  have hShi : 0 < ((r.A + 1 : ℤ) * ((r.S : ℤ) * T7000 * triCount r.D r.w r.t r.u -
        ((b7000 + hi : ℕ) : ℤ) * triDegreeSum r.D r.w r.t r.u +
        triIndexSum r.D r.w r.t r.u - (n7000 : ℤ) * triRank r.S r.D r.w r.t r.u -
        (rowGap l hi r.ek : ℤ) * triCount r.D r.w r.t r.u) +
      (l : ℤ) * (hi : ℤ) * ((r.A + 1 : ℤ) * pluckerU r.D r.w r.t r.u (r.D + r.w) r.g -
        pluckerG r.D r.w r.t r.u (r.D + r.w) r.g)) := by
    have hZ : (((r.A + 1) * ((b7000 + hi) * triDegreeSum r.D r.w r.t r.u + n7000 * triRank r.S r.D r.w r.t r.u +
        rowGap l hi r.ek * triCount r.D r.w r.t r.u) +
        l * hi * pluckerG r.D r.w r.t r.u (r.D + r.w) r.g + 1 : ℕ) : ℤ) ≤
      (((r.A + 1) * (r.S * T7000 * triCount r.D r.w r.t r.u + triIndexSum r.D r.w r.t r.u) +
        l * hi * ((r.A + 1) * pluckerU r.D r.w r.t r.u (r.D + r.w) r.g) : ℕ) : ℤ) := by exact_mod_cast hShiN
    push_cast at hZ ⊢; linarith
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  have hp : K1.p = p7000 := rfl
  refine ⟨by omega, ?_, ?_, ?_⟩
  · have hmul : l * lo * (r.D + r.w) ≤ l * h * (r.D + r.w) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlo)
    omega
  · have hmul : l * h * (r.D + r.w) ≤ l * hi * (r.D + r.w) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hhi)
    omega
  · rw [hcard]
    -- `rowGap l h r.ek` is affine in `h` for `1 ≤ l` and `b7000 + h ≤ T7000 + 2 + l * h`!
    have hgap_lin : ((hi : ℤ) - (lo : ℤ)) * (rowGap l h r.ek : ℤ) ≤
        ((hi : ℤ) - (h : ℤ)) * (rowGap l lo r.ek : ℤ) + ((h : ℤ) - (lo : ℤ)) * (rowGap l hi r.ek : ℤ) := by
      unfold rowGap
      by_cases hek : r.ek = 0
      · simp [hek]
      · simp only [hek, ↓reduceIte]
        by_cases hl0 : l = 0
        · subst hl0; simp only [zero_mul, add_zero]
          have h1 : b7000 + lo ≤ b7000 + h := by omega
          have h2 : b7000 + h ≤ b7000 + hi := by omega
          have : (T7000 + 2 - (b7000 + h) : ℕ) ≤ T7000 + 2 - (b7000 + lo) := by omega
          push_cast
          by_cases hhh : b7000 + hi ≤ T7000 + 2
          · rw [Nat.cast_sub (by omega : b7000 + h ≤ T7000 + 2),
                Nat.cast_sub (by omega : b7000 + lo ≤ T7000 + 2),
                Nat.cast_sub (by omega : b7000 + hi ≤ T7000 + 2)]
            have hid : ((hi : ℤ) - (lo : ℤ)) * (((T7000 + 2 : ℕ) : ℤ) - ((b7000 + h : ℕ) : ℤ)) =
                ((hi : ℤ) - (h : ℤ)) * (((T7000 + 2 : ℕ) : ℤ) - ((b7000 + lo : ℕ) : ℤ)) +
                ((h : ℤ) - (lo : ℤ)) * (((T7000 + 2 : ℕ) : ℤ) - ((b7000 + hi : ℕ) : ℤ)) := by
              push_cast; ring
            have hgoal : ((hi : ℤ) - (lo : ℤ)) * ((r.ek : ℤ) * (((T7000 + 2 : ℕ) : ℤ) - ((b7000 + h : ℕ) : ℤ)) + 1) ≤
                ((hi : ℤ) - (h : ℤ)) * ((r.ek : ℤ) * (((T7000 + 2 : ℕ) : ℤ) - ((b7000 + lo : ℕ) : ℤ)) + 1) +
                ((h : ℤ) - (lo : ℤ)) * ((r.ek : ℤ) * (((T7000 + 2 : ℕ) : ℤ) - ((b7000 + hi : ℕ) : ℤ)) + 1) := by
              rw [show ((hi : ℤ) - (h : ℤ)) * ((r.ek : ℤ) * (((T7000 + 2 : ℕ) : ℤ) - ((b7000 + lo : ℕ) : ℤ)) + 1) +
                    ((h : ℤ) - (lo : ℤ)) * ((r.ek : ℤ) * (((T7000 + 2 : ℕ) : ℤ) - ((b7000 + hi : ℕ) : ℤ)) + 1) =
                    (r.ek : ℤ) * (((hi : ℤ) - (h : ℤ)) * (((T7000 + 2 : ℕ) : ℤ) - ((b7000 + lo : ℕ) : ℤ)) +
                    ((h : ℤ) - (lo : ℤ)) * (((T7000 + 2 : ℕ) : ℤ) - ((b7000 + hi : ℕ) : ℤ))) +
                    ((hi : ℤ) - (lo : ℤ)) by ring, ← hid]
              ring_nf; linarith
            linarith
          · have hsub1 : ((T7000 + 2 - (b7000 + h) : ℕ) : ℤ) ≤ ((T7000 + 2 - (b7000 + lo) : ℕ) : ℤ) :=
              Int.ofNat_le.mpr this
            have hsub2 : (T7000 + 2 - (b7000 + hi) : ℕ) = 0 := by omega
            have hge : (lo : ℤ) ≤ h := by omega
            have hle : (h : ℤ) ≤ hi := by omega
            have hnn : (0 : ℤ) ≤ ((T7000 + 2 - (b7000 + h) : ℕ) : ℤ) := by positivity
            have hgoal : ((hi : ℤ) - (lo : ℤ)) * ((T7000 + 2 - (b7000 + h) : ℕ) : ℤ) ≤
                ((hi : ℤ) - (h : ℤ)) * ((T7000 + 2 - (b7000 + lo) : ℕ) : ℤ) +
                ((h : ℤ) - (lo : ℤ)) * ((T7000 + 2 - (b7000 + hi) : ℕ) : ℤ) := by
              rw [hsub2, Nat.cast_zero, mul_zero, add_zero]
              by_cases hh_lo : b7000 + lo ≤ T7000 + 2
              · have : ((hi : ℤ) - (lo : ℤ)) * ((T7000 + 2 - (b7000 + h) : ℕ) : ℤ) ≤
                    ((hi : ℤ) - (h : ℤ)) * ((T7000 + 2 - (b7000 + lo) : ℕ) : ℤ) := by
                  by_cases hh_h : b7000 + h ≤ T7000 + 2
                  · rw [Nat.cast_sub hh_h, Nat.cast_sub hh_lo]
                    have hbi : (b7000 + hi : ℤ) > (T7000 + 2 : ℕ) := by omega
                    push_cast; nlinarith
                  · have hz : T7000 + 2 - (b7000 + h) = 0 := by omega
                    rw [hz, Nat.cast_zero, mul_zero]; positivity
                exact this
              · have : T7000 + 2 - (b7000 + h) = 0 := by omega
                rw [this, Nat.cast_zero, mul_zero]
                positivity
            nlinarith
        · have hl1 : 1 ≤ l := by omega
          have hle_lo : b7000 + lo ≤ T7000 + 2 + l * lo := by
            unfold b7000 T7000; nlinarith
          have hle_h : b7000 + h ≤ T7000 + 2 + l * h := by
            unfold b7000 T7000; nlinarith
          have hle_hi : b7000 + hi ≤ T7000 + 2 + l * hi := by
            unfold b7000 T7000; nlinarith
          push_cast [Nat.cast_sub hle_lo, Nat.cast_sub hle_h, Nat.cast_sub hle_hi]
          ring_nf; linarith
    by_cases heq : lo = hi
    · have hh : h = lo := by omega
      rwa [hh]
    · have hspan : (0 : ℤ) < (hi : ℤ) - (lo : ℤ) := by omega
      have hcomb : ((hi : ℤ) - (lo : ℤ)) *
          ((r.A + 1 : ℤ) * ((r.S : ℤ) * T7000 * triCount r.D r.w r.t r.u -
            ((b7000 + h : ℕ) : ℤ) * triDegreeSum r.D r.w r.t r.u +
            triIndexSum r.D r.w r.t r.u - (n7000 : ℤ) * triRank r.S r.D r.w r.t r.u -
            (rowGap l h r.ek : ℤ) * triCount r.D r.w r.t r.u) +
          (l : ℤ) * (h : ℤ) * ((r.A + 1 : ℤ) * pluckerU r.D r.w r.t r.u (r.D + r.w) r.g -
            pluckerG r.D r.w r.t r.u (r.D + r.w) r.g)) ≥
          ((hi : ℤ) - (h : ℤ)) *
            ((r.A + 1 : ℤ) * ((r.S : ℤ) * T7000 * triCount r.D r.w r.t r.u -
              ((b7000 + lo : ℕ) : ℤ) * triDegreeSum r.D r.w r.t r.u +
              triIndexSum r.D r.w r.t r.u - (n7000 : ℤ) * triRank r.S r.D r.w r.t r.u -
              (rowGap l lo r.ek : ℤ) * triCount r.D r.w r.t r.u) +
            (l : ℤ) * (lo : ℤ) * ((r.A + 1 : ℤ) * pluckerU r.D r.w r.t r.u (r.D + r.w) r.g -
              pluckerG r.D r.w r.t r.u (r.D + r.w) r.g)) +
          ((h : ℤ) - (lo : ℤ)) *
            ((r.A + 1 : ℤ) * ((r.S : ℤ) * T7000 * triCount r.D r.w r.t r.u -
              ((b7000 + hi : ℕ) : ℤ) * triDegreeSum r.D r.w r.t r.u +
              triIndexSum r.D r.w r.t r.u - (n7000 : ℤ) * triRank r.S r.D r.w r.t r.u -
              (rowGap l hi r.ek : ℤ) * triCount r.D r.w r.t r.u) +
            (l : ℤ) * (hi : ℤ) * ((r.A + 1 : ℤ) * pluckerU r.D r.w r.t r.u (r.D + r.w) r.g -
              pluckerG r.D r.w r.t r.u (r.D + r.w) r.g)) := by
        have hcoef : (0 : ℤ) ≤ (r.A + 1 : ℤ) * (triCount r.D r.w r.t r.u : ℤ) := by positivity
        have hgl := mul_le_mul_of_nonneg_left hgap_lin hcoef
        push_cast at hgl ⊢
        linarith
      have h1 : (0 : ℤ) ≤ (hi : ℤ) - (h : ℤ) := by omega
      have h2 : (0 : ℤ) ≤ (h : ℤ) - (lo : ℤ) := by omega
      by_cases hhh : h = hi
      · have h2p : (0 : ℤ) < (h : ℤ) - (lo : ℤ) := by omega
        nlinarith
      · have h1p : (0 : ℤ) < (hi : ℤ) - (h : ℤ) := by omega
        nlinarith

private def skewMargin (r : BankRow) (M m h : ℕ) : ℤ :=
  (M + 1 : ℤ) * (r.A + 1 : ℤ) *
        ((r.S : ℤ) * T7000 * triCount r.D r.w r.t r.u - ((b7000 + h : ℕ) : ℤ) * triDegreeSum r.D r.w r.t r.u +
        triIndexSum r.D r.w r.t r.u - (n7000 : ℤ) * triRank r.S r.D r.w r.t r.u) +
      (r.A + 1 : ℤ) * (h : ℤ) * ((M + 1 : ℤ) * pluckerU r.D r.w r.t r.u (r.D + r.w) m - pluckerG r.D r.w r.t r.u (r.D + r.w) m) +
      (M + 1 : ℤ) * (h : ℤ) * ((r.A + 1 : ℤ) * pluckerU r.D r.w r.t r.u (r.D + r.w) r.g - pluckerG r.D r.w r.t r.u (r.D + r.w) r.g)

private lemma skewCheck_implies {lo hi M m h : ℕ} {r : BankRow}
    (hok : skewCheck lo hi M m r = true) (hlo : lo ≤ h) (hhi : h ≤ hi) :
    M < K1.p ∧
    0 < r.S * T7000 + 2 * h * (r.D + r.w) ∧
    r.S * T7000 + 2 * h * (r.D + r.w) < K1.p ∧ 0 < skewMargin r M m h := by
  unfold skewCheck at hok
  simp only [skewFromVals, Bool.and_eq_true, Nat.ble_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨hD, hf⟩, hg⟩, hA⟩, hWlo⟩, hWhi⟩, hSloN⟩, hShiN⟩
  have hstats := triStatsFast_eq r.D r.w r.t r.u
  have hrank := triRankFastB_eq r.S r.D r.w r.t r.u
  have hug := pluckerUGFast_eq r.D r.w r.t r.u (r.D + r.w) m (by omega) hf
  have hvg := pluckerUGFast_eq r.D r.w r.t r.u (r.D + r.w) r.g (by omega) hg
  rw [hstats, hrank, hug, hvg] at hSloN hShiN
  have endpoint (x : ℕ)
      (hx : (M + 1) * (r.A + 1) * ((b7000 + x) * triDegreeSum r.D r.w r.t r.u +
          n7000 * triRank r.S r.D r.w r.t r.u) +
        (r.A + 1) * x * pluckerG r.D r.w r.t r.u (r.D + r.w) m +
        (M + 1) * x * pluckerG r.D r.w r.t r.u (r.D + r.w) r.g + 1 ≤
        (M + 1) * (r.A + 1) * (r.S * T7000 * triCount r.D r.w r.t r.u +
          triIndexSum r.D r.w r.t r.u + x * (pluckerU r.D r.w r.t r.u (r.D + r.w) m +
          pluckerU r.D r.w r.t r.u (r.D + r.w) r.g))) :
      0 < skewMargin r M m x := by
    have hc := Int.ofNat_le.mpr hx
    unfold skewMargin
    push_cast at hc ⊢
    linarith only [hc]
  have hp : K1.p = p7000 := rfl
  refine ⟨by omega, ?_, ?_, ?_⟩
  · have hm : 2 * lo * (r.D + r.w) ≤ 2 * h * (r.D + r.w) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlo)
    omega
  · have hm : 2 * h * (r.D + r.w) ≤ 2 * hi * (r.D + r.w) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hhi)
    omega
  · have ha := endpoint lo hSloN
    have hb := endpoint hi hShiN
    by_cases htop : h = hi
    · rwa [htop]
    have heq : ((hi : ℤ) - lo) * skewMargin r M m h =
        ((hi : ℤ) - h) * skewMargin r M m lo + ((h : ℤ) - lo) * skewMargin r M m hi := by
      unfold skewMargin
      push_cast
      ring
    apply pos_of_mul_pos_right _ (by omega : (0 : ℤ) ≤ (hi : ℤ) - lo)
    rw [heq]
    exact add_pos_of_pos_of_nonneg (mul_pos (by omega) ha) (mul_nonneg (by omega) hb.le)

/-! ### 3. Top-Level Middle-Band Donor Instantiation (`middle_banks_7000`) -/

noncomputable section


def Tested {u del} (M : P1.ModelAt 35505 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178855 M Γ) (W : WindowCert) : Prop :=
  ∀ (m : ℕ) (r : BankRow), skewCheck W.lo W.hi 25000 m r = true →
    ∃ P : Source2, P ≠ 0 ∧
      P ∈ TriWeightedAmbient r.D r.w r.t r.u 25000 r.A (b7000 + M.overhead.toNat)
        (r.S * T7000 + 2 * M.overhead.toNat * (r.D + r.w)) ∧
      (∀ γ ∈ Γ, ∀ i ≤ m, ∀ j ≤ r.g,
        evalAt2 (sourceHasse2 1 j (sourceHasse2 0 i P)) (M.label γ) (F.scalar γ) = 0)

structure MiddleBanksData {u del} (M : P1.ModelAt 35505 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178855 M Γ) (W : WindowCert) where
  hlo : W.lo ≤ M.overhead.toNat
  hhi : M.overhead.toNat ≤ W.hi
  Dpole : PoleData M.overhead.toNat
  Crt : CRTLift Dpole
  hnode : ∀ j i, (Dpole.block j).eval (nodeL i) ≠ 0
  hres : ∀ γ ∈ Γ, MarkResidues Dpole (M.label γ) (F.scalar γ)
  /-- One-pole rows with a common starting polynomial. -/
  P1 : Fin 10 → Source2
  P1_ne : ∀ idx, P1 idx ≠ 0
  P1_post_ne : ∀ idx, postgraph2 (P1 idx) ≠ 0
  P1_amb : ∀ idx,
    let r := W.ones idx
    P1 idx ∈ TriWeightedAmbient r.D r.w r.t r.u r.A 0 (b7000 + M.overhead.toNat)
      (r.S * T7000 + M.overhead.toNat * (r.D + r.w))
  P1_phys : ∀ idx,
    let r := W.ones idx
    P1 idx ∈ physical2 (fun i => algebraMap K L (M.word i)) r.S
  P1_pole : ∀ idx,
    let r := W.ones idx
    P1 idx ∈ singleBlockPoleSliceSpace Crt 0 (r.D + r.w) r.g
  P1_zero : ∀ idx (γ : K), γ ∈ Γ → ∀ s ≤ (W.ones idx).g,
    evalAt2 (sourceHasse2 0 s (P1 idx)) (M.label γ) (F.scalar γ) = 0
  /-- Cheap 2-pole isolator `H0` (`g0 = 1`). -/
  H0 : Source2
  H0_ne : H0 ≠ 0
  H0_post_ne : postgraph2 H0 ≠ 0
  H0_amb :
    let r := W.h0
    H0 ∈ TriWeightedAmbient r.D r.w r.t r.u r.A r.A (b7000 + M.overhead.toNat)
      (r.S * T7000 + 2 * M.overhead.toNat * (r.D + r.w) - rowGap 2 M.overhead.toNat r.ek)
  H0_gap : rowGap 2 M.overhead.toNat W.h0.ek ≤ W.h0.S * T7000 + 2 * M.overhead.toNat * (W.h0.D + W.h0.w)
  H0_phys : H0 ∈ physical2 (fun i => algebraMap K L (M.word i)) W.h0.S
  H0_pole0 : H0 ∈ singleBlockPoleSliceSpace Crt 0 (W.h0.D + W.h0.w) W.h0.g
  H0_pole1 : H0 ∈ singleBlockPoleSliceSpace Crt 1 (W.h0.D + W.h0.w) W.h0.g
  H0_zero : ∀ γ ∈ Γ, ∀ r0 ≤ W.h0.g, ∀ r1 ≤ W.h0.g,
    evalAt2 (sourceHasse2 1 r1 (sourceHasse2 0 r0 H0)) (M.label γ) (F.scalar γ) = 0
  tests : Tested M F W

private lemma windowCheck_extract {W : WindowCert} (hW : windowCheck W = true) :
    0 < W.lo ∧ W.lo ≤ W.hi ∧ W.hi < p7000 ∧
    (∀ idx : Fin 10, rowCheck W.lo W.hi 1 (W.ones idx) = true) ∧
    rowCheck W.lo W.hi 2 W.h0 = true ∧
    rowCheck W.lo W.hi 2 W.h1 = true := by
  unfold windowCheck at hW
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hW
  rcases hW with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, r0⟩, r1⟩, r2⟩, r3⟩, r4⟩, r5⟩, r6⟩, r7⟩, r8⟩, r9⟩, rh0⟩, rh1⟩
  refine ⟨h1, h2, h3, ?_, rh0, rh1⟩
  intro idx; fin_cases idx
  · exact r0
  · exact r1
  · exact r2
  · exact r3
  · exact r4
  · exact r5
  · exact r6
  · exact r7
  · exact r8
  · exact r9


set_option maxSynthPendingDepth 16 in
private theorem exists_two_pole_donor_tight
    {h : ℕ} (hlo : 0 < h) (hhi : h < K1.p) (Dpole : PoleData h) (Crt : CRTLift Dpole)
    (word : I → L) (S T k W D w t u g A : ℕ)
    (hpos : 0 < ((A + 1 : ℤ) * ((W : ℤ) * triCount D w t u - 2 * (h : ℤ) * (D + w) * triCount D w t u -
        (k : ℤ) * triDegreeSum D w t u +
        triIndexSum D w t u - (Fintype.card I : ℤ) * triRank S D w t u) +
      2 * (h : ℤ) * ((A + 1 : ℤ) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g))) :
    ∃ P : Source2, P ≠ 0 ∧
      P ∈ TriWeightedAmbient D w t u A A k W ∧
      P ∈ Koala6971.Order2.physical2 word S ∧
      P ∈ singleBlockPoleSliceSpace Crt 0 (D + w) g ∧
      P ∈ singleBlockPoleSliceSpace Crt 1 (D + w) g := by
  let Amb := TriWeightedAmbient D w t u A A k W
  have ⟨hfin_Amb, hdim_Amb⟩ := Koala7000.Plucker.triWeightedAmbient_finite_and_finrank D w t u A A k W
  haveI : Module.Finite L Amb := hfin_Amb
  let U1 : Submodule L Source2 := Amb ⊓ Koala6971.Order2.physical2 word S
  have hcodim1 := Koala7000.TriNodeRank.triPhysical_codim_le (S := S) (triWeightedAmbient_le_rect D w t u A A k W) word
  haveI : Module.Finite L U1 := Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  have hU1_le : U1 ≤ TriRectAmbient D w t u A A :=
    inf_le_left.trans (triWeightedAmbient_le_rect D w t u A A k W)
  have hcodim2 := Koala7000.Plucker.singleBlockPole_codim_le hlo hhi Dpole Crt 0 (D + w) D w t u g A A hU1_le
  simp only [↓reduceIte] at hcodim2
  let U2 : Submodule L Source2 := U1 ⊓ singleBlockPoleSliceSpace Crt 0 (D + w) g
  haveI : Module.Finite L U2 := Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  have hU2_le : U2 ≤ TriRectAmbient D w t u A A := inf_le_left.trans hU1_le
  have hcodim3 := Koala7000.Plucker.singleBlockPole_codim_le hlo hhi Dpole Crt 1 (D + w) D w t u g A A hU2_le
  simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte] at hcodim3
  let U3 : Submodule L Source2 := U2 ⊓ singleBlockPoleSliceSpace Crt 1 (D + w) g
  have hU3_pos : 0 < Module.finrank L U3 := by
    set P0 := (A + 1) * pluckerU D w t u (D + w) g
    set G0 := pluckerG D w t u (D + w) g
    set M0 := (A + 1) * (D + w) * triCount D w t u
    have hbd : P0 - G0 ≤ M0 := by
      have h1 := Koala7000.Plucker.simple_pole_kernel_finrank_ge L 0 A (D + w) D w t u g 0 1 0 one_ne_zero
      have ⟨hfin_s, hdim_s⟩ := Koala7000.Plucker.singleSeedSlice_finite_and_finrank L 0 A (D + w) D w t u
      haveI := hfin_s
      exact h1.trans ((Submodule.finrank_le _).trans_eq hdim_s)
    have hsub_le : ((M0 - (P0 - G0) : ℕ) : ℤ) ≤
        ((A + 1 : ℤ) * (D + w) * triCount D w t u -
          ((A + 1 : ℤ) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g)) := by
      have hP0 : (P0 : ℤ) = (A + 1 : ℤ) * pluckerU D w t u (D + w) g := by simp [P0]
      have hM0 : (M0 : ℤ) = (A + 1 : ℤ) * (D + w) * triCount D w t u := by simp [M0]
      rw [← hP0, ← hM0]; omega
    have hmul_pos : (0 : ℤ) < (A + 1 : ℤ) *
        ((A + 1 : ℤ) * ((W : ℤ) * triCount D w t u - 2 * (h : ℤ) * (D + w) * triCount D w t u -
          (k : ℤ) * triDegreeSum D w t u +
          triIndexSum D w t u - (Fintype.card I : ℤ) * triRank S D w t u) +
        2 * (h : ℤ) * ((A + 1 : ℤ) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g)) :=
      mul_pos (by positivity) hpos
    have hc1 : (Module.finrank L Amb : ℤ) ≤
        (Fintype.card I : ℤ) * (((A + 1 : ℤ) * (A + 1 : ℤ)) * triRank S D w t u) + (Module.finrank L U1 : ℤ) := by
      exact_mod_cast hcodim1
    have hc2 : (Module.finrank L U1 : ℤ) ≤
        ((A + 1 : ℤ) * (h : ℤ)) * (((A + 1) * (D + w) * triCount D w t u -
          ((A + 1) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g) : ℕ) : ℤ) +
        (Module.finrank L U2 : ℤ) := by
      exact_mod_cast hcodim2
    have hc3 : (Module.finrank L U2 : ℤ) ≤
        ((A + 1 : ℤ) * (h : ℤ)) * (((A + 1) * (D + w) * triCount D w t u -
          ((A + 1) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g) : ℕ) : ℤ) +
        (Module.finrank L U3 : ℤ) := by
      exact_mod_cast hcodim3
    have h2 : 2 * ((A + 1 : ℤ) * (h : ℤ)) * (((A + 1) * (D + w) * triCount D w t u -
          ((A + 1) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g) : ℕ) : ℤ) ≤
        2 * ((A + 1 : ℤ) * (h : ℤ)) * ((A + 1 : ℤ) * (D + w) * triCount D w t u -
          ((A + 1 : ℤ) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g)) :=
      mul_le_mul_of_nonneg_left hsub_le (by positivity)
    have hdim_Amb' : ((A + 1 : ℤ) * (A + 1 : ℤ)) *
        ((W : ℤ) * triCount D w t u - (k : ℤ) * triDegreeSum D w t u + triIndexSum D w t u) ≤
        (Module.finrank L Amb : ℤ) := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hdim_Amb
    have hpos_U3 : (0 : ℤ) < (Module.finrank L U3 : ℤ) := by linarith
    exact_mod_cast hpos_U3
  have hnt : Nontrivial U3 := Module.nontrivial_of_finrank_pos hU3_pos
  obtain ⟨⟨P, hP⟩, hne⟩ := exists_ne (0 : U3)
  exact ⟨P, fun h0 => hne (Subtype.ext h0), hP.1.1.1, hP.1.1.2, hP.1.2, hP.2⟩

private lemma rowCheck_gap_le {lo hi l h : ℕ} {r : BankRow}
    (hok : rowCheck lo hi l r = true) (hlo : lo ≤ h) (hhi : h ≤ hi) :
    rowGap l h r.ek ≤ r.S * T7000 + l * h * (r.D + r.w) := by
  unfold rowCheck at hok
  simp only [Bool.and_eq_true, Nat.ble_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hglo⟩, hghi⟩, _⟩, _⟩, _⟩
  by_cases hek : r.ek = 0
  · simp [rowGap, hek]
  · by_cases hl0 : l = 0
    · subst hl0; simp only [zero_mul, add_zero] at hglo ⊢
      have : rowGap 0 h r.ek ≤ rowGap 0 lo r.ek := by
        unfold rowGap; simp only [hek, ↓reduceIte, zero_mul, add_zero]
        have hsub : T7000 + 2 - (b7000 + h) ≤ T7000 + 2 - (b7000 + lo) := by omega
        exact Nat.add_le_add_right (Nat.mul_le_mul_left r.ek hsub) 1
      omega
    · have hl1 : 1 ≤ l := by omega
      have hle_lo : b7000 + lo ≤ T7000 + 2 + l * lo := by unfold b7000 T7000; nlinarith
      have hle_h : b7000 + h ≤ T7000 + 2 + l * h := by unfold b7000 T7000; nlinarith
      have hle_hi : b7000 + hi ≤ T7000 + 2 + l * hi := by unfold b7000 T7000; nlinarith
      unfold rowGap at hglo hghi ⊢
      simp only [hek, ↓reduceIte] at hglo hghi ⊢
      have hgloZ : (r.ek : ℤ) * (((T7000 + 2 + l * lo : ℕ) : ℤ) - ((b7000 + lo : ℕ) : ℤ)) + 1 ≤
          (r.S : ℤ) * T7000 + (l : ℤ) * lo * (r.D + r.w) := by
        have := Int.ofNat_le.mpr hglo
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hle_lo] at this
        push_cast at this ⊢; linarith
      have hghiZ : (r.ek : ℤ) * (((T7000 + 2 + l * hi : ℕ) : ℤ) - ((b7000 + hi : ℕ) : ℤ)) + 1 ≤
          (r.S : ℤ) * T7000 + (l : ℤ) * hi * (r.D + r.w) := by
        have := Int.ofNat_le.mpr hghi
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hle_hi] at this
        push_cast at this ⊢; linarith
      by_cases heq : lo = hi
      · subst heq
        have hh : h = lo := by omega
        rw [hh]
        exact Nat.le_of_succ_le hglo
      · have hlin : ((hi : ℤ) - lo) * ((r.S : ℤ) * T7000 + (l : ℤ) * h * (r.D + r.w) -
            ((r.ek : ℤ) * (((T7000 + 2 + l * h : ℕ) : ℤ) - ((b7000 + h : ℕ) : ℤ)) + 1)) =
            ((hi : ℤ) - h) * ((r.S : ℤ) * T7000 + (l : ℤ) * lo * (r.D + r.w) -
              ((r.ek : ℤ) * (((T7000 + 2 + l * lo : ℕ) : ℤ) - ((b7000 + lo : ℕ) : ℤ)) + 1)) +
            ((h : ℤ) - lo) * ((r.S : ℤ) * T7000 + (l : ℤ) * hi * (r.D + r.w) -
              ((r.ek : ℤ) * (((T7000 + 2 + l * hi : ℕ) : ℤ) - ((b7000 + hi : ℕ) : ℤ)) + 1)) := by
          push_cast; ring
        have hpos : (0 : ℤ) ≤ ((hi : ℤ) - lo) * ((r.S : ℤ) * T7000 + (l : ℤ) * h * (r.D + r.w) -
            ((r.ek : ℤ) * (((T7000 + 2 + l * h : ℕ) : ℤ) - ((b7000 + h : ℕ) : ℤ)) + 1)) := by
          rw [hlin]
          exact add_nonneg (mul_nonneg (by omega) (by linarith)) (mul_nonneg (by omega) (by linarith))
        have hnn := nonneg_of_mul_nonneg_right hpos (by omega : (0 : ℤ) < (hi : ℤ) - lo)
        have hgoalZ : (r.ek : ℤ) * (((T7000 + 2 + l * h : ℕ) : ℤ) - ((b7000 + h : ℕ) : ℤ)) + 1 ≤
            (r.S : ℤ) * T7000 + (l : ℤ) * h * (r.D + r.w) := by linarith
        exact Int.ofNat_le.mp (by
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hle_h]
          push_cast at hgoalZ ⊢; linarith)

theorem middle_banks_of_checks (W : WindowCert)
    (win_ok : windowCheck W = true)
    {u del} (M : P1.ModelAt 35505 u del) {Γ : Finset K} (F : P1.FamilyAt 178855 M Γ)
    (hlo_int : 1 ≤ M.overhead) (hhi_int : M.overhead ≤ 4375)
    (hw_lo : W.lo ≤ M.overhead.toNat) (hw_hi : M.overhead.toNat ≤ W.hi) :
    Nonempty (MiddleBanksData M F W) := by
  classical
  set h := M.overhead.toNat
  have hh_lo : 1 ≤ h := by omega
  have hh_hi : h ≤ 4375 := by omega
  obtain ⟨hW_pos, _, hW_lt, hOnes_ok, hH0_ok, hH1_ok⟩ := windowCheck_extract win_ok
  have hh_pos : 0 < h := by omega
  have hh_lt : h < K1.p := by change h < p7000; omega
  obtain ⟨Dpole, ⟨Crt⟩, hnode, hres⟩ := Lower6960.Far7000PoleChart.of_family M F
  let wordL : I → L := fun i => algebraMap K L (M.word i)
  have hdeg_mark : ∀ γ ∈ Γ, (liftPoly (F.scalar γ)).natDegree ≤ b7000 + h := by
    intro γ hγ
    have hm := (F.mark γ hγ).scalar_degree
    rw [liftPoly, Polynomial.natDegree_map]
    rcases hm with h0 | hle
    · simp [h0]
    · have hk_val : (P1.k : ℤ) - 1 = (b7000 : ℤ) := by decide
      omega
  have hhits_mark : ∀ γ (hγ : γ ∈ Γ), ∀ j ∈ (F.mark γ hγ).bad.support,
      (liftPoly (F.scalar γ)).eval (nodeL j) = wordL j := by
    intro γ hγ j hj
    dsimp only [liftPoly, nodeL, wordL]
    rw [Polynomial.eval_map_apply, (F.mark γ hγ).scalar_hits j hj]
  -- Construct all 10 one-pole donors
  have hex1 : ∀ idx : Fin 10,
      let r := W.ones idx
      ∃ P : Source2, P ≠ 0 ∧ postgraph2 P ≠ 0 ∧
        P ∈ TriWeightedAmbient r.D r.w r.t r.u r.A 0 (b7000 + h) (r.S * T7000 + h * (r.D + r.w)) ∧
        P ∈ physical2 wordL r.S ∧
        P ∈ singleBlockPoleSliceSpace Crt 0 (r.D + r.w) r.g ∧
        (∀ γ ∈ Γ, ∀ s ≤ r.g, evalAt2 (sourceHasse2 0 s P) (M.label γ) (F.scalar γ) = 0) := by
    intro idx
    set r := W.ones idx
    obtain ⟨hA, hWpos, _, hsur⟩ := rowCheck_implies (hOnes_ok idx) hw_lo hw_hi
    simp only [Nat.cast_one, one_mul] at hsur hWpos
    have hcard : n7000 = Fintype.card I := ProximityPrize.Benchmark.IRSProfile.card_index.symm
    have hsur1 : 0 < (r.A + 1 : ℤ) * ((r.S : ℤ) * T7000 * triCount r.D r.w r.t r.u -
        ((b7000 + h : ℕ) : ℤ) * triDegreeSum r.D r.w r.t r.u +
        triIndexSum r.D r.w r.t r.u - (Fintype.card I : ℤ) * triRank r.S r.D r.w r.t r.u) +
        (h : ℤ) * ((r.A + 1 : ℤ) * pluckerU r.D r.w r.t r.u (r.D + r.w) r.g -
        pluckerG r.D r.w r.t r.u (r.D + r.w) r.g) := by
      have hgap_nn : (0 : ℤ) ≤ (r.A + 1 : ℤ) * ((rowGap 1 h r.ek : ℤ) * triCount r.D r.w r.t r.u) := by positivity
      linarith
    obtain ⟨P, hPne, hPamb, hPphys, hPpole⟩ :=
      exists_one_pole_donor hh_pos hh_lt Dpole Crt wordL r.S T7000 (b7000 + h) r.D r.w r.t r.u r.g r.A hsur1
    refine ⟨P, hPne, postgraph2_ne_zero hA hPne (triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ hPamb),
      hPamb, hPphys, hPpole, ?_⟩
    intro γ hγ s hs
    exact evalAt2_zero_of_one_pole Crt wordL (by unfold b7000; omega) hWpos (hnode 0) hPamb hPphys hPpole
      (M.label γ) (F.scalar γ) (hres γ hγ) (hdeg_mark γ hγ)
      (F.mark γ hγ).bad.support (F.mark γ hγ).bad.agreement (hhits_mark γ hγ) s hs
  choose P1 hP1 using hex1
  -- Construct 2-pole isolator `H0` (with tight weight `W_tight = S*T + 2*h*(D+w) - rowGap 2 h r.ek`)
  have hH0_gap : rowGap 2 h W.h0.ek ≤ W.h0.S * T7000 + 2 * h * (W.h0.D + W.h0.w) :=
    rowCheck_gap_le hH0_ok hw_lo hw_hi
  have hexH0 :
      let r := W.h0
      let Wt := r.S * T7000 + 2 * h * (r.D + r.w) - rowGap 2 h r.ek
      ∃ P : Source2, P ≠ 0 ∧ postgraph2 P ≠ 0 ∧
        P ∈ TriWeightedAmbient r.D r.w r.t r.u r.A r.A (b7000 + h) Wt ∧
        P ∈ physical2 wordL r.S ∧
        P ∈ singleBlockPoleSliceSpace Crt 0 (r.D + r.w) r.g ∧
        P ∈ singleBlockPoleSliceSpace Crt 1 (r.D + r.w) r.g ∧
        (∀ γ ∈ Γ, ∀ r0 ≤ r.g, ∀ r1 ≤ r.g,
          evalAt2 (sourceHasse2 1 r1 (sourceHasse2 0 r0 P)) (M.label γ) (F.scalar γ) = 0) := by
    set r := W.h0
    set Wt := r.S * T7000 + 2 * h * (r.D + r.w) - rowGap 2 h r.ek
    obtain ⟨hA, hWpos, _, hsur⟩ := rowCheck_implies hH0_ok hw_lo hw_hi
    have hsur_tight : 0 < ((r.A + 1 : ℤ) * ((Wt : ℤ) * triCount r.D r.w r.t r.u -
          2 * (h : ℤ) * (r.D + r.w) * triCount r.D r.w r.t r.u -
          ((b7000 + h : ℕ) : ℤ) * triDegreeSum r.D r.w r.t r.u +
          triIndexSum r.D r.w r.t r.u - (Fintype.card I : ℤ) * triRank r.S r.D r.w r.t r.u) +
        2 * (h : ℤ) * ((r.A + 1 : ℤ) * pluckerU r.D r.w r.t r.u (r.D + r.w) r.g -
          pluckerG r.D r.w r.t r.u (r.D + r.w) r.g)) := by
      have hWtZ : (Wt : ℤ) = (r.S : ℤ) * T7000 + 2 * (h : ℤ) * (r.D + r.w) - (rowGap 2 h r.ek : ℤ) := by
        dsimp only [Wt]; rw [Nat.cast_sub hH0_gap]; push_cast; ring
      rw [hWtZ]; convert hsur using 2; push_cast; ring
    obtain ⟨P, hPne, hPamb, hPphys, hPpole0, hPpole1⟩ :=
      exists_two_pole_donor_tight hh_pos hh_lt Dpole Crt wordL r.S T7000 (b7000 + h) Wt r.D r.w r.t r.u r.g r.A hsur_tight
    have hPamb_full : P ∈ TriWeightedAmbient r.D r.w r.t r.u r.A r.A (b7000 + h) (r.S * T7000 + 2 * h * (r.D + r.w)) := by
      intro e a u ha
      exact hPamb e a u (fun hel => ha ⟨hel.1, hel.2.1, lt_of_lt_of_le hel.2.2 (Nat.add_le_add_right (Nat.sub_le _ _) _)⟩)
    refine ⟨P, hPne, postgraph2_ne_zero hA hPne (triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ hPamb_full),
      hPamb, hPphys, hPpole0, hPpole1, ?_⟩
    intro γ hγ r0 hr0 r1 hr1
    exact evalAt2_zero_of_two_pole Crt wordL (by unfold b7000; omega) hWpos hnode hPamb_full hPphys hPpole0 hPpole1
      (M.label γ) (F.scalar γ) (hres γ hγ) (hdeg_mark γ hγ)
      (F.mark γ hγ).bad.support (F.mark γ hγ).bad.agreement (hhits_mark γ hγ) r0 r1 hr0 hr1
  obtain ⟨H0, hH0_ne, hH0_post, hH0_amb, hH0_phys, hH0_p0, hH0_p1, hH0_z⟩ := hexH0
  have ht : Tested M F W := by
    intro m r hr
    obtain ⟨hA, hWpos, _, hsur⟩ := skewCheck_implies hr hw_lo hw_hi
    have hcard : n7000 = Fintype.card I := ProximityPrize.Benchmark.IRSProfile.card_index.symm
    unfold skewMargin at hsur
    rw [hcard] at hsur
    obtain ⟨P, hPne, hPamb, hPphys, hPpole0, hPpole1⟩ :=
      exists_rectangular_donor hh_pos hh_lt Dpole Crt wordL r.S T7000 (b7000 + h) r.D r.w r.t r.u m r.g 25000 r.A hsur
    refine ⟨P, hPne, hPamb, ?_⟩
    intro γ hγ r0 hr0 r1 hr1
    exact evalAt2_zero_of_rectangular Crt wordL (by unfold b7000; omega) hWpos hnode hPamb hPphys hPpole0 hPpole1
      (M.label γ) (F.scalar γ) (hres γ hγ) (hdeg_mark γ hγ)
      (F.mark γ hγ).bad.support (F.mark γ hγ).bad.agreement (hhits_mark γ hγ) r0 r1 hr0 hr1
  exact ⟨⟨hw_lo, hw_hi, Dpole, Crt, hnode, hres,
    P1, fun i => (hP1 i).1, fun i => (hP1 i).2.1, fun i => (hP1 i).2.2.1,
    fun i => (hP1 i).2.2.2.1, fun i => (hP1 i).2.2.2.2.1, fun i => (hP1 i).2.2.2.2.2,
    H0, hH0_ne, hH0_post, hH0_amb, hH0_gap, hH0_phys, hH0_p0, hH0_p1, hH0_z,
    ht⟩⟩

end
end Koala7000.MiddleBanks
