import ProximityPrize.SubmissionLower.ScalarCore7060
import ProximityPrize.SubmissionLower.Steps7034

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Koala7060.ScalarCore
open CJ1 (total total_eq_sum)
open Finset Koala7034
open scoped BigOperators

private def low (x y : ℕ) : ℕ := if x ≤ y then x else y
private lemma low_eq (x y : ℕ) : low x y = min x y := by unfold low; split <;> omega

private def slope1 (s n : ℕ) : ℕ :=
  let m := low s n
  m*s - m*(m-1)/2

private def slope2 (s n : ℕ) : ℕ :=
  let m := low n ((s+1)/2)
  m*(s+1-m)

private lemma slope1_eq (s n : ℕ) : slope1 s n = ∑ i ∈ range n, (s-i) := by
  let m := min s n
  have hc : (∑ i ∈ range m, (s-i)) = ∑ i ∈ range n, (s-i) := by
    apply sum_subset (range_mono (min_le_right _ _))
    intro i hi hn
    rw [mem_range] at hi hn
    omega
  have h : (∑ i ∈ range m, (s-i)) + ∑ i ∈ range m, i = ∑ _i ∈ range m, s := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    unfold m at hi
    omega
  rw [sum_range_id, sum_const, card_range, smul_eq_mul] at h
  rw [← hc]
  simp only [slope1,low_eq]
  change m*s - m*(m-1)/2 = _
  omega

private lemma slope2_eq (s n : ℕ) : slope2 s n = ∑ i ∈ range n, (s-2*i) := by
  simp only [slope2,low_eq]
  change cutAt s n*(s+1-cutAt s n) = steps s n
  rw [← steps_cut]
  have hm : cutAt s n ≤ (s+1)/2 := min_le_right _ _
  have h := steps_eq _ _ hm
  rw [← Int.natCast_inj, Nat.cast_mul,Nat.cast_sub (by omega),h]
  push_cast
  rfl

private def wedge (q n s : ℕ) := slope2 s n - slope1 (s-(q+1)) n

private lemma wedge_eq (q n s : ℕ) (hn : n ≤ q+1) :
    wedge q n s = ∑ i ∈ range n, min (q+1-i) (s-2*i) := by
  unfold wedge
  rw [slope2_eq,slope1_eq]
  have h : (∑ i ∈ range n, min (q+1-i) (s-2*i)) + (∑ i ∈ range n, (s-(q+1)-i)) =
      ∑ i ∈ range n, (s-2*i) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    omega
  omega

private def rowSum (q u : ℕ) :=
  wedge q (q+1) (798-q-u) - wedge q (q+1) (243-q-u)

private lemma rowSum_eq (q u : ℕ) : rowSum q u = rows q u := by
  rw [rowSum,rows,total_eq_sum,wedge_eq _ _ _ le_rfl,wedge_eq _ _ _ le_rfl]
  have h : (∑ h ∈ range (q+1), rowLen q u h) +
      (∑ h ∈ range (q+1), min (q+1-h) (243-q-u-2*h)) =
      ∑ h ∈ range (q+1), min (q+1-h) (798-q-u-2*h) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    unfold rowLen rowLo rowHi
    omega
  omega

private def colSum (q u : ℕ) :=
  wedge q (low 116 (q+1)) 244 - wedge q (low 116 (q+1)) (243-u)

private lemma subcount (n a b : ℕ) (hb : b ≤ n) :
    b - a = ∑ i ∈ range n, if a ≤ i ∧ i < b then 1 else 0 := by
  have hf : (range n).filter (fun i => a ≤ i ∧ i < b) = Ico a b := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [← sum_filter, hf, sum_const, Nat.card_Ico, smul_eq_mul, mul_one]

private lemma colSum_eq (q u : ℕ) : colSum q u = colsCut q u := by
  let n := min 116 (q+1)
  let m := min q 243 + 1
  have hn : n ≤ q+1 := min_le_right _ _
  simp only [colSum,low_eq,colsCut,total_eq_sum]
  rw [wedge_eq _ _ _ hn,wedge_eq _ _ _ hn]
  have hv (i : ℕ) :
      (min (q+1-i) (244-2*i) - min (q+1-i) (243-u-2*i)) =
       ∑ b ∈ range m, if min (q+1-i) (243-u-2*i) ≤ b ∧ b < min (q+1-i) (244-2*i)
         then 1 else 0 := subcount _ _ _ (by unfold m; omega)
  have h : (∑ b ∈ range m, colLenCut q u b) =
      ∑ i ∈ range n, (min (q+1-i) (244-2*i) - min (q+1-i) (243-u-2*i)) := by
    simp_rw [hv]
    rw [sum_comm]
    refine sum_congr rfl fun b hb => ?_
    rw [mem_range] at hb
    unfold m at hb
    unfold colLenCut
    rw [subcount n _ _ (by unfold n colHiCut; omega)]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    unfold n at hi
    unfold colLo colHiCut cut
    split_ifs <;> omega
  rw [h]
  symm
  apply Finset.sum_tsub_distrib
  intro i hi
  omega

private def fastGrade (q : ℕ) := total (fun u => low (rowSum q u) (colSum q u)) (798 - q)

private lemma fastGrade_eq (q : ℕ) :
    fastGrade q = ∑ u ∈ range (798 - q), nominalCut q u := by
  simp only [fastGrade, total_eq_sum,low_eq,rowSum_eq,colSum_eq,nominalCut]

private lemma block_add {a b x y : ℕ} (hp : total fastGrade a = x)
    (ht : total (fun i => fastGrade (a+i)) b = y) : total fastGrade (a+b) = x+y := by
  rw [total_eq_sum] at hp ht ⊢
  rw [sum_range_add,hp,ht]

private lemma prefix_0 : total fastGrade 0 = 0 := rfl
private lemma prefix_12 : total fastGrade 12 = 199017 :=
  block_add (b := 12) (y := 199017) prefix_0 (by decide +kernel)
private lemma prefix_24 : total fastGrade 24 = 1398150 :=
  block_add (b := 12) (y := 1199133) prefix_12 (by decide +kernel)
private lemma prefix_36 : total fastGrade 36 = 4460535 :=
  block_add (b := 12) (y := 3062385) prefix_24 (by decide +kernel)
private lemma prefix_48 : total fastGrade 48 = 10187100 :=
  block_add (b := 12) (y := 5726565) prefix_36 (by decide +kernel)
private lemma prefix_60 : total fastGrade 60 = 19316565 :=
  block_add (b := 12) (y := 9129465) prefix_48 (by decide +kernel)
private lemma prefix_72 : total fastGrade 72 = 32525442 :=
  block_add (b := 12) (y := 13208877) prefix_60 (by decide +kernel)
private lemma prefix_84 : total fastGrade 84 = 50428035 :=
  block_add (b := 12) (y := 17902593) prefix_72 (by decide +kernel)
private lemma prefix_96 : total fastGrade 96 = 73576440 :=
  block_add (b := 12) (y := 23148405) prefix_84 (by decide +kernel)
private lemma prefix_108 : total fastGrade 108 = 102460545 :=
  block_add (b := 12) (y := 28884105) prefix_96 (by decide +kernel)
private lemma prefix_120 : total fastGrade 120 = 137499298 :=
  block_add (b := 12) (y := 35038753) prefix_108 (by decide +kernel)
private lemma prefix_132 : total fastGrade 132 = 178731608 :=
  block_add (b := 12) (y := 41232310) prefix_120 (by decide +kernel)
private lemma prefix_144 : total fastGrade 144 = 225512199 :=
  block_add (b := 12) (y := 46780591) prefix_132 (by decide +kernel)
private lemma prefix_156 : total fastGrade 156 = 276788978 :=
  block_add (b := 12) (y := 51276779) prefix_144 (by decide +kernel)
private lemma prefix_168 : total fastGrade 168 = 331536255 :=
  block_add (b := 12) (y := 54747277) prefix_156 (by decide +kernel)
private lemma prefix_180 : total fastGrade 180 = 388790564 :=
  block_add (b := 12) (y := 57254309) prefix_168 (by decide +kernel)
private lemma prefix_192 : total fastGrade 192 = 447650725 :=
  block_add (b := 12) (y := 58860161) prefix_180 (by decide +kernel)
private lemma prefix_204 : total fastGrade 204 = 507277794 :=
  block_add (b := 12) (y := 59627069) prefix_192 (by decide +kernel)
private lemma prefix_216 : total fastGrade 216 = 566895035 :=
  block_add (b := 12) (y := 59617241) prefix_204 (by decide +kernel)
private lemma prefix_228 : total fastGrade 228 = 625787920 :=
  block_add (b := 12) (y := 58892885) prefix_216 (by decide +kernel)
private lemma prefix_240 : total fastGrade 240 = 683304129 :=
  block_add (b := 12) (y := 57516209) prefix_228 (by decide +kernel)
private lemma prefix_252 : total fastGrade 252 = 738879212 :=
  block_add (b := 12) (y := 55575083) prefix_240 (by decide +kernel)
private lemma prefix_264 : total fastGrade 264 = 792302624 :=
  block_add (b := 12) (y := 53423412) prefix_252 (by decide +kernel)
private lemma prefix_276 : total fastGrade 276 = 843571220 :=
  block_add (b := 12) (y := 51268596) prefix_264 (by decide +kernel)
private lemma prefix_288 : total fastGrade 288 = 892685000 :=
  block_add (b := 12) (y := 49113780) prefix_276 (by decide +kernel)
private lemma prefix_300 : total fastGrade 300 = 939643964 :=
  block_add (b := 12) (y := 46958964) prefix_288 (by decide +kernel)
private lemma prefix_312 : total fastGrade 312 = 984448112 :=
  block_add (b := 12) (y := 44804148) prefix_300 (by decide +kernel)
private lemma prefix_324 : total fastGrade 324 = 1027098025 :=
  block_add (b := 12) (y := 42649913) prefix_312 (by decide +kernel)
private lemma prefix_336 : total fastGrade 336 = 1067599828 :=
  block_add (b := 12) (y := 40501803) prefix_324 (by decide +kernel)
private lemma prefix_348 : total fastGrade 348 = 1105968124 :=
  block_add (b := 12) (y := 38368296) prefix_336 (by decide +kernel)
private lemma prefix_360 : total fastGrade 360 = 1142225491 :=
  block_add (b := 12) (y := 36257367) prefix_348 (by decide +kernel)
private lemma prefix_372 : total fastGrade 372 = 1176401375 :=
  block_add (b := 12) (y := 34175884) prefix_360 (by decide +kernel)
private lemma prefix_384 : total fastGrade 384 = 1208531448 :=
  block_add (b := 12) (y := 32130073) prefix_372 (by decide +kernel)
private lemma prefix_396 : total fastGrade 396 = 1238656864 :=
  block_add (b := 12) (y := 30125416) prefix_384 (by decide +kernel)
private lemma prefix_408 : total fastGrade 408 = 1266823727 :=
  block_add (b := 12) (y := 28166863) prefix_396 (by decide +kernel)
private lemma prefix_420 : total fastGrade 420 = 1293082552 :=
  block_add (b := 12) (y := 26258825) prefix_408 (by decide +kernel)
private lemma prefix_432 : total fastGrade 432 = 1317487764 :=
  block_add (b := 12) (y := 24405212) prefix_420 (by decide +kernel)
private lemma prefix_444 : total fastGrade 444 = 1340097358 :=
  block_add (b := 12) (y := 22609594) prefix_432 (by decide +kernel)
private lemma prefix_456 : total fastGrade 456 = 1360972403 :=
  block_add (b := 12) (y := 20875045) prefix_444 (by decide +kernel)
private lemma prefix_468 : total fastGrade 468 = 1380176719 :=
  block_add (b := 12) (y := 19204316) prefix_456 (by decide +kernel)
private lemma prefix_480 : total fastGrade 480 = 1397776576 :=
  block_add (b := 12) (y := 17599857) prefix_468 (by decide +kernel)
private lemma prefix_492 : total fastGrade 492 = 1413840301 :=
  block_add (b := 12) (y := 16063725) prefix_480 (by decide +kernel)
private lemma prefix_504 : total fastGrade 504 = 1428437972 :=
  block_add (b := 12) (y := 14597671) prefix_492 (by decide +kernel)
private lemma prefix_516 : total fastGrade 516 = 1441641160 :=
  block_add (b := 12) (y := 13203188) prefix_504 (by decide +kernel)
private lemma prefix_528 : total fastGrade 528 = 1453522618 :=
  block_add (b := 12) (y := 11881458) prefix_516 (by decide +kernel)
private lemma prefix_540 : total fastGrade 540 = 1464156003 :=
  block_add (b := 12) (y := 10633385) prefix_528 (by decide +kernel)
private lemma prefix_552 : total fastGrade 552 = 1473615586 :=
  block_add (b := 12) (y := 9459583) prefix_540 (by decide +kernel)
private lemma prefix_564 : total fastGrade 564 = 1481975990 :=
  block_add (b := 12) (y := 8360404) prefix_552 (by decide +kernel)
private lemma prefix_576 : total fastGrade 576 = 1489311843 :=
  block_add (b := 12) (y := 7335853) prefix_564 (by decide +kernel)
private lemma prefix_588 : total fastGrade 588 = 1495697715 :=
  block_add (b := 12) (y := 6385872) prefix_576 (by decide +kernel)
private lemma prefix_600 : total fastGrade 600 = 1501207621 :=
  block_add (b := 12) (y := 5509906) prefix_588 (by decide +kernel)
private lemma prefix_612 : total fastGrade 612 = 1505914887 :=
  block_add (b := 12) (y := 4707266) prefix_600 (by decide +kernel)
private lemma prefix_624 : total fastGrade 624 = 1509891789 :=
  block_add (b := 12) (y := 3976902) prefix_612 (by decide +kernel)
private lemma prefix_636 : total fastGrade 636 = 1513209330 :=
  block_add (b := 12) (y := 3317541) prefix_624 (by decide +kernel)
private lemma prefix_648 : total fastGrade 648 = 1515936887 :=
  block_add (b := 12) (y := 2727557) prefix_636 (by decide +kernel)
private lemma prefix_660 : total fastGrade 660 = 1518141980 :=
  block_add (b := 12) (y := 2205093) prefix_648 (by decide +kernel)
private lemma prefix_672 : total fastGrade 672 = 1519889884 :=
  block_add (b := 12) (y := 1747904) prefix_660 (by decide +kernel)
private lemma prefix_684 : total fastGrade 684 = 1521243305 :=
  block_add (b := 12) (y := 1353421) prefix_672 (by decide +kernel)
private lemma prefix_696 : total fastGrade 696 = 1522262117 :=
  block_add (b := 12) (y := 1018812) prefix_684 (by decide +kernel)
private lemma prefix_708 : total fastGrade 708 = 1523002836 :=
  block_add (b := 12) (y := 740719) prefix_696 (by decide +kernel)
private lemma prefix_720 : total fastGrade 720 = 1523518340 :=
  block_add (b := 12) (y := 515504) prefix_708 (by decide +kernel)
private lemma prefix_732 : total fastGrade 732 = 1523857307 :=
  block_add (b := 12) (y := 338967) prefix_720 (by decide +kernel)
private lemma prefix_744 : total fastGrade 744 = 1524063700 :=
  block_add (b := 12) (y := 206393) prefix_732 (by decide +kernel)
private lemma prefix_756 : total fastGrade 756 = 1524176316 :=
  block_add (b := 12) (y := 112616) prefix_744 (by decide +kernel)
private lemma prefix_757 : total fastGrade 757 = 1524182542 :=
  block_add (b := 1) (y := 6226) prefix_756 (by decide +kernel)

theorem prefix_bound : CJ0.prefixRank source 757 ≤ 1524182542 := by
  change (∑ q ∈ range 757, ∑ u ∈ range (798 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 243)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 757, ∑ u ∈ range (798 - q), nominalCut q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ =>
        (block_rank_le_cut q u).trans (rank_le_nominal_cut q u)
    _ = total fastGrade 757 := by rw [total_eq_sum]; simp only [fastGrade_eq]
    _ = 1524182542 := prefix_757
end Koala7060.ScalarCore
