import ProximityPrize.SubmissionLower.Z6969Pack0795
import ProximityPrize.SubmissionLower.DdA3

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option linter.constructorNameAsVariable false

/-! Scalar interpolation at 70.60 bits (`T = 178855`, `95/299`).
The order-two box (555, 756, 243, 115) has prefix rank at most 1524182542
and surplus 100478940 for agreement 178855. -/

namespace Koala7060.ScalarCore
open CJ1 (total total_eq_sum)
open CJ0 (Jet blockRows blockCols blockMatrix ShapeOK mem_fullBox fullBox)
open Finset
open scoped BigOperators

def fullSource : CJ0.Source := ⟨555, 756, 243, 115, CJ0.fullBox 756 243 115⟩
def cut (q : ℕ) := 243
def source : CJ0.Source := {fullSource with
  E := fullSource.E.filter fun j => j.b + j.c ≤ cut j.q}

def rowLo (q u h : ℕ) := u + 2*q + h + 1 - 798
def rowHi (q u h : ℕ) := min (q + 1 - h) (u + 2*q + h + 1 - 243)
def rowLen (q u h : ℕ) := rowHi q u h - rowLo q u h
def colLo (u b : ℕ) := (244 - (u + b)) / 2
def colHiCut (q b : ℕ) := min (cut q + 1 - b) (min 116 (min (q - b + 1) ((243 - b) / 2 + 1)))
def colLenCut (q u b : ℕ) := colHiCut q b - colLo u b

abbrev Row (q u : ℕ) := (h : Fin (q + 1)) × Fin (rowLen q u h)
abbrev ColCut (q u : ℕ) := (b : Fin (min q 243 + 1)) × Fin (colLenCut q u b)

def rowAt (q u h i : ℕ) : CJ0.Jet :=
  let d := rowLo q u h + i
  ⟨q - (h + d), d, h⟩
def rowJet (q u : ℕ) (r : Row q u) : CJ0.Jet := rowAt q u r.1 r.2
def colAt (q u b i : ℕ) : CJ0.Jet :=
  let c := colLo u b + i
  ⟨c, b, q - (b + c)⟩
def colJetCut (q u : ℕ) (s : ColCut q u) : CJ0.Jet := colAt q u s.1 s.2

def packetCut (q u : ℕ) : Matrix (Row q u) (ColCut q u) (ZMod CJ0.p) :=
  fun r s => CJ0.blockEntry (rowJet q u r) (colJetCut q u s)

def rows (q u : ℕ) := total (rowLen q u) (q + 1)
def colsCut (q u : ℕ) := total (colLenCut q u) (min q 243 + 1)
def nominalCut (q u : ℕ) := min (rows q u) (colsCut q u)

private theorem row_bounds (q u c d h : ℕ)
    (hr : (⟨c, d, h⟩ : Jet) ∈ blockRows 555 q ((u : ℤ) - 243)) :
    h < q + 1 ∧ rowLo q u h ≤ d ∧ d < rowHi q u h ∧ q - (h + d) = c := by
  simp only [blockRows, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
    Finset.mem_singleton, Jet.v, Jet.b, Jet.c, Jet.a, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at hr
  unfold rowLo rowHi
  omega

private theorem col_bounds_cut (q u c b a : ℕ)
    (hs : (⟨c, b, a⟩ : Jet) ∈ blockCols source q ((u : ℤ) - 243)) :
    b < min q 243 + 1 ∧ colLo u b ≤ c ∧ c < colHiCut q b ∧ q - (b + c) = a := by
  obtain ⟨hE, hq, hpos⟩ := Finset.mem_filter.mp hs
  obtain ⟨hbase, hcut⟩ := Finset.mem_filter.mp hE
  change (⟨c, b, a⟩ : Jet) ∈ CJ0.fullBox 756 243 115 at hbase
  rw [CJ0.mem_fullBox (by decide) (by decide)] at hbase
  rw [hq] at hcut
  simp only [Jet.q, Jet.v, Jet.a, Jet.b, Jet.c, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at *
  unfold colLo colHiCut
  omega

private def rowIndex (q u : ℕ) :
    ↥(blockRows 555 q ((u : ℤ) - 243)) → Row q u
  | ⟨⟨c, d, h⟩, hr⟩ =>
    let H := row_bounds q u c d h hr
    ⟨⟨h, H.1⟩, ⟨d - rowLo q u h, by
      change d - rowLo q u h < rowHi q u h - rowLo q u h
      obtain ⟨_, hlo, hhi, _⟩ := H
      omega⟩⟩

private def colIndexCut (q u : ℕ) :
    ↥(blockCols source q ((u : ℤ) - 243)) → ColCut q u
  | ⟨⟨c, b, a⟩, hs⟩ =>
    let H := col_bounds_cut q u c b a hs
    ⟨⟨b, H.1⟩, ⟨c - colLo u b, by
      change c - colLo u b < colHiCut q b - colLo u b
      obtain ⟨_, hlo, hhi, _⟩ := H
      omega⟩⟩

private theorem rowJet_index (q u : ℕ) (r : blockRows 555 q ((u : ℤ) - 243)) :
    rowJet q u (rowIndex q u r) = r.val := by
  rcases r with ⟨⟨c, d, h⟩, hr⟩
  obtain ⟨_, hlo, _, hc⟩ := row_bounds q u c d h hr
  change (⟨q - (h + (rowLo q u h + (d - rowLo q u h))), rowLo q u h + (d - rowLo q u h), h⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, hc]

private theorem colJet_index_cut (q u : ℕ) (s : blockCols source q ((u : ℤ) - 243)) :
    colJetCut q u (colIndexCut q u s) = s.val := by
  rcases s with ⟨⟨c, b, a⟩, hs⟩
  obtain ⟨_, hlo, _, ha⟩ := col_bounds_cut q u c b a hs
  change (⟨colLo u b + (c - colLo u b), b, q - (b + (colLo u b + (c - colLo u b)))⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, ha]

theorem block_rank_le_cut (q u : ℕ) :
    (blockMatrix source q ((u : ℤ) - 243)).rank ≤ (packetCut q u).rank := by
  have he : blockMatrix source q ((u : ℤ) - 243) =
      (packetCut q u).submatrix (rowIndex q u) (colIndexCut q u) := by
    ext r s
    change CJ0.blockEntry r.val s.val =
      CJ0.blockEntry (rowJet q u (rowIndex q u r)) (colJetCut q u (colIndexCut q u s))
    exact congrArg₂ CJ0.blockEntry (rowJet_index q u r).symm (colJet_index_cut q u s).symm
  rw [he]
  exact Matrix.rank_submatrix_le _ _ _

theorem card_row (q u : ℕ) : Fintype.card (Row q u) = rows q u := by
  simp only [Row, Fintype.card_sigma, Fintype.card_fin, rows, total_eq_sum,
    Finset.sum_fin_eq_sum_range]
  exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]

theorem card_col_cut (q u : ℕ) : Fintype.card (ColCut q u) = colsCut q u := by
  simp only [ColCut, Fintype.card_sigma, Fintype.card_fin, colsCut, total_eq_sum,
    Finset.sum_fin_eq_sum_range]
  exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]

theorem rank_le_nominal_cut (q u : ℕ) : (packetCut q u).rank ≤ nominalCut q u :=
  le_min ((packetCut q u).rank_le_card_height.trans_eq (card_row q u))
    ((packetCut q u).rank_le_card_width.trans_eq (card_col_cut q u))

theorem full_shape : ShapeOK fullSource := by
  have hmem := mem_fullBox (B := 756) (J := 243) (C := 115) (by decide) (by decide)
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun j hj => (hmem j).mp hj, ?_⟩
  intro j hj _
  obtain ⟨hq, hv, hc⟩ := (hmem j).mp hj
  apply (hmem _).mpr
  refine ⟨?_, hv, hc⟩
  change j.a - 1 + j.b + j.c ≤ 756
  unfold Jet.q at hq
  omega

theorem native_shape : ShapeOK source := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro j hj
    exact full_shape.support j (Finset.mem_filter.mp hj).1
  · intro j hj hp
    obtain ⟨hm, hcut⟩ := Finset.mem_filter.mp hj
    apply Finset.mem_filter.mpr
    refine ⟨full_shape.lower j hm hp, ?_⟩
    change j.b + j.c ≤ cut ((j.a - 1) + j.b + j.c)
    change j.b + j.c ≤ cut (j.a + j.b + j.c) at hcut
    unfold cut at *
    omega

private def runLength (c b : ℕ) := 756 - (b + c) + 1
private def bRange (c : ℕ) := range (243 - 2*c + 1)
private theorem explicit_box : source.E = (range 116).sigma fun c =>
      (bRange c).sigma fun b => range (runLength c b) := by
  ext x
  obtain ⟨c, b, a⟩ := x
  change (⟨c, b, a⟩ : CJ0.Jet) ∈ ((CJ0.fullBox 756 243 115).filter
       fun j => j.b + j.c ≤ cut j.q) ↔ _
  rw [mem_filter, mem_fullBox (by decide) (by decide)]
  simp only [mem_sigma, mem_range, bRange, runLength, cut, Jet.q, Jet.v, Jet.a, Jet.b, Jet.c]
  omega

private def countRow (c : ℕ) := ∑ b ∈ bRange c, runLength c b
private def totalRow (c : ℕ) := ∑ b ∈ bRange c,
  (runLength c b * (runLength c b - 1) / 2 + runLength c b * (b + c))
private def indexRow (c : ℕ) := ∑ b ∈ bRange c, runLength c b * (b + 2*c)
private theorem box_count : source.E.card = ∑ c ∈ range 116, countRow c := by
  simp only [explicit_box, card_sigma, card_range, countRow, bRange, runLength]
private theorem box_total : (∑ j ∈ source.E, j.q) = ∑ c ∈ range 116, totalRow c := by
  simp only [explicit_box, sum_sigma, totalRow, bRange, runLength, Jet.q, Jet.a, Jet.b, Jet.c]
  apply sum_congr rfl; intro c _; apply sum_congr rfl; intro b _
  simp only [Nat.add_assoc, sum_add_distrib, sum_range_id, sum_const, card_range, smul_eq_mul, Nat.mul_add]
private theorem box_index : (∑ j ∈ source.E, j.v) = ∑ c ∈ range 116, indexRow c := by
  simp only [explicit_box, sum_sigma, indexRow, bRange, runLength, Jet.v, Jet.b, Jet.c,
    sum_const, card_range, smul_eq_mul]
private theorem row0 : countRow 0 = 155062 ∧ totalRow 0 = 67428180 ∧ indexRow 0 = 17629488 := by decide +kernel
private theorem row1 : countRow 1 = 153791 ∧ totalRow 1 = 66885291 ∧ indexRow 1 = 17658377 := by decide +kernel
private theorem row2 : countRow 2 = 152520 ∧ totalRow 2 = 66342160 ∧ indexRow 2 = 17684240 := by decide +kernel
private theorem row3 : countRow 3 = 151249 ∧ totalRow 3 = 65798789 ∧ indexRow 3 = 17707081 := by decide +kernel
private theorem row4 : countRow 4 = 149978 ∧ totalRow 4 = 65255180 ∧ indexRow 4 = 17726904 := by decide +kernel
private theorem row5 : countRow 5 = 148707 ∧ totalRow 5 = 64711335 ∧ indexRow 5 = 17743713 := by decide +kernel
private theorem row6 : countRow 6 = 147436 ∧ totalRow 6 = 64167256 ∧ indexRow 6 = 17757512 := by decide +kernel
private theorem row7 : countRow 7 = 146165 ∧ totalRow 7 = 63622945 ∧ indexRow 7 = 17768305 := by decide +kernel
private theorem row8 : countRow 8 = 144894 ∧ totalRow 8 = 63078404 ∧ indexRow 8 = 17776096 := by decide +kernel
private theorem row9 : countRow 9 = 143623 ∧ totalRow 9 = 62533635 ∧ indexRow 9 = 17780889 := by decide +kernel
private theorem row10 : countRow 10 = 142352 ∧ totalRow 10 = 61988640 ∧ indexRow 10 = 17782688 := by decide +kernel
private theorem row11 : countRow 11 = 141081 ∧ totalRow 11 = 61443421 ∧ indexRow 11 = 17781497 := by decide +kernel
private theorem row12 : countRow 12 = 139810 ∧ totalRow 12 = 60897980 ∧ indexRow 12 = 17777320 := by decide +kernel
private theorem row13 : countRow 13 = 138539 ∧ totalRow 13 = 60352319 ∧ indexRow 13 = 17770161 := by decide +kernel
private theorem row14 : countRow 14 = 137268 ∧ totalRow 14 = 59806440 ∧ indexRow 14 = 17760024 := by decide +kernel
private theorem row15 : countRow 15 = 135997 ∧ totalRow 15 = 59260345 ∧ indexRow 15 = 17746913 := by decide +kernel
private theorem row16 : countRow 16 = 134726 ∧ totalRow 16 = 58714036 ∧ indexRow 16 = 17730832 := by decide +kernel
private theorem row17 : countRow 17 = 133455 ∧ totalRow 17 = 58167515 ∧ indexRow 17 = 17711785 := by decide +kernel
private theorem row18 : countRow 18 = 132184 ∧ totalRow 18 = 57620784 ∧ indexRow 18 = 17689776 := by decide +kernel
private theorem row19 : countRow 19 = 130913 ∧ totalRow 19 = 57073845 ∧ indexRow 19 = 17664809 := by decide +kernel
private theorem row20 : countRow 20 = 129642 ∧ totalRow 20 = 56526700 ∧ indexRow 20 = 17636888 := by decide +kernel
private theorem row21 : countRow 21 = 128371 ∧ totalRow 21 = 55979351 ∧ indexRow 21 = 17606017 := by decide +kernel
private theorem row22 : countRow 22 = 127100 ∧ totalRow 22 = 55431800 ∧ indexRow 22 = 17572200 := by decide +kernel
private theorem row23 : countRow 23 = 125829 ∧ totalRow 23 = 54884049 ∧ indexRow 23 = 17535441 := by decide +kernel
private theorem row24 : countRow 24 = 124558 ∧ totalRow 24 = 54336100 ∧ indexRow 24 = 17495744 := by decide +kernel
private theorem row25 : countRow 25 = 123287 ∧ totalRow 25 = 53787955 ∧ indexRow 25 = 17453113 := by decide +kernel
private theorem row26 : countRow 26 = 122016 ∧ totalRow 26 = 53239616 ∧ indexRow 26 = 17407552 := by decide +kernel
private theorem row27 : countRow 27 = 120745 ∧ totalRow 27 = 52691085 ∧ indexRow 27 = 17359065 := by decide +kernel
private theorem row28 : countRow 28 = 119474 ∧ totalRow 28 = 52142364 ∧ indexRow 28 = 17307656 := by decide +kernel
private theorem row29 : countRow 29 = 118203 ∧ totalRow 29 = 51593455 ∧ indexRow 29 = 17253329 := by decide +kernel
private theorem row30 : countRow 30 = 116932 ∧ totalRow 30 = 51044360 ∧ indexRow 30 = 17196088 := by decide +kernel
private theorem row31 : countRow 31 = 115661 ∧ totalRow 31 = 50495081 ∧ indexRow 31 = 17135937 := by decide +kernel
private theorem row32 : countRow 32 = 114390 ∧ totalRow 32 = 49945620 ∧ indexRow 32 = 17072880 := by decide +kernel
private theorem row33 : countRow 33 = 113119 ∧ totalRow 33 = 49395979 ∧ indexRow 33 = 17006921 := by decide +kernel
private theorem row34 : countRow 34 = 111848 ∧ totalRow 34 = 48846160 ∧ indexRow 34 = 16938064 := by decide +kernel
private theorem row35 : countRow 35 = 110577 ∧ totalRow 35 = 48296165 ∧ indexRow 35 = 16866313 := by decide +kernel
private theorem row36 : countRow 36 = 109306 ∧ totalRow 36 = 47745996 ∧ indexRow 36 = 16791672 := by decide +kernel
private theorem row37 : countRow 37 = 108035 ∧ totalRow 37 = 47195655 ∧ indexRow 37 = 16714145 := by decide +kernel
private theorem row38 : countRow 38 = 106764 ∧ totalRow 38 = 46645144 ∧ indexRow 38 = 16633736 := by decide +kernel
private theorem row39 : countRow 39 = 105493 ∧ totalRow 39 = 46094465 ∧ indexRow 39 = 16550449 := by decide +kernel
private theorem row40 : countRow 40 = 104222 ∧ totalRow 40 = 45543620 ∧ indexRow 40 = 16464288 := by decide +kernel
private theorem row41 : countRow 41 = 102951 ∧ totalRow 41 = 44992611 ∧ indexRow 41 = 16375257 := by decide +kernel
private theorem row42 : countRow 42 = 101680 ∧ totalRow 42 = 44441440 ∧ indexRow 42 = 16283360 := by decide +kernel
private theorem row43 : countRow 43 = 100409 ∧ totalRow 43 = 43890109 ∧ indexRow 43 = 16188601 := by decide +kernel
private theorem row44 : countRow 44 = 99138 ∧ totalRow 44 = 43338620 ∧ indexRow 44 = 16090984 := by decide +kernel
private theorem row45 : countRow 45 = 97867 ∧ totalRow 45 = 42786975 ∧ indexRow 45 = 15990513 := by decide +kernel
private theorem row46 : countRow 46 = 96596 ∧ totalRow 46 = 42235176 ∧ indexRow 46 = 15887192 := by decide +kernel
private theorem row47 : countRow 47 = 95325 ∧ totalRow 47 = 41683225 ∧ indexRow 47 = 15781025 := by decide +kernel
private theorem row48 : countRow 48 = 94054 ∧ totalRow 48 = 41131124 ∧ indexRow 48 = 15672016 := by decide +kernel
private theorem row49 : countRow 49 = 92783 ∧ totalRow 49 = 40578875 ∧ indexRow 49 = 15560169 := by decide +kernel
private theorem row50 : countRow 50 = 91512 ∧ totalRow 50 = 40026480 ∧ indexRow 50 = 15445488 := by decide +kernel
private theorem row51 : countRow 51 = 90241 ∧ totalRow 51 = 39473941 ∧ indexRow 51 = 15327977 := by decide +kernel
private theorem row52 : countRow 52 = 88970 ∧ totalRow 52 = 38921260 ∧ indexRow 52 = 15207640 := by decide +kernel
private theorem row53 : countRow 53 = 87699 ∧ totalRow 53 = 38368439 ∧ indexRow 53 = 15084481 := by decide +kernel
private theorem row54 : countRow 54 = 86428 ∧ totalRow 54 = 37815480 ∧ indexRow 54 = 14958504 := by decide +kernel
private theorem row55 : countRow 55 = 85157 ∧ totalRow 55 = 37262385 ∧ indexRow 55 = 14829713 := by decide +kernel
private theorem row56 : countRow 56 = 83886 ∧ totalRow 56 = 36709156 ∧ indexRow 56 = 14698112 := by decide +kernel
private theorem row57 : countRow 57 = 82615 ∧ totalRow 57 = 36155795 ∧ indexRow 57 = 14563705 := by decide +kernel
private theorem row58 : countRow 58 = 81344 ∧ totalRow 58 = 35602304 ∧ indexRow 58 = 14426496 := by decide +kernel
private theorem row59 : countRow 59 = 80073 ∧ totalRow 59 = 35048685 ∧ indexRow 59 = 14286489 := by decide +kernel
private theorem row60 : countRow 60 = 78802 ∧ totalRow 60 = 34494940 ∧ indexRow 60 = 14143688 := by decide +kernel
private theorem row61 : countRow 61 = 77531 ∧ totalRow 61 = 33941071 ∧ indexRow 61 = 13998097 := by decide +kernel
private theorem row62 : countRow 62 = 76260 ∧ totalRow 62 = 33387080 ∧ indexRow 62 = 13849720 := by decide +kernel
private theorem row63 : countRow 63 = 74989 ∧ totalRow 63 = 32832969 ∧ indexRow 63 = 13698561 := by decide +kernel
private theorem row64 : countRow 64 = 73718 ∧ totalRow 64 = 32278740 ∧ indexRow 64 = 13544624 := by decide +kernel
private theorem row65 : countRow 65 = 72447 ∧ totalRow 65 = 31724395 ∧ indexRow 65 = 13387913 := by decide +kernel
private theorem row66 : countRow 66 = 71176 ∧ totalRow 66 = 31169936 ∧ indexRow 66 = 13228432 := by decide +kernel
private theorem row67 : countRow 67 = 69905 ∧ totalRow 67 = 30615365 ∧ indexRow 67 = 13066185 := by decide +kernel
private theorem row68 : countRow 68 = 68634 ∧ totalRow 68 = 30060684 ∧ indexRow 68 = 12901176 := by decide +kernel
private theorem row69 : countRow 69 = 67363 ∧ totalRow 69 = 29505895 ∧ indexRow 69 = 12733409 := by decide +kernel
private theorem row70 : countRow 70 = 66092 ∧ totalRow 70 = 28951000 ∧ indexRow 70 = 12562888 := by decide +kernel
private theorem row71 : countRow 71 = 64821 ∧ totalRow 71 = 28396001 ∧ indexRow 71 = 12389617 := by decide +kernel
private theorem row72 : countRow 72 = 63550 ∧ totalRow 72 = 27840900 ∧ indexRow 72 = 12213600 := by decide +kernel
private theorem row73 : countRow 73 = 62279 ∧ totalRow 73 = 27285699 ∧ indexRow 73 = 12034841 := by decide +kernel
private theorem row74 : countRow 74 = 61008 ∧ totalRow 74 = 26730400 ∧ indexRow 74 = 11853344 := by decide +kernel
private theorem row75 : countRow 75 = 59737 ∧ totalRow 75 = 26175005 ∧ indexRow 75 = 11669113 := by decide +kernel
private theorem row76 : countRow 76 = 58466 ∧ totalRow 76 = 25619516 ∧ indexRow 76 = 11482152 := by decide +kernel
private theorem row77 : countRow 77 = 57195 ∧ totalRow 77 = 25063935 ∧ indexRow 77 = 11292465 := by decide +kernel
private theorem row78 : countRow 78 = 55924 ∧ totalRow 78 = 24508264 ∧ indexRow 78 = 11100056 := by decide +kernel
private theorem row79 : countRow 79 = 54653 ∧ totalRow 79 = 23952505 ∧ indexRow 79 = 10904929 := by decide +kernel
private theorem row80 : countRow 80 = 53382 ∧ totalRow 80 = 23396660 ∧ indexRow 80 = 10707088 := by decide +kernel
private theorem row81 : countRow 81 = 52111 ∧ totalRow 81 = 22840731 ∧ indexRow 81 = 10506537 := by decide +kernel
private theorem row82 : countRow 82 = 50840 ∧ totalRow 82 = 22284720 ∧ indexRow 82 = 10303280 := by decide +kernel
private theorem row83 : countRow 83 = 49569 ∧ totalRow 83 = 21728629 ∧ indexRow 83 = 10097321 := by decide +kernel
private theorem row84 : countRow 84 = 48298 ∧ totalRow 84 = 21172460 ∧ indexRow 84 = 9888664 := by decide +kernel
private theorem row85 : countRow 85 = 47027 ∧ totalRow 85 = 20616215 ∧ indexRow 85 = 9677313 := by decide +kernel
private theorem row86 : countRow 86 = 45756 ∧ totalRow 86 = 20059896 ∧ indexRow 86 = 9463272 := by decide +kernel
private theorem row87 : countRow 87 = 44485 ∧ totalRow 87 = 19503505 ∧ indexRow 87 = 9246545 := by decide +kernel
private theorem row88 : countRow 88 = 43214 ∧ totalRow 88 = 18947044 ∧ indexRow 88 = 9027136 := by decide +kernel
private theorem row89 : countRow 89 = 41943 ∧ totalRow 89 = 18390515 ∧ indexRow 89 = 8805049 := by decide +kernel
private theorem row90 : countRow 90 = 40672 ∧ totalRow 90 = 17833920 ∧ indexRow 90 = 8580288 := by decide +kernel
private theorem row91 : countRow 91 = 39401 ∧ totalRow 91 = 17277261 ∧ indexRow 91 = 8352857 := by decide +kernel
private theorem row92 : countRow 92 = 38130 ∧ totalRow 92 = 16720540 ∧ indexRow 92 = 8122760 := by decide +kernel
private theorem row93 : countRow 93 = 36859 ∧ totalRow 93 = 16163759 ∧ indexRow 93 = 7890001 := by decide +kernel
private theorem row94 : countRow 94 = 35588 ∧ totalRow 94 = 15606920 ∧ indexRow 94 = 7654584 := by decide +kernel
private theorem row95 : countRow 95 = 34317 ∧ totalRow 95 = 15050025 ∧ indexRow 95 = 7416513 := by decide +kernel
private theorem row96 : countRow 96 = 33046 ∧ totalRow 96 = 14493076 ∧ indexRow 96 = 7175792 := by decide +kernel
private theorem row97 : countRow 97 = 31775 ∧ totalRow 97 = 13936075 ∧ indexRow 97 = 6932425 := by decide +kernel
private theorem row98 : countRow 98 = 30504 ∧ totalRow 98 = 13379024 ∧ indexRow 98 = 6686416 := by decide +kernel
private theorem row99 : countRow 99 = 29233 ∧ totalRow 99 = 12821925 ∧ indexRow 99 = 6437769 := by decide +kernel
private theorem row100 : countRow 100 = 27962 ∧ totalRow 100 = 12264780 ∧ indexRow 100 = 6186488 := by decide +kernel
private theorem row101 : countRow 101 = 26691 ∧ totalRow 101 = 11707591 ∧ indexRow 101 = 5932577 := by decide +kernel
private theorem row102 : countRow 102 = 25420 ∧ totalRow 102 = 11150360 ∧ indexRow 102 = 5676040 := by decide +kernel
private theorem row103 : countRow 103 = 24149 ∧ totalRow 103 = 10593089 ∧ indexRow 103 = 5416881 := by decide +kernel
private theorem row104 : countRow 104 = 22878 ∧ totalRow 104 = 10035780 ∧ indexRow 104 = 5155104 := by decide +kernel
private theorem row105 : countRow 105 = 21607 ∧ totalRow 105 = 9478435 ∧ indexRow 105 = 4890713 := by decide +kernel
private theorem row106 : countRow 106 = 20336 ∧ totalRow 106 = 8921056 ∧ indexRow 106 = 4623712 := by decide +kernel
private theorem row107 : countRow 107 = 19065 ∧ totalRow 107 = 8363645 ∧ indexRow 107 = 4354105 := by decide +kernel
private theorem row108 : countRow 108 = 17794 ∧ totalRow 108 = 7806204 ∧ indexRow 108 = 4081896 := by decide +kernel
private theorem row109 : countRow 109 = 16523 ∧ totalRow 109 = 7248735 ∧ indexRow 109 = 3807089 := by decide +kernel
private theorem row110 : countRow 110 = 15252 ∧ totalRow 110 = 6691240 ∧ indexRow 110 = 3529688 := by decide +kernel
private theorem row111 : countRow 111 = 13981 ∧ totalRow 111 = 6133721 ∧ indexRow 111 = 3249697 := by decide +kernel
private theorem row112 : countRow 112 = 12710 ∧ totalRow 112 = 5576180 ∧ indexRow 112 = 2967120 := by decide +kernel
private theorem row113 : countRow 113 = 11439 ∧ totalRow 113 = 5018619 ∧ indexRow 113 = 2681961 := by decide +kernel
private theorem row114 : countRow 114 = 10168 ∧ totalRow 114 = 4461040 ∧ indexRow 114 = 2394224 := by decide +kernel
private theorem row115 : countRow 115 = 8897 ∧ totalRow 115 = 3903445 ∧ indexRow 115 = 2103913 := by decide +kernel
private theorem sum_rows (f : ℕ → ℕ) : (∑ i ∈ range 116, f i) =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 + f 49 + f 50 + f 51 + f 52 + f 53 + f 54 + f 55 + f 56 + f 57 + f 58 + f 59 + f 60 + f 61 + f 62 + f 63 + f 64 + f 65 + f 66 + f 67 + f 68 + f 69 + f 70 + f 71 + f 72 + f 73 + f 74 + f 75 + f 76 + f 77 + f 78 + f 79 + f 80 + f 81 + f 82 + f 83 + f 84 + f 85 + f 86 + f 87 + f 88 + f 89 + f 90 + f 91 + f 92 + f 93 + f 94 + f 95 + f 96 + f 97 + f 98 + f 99 + f 100 + f 101 + f 102 + f 103 + f 104 + f 105 + f 106 + f 107 + f 108 + f 109 + f 110 + f 111 + f 112 + f 113 + f 114 + f 115 := by
  simp only [sum_range_succ, sum_range_zero, zero_add]
theorem moments : source.E.card = 9509622 ∧ (∑ j ∈ source.E, j.q) = 4153582420 ∧ (∑ j ∈ source.E, j.v) = 1499381258 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [box_count, sum_rows, row0.1, row1.1, row2.1, row3.1, row4.1, row5.1, row6.1, row7.1, row8.1, row9.1, row10.1, row11.1, row12.1, row13.1, row14.1, row15.1, row16.1, row17.1, row18.1, row19.1, row20.1, row21.1, row22.1, row23.1, row24.1, row25.1, row26.1, row27.1, row28.1, row29.1, row30.1, row31.1, row32.1, row33.1, row34.1, row35.1, row36.1, row37.1, row38.1, row39.1, row40.1, row41.1, row42.1, row43.1, row44.1, row45.1, row46.1, row47.1, row48.1, row49.1, row50.1, row51.1, row52.1, row53.1, row54.1, row55.1, row56.1, row57.1, row58.1, row59.1, row60.1, row61.1, row62.1, row63.1, row64.1, row65.1, row66.1, row67.1, row68.1, row69.1, row70.1, row71.1, row72.1, row73.1, row74.1, row75.1, row76.1, row77.1, row78.1, row79.1, row80.1, row81.1, row82.1, row83.1, row84.1, row85.1, row86.1, row87.1, row88.1, row89.1, row90.1, row91.1, row92.1, row93.1, row94.1, row95.1, row96.1, row97.1, row98.1, row99.1, row100.1, row101.1, row102.1, row103.1, row104.1, row105.1, row106.1, row107.1, row108.1, row109.1, row110.1, row111.1, row112.1, row113.1, row114.1, row115.1]
  · rw [box_total, sum_rows, row0.2.1, row1.2.1, row2.2.1, row3.2.1, row4.2.1, row5.2.1, row6.2.1, row7.2.1, row8.2.1, row9.2.1, row10.2.1, row11.2.1, row12.2.1, row13.2.1, row14.2.1, row15.2.1, row16.2.1, row17.2.1, row18.2.1, row19.2.1, row20.2.1, row21.2.1, row22.2.1, row23.2.1, row24.2.1, row25.2.1, row26.2.1, row27.2.1, row28.2.1, row29.2.1, row30.2.1, row31.2.1, row32.2.1, row33.2.1, row34.2.1, row35.2.1, row36.2.1, row37.2.1, row38.2.1, row39.2.1, row40.2.1, row41.2.1, row42.2.1, row43.2.1, row44.2.1, row45.2.1, row46.2.1, row47.2.1, row48.2.1, row49.2.1, row50.2.1, row51.2.1, row52.2.1, row53.2.1, row54.2.1, row55.2.1, row56.2.1, row57.2.1, row58.2.1, row59.2.1, row60.2.1, row61.2.1, row62.2.1, row63.2.1, row64.2.1, row65.2.1, row66.2.1, row67.2.1, row68.2.1, row69.2.1, row70.2.1, row71.2.1, row72.2.1, row73.2.1, row74.2.1, row75.2.1, row76.2.1, row77.2.1, row78.2.1, row79.2.1, row80.2.1, row81.2.1, row82.2.1, row83.2.1, row84.2.1, row85.2.1, row86.2.1, row87.2.1, row88.2.1, row89.2.1, row90.2.1, row91.2.1, row92.2.1, row93.2.1, row94.2.1, row95.2.1, row96.2.1, row97.2.1, row98.2.1, row99.2.1, row100.2.1, row101.2.1, row102.2.1, row103.2.1, row104.2.1, row105.2.1, row106.2.1, row107.2.1, row108.2.1, row109.2.1, row110.2.1, row111.2.1, row112.2.1, row113.2.1, row114.2.1, row115.2.1]
  · rw [box_index, sum_rows, row0.2.2, row1.2.2, row2.2.2, row3.2.2, row4.2.2, row5.2.2, row6.2.2, row7.2.2, row8.2.2, row9.2.2, row10.2.2, row11.2.2, row12.2.2, row13.2.2, row14.2.2, row15.2.2, row16.2.2, row17.2.2, row18.2.2, row19.2.2, row20.2.2, row21.2.2, row22.2.2, row23.2.2, row24.2.2, row25.2.2, row26.2.2, row27.2.2, row28.2.2, row29.2.2, row30.2.2, row31.2.2, row32.2.2, row33.2.2, row34.2.2, row35.2.2, row36.2.2, row37.2.2, row38.2.2, row39.2.2, row40.2.2, row41.2.2, row42.2.2, row43.2.2, row44.2.2, row45.2.2, row46.2.2, row47.2.2, row48.2.2, row49.2.2, row50.2.2, row51.2.2, row52.2.2, row53.2.2, row54.2.2, row55.2.2, row56.2.2, row57.2.2, row58.2.2, row59.2.2, row60.2.2, row61.2.2, row62.2.2, row63.2.2, row64.2.2, row65.2.2, row66.2.2, row67.2.2, row68.2.2, row69.2.2, row70.2.2, row71.2.2, row72.2.2, row73.2.2, row74.2.2, row75.2.2, row76.2.2, row77.2.2, row78.2.2, row79.2.2, row80.2.2, row81.2.2, row82.2.2, row83.2.2, row84.2.2, row85.2.2, row86.2.2, row87.2.2, row88.2.2, row89.2.2, row90.2.2, row91.2.2, row92.2.2, row93.2.2, row94.2.2, row95.2.2, row96.2.2, row97.2.2, row98.2.2, row99.2.2, row100.2.2, row101.2.2, row102.2.2, row103.2.2, row104.2.2, row105.2.2, row106.2.2, row107.2.2, row108.2.2, row109.2.2, row110.2.2, row111.2.2, row112.2.2, row113.2.2, row114.2.2, row115.2.2]
end Koala7060.ScalarCore
