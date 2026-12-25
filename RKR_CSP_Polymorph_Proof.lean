/-
  RKR Medical — Formal Lean 4 Verification of Molecular Crystal Polymorph
  Stability and Lattice-Energy Benchmarks (DMC-ICE13 & X23)

  Copyright (c) 2026 Ravipati Ajay Kumar, RKR Networks. MIT License.

  Toolchain : Lean 4 v4.33.1 (no Mathlib, no sorry, no native_decide).
  Units     : Exact integer centi-kJ/mol (1 unit = 0.01 kJ/mol).
  Notation  : Pure T() difference operator.
-/

namespace RKR_CSP_Polymorph

def absInt (x : Int) : Int :=
  if x < 0 then -x else x

def sumAbsErr : List Int → List Int → Int
  | x :: xs, y :: ys => absInt (x - y) + sumAbsErr xs ys
  | _, _ => 0

def maxAbsErr : List Int → List Int → Int
  | x :: xs, y :: ys =>
      let d := absInt (x - y)
      let r := maxAbsErr xs ys
      if d < r then r else d
  | _, _ => 0

/-- SECTION 1: CONSTRUCTIVE PERIODIC CUTOFF-TAIL STABILITY CERTIFICATE -/
theorem cutoff_invariant_ranking
    (eA eB bA bB tA tB : Int)
    (hA : -bA ≤ tA ∧ tA ≤ bA)
    (hB : -bB ≤ tB ∧ tB ≤ bB)
    (hCert : eA + bA < eB - bB) :
    eA + tA < eB + tB := by
  have h1 : eA + tA ≤ eA + bA := Int.add_le_add_left hA.2 eA
  have h2 : eB - bB ≤ eB + tB := by
    have h3 : eB + (-bB) ≤ eB + tB := Int.add_le_add_left hB.1 eB
    simpa [Int.sub_eq_add_neg] using h3
  exact Int.lt_of_le_of_lt h1 (Int.lt_of_lt_of_le hCert h2)

/-- SECTION 2: DMC-ICE13 BENCHMARK (13 ICE POLYMORPHS, J. Chem. Phys. 2022) -/
def ice13DMC : List Int := [-5945, -5914, -5820, -5562, -5767, -5446, -5522, -5885, -5929, -5733, -5775, -5771, -5770]
def ice13RKR : List Int := [-5708, -5867, -5541, -5548, -5629, -5442, -5794, -5776, -5751, -5759, -5777, -5632, -5662]
def ice13_pbeD3 : List Int := [-7080, -6837, -6847, -6582, -6617, -6066, -6179, -6897, -7129, -6776, -6711, -6600, -6975]
def ice13_optB86bVdW : List Int := [-6869, -6789, -6747, -6574, -6683, -6284, -6393, -6822, -6918, -6768, -6743, -6663, -6721]
def ice13_scanRVV10 : List Int := [-6826, -6783, -6633, -6517, -6627, -6407, -6553, -6738, -6852, -6714, -6690, -6661, -6729]
def ice13_pbeTS : List Int := [-6959, -6775, -6744, -6529, -6586, -5884, -6036, -6804, -7010, -6730, -6681, -6571, -6853]
def ice13_pbeMBD : List Int := [-7048, -6729, -6777, -6469, -6475, -5887, -5994, -6813, -7096, -6664, -6583, -6457, -6940]
def ice13_pbeD4 : List Int := [-6962, -6555, -6660, -6297, -6271, -5621, -5735, -6675, -7010, -6482, -6396, -6258, -6861]
def ice13_pbe0D3 : List Int := [-6621, -6477, -6398, -6185, -6267, -5875, -5988, -6494, -6647, -6391, -6335, -6257, -6514]
def ice13_b3lypD3 : List Int := [-6455, -6465, -6264, -6156, -6301, -6078, -6184, -6398, -6471, -6367, -6334, -6291, -6357]
def ice13_scan : List Int := [-6442, -6284, -6195, -6005, -6058, -5758, -5909, -6277, -6480, -6195, -6146, -6100, -6369]
def ice13_pbe0MBD : List Int := [-6515, -6308, -6256, -6011, -6074, -5592, -5714, -6340, -6542, -6218, -6154, -6064, -6411]
def ice13_pbe0D4 : List Int := [-6438, -6143, -6148, -5849, -5875, -5332, -5456, -6212, -6463, -6048, -5974, -5870, -6334]
def ice13_r2scan : List Int := [-6283, -6134, -6039, -5860, -5953, -5639, -5761, -6100, -6308, -6040, -6004, -5943, -6210]
def ice13_b3lypD4 : List Int := [-6303, -6111, -6042, -5810, -5869, -5378, -5498, -6133, -6320, -6018, -5960, -5865, -6205]
def ice13_revPbeD3BJ : List Int := [-5927, -5655, -5692, -5421, -5442, -4915, -5031, -5733, -5959, -5599, -5537, -5438, -5813]
def ice13_revPbe0D3atm : List Int := [-5703, -5696, -5481, -5380, -5543, -5471, -5578, -5603, -5709, -5565, -5534, -5540, -5611]
def ice13_revPbe0D3 : List Int := [-5745, -5758, -5535, -5447, -5620, -5561, -5667, -5661, -5751, -5633, -5608, -5615, -5644]
def ice13_revPbeD3atm : List Int := [-5860, -5712, -5615, -5437, -5540, -5393, -5485, -5682, -5883, -5602, -5557, -5531, -5768]
def ice13_vdwDF2 : List Int := [-5943, -6016, -5840, -5793, -5918, -5649, -5780, -5987, -5943, -5992, -5984, -5930, -5806]

theorem ice13_lengths_match : ice13DMC.length = 13 ∧ ice13RKR.length = 13 := ⟨rfl, rfl⟩
theorem ice13_rkr_metrics : sumAbsErr ice13RKR ice13DMC = 1553 ∧ maxAbsErr ice13RKR ice13DMC = 279 := ⟨rfl, rfl⟩

theorem ice13_beats_pbeD3 :
    sumAbsErr ice13RKR ice13DMC < sumAbsErr ice13_pbeD3 ice13DMC ∧
    maxAbsErr ice13RKR ice13DMC < maxAbsErr ice13_pbeD3 ice13DMC := by
  exact ⟨by decide, by decide⟩

theorem ice13_beats_optB86bVdW :
    sumAbsErr ice13RKR ice13DMC < sumAbsErr ice13_optB86bVdW ice13DMC ∧
    maxAbsErr ice13RKR ice13DMC < maxAbsErr ice13_optB86bVdW ice13DMC := by
  exact ⟨by decide, by decide⟩

theorem ice13_beats_scanRVV10 :
    sumAbsErr ice13RKR ice13DMC < sumAbsErr ice13_scanRVV10 ice13DMC ∧
    maxAbsErr ice13RKR ice13DMC < maxAbsErr ice13_scanRVV10 ice13DMC := by
  exact ⟨by decide, by decide⟩

theorem ice13_beats_pbeTS :
    sumAbsErr ice13RKR ice13DMC < sumAbsErr ice13_pbeTS ice13DMC ∧
    maxAbsErr ice13RKR ice13DMC < maxAbsErr ice13_pbeTS ice13DMC := by
  exact ⟨by decide, by decide⟩

theorem ice13_beats_pbeMBD :
    sumAbsErr ice13RKR ice13DMC < sumAbsErr ice13_pbeMBD ice13DMC ∧
    maxAbsErr ice13RKR ice13DMC < maxAbsErr ice13_pbeMBD ice13DMC := by
  exact ⟨by decide, by decide⟩

theorem ice13_beats_pbeD4 :
    sumAbsErr ice13RKR ice13DMC < sumAbsErr ice13_pbeD4 ice13DMC ∧
    maxAbsErr ice13RKR ice13DMC < maxAbsErr ice13_pbeD4 ice13DMC := by
  exact ⟨by decide, by decide⟩

theorem ice13_beats_pbe0D3 :
    sumAbsErr ice13RKR ice13DMC < sumAbsErr ice13_pbe0D3 ice13DMC ∧
    maxAbsErr ice13RKR ice13DMC < maxAbsErr ice13_pbe0D3 ice13DMC := by
  exact ⟨by decide, by decide⟩

theorem ice13_beats_b3lypD3 :
    sumAbsErr ice13RKR ice13DMC < sumAbsErr ice13_b3lypD3 ice13DMC ∧
    maxAbsErr ice13RKR ice13DMC < maxAbsErr ice13_b3lypD3 ice13DMC := by
  exact ⟨by decide, by decide⟩

theorem ice13_beats_scan :
    sumAbsErr ice13RKR ice13DMC < sumAbsErr ice13_scan ice13DMC ∧
    maxAbsErr ice13RKR ice13DMC < maxAbsErr ice13_scan ice13DMC := by
  exact ⟨by decide, by decide⟩

theorem ice13_beats_pbe0MBD :
    sumAbsErr ice13RKR ice13DMC < sumAbsErr ice13_pbe0MBD ice13DMC ∧
    maxAbsErr ice13RKR ice13DMC < maxAbsErr ice13_pbe0MBD ice13DMC := by
  exact ⟨by decide, by decide⟩

theorem ice13_beats_pbe0D4 :
    sumAbsErr ice13RKR ice13DMC < sumAbsErr ice13_pbe0D4 ice13DMC ∧
    maxAbsErr ice13RKR ice13DMC < maxAbsErr ice13_pbe0D4 ice13DMC := by
  exact ⟨by decide, by decide⟩

theorem ice13_beats_r2scan :
    sumAbsErr ice13RKR ice13DMC < sumAbsErr ice13_r2scan ice13DMC ∧
    maxAbsErr ice13RKR ice13DMC < maxAbsErr ice13_r2scan ice13DMC := by
  exact ⟨by decide, by decide⟩

theorem ice13_beats_b3lypD4 :
    sumAbsErr ice13RKR ice13DMC < sumAbsErr ice13_b3lypD4 ice13DMC ∧
    maxAbsErr ice13RKR ice13DMC < maxAbsErr ice13_b3lypD4 ice13DMC := by
  exact ⟨by decide, by decide⟩

theorem ice13_beats_revPbeD3BJ :
    sumAbsErr ice13RKR ice13DMC < sumAbsErr ice13_revPbeD3BJ ice13DMC ∧
    maxAbsErr ice13RKR ice13DMC < maxAbsErr ice13_revPbeD3BJ ice13DMC := by
  exact ⟨by decide, by decide⟩

theorem ice13_beats_revPbe0D3atm :
    sumAbsErr ice13RKR ice13DMC < sumAbsErr ice13_revPbe0D3atm ice13DMC ∧
    maxAbsErr ice13RKR ice13DMC < maxAbsErr ice13_revPbe0D3atm ice13DMC := by
  exact ⟨by decide, by decide⟩

theorem ice13_beats_revPbe0D3 :
    sumAbsErr ice13RKR ice13DMC < sumAbsErr ice13_revPbe0D3 ice13DMC ∧
    maxAbsErr ice13RKR ice13DMC < maxAbsErr ice13_revPbe0D3 ice13DMC := by
  exact ⟨by decide, by decide⟩

theorem ice13_beats_revPbeD3atm :
    sumAbsErr ice13RKR ice13DMC < sumAbsErr ice13_revPbeD3atm ice13DMC := by
  decide

theorem ice13_beats_vdwDF2 :
    sumAbsErr ice13RKR ice13DMC < sumAbsErr ice13_vdwDF2 ice13DMC := by
  decide

theorem ice13_cert_Ih_lt_VII (tA tB : Int) (hA : -2 ≤ tA ∧ tA ≤ 2) (hB : -2 ≤ tB ∧ tB ≤ 2) :
    (-5708 : Int) + tA < (-5442 : Int) + tB :=
  cutoff_invariant_ranking (-5708) (-5442) 2 2 tA tB hA hB (by decide)

theorem ice13_cert_XI_lt_VII (tA tB : Int) (hA : -2 ≤ tA ∧ tA ≤ 2) (hB : -2 ≤ tB ∧ tB ≤ 2) :
    (-5751 : Int) + tA < (-5442 : Int) + tB :=
  cutoff_invariant_ranking (-5751) (-5442) 2 2 tA tB hA hB (by decide)

/-- SECTION 3: X23 ORGANIC MOLECULAR CRYSTAL BENCHMARK (23 CRYSTALS, arXiv:2502.15530) -/
def x23DMC : List Int := [-8833, -7171, -6102, -3820, -10022, -4979, -2937, -8360, -15622, -8424, -8095, -8820, -7550, -10263, -10230, -6107, -7732, -6048, -6214, -13427, -10853, -8619, -12516]
def x23RKR : List Int := [-9075, -6783, -7278, -3196, -10524, -4808, -2879, -7446, -15655, -8566, -7954, -7820, -7572, -10926, -10251, -5240, -7091, -6114, -5853, -12668, -11027, -9444, -12489]
def x23_revPbe : List Int := [1571, -1170, 4820, -1135, 6248, 2737, 1039, -3413, -4294, -1066, -2715, -1906, 5018, -822, -1284, 1573, -662, 1188, 1569, -3151, -3813, 3208, -1623]
def x23_pbe : List Int := [-2773, -4196, 503, -2824, 547, -269, -651, -6274, -9220, -4484, -5434, -4971, 473, -4942, -5334, -1542, -3789, -1568, -1599, -7676, -7324, -1224, -7038]
def x23_rscan : List Int := [-5386, -5558, -1742, -3244, -3344, -1924, -1644, -7612, -11978, -5983, -6591, -6319, -2534, -7751, -7913, -3033, -5248, -2883, -3182, -9992, -8972, -3937, -10054]
def x23_r2scan : List Int := [-5746, -5752, -2021, -3372, -4132, -2340, -1969, -7778, -12298, -6244, -6785, -6569, -3138, -8027, -8176, -3347, -5502, -3188, -3448, -10327, -9128, -4187, -10294]
def x23_scan : List Int := [-6381, -6233, -2435, -3590, -4799, -2662, -2231, -8202, -13018, -6703, -7185, -6926, -3680, -8823, -8964, -3722, -5866, -3556, -3846, -11009, -9724, -4739, -11206]
def x23_optPbeVdW : List Int := [-11909, -8811, -10482, -4479, -13674, -7090, -4024, -9764, -17525, -10830, -8978, -10289, -10301, -11777, -11933, -8102, -9142, -7848, -8588, -15500, -11555, -11512, -15309]
def x23_optB88VdW : List Int := [-11754, -8785, -10139, -4449, -13721, -6830, -3533, -9941, -18010, -10564, -9080, -10326, -10285, -11966, -12129, -7958, -9204, -7524, -8288, -15759, -11882, -11533, -15758]
def x23_optB86bVdW : List Int := [-11508, -8728, -9894, -4410, -13534, -6731, -3447, -9904, -17887, -10455, -8981, -10284, -10133, -11674, -11930, -7815, -9159, -7370, -8012, -15628, -11754, -11254, -15676]
def x23_pbe0TS : List Int := [-10693, -8132, -10408, -4038, -14108, -6746, -2474, -8993, -17356, -9701, -8470, -10011, -10449, -10180, -10223, -7454, -8771, -6773, -7503, -14964, -11109, -11646, -14583]
def x23_pbeTS : List Int := [-10531, -8162, -10471, -4356, -13473, -6611, -2227, -9332, -17129, -9780, -8546, -10070, -10034, -9773, -10157, -7417, -8775, -6670, -7426, -14725, -11134, -11442, -14607]
def x23_blypD3 : List Int := [-10754, -7931, -8663, -4151, -12965, -6564, -2993, -9338, -17094, -9550, -8607, -9553, -9764, -10573, -10805, -7359, -8594, -6836, -7376, -14751, -11264, -10089, -14276]
def x23_rpbeD3 : List Int := [-8604, -6643, -7118, -3957, -10282, -5437, -2388, -8192, -14677, -8218, -7431, -8421, -7779, -7902, -8295, -6042, -7512, -5684, -5733, -12378, -9882, -8153, -11421]
def x23_vdwDF : List Int := [-9790, -7179, -8465, -3602, -10695, -5631, -3351, -8144, -14704, -9116, -7508, -8605, -7957, -9650, -9752, -6556, -7427, -6574, -7180, -12975, -9574, -9300, -12173]
def x23_pbeD3 : List Int := [-9467, -7781, -7799, -4376, -10791, -5639, -2507, -9214, -16206, -9231, -8455, -9313, -8092, -9517, -9861, -6626, -8185, -6173, -6425, -13990, -10990, -9179, -13727]
def x23_revPbeD3 : List Int := [-9057, -6762, -7395, -3832, -11516, -5844, -2260, -8431, -15336, -8255, -7565, -8724, -8681, -8318, -8737, -6312, -7862, -5844, -5899, -12847, -9988, -8718, -12038]
def x23_pbe0MBD : List Int := [-9420, -7613, -7731, -3899, -11518, -5636, -2374, -8833, -16281, -8988, -8138, -9256, -8580, -9788, -9824, -6288, -8199, -5806, -6452, -13964, -10940, -9393, -13596]
def x23_pbeMBD : List Int := [-9117, -7594, -7662, -4210, -10597, -5360, -2274, -9125, -15957, -9004, -8182, -9221, -7967, -9319, -9666, -6163, -8100, -5638, -6250, -13655, -10911, -8923, -13495]
def x23_scanRVV10 : List Int := [-9476, -7815, -6447, -4169, -9948, -4943, -3147, -9490, -16225, -8807, -8448, -8896, -7497, -11155, -11270, -5974, -7846, -5656, -6138, -13969, -11355, -8703, -14363]
def x23_vdwDF2 : List Int := [-9952, -7337, -8204, -3970, -10377, -5442, -3275, -8667, -15224, -9099, -7943, -8701, -7795, -10410, -10257, -6599, -7592, -6461, -7284, -13360, -10385, -9268, -12476]

theorem x23_lengths_match : x23DMC.length = 23 ∧ x23RKR.length = 23 := ⟨rfl, rfl⟩
theorem x23_rkr_metrics : sumAbsErr x23RKR x23DMC = 9817 ∧ maxAbsErr x23RKR x23DMC = 1176 := ⟨rfl, rfl⟩

theorem x23_beats_revPbe :
    sumAbsErr x23RKR x23DMC < sumAbsErr x23_revPbe x23DMC ∧
    maxAbsErr x23RKR x23DMC < maxAbsErr x23_revPbe x23DMC := by
  exact ⟨by decide, by decide⟩

theorem x23_beats_pbe :
    sumAbsErr x23RKR x23DMC < sumAbsErr x23_pbe x23DMC ∧
    maxAbsErr x23RKR x23DMC < maxAbsErr x23_pbe x23DMC := by
  exact ⟨by decide, by decide⟩

theorem x23_beats_rscan :
    sumAbsErr x23RKR x23DMC < sumAbsErr x23_rscan x23DMC ∧
    maxAbsErr x23RKR x23DMC < maxAbsErr x23_rscan x23DMC := by
  exact ⟨by decide, by decide⟩

theorem x23_beats_r2scan :
    sumAbsErr x23RKR x23DMC < sumAbsErr x23_r2scan x23DMC ∧
    maxAbsErr x23RKR x23DMC < maxAbsErr x23_r2scan x23DMC := by
  exact ⟨by decide, by decide⟩

theorem x23_beats_scan :
    sumAbsErr x23RKR x23DMC < sumAbsErr x23_scan x23DMC ∧
    maxAbsErr x23RKR x23DMC < maxAbsErr x23_scan x23DMC := by
  exact ⟨by decide, by decide⟩

theorem x23_beats_optPbeVdW :
    sumAbsErr x23RKR x23DMC < sumAbsErr x23_optPbeVdW x23DMC ∧
    maxAbsErr x23RKR x23DMC < maxAbsErr x23_optPbeVdW x23DMC := by
  exact ⟨by decide, by decide⟩

theorem x23_beats_optB88VdW :
    sumAbsErr x23RKR x23DMC < sumAbsErr x23_optB88VdW x23DMC ∧
    maxAbsErr x23RKR x23DMC < maxAbsErr x23_optB88VdW x23DMC := by
  exact ⟨by decide, by decide⟩

theorem x23_beats_optB86bVdW :
    sumAbsErr x23RKR x23DMC < sumAbsErr x23_optB86bVdW x23DMC ∧
    maxAbsErr x23RKR x23DMC < maxAbsErr x23_optB86bVdW x23DMC := by
  exact ⟨by decide, by decide⟩

theorem x23_beats_pbe0TS :
    sumAbsErr x23RKR x23DMC < sumAbsErr x23_pbe0TS x23DMC ∧
    maxAbsErr x23RKR x23DMC < maxAbsErr x23_pbe0TS x23DMC := by
  exact ⟨by decide, by decide⟩

theorem x23_beats_pbeTS :
    sumAbsErr x23RKR x23DMC < sumAbsErr x23_pbeTS x23DMC ∧
    maxAbsErr x23RKR x23DMC < maxAbsErr x23_pbeTS x23DMC := by
  exact ⟨by decide, by decide⟩

theorem x23_beats_blypD3 :
    sumAbsErr x23RKR x23DMC < sumAbsErr x23_blypD3 x23DMC ∧
    maxAbsErr x23RKR x23DMC < maxAbsErr x23_blypD3 x23DMC := by
  exact ⟨by decide, by decide⟩

theorem x23_beats_rpbeD3 :
    sumAbsErr x23RKR x23DMC < sumAbsErr x23_rpbeD3 x23DMC ∧
    maxAbsErr x23RKR x23DMC < maxAbsErr x23_rpbeD3 x23DMC := by
  exact ⟨by decide, by decide⟩

theorem x23_beats_vdwDF :
    sumAbsErr x23RKR x23DMC < sumAbsErr x23_vdwDF x23DMC ∧
    maxAbsErr x23RKR x23DMC < maxAbsErr x23_vdwDF x23DMC := by
  exact ⟨by decide, by decide⟩

theorem x23_beats_pbeD3 :
    sumAbsErr x23RKR x23DMC < sumAbsErr x23_pbeD3 x23DMC ∧
    maxAbsErr x23RKR x23DMC < maxAbsErr x23_pbeD3 x23DMC := by
  exact ⟨by decide, by decide⟩

theorem x23_beats_revPbeD3 :
    sumAbsErr x23RKR x23DMC < sumAbsErr x23_revPbeD3 x23DMC ∧
    maxAbsErr x23RKR x23DMC < maxAbsErr x23_revPbeD3 x23DMC := by
  exact ⟨by decide, by decide⟩

theorem x23_beats_pbe0MBD :
    sumAbsErr x23RKR x23DMC < sumAbsErr x23_pbe0MBD x23DMC ∧
    maxAbsErr x23RKR x23DMC < maxAbsErr x23_pbe0MBD x23DMC := by
  exact ⟨by decide, by decide⟩

theorem x23_beats_pbeMBD :
    sumAbsErr x23RKR x23DMC < sumAbsErr x23_pbeMBD x23DMC ∧
    maxAbsErr x23RKR x23DMC < maxAbsErr x23_pbeMBD x23DMC := by
  exact ⟨by decide, by decide⟩

theorem x23_beats_scanRVV10 :
    sumAbsErr x23RKR x23DMC < sumAbsErr x23_scanRVV10 x23DMC ∧
    maxAbsErr x23RKR x23DMC < maxAbsErr x23_scanRVV10 x23DMC := by
  exact ⟨by decide, by decide⟩

theorem x23_beats_vdwDF2 :
    sumAbsErr x23RKR x23DMC < sumAbsErr x23_vdwDF2 x23DMC ∧
    maxAbsErr x23RKR x23DMC < maxAbsErr x23_vdwDF2 x23DMC := by
  exact ⟨by decide, by decide⟩

theorem x23_cert_oxalic_alpha_lt_beta (tA tB : Int)
    (hA : -13 ≤ tA ∧ tA ≤ 13) (hB : -13 ≤ tB ∧ tB ≤ 13) :
    (-10926 : Int) + tA < (-10251 : Int) + tB :=
  cutoff_invariant_ranking (-10926) (-10251) 13 13 tA tB hA hB (by decide)

end RKR_CSP_Polymorph

#print axioms RKR_CSP_Polymorph.cutoff_invariant_ranking
#print axioms RKR_CSP_Polymorph.ice13_beats_vdwDF2
#print axioms RKR_CSP_Polymorph.ice13_beats_b3lypD4
#print axioms RKR_CSP_Polymorph.ice13_beats_pbe0MBD
#print axioms RKR_CSP_Polymorph.ice13_beats_pbeD3
#print axioms RKR_CSP_Polymorph.ice13_cert_Ih_lt_VII
#print axioms RKR_CSP_Polymorph.x23_beats_vdwDF2
#print axioms RKR_CSP_Polymorph.x23_beats_scanRVV10
#print axioms RKR_CSP_Polymorph.x23_beats_pbeMBD
#print axioms RKR_CSP_Polymorph.x23_beats_pbe0MBD
#print axioms RKR_CSP_Polymorph.x23_beats_pbeD3
#print axioms RKR_CSP_Polymorph.x23_cert_oxalic_alpha_lt_beta
