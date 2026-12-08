import ChallengeDeps
import Mathlib
import Submission.Defs.TraceSibling.Part01

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

def b6RunZ3MovesFast : List (ℤ × ℤ × ℤ) → List B6Z3Move → Option (List (ℤ × ℤ × ℤ))
  | V, [] => some V
  | V, mv :: rest =>
      match b6StepZ3Fast V mv with
      | some V' => b6RunZ3MovesFast V' rest
      | none => none


def b6RetractChunk0 : List B6Z3Move := [
  .contract 1, .contract 0, .contract 0, .contract 0, .contract 0, .contract 0,
  .contract 1, .contract 1, .contract 1, .contract 1, .contract 2, .contract 2,
  .contract 3, .contract 3, .contract 3, .contract 3, .contract 3, .contract 3,
  .contract 4, .contract 4, .contract 4, .contract 4, .contract 4, .contract 4,
  .contract 4, .contract 6, .contract 6, .contract 7, .contract 7, .contract 8,
  .contract 8, .contract 8, .contract 8, .contract 8, .contract 9, .contract 9,
  .contract 10, .contract 10, .contract 10, .contract 10, .contract 10, .contract 10,
  .contract 10, .contract 10, .contract 10, .contract 10, .contract 10, .contract 11,
  .contract 13, .contract 14, .contract 14, .contract 14, .contract 14, .contract 14,
  .contract 13, .contract 13, .contract 14, .contract 14, .contract 14, .contract 14,
  .contract 14, .contract 14, .contract 14, .contract 14, .contract 14
]


def b6RetractChunk1 : List B6Z3Move := [
  .contract 14, .contract 14, .contract 15, .contract 15, .contract 15, .contract 15,
  .contract 16, .contract 16, .contract 16, .contract 17, .contract 17, .contract 18,
  .contract 18, .contract 20, .contract 20, .contract 20, .contract 20, .contract 20,
  .contract 20, .contract 20, .contract 21, .contract 21, .contract 21, .contract 21,
  .contract 21, .expand 8 (-2423, -1387, 7221), .contract 8, .expand 13 (10675, 10876, -10442), .expand 11 (-16237, -18869, 14416), .expand 5 (6835, 3325, -7785),
  .expand 11 (215, 2454, 3852), .contract 11, .expand 17 (-8888, -7149, 6925), .contract 17, .expand 21 (-7194, -19101, 7353), .contract 8,
  .expand 14 (-12594, -18406, 12918), .contract 14, .contract 11, .contract 12, .expand 17 (12659, 7070, -15226), .expand 5 (1237, -4590, -3343),
  .contract 5, .expand 23 (8590, 5981, -8517), .contract 23, .expand 17 (6273, 11256, -1029), .expand 20 (-7066, -12963, 5245), .contract 20,
  .expand 22 (2608, -9121, -11440), .contract 22, .contract 23, .expand 4 (15351, 7473, -16075), .contract 4, .expand 7 (9804, 7010, -9151),
  .contract 7, .contract 17, .expand 0 (-9968, -14345, 8342), .expand 4 (10202, 8650, -13113), .contract 4, .contract 17,
  .expand 19 (-9200, -18267, 4794), .contract 19, .expand 3 (-2697, -291, 6685), .contract 3, .expand 2 (-11639, -11299, 15089)
]


def b6RetractChunk2 : List B6Z3Move := [
  .contract 2, .expand 10 (-1868, 424, 5144), .contract 10, .expand 17 (13196, 10234, -12692), .expand 12 (-11100, -13123, 11261), .contract 12,
  .expand 16 (-3678, -1865, 7747), .contract 16, .expand 15 (1201, 4439, -842), .contract 15, .expand 2 (-9099, -9955, 10556), .contract 2,
  .expand 11 (158, 2230, 3163), .contract 11, .expand 9 (-48, 631, 2760), .contract 9, .expand 13 (-13588, -16583, 19053), .expand 15 (1337, 2586, 780),
  .expand 21 (-3440, -12366, -1123), .contract 21, .expand 4 (5483, 5204, -5930), .contract 4, .expand 22 (-7623, -17846, 2504), .contract 22,
  .contract 1, .expand 3 (19847, 14653, -20674), .expand 23 (-6959, -17983, 532), .contract 23, .expand 2 (963, 2523, 917), .expand 13 (-9666, -10256, 10741),
  .contract 15, .contract 13, .contract 4, .contract 14, .expand 1 (-9089, -10174, 9809), .contract 1,
  .expand 18 (13721, 12191, -12161), .expand 22 (-5721, -12608, 1420), .contract 22, .expand 24 (8596, 5955, -8819), .contract 24, .contract 18,
  .contract 22, .expand 20 (-7733, -16455, 3392), .contract 20, .expand 19 (5862, 1224, -7701), .contract 17, .expand 18 (11699, 7944, -11484),
  .contract 18, .contract 17, .expand 6 (4201, -254, -5736), .contract 6, .expand 0 (-6315, -9966, 4302), .expand 20 (-7572, -14710, 3948),
  .contract 20, .expand 0 (1296, -4886, -4217), .contract 0, .expand 12 (-391, 1604, 3299), .contract 12, .contract 10,
  .expand 15 (-1266, 1075, 4258), .expand 13 (-7083, -6697, 9311), .contract 13, .expand 19 (-3288, -10108, -102), .expand 14 (2048, 3569, 430)
]


def b6RetractChunk3 : List B6Z3Move := [
  .contract 14, .expand 22 (195, -3455, -2920), .contract 22, .contract 6, .contract 20, .expand 6 (5906, 2104, -7032),
  .expand 6 (7550, 2620, -9040), .expand 16 (601, 2446, 2224), .contract 16, .expand 23 (4969, 559, -6589), .contract 15, .contract 13,
  .expand 21 (8745, 6125, -8840), .contract 21, .expand 15 (-2965, -827, 6144), .expand 19 (1384, -4358, -4050), .expand 21 (-1949, -8877, -1155), .contract 21,
  .expand 24 (7002, 3497, -7845), .contract 24, .expand 17 (-1168, 5572, 87708), .contract 6, .expand 19 (6227, 1372, -8397), .contract 19,
  .expand 0 (1593, -4594, -4604), .contract 0, .expand 7 (6311, 2228, -7275), .contract 7, .contract 16, .expand 4 (431, 7632, -61278),
  .expand 21 (-2277, -9962, -2538), .contract 21, .expand 19 (2566, -3068, -5378), .expand 21 (-234, -7122, -2870), .contract 21, .contract 23,
  .expand 3 (-870, 1173, 3905), .contract 5, .expand 19 (8812, 4551, -10120), .contract 19, .expand 22 (1388, -4581, -4429), .contract 22,
  .expand 2 (-6201, -6213, 7790), .contract 19, .contract 1, .contract 1, .expand 8 (8340, 5194, -8533), .expand 8 (7066, 3646, -7896),
  .contract 8, .contract 6, .expand 5 (9357, 6593, 8534), .contract 5, .expand 17 (9142, 4961, -9246), .expand 21 (2232, -2417, -1491),
  .contract 23, .contract 17, .expand 18 (5022, -4243, 7462), .expand 17 (7801, 1141, -9804), .expand 24 (8186, -3663, -7194), .contract 19,
  .expand 11 (-792, 1236, 3731), .contract 9, .expand 14 (-2227, 86, 5278), .expand 8 (5210, 3215, -2274), .contract 8
]


def b6RetractChunk4 : List B6Z3Move := [
  .expand 11 (-11808, -6917, 3442), .expand 1 (-6666, -3442, 7156), .contract 1, .expand 21 (7384, -5997, 6427), .contract 23, .expand 2 (-2661, 1048, 6267),
  .contract 2, .contract 0, .contract 16, .expand 8 (-1373, 813, 4522), .expand 7 (4919, 2757, 31961), .contract 7,
  .expand 16 (-2400, 978, 7500), .contract 16, .contract 8, .expand 23 (7054, 3496, -7855), .contract 23, .expand 21 (-883, -4497, 151),
  .contract 21, .expand 23 (8655, 1114, -2525), .expand 18 (7302, 79, -6704), .contract 18, .contract 19, .contract 18,
  .expand 12 (-2750, -6567, 11807), .contract 12, .expand 0 (3263, -390, -901), .contract 10, .expand 10 (-1641, 400, 3461), .expand 10 (-391, 1604, 3299),
  .expand 16 (-2241, 1100, 4522), .contract 23, .contract 10, .contract 0, .contract 14, .expand 12 (145, 1937, 5393),
  .contract 14, .expand 17 (4189, 1556, -10105), .expand 23 (7953, -2679, -19887), .contract 23, .contract 22, .expand 11 (-1112, 202, 4434),
  .contract 11, .contract 12, .contract 10, .contract 15, .expand 6 (4700, 4513, -36053), .expand 18 (1146, -2602, -1637),
  .contract 6, .expand 16 (3319, -302, 303), .contract 18, .expand 19 (7281, 6032, -13754), .contract 19, .expand 5 (6936, 4460, -16663),
  .contract 5, .expand 6 (4360, 4068, -4361), .expand 1 (-1730, 1419, 5932), .contract 7, .expand 15 (615, 3638, 1902), .contract 15,
  .expand 16 (4837, 1552, -9333), .contract 16, .expand 10 (-394, 1674, 3344), .contract 10, .expand 2 (-818, 965, 4611)
]


def b6RetractChunk5 : List B6Z3Move := [
  .contract 18, .expand 19 (6266, 4287, -1179), .expand 4 (-3673, -1367, 2803), .contract 4, .expand 6 (7374, 4988, -7327), .expand 20 (608, -524, 587),
  .contract 20, .expand 22 (11168, -1193, -19545), .expand 10 (1953, 2313, 7977), .expand 18 (2693, 2628, -826), .contract 10, .expand 11 (-1452, 530, 3526),
  .expand 11 (-1316, 873, 4535), .contract 11, .contract 20, .expand 6 (7156, 9219, -1246), .contract 6, .contract 5,
  .contract 8, .contract 11, .contract 22, .expand 0 (2014, -212, 667), .expand 1 (-1014, 602, 4256), .expand 1 (-946, 980, 2703),
  .contract 10, .expand 14 (-820, 1032, 3874), .contract 14, .expand 4 (-2578, 1053, 5475), .contract 4, .expand 7 (-3811, 1180, 1668),
  .expand 0 (4256, -3746, -7268), .contract 0, .expand 17 (-1925, 1278, 6579), .contract 17, .expand 3 (-1487, 946, 4817), .expand 17 (-1220, 1105, 4838),
  .contract 17, .contract 5, .contract 24, .expand 16 (-2318, 1458, 7034), .contract 16, .contract 17,
  .contract 17, .expand 14 (307, 651, 5753), .contract 14, .expand 1 (4008, 328, -1516), .contract 1, .expand 2 (3276, 498, -527),
  .contract 2, .expand 17 (1551, 5609, -4011), .contract 17, .expand 5 (-286, 1470, 2241), .contract 5, .expand 12 (-894, 1129, 4617),
  .contract 12, .contract 7, .expand 10 (2346, 3365, 2694), .contract 10, .expand 17 (2789, 195, 574), .contract 17,
  .contract 1, .contract 14
]


def b6RetractWp1 : List (ℤ × ℤ × ℤ) := [
  (-7060, -17712, 1404), (-17856, -17744, 20712), (-3628, -368, 8468), (25360, 21040, -32720),
  (-5292, -23232, 18232), (-8292, -15472, -268), (25312, 22640, -21488), (7988, 17600, -4232),
  (-2228, -9584, 23140), (-2280, 1872, 2176), (10332, 3760, 10812), (-2064, -3952, 6040),
  (-30592, -33328, 24824), (10340, 4464, 8852), (1216, 7216, -2496), (200, 5552, -1944),
  (-2376, 2384, 256), (-6284, -1920, 3976), (-5612, -944, 3516), (-2468, -8544, 21880),
  (-3236, -9168, 22780), (-1340, -4080, 23260), (720, 1152, 23556), (2840, 3584, 21612),
  (-212, 11248, 3132), (7564, 17824, -5784), (15216, 24912, -14088), (17664, 24776, -15628),
  (25056, 23280, -23024), (2128, -4384, -12964), (-3052, -9184, -7344), (-8788, -15328, -1752),
  (-5644, -22928, 16612), (-8136, -27952, 17248), (-9348, -31936, 16384), (-12348, -24176, -2116),
  (-10744, -23808, -4708), (7344, -4016, -22024), (25840, 16688, -39376), (26872, 18064, -40176),
  (25104, 21680, -34256), (21760, 24080, -26440), (20488, 22896, -25064), (18128, 20656, -22544),
  (18832, 20368, -24024), (7960, 8288, -13756), (8720, 6128, -8696)
]


def b6RetractWp2 : List (ℤ × ℤ × ℤ) := [
  (-7060, -17712, 1404), (-9968, -14345, 8342), (-17856, -17744, 20712), (-11639, -11299, 15089),
  (-2697, -291, 6685), (10202, 8650, -13113), (15351, 7473, -16075), (1237, -4590, -3343),
  (6835, 3325, -7785), (9804, 7010, -9151), (-2423, -1387, 7221), (-2280, 1872, 2176),
  (215, 2454, 3852), (-16237, -18869, 14416), (-12594, -18406, 12918), (10675, 10876, -10442),
  (-8888, -7149, 6925), (-1340, -4080, 23260), (6273, 11256, -1029), (12659, 7070, -15226),
  (-9200, -18267, 4794), (-7194, -19101, 7353), (2608, -9121, -11440), (8590, 5981, -8517)
]


def b6RetractWp3 : List (ℤ × ℤ × ℤ) := [
  (1296, -4886, -4217), (-6315, -9966, 4302), (-9089, -10174, 9809), (-2697, -291, 6685),
  (963, 2523, 917), (19847, 14653, -20674), (15351, 7473, -16075), (4201, -254, -5736),
  (6835, 3325, -7785), (9804, 7010, -9151), (-1868, 424, 5144), (-391, 1604, 3299),
  (-9666, -10256, 10741), (-7083, -6697, 9311), (1337, 2586, 780), (2048, 3569, 430),
  (1201, 4439, -842), (-1266, 1075, 4258), (-3678, -1865, 7747), (11699, 7944, -11484),
  (5862, 1224, -7701), (-3288, -10108, -102), (-7572, -14710, 3948), (-5721, -12608, 1420),
  (8596, 5955, -8819)
]


def b6RetractWp4 : List (ℤ × ℤ × ℤ) := [
  (1593, -4594, -4604), (-6201, -6213, 7790), (-2697, -291, 6685), (-870, 1173, 3905),
  (431, 7632, -61278), (9357, 6593, 8534), (6311, 2228, -7275), (7066, 3646, -7896),
  (5210, 3215, -2274), (-1868, 424, 5144), (-391, 1604, 3299), (-792, 1236, 3731),
  (-7083, -6697, 9311), (601, 2446, 2224), (-1266, 1075, 4258), (-2227, 86, 5278),
  (-2965, -827, 6144), (-1168, 5572, 87708), (9142, 4961, -9246), (7801, 1141, -9804),
  (5022, -4243, 7462), (-234, -7122, -2870), (1388, -4581, -4429), (2232, -2417, -1491),
  (7002, 3497, -7845), (8186, -3663, -7194)
]


def b6RetractWp5 : List (ℤ × ℤ × ℤ) := [
  (3263, -390, -901), (-2661, 1048, 6267), (-1730, 1419, 5932), (-818, 965, 4611),
  (-870, 1173, 3905), (431, 7632, -61278), (9357, 6593, 8534), (6936, 4460, -16663),
  (4360, 4068, -4361), (4919, 2757, 31961), (-1373, 813, 4522), (-394, 1674, 3344),
  (-1112, 202, 4434), (145, 1937, 5393), (-2241, 1100, 4522), (-2400, 978, 7500),
  (615, 3638, 1902), (4837, 1552, -9333), (7384, -5997, 6427), (3319, -302, 303),
  (1146, -2602, -1637), (7281, 6032, -13754), (7953, -2679, -19887)
]

def b6VogelW1Z3 : List (ℤ × ℤ × ℤ) := [
  (-988, -1334, 5763), (-1487, 946, 4817), (-77, 1683, 1931), (-81, 1530, 2634),
  (239, 1056, 3575), (-1665, 599, 4289), (-2126, 829, 4235), (9287, 18322, -2619),
  (13093, 8966, -9344), (7098, 5439, -3691), (-350, 1649, 3131), (-421, -10779, -8885),
  (-6659, -12111, 1170), (614, -2886, 6726), (-178, 1744, 2331), (1069, 1373, 859),
  (2194, 856, 421), (7294, 826, -1457), (10818, -27448, -10090), (2364, 197, 580),
  (2500, 569, 666), (6052, 5520, 150), (6903, 4862, 305), (-2439, 9395, -10671),
  (6402, 989, -2886)
]


def b6VogelW2Z3 : List (ℤ × ℤ × ℤ) := [
  (-1327, 4966, 2705), (-3604, 2330, 4472), (519, 2010, 955), (-42, 1533, 2762),
  (-2856, 1298, 2567), (-3863, -3343, 12693), (-17037, -5299, -5961), (-20666, 12819, 922),
  (13093, 8966, -9344), (5092, 3635, -886), (-3422, 2027, 4240), (-4601, 94, 687),
  (-3757, -149, -3405), (583, -1892, 4019), (614, -2886, 6726), (-178, 1744, 2331),
  (2619, 2309, 1471), (3643, 1266, -1214), (2554, 723, 1003), (14342, 465, 1950),
  (11685, 2349, 557), (8650, 10072, 153), (7703, 9379, -3365), (3110, 3574, -2775),
  (-7313, 5767, -416), (2209, 2399, -128), (3095, 6, 1071), (971, -461, 2012),
  (-315, 550, 3159)
]


def b6VogelMidZ3 : List (ℤ × ℤ × ℤ) := [
  (-1384, 1691, 2810), (294, 1835, 676), (66, 1568, 2649), (-7741, 1367, -1451),
  (-1179, 4645, -1657), (1601, 4173, 27), (-416, 1809, 1671), (3194, -4603, 2974),
  (1899, -1627, 2339), (-178, 1744, 2331), (3050, 2949, 1688), (2975, 2407, -588),
  (1138, 1058, -512), (2905, 1005, 320), (10870, 2187, -2423), (3227, 9736, 2716),
  (424, 3285, -501), (-52, 2901, 55), (2621, 2483, -42), (3023, 1680, 476),
  (3093, 663, 85), (2761, -190, -241), (137, 739, 2459)
]


def b6VogelW4Z3 : List (ℤ × ℤ × ℤ) := [
  (-3231, -1600, 447), (-2642, -1524, 1495), (-3006, 2283, -383), (363, 1875, 1797),
  (66, 1568, 2649), (-3763, -1181, 191), (-2984, 8482, 3316), (-593, 3298, 2970),
  (528, 247, 1100), (1872, -5621, 471), (-263, 1817, 2335), (2873, 2536, 717),
  (2686, 2042, 135), (21192, -17881, 29344), (-1338, 3397, 2074), (-1231, 3324, -1434),
  (294, 3168, -2528), (1966, 1836, 1357), (10009, 7296, -1264), (9949, 4924, 432),
  (5066, -3230, -864), (3504, -5884, 580), (156, 1018, 1761)
]


def b6VogelW5Z3 : List (ℤ × ℤ × ℤ) := [
  (-6217, -402, 3157), (-1459, 591, 1289), (363, 1875, 1797), (1299, 721, 5699),
  (-1047, 134, 3523), (652, -2616, 1666), (-1444, 537, 1185), (-1221, 1919, 2083),
  (-5, 926, 1931), (1004, -92, 1523), (1293, -1198, 2044), (-980, 887, 2973),
  (427, 2767, 1544), (-330, 2805, 797), (344, 2246, -795), (1095, 2477, -7926),
  (1642, 7530, 7017), (-2613, 3037, 5309), (-1088, 1609, 2144), (856, 2658, 604),
  (694, 12184, 12221), (16449, 5328, 2424), (23011, 1354, 9540), (2721, -2519, 4112),
  (7765, 950, 4078), (-367, -217, 1207), (-1266, -716, 449)
]


def b6VogelPruned_p0 : List B6Z3Move := [
  .expand 1 (2644, 207, 605), .expand 3 (1103, 271, 1890), .expand 6 (259, 1263, 3042), .expand 10 (12234, 13811, -3406), .expand 14 (-1057, 962, 3748), .expand 16 (-19995, -13313, 3363),
  .expand 19 (295, 2135, 835), .expand 21 (1878, 1369, -450), .expand 23 (2364, 197, 580), .expand 26 (7760, 7594, -8178), .expand 28 (10856, 222, -6634), .contract 0,
  .contract 15, .expand 20 (2342, 804, 145), .contract 19, .contract 23, .contract 2, .expand 18 (2113, 1089, -157),
  .expand 5 (-401, 1347, 3980), .expand 4 (-77, 1683, 1931), .contract 4, .contract 9, .contract 0, .expand 15 (-178, 1744, 2331),
  .expand 25 (7437, 4757, -7910), .expand 23 (6052, 5520, 150), .contract 23, .expand 11 (-904, 1157, 3719), .contract 11, .contract 18,
  .contract 12, .expand 19 (2783, 200, 570), .expand 14 (5011, -15269, 16359), .contract 14, .contract 24, .expand 19 (2378, 710, 538),
  .contract 19, .expand 4 (239, 1056, 3575), .expand 7 (-2126, 829, 4235), .contract 7, .expand 11 (-350, 1649, 3131), .expand 20 (2194, 856, 421),
  .contract 15, .expand 18 (2925, 2740, 632), .contract 0, .expand 14 (614, -2886, 6726), .contract 17, .expand 26 (3612, 4895, -2905),
  .expand 5 (-1665, 599, 4289), .contract 5, .contract 17, .contract 3, .contract 24, .expand 13 (-14422, -18028, 13355),
  .contract 13, .expand 9 (7098, 5439, -3691), .contract 9, .contract 12, .expand 18 (7294, 826, -1457), .contract 11,
  .contract 6, .expand 23 (6402, 989, -2886), .contract 7, .contract 15, .expand 9 (-421, -10779, -8885), .expand 13 (1069, 1373, 859),
  .expand 20 (6903, 4862, 305), .contract 13, .expand 2 (-81, 1530, 2634), .contract 22, .expand 23 (-2439, 9395, -10671), .contract 23,
  .contract 10, .expand 7 (9287, 18322, -2619), .contract 7, .expand 16 (10818, -27448, -10090), .contract 18, .contract 21,
  .expand 7 (13093, 8966, -9344), .contract 15, .expand 18 (2500, 569, 666), .expand 11 (-6659, -12111, 1170), .expand 0 (-988, -1334, 5763), .contract 0
]


def b6VogelPruned_p1 : List B6Z3Move := [
  .expand 2 (42, 1635, 1952), .contract 2, .expand 5 (-17037, -5299, -5961), .expand 1 (-10229, 3007, 15080), .expand 17 (1190, 1531, 510), .expand 19 (3474, 549, 550),
  .contract 19, .expand 27 (3095, 6, 1071), .expand 27 (3110, 3574, -2775), .contract 27, .expand 4 (-443, 1207, 3574), .contract 21,
  .expand 28 (-315, 550, 3159), .contract 12, .contract 23, .contract 21, .expand 9 (-20666, 12819, 922), .contract 11,
  .expand 21 (4292, 1307, 2554), .contract 13, .contract 9, .expand 22 (3681, 6330, -2227), .contract 22, .expand 1 (-1943, 7297, 8434),
  .contract 1, .expand 18 (2078, 711, 1480), .contract 15, .expand 11 (-420, 2037, 3144), .contract 11, .contract 21,
  .expand 2 (-628, 6084, 3714), .contract 2, .expand 4 (-42, 1533, 2762), .expand 5 (-981, 1267, 1206), .contract 4, .expand 13 (-3281, 3472, -1564),
  .contract 13, .contract 16, .expand 20 (8738, 4828, 2695), .expand 11 (5092, 3635, -886), .contract 8, .contract 7,
  .expand 14 (2619, 2309, 1471), .contract 0, .expand 11 (-2128, -2638, -148), .expand 11 (-3757, -149, -3405), .contract 20, .expand 13 (583, -1892, 4019),
  .contract 23, .expand 21 (15626, -1681, 3180), .expand 5 (-3863, -3343, 12693), .contract 5, .contract 18, .contract 0,
  .expand 2 (-2856, 1298, 2567), .expand 11 (-2185, 2634, 3526), .contract 11, .expand 10 (-306, 2244, 2704), .contract 10, .expand 0 (-1327, 4966, 2705),
  .contract 0, .expand 18 (2554, 723, 1003), .expand 23 (8650, 10072, 153), .contract 10, .contract 22, .contract 4,
  .expand 22 (2209, 2399, -128), .expand 21 (7703, 9379, -3365), .contract 19, .expand 9 (-3422, 2027, 4240), .contract 9, .contract 18,
  .expand 18 (14342, 465, 1950), .expand 16 (3643, 1266, -1214), .expand 9 (-4601, 94, 687), .contract 12, .contract 19, .expand 19 (11685, 2349, 557),
  .expand 1 (519, 2010, 955), .contract 1, .expand 25 (971, -461, 2012), .expand 23 (-7313, 5767, -416), .contract 16, .expand 0 (-3604, 2330, 4472)
]


def b6VogelPruned_p2 : List B6Z3Move := [
  .contract 0, .contract 11, .contract 17, .expand 11 (4479, -4739, 1126), .expand 1 (294, 1835, 676), .contract 1,
  .contract 11, .contract 18, .contract 19, .contract 23, .contract 6, .expand 14 (2714, 973, -81),
  .expand 3 (-7756, -2511, 302), .expand 5 (-19057, -2949, -3696), .contract 3, .contract 6, .expand 8 (-552, 1907, 1893), .contract 8,
  .contract 11, .expand 16 (10870, 2187, -2423), .contract 16, .expand 17 (3227, 9736, 2716), .expand 8 (-4307, -18234, -3887), .expand 11 (2603, -525, 2512),
  .contract 10, .contract 4, .contract 9, .expand 4 (-7741, 1367, -1451), .contract 4, .contract 16,
  .expand 19 (2691, 511, 814), .contract 19, .expand 11 (2294, 1420, 853), .expand 13 (3588, 2637, 1255), .contract 13, .expand 19 (2465, 1441, 378),
  .expand 6 (807, 3130, -100), .contract 3, .expand 19 (271, 3403, -613), .contract 19, .contract 22, .contract 18,
  .contract 11, .contract 4, .expand 16 (424, 3285, -501), .contract 7, .expand 10 (4539, 2242, -1039), .expand 7 (3194, -4603, 2974),
  .expand 19 (3119, 2318, -869), .contract 17, .expand 19 (3093, 663, 85), .expand 13 (3570, 1141, -1247), .contract 13, .contract 11,
  .expand 4 (1601, 4173, 27), .expand 6 (-416, 1809, 1671), .expand 4 (-1179, 4645, -1657), .contract 10, .expand 19 (2621, 2483, -42), .contract 19,
  .expand 2 (66, 1568, 2649), .contract 2, .expand 22 (137, 739, 2459), .contract 22, .expand 0 (-1384, 1691, 2810), .expand 13 (3161, 2838, 1515),
  .expand 11 (1899, -1627, 2339), .expand 23 (3023, 1680, 476), .contract 23, .contract 8, .contract 15, .expand 13 (3050, 2949, 1688),
  .expand 23 (2761, -190, -241), .contract 9, .expand 15 (2905, 1005, 320), .contract 17, .contract 5, .contract 11,
  .expand 17 (-52, 2901, 55), .expand 12 (2975, 2407, -588), .contract 12, .expand 13 (1138, 1058, -512), .contract 13, .contract 0
]


def b6VogelPruned_p3 : List B6Z3Move := [
  .expand 2 (-2212, 119, -1733), .expand 10 (-263, 1817, 2335), .expand 17 (1296, 4088, 534), .expand 23 (3053, -639, -1643), .contract 23, .contract 8,
  .expand 11 (2873, 2536, 717), .contract 22, .expand 9 (2833, -2535, 3430), .contract 9, .expand 8 (1801, -2076, 185), .contract 8,
  .contract 17, .expand 18 (-3792, 3726, 5045), .contract 18, .expand 6 (-2984, 8482, 3316), .contract 6, .expand 13 (2540, 1379, -541),
  .contract 11, .expand 20 (2750, 1098, -708), .expand 15 (21192, -17881, 29344), .contract 15, .expand 21 (7413, -4546, -6436), .expand 25 (-473, 1242, 1836),
  .contract 25, .contract 9, .contract 13, .contract 15, .expand 20 (1280, -1592, 2950), .contract 23,
  .expand 11 (3007, 1600, -712), .contract 5, .contract 4, .contract 9, .expand 6 (374, 432, 1443), .expand 21 (156, 1018, 1761),
  .expand 10 (2651, 1630, -507), .expand 0 (-5510, -1668, -80), .contract 0, .expand 17 (5066, -3230, -864), .contract 21, .expand 6 (-598, 1350, 1603),
  .contract 6, .expand 3 (-9291, -5407, -4978), .expand 18 (3253, 1483, 630), .contract 21, .contract 23, .expand 16 (-1338, 3397, 2074),
  .contract 15, .contract 17, .expand 18 (3998, -714, 1646), .contract 3, .expand 0 (-4423, 2029, -333), .expand 18 (3749, 1421, 1044),
  .expand 17 (1374, 2738, -354), .contract 19, .contract 13, .expand 19 (10009, 7296, -1264), .expand 16 (294, 3168, -2528), .contract 20,
  .contract 6, .expand 0 (-2642, -1524, 1495), .expand 10 (2686, 2042, 135), .expand 19 (1966, 1836, 1357), .expand 26 (156, -3726, 503), .expand 2 (-3006, 2283, -383),
  .expand 17 (-1231, 3324, -1434), .contract 21, .contract 19, .expand 9 (1872, -5621, 471), .expand 4 (363, 1875, 1797), .contract 16,
  .expand 6 (-3763, -1181, 191), .expand 0 (-3231, -1600, 447), .contract 0, .contract 16, .expand 26 (3504, -5884, 580), .contract 2,
  .contract 7, .contract 24, .expand 21 (9949, 4924, 432), .contract 20, .contract 26, .contract 15,
  .contract 3, .expand 8 (528, 247, 1100), .contract 8, .contract 21, .expand 7 (-593, 3298, 2970), .contract 7
]


def b6VogelPruned_p4 : List B6Z3Move := [
  .expand 14 (-1108, 3406, 3812), .contract 14, .contract 18, .expand 16 (856, 2658, 604), .contract 0, .expand 5 (-10671, 5429, 5129),
  .contract 5, .expand 15 (-1205, 1846, 2250), .expand 20 (23011, 1354, 9540), .contract 20, .expand 11 (3801, 1452, 2644), .expand 14 (-2241, 3487, 4021),
  .contract 13, .contract 16, .expand 15 (-3895, 2818, 4116), .contract 15, .expand 3 (-2845, -1004, 882), .expand 0 (-3102, -293, 965),
  .expand 11 (713, 2184, 1547), .contract 6, .contract 15, .expand 4 (-2146, 340, 1474), .expand 20 (694, 12184, 12221), .expand 14 (3155, 1702, 2134),
  .contract 2, .expand 1 (-6217, -402, 3157), .expand 6 (-3673, 447, -228), .contract 6, .expand 8 (-1098, 2436, 2817), .contract 1,
  .expand 9 (1844, -1809, 1191), .expand 13 (1412, 4052, -243), .contract 18, .contract 7, .expand 3 (-1047, 134, 3523), .contract 3,
  .contract 6, .expand 11 (427, 2767, 1544), .contract 11, .expand 10 (-980, 887, 2973), .contract 10, .expand 25 (1706, 241, 2383),
  .contract 25, .expand 24 (2721, -2519, 4112), .expand 17 (-3638, 2138, 2953), .contract 25, .contract 14, .contract 13,
  .expand 9 (735, -560, 2499), .contract 9, .expand 4 (-1689, 675, 1086), .contract 22, .contract 6, .expand 23 (-705, -882, 1132),
  .expand 4 (652, -2616, 1666), .contract 4, .contract 0, .expand 11 (9705, 2212, 9064), .contract 15, .contract 13,
  .contract 8, .expand 14 (-1088, 1609, 2144), .contract 14, .expand 9 (344, 2246, -795), .expand 14 (-2613, 3037, 5309), .expand 19 (16449, 5328, 2424),
  .expand 24 (-1266, -716, 449), .expand 7 (1293, -1198, 2044), .contract 7, .expand 6 (1004, -92, 1523), .expand 23 (7765, 950, 4078), .contract 19,
  .expand 25 (-367, -217, 1207), .contract 25, .expand 14 (1642, 7530, 7017), .contract 14, .expand 0 (-1459, 591, 1289), .expand 11 (-330, 2805, 797),
  .contract 7, .expand 2 (1299, 721, 5699), .contract 14, .contract 16, .expand 7 (-5, 926, 1931), .expand 6 (-1444, 537, 1185),
  .contract 6, .expand 7 (-1221, 1919, 2083), .contract 7, .expand 15 (1095, 2477, -7926), .contract 15, .contract 25
]


def b6VogelPruned_p5 : List B6Z3Move := [
  .expand 19 (243, 2364, -58), .contract 19, .expand 19 (842, 6536, -1795), .contract 4, .expand 11 (-1357, 3685, 5378), .contract 11,
  .contract 0, .contract 6, .contract 8, .contract 9, .contract 9, .contract 13,
  .contract 14, .contract 15, .contract 15, .expand 10 (-19664, -22657, 105000), .expand 10 (25268, -16172, 100000), .expand 6 (-6534, -2872, 3385),
  .expand 11 (8946, 1786, 24916), .expand 8 (-7745, -982, 5319), .expand 15 (-15402, -16233, 80067), .expand 14 (5858, -24957, 99021), .expand 20 (7626, 7509, 425), .expand 22 (10422, 7320, 1391),
  .expand 22 (14146, 10367, 478), .expand 3 (283, -2095, 2358), .contract 3, .contract 22, .expand 13 (12965, -21048, 80779), .contract 12,
  .contract 14, .expand 24 (-73, -275, 1225), .contract 24, .expand 1 (1077, 500, 1761), .expand 5 (-1534, 1384, -658), .contract 5,
  .expand 13 (9223, -6781, 46154), .expand 27 (-812, -647, 787), .expand 18 (-9774, -12050, 49054), .expand 19 (-12869, -4276, 31788), .contract 9, .contract 0,
  .contract 15, .expand 15 (-14271, -24515, 76486), .expand 6 (-370, -995, 2042), .expand 21 (-117, 3492, 374), .expand 30 (-1008, -240, 768), .contract 23,
  .contract 28, .expand 11 (3197, 321, 19124), .expand 14 (12622, -16309, 71673), .expand 3 (390, -2016, 2434), .contract 3, .expand 9 (-2440, 822, 6224),
  .contract 14, .contract 22, .expand 4 (-1184, -113, 372), .contract 4, .expand 14 (12463, -11615, 62655), .expand 6 (-63, -661, 2608),
  .contract 10, .expand 3 (-183, -1147, 1621), .contract 3, .expand 29 (1390, 275, 1921), .contract 29, .expand 29 (284, -344, 1168),
  .expand 6 (253, -432, 2030), .contract 20, .expand 12 (-1742, 2327, 2595), .contract 12, .expand 31 (-820, -632, 542), .expand 0 (246, 687, 780),
  .contract 0, .expand 2 (1665, -4726, 3322), .contract 2, .expand 10 (-5050, -4173, -420), .contract 10, .expand 13 (1747, 1684, -6471),
  .contract 13, .expand 28 (6476, 2886, 2761), .contract 28, .expand 31 (-573, -816, 460), .contract 31, .expand 32 (-913, -435, 648),
  .expand 8 (-489, -1632, 1684), .contract 8, .expand 9 (-2441, -2334, 428), .contract 9, .expand 12 (-8825, 15228, 7968), .contract 12,
  .expand 32 (-737, -588, 563), .contract 32
]


def b6MarkovPruned_c0 : List B6Z3Move := [
  .contract 2, .contract 2, .contract 2, .contract 3, .contract 3, .contract 3,
  .contract 7, .contract 7, .contract 7, .contract 7, .contract 7, .contract 7,
  .contract 12, .contract 12, .contract 20, .expand 7 (532, -3916, 10117), .expand 9 (2475, 1000, 6331), .expand 12 (-4032, 4420, 6667),
  .expand 6 (-7843, -5122, 5930), .expand 4 (-841, 2076, 1709), .contract 7, .expand 1 (246, -109, 1423), .expand 21 (-681, -632, 1001), .expand 4 (17881, 3945, 4869),
  .contract 4, .expand 24 (1374, -2115, 2546), .contract 23, .contract 18, .contract 11, .contract 13,
  .expand 17 (-2679, 3212, 2643), .contract 17, .expand 0 (-1223, -138, 1285), .contract 0, .expand 15 (-3281, -3523, 7975), .expand 2 (2276, 671, 2100),
  .expand 8 (-969, 1869, 1921), .contract 8, .expand 7 (9539, 2989, 3688), .contract 7, .expand 13 (5121, 2596, 329), .contract 13,
  .expand 4 (4653, 2897, -1973), .contract 4, .contract 5, .contract 5, .contract 8, .contract 9,
  .contract 12, .contract 11, .contract 14, .contract 15, .expand 3 (3468, 1737, 62), .expand 14 (-1677, 1288, 1827),
  .expand 11 (6112, 3504, 4371), .contract 11, .expand 4 (5950, 4912, 2245), .contract 4, .expand 17 (1125, -898, 1602), .contract 17,
  .expand 16 (-2905, 1633, 1154), .contract 16, .expand 15 (-252, 2444, 2531), .contract 15, .contract 5, .contract 13,
  .contract 1, .expand 0 (-694, -18, 1466), .contract 0, .expand 3 (6775, 1413, 4729), .expand 5 (814, 1971, 1997), .contract 5,
  .expand 6 (-2743, -2160, 1479), .contract 6, .expand 7 (112, -1917, 5856), .contract 7, .expand 10 (5651, 1685, 8443), .contract 10,
  .expand 12 (989, -122, 1496), .expand 3 (5535, 2627, 3987), .contract 3, .expand 14 (-903, 5182, 3768), .contract 14, .expand 15 (-1565, 4744, 1754),
  .contract 15, .expand 16 (1172, -851, 1582), .contract 16, .contract 11, .contract 11, .expand 9 (6291, 1367, -1615),
  .contract 9, .contract 8
]

noncomputable def fle_q81920ToR3 (q : ℤ × ℤ × ℤ) : R3 :=
  BraidClosure.mkR3 ((q.1 : ℝ) / 81920) ((q.2.1 : ℝ) / 81920) ((q.2.2 : ℝ) / 81920)


noncomputable def fle_q163840ToR3 (q : ℤ × ℤ × ℤ) : R3 :=
  BraidClosure.mkR3 ((q.1 : ℝ) / 163840) ((q.2.1 : ℝ) / 163840) ((q.2.2 : ℝ) / 163840)


noncomputable def fle_lerpPoly (V₀ V₁ : List R3) (lam : ℝ) : List R3 :=
  List.zipWith (fun a b => (1 - lam) • a + lam • b) V₀ V₁


def fle_ValidLinearPolyHomotopy (B_vt : Knot) (V₀ V₁ : List R3) : Prop :=
  V₀.length = V₁.length ∧
  ∀ lam ∈ Set.Icc (0 : ℝ) 1,
    let V_lam := fle_lerpPoly V₀ V₁ lam
    IsSimplePoly V_lam ∧
    ValidRoundingRadius V_lam (1 / 65536 : ℝ) ∧
    Disjoint (Set.range (smoothCornerRound V_lam (1 / 65536 : ℝ)))
      (rbgTorus3 ∪ Set.range B_vt.curve)


def fle_ltZ : ℤ → ℤ → Bool
  | Int.ofNat m,   Int.ofNat n   => !Nat.ble n m
  | Int.negSucc _, Int.ofNat _   => true
  | Int.ofNat _,   Int.negSucc _ => false
  | Int.negSucc m, Int.negSucc n => !Nat.ble m n


def fle_leZ (a b : ℤ) : Bool := !fle_ltZ b a


def fle_eqZ : ℤ → ℤ → Bool
  | Int.ofNat m,   Int.ofNat n   => Nat.beq m n
  | Int.negSucc m, Int.negSucc n => Nat.beq m n
  | _,             _             => false


def fle_minZ (a b : ℤ) : ℤ := if fle_ltZ a b then a else b

def fle_maxZ (a b : ℤ) : ℤ := if fle_ltZ b a then a else b

def fle_absZ (a : ℤ) : ℤ := if fle_ltZ a 0 then -a else a


def fle_cloneZ : ℤ → Option ℤ
  | Int.ofNat n   => some (Int.ofNat n)
  | Int.negSucc n => some (Int.negSucc n)


def fle_cloneZ3List : List (ℤ × ℤ × ℤ) → Option (List (ℤ × ℤ × ℤ))
  | [] => some []
  | p :: rest =>
      match fle_cloneZ p.1, fle_cloneZ p.2.1, fle_cloneZ p.2.2, fle_cloneZ3List rest with
      | some x, some y, some z, some rest' => some ((x, y, z) :: rest')
      | _, _, _, _ => none


def fle_splicedBlkZ81920 (u_flag gxi gyi sgn : ℤ) : List (ℤ × ℤ × ℤ) :=
  let B_u := List.zipWith
    (fun v m => (20 * v.1 + 5 * u_flag * m.1,
                 20 * v.2.1 + 5 * u_flag * m.2.1,
                 20 * v.2.2 + 5 * u_flag * m.2.2))
    frame10BlueVtQ4096 blueMiterInt5
  let M_B_u := B_u.headD (0, 0, 0)
  let nt := (M_B_u.1 + 6, M_B_u.2.1 - 8, M_B_u.2.2 + 640)
  let nb := (M_B_u.1 - 6, M_B_u.2.1 + 8, M_B_u.2.2 - 640)
  let posBlk :=
    [(80 * gxi, 80 * gyi, 12800), (80 * gxi, 80 * gyi, 640), nt] ++
    (B_u.drop 2).take 25 ++
    [nb, (80 * gxi, 80 * gyi, -640), (80 * gxi, 80 * gyi, -12800)]
  if fle_leZ 0 sgn then posBlk else posBlk.reverse


def fle_buildWZ81920Aux (has4 has5 has3 has2 has1 pre8 : Bool) :
    ℕ → List (ℤ × ℤ × ℤ) → List (ℤ × ℤ × ℤ)
  | _, [] => []
  | i, v0 :: rest =>
      let v := (1280 * v0.1, 1280 * v0.2.1, 1280 * v0.2.2)
      let sc := fun (L : List (ℤ × ℤ × ℤ)) => L.map (fun q => (80 * q.1, 80 * q.2.1, 80 * q.2.2))
      let tail := fle_buildWZ81920Aux has4 has5 has3 has2 has1 pre8 (i + 1) rest
      match i with
      | 8  => v :: sc (if has5 then (g12CleanQ1024.drop 9).take 31
                       else if pre8 then [(-210, 570, -160), (-210, 570, 160)]
                       else [(-198, 563, -160), (-198, 563, 160)]) ++ tail
      | 49 => v :: sc (if has4 then (g12CleanQ1024.drop 143).take 31
                       else [(-170, 611, 160), (-170, 611, -160)]) ++ tail
      | 57 => v :: sc (if has3 then (g12CleanQ1024.drop 182).take 31
                       else [(643, -51, -160), (643, -51, 160)]) ++ tail
      | 14 => v :: sc (if has2 then (g12CleanQ1024.drop 46).take 31
                       else [(253, -566, -160), (253, -566, 160)]) ++ tail
      | 44 => v :: sc (if has1 then (g12CleanQ1024.drop 107).take 31
                       else [(112, -573, 160), (112, -573, -160)]) ++ tail
      | _  => v :: tail


def fle_buildWZ81920 (has4 has5 has3 has2 has1 pre8 : Bool) : List (ℤ × ℤ × ℤ) :=
  fle_buildWZ81920Aux has4 has5 has3 has2 has1 pre8 0 frame10GreenQ64


def fle_w0Z81920        : List (ℤ × ℤ × ℤ) := fle_buildWZ81920 false false false false false false

def fle_w0PreZ81920     : List (ℤ × ℤ × ℤ) := fle_buildWZ81920 false false false false false true

def fle_wOnly4PreZ81920 : List (ℤ × ℤ × ℤ) := fle_buildWZ81920 true  false false false false true

def fle_wOnly4Z81920    : List (ℤ × ℤ × ℤ) := fle_buildWZ81920 true  false false false false false

def fle_w2Z81920        : List (ℤ × ℤ × ℤ) := fle_buildWZ81920 true  true  false false false false

def fle_w3Z81920        : List (ℤ × ℤ × ℤ) := fle_buildWZ81920 true  true  true  false false false

def fle_w4Z81920        : List (ℤ × ℤ × ℤ) := fle_buildWZ81920 true  true  true  true  false false

def fle_w5Z81920        : List (ℤ × ℤ × ℤ) := fle_buildWZ81920 true  true  true  true  true  false


def fle_rk5P0Z81920 : List (ℤ × ℤ × ℤ) :=
  [(-15840, 45040, -12800), (-15840, 45040, -640), (-49386, -17897, -640), (-49500, -17745, -12800),
   (-52470, -15335, -20480), (-95975, -15335, -20480), (-95975, -5120, 81920), (-95975, -1280, 81920),
   (-95975, 1280, -33280), (-95975, 5120, -33280), (-95975, 12780, 81920), (-63985, 16615, 20480),
   (-52460, 40945, 20480), (-31985, 57580, 20480), (-7675, 66535, 20480), (19190, 63975, 20480),
   (42225, 51180, 20480), (58860, 30710, 20480), (66535, 6400, 20480), (62695, -20470, 20480),
   (49900, -43505, 20480), (29430, -60135, 20480), (3840, -66535, 20480), (-21750, -62695, 20480),
   (-44785, -49900, 20480), (-60125, -28170, 20480), (-45920, -20840, 20480), (-49260, -18065, 12800),
   (-49374, -17913, 640), (-15840, 45040, 640), (-15840, 45040, 12800)]


def fle_rk5P1Z81920 : List (ℤ × ℤ × ℤ) :=
  [(-15840, 45040, -12800), (-15840, 45040, -640), (-49120, -18080, -640), (-49120, -18080, -13760),
   (-52470, -15335, -21760), (-95975, -15335, -21760), (-95975, -4320, 80640), (-95975, -1920, 80640),
   (-95975, 640, -34560), (-95975, 5760, -34560), (-95975, 12640, 80640), (-63985, 16615, 19200),
   (-52460, 40945, 19200), (-31985, 57580, 19200), (-7675, 66535, 19200), (19190, 63975, 19200),
   (42225, 51180, 19200), (58860, 30710, 19200), (66535, 6400, 19200), (62695, -20470, 19200),
   (49900, -43505, 19200), (29430, -60135, 19200), (3840, -66535, 19200), (-21750, -62695, 19200),
   (-44785, -49900, 19200), (-60125, -28170, 19200), (-45920, -20840, 19200), (-49120, -18080, 11520),
   (-49120, -18080, 640), (-15840, 45040, 640), (-15840, 45040, 12800)]


def fle_rk5P2Z81920 : List (ℤ × ℤ × ℤ) :=
  [(-15840, 45040, -12800), (-15840, 45040, -640), (-49120, -18080, -640), (-49120, -18080, -13760),
   (-52480, -14400, -21760), (-95975, -14400, -21760), (-95975, -4320, 80640), (-95975, -1920, 80640),
   (-95975, 640, -34560), (-95975, 5760, -34560), (-95975, 12640, 80640), (-63985, 16615, 19200),
   (-52460, 40945, 19200), (-31985, 57580, 19200), (-7675, 66535, 19200), (19190, 63975, 19200),
   (42225, 51180, 19200), (58860, 30710, 19200), (66535, 6400, 19200), (62695, -20470, 19200),
   (49900, -43505, 19200), (29430, -60135, 19200), (3840, -66535, 19200), (-21750, -62695, 19200),
   (-44785, -49900, 19200), (-60125, -28170, 19200), (-45920, -20840, 19200), (-49120, -18080, 11520),
   (-49120, -18080, 640), (-15840, 45040, 640), (-15840, 45040, 12800)]


def fle_rk5P3Z81920 : List (ℤ × ℤ × ℤ) :=
  [(-15840, 45040, -12800), (-15840, 45040, -10240), (-48800, -17440, -10240), (-48800, -17440, -13760),
   (-52480, -14400, -21760), (-95360, -14400, -21760), (-95360, -4320, 80640), (-95360, -1920, 80640),
   (-95360, 640, -34560), (-95360, 5760, -34560), (-95600, 12640, 80640), (-63680, 16080, 19200),
   (-52000, 40560, 19200), (-31680, 57040, 19200), (-7600, 65920, 19200), (19040, 63360, 19200),
   (41840, 50720, 19200), (58320, 30400, 19200), (65920, 6320, 19200), (62080, -20240, 19200),
   (49440, -43120, 19200), (29120, -59600, 19200), (3840, -65920, 19200), (-21520, -62080, 19200),
   (-44400, -49440, 19200), (-59520, -28160, 19200), (-45680, -20960, 19200), (-48800, -17440, 11520),
   (-48800, -17440, 10240), (-15840, 45040, 10240), (-15840, 45040, 12800)]


def fle_bboxLoop : List (ℤ × ℤ × ℤ) → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → fle_BBox3
  | [], xlo, xhi, ylo, yhi, zlo, zhi => ⟨xlo, xhi, ylo, yhi, zlo, zhi⟩
  | p :: ps, xlo, xhi, ylo, yhi, zlo, zhi =>
      fle_bboxLoop ps
        (fle_minZ p.1 xlo) (fle_maxZ p.1 xhi)
        (fle_minZ p.2.1 ylo) (fle_maxZ p.2.1 yhi)
        (fle_minZ p.2.2 zlo) (fle_maxZ p.2.2 zhi)


def fle_bboxOf : List (ℤ × ℤ × ℤ) → fle_BBox3
  | [] => ⟨0, 0, 0, 0, 0, 0⟩
  | p :: ps => fle_bboxLoop ps p.1 p.1 p.2.1 p.2.1 p.2.2 p.2.2


def fle_unionBBox (b₁ b₂ : fle_BBox3) : fle_BBox3 :=
  ⟨fle_minZ b₁.xlo b₂.xlo, fle_maxZ b₁.xhi b₂.xhi,
   fle_minZ b₁.ylo b₂.ylo, fle_maxZ b₁.yhi b₂.yhi,
   fle_minZ b₁.zlo b₂.zlo, fle_maxZ b₁.zhi b₂.zhi⟩


def fle_forceBBox (b : fle_BBox3) : Option fle_BBox3 :=
  match fle_cloneZ b.xlo, fle_cloneZ b.xhi,
        fle_cloneZ b.ylo, fle_cloneZ b.yhi,
        fle_cloneZ b.zlo, fle_cloneZ b.zhi with
  | some x0, some x1, some y0, some y1, some z0, some z1 => some ⟨x0, x1, y0, y1, z0, z1⟩
  | _, _, _, _, _, _ => none


def fle_bboxDisj (b₁ b₂ : fle_BBox3) : Bool :=
  fle_ltZ b₁.xhi b₂.xlo || fle_ltZ b₂.xhi b₁.xlo ||
  fle_ltZ b₁.yhi b₂.ylo || fle_ltZ b₂.yhi b₁.ylo ||
  fle_ltZ b₁.zhi b₂.zlo || fle_ltZ b₂.zhi b₁.zlo


def fle_bvhBox {α : Type} : fle_BVH α → fle_BBox3
  | fle_BVH.empty      => ⟨0, 0, 0, 0, 0, 0⟩
  | fle_BVH.leaf b _   => b
  | fle_BVH.node b _ _ => b


def fle_mergeBVHPairs {α : Type} : List (fle_BVH α) → List (fle_BVH α)
  | [] => []
  | [t] => [t]
  | t₁ :: t₂ :: rest =>
      match fle_forceBBox (fle_unionBBox (fle_bvhBox t₁) (fle_bvhBox t₂)) with
      | some b => fle_BVH.node b t₁ t₂ :: fle_mergeBVHPairs rest
      | none   => []


def fle_buildBVHSeq {α : Type} : List (fle_BVH α) → fle_BVH α
  | []  => fle_BVH.empty
  | [t] => t
  | t :: rest =>
      let r := fle_buildBVHSeq rest
      fle_BVH.node (fle_unionBBox (fle_bvhBox t) (fle_bvhBox r)) t r


def fle_buildBVHLoop {α : Type} : ℕ → List (fle_BVH α) → fle_BVH α
  | 0, ts      => fle_buildBVHSeq ts
  | _ + 1, []  => fle_BVH.empty
  | _ + 1, [t] => t
  | d + 1, ts  => fle_buildBVHLoop d (fle_mergeBVHPairs ts)


def fle_bvhCrossLeaf {α β : Type} (f : α → β → Bool) (bA : fle_BBox3) (a : α) : fle_BVH β → Bool
  | fle_BVH.empty => true
  | fle_BVH.leaf bB b => fle_bboxDisj bA bB || f a b
  | fle_BVH.node bB r₁ r₂ =>
      fle_bboxDisj bA bB || (fle_bvhCrossLeaf f bA a r₁ && fle_bvhCrossLeaf f bA a r₂)


def fle_bvhCross {α β : Type} (f : α → β → Bool) : fle_BVH α → fle_BVH β → Bool
  | fle_BVH.empty, _ => true
  | fle_BVH.leaf bA a, t₂ => fle_bvhCrossLeaf f bA a t₂
  | fle_BVH.node bA l₁ l₂, t₂ =>
      match t₂ with
      | fle_BVH.empty => true
      | fle_BVH.leaf bB _ =>
          fle_bboxDisj bA bB || (fle_bvhCross f l₁ t₂ && fle_bvhCross f l₂ t₂)
      | fle_BVH.node bB r₁ r₂ =>
          fle_bboxDisj bA bB ||
            (fle_bvhCross f l₁ r₁ && fle_bvhCross f l₁ r₂ &&
             fle_bvhCross f l₂ r₁ && fle_bvhCross f l₂ r₂)


def fle_bvhAllPairs {α : Type} (f : α → α → Bool) : fle_BVH α → Bool
  | fle_BVH.empty => true
  | fle_BVH.leaf _ _ => true
  | fle_BVH.node _ l r =>
      fle_bvhAllPairs f l && fle_bvhAllPairs f r && fle_bvhCross f l r


def fle_dotZ (w p : ℤ × ℤ × ℤ) : ℤ :=
  w.1 * p.1 + w.2.1 * p.2.1 + w.2.2 * p.2.2


def fle_crossZ (u v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1   - u.1   * v.2.2,
   u.1   * v.2.1 - u.2.1 * v.1)


def fle_sepByW (w : ℤ × ℤ × ℤ) (P Q : List (ℤ × ℤ × ℤ)) : Bool :=
  if fle_eqZ w.1 0 && fle_eqZ w.2.1 0 && fle_eqZ w.2.2 0 then false
  else
    (P.all (fun p => Q.all (fun q => fle_ltZ (fle_dotZ w p) (fle_dotZ w q)))) ||
    (Q.all (fun q => P.all (fun p => fle_ltZ (fle_dotZ w q) (fle_dotZ w p))))


def fle_segClosestZ (p₁ q₁ p₂ q₂ : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let u := (q₁.1 - p₁.1, q₁.2.1 - p₁.2.1, q₁.2.2 - p₁.2.2)
  let v := (q₂.1 - p₂.1, q₂.2.1 - p₂.2.1, q₂.2.2 - p₂.2.2)
  let w := (p₁.1 - p₂.1, p₁.2.1 - p₂.2.1, p₁.2.2 - p₂.2.2)
  let a := fle_dotZ u u
  let b := fle_dotZ u v
  let c := fle_dotZ v v
  let d := fle_dotZ u w
  let e := fle_dotZ v w
  let D := a * c - b * b
  let (sN₀, sD₀, tN₀, tD₀) :=
    if fle_leZ D 0 then ((0 : ℤ), (1 : ℤ), e, c)
    else
      let sn := b * e - c * d
      let tn := a * e - b * d
      if fle_ltZ sn 0 then (0, 1, e, c)
      else if fle_ltZ D sn then (D, D, e + b, c)
      else (sn, D, tn, D)
  let (sN₁, sD₁, tN₁, tD₀') :=
    if fle_ltZ tN₀ 0 then
      if fle_ltZ (-d) 0 then (0, 1, 0, 1)
      else if fle_ltZ a (-d) then (1, 1, 0, 1)
      else (-d, a, 0, 1)
    else if fle_ltZ tD₀ tN₀ then
      if fle_ltZ (-d + b) 0 then (0, 1, 1, 1)
      else if fle_ltZ a (-d + b) then (1, 1, 1, 1)
      else (-d + b, a, 1, 1)
    else (sN₀, sD₀, tN₀, tD₀)
  let (sN, sD) := if fle_leZ sD₁ 0 then ((0 : ℤ), (1 : ℤ)) else (sN₁, sD₁)
  let (tN, tD) := if fle_leZ tD₀' 0 then ((0 : ℤ), (1 : ℤ)) else (tN₁, tD₀')
  (sD * tN * v.1   - sD * tD * w.1   - tD * sN * u.1,
   sD * tN * v.2.1 - sD * tD * w.2.1 - tD * sN * u.2.1,
   sD * tN * v.2.2 - sD * tD * w.2.2 - tD * sN * u.2.2)


def fle_sepWithBBox (bP : fle_BBox3) (P : List (ℤ × ℤ × ℤ))
    (bQ : fle_BBox3) (Q : List (ℤ × ℤ × ℤ))
    (p₀ p₁ q₀ q₁ : ℤ × ℤ × ℤ) : Bool :=
  fle_bboxDisj bP bQ ||
  let u  := (p₁.1 - p₀.1, p₁.2.1 - p₀.2.1, p₁.2.2 - p₀.2.2)
  let v  := (q₁.1 - q₀.1, q₁.2.1 - q₀.2.1, q₁.2.2 - q₀.2.2)
  let w₀ := (q₀.1 - p₀.1, q₀.2.1 - p₀.2.1, q₀.2.2 - p₀.2.2)
  ([fle_crossZ u v,
    (-u.2.1, u.1, 0), (-v.2.1, v.1, 0),
    (0, -u.2.2, u.2.1), (-u.2.2, 0, u.1),
    (1, -1, 0), (1, 1, 0),
    (36864, 50048, 280), (-36864, -46208, -232),
    fle_crossZ u w₀, fle_crossZ v w₀,
    fle_segClosestZ p₀ p₁ q₀ q₁]).any (fun w => fle_sepByW w P Q)


def fle_adjSepBool (A_s B_s C_s : List (ℤ × ℤ × ℤ))
    (a₀ b₀ c₀ : ℤ × ℤ × ℤ) : Bool :=
  let u := (b₀.1 - a₀.1, b₀.2.1 - a₀.2.1, b₀.2.2 - a₀.2.2)
  let v := (c₀.1 - b₀.1, c₀.2.1 - b₀.2.1, c₀.2.2 - b₀.2.2)
  let lu := fle_absZ u.1 + fle_absZ u.2.1 + fle_absZ u.2.2
  let lv := fle_absZ v.1 + fle_absZ v.2.1 + fle_absZ v.2.2
  ([(lv * u.1 + lu * v.1, lv * u.2.1 + lu * v.2.1, lv * u.2.2 + lu * v.2.2),
    u, v,
    (1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]).any
    (fun w =>
      A_s.all (fun a => B_s.all (fun b => fle_ltZ (fle_dotZ w a) (fle_dotZ w b))) &&
      B_s.all (fun b => C_s.all (fun c => fle_ltZ (fle_dotZ w b) (fle_dotZ w c))))


def fle_mkCorner3Big (V_t2 : List (ℤ × ℤ × ℤ)) (k : ℕ) : List (ℤ × ℤ × ℤ) :=
  let n := V_t2.length
  let vp := V_t2.getD ((k + n - 1) % n) (0, 0, 0)
  let vc := V_t2.getD (k % n) (0, 0, 0)
  let vn := V_t2.getD ((k + 1) % n) (0, 0, 0)
  [(65535 * vc.1 + vp.1, 65535 * vc.2.1 + vp.2.1, 65535 * vc.2.2 + vp.2.2),
   (65536 * vc.1,        65536 * vc.2.1,          65536 * vc.2.2),
   (65535 * vc.1 + vn.1, 65535 * vc.2.1 + vn.2.1, 65535 * vc.2.2 + vn.2.2)]


def fle_mkTSeg2Big (V_t2 : List (ℤ × ℤ × ℤ)) (j : ℕ) : List (ℤ × ℤ × ℤ) :=
  let n := V_t2.length
  let va := V_t2.getD (j % n) (0, 0, 0)
  let vb := V_t2.getD ((j + 1) % n) (0, 0, 0)
  [(65535 * va.1 + vb.1, 65535 * va.2.1 + vb.2.1, 65535 * va.2.2 + vb.2.2),
   (va.1 + 65535 * vb.1, va.2.1 + 65535 * vb.2.1, va.2.2 + 65535 * vb.2.2)]


def fle_mkESeg2Big (V_t2 : List (ℤ × ℤ × ℤ)) (j : ℕ) : List (ℤ × ℤ × ℤ) :=
  let n := V_t2.length
  let va := V_t2.getD (j % n) (0, 0, 0)
  let vb := V_t2.getD ((j + 1) % n) (0, 0, 0)
  [(65536 * va.1, 65536 * va.2.1, 65536 * va.2.2),
   (65536 * vb.1, 65536 * vb.2.1, 65536 * vb.2.2)]


def fle_avoidsTorusBig (bS : fle_BBox3) (S_pts : List (ℤ × ℤ × ℤ)) : Bool :=
  let sBig : ℤ := 10737418240
  let zTor : ℤ := 671088640
  let rInSq : ℤ := (7 * sBig / 8) ^ 2
  fle_ltZ zTor bS.zlo || fle_ltZ bS.zhi (-zTor) ||
  S_pts.all (fun p => fle_ltZ (p.1 * p.1 + p.2.1 * p.2.1) rInSq) ||
  let wx := (bS.xlo + bS.xhi) / 20971520
  let wy := (bS.ylo + bS.yhi) / 20971520
  fle_ltZ 0 (wx * wx + wy * wy) &&
  S_pts.all (fun p =>
    let d := wx * p.1 + wy * p.2.1
    fle_ltZ 0 d && fle_ltZ (81 * (sBig * sBig) * (wx * wx + wy * wy)) (64 * (d * d)))


def fle_mkBlueLeavesAux (B_t2 : List (ℤ × ℤ × ℤ)) : ℕ → ℕ → Option (List (fle_BVH fle_BlueItemBig))
  | _, 0 => some []
  | b, k + 1 =>
      match fle_cloneZ3List (fle_mkESeg2Big B_t2 b),
            fle_cloneZ3List (fle_mkCorner3Big B_t2 b),
            fle_mkBlueLeavesAux B_t2 (b + 1) k with
      | some eb, some tb, some rest =>
          match fle_forceBBox (fle_bboxOf eb), fle_forceBBox (fle_bboxOf tb) with
          | some beb, some btb =>
              match fle_forceBBox (fle_unionBBox beb btb) with
              | some ball =>
                  let bp0 := B_t2.getD b (0, 0, 0)
                  let bp1 := B_t2.getD ((b + 1) % 28) (0, 0, 0)
                  match fle_cloneZ bp0.1, fle_cloneZ bp0.2.1, fle_cloneZ bp0.2.2,
                        fle_cloneZ bp1.1, fle_cloneZ bp1.2.1, fle_cloneZ bp1.2.2 with
                  | some x0, some y0, some z0, some x1, some y1, some z1 =>
                      let item : fle_BlueItemBig := ⟨ball, beb, eb, btb, tb, (x0, y0, z0), (x1, y1, z1)⟩
                      some (fle_BVH.leaf ball item :: rest)
                  | _, _, _, _, _, _ => none
              | none => none
          | _, _ => none
      | _, _, _ => none


def fle_mkItemLeavesAux (Va_t2 Vb_t2 Vm : List (ℤ × ℤ × ℤ)) (n : ℕ) :
    ℕ → ℕ → Option (List (fle_BVH fle_ItemBig))
  | _, 0 => some []
  | i, k + 1 =>
      match fle_cloneZ3List (fle_mkESeg2Big Va_t2 i ++ fle_mkESeg2Big Vb_t2 i),
            fle_cloneZ3List (fle_mkCorner3Big Va_t2 i ++ fle_mkCorner3Big Vb_t2 i),
            fle_cloneZ3List (fle_mkTSeg2Big Va_t2 i ++ fle_mkTSeg2Big Vb_t2 i),
            fle_mkItemLeavesAux Va_t2 Vb_t2 Vm n (i + 1) k with
      | some es, some tr, some ts, some rest =>
          match fle_forceBBox (fle_bboxOf es), fle_forceBBox (fle_bboxOf tr), fle_forceBBox (fle_bboxOf ts) with
          | some bes, some btr, some bts =>
              match fle_forceBBox (fle_unionBBox bes (fle_unionBBox btr bts)) with
              | some ball =>
                  let vm0 := Vm.getD i (0, 0, 0)
                  let vm1 := Vm.getD ((i + 1) % n) (0, 0, 0)
                  match fle_cloneZ vm0.1, fle_cloneZ vm0.2.1, fle_cloneZ vm0.2.2,
                        fle_cloneZ vm1.1, fle_cloneZ vm1.2.1, fle_cloneZ vm1.2.2 with
                  | some x0, some y0, some z0, some x1, some y1, some z1 =>
                      let item : fle_ItemBig := ⟨i, ball, bes, es, btr, tr, bts, ts, (x0, y0, z0), (x1, y1, z1)⟩
                      some (fle_BVH.leaf ball item :: rest)
                  | _, _, _, _, _, _ => none
              | none => none
          | _, _, _ => none
      | _, _, _, _ => none


def fle_bvhAll {α : Type} (p : α → Bool) : fle_BVH α → Bool
  | fle_BVH.empty      => true
  | fle_BVH.leaf _ a   => p a
  | fle_BVH.node _ l r => fle_bvhAll p l && fle_bvhAll p r


def fle_checkIntervalT2 (Va_raw Vb_raw : List (ℤ × ℤ × ℤ)) (checkB : Bool) : Bool :=
  match fle_cloneZ3List Va_raw, fle_cloneZ3List Vb_raw,
        fle_cloneZ3List (frame10BlueVtQ4096.map (fun q => (40 * q.1, 40 * q.2.1, 40 * q.2.2))) with
  | some Va_t2, some Vb_t2, some B_t2 =>
      let n := Va_t2.length
      Nat.ble 3 n && Nat.beq Vb_t2.length n &&
      match fle_cloneZ3List (List.zipWith (fun a b => ((a.1 + b.1) / 2, (a.2.1 + b.2.1) / 2, (a.2.2 + b.2.2) / 2)) Va_t2 Vb_t2) with
      | some Vm =>
          let pts2 := (List.range n).map (fun i =>
            let a := Va_t2.getD i (0, 0, 0)
            let b := Vb_t2.getD i (0, 0, 0)
            [(65536 * a.1, 65536 * a.2.1, 65536 * a.2.2),
             (65536 * b.1, 65536 * b.2.1, 65536 * b.2.2)])
          let adjOk := (List.range n).all (fun i =>
            fle_adjSepBool (pts2.getD i []) (pts2.getD ((i + 1) % n) []) (pts2.getD ((i + 2) % n) [])
              (Vm.getD i (0, 0, 0)) (Vm.getD ((i + 1) % n) (0, 0, 0)) (Vm.getD ((i + 2) % n) (0, 0, 0)))
          adjOk &&
          match fle_mkItemLeavesAux Va_t2 Vb_t2 Vm n 0 n, fle_mkBlueLeavesAux B_t2 0 28 with
          | some itemLeaves, some blueLeaves =>
              let tPoly := fle_buildBVHLoop 8 itemLeaves
              let tBlue := fle_buildBVHLoop 5 blueLeaves
              fle_bvhAll (fun it => fle_avoidsTorusBig it.bes it.es && fle_avoidsTorusBig it.btr it.tr) tPoly &&
              (!checkB || fle_bvhCross (fun it b =>
                fle_sepWithBBox it.bes it.es b.beb b.eb it.vm0 it.vm1 b.bp0 b.bp1 &&
                fle_sepWithBBox it.bes it.es b.btb b.tb it.vm0 it.vm1 b.bp0 b.bp0 &&
                fle_sepWithBBox it.btr it.tr b.beb b.eb it.vm0 it.vm0 b.bp0 b.bp1 &&
                fle_sepWithBBox it.btr it.tr b.btb b.tb it.vm0 it.vm0 b.bp0 b.bp0) tPoly tBlue) &&
              fle_bvhAllPairs (fun a b =>
                fle_sepWithBBox a.btr a.tr b.btr b.tr a.vm0 a.vm0 b.vm0 b.vm0 &&
                ((!(!Nat.ble b.idx (a.idx + 1) && !(Nat.beq a.idx 0 && Nat.beq b.idx (n - 1)))) ||
                  fle_sepWithBBox a.bes a.es b.bes b.es a.vm0 a.vm1 b.vm0 b.vm1) &&
                ((Nat.beq ((b.idx + 1) % n) a.idx) ||
                  fle_sepWithBBox a.btr a.tr b.bts b.ts a.vm0 a.vm0 b.vm0 b.vm1) &&
                ((Nat.beq ((a.idx + 1) % n) b.idx) ||
                  fle_sepWithBBox b.btr b.tr a.bts a.ts b.vm0 b.vm0 a.vm0 a.vm1)) tPoly
          | _, _ => false
      | _ => false
  | _, _, _ => false


def fle_checkHomotopyZ81920 (N_sub : ℕ) (V₀_z V₁_z : List (ℤ × ℤ × ℤ)) : Bool :=
  Nat.beq V₀_z.length V₁_z.length && Nat.ble 3 V₀_z.length &&
  let V₀_t2 := V₀_z.map (fun p => (2 * p.1, 2 * p.2.1, 2 * p.2.2))
  let V₁_t2 := V₁_z.map (fun p => (2 * p.1, 2 * p.2.1, 2 * p.2.2))
  if Nat.beq N_sub 1 then
    fle_checkIntervalT2 V₀_t2 V₁_t2 true
  else if Nat.beq N_sub 2 then
    let Vm_t2 := List.zipWith (fun p q => (p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2)) V₀_z V₁_z
    fle_checkIntervalT2 V₀_t2 Vm_t2 true && fle_checkIntervalT2 Vm_t2 V₁_t2 true
  else false


def fle_ribbonSepBig (S_pts : List (ℤ × ℤ × ℤ)) (gxi gyi : ℤ) : Bool :=
  let zRibBig : ℤ := 167772160
  let rRibBig : ℤ := 83886080
  let bS := fle_bboxOf S_pts
  fle_ltZ zRibBig bS.zlo || fle_ltZ bS.zhi (-zRibBig) ||
  let mgBigX : ℤ := 10485760 * gxi
  let mgBigY : ℤ := 10485760 * gyi
  let mbBigX : ℤ := -6474956800
  let mbBigY : ℤ := -2348810240
  let mgZ_x : ℤ := 80 * gxi
  let mgZ_y : ℤ := 80 * gyi
  let mbZ_x : ℤ := -49400
  let mbZ_y : ℤ := -17920
  let dx := mbZ_x - mgZ_x
  let dy := mbZ_y - mgZ_y
  let mx := (bS.xlo + bS.xhi) / 262144
  let my := (bS.ylo + bS.yhi) / 262144
  let dd := dx * dx + dy * dy
  let num := (mx - mgZ_x) * dx + (my - mgZ_y) * dy
  let (rx, ry) :=
    if fle_leZ num 0 then (mx - mgZ_x, my - mgZ_y)
    else if fle_leZ dd num then (mx - mbZ_x, my - mbZ_y)
    else
      let sc := fle_maxZ 1 (dd / 4096)
      ((dd * (mx - mgZ_x) - num * dx) / sc, (dd * (my - mgZ_y) - num * dy) / sc)
  ([(rx, ry), (-dy, dx), (dy, -dx), (dx, dy), (-dx, -dy),
    (1, 0), (-1, 0), (0, 1), (0, -1)]).any (fun w =>
    (!fle_eqZ w.1 0 || !fle_eqZ w.2 0) &&
    let d_max := fle_maxZ (w.1 * mgBigX + w.2 * mgBigY) (w.1 * mbBigX + w.2 * mbBigY)
    S_pts.all (fun q =>
      let sq := w.1 * q.1 + w.2 * q.2.1
      fle_ltZ d_max sq && fle_ltZ ((rRibBig * rRibBig) * (w.1 * w.1 + w.2 * w.2)) ((sq - d_max) * (sq - d_max))))


def fle_checkSlideSlotZ81920 (L₁_z L₂_z : List (ℤ × ℤ × ℤ)) (gxi gyi sgn : ℤ) : Bool :=
  (fle_eqZ sgn 1 || fle_eqZ sgn (-1)) &&
  fle_leZ 5120 ((2470 + 4 * gxi) * 4 + (896 + 4 * gyi) * 3) &&
  fle_leZ (gxi * gxi + gyi * gyi) (660 * 660) &&
  let p_ent := (80 * gxi, 80 * gyi, 12800 * sgn)
  let p_ext := (80 * gxi, 80 * gyi, -12800 * sgn)
  let V_z   := L₁_z ++ [p_ent, p_ext] ++ L₂_z
  let Vu0_z := L₁_z ++ fle_splicedBlkZ81920 0 gxi gyi sgn ++ L₂_z
  let Vaf_z := L₁_z ++ fle_splicedBlkZ81920 1 gxi gyi sgn ++ L₂_z
  match fle_cloneZ3List (V_z.map (fun p => (2 * p.1, 2 * p.2.1, 2 * p.2.2))) with
  | some Vt2 =>
      let Vu02 := Vu0_z.map (fun p => (2 * p.1, 2 * p.2.1, 2 * p.2.2))
      let Vaf2 := Vaf_z.map (fun p => (2 * p.1, 2 * p.2.1, 2 * p.2.2))
      fle_checkIntervalT2 Vt2 Vt2 true &&
      fle_checkIntervalT2 Vaf2 Vaf2 true &&
      fle_checkIntervalT2 Vu02 Vaf2 false &&
      let nV := Vt2.length
      let pos := L₁_z.length
      (List.range nV).all (fun k =>
        fle_ribbonSepBig (fle_mkCorner3Big Vt2 k) gxi gyi &&
        (Nat.beq k pos || fle_ribbonSepBig (fle_mkESeg2Big Vt2 k) gxi gyi))
  | none => false

def f10raAdd (a b : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)


def f10raSub (a b : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)


def f10raScale (c : ℤ) (a : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (c * a.1, c * a.2.1, c * a.2.2)


def f10raNeg (a : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (-a.1, -a.2.1, -a.2.2)


def f10raDot (a b : ℤ × ℤ × ℤ) : ℤ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2


def f10raCross (a b : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1,
   a.2.2 * b.1 - a.1 * b.2.2,
   a.1 * b.2.1 - a.2.1 * b.1)


def f10raSepOneDir (w : ℤ × ℤ × ℤ) (S₁ S₂ : List (ℤ × ℤ × ℤ)) : Bool :=
  match S₁ with
  | [] => true
  | p₀ :: ps =>
      let m : ℤ := (ps.map (f10raDot w)).foldr max (f10raDot w p₀)
      S₂.all (fun q => decide (m < f10raDot w q))


def f10raSepByBank (bank : List (ℤ × ℤ × ℤ)) (S₁ S₂ : List (ℤ × ℤ × ℤ)) : Bool :=
  bank.any (fun w => f10raSepOneDir w S₁ S₂ || f10raSepOneDir w S₂ S₁)


def f10raCov3 : List (ℤ × ℤ × ℤ) := [(1, 0, 0), (0, 1, 0), (0, 0, 1)]


def f10raCov7 : List (ℤ × ℤ × ℤ) :=
  [(1, 0, 0), (0, 1, 0), (0, 0, 1), (3, 2, 5), (2, -5, 0), (1, 2, 0), (1, -3, 0)]


def f10raCov14 : List (ℤ × ℤ × ℤ) := f10raCov7 ++ f10raCov7.map f10raNeg


def f10raEdgePts (Q : List (ℤ × ℤ × ℤ)) (k : ℕ) : List (ℤ × ℤ × ℤ) :=
  [Q.getD k (0, 0, 0), Q.getD ((k + 1) % Q.length) (0, 0, 0)]


def f10raCornerPts (D : ℤ) (Q : List (ℤ × ℤ × ℤ)) (k : ℕ) : List (ℤ × ℤ × ℤ) :=
  let qCurr := Q.getD k (0, 0, 0)
  [f10raAdd (f10raScale (D - 1) qCurr) (Q.getD ((k + Q.length - 1) % Q.length) (0, 0, 0)),
   f10raScale D qCurr,
   f10raAdd (f10raScale (D - 1) qCurr) (Q.getD ((k + 1) % Q.length) (0, 0, 0))]


def f10raTruncPts (D : ℤ) (Q : List (ℤ × ℤ × ℤ)) (k : ℕ) : List (ℤ × ℤ × ℤ) :=
  let qCurr := Q.getD k (0, 0, 0)
  let qNext := Q.getD ((k + 1) % Q.length) (0, 0, 0)
  [f10raAdd (f10raScale (D - 1) qCurr) qNext, f10raAdd qCurr (f10raScale (D - 1) qNext)]


def f10raCheckValidRadius (bank : List (ℤ × ℤ × ℤ)) (D : ℤ) (Q : List (ℤ × ℤ × ℤ)) : Bool :=
  let n := Q.length
  decide (3 ≤ n) &&
  let corners := (List.range n).map (fun i => (i, f10raCornerPts D Q i))
  let truncs := (List.range n).map (fun j => (j, f10raTruncPts D Q j))
  (corners.all (fun ci =>
    corners.all (fun cj =>
      !(decide (ci.1 < cj.1)) || f10raSepByBank bank ci.2 cj.2)) &&
  corners.all (fun ck =>
    truncs.all (fun tj =>
      (tj.1 == ck.1) || ((tj.1 + 1) % n == ck.1) || f10raSepByBank bank ck.2 tj.2)))


def f10raAvoidTorus28 (S : List (ℤ × ℤ × ℤ)) : Bool :=
  S.all (fun p => decide (16777216 < p.2.2)) ||
  S.all (fun p => decide (p.2.2 < -16777216)) ||
  S.all (fun p => decide (p.1 < -301989888)) ||
  S.all (fun p => decide (301989888 < p.1)) ||
  S.all (fun p => decide (436207616 < p.1 - p.2.1)) ||
  S.all (fun p => decide (436207616 < p.2.1 - p.1)) ||
  S.all (fun p => decide (-176160768 ≤ p.1 ∧ p.1 ≤ 176160768 ∧ -155189248 ≤ p.2.1 ∧ p.2.1 ≤ 155189248)) ||
  S.all (fun p => decide (-100663296 ≤ p.1 ∧ p.1 ≤ 100663296 ∧ -209715200 ≤ p.2.1 ∧ p.2.1 ≤ 209715200))


def f10raCheckSimple (Q : List (ℤ × ℤ × ℤ)) : Bool :=
  let n := Q.length
  decide (3 ≤ n) &&
  let edges := (List.range n).map (fun i =>
    (i, [Q.getD i (0, 0, 0), Q.getD ((i + 1) % n) (0, 0, 0)]))
  ((List.range n).all (fun i =>
    let q₀ := Q.getD i (0, 0, 0)
    let q₁ := Q.getD ((i + 1) % n) (0, 0, 0)
    let q₂ := Q.getD ((i + 2) % n) (0, 0, 0)
    (q₀ != q₁) &&
    ((f10raCross (f10raSub q₁ q₀) (f10raSub q₂ q₁) != (0, 0, 0)) ||
      decide (0 < f10raDot (f10raSub q₁ q₀) (f10raSub q₂ q₁)))) &&
  edges.all (fun ei =>
    edges.all (fun ej =>
      (ei.1 == ej.1) || ((ei.1 + 1) % n == ej.1) || ((ej.1 + 1) % n == ei.1) ||
        f10raSepByBank f10raCov7 ei.2 ej.2)))


def f10raApplyMove (Q : List (ℤ × ℤ × ℤ)) (mv : ℕ × (ℤ × ℤ × ℤ)) : List (ℤ × ℤ × ℤ) :=
  Q.take mv.1 ++ [Q.getD mv.1 (0, 0, 0), mv.2, Q.getD (mv.1 + 1) (0, 0, 0)] ++ Q.drop (mv.1 + 2)


def f10raCertifyMove (c28 : ℤ) (obs28 : List (List (ℤ × ℤ × ℤ))) (Q : List (ℤ × ℤ × ℤ))
    (mv : ℕ × (ℤ × ℤ × ℤ)) : Bool :=
  let ia := mv.1
  let qB := mv.2
  let n := Q.length
  decide (1 ≤ ia ∧ ia + 1 < n) &&
  let qPrev := Q.getD (ia - 1) (0, 0, 0)
  let qA := Q.getD ia (0, 0, 0)
  let qC := Q.getD (ia + 1) (0, 0, 0)
  let qNext := Q.getD ((ia + 2) % n) (0, 0, 0)
  let tri := [qA, qB, qC]
  let tri28 := [f10raScale c28 qA, f10raScale c28 qB, f10raScale c28 qC]
  let qEdges := (List.range n).map (fun j =>
    (j, [Q.getD j (0, 0, 0), Q.getD ((j + 1) % n) (0, 0, 0)]))
  ((f10raCross (f10raSub qB qA) (f10raSub qC qA) != (0, 0, 0)) &&
  (f10raCov14.any (fun w =>
    decide (f10raDot w qPrev < f10raDot w qA ∧ f10raDot w qA ≤ f10raDot w qB ∧ f10raDot w qA ≤ f10raDot w qC)) &&
  (f10raCov14.any (fun w =>
    decide (f10raDot w qNext < f10raDot w qC ∧ f10raDot w qC ≤ f10raDot w qA ∧ f10raDot w qC ≤ f10raDot w qB)) &&
  (qEdges.all (fun ej =>
    (ej.1 == ia - 1) || (ej.1 == ia) || (ej.1 == ia + 1) || f10raSepByBank f10raCov7 ej.2 tri) &&
  (f10raAvoidTorus28 tri28 && obs28.all (fun G => f10raSepByBank f10raCov7 tri28 G))))))


def f10raRot1 {α : Type} (L : List α) : List α :=
  match L with
  | [] => []
  | v :: vs => vs ++ [v]


def f10raGreenW0Q1024 : List (ℤ × ℤ × ℤ) :=
  (List.range 58).flatMap (fun i =>
    let v := frame10GreenQ1024.getD i (0, 0, 0)
    match i with
    | 8  => v :: [(-198, 563, -160), (-198, 563, 160)]
    | 49 => v :: [(-170, 611, 160), (-170, 611, -160)]
    | 57 => v :: [(643, -51, -160), (643, -51, 160)]
    | 14 => v :: [(253, -566, -160), (253, -566, 160)]
    | 44 => v :: [(112, -573, 160), (112, -573, -160)]
    | _  => [v])


def f10raQB10_4096 : List (ℤ × ℤ × ℤ) := frame10BlueQ64.map (f10raScale 64)


def f10raGAll28 : List (List (ℤ × ℤ × ℤ)) :=
  (List.range 58).map (fun j => (f10raEdgePts frame10GreenQ64 j).map (f10raScale 4194304)) ++
  (List.range 58).map (fun j => (f10raCornerPts 1024 frame10GreenQ64 j).map (f10raScale 4096))


def f10raMvsB2 : List (ℕ × (ℤ × ℤ × ℤ)) :=
  [(1, (-2476, -888, -640)), (2, (-2464, -904, 640))]


def f10raQB_exp2 : List (ℤ × ℤ × ℤ) := f10raMvsB2.foldl f10raApplyMove f10raQB10_4096

def f10raQB_sub1 : List (ℤ × ℤ × ℤ) := f10raApplyMove f10raQB_exp2 (2, (-2470, -896, 0))

def f10raQB_sub2 : List (ℤ × ℤ × ℤ) := f10raApplyMove f10raQB_sub1 (2, (-2473, -892, -320))

def f10raQB_sub3 : List (ℤ × ℤ × ℤ) := f10raApplyMove f10raQB_sub2 (4, (-2467, -900, 320))


def f10raBvtAll28 : List (List (ℤ × ℤ × ℤ)) :=
  (List.range 28).map (fun j => (f10raEdgePts frame10BlueVtQ4096 j).map (f10raScale 65536)) ++
  (List.range 28).map (fun j => f10raCornerPts 65536 frame10BlueVtQ4096 j)


def f10raMvsG8 : List (ℕ × (ℤ × ℤ × ℤ)) :=
  [(49, (-170, 611, 160)), (50, (-170, 611, -160)),
   (44, (112, -573, 160)), (45, (112, -573, -160)),
   (14, (253, -566, -160)), (15, (253, -566, 160)),
   (8, (-198, 563, -160)), (9, (-198, 563, 160))]


def f10raQG_after8 : List (ℤ × ℤ × ℤ) := f10raMvsG8.foldl f10raApplyMove frame10GreenQ1024

def f10raQG_rot1 : List (ℤ × ℤ × ℤ) := f10raRot1 f10raQG_after8


def f10raMvsG2 : List (ℕ × (ℤ × ℤ × ℤ)) :=
  [(64, (643, -51, -160)), (65, (643, -51, 160))]


def f10raQG_after10 : List (ℤ × ℤ × ℤ) := f10raMvsG2.foldl f10raApplyMove f10raQG_rot1

noncomputable def uturnHalfTan (x y : ℝ) : ℝ :=
  y / (Real.sqrt (x ^ 2 + y ^ 2) + x)


noncomputable def uturn78U (s : ℝ) : ℝ :=
  let ε₀ : ℝ := 1 / 65536
  (-(7 / 8 : ℝ)) + (63 / 16 : ℝ) * ((s - 1) - smoothAbs ε₀ (s - 1)) -
    (63 / 16 : ℝ) * ((s - 2) + smoothAbs ε₀ (s - 2))


noncomputable def uturn78V (s : ℝ) : ℝ :=
  let ε₀ : ℝ := 1 / 65536
  (-(3 / 4 : ℝ)) + (3 / 4 : ℝ) * ((s - 1) + smoothAbs ε₀ (s - 1)) -
    (3 / 4 : ℝ) * ((s - 2) + smoothAbs ε₀ (s - 2))


noncomputable def eqRibbonX1 (gx gy r_G r_B v : ℝ) : ℝ :=
  let M_G0 := BraidClosure.mkR3 gx gy 0
  let M_B0 := q4096ToR3 (-2470, -896, 0)
  let f₁ := -BraidClosure.mkR3 (4 / 5) (3 / 5) 0
  let L₁_coord := inner ℝ (M_B0 - M_G0) f₁
  let τ := symmStep ((v + 9 / 16) / (9 / 8))
  (1 - τ) * (8 * r_G * (v + 3 / 4)) + τ * (L₁_coord - r_B / 4 + r_B * (v - 3 / 4))

noncomputable def s2RndYLim (r_tube : ℝ) : ℝ :=
  (30 - s2RndS47At r_tube (193 * s2RndQ)) / 64


def s2RndActEnv (r_tube : ℝ) : Set R3 :=
  {p : R3 |
    p ∈ slide2SafeShell ∧
    ((0 ≤ p 2 ∧ p 2 < 1 / 8) ∨
     (p 2 = 1 / 8 ∧ 43 / 64 ≤ p 0 ∧ |p 1| < s2RndYLim r_tube))}

def f10mQ0 : List BsPt3 :=
  frame10BlueVtQ4096.map (fun q => (4 * q.1, 4 * q.2.1, 4 * q.2.2))


def f10mQ1 : List BsPt3 :=
  List.zipWith (fun q m => (4 * q.1 + m.1, 4 * q.2.1 + m.2.1, 4 * q.2.2 + m.2.2))
    frame10BlueVtQ4096 blueMiterInt5


def f10mScalePt (c : ℤ) (p : BsPt3) : BsPt3 :=
  (c * p.1, c * p.2.1, c * p.2.2)


def f10mAddPt (p q : BsPt3) : BsPt3 :=
  (p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2)


def f10mSweptEdgePts (i : ℕ) : List BsPt3 :=
  let q0_i := f10mQ0.getD (i % 28) (0, 0, 0)
  let q0_j := f10mQ0.getD ((i + 1) % 28) (0, 0, 0)
  let q1_i := f10mQ1.getD (i % 28) (0, 0, 0)
  let q1_j := f10mQ1.getD ((i + 1) % 28) (0, 0, 0)
  [f10mScalePt 65536 q0_i, f10mScalePt 65536 q0_j,
   f10mScalePt 65536 q1_i, f10mScalePt 65536 q1_j]


def f10mSweptCornerPts (k : ℕ) : List BsPt3 :=
  let kp := (k + 27) % 28
  let kc := k % 28
  let kn := (k + 1) % 28
  let q0_p := f10mQ0.getD kp (0, 0, 0)
  let q0_c := f10mQ0.getD kc (0, 0, 0)
  let q0_n := f10mQ0.getD kn (0, 0, 0)
  let q1_p := f10mQ1.getD kp (0, 0, 0)
  let q1_c := f10mQ1.getD kc (0, 0, 0)
  let q1_n := f10mQ1.getD kn (0, 0, 0)
  [f10mAddPt (f10mScalePt 65535 q0_c) q0_p,
   f10mScalePt 65536 q0_c,
   f10mAddPt (f10mScalePt 65535 q0_c) q0_n,
   f10mAddPt (f10mScalePt 65535 q1_c) q1_p,
   f10mScalePt 65536 q1_c,
   f10mAddPt (f10mScalePt 65535 q1_c) q1_n]


def f10mAvoidsTorusZ (pts : List BsPt3) : Bool :=
  let z_lim : ℤ := 67108864
  let r_in  : ℤ := 939524096
  let r_out : ℤ := 1207959552
  pts.all (fun p => decide (z_lim < p.2.2)) ||
  pts.all (fun p => decide (p.2.2 < -z_lim)) ||
  pts.all (fun p => decide (p.1 < -r_out)) ||
  pts.all (fun p => decide (p.1 * p.1 + p.2.1 * p.2.1 < r_in * r_in))


def f10mAllSweptAvoidBool : Bool :=
  (List.range 28).all (fun i => f10mAvoidsTorusZ (f10mSweptEdgePts i)) &&
  (List.range 28).all (fun k => f10mAvoidsTorusZ (f10mSweptCornerPts k))

def bmpsAdd (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 + b.1, a.2 + b.2)


def bmpsSub (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 - b.1, a.2 - b.2)


def bmpsScale (c : ℤ) (a : ℤ × ℤ) : ℤ × ℤ := (c * a.1, c * a.2)


def bmpsDot (w p : ℤ × ℤ) : ℤ := w.1 * p.1 + w.2 * p.2


def bmpsQ0 : List (ℤ × ℤ) :=
  frame10BlueVtQ4096.map (fun q => (4 * q.1, 4 * q.2.1))


def bmpsQ1 : List (ℤ × ℤ) :=
  List.zipWith (fun q m => (4 * q.1 + m.1, 4 * q.2.1 + m.2.1))
    frame10BlueVtQ4096 blueMiterInt5


def bmpsBankSep : List (ℤ × ℤ) := [(-1, 4), (1, 0)]


def bmpsBankFwd : List (ℤ × ℤ) := [(1, -3), (-1, -1), (0, 1)]


def bmpsSweptEdgePts (i : ℕ) : List (ℤ × ℤ) :=
  let ip := (i + 1) % 28
  [bmpsScale 65536 (bmpsQ0.getD i (0, 0)),
   bmpsScale 65536 (bmpsQ0.getD ip (0, 0)),
   bmpsScale 65536 (bmpsQ1.getD i (0, 0)),
   bmpsScale 65536 (bmpsQ1.getD ip (0, 0))]


def bmpsSweptCornerPts (k : ℕ) : List (ℤ × ℤ) :=
  let km := (k + 27) % 28
  let kp := (k + 1) % 28
  [bmpsAdd (bmpsScale 65535 (bmpsQ0.getD k (0, 0))) (bmpsQ0.getD km (0, 0)),
   bmpsScale 65536 (bmpsQ0.getD k (0, 0)),
   bmpsAdd (bmpsScale 65535 (bmpsQ0.getD k (0, 0))) (bmpsQ0.getD kp (0, 0)),
   bmpsAdd (bmpsScale 65535 (bmpsQ1.getD k (0, 0))) (bmpsQ1.getD km (0, 0)),
   bmpsScale 65536 (bmpsQ1.getD k (0, 0)),
   bmpsAdd (bmpsScale 65535 (bmpsQ1.getD k (0, 0))) (bmpsQ1.getD kp (0, 0))]


def bmpsSepOneDir (w : ℤ × ℤ) (S₁ S₂ : List (ℤ × ℤ)) : Bool :=
  match S₁ with
  | [] => false
  | p₀ :: ps =>
      let m : ℤ := (ps.map (bmpsDot w)).foldr max (bmpsDot w p₀)
      S₂.all (fun q => decide (m < bmpsDot w q))


def bmpsSepByBank (bank : List (ℤ × ℤ)) (S₁ S₂ : List (ℤ × ℤ)) : Bool :=
  bank.any (fun w => bmpsSepOneDir w S₁ S₂ || bmpsSepOneDir w S₂ S₁)


def bmpsFwdTurnOk (i : ℕ) : Bool :=
  let i1 := (i + 1) % 28
  let i2 := (i + 2) % 28
  let v0_in := bmpsSub (bmpsQ0.getD i1 (0, 0)) (bmpsQ0.getD i (0, 0))
  let v0_out := bmpsSub (bmpsQ0.getD i2 (0, 0)) (bmpsQ0.getD i1 (0, 0))
  let v1_in := bmpsSub (bmpsQ1.getD i1 (0, 0)) (bmpsQ1.getD i (0, 0))
  let v1_out := bmpsSub (bmpsQ1.getD i2 (0, 0)) (bmpsQ1.getD i1 (0, 0))
  bmpsBankFwd.any (fun w =>
    decide (0 < bmpsDot w v0_in ∧ 0 < bmpsDot w v0_out ∧
            0 < bmpsDot w v1_in ∧ 0 < bmpsDot w v1_out))


def bmpsCheckAll : Bool :=
  let corners := (List.range 28).map (fun i => (i, bmpsSweptCornerPts i))
  let edges := (List.range 28).map (fun i => (i, bmpsSweptEdgePts i))
  corners.all (fun ci =>
    corners.all (fun cj =>
      !(decide (ci.1 < cj.1)) || bmpsSepByBank bmpsBankSep ci.2 cj.2)) &&
  corners.all (fun ck =>
    edges.all (fun ej =>
      (ej.1 == ck.1) || ((ej.1 + 1) % 28 == ck.1) ||
        bmpsSepByBank bmpsBankSep ck.2 ej.2)) &&
  edges.all (fun ei =>
    edges.all (fun ej =>
      !(decide (ei.1 < ej.1)) || ((ei.1 + 1) % 28 == ej.1) || ((ej.1 + 1) % 28 == ei.1) ||
        bmpsSepByBank bmpsBankSep ei.2 ej.2)) &&
  (List.range 28).all bmpsFwdTurnOk

def opfb_picV0VertsZ3 : List (ℤ × ℤ × ℤ) :=
  piccirilloOrthoZ3.map (fun q => (4 * q.1, 4 * q.2.1, q.2.2))


def opfb_picV0ToV4Moves : List Z3DeltaMove :=
  [.expand 0 (-40, 58, 10), .expand 1 (-40, 54, 510), .expand 1 (-4, 60, 11), .expand 2 (-4, 268, 14), .expand 3 (316, 268, 19),
   .expand 4 (316, -4, 26), .expand 5 (64, -4, 35), .contract 1, .contract 6, .expand 0 (-4, 60, 0),
   .contract 2, .expand 1 (-4, 268, 0), .contract 3, .expand 2 (316, 268, 0), .contract 4,
   .expand 3 (316, -4, 0), .contract 5, .expand 4 (64, -4, 0), .contract 6, .expand 113 (-40, 58, 20),
   .expand 114 (-40, 54, 520), .expand 114 (-8, 52, 21), .expand 115 (-8, -8, 24), .expand 116 (320, -8, 29), .expand 117 (320, 272, 36),
   .expand 118 (-8, 272, 45), .expand 119 (-8, 59, 56), .expand 120 (80, 59, 69), .contract 114, .contract 121,
   .expand 113 (-8, 52, 0), .contract 115, .expand 114 (-8, -8, 0), .contract 116, .expand 115 (320, -8, 0),
   .contract 117, .expand 116 (320, 272, 0), .contract 118, .expand 117 (-8, 272, 0), .contract 119,
   .expand 118 (-8, 59, 0), .contract 120, .expand 119 (80, 59, 0), .contract 121, .expand 53 (-40, 58, 30),
   .expand 54 (-40, 54, 530), .expand 54 (96, 58, 31), .expand 55 (-12, 58, 34), .expand 56 (-12, 276, 39), .expand 57 (324, 276, 46),
   .expand 58 (324, -12, 55), .expand 59 (-12, -12, 66), .expand 60 (-12, 53, 79), .expand 61 (96, 53, 94), .contract 54,
   .contract 62, .expand 53 (96, 58, 0), .contract 55, .expand 54 (-12, 58, 0), .contract 56,
   .expand 55 (-12, 276, 0), .contract 57, .expand 56 (324, 276, 0), .contract 58, .expand 57 (324, -12, 0),
   .contract 59, .expand 58 (-12, -12, 0), .contract 60, .expand 59 (-12, 53, 0), .contract 61,
   .expand 60 (96, 53, 0), .contract 62, .expand 193 (-40, 58, 40), .expand 194 (-40, 54, 540), .expand 194 (208, 55, 41),
   .expand 195 (-16, 55, 44), .expand 196 (-16, -16, 49), .expand 197 (328, -16, 56), .expand 198 (328, 280, 65), .expand 199 (-16, 280, 76),
   .expand 200 (-16, 57, 89), .expand 201 (100, 57, 104), .contract 194, .contract 202, .expand 193 (208, 55, 0),
   .contract 195, .expand 194 (-16, 55, 0), .contract 196, .expand 195 (-16, -16, 0), .contract 197,
   .expand 196 (328, -16, 0), .contract 198, .expand 197 (328, 280, 0), .contract 199, .expand 198 (-16, 280, 0),
   .contract 200, .expand 199 (-16, 57, 0), .contract 201, .expand 200 (100, 57, 0), .contract 202]


def opfb_picV4VertsZ3 : List (ℤ × ℤ × ℤ) :=
  [(64, 60, 0), (-4, 60, 0), (-4, 268, 0), (316, 268, 0), (316, -4, 0), (64, -4, 0), (64, 48, 0), (76, 48, 1),
   (84, 48, 1), (92, 48, 1), (100, 48, 1), (220, 48, 0), (228, 48, 0), (236, 48, 0), (244, 48, 0), (256, 48, 0),
   (256, 60, 1), (256, 68, 1), (256, 76, 1), (256, 84, 1), (256, 96, 0), (268, 96, 0), (276, 96, 0), (288, 96, 0),
   (288, 124, 0), (288, 132, 0), (288, 160, 0), (212, 160, 1), (204, 160, 1), (196, 160, 1), (188, 160, 1), (180, 160, 1),
   (172, 160, 1), (164, 160, 1), (156, 160, 1), (128, 160, 0), (128, 172, 0), (128, 180, 0), (128, 188, 0), (128, 196, 0),
   (128, 224, 0), (96, 224, 0), (96, 212, 1), (96, 204, 1), (96, 196, 1), (96, 188, 1), (96, 116, 1), (96, 108, 1),
   (96, 100, 0), (96, 92, 0), (96, 84, 0), (96, 76, 0), (96, 68, 0), (96, 60, 0), (96, 58, 0), (-12, 58, 0),
   (-12, 276, 0), (324, 276, 0), (324, -12, 0), (-12, -12, 0), (-12, 53, 0), (96, 53, 0), (96, 52, 0), (96, 44, 0),
   (96, 32, 0), (220, 32, 0), (228, 32, 0), (240, 32, 0), (240, 44, 1), (240, 52, 1), (240, 60, 1), (240, 68, 1),
   (240, 80, 0), (252, 80, 0), (260, 80, 0), (268, 80, 0), (276, 80, 0), (304, 80, 0), (304, 128, 0), (292, 128, 1),
   (284, 128, 1), (276, 128, 1), (268, 128, 1), (212, 128, 1), (204, 128, 1), (196, 128, 1), (188, 128, 1), (180, 128, 0),
   (172, 128, 0), (164, 128, 0), (156, 128, 0), (144, 128, 0), (144, 144, 0), (156, 144, 1), (164, 144, 1), (172, 144, 1),
   (180, 144, 1), (188, 144, 1), (196, 144, 1), (204, 144, 1), (212, 144, 1), (272, 144, 0), (272, 132, 0), (272, 124, 0),
   (272, 100, 1), (272, 92, 1), (272, 84, 1), (272, 76, 1), (272, 64, 0), (260, 64, 0), (252, 64, 0), (244, 64, 0),
   (236, 64, 0), (224, 64, 0), (224, 52, 1), (224, 44, 1), (224, 36, 1), (224, 28, 1), (224, 16, 0), (80, 16, 0),
   (80, 44, 0), (80, 52, 0), (-8, 52, 0), (-8, -8, 0), (320, -8, 0), (320, 272, 0), (-8, 272, 0), (-8, 59, 0),
   (80, 59, 0), (80, 60, 0), (80, 68, 0), (80, 76, 0), (80, 84, 0), (80, 92, 0), (80, 100, 0), (80, 108, 1),
   (80, 116, 1), (80, 188, 1), (80, 196, 1), (80, 204, 1), (80, 212, 1), (80, 240, 0), (160, 240, 0), (160, 196, 0),
   (160, 188, 0), (160, 180, 0), (160, 172, 0), (160, 164, 0), (160, 156, 0), (160, 148, 0), (160, 140, 0), (160, 132, 1),
   (160, 124, 1), (160, 116, 0), (160, 108, 0), (160, 96, 0), (100, 96, 1), (92, 96, 1), (84, 96, 1), (76, 96, 1),
   (68, 96, 1), (60, 96, 1), (48, 96, 0), (48, 108, 1), (48, 116, 1), (48, 188, 1), (48, 196, 1), (48, 208, 0),
   (60, 208, 0), (68, 208, 0), (76, 208, 0), (84, 208, 0), (92, 208, 0), (100, 208, 0), (112, 208, 0), (112, 196, 0),
   (112, 188, 0), (112, 176, 0), (124, 176, 1), (132, 176, 1), (156, 176, 1), (164, 176, 1), (172, 176, 1), (180, 176, 1),
   (188, 176, 1), (196, 176, 1), (208, 176, 0), (208, 164, 0), (208, 156, 0), (208, 148, 0), (208, 140, 0), (208, 132, 0),
   (208, 124, 0), (208, 64, 0), (208, 55, 0), (-16, 55, 0), (-16, -16, 0), (328, -16, 0), (328, 280, 0), (-16, 280, 0),
   (-16, 57, 0), (100, 57, 0), (100, 64, 1), (92, 64, 1), (84, 64, 1), (76, 64, 1), (68, 64, 1), (60, 64, 1),
   (16, 64, 0), (16, 112, 0), (28, 112, 0), (36, 112, 0), (44, 112, 0), (52, 112, 0), (60, 112, 0), (68, 112, 0),
   (76, 112, 0), (84, 112, 0), (92, 112, 0), (100, 112, 0), (156, 112, 1), (164, 112, 1), (172, 112, 1), (180, 112, 1),
   (192, 112, 0), (192, 124, 0), (192, 132, 0), (192, 140, 0), (192, 148, 0), (192, 156, 0), (192, 164, 0), (192, 172, 0),
   (192, 180, 0), (192, 192, 0), (180, 192, 1), (172, 192, 1), (164, 192, 1), (156, 192, 1), (132, 192, 1), (124, 192, 1),
   (116, 192, 1), (108, 192, 1), (100, 192, 0), (92, 192, 0), (84, 192, 0), (76, 192, 0), (68, 192, 0), (60, 192, 0),
   (52, 192, 0), (44, 192, 0), (32, 192, 0), (32, 116, 1), (32, 108, 1), (32, 80, 0), (60, 80, 1), (68, 80, 1),
   (76, 80, 1), (84, 80, 1), (92, 80, 1), (100, 80, 1), (176, 80, 0), (176, 108, 0), (176, 116, 0), (176, 124, 1),
   (176, 132, 1), (176, 140, 0), (176, 148, 0), (176, 156, 0), (176, 164, 0), (176, 172, 0), (176, 180, 0), (176, 188, 0),
   (176, 196, 0), (176, 256, 0), (64, 256, 0), (64, 212, 1), (64, 204, 1), (64, 196, 1), (64, 188, 1), (64, 116, 1),
   (64, 108, 1), (64, 100, 0), (64, 92, 0), (64, 84, 0), (64, 76, 0), (64, 68, 0)]


def opfb_v4TauFloor : List ℕ :=
  [7, 9, 11, 13, 16, 18, 21, 24, 27, 29, 31, 33, 36, 38, 42, 44, 46, 48, 50, 52,
   62, 65, 68, 70, 73, 75, 79, 81, 83, 85, 87, 89, 93, 95, 97, 99, 102, 104, 106, 109,
   111, 114, 116, 120, 129, 131, 133, 135, 137, 139, 143, 145, 147, 149, 151, 153, 156, 158, 160, 163,
   165, 168, 170, 172, 175, 178, 180, 182, 184, 187, 189, 191, 202, 204, 206, 210, 212, 214, 216, 218,
   220, 222, 225, 227, 229, 231, 234, 236, 238, 240, 242, 244, 246, 248, 251, 254, 256, 258, 261, 263,
   265, 267, 269, 271, 275, 277, 279, 281, 283, 285]


noncomputable def opfb_v4Tau (k : ℤ) : ℝ :=
  let q : ℤ := (k - 1) / 110
  let r : ℕ := ((k - 1) % 110).toNat
  (opfb_v4TauFloor.getD r 0 : ℝ) + 1 / 2 + (q : ℝ) * 286


noncomputable def opfb_unifSubdivVerts (V : List R3) (M : ℕ) : List R3 :=
  List.ofFn (fun m : Fin (M * V.length) => plCurve V ((m.val : ℝ) / (M : ℝ)))


def opfb_edgesV4 : List (ℕ × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × ℕ) :=
  (List.range 286).map (fun k =>
    (k,
     opfb_picV4VertsZ3.getD k (0, 0, 0),
     opfb_picV4VertsZ3.getD ((k + 1) % 286) (0, 0, 0),
     ((List.range 110).find? (fun i => opfb_v4TauFloor.getD i 0 == k)).getD 999))


def opfb_v4EdgesNonDegTurnCert : Bool :=
  (List.range 286).all (fun k =>
    let p := opfb_picV4VertsZ3.getD k (0, 0, 0)
    let q := opfb_picV4VertsZ3.getD ((k + 1) % 286) (0, 0, 0)
    let r := opfb_picV4VertsZ3.getD ((k + 2) % 286) (0, 0, 0)
    ((p.1 != q.1) || (p.2.1 != q.2.1)) &&
    decide (0 ≤ (q.1 - p.1) * (r.1 - q.1) + (q.2.1 - p.2.1) * (r.2.1 - q.2.1)))


def opfb_z3Seg1DDisj (a₁ b₁ a₂ b₂ : ℤ) : Bool :=
  (decide (a₁ < a₂) && decide (a₁ < b₂) && decide (b₁ < a₂) && decide (b₁ < b₂)) ||
  (decide (a₂ < a₁) && decide (a₂ < b₁) && decide (b₂ < a₁) && decide (b₂ < b₁))


def opfb_z3Seg2DBboxDisj (p₁ q₁ p₂ q₂ : ℤ × ℤ × ℤ) : Bool :=
  opfb_z3Seg1DDisj p₁.1 q₁.1 p₂.1 q₂.1 || opfb_z3Seg1DDisj p₁.2.1 q₁.2.1 p₂.2.1 q₂.2.1


def opfb_v4PairOk (e₁ e₂ : ℕ × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × ℕ) : Bool :=
  let k₁ := e₁.1; let p₁ := e₁.2.1; let q₁ := e₁.2.2.1; let idx₁ := e₁.2.2.2
  let k₂ := e₂.1; let p₂ := e₂.2.1; let q₂ := e₂.2.2.1; let idx₂ := e₂.2.2.2
  (k₁ == k₂) ||
  ((k₁ + 1) % 286 == k₂) ||
  ((k₂ + 1) % 286 == k₁) ||
  opfb_z3Seg2DBboxDisj p₁ q₁ p₂ q₂ ||
  ((p₁.1 + q₁.1 == p₂.1 + q₂.1) &&
   (p₁.2.1 + q₁.2.1 == p₂.2.1 + q₂.2.1) &&
   ((q₁.1 - p₁.1) * (q₂.2.1 - p₂.2.1) - (q₁.2.1 - p₁.2.1) * (q₂.1 - p₂.1) != 0) &&
   decide (idx₁ < 110) && (opfb_v4TauFloor.getD idx₁ 0 == k₁) &&
   decide (idx₂ < 110) && (opfb_v4TauFloor.getD idx₂ 0 == k₂))


def opfb_v4AllPairsCert : Bool :=
  opfb_edgesV4.all (fun e₁ => opfb_edgesV4.all (fun e₂ => opfb_v4PairOk e₁ e₂))


def opfb_v4CrossingOk (r : ℕ) : Bool :=
  let c := piccirilloDiagram.getD r (0, 0, 0, 0, false)
  let o_arc := crossingOverIn c
  let ku := opfb_v4TauFloor.getD (c.1 - 1) 0
  let ko := opfb_v4TauFloor.getD (o_arc - 1) 0
  let pu := opfb_picV4VertsZ3.getD ku (0, 0, 0)
  let qu := opfb_picV4VertsZ3.getD ((ku + 1) % 286) (0, 0, 0)
  let po := opfb_picV4VertsZ3.getD ko (0, 0, 0)
  let qo := opfb_picV4VertsZ3.getD ((ko + 1) % 286) (0, 0, 0)
  let detZ : ℤ := (qo.1 - po.1) * (qu.2.1 - pu.2.1) - (qo.2.1 - po.2.1) * (qu.1 - pu.1)
  decide (1 ≤ c.1) && decide (c.1 ≤ 110) &&
  decide (1 ≤ o_arc) && decide (o_arc ≤ 110) &&
  decide (ku < 286) && decide (ko < 286) &&
  (pu.1 + qu.1 == po.1 + qo.1) &&
  (pu.2.1 + qu.2.1 == po.2.1 + qo.2.1) &&
  decide (pu.2.2 + qu.2.2 < po.2.2 + qo.2.2) &&
  (if crossingIsPos c then decide (0 < detZ) else decide (detZ < 0)) &&
  (List.range 55).all (fun r' =>
    (r' == r) ||
    (let c' := piccirilloDiagram.getD r' (0, 0, 0, 0, false)
     let ku' := opfb_v4TauFloor.getD (c'.1 - 1) 0
     let pu' := opfb_picV4VertsZ3.getD ku' (0, 0, 0)
     let qu' := opfb_picV4VertsZ3.getD ((ku' + 1) % 286) (0, 0, 0)
     (pu.1 + qu.1 != pu'.1 + qu'.1) || (pu.2.1 + qu.2.1 != pu'.2.1 + qu'.2.1)))


def opfb_v4CrossingsCert : Bool :=
  (List.range 55).all opfb_v4CrossingOk


def opfb_picDiagCert : Bool :=
  ((List.range 55).all (fun r =>
    let c := piccirilloDiagram.getD r (0, 0, 0, 0, false)
    let o_arc := crossingOverIn c
    decide (1 ≤ c.1) && decide (c.1 ≤ 110) &&
    decide (1 ≤ o_arc) && decide (o_arc ≤ 110) &&
    (List.range 55).all (fun r₂ =>
      c.1 != crossingOverIn (piccirilloDiagram.getD r₂ (0, 0, 0, 0, false))))) &&
  ((List.range 110).all (fun idx =>
    let a := idx + 1
    (List.range 55).any (fun r =>
      let c := piccirilloDiagram.getD r (0, 0, 0, 0, false)
      (a == c.1) || (a == crossingOverIn c))))

def picPortStepVert (tc : PicTargetCounts) (p : ℕ) : PicSkelVert :=
  let a := (diagramAllArcsFlat piccirilloDiagram).getD p 0
  let ch := picArcVertIDs tc a
  let dirCh := if refPortIn piccirilloDiagram p then ch.reverse else ch
  dirCh.getD 1 (PicSkelVert.crossing ⟨0, by decide⟩)


def picPortOtherCrossing (p : ℕ) : Fin 55 :=
  let a := (diagramAllArcsFlat piccirilloDiagram).getD p 0
  if refPortIn piccirilloDiagram p then picArcStartCrossing a else picArcEndCrossing a


def picWitnessPorts (h : Fin 57) : List ℕ :=
  match h.val with
  |  2 => [90, 205]
  |  3 => [90, 102, 73]
  |  4 => [90, 102, 73, 1]
  |  5 => [90, 205, 192]
  |  6 => [143, 133, 7]
  |  7 => [143, 133, 174]
  |  8 => [143, 133]
  |  9 => [143, 133]
  | 10 => [143, 22, 10]
  | 11 => [143, 22]
  | 12 => [143, 22]
  | 13 => [143, 22, 10]
  | 14 => [143, 22, 10, 121, 183]
  | 15 => [143, 22, 10, 121, 183]
  | 16 => [143, 22, 10, 121, 183, 161]
  | 17 => [143, 22, 10, 121, 183, 13]
  | 18 => [143]
  | 19 => [143, 16]
  | 20 => [143, 16]
  | 21 => [143]
  | 22 => [143, 22, 10, 33, 203]
  | 23 => [143, 22, 10, 33]
  | 24 => [143, 22, 10, 121, 86]
  | 25 => [143, 133, 7, 148, 44]
  | 26 => [143, 22, 10, 121, 86, 199]
  | 27 => [90, 102, 178, 217, 93]
  | 28 => [143, 22, 125]
  | 29 => [143, 16, 36]
  | 30 => [90, 102, 178, 217, 61, 159]
  | 31 => [90, 102, 178, 217, 93, 51]
  | 32 => [143, 22, 10, 121, 183, 161]
  | 33 => [143, 22, 10, 121]
  | 34 => [143, 22, 125, 139]
  | 35 => [143, 133, 7, 148]
  | 36 => [90, 102, 178, 217, 93]
  | 37 => [143, 16, 36, 53]
  | 38 => [143, 16, 116]
  | 39 => [90, 102]
  | 40 => [90, 102, 178]
  | 41 => [90, 102, 178, 217]
  | 42 => [90, 102, 178, 217]
  | 43 => [90, 102, 178, 217, 61]
  | 44 => [143, 16, 116, 114]
  | 45 => [90, 145, 191, 67]
  | 46 => [90, 145, 191]
  | 47 => [90]
  | 48 => [90, 205, 192, 96]
  | 49 => [143, 133, 7, 148, 214]
  | 50 => [143, 22, 10, 121]
  | 51 => [90]
  | 52 => [143, 22, 208]
  | 53 => [90, 102]
  | 54 => [90, 145]
  | 55 => [90, 145, 191]
  | 56 => [90, 205]
  | _  => []


noncomputable def picPortRayVec (V : List R3) (τ : ℤ → ℝ) (r : Fin 55) (j : ℕ) : ℝ × ℝ :=
  let c := piccirilloDiagram[r.val]'r.isLt
  let u := τ (c.1 : ℤ)
  let o := τ (crossingOverIn c : ℤ)
  let vu := deriv (projXY ∘ plCurve V) u
  let vo := deriv (projXY ∘ plCurve V) o
  match j % 4 with
  | 0 => -vu
  | 1 => if crossingIsPos c then vo else -vo
  | 2 => vu
  | _ => if crossingIsPos c then -vo else vo

def fbs_BBoxSub (b₁ b₂ : fle_BBox3) : Prop :=
  b₂.xlo ≤ b₁.xlo ∧ b₁.xhi ≤ b₂.xhi ∧
  b₂.ylo ≤ b₁.ylo ∧ b₁.yhi ≤ b₂.yhi ∧
  b₂.zlo ≤ b₁.zlo ∧ b₁.zhi ≤ b₂.zhi


def fbs_bvhLeafPairs {α : Type} : fle_BVH α → List (fle_BBox3 × α)
  | fle_BVH.empty      => []
  | fle_BVH.leaf b a   => [(b, a)]
  | fle_BVH.node _ l r => fbs_bvhLeafPairs l ++ fbs_bvhLeafPairs r


def fbs_BoxConsistent {α : Type} : fle_BVH α → Prop
  | fle_BVH.empty      => True
  | fle_BVH.leaf _ _   => True
  | fle_BVH.node b l r =>
      fbs_BoxConsistent l ∧ fbs_BoxConsistent r ∧
      fbs_BBoxSub (fle_bvhBox l) b ∧ fbs_BBoxSub (fle_bvhBox r) b

noncomputable def g12ep_bSlabTrisUnion : Set R3 :=
  convexHull ℝ ({q1024ToR3 (-619, -222, -160), q1024ToR3 (-618, -223, -108), q1024ToR3 (-616, -226, 160)} : Set R3) ∪
  convexHull ℝ ({q1024ToR3 (-618, -223, -108), q1024ToR3 (-617, -225, 108), q1024ToR3 (-616, -226, 160)} : Set R3) ∪
  convexHull ℝ ({q1024ToR3 (-618, -223, -108), q1024ToR3 (300, 300, -108), q1024ToR3 (-617, -225, 108)} : Set R3) ∪
  convexHull ℝ ({q1024ToR3 (300, 300, -108), q1024ToR3 (300, 300, 108), q1024ToR3 (-617, -225, 108)} : Set R3)


def g12ep_cov23 : List (ℤ × ℤ × ℤ) :=
  [(1, 0, 0), (0, 1, 0), (0, 0, 1), (10, 7, -2), (1, -2, 4), (9, -11, 0),
   (5, 9, 0), (16, 5, -2), (4, -16, 1), (7, -1, 2), (1, 10, -1), (5, 4, -4),
   (9, -5, 0), (4, -11, 0), (2, 13, 0), (17, -8, 0), (6, -11, 0), (5, 1, 1),
   (21, 32, -25), (1, -8, 0), (2, 0, 1), (0, 1, -2), (11, 9, 0)]


def g12ep_rayBank3 : List (ℤ × ℤ × ℤ) :=
  [(-1, 2, -4), (0, 1, 6), (1, -1, -1)]


def g12ep_avoidTorus28 (S : List (ℤ × ℤ × ℤ)) : Bool :=
  S.all (fun p => decide (16777216 < p.2.2)) ||
  S.all (fun p => decide (p.2.2 < -16777216)) ||
  S.all (fun p => decide (p.1 < -301989888)) ||
  S.all (fun p => decide (301989888 < p.1)) ||
  S.all (fun p => decide (p.2.1 < -301989888)) ||
  S.all (fun p => decide (301989888 < p.2.1)) ||
  S.all (fun p => decide (436207616 < p.1 - p.2.1)) ||
  S.all (fun p => decide (436207616 < p.2.1 - p.1)) ||
  S.all (fun p => decide (-162529280 ≤ p.1 ∧ p.1 ≤ 162529280 ∧ -78643200 ≤ p.2.1 ∧ p.2.1 ≤ 78643200))


def g12ep_checkSimple (Q : List (ℤ × ℤ × ℤ)) : Bool :=
  let n := Q.length
  decide (3 ≤ n) &&
  let edges := (List.range n).map (fun i =>
    (i, [Q.getD i (0, 0, 0), Q.getD ((i + 1) % n) (0, 0, 0)]))
  ((List.range n).all (fun i =>
    let q₀ := Q.getD i (0, 0, 0)
    let q₁ := Q.getD ((i + 1) % n) (0, 0, 0)
    let q₂ := Q.getD ((i + 2) % n) (0, 0, 0)
    (q₀ != q₁) &&
    ((f10raCross (f10raSub q₁ q₀) (f10raSub q₂ q₁) != (0, 0, 0)) ||
      decide (0 < f10raDot (f10raSub q₁ q₀) (f10raSub q₂ q₁)))) &&
  edges.all (fun ei =>
    edges.all (fun ej =>
      (ei.1 == ej.1) || ((ei.1 + 1) % n == ej.1) || ((ej.1 + 1) % n == ei.1) ||
        f10raSepByBank g12ep_cov23 ei.2 ej.2)))


def g12ep_certifyGeomMove (Q : List (ℤ × ℤ × ℤ)) (mv : ℕ × (ℤ × ℤ × ℤ)) : Bool :=
  let ia := mv.1
  let qB := mv.2
  let n := Q.length
  decide (1 ≤ ia ∧ ia + 1 < n) &&
  let qPrev := Q.getD (ia - 1) (0, 0, 0)
  let qA := Q.getD ia (0, 0, 0)
  let qC := Q.getD (ia + 1) (0, 0, 0)
  let qNext := Q.getD ((ia + 2) % n) (0, 0, 0)
  let tri := [qA, qB, qC]
  let qEdges := (List.range n).map (fun j =>
    (j, [Q.getD j (0, 0, 0), Q.getD ((j + 1) % n) (0, 0, 0)]))
  ((f10raCross (f10raSub qB qA) (f10raSub qC qA) != (0, 0, 0)) &&
  (g12ep_rayBank3.any (fun w =>
    decide (f10raDot w qPrev < f10raDot w qA ∧ f10raDot w qA ≤ f10raDot w qB ∧ f10raDot w qA ≤ f10raDot w qC)) &&
  (g12ep_rayBank3.any (fun w =>
    decide (f10raDot w qNext < f10raDot w qC ∧ f10raDot w qC ≤ f10raDot w qA ∧ f10raDot w qC ≤ f10raDot w qB)) &&
  qEdges.all (fun ej =>
    (ej.1 == ia - 1) || (ej.1 == ia) || (ej.1 == ia + 1) || f10raSepByBank g12ep_cov23 ej.2 tri))))


def g12ep_certifyMoveG (Q : List (ℤ × ℤ × ℤ)) (mv : ℕ × (ℤ × ℤ × ℤ)) : Bool :=
  let ia := mv.1
  let qA := Q.getD ia (0, 0, 0)
  let qB := mv.2
  let qC := Q.getD (ia + 1) (0, 0, 0)
  let tri28 := [f10raScale 262144 qA, f10raScale 262144 qB, f10raScale 262144 qC]
  g12ep_certifyGeomMove Q mv &&
  (g12ep_avoidTorus28 tri28 && f10raBvtAll28.all (fun B => f10raSepByBank g12ep_cov23 tri28 B))


def g12ep_mvsG10 : List (ℕ × (ℤ × ℤ × ℤ)) :=
  [(179, (1600, -1400, 200)), (180, (1600, -1400, -200)),
   (175, (-576, 1200, -200)), (176, (-576, 1200, 200)),
   (100, (1250, -1350, -200)), (101, (1250, -1350, 200)),
   (82, (1300, -1300, 200)),  (83, (1300, -1300, -200)),
   (6, (-736, 1220, 200)),    (7, (-736, 1220, -200))]


def g12ep_QB_28_rot : List (ℤ × ℤ × ℤ) :=
  frame10BlueVtQ4096.drop 24 ++ frame10BlueVtQ4096.take 24


def g12ep_QB_27 : List (ℤ × ℤ × ℤ) :=
  g12ep_QB_28_rot.take 3 ++ g12ep_QB_28_rot.drop 4


def g12ep_QB_26 : List (ℤ × ℤ × ℤ) :=
  g12ep_QB_27.take 4 ++ g12ep_QB_27.drop 5


def g12ep_QB_25 : List (ℤ × ℤ × ℤ) :=
  g12ep_QB_26.take 3 ++ g12ep_QB_26.drop 4


def g12ep_bSlabPts1024 : List (List (ℤ × ℤ × ℤ)) :=
  [[(-619, -222, -160), (-618, -223, -108), (-616, -226, 160)],
   [(-618, -223, -108), (-617, -225, 108), (-616, -226, 160)],
   [(-618, -223, -108), (300, 300, -108), (-617, -225, 108)],
   [(300, 300, -108), (300, 300, 108), (-617, -225, 108)]]


def g12ep_QB_det1 : List (ℤ × ℤ × ℤ) := f10raApplyMove b25Q1024 (2, (-618, -223, -108))

def g12ep_QB_det2 : List (ℤ × ℤ × ℤ) := f10raApplyMove g12ep_QB_det1 (3, (-617, -225, 108))

def g12ep_QB_det3 : List (ℤ × ℤ × ℤ) := f10raApplyMove g12ep_QB_det2 (3, (300, 300, -108))

def g12ep_QB_det4 : List (ℤ × ℤ × ℤ) := f10raApplyMove g12ep_QB_det3 (4, (300, 300, 108))


def g12ep_c1 (a b : ℤ × ℤ × ℤ) : Bool :=
  decide (-416 ≤ a.2.2 ∧ -416 ≤ b.2.2 ∧
          -2048 ≤ a.1 ∧ a.1 ≤ 2048 ∧ -2048 ≤ b.1 ∧ b.1 ≤ 2048 ∧
          -2048 ≤ a.2.1 ∧ a.2.1 ≤ 2048 ∧ -2048 ≤ b.2.1 ∧ b.2.1 ≤ 2048 ∧
          -2048 ≤ a.2.2 ∧ a.2.2 ≤ 2048 ∧ -2048 ≤ b.2.2 ∧ b.2.2 ≤ 2048)


def g12ep_c2 (a b : ℤ × ℤ × ℤ) : Bool :=
  decide (64 < a.2.2 ∧ 64 < b.2.2) ||
  decide (a.2.1 ≤ -1160 ∧ b.2.1 ≤ -1160) ||
  decide (1160 ≤ a.2.1 ∧ 1160 ≤ b.2.1) ||
  decide (a.1 ≤ -1160 ∧ b.1 ≤ -1160) ||
  decide (a.2.2 ≤ -108 ∧ b.2.2 ≤ -108 ∧ a.1 ≤ 2440 ∧ b.1 ≤ 2440) ||
  decide (40 * a.2.1 - 11 * a.2.2 ≤ -47104 ∧ 40 * b.2.1 - 11 * b.2.2 ≤ -47104)


def g12ep_c3 (a b : ℤ × ℤ × ℤ) : Bool :=
  let (ax, ay, az) := (a.1, a.2.1, a.2.2)
  let (bx, by_, bz) := (b.1, b.2.1, b.2.2)
  decide ((ay < 300 ∧ by_ < 300) ∨ (300 < ay ∧ 300 < by_)) ||
  (decide (ay ≠ by_) &&
    let (d, u, v) : ℤ × ℤ × ℤ :=
      if ay < by_ then (by_ - ay, 300 - ay, by_ - 300)
      else (ay - by_, ay - 300, 300 - by_)
    let dX : ℤ := v * ax + u * bx
    let dZ : ℤ := v * az + u * bz
    decide (dZ ≤ -108 * d ∧ dX < 300 * d) ||
    decide (-76 * d ≤ dZ ∧ 300 * d < dX) ||
    decide (128 * d ≤ dZ ∧ -1299 * d ≤ dX ∧ dX ≤ 299 * d))


def g12ep_checkEdge (a b : ℤ × ℤ × ℤ) : Bool :=
  g12ep_c1 a b && g12ep_c2 a b && g12ep_c3 a b

noncomputable def mdbLiftPosX (z : ℝ × ℝ) : ℝ :=
  Real.pi / 2 + polarAngle (z.2, -z.1)


noncomputable def mdbUBdry (y : ℝ) : ℝ :=
  (1 / 2 + 12 * y ^ 2) * Real.sqrt (9 / 16 - y ^ 2)


noncomputable def mdbYBdry (u : ℝ) : ℝ :=
  Function.invFunOn mdbUBdry (Set.Icc 0 (Real.sqrt 13 / 6)) u


noncomputable def mdbW1 (s : ℝ) : ℝ :=
  rbgTrap ((s - (4 / 5 : ℝ) ^ 2) / ((19 / 20 : ℝ) ^ 2 - (4 / 5 : ℝ) ^ 2))


noncomputable def mdbW2 (s : ℝ) : ℝ :=
  rbgTrap ((s - (5 / 4 : ℝ) ^ 2) / ((27 / 20 : ℝ) ^ 2 - (5 / 4 : ℝ) ^ 2))


noncomputable def mdbScaleU (U : ℝ) : ℝ :=
  (1 - mdbW2 (U ^ 2)) *
    ((1 - mdbW1 (U ^ 2)) * (14 / 5 : ℝ) +
      mdbW1 (U ^ 2) * ((3 / 4 : ℝ) / mdbYBdry (Real.sqrt (U ^ 2)))) +
  mdbW2 (U ^ 2) * (9 / 4 : ℝ)


noncomputable def mdbWy (s : ℝ) : ℝ :=
  rbgTrap ((s - (9 / 25 : ℝ) ^ 2) / ((14 / 25 : ℝ) ^ 2 - (9 / 25 : ℝ) ^ 2))


noncomputable def mdbPhi1 (z : ℝ × ℝ) : ℝ × ℝ :=
  ((1 / 2 + 12 * z.2 ^ 2) * z.1, z.2)


noncomputable def mdbPhi2 (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, ((1 - mdbWy (p.2 ^ 2)) * mdbScaleU p.1 + (67 / 20 : ℝ) * mdbWy (p.2 ^ 2)) * p.2)


noncomputable def mdbPhiDB (z : ℝ × ℝ) : ℝ × ℝ :=
  mdbPhi2 (mdbPhi1 z)


noncomputable def mdbTheta1920 : ℝ :=
  Real.arcsin ((4 / 3 : ℝ) * mdbYBdry (19 / 20))


noncomputable def mdbTheta2120 : ℝ :=
  Real.arcsin ((4 / 3 : ℝ) * mdbYBdry (21 / 20))


noncomputable def mdbWaistAng (θ : ℝ) : ℝ :=
  let q := mdbPhiDB ((3 / 4) * Real.cos θ, (3 / 4) * Real.sin θ)
  mdbLiftPosX (q.1 - 1, q.2)


noncomputable def mdbBulbAng (θ : ℝ) : ℝ :=
  let q := mdbPhiDB ((3 / 4) * Real.cos θ, (3 / 4) * Real.sin θ)
  mdbLiftPosX (q.2 + 1, -q.1)


noncomputable def mdbRR0 (φ : ℝ) : ℝ :=
  if 0 ≤ Real.cos φ then
    rbgWaistCap φ
  else
    let φ_red := mdbLiftPosX (Real.cos φ, Real.sin φ)
    let θ := Function.invFunOn mdbWaistAng (Set.Icc (-mdbTheta2120) mdbTheta2120) φ_red
    let q := mdbPhiDB ((3 / 4) * Real.cos θ, (3 / 4) * Real.sin θ)
    polarRadius (q.1 - 1, q.2)


noncomputable def mdbRL0 (φ : ℝ) : ℝ :=
  mdbRR0 (Real.pi - φ)


noncomputable def mdbRBulb0 (ψ : ℝ) : ℝ :=
  if 0 < Real.cos ψ ∧ |Real.sin ψ| ≤ (9 / 2) * Real.cos ψ then
    (1 / 4) / Real.cos ψ
  else
    let ψ_red := mdbLiftPosX (Real.cos ψ, Real.sin ψ)
    let θ := Function.invFunOn mdbBulbAng (Set.Icc (-Real.pi + mdbTheta1920) (-mdbTheta1920)) ψ_red
    let q := mdbPhiDB ((3 / 4) * Real.cos θ, (3 / 4) * Real.sin θ)
    polarRadius (q.1, q.2 + 1)

def z3BvhSz : Z3EdgeBVH → ℕ
  | Z3EdgeBVH.leaf _ _ _ _ _ _ _ _ => 1
  | Z3EdgeBVH.node sz _ _ _ _ _ _ _ _ => sz


def z3BvhBox : Z3EdgeBVH → fle_BBox3
  | Z3EdgeBVH.leaf x0 x1 y0 y1 z0 z1 _ _ => ⟨x0, x1, y0, y1, z0, z1⟩
  | Z3EdgeBVH.node _ x0 x1 y0 y1 z0 z1 _ _ => ⟨x0, x1, y0, y1, z0, z1⟩


def z3BvhEdges : Z3EdgeBVH → List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))
  | Z3EdgeBVH.leaf _ _ _ _ _ _ P Q => [(P, Q)]
  | Z3EdgeBVH.node _ _ _ _ _ _ _ L R => z3BvhEdges L ++ z3BvhEdges R


def z3ForceNat : ℕ → Option ℕ
  | 0 => some 0
  | n + 1 => some (n + 1)


def z3ForceBvh : Z3EdgeBVH → Option Z3EdgeBVH
  | Z3EdgeBVH.leaf x0 x1 y0 y1 z0 z1 P Q =>
      some (Z3EdgeBVH.leaf x0 x1 y0 y1 z0 z1 P Q)
  | Z3EdgeBVH.node sz x0 x1 y0 y1 z0 z1 L R =>
      some (Z3EdgeBVH.node sz x0 x1 y0 y1 z0 z1 L R)


def z3MkLeaf (P Q : ℤ × ℤ × ℤ) : Z3EdgeBVH :=
  match fle_cloneZ P.1, fle_cloneZ P.2.1, fle_cloneZ P.2.2,
        fle_cloneZ Q.1, fle_cloneZ Q.2.1, fle_cloneZ Q.2.2 with
  | some px, some py, some pz, some qx, some qy, some qz =>
      match fle_cloneZ (fle_minZ px qx), fle_cloneZ (fle_maxZ px qx),
            fle_cloneZ (fle_minZ py qy), fle_cloneZ (fle_maxZ py qy),
            fle_cloneZ (fle_minZ pz qz), fle_cloneZ (fle_maxZ pz qz) with
      | some x0, some x1, some y0, some y1, some z0, some z1 =>
          Z3EdgeBVH.leaf x0 x1 y0 y1 z0 z1 (px, py, pz) (qx, qy, qz)
      | _, _, _, _, _, _ => Z3EdgeBVH.leaf P.1 P.1 P.2.1 P.2.1 P.2.2 P.2.2 P Q
  | _, _, _, _, _, _ => Z3EdgeBVH.leaf P.1 P.1 P.2.1 P.2.1 P.2.2 P.2.2 P Q


def z3MkBvhNode (L R : Z3EdgeBVH) : Z3EdgeBVH :=
  match z3ForceBvh L, z3ForceBvh R with
  | some L', some R' =>
      let bL := z3BvhBox L'
      let bR := z3BvhBox R'
      match z3ForceNat (z3BvhSz L' + z3BvhSz R'),
            fle_cloneZ (fle_minZ bL.xlo bR.xlo), fle_cloneZ (fle_maxZ bL.xhi bR.xhi),
            fle_cloneZ (fle_minZ bL.ylo bR.ylo), fle_cloneZ (fle_maxZ bL.yhi bR.yhi),
            fle_cloneZ (fle_minZ bL.zlo bR.zlo), fle_cloneZ (fle_maxZ bL.zhi bR.zhi) with
      | some sz, some x0, some x1, some y0, some y1, some z0, some z1 =>
          Z3EdgeBVH.node sz x0 x1 y0 y1 z0 z1 L' R'
      | _, _, _, _, _, _, _ => Z3EdgeBVH.node (z3BvhSz L' + z3BvhSz R') 0 0 0 0 0 0 L' R'
  | _, _ => Z3EdgeBVH.node (z3BvhSz L + z3BvhSz R) 0 0 0 0 0 0 L R


def z3HalfNat : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 => z3HalfNat n + 1


def z3BvhBuildChain : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) → Z3EdgeBVH
  | [] => z3MkLeaf (0, 0, 0) (0, 0, 0)
  | e :: rest =>
      match rest with
      | [] => z3MkLeaf e.1 e.2
      | _ :: _ => z3MkBvhNode (z3MkLeaf e.1 e.2) (z3BvhBuildChain rest)


def z3BvhBuild : ℕ → List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) → Z3EdgeBVH
  | 0, eds => z3BvhBuildChain eds
  | fuel + 1, eds =>
      match eds with
      | [] => z3MkLeaf (0, 0, 0) (0, 0, 0)
      | [e] => z3MkLeaf e.1 e.2
      | _ :: _ :: _ =>
          let mid := z3HalfNat eds.length
          z3MkBvhNode (z3BvhBuild fuel (eds.take mid)) (z3BvhBuild fuel (eds.drop mid))


def z3BvhGet : Z3EdgeBVH → ℕ → Option ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))
  | Z3EdgeBVH.leaf _ _ _ _ _ _ P Q, 0 => some (P, Q)
  | Z3EdgeBVH.leaf _ _ _ _ _ _ _ _, _ + 1 => none
  | Z3EdgeBVH.node _ _ _ _ _ _ _ L R, idx =>
      if Nat.blt idx (z3BvhSz L) then z3BvhGet L idx else z3BvhGet R (idx - z3BvhSz L)


def z3BvhExpandAt (B : ℤ × ℤ × ℤ) : Z3EdgeBVH → ℕ → Z3EdgeBVH
  | Z3EdgeBVH.leaf _ _ _ _ _ _ P Q, _ => z3MkBvhNode (z3MkLeaf P B) (z3MkLeaf B Q)
  | Z3EdgeBVH.node _ _ _ _ _ _ _ L R, idx =>
      if Nat.blt idx (z3BvhSz L) then
        z3MkBvhNode (z3BvhExpandAt B L idx) R
      else
        z3MkBvhNode L (z3BvhExpandAt B R (idx - z3BvhSz L))


def z3BvhSetAt (P' Q' : ℤ × ℤ × ℤ) : Z3EdgeBVH → ℕ → Z3EdgeBVH
  | Z3EdgeBVH.leaf _ _ _ _ _ _ _ _, _ => z3MkLeaf P' Q'
  | Z3EdgeBVH.node _ _ _ _ _ _ _ L R, idx =>
      if Nat.blt idx (z3BvhSz L) then
        z3MkBvhNode (z3BvhSetAt P' Q' L idx) R
      else
        z3MkBvhNode L (z3BvhSetAt P' Q' R (idx - z3BvhSz L))


def z3BvhEraseAt : Z3EdgeBVH → ℕ → Z3EdgeBVH
  | Z3EdgeBVH.leaf x0 x1 y0 y1 z0 z1 P Q, _ => Z3EdgeBVH.leaf x0 x1 y0 y1 z0 z1 P Q
  | Z3EdgeBVH.node _ _ _ _ _ _ _ L R, idx =>
      if Nat.blt idx (z3BvhSz L) then
        if Nat.ble (z3BvhSz L) 1 then R else z3MkBvhNode (z3BvhEraseAt L idx) R
      else
        if Nat.ble (z3BvhSz R) 1 then L else z3MkBvhNode L (z3BvhEraseAt R (idx - z3BvhSz L))


def z3BvhClear (A B C : ℤ × ℤ × ℤ) (tx0 tx1 ty0 ty1 tz0 tz1 : ℤ) : Z3EdgeBVH → Bool
  | Z3EdgeBVH.leaf x0 x1 y0 y1 z0 z1 P Q =>
      if fle_ltZ tx1 x0 || fle_ltZ x1 tx0 ||
         fle_ltZ ty1 y0 || fle_ltZ y1 ty0 ||
         fle_ltZ tz1 z0 || fle_ltZ z1 tz0 then
        true
      else
        z3EdgeClearOfTri A B C (P, Q)
  | Z3EdgeBVH.node _ x0 x1 y0 y1 z0 z1 L R =>
      if fle_ltZ tx1 x0 || fle_ltZ x1 tx0 ||
         fle_ltZ ty1 y0 || fle_ltZ y1 ty0 ||
         fle_ltZ tz1 z0 || fle_ltZ z1 tz0 then
        true
      else
        z3BvhClear A B C tx0 tx1 ty0 ty1 tz0 tz1 L &&
        z3BvhClear A B C tx0 tx1 ty0 ty1 tz0 tz1 R


def z3StepBVH (t₀ : Z3EdgeBVH) (stepMod₀ : ℕ) (m : Z3DeltaMove) : Option (Z3EdgeBVH × ℕ) :=
  let t_pre := if Nat.beq stepMod₀ 64 then z3BvhBuild 10 (z3BvhEdges t₀) else t₀
  let stepMod := if Nat.beq stepMod₀ 64 then 0 else stepMod₀
  match z3ForceBvh t_pre, z3ForceNat (stepMod + 1) with
  | some t, some stepMod' =>
      let n := z3BvhSz t
      match m with
      | Z3DeltaMove.expand idx pt =>
          if Nat.ble 3 n && Nat.blt idx n then
            match z3BvhGet t idx with
            | none => none
            | some (A, C) =>
                let tx0 := fle_minZ A.1 (fle_minZ pt.1 C.1)
                let tx1 := fle_maxZ A.1 (fle_maxZ pt.1 C.1)
                let ty0 := fle_minZ A.2.1 (fle_minZ pt.2.1 C.2.1)
                let ty1 := fle_maxZ A.2.1 (fle_maxZ pt.2.1 C.2.1)
                let tz0 := fle_minZ A.2.2 (fle_minZ pt.2.2 C.2.2)
                let tz1 := fle_maxZ A.2.2 (fle_maxZ pt.2.2 C.2.2)
                if !z3IsCollinear A pt C && z3BvhClear A pt C tx0 tx1 ty0 ty1 tz0 tz1 t then
                  match z3ForceBvh (z3BvhExpandAt pt t idx) with
                  | some t_nf => some (t_nf, stepMod')
                  | none => none
                else none
          else none
      | Z3DeltaMove.contract idx =>
          if Nat.ble 4 n && Nat.ble 1 idx && Nat.blt (idx + 1) n then
            match z3BvhGet t (idx - 1), z3BvhGet t idx with
            | some (A, B), some (_, C) =>
                match z3ForceBvh (z3BvhSetAt A C (z3BvhEraseAt t idx) (idx - 1)) with
                | none => none
                | some t_red =>
                    let tx0 := fle_minZ A.1 (fle_minZ B.1 C.1)
                    let tx1 := fle_maxZ A.1 (fle_maxZ B.1 C.1)
                    let ty0 := fle_minZ A.2.1 (fle_minZ B.2.1 C.2.1)
                    let ty1 := fle_maxZ A.2.1 (fle_maxZ B.2.1 C.2.1)
                    let tz0 := fle_minZ A.2.2 (fle_minZ B.2.2 C.2.2)
                    let tz1 := fle_maxZ A.2.2 (fle_maxZ B.2.2 C.2.2)
                    if !z3IsCollinear A B C && z3BvhClear A B C tx0 tx1 ty0 ty1 tz0 tz1 t_red then
                      some (t_red, stepMod')
                    else none
            | _, _ => none
          else none
  | _, _ => none


def z3RunBVHLoop : Z3EdgeBVH → ℕ → List Z3DeltaMove → Option (List (ℤ × ℤ × ℤ))
  | t, _, [] => fle_cloneZ3List ((z3BvhEdges t).map Prod.fst)
  | t, stepMod, m :: ms =>
      match z3StepBVH t stepMod m with
      | some (t', stepMod') => z3RunBVHLoop t' stepMod' ms
      | none => none


def z3RunBVH (V : List (ℤ × ℤ × ℤ)) (moves : List Z3DeltaMove) : Option (List (ℤ × ℤ × ℤ)) :=
  match V with
  | v₀ :: v₁ :: v₂ :: rest =>
      z3RunBVHLoop (z3BvhBuild 10 (z3CycleEdges (v₀ :: v₁ :: v₂ :: rest))) 0 moves
  | _ => none


def z3BvhInBox (x0 x1 y0 y1 z0 z1 : ℤ) (e : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) : Prop :=
  (x0 ≤ e.1.1 ∧ e.1.1 ≤ x1 ∧ x0 ≤ e.2.1 ∧ e.2.1 ≤ x1) ∧
  (y0 ≤ e.1.2.1 ∧ e.1.2.1 ≤ y1 ∧ y0 ≤ e.2.2.1 ∧ e.2.2.1 ≤ y1) ∧
  (z0 ≤ e.1.2.2 ∧ e.1.2.2 ≤ z1 ∧ z0 ≤ e.2.2.2 ∧ e.2.2.2 ≤ z1)


def z3BvhValid : Z3EdgeBVH → Prop
  | Z3EdgeBVH.leaf x0 x1 y0 y1 z0 z1 P Q => z3BvhInBox x0 x1 y0 y1 z0 z1 (P, Q)
  | Z3EdgeBVH.node sz x0 x1 y0 y1 z0 z1 L R =>
      z3BvhValid L ∧ z3BvhValid R ∧
      sz = (z3BvhEdges L).length + (z3BvhEdges R).length ∧
      ∀ e ∈ z3BvhEdges L ++ z3BvhEdges R, z3BvhInBox x0 x1 y0 y1 z0 z1 e


def wR3Stage1Z3 : List (ℤ × ℤ × ℤ) :=
  [(-472305500000000000000000000000000000000, -175081000000000000000000000000000000000, 8300000000000000000000000000000000),
   (-486311100000000000000000000000000000000, -175074000000000000000000000000000000000, 9700000000000000000000000000000000),
   (-490312400000000000000000000000000000000, -178073600000000000000000000000000000000, 10200000000000000000000000000000000),
   (-711463800000000000000000000000000000000, -169061800000000000000000000000000000000, 11300000000000000000000000000000000),
   (-767491600000000000000000000000000000000, -212072900000000000000000000000000000000, 15100000000000000000000000000000000),
   (-624361500000000000000000000000000000000, -346116700000000000000000000000000000000, 25100000000000000000000000000000000),
   (-579291300000000000000000000000000000000, -336045200000000000000000000000000000000, 38000000000000000000000000000000000),
   (-591319500000000000000000000000000000000, -370102000000000000000000000000000000000, 31400000000000000000000000000000000),
   (-504231300000000000000000000000000000000, -363051600000000000000000000000000000000, 40500000000000000000000000000000000),
   (-473217400000000000000000000000000000000, -369068800000000000000000000000000000000, 37900000000000000000000000000000000),
   (-418188800000000000000000000000000000000, -327055900000000000000000000000000000000, 34600000000000000000000000000000000),
   (-436244900000000000000000000000000000000, -258080100000000000000000000000000000000, 20100000000000000000000000000000000),
   (-421274900000000000000000000000000000000, -233130100000000000000000000000000000000, 6600000000000000000000000000000000),
   (-446559623975983654616696899326352062320, -193710283686470703804617140235111545928, 7157397972226066741889263554857555),
   (-446559805837269923964151206288939389837, -193710000158024591869155005868612957512, 40500000009000000000000000000000029),
   (-446559903537489252731062704165458718634, -193709713751382637046304536094253297224, 40500000009000000000000000000000030),
   (-446306114052522174504811832765025615872, -201130749358084895346955446394153861120, 40500000009000000000000000000000031),
   (-472326774389641499313473181311123324928, -215144581853581647689462865838735360000, 40500000009000000000000000000000032),
   (-479951159121620626939559428802181474193, -216005500634723611287576231025495227057, 40500000009000000000000000000000033),
   (-481121936369841047242911188414350570618, -213243032896849685199146847704349362889, 40500000009000000000000000000000034),
   (-480341600635144949306910093816920721350, -212640031934503122583976255405606366721, 40500000009000000000000000000000035),
   (-469313666714932484007946149116638134272, -204118245130554939898852654975528468480, 40500000009000000000000000000000036),
   (-463308269209138750320993390919103283200, -192107850118801341624993705277018603520, 40500000009000000000000000000000037),
   (-453731099068526566961926961363896587355, -182529723074543196115420425801195753361, 40500000009000000000000000000000038),
   (-454425046024512649310407617033689901021, -181447800905329952480826598025622260405, 40500000009000000000000000000000029),
   (-455119052529124656846147791858393348959, -180365819193439994501191212458213606873, 7346089299189586971628595519422102),
   (-462576422329061183200660672240491725727, -168739504902851726068660522015984411339, 7510485905162930183971497600208363),
   (-463125310791105263390672644146138007250, -167883767566310305976207459176354865615, 40500000027000000000000000000000126),
   (-464395395774672734725907570417415113354, -167700952860988805676064681363835992358, 40500000027000000000000000000000127),
   (-470280618380045494971184341552192747665, -161633352516969244463295432343321850712, 40500000027000000000000000000000126),
   (-470280681044121445867937874232532825346, -161633387578901362246017441416730402690, 40500000024000000000000000000000111),
   (-470285868513197869527378506470246347651, -161636290082223412118972601678209226552, 40500000024000000000000000000000111),
   (-483399130821260698710323508521877841109, -148116552429802230799964646971200476274, 40500000024000000000000000000000112),
   (-483412280546180302203720294073934151154, -148135991834556971595417645684239106260, 40500000024000000000000000000000108),
   (-483429653356577006682993609480494438159, -148159527356339595580050189116428807477, 40500000018000000000000000000000061),
   (-483533890218957233558633501919856160189, -148300740487035339487845449709567014781, 40500000018000000000000000000000061),
   (-483696154890444100260597196157548252933, -148133446053566264518904670105508146728, 40500000018000000000000000000000062),
   (-483696490132735741031276056423939543205, -148133100419678487188083761190770498768, 40500000023000000000000000000000089),
   (-483696813268827517281576374244068479558, -148132763722015570875555048527725546360, 40500000023000000000000000000000090),
   (-483701544103919927432841546668610369081, -148139172741041562324898540079462869411, 40500000023000000000000000000000091),
   (-487614634254660135713657593825377386496, -144104787474779305727139696878637023232, 40500000023000000000000000000000092),
   (-483391110222625308154252743509929418211, -136502545492570985097344312843961720307, 40500000023000000000000000000000093),
   (-483437847565524543767632344036254298960, -136230324290876487123559682506998596936, 40500000023000000000000000000000094),
   (-483686263907382434281304217810131191997, -135843034060830146142254674860359822493, 40500000023000000000000000000000095),
   (-485181544539458533910931867098860980557, -133511836460666320889204431307912812700, 40500000023000000000000000000000096),
   (-485182624771817761621724749891806524975, -133520272314758863404603364170804310038, 40500000023000000000000000000000097),
   (-485190210142607265356838717046218253073, -133533502571654907998179082601842198416, 40500000023000000000000000000000098),
   (-485235565771272253444429286146222256220, -133612610981193666381475035194344166508, 40500000023000000000000000000000099),
   (-485028133100418277657531253326547190606, -133936212028186781985761550683627296779, 40500000023000000000000000000000100),
   (-484820486641875972820112755850069874240, -134259940507946628592582940719692503977, 40500000023000000000000000000000101),
   (-483574603762815740966020541131444684781, -136202317821907982425123605607167258978, 40500000023000000000000000000000102),
   (-483729626924732069976357185153116785950, -136603770516658222443493399954882621347, 40500000023000000000000000000000103),
   (-483975437308542983587806108849308439118, -137063450632414632893503472278688656867, 40500000023000000000000000000000104),
   (-485450298639483117242223546547687502195, -139821529509394579328941154212646183782, 40500000023000000000000000000000105),
   (-486265981679221869457959107161200638483, -140410672416482319611394154491928709377, 40500000023000000000000000000000106),
   (-491319715044355722779923742100702625792, -144060829427635649726627453160952692736, 40500000023000000000000000000000107),
   (-491321016972493388877586993623027494118, -130262551404692327201012041484847755827, 40500000023000000000000000000000108),
   (-494950018139425985862875632224431614276, -136085914531009978355484018004107074544, 40500000023000000000000000000000089),
   (-498579034353490798345826640384571614626, -141909277658747392526034111644497151405, 7303883090900905321423227757987348),
   (-532359200000000000000000000000000000000, -196115200000000000000000000000000000000, 4400000000000000000000000000000000),
   (-513345300000000000000000000000000000000, -238143600000000000000000000000000000000, 4600000000000000000000000000000000),
   (-492467807422230328440358500062335791365, -222010610626290004571291366723769329868, 4742244059923439282787002318359257),
   (-488988225325935383180418250072725089926, -219321779064005005333173261177730884846, 40500000001000000000000000000000000),
   (-479750418528914947806596281634674113823, -216478935486434629104760057344034772028, 40500000001000000000000000000000001),
   (-481121833496290936907361786292136916090, -213243059824884072510351791712013077193, 40500000001000000000000000000000000),
   (-480341549144224818815602152798647404486, -212640098568235901126836073320353689089, 4824863570035509743101432698724006),
   (-469313600000000000000000000000000000000, -204118300000000000000000000000000000000, 4900000000000000000000000000000000),
   (-463308200000000000000000000000000000000, -192107900000000000000000000000000000000, 5300000000000000000000000000000000),
   (-447294600000000000000000000000000000000, -176092700000000000000000000000000000000, 6100000000000000000000000000000000),
   (-459796551055636378452004006460014518096, -154443930588525827845100245237693800793, 7157385640345078064955974035124020),
   (-460189228949628157271893166610787309113, -153763957267387385861721387493795561570, 40500000029000000000000000000000134),
   (-460581744178210528566672841914546277666, -153084161435711175976081685743966756715, 40500000029000000000000000000000135),
   (-469311057991121641124692712439031005184, -161084396420744335899348997408756334592, 40500000029000000000000000000000136),
   (-470045214736717687542590915782767570758, -161495173306660140954373849006318409018, 40500000029000000000000000000000137),
   (-470167574194317028612240616340056998354, -161563636120979441796877990939245421422, 40500000034000000000000000000000173),
   (-470289932943777186151468920109860426846, -161632098248449995793404966056127263138, 40500000034000000000000000000000174),
   (-470289865984035299235475316260385666653, -161632167283761142457645020761203696350, 40500000034000000000000000000000175),
   (-470290167985636137206874996267271586934, -161632336260315370113758167943578272857, 40500000034000000000000000000000176),
   (-470290397041771310744147420033403337622, -161632100104065119582273512696721546067, 40500000034000000000000000000000177),
   (-470290398055472642454355717861547699094, -161632100380624104309988313715079103995, 40500000034000000000000000000000173),
   (-470290399777313157694985412477178059670, -161632101344031835883680281549481832611, 40500000033000000000000000000000164),
   (-470290410108356249138763580170960223124, -161632107124478225325832088555898204307, 40500000033000000000000000000000164),
   (-483399082534305682715191115546973119701, -148117101627989782004578345885182432370, 40500000033000000000000000000000165),
   (-483411996548533885667004354210565586418, -148136192578646572506683006546345459924, 40500000033000000000000000000000166),
   (-483429373606442314002911780733317863183, -148159733854674043239917972095240531253, 40500000033000000000000000000000167),
   (-483533854141686736740832684287174503869, -148301277097071472672830860693162882941, 40500000033000000000000000000000168),
   (-483691697410268873005827311302726859814, -148138541117930795789249546709355131236, 40500000033000000000000000000000169),
   (-483692020756059348449002488692344303338, -148139068257750280012674651207752776870, 40500000033000000000000000000000170),
   (-483692593062699816115228467211006321070, -148139843580515882877020241900154259433, 40500000033000000000000000000000171),
   (-483696035262805247028467300478694642246, -148144506843034242469175945398253734776, 40500000033000000000000000000000172),
   (-483701241748598830463781500710523488797, -148139138970389993928099792240717359400, 40500000033000000000000000000000173),
   (-483701248917094669519166557127894293698, -148139152895093434579764878752615094196, 40500000033000000000000000000000162),
   (-483701267034970823755432587942087487335, -148139177439980481974209295109249779263, 40500000021000000000000000000000080),
   (-483701375742227749173028772827246649154, -148139324709302766340875793249057889669, 40500000021000000000000000000000080),
   (-487614615675957739581132707119771942912, -144104785017186814699275354877812801536, 40500000021000000000000000000000081),
   (-483391094495907078988067896277644926435, -136502548168481607169827875409962032627, 40500000021000000000000000000000082),
   (-483437833251898036206026171097800651600, -136230318736248043483840408557324518728, 40500000021000000000000000000000083),
   (-483686251241795009880310455561854093501, -135843025936848048596122846995707604125, 40500000021000000000000000000000084),
   (-485181554210005620156683098752992643405, -133511793513827529305394835478414399644, 40500000021000000000000000000000085),
   (-485182639316394483033913040913835587119, -133520267430659531308894877529225900054, 40500000021000000000000000000000086),
   (-485190223196442378815708582106346513169, -133533495087432920575378008913890363280, 40500000021000000000000000000000087),
   (-485235583365535389987912936918935072860, -133612611416298344773442483965556773996, 40500000021000000000000000000000088),
   (-485028145767180301275468647989667103566, -133936220150337636073668910871429224459, 40500000021000000000000000000000078),
   (-484820499307463397221106518098346972736, -134259948631928726138712516784531037097, 40500000017000000000000000000000059),
   (-483574620549161972894933738750426187757, -136202319521475266528974152263141912930, 40500000017000000000000000000000059),
   (-483729640629128044331357342379799596318, -136603764235113389526851721896967597987, 40500000017000000000000000000000054),
   (-483975450577653718668347132072563839566, -137063443536860375010258927213712928227, 40500000016000000000000000000000054),
   (-485450310268807764690285870229149299059, -139821519347342287910702159114184909670, 40500000016000000000000000000000053),
   (-486265990489553957831044424881446435347, -140410660218357938421549759589338384641, 8084165367814906189840212759073255),
   (-491319700000000000000000000000000000000, -144060800000000000000000000000000000000, 8000000000000000000000000000000000),
   (-491346700000000000000000000000000000000, 142094400000000000000000000000000000000, -1000000000000000000000000000000000),
   (-338226100000000000000000000000000000000, 154125300000000000000000000000000000000, 3500000000000000000000000000000000),
   (-224137300000000000000000000000000000000, 109108800000000000000000000000000000000, 6500000000000000000000000000000000),
   (-314197900000000000000000000000000000000, 15047000000000000000000000000000000000, 7300000000000000000000000000000000),
   (-401272000000000000000000000000000000000, -65031000000000000000000000000000000000, 2900000000000000000000000000000000),
   (-435285300000000000000000000000000000000, -174089800000000000000000000000000000000, 6400000000000000000000000000000000),
   (-445274856145792428110597125625984714151, -180258064093338520109844898545154906291, 6957942879731837269281192620674611),
   (-446129391224583891166114181219786585700, -180785714968520568483320984986165047135, 40500000004000000000000000000000008),
   (-445995640312692608487646394047562952618, -195519643113045535473818858097789677128, 40500000004000000000000000000000009),
   (-446390783199766412576811096927964273622, -194984384004514169883930988707761169646, 40500000004000000000000000000000009),
   (-446456640347612046591671880741364493789, -194895174153092275618949677142756418399, 40500000005000000000000000000000009),
   (-446467087211987652959617295979473616868, -194804069344140324817124052983670022608, 40500000005000000000000000000000010),
   (-446249613572534590865437868947406848000, -201163196563732013907290070868666875904, 40500000005000000000000000000000011),
   (-472309938554727520614986890788659527680, -215198391072523328440017649064902393856, 40500000005000000000000000000000012),
   (-479986005627099193213581472845765158801, -216065145642264821981898847866567244465, 40500000005000000000000000000000013),
   (-481189563775627893067845612018817643642, -213225330843147837955237267393888602825, 40500000005000000000000000000000014),
   (-480375449932134000657892121915619723206, -212596227997719822734869886303913438721, 40500000005000000000000000000000015),
   (-469357524031087112734678902275800301568, -204082174845992983315522825480010989568, 40500000005000000000000000000000016),
   (-463353766176098733142422906566483116032, -192075059026638330114122120917935980544, 40500000005000000000000000000000017),
   (-461479370345752188776686551099827189475, -190200475915897086585543000025777942437, 40500000005000000000000000000000018),
   (-462423068932988304879688130125016803335, -190846593118698749831966662185777658288, 40500000005000000000000000000000009),
   (-463405973371132832754018397250014402858, -191453508387456071284542853302095135676, 7970613273673496821769439056708852),
   (-469303400000000000000000000000000000000, -195095000000000000000000000000000000000, 8300000000000000000000000000000000),
   (-452297500000000000000000000000000000000, -159079800000000000000000000000000000000, 6300000000000000000000000000000000),
   (-456292200000000000000000000000000000000, -160067000000000000000000000000000000000, 9000000000000000000000000000000000),
   (-456427466071826062189304970407186197252, -160166649888887057844893465624348971625, 9007115409637199948938468641062277),
   (-456450010417130405887522465475050563461, -160183258203701567485709043228407133562, 40500000011000000000000000000000039),
   (-456465305958295689080611923824434471941, -160195680405539586340206902971246909579, 40500000011000000000000000000000040),
   (-455037597973814492381938956476448723480, -162667944199039190451068401298810168559, 40500000011000000000000000000000041),
   (-454799646643067626265493461918451098737, -163079988164622457802878651020070711723, 40500000030000000000000000000000142),
   (-457439455320133272370683721909701215133, -158524138410791251805651240219318793273, 40500000030000000000000000000000143),
   (-457439496055448912576991274233487152629, -158524068034927455317294129473373353123, 40500000030000000000000000000000143),
   (-457439502844668185944709199620784808879, -158524056305616822569234611015715779765, 40500000031000000000000000000000143),
   (-457439503766039608661981788940971077992, -158524041187218087254637270866645464262, 40500000031000000000000000000000144),
   (-457440237663633670471026542142834160715, -158522770521100953295587827568263701623, 40500000031000000000000000000000145),
   (-457440425829905726751563211238463774070, -158523514204593088949791454497313098880, 40500000031000000000000000000000146),
   (-457440457190951069464985989421068709629, -158523638151841778225492058985487998422, 40500000035000000000000000000000177),
   (-457440488517976862836753995639597023364, -158523762079444512910408690411255279405, 40500000035000000000000000000000178),
   (-459796551021616829110349234495937896272, -154443930568879873254316272175286182233, 40500000035000000000000000000000179),
   (-460189228915607955929255439991729002041, -153763957247742560296229023408525672546, 40500000035000000000000000000000180),
   (-460581744168666265769637273728108612898, -153084161373676553052264069995406434155, 40500000035000000000000000000000181),
   (-469311058014293773810192834242008842240, -161084396388693610602907032352467189760, 40500000035000000000000000000000182),
   (-470045214755899884059777157911990529862, -161495173272376958401284097558584874298, 40500000035000000000000000000000183),
   (-470167574213499194121717638145558741458, -161563636086696241894291270195718398830, 40500000035000000000000000000000184),
   (-470289933007555622989799162561238701150, -161632098239119287035895953673700929954, 40500000035000000000000000000000185),
   (-470289883299576395869376271975867561327, -161632149487910212956722079682140588259, 40500000035000000000000000000000186),
   (-470289875014913191349305790211639038023, -161632158029375367276859767350213864643, 40500000038000000000000000000000199),
   (-470289867585906317580212275163385640541, -161632167049410815001520637304487568094, 40500000038000000000000000000000200),
   (-470289866877017741826890567392079240124, -161632167780493144259508912267566971984, 40500000038000000000000000000000199),
   (-470289866877304535322309204332231158309, -161632167780653611543444756830557087376, 40500000037000000000000000000000197),
   (-470289866879025296294821025973142667416, -161632167781616415247059824208497779727, 40500000037000000000000000000000197),
   (-470285868513661769189033741723725230979, -161636290085394337594058939382975698744, 40500000037000000000000000000000198),
   (-470281226491724048200202857249326132499, -161633692771772460075977610386184691298, 40500000037000000000000000000000199),
   (-470281226489426794068287341985838738416, -161633692773202737907223242832908823137, 40500000037000000000000000000000194),
   (-470281226485888952378994981878812895949, -161633692776850243033817261167094265440, 40500000036000000000000000000000193),
   (-470281226464661902243240821236657841145, -161633692798735273793381371172206919257, 40500000036000000000000000000000193),
   (-470281057009394954731272834782420098985, -161633597984777251495439238508822227072, 40500000036000000000000000000000194),
   (-469663088935701802929535636393194545740, -162270721367761848215354130130279410839, 40500000036000000000000000000000190),
   (-469045120842826454610612202471815800047, -162907844785029627488358764403377107118, 40500000026000000000000000000000126),
   (-465337312285574364697071598943543325888, -166730585288636303126386570041963284791, 40500000026000000000000000000000126),
   (-466582612072869210337531458039752082984, -167647898933636960854645143083229616144, 40500000026000000000000000000000119),
   (-467828310348173608860741249748358928272, -168565599085974537875410122642768242410, 9606834734232158822361627630724341),
   (-475302500000000000000000000000000000000, -174071800000000000000000000000000000000, 10000000000000000000000000000000000),
   (-494317900000000000000000000000000000000, -175076000000000000000000000000000000000, 9300000000000000000000000000000000),
   (-469311200000000000000000000000000000000, -161084200000000000000000000000000000000, 5700000000000000000000000000000000),
   (-457305800000000000000000000000000000000, -150081500000000000000000000000000000000, 4700000000000000000000000000000000),
   (-452292700000000000000000000000000000000, -154068300000000000000000000000000000000, 7900000000000000000000000000000000),
   (-400251500000000000000000000000000000000, -190085500000000000000000000000000000000, 9500000000000000000000000000000000),
   (-439283900000000000000000000000000000000, -219114300000000000000000000000000000000, 7800000000000000000000000000000000),
   (-448295900000000000000000000000000000000, -235135000000000000000000000000000000000, 5900000000000000000000000000000000),
   (-479329000000000000000000000000000000000, -218142100000000000000000000000000000000, 2100000000000000000000000000000000),
   (-494326300000000000000000000000000000000, -193102600000000000000000000000000000000, 6500000000000000000000000000000000),
   (-480326457273871082698783263878282751148, -205042398271260154619306322227798020350, 6664583015149201085098800718550681),
   (-477993150152849596481913807857996543006, -207032364649803513722524042599097690408, 40500000002000000000000000000000001),
   (-475961323660152195948744036896521337744, -208632188852313813777744731610765771090, 40500000002000000000000000000000002),
   (-480643029772548904499301837857458407366, -212249956392202842078839041960722099713, 40500000002000000000000000000000003),
   (-481724160711392061669123509773525398650, -213085395508417298456268244882232920777, 40500000002000000000000000000000004),
   (-480261468434435717250386277255005480849, -216536641449240817299400602675290553009, 40500000002000000000000000000000005),
   (-472176850708885663979016899148363333632, -215623754772747965905026455156595621888, 40500000002000000000000000000000006),
   (-469736006026433389935332926604504101120, -214309199796654037205997212905379363646, 40500000002000000000000000000000007),
   (-468761235306585193521465008934784279264, -214905824593473001582250460873703140310, 40500000002000000000000000000000001),
   (-467552673119930165875541436229815096512, -215936549651548287070500395034602691695, 6814752410052253744299292446967641),
   (-460301300000000000000000000000000000000, -222120900000000000000000000000000000000, 6900000000000000000000000000000000),
   (-431272900000000000000000000000000000000, -192086400000000000000000000000000000000, 9600000000000000000000000000000000),
   (-417268200000000000000000000000000000000, -156069700000000000000000000000000000000, 7900000000000000000000000000000000),
   (-473318800000000000000000000000000000000, -134073300000000000000000000000000000000, 4100000000000000000000000000000000),
   (-504330000000000000000000000000000000000, -176085200000000000000000000000000000000, 7600000000000000000000000000000000),
   (-479490309269348063651799851527721901593, -164527278345195960067274954326020142795, 8869784151838646084993513132721882),
   (-475350360814239407593766493449008885192, -162600958069395286745154113380356833260, 40500000015000000000000000000000049),
   (-471218656259535825696384992705586822519, -160682633838431616824209923507225905422, 40500000015000000000000000000000050),
   (-470286891269640932745999307311454385027, -161643281000148521690556799833773184824, 40500000015000000000000000000000051),
   (-470279112921654580510932997455042486377, -161638928842952432514326833178160916850, 40500000015000000000000000000000052),
   (-470277816530323521805088612478973836602, -161638203483419750984955172068892205521, 40500000025000000000000000000000112),
   (-470277053304225007027848385757615446539, -161637995259332122693998642298500667952, 40500000025000000000000000000000113),
   (-470281761580188247191955792675008248864, -161633141039663301693734362697951086382, 40500000025000000000000000000000114),
   (-469308167881601350187102816522995761152, -161088393899421360714229664061797171200, 40500000025000000000000000000000115),
   (-468157999761444344874357868649447465175, -160034288682131517612812210617153464615, 40500000025000000000000000000000116),
   (-468148820106832518898473206811635671490, -160050555715532340717813176726720430790, 40500000025000000000000000000000117),
   (-468136125929032338930605101846494519980, -160070346406449499860732096910482922596, 40500000025000000000000000000000118),
   (-468059892802259540754544179892848338988, -160189196659956085308460741350359856665, 40500000025000000000000000000000119),
   (-467778059100010366808025126631591681149, -159935593464965474831426436167966246021, 40500000025000000000000000000000112),
   (-467495600195096455391690234739597152461, -159681589251444458090791813639510889202, 40500000014000000000000000000000049),
   (-465800846765612986893680883387629980335, -158157563970318357646984078468778748283, 40500000014000000000000000000000048),
   (-465156911513382560194583614332254268859, -157857940545987163697414924401810355671, 9602495420665580018261531401548925),
   (-461293300000000000000000000000000000000, -156060200000000000000000000000000000000, 9800000000000000000000000000000000),
   (-458319017470104941283734800465089105050, -159468695218621502882943523601297180583, 8694808623897449991812391020455857),
   (-457823303715122431497690600542603955891, -160036777755058420030100777534846710680, 40500000012000000000000000000000044),
   (-457440235186908506239093128151040078923, -158522788357935277889396973366927565943, 40500000012000000000000000000000045),
   (-454571360837172260842245263309522326544, -163489941077906658027344245929715792787, 40500000012000000000000000000000044),
   (-454569980047907760743217078173941061894, -163490239799663667616964910902803715944, 40500000010000000000000000000000039),
   (-454473279796462982954020926335855803574, -163511160058647076780556024075273537176, 40500000010000000000000000000000039),
   (-453256780449138014395999838521457400177, -165269963426354049215280000976381885488, 40500000010000000000000000000000038),
   (-452405683242118298053714147304106343009, -166245311508303470755954286551184473275, 6497517032700343705200266251829543),
   (-447299100000000000000000000000000000000, -172097400000000000000000000000000000000, 4600000000000000000000000000000000),
   (-446306200000000000000000000000000000000, -201130700000000000000000000000000000000, 2000000000000000000000000000000000),
   (-472326800000000000000000000000000000000, -215144500000000000000000000000000000000, 1200000000000000000000000000000000),
   (-516337200000000000000000000000000000000, -220114000000000000000000000000000000000, 8000000000000000000000000000000000),
   (-510339900000000000000000000000000000000, -190104500000000000000000000000000000000, 5700000000000000000000000000000000),
   (-519338400000000000000000000000000000000, -193093600000000000000000000000000000000, 8300000000000000000000000000000000),
   (-495935266141485268192223285226656727986, -152274306953822302305383512479923299989, 8843840296388471474464463744730064),
   (-493547668977758192433909519010942990532, -148109906199137071896009437460091267228, 40500000022000000000000000000000088),
   (-483701544082480733249461338698029151801, -148139173059926184331595631340646951331, 40500000022000000000000000000000089),
   (-483701536726907364605571496838228863896, -148139164211778630988943657257334471333, 40500000022000000000000000000000089),
   (-483701535500978469831589856528262149246, -148139162737087372098501661576782391333, 40500000039000000000000000000000200),
   (-483701379481789009681800643759850998941, -148138975058881974653006192224952282873, 40500000039000000000000000000000201),
   (-483701358241421796196243484124686727672, -148138996957642605014765373677956300910, 40500000039000000000000000000000202),
   (-483696036845489970836496169084505215558, -148144483302325781584381558831877671800, 40500000039000000000000000000000203),
   (-483692605335143339812449291719003283886, -148139834521577805758887883840786401257, 40500000039000000000000000000000204),
   (-483692033416752234641774812158086295274, -148139059724786476454638938008937856166, 40500000039000000000000000000000205),
   (-483691700139912893840664602829516127270, -148138516394710429817838123450815672676, 40500000039000000000000000000000206),
   (-483533855724371460548859301093171391933, -148301253556363011788031970527159449469, 40500000039000000000000000000000207),
   (-483429385878885837700128101641687455503, -148159724795735966121785614035872673077, 40500000028000000000000000000000130),
   (-483412009007312789701168378583272783346, -148136183772143208175467719548636496084, 40500000028000000000000000000000131),
   (-483399084652620760618936223224076117205, -148117077535047887827215476847347995762, 40500000028000000000000000000000132),
   (-470290377383499315565785399923704104112, -161632118954751585045053402859497577228, 40500000028000000000000000000000135),
   (-470290347443786554382210084922739346893, -161632149822513733840553475968049137029, 40500000028000000000000000000000133),
   (-470290167805509987280758194916950803574, -161632335029086626613553914619358495833, 40500000028000000000000000000000133),
   (-470284631972830966147592237045050012547, -161629237608648171004086235221619644216, 40500000028000000000000000000000134),
   (-470284331372682749578718746661540065893, -161629424763269895337291854304851897257, 40500000028000000000000000000000127),
   (-470283868439252184243813170068264284487, -161629902046373424076494044395044028442, 7531953747985905429945818941581861),
   (-461842684784500756939545267285541233495, -170332739357724667210851399521606943188, 7795531522338495165101910755664528),
   (-461417233161947228520053100635816058062, -170771378819484228581127315127884798108, 40500000003000000000000000000000007),
   (-459242386644491417959396411133418795116, -174503302661489266348455395096244676785, 40500000003000000000000000000000008),
   (-459081024700221659789137543287055465802, -174330436917133806964278813936121192078, 40500000003000000000000000000000008),
   (-459054131042843366760761065312661577583, -174301625959741230400249383742767277960, 40500000006000000000000000000000018),
   (-455072529843007859031839497310496651182, -180483461966055804685663382806116430051, 40500000006000000000000000000000019),
   (-454408929643035274410352569310135830115, -181513767967108233733232382650007955400, 40500000008000000000000000000000020),
   (-453745438257005434579764522732528276760, -182543965165088984750975077704121474732, 40500000008000000000000000000000021),
   (-463308326466717651135042858275458514944, -192107808851467006593408164490842734592, 40500000008000000000000000000000022),
   (-469313721909023604638320450559721603072, -204118199736382486653975440345081577472, 40500000008000000000000000000000023),
   (-480341643234221823868456275423375837126, -212639976807589525418584186069793959425, 40500000008000000000000000000000024),
   (-481122021478405011594567970144497775738, -213243010618952843603870147161210440393, 40500000008000000000000000000000025),
   (-479951202975676626135564274039849625489, -216005575697501495675329176066799418033, 40500000008000000000000000000000026),
   (-472326753201874262080043463977157525504, -215144649572064988663976137886531584000, 40500000008000000000000000000000027),
   (-446306042947107748343780324601510232064, -201130790192640725956806271466133782528, 40500000008000000000000000000000028),
   (-446559749732349955979680636491234089592, -193712172801188830543550022492992357511, 40500000008000000000000000000000029),
   (-446559737338681242457575055286537735454, -193712437092975507443587042172134441407, 40500000008000000000000000000000020),
   (-446559571156451044440661388002861547461, -193712696125399221884830876566841048824, 40500000007000000000000000000000020),
   (-446558574063069856339179384300804419498, -193714250319941508532293882935080693320, 40500000007000000000000000000000020),
   (-446255819798713452182480769965974515962, -177088828352269401340128235419544002046, 40500000007000000000000000000000019),
   (-445383223495046337553197058837002940090, -177089304136551805415679684630908296214, 6919172689638916864063073818340759),
   (-411278100000000000000000000000000000000, -177107900000000000000000000000000000000, 3200000000000000000000000000000000),
   (-396265200000000000000000000000000000000, -102051400000000000000000000000000000000, 4000000000000000000000000000000000),
   (-404261500000000000000000000000000000000, -98033100000000000000000000000000000000, 7100000000000000000000000000000000),
   (-421267100000000000000000000000000000000, -99023300000000000000000000000000000000, 9200000000000000000000000000000000),
   (-434268700000000000000000000000000000000, -90004500000000000000000000000000000000, 11700000000000000000000000000000000),
   (-442276400000000000000000000000000000000, -102016400000000000000000000000000000000, 11000000000000000000000000000000000),
   (-459293400000000000000000000000000000000, -124040300000000000000000000000000000000, 9300000000000000000000000000000000),
   (-457301900000000000000000000000000000000, -161082700000000000000000000000000000000, 6000000000000000000000000000000000)]


def wR3Stage2Z3 : List (ℤ × ℤ × ℤ) :=
  [(-472305500000000000000000000000000000000, -175081000000000000000000000000000000000, 8300000000000000000000000000000000),
   (-486311100000000000000000000000000000000, -175074000000000000000000000000000000000, 9700000000000000000000000000000000),
   (-490312400000000000000000000000000000000, -178073600000000000000000000000000000000, 10200000000000000000000000000000000),
   (-711463800000000000000000000000000000000, -169061800000000000000000000000000000000, 11300000000000000000000000000000000),
   (-767491600000000000000000000000000000000, -212072900000000000000000000000000000000, 15100000000000000000000000000000000),
   (-624361500000000000000000000000000000000, -346116700000000000000000000000000000000, 25100000000000000000000000000000000),
   (-579291300000000000000000000000000000000, -336045200000000000000000000000000000000, 38000000000000000000000000000000000),
   (-591319500000000000000000000000000000000, -370102000000000000000000000000000000000, 31400000000000000000000000000000000),
   (-504231300000000000000000000000000000000, -363051600000000000000000000000000000000, 40500000000000000000000000000000000),
   (-473217400000000000000000000000000000000, -369068800000000000000000000000000000000, 37900000000000000000000000000000000),
   (-418188800000000000000000000000000000000, -327055900000000000000000000000000000000, 34600000000000000000000000000000000),
   (-436244900000000000000000000000000000000, -258080100000000000000000000000000000000, 20100000000000000000000000000000000),
   (-421274900000000000000000000000000000000, -233130100000000000000000000000000000000, 6600000000000000000000000000000000),
   (-446559623975983654616696899326352062320, -193710283686470703804617140235111545928, 7157397972226066741889263554857555),
   (-446559805837269923964151206288939389837, -193710000158024591869155005868612957512, 40500000009000000000000000000000029),
   (-446559903537489252731062704165458718634, -193709713751382637046304536094253297224, 40500000009000000000000000000000030),
   (-446306114052522174504811832765025615872, -201130749358084895346955446394153861120, 40500000009000000000000000000000031),
   (-472326774389641499313473181311123324928, -215144581853581647689462865838735360000, 40500000009000000000000000000000032),
   (-479951159121620626939559428802181474193, -216005500634723611287576231025495227057, 40500000009000000000000000000000033),
   (-481121936369841047242911188414350570618, -213243032896849685199146847704349362889, 40500000009000000000000000000000034),
   (-480341600635144949306910093816920721350, -212640031934503122583976255405606366721, 40500000009000000000000000000000035),
   (-469313666714932484007946149116638134272, -204118245130554939898852654975528468480, 40500000009000000000000000000000036),
   (-463308269209138750320993390919103283200, -192107850118801341624993705277018603520, 40500000009000000000000000000000037),
   (-453731099068526566961926961363896587355, -182529723074543196115420425801195753361, 40500000009000000000000000000000038),
   (-454425046024512649310407617033689901021, -181447800905329952480826598025622260405, 40500000009000000000000000000000029),
   (-455119052529124656846147791858393348959, -180365819193439994501191212458213606873, 7346089299189586971628595519422102),
   (-462576422329061183200660672240491725727, -168739504902851726068660522015984411339, 7510485905162930183971497600208363),
   (-463125310791105263390672644146138007250, -167883767566310305976207459176354865615, 40500000027000000000000000000000126),
   (-464395395774672734725907570417415113354, -167700952860988805676064681363835992358, 40500000027000000000000000000000127),
   (-470280618380045494971184341552192747665, -161633352516969244463295432343321850712, 40500000027000000000000000000000126),
   (-470280681044121445867937874232532825346, -161633387578901362246017441416730402690, 40500000024000000000000000000000111),
   (-470285868513197869527378506470246347651, -161636290082223412118972601678209226552, 40500000024000000000000000000000111),
   (-470290047224304931279259485430219500888, -161631981842476084197080251568160268659, 40500000024000000000000000000000112),
   (-470290077163823285822914133033803823335, -161631950974914368116786377087175054054, 40500000040000000000000000000000215),
   (-470290106637829444065539760804664706166, -161631920939334515645244945665906590809, 40500000040000000000000000000000216),
   (-470290341967772949887700877596274680874, -161632052611626483188444006538416785012, 40500000040000000000000000000000217),
   (-470290381189430200858061063728209676659, -161632074557008477778977183350501817380, 40500000063000000000000000000000447),
   (-470290421272007709448735990350900450657, -161632096984094338156356277195519497228, 40500000063000000000000000000000448),
   (-470290421787144269583218812939666194929, -161632096452989950508540253559149691389, 40500000063000000000000000000000449),
   (-470290421873000362938965950037793818974, -161632096364472552567237582953088057083, 40500000063000000000000000000000450),
   (-470290421928749964683035214931603984587, -161632096329762670727204594613444082680, 40500000063000000000000000000000451),
   (-470293979526442936581589237042438952460, -161634086884110126577444246583139220105, 40500000063000000000000000000000452),
   (-470294572459391765231348240727578113773, -161634418643168035885817521911421743009, 40500000063000000000000000000000453),
   (-470295165392074796973563612251292473293, -161634750401968139557802033565652395193, 40500000063000000000000000000000454),
   (-470286891269573323193058863743172375427, -161643280999686385432442045546888435512, 40500000063000000000000000000000455),
   (-470279112921835385924410666059793604713, -161638928842629289906998825621773085042, 40500000058000000000000000000000395),
   (-470277816530464742293345054771021282618, -161638203483074459739193850534984540625, 40500000058000000000000000000000396),
   (-470277053304927298687851227071290759691, -161637995259139903431832714223565396528, 40500000058000000000000000000000397),
   (-470281226429553994421375981169553372852, -161633692779038586901874725575526750607, 40500000058000000000000000000000400),
   (-470281226429587341015905858711697241015, -161633692779004206653920072404304881245, 40500000058000000000000000000000398),
   (-470281226429787420583085123964560449996, -161633692778797925166192153376973665074, 40500000058000000000000000000000398),
   (-470281057009327345181257421172876861353, -161633597984315115238961102881835542656, 40500000058000000000000000000000399),
   (-469663088935436006023458787377839202892, -162270721367504042577453117061240532119, 40500000058000000000000000000000400),
   (-469045120842560657703068570344750736623, -162907844784771821851970000729325236398, 40500000058000000000000000000000401),
   (-465337312285013302500045679853342913728, -166730585288682915197650329006285752631, 40500000058000000000000000000000402),
   (-466582612072649592586523586972509193768, -167647898933935087984802819571014408208, 40500000058000000000000000000000403),
   (-467828310347953983898074255528176392080, -168565599086272659692771910051106891498, 40500000058000000000000000000000404),
   (-475302499999869690912141000181498773504, -174071800000363920408836461656478318592, 40500000058000000000000000000000405),
   (-494317900001569153456558931599320678400, -175076000000453668733200108345601556480, 40500000058000000000000000000000406),
   (-470295165492621665023490408800432673087, -161634750387258346333290956960656980849, 40500000058000000000000000000000407),
   (-470410601840048088436357481777866974918, -161515735828233901021853586664371430693, 40500000058000000000000000000000392),
   (-470526038187655317262702223360052395085, -161396721268886313103088208880417525464, 40500000052000000000000000000000322),
   (-471218656273298690220770672853164916087, -160682633912800785590495942176694094094, 40500000052000000000000000000000322),
   (-475350360788251211120798533745020415432, -162600958125308289900341865260092866540, 40500000052000000000000000000000323),
   (-479490309243336723482338461035233992217, -164527278401098194447852184852080047819, 40500000052000000000000000000000324),
   (-504330000193186583114335258479542927360, -176085200157895147725653114820155670528, 40500000052000000000000000000000325),
   (-483701554773710212171501038422719453391, -148139161755043940793536357391598007943, 40500000052000000000000000000000326),
   (-484190689665423109367873216177766784437, -147634865002051004466910685767239655350, 40500000052000000000000000000000319),
   (-484679824606742684560128127270282584731, -147130568212440761789800544497439279333, 40500000023000000000000000000000092),
   (-487614634254660135713657593825377386496, -144104787474779305727139696878637023232, 40500000023000000000000000000000092),
   (-483391110222625308154252743509929418211, -136502545492570985097344312843961720307, 40500000023000000000000000000000093),
   (-483437847565524543767632344036254298960, -136230324290876487123559682506998596936, 40500000023000000000000000000000094),
   (-483686263907382434281304217810131191997, -135843034060830146142254674860359822493, 40500000023000000000000000000000095),
   (-485181544539458533910931867098860980557, -133511836460666320889204431307912812700, 40500000023000000000000000000000096),
   (-485182624771817761621724749891806524975, -133520272314758863404603364170804310038, 40500000023000000000000000000000097),
   (-485190210142607265356838717046218253073, -133533502571654907998179082601842198416, 40500000023000000000000000000000098),
   (-485235565771272253444429286146222256220, -133612610981193666381475035194344166508, 40500000023000000000000000000000099),
   (-485028133100418277657531253326547190606, -133936212028186781985761550683627296779, 40500000023000000000000000000000100),
   (-484820486641875972820112755850069874240, -134259940507946628592582940719692503977, 40500000023000000000000000000000101),
   (-483574603762815740966020541131444684781, -136202317821907982425123605607167258978, 40500000023000000000000000000000102),
   (-483729626924732069976357185153116785950, -136603770516658222443493399954882621347, 40500000023000000000000000000000103),
   (-483975437308542983587806108849308439118, -137063450632414632893503472278688656867, 40500000023000000000000000000000104),
   (-485450298639483117242223546547687502195, -139821529509394579328941154212646183782, 40500000023000000000000000000000105),
   (-486265981679221869457959107161200638483, -140410672416482319611394154491928709377, 40500000023000000000000000000000106),
   (-491319715044355722779923742100702625792, -144060829427635649726627453160952692736, 40500000023000000000000000000000107),
   (-491321016972493388877586993623027494118, -130262551404692327201012041484847755827, 40500000023000000000000000000000108),
   (-494950018139425985862875632224431614276, -136085914531009978355484018004107074544, 40500000023000000000000000000000089),
   (-498579034353490798345826640384571614626, -141909277658747392526034111644497151405, 7303883090900905321423227757987348),
   (-532359200000000000000000000000000000000, -196115200000000000000000000000000000000, 4400000000000000000000000000000000),
   (-513345300000000000000000000000000000000, -238143600000000000000000000000000000000, 4600000000000000000000000000000000),
   (-492467807422230328440358500062335791365, -222010610626290004571291366723769329868, 4742244059923439282787002318359257),
   (-488988225325935383180418250072725089926, -219321779064005005333173261177730884846, 40500000001000000000000000000000000),
   (-479750418528914947806596281634674113823, -216478935486434629104760057344034772028, 40500000001000000000000000000000001),
   (-479951097544733683916629275762661953070, -216005430122617395465215955282980447805, 40500000001000000000000000000000001),
   (-479951101829249599651259425472262331103, -216005420013233217036115537716680028279, 40500000044000000000000000000000257),
   (-479951105497777943807904638991823153041, -216005415359097940946434149406320081585, 40500000044000000000000000000000258),
   (-472326798330385011583933601162310189056, -215144505336276990064667212440139726848, 40500000044000000000000000000000259),
   (-446306194396829814383212150575098494976, -201130703217799482915273231159126917120, 40500000044000000000000000000000260),
   (-447299094580013087003348588157495934976, -172097397861353809673068808141528891392, 40500000044000000000000000000000261),
   (-452405679105636965924363517048144509537, -166245307898773935794454286739841514683, 40500000044000000000000000000000262),
   (-453256776109650199348820578857138805105, -165269960049467721285964286453920644144, 40500000044000000000000000000000263),
   (-454132001212868350929178960136475442406, -164004567788940223560170315710721940649, 40500000044000000000000000000000264),
   (-454277872063404709525905357016364881956, -163793669078852307272537987253522156733, 40500000049000000000000000000000284),
   (-454423742913938413636124026075856319330, -163582770368765644398245075724026297553, 40500000049000000000000000000000285),
   (-452297499999994708367972635549823401984, -159079799999995668450278431201532313600, 40500000049000000000000000000000286),
   (-456292200000001271063659094324847575040, -160066999999997290272488277274450198528, 40500000049000000000000000000000287),
   (-456427466071827803318835720290180983556, -160166649888884694412733176688002191977, 40500000049000000000000000000000288),
   (-456450010417132202770397899083347355525, -160183258203699245126779667357321033082, 40500000049000000000000000000000289),
   (-456465305958299483315120270399932457989, -160195680405538886121014685071532431499, 40500000049000000000000000000000290),
   (-455037597973817034472573366457828332056, -162667944199040658483365587704076920047, 40500000049000000000000000000000291),
   (-454799646643097023905565820576994026609, -163079988164571637371890405887539507627, 40500000049000000000000000000000292),
   (-456779503066378044724077607511414769639, -159663100995056171352348613194682390292, 40500000049000000000000000000000293),
   (-457109479136930204459028044554238545360, -159093619800128702232415532198824492368, 40500000049000000000000000000000294),
   (-457439455207483098693758866315478307769, -158524138605190368395439598009988981644, 40500000049000000000000000000000295),
   (-457301899999997476622934111209861939200, -161082700000001017150809373796011606016, 40500000049000000000000000000000296),
   (-464395394519822357625683032128431277572, -167700902587171071787082016345254616351, 40500000049000000000000000000000297),
   (-464395394519366318186110078069846607717, -167700902587641247204711889957200887543, 40500000049000000000000000000000298),
   (-464395394519372796603887906702965505773, -167700902587647213707266350526483750398, 40500000049000000000000000000000284),
   (-464395394519381382190355880606516147829, -167700902587655224025793546605696269574, 40500000045000000000000000000000274),
   (-464395394519432895709163724027820000166, -167700902587703285936956723080971384627, 40500000045000000000000000000000274),
   (-464395394519383844125818071785836070106, -167700902587753857985520209572604593520, 40500000045000000000000000000000275),
   (-464395394519375668861927129745505415096, -167700902587762286660280790654543461669, 40500000046000000000000000000000275),
   (-464395394520371096516080010475088662904, -167700902587671641978429026336935312126, 40500000046000000000000000000000276),
   (-465131453760846922616337103556619926385, -166942027520595806736870417378498080046, 40500000046000000000000000000000275),
   (-465867513000773169257300638672263421583, -166183152452999186422495012213918473625, 40500000042000000000000000000000247),
   (-470283868440330649103081849366124392775, -161629902047419464536242581226440835098, 40500000042000000000000000000000247),
   (-470284331373633074624671219931404038757, -161629424764448047594865112531628829609, 40500000042000000000000000000000248),
   (-470284631972871749360872051693275345795, -161629237610392606939981796262290921272, 40500000042000000000000000000000249),
   (-470289866694040736283232448350991053039, -161632166552302264400527237746676489605, 40500000042000000000000000000000250),
   (-470289866692682269184164041880016098313, -161632166553148050397505286268516039156, 40500000042000000000000000000000243),
   (-470289866690590188264666968296371566370, -161632166555304980116042644890878973539, 40500000034000000000000000000000175),
   (-470289865984035299235475316260385666653, -161632167283761142457645020761203696350, 40500000034000000000000000000000175),
   (-470290167985636137206874996267271586934, -161632336260315370113758167943578272857, 40500000034000000000000000000000176),
   (-470290397041771310744147420033403337622, -161632100104065119582273512696721546067, 40500000034000000000000000000000177),
   (-470290398055472642454355717861547699094, -161632100380624104309988313715079103995, 40500000034000000000000000000000173),
   (-470290399777313157694985412477178059670, -161632101344031835883680281549481832611, 40500000033000000000000000000000164),
   (-470290410108356249138763580170960223124, -161632107124478225325832088555898204307, 40500000033000000000000000000000164),
   (-470290420926224011962904072308070665143, -161632095971286084721694336671420468093, 40500000033000000000000000000000165),
   (-470290421012080105318651209382724997260, -161632095882768686780391666089559404485, 40500000053000000000000000000000326),
   (-470290421082882952868559410355220600161, -161632095821155046889723832242860659724, 40500000053000000000000000000000327),
   (-470295165442390726745559991204739317839, -161634750394903717067404889640054774182, 40500000053000000000000000000000328),
   (-471218656266417257958577832779375869303, -160682633875616201207352932841959999758, 40500000053000000000000000000000329),
   (-475350360801245309357282513597014650312, -162600958097351788322747989320224849900, 40500000053000000000000000000000330),
   (-479490309256342393567069156281477946905, -164527278373147077257563569589050095307, 40500000053000000000000000000000331),
   (-504330000096593291557167558871027286016, -176085200078947573862826522225705746432, 40500000053000000000000000000000332),
   (-483701545689968796055428473349783631417, -148139149500909070271559009951549876643, 40500000053000000000000000000000333),
   (-484190679416514492372942810584180412274, -147634853956463859853360508537213627503, 40500000053000000000000000000000326),
   (-484679813167863527688398510089264916651, -147130558393709996259919772300156366651, 40500000021000000000000000000000081),
   (-487614615675957739581132707119771942912, -144104785017186814699275354877812801536, 40500000021000000000000000000000081),
   (-483391094495907078988067896277644926435, -136502548168481607169827875409962032627, 40500000021000000000000000000000082),
   (-483437833251898036206026171097800651600, -136230318736248043483840408557324518728, 40500000021000000000000000000000083),
   (-483686251241795009880310455561854093501, -135843025936848048596122846995707604125, 40500000021000000000000000000000084),
   (-485181554210005620156683098752992643405, -133511793513827529305394835478414399644, 40500000021000000000000000000000085),
   (-485182639316394483033913040913835587119, -133520267430659531308894877529225900054, 40500000021000000000000000000000086),
   (-485190223196442378815708582106346513169, -133533495087432920575378008913890363280, 40500000021000000000000000000000087),
   (-485235583365535389987912936918935072860, -133612611416298344773442483965556773996, 40500000021000000000000000000000088),
   (-485028145767180301275468647989667103566, -133936220150337636073668910871429224459, 40500000021000000000000000000000078),
   (-484820499307463397221106518098346972736, -134259948631928726138712516784531037097, 40500000017000000000000000000000059),
   (-483574620549161972894933738750426187757, -136202319521475266528974152263141912930, 40500000017000000000000000000000059),
   (-483729640629128044331357342379799596318, -136603764235113389526851721896967597987, 40500000017000000000000000000000054),
   (-483975450577653718668347132072563839566, -137063443536860375010258927213712928227, 40500000016000000000000000000000054),
   (-485450310268807764690285870229149299059, -139821519347342287910702159114184909670, 40500000016000000000000000000000053),
   (-486265990489553957831044424881446435347, -140410660218357938421549759589338384641, 8084165367814906189840212759073255),
   (-491319700000000000000000000000000000000, -144060800000000000000000000000000000000, 8000000000000000000000000000000000),
   (-491346700000000000000000000000000000000, 142094400000000000000000000000000000000, -1000000000000000000000000000000000),
   (-338226100000000000000000000000000000000, 154125300000000000000000000000000000000, 3500000000000000000000000000000000),
   (-224137300000000000000000000000000000000, 109108800000000000000000000000000000000, 6500000000000000000000000000000000),
   (-314197900000000000000000000000000000000, 15047000000000000000000000000000000000, 7300000000000000000000000000000000),
   (-401272000000000000000000000000000000000, -65031000000000000000000000000000000000, 2900000000000000000000000000000000),
   (-435285300000000000000000000000000000000, -174089800000000000000000000000000000000, 6400000000000000000000000000000000),
   (-445274856145792428110597125625984714151, -180258064093338520109844898545154906291, 6957942879731837269281192620674611),
   (-446129391224583891166114181219786585700, -180785714968520568483320984986165047135, 40500000004000000000000000000000008),
   (-445995640312692608487646394047562952618, -195519643113045535473818858097789677128, 40500000004000000000000000000000009),
   (-446390783199766412576811096927964273622, -194984384004514169883930988707761169646, 40500000004000000000000000000000009),
   (-446456640347612046591671880741364493789, -194895174153092275618949677142756418399, 40500000005000000000000000000000009),
   (-446467087211987652959617295979473616868, -194804069344140324817124052983670022608, 40500000005000000000000000000000010),
   (-446249613572534590865437868947406848000, -201163196563732013907290070868666875904, 40500000005000000000000000000000011),
   (-472309938554727520614986890788659527680, -215198391072523328440017649064902393856, 40500000005000000000000000000000012),
   (-479986005627099193213581472845765158801, -216065145642264821981898847866567244465, 40500000005000000000000000000000013),
   (-481189563775627893067845612018817643642, -213225330843147837955237267393888602825, 40500000005000000000000000000000014),
   (-480375449932134000657892121915619723206, -212596227997719822734869886303913438721, 40500000005000000000000000000000015),
   (-469357524031087112734678902275800301568, -204082174845992983315522825480010989568, 40500000005000000000000000000000016),
   (-463353766176098733142422906566483116032, -192075059026638330114122120917935980544, 40500000005000000000000000000000017),
   (-461479370345752188776686551099827189475, -190200475915897086585543000025777942437, 40500000005000000000000000000000018),
   (-462423068932988304879688130125016803335, -190846593118698749831966662185777658288, 40500000005000000000000000000000009),
   (-463405973371132832754018397250014402858, -191453508387456071284542853302095135676, 7970613273673496821769439056708852),
   (-469303400000000000000000000000000000000, -195095000000000000000000000000000000000, 8300000000000000000000000000000000),
   (-452297500000000000000000000000000000000, -159079800000000000000000000000000000000, 6300000000000000000000000000000000),
   (-456292200000000000000000000000000000000, -160067000000000000000000000000000000000, 9000000000000000000000000000000000),
   (-456427466071826062189304970407186197252, -160166649888887057844893465624348971625, 9007115409637199948938468641062277),
   (-456450010417130405887522465475050563461, -160183258203701567485709043228407133562, 40500000011000000000000000000000039),
   (-456465305958295689080611923824434471941, -160195680405539586340206902971246909579, 40500000011000000000000000000000040),
   (-455037597973814492381938956476448723480, -162667944199039190451068401298810168559, 40500000011000000000000000000000041),
   (-454799646643067626265493461918451098737, -163079988164622457802878651020070711723, 40500000030000000000000000000000142),
   (-456779503066380584675196116452072982503, -159663100995057643083280109341881849620, 40500000030000000000000000000000143),
   (-457109479136932744410146558874343296464, -159093619800130173963347019062183705936, 40500000048000000000000000000000277),
   (-457439455207479511269901383701522813881, -158524138605202414907800899593186091916, 40500000048000000000000000000000278),
   (-457301899999994471732493093946930495488, -161082700000002228395369482275134636032, 40500000048000000000000000000000279),
   (-464395394519822116215409465673189051019, -167700902587174861347808113430137157926, 40500000048000000000000000000000280),
   (-470283868439256060921658821002817925447, -161629902046377184200749471250298912794, 40500000048000000000000000000000281),
   (-470284331372686165641857150074738438757, -161629424763274130354053397225071029161, 40500000048000000000000000000000282),
   (-470284631972831112747991904704259191683, -161629237608654441598893032627366008632, 40500000048000000000000000000000283),
   (-470289867585553817246597246728188077985, -161632167049408061100943500177883770645, 40500000048000000000000000000000284),
   (-470289867585549585856879419826939595128, -161632167049411684273360318341158978958, 40500000048000000000000000000000277),
   (-470289867585542717399833457913991850832, -161632167049420020517115668630305889287, 40500000047000000000000000000000277),
   (-470289867585501506657557686436305385053, -161632167049470037979647770365187351263, 40500000047000000000000000000000277),
   (-470289867497191681371951291567319427567, -161632167140902912768066700696065670918, 40500000047000000000000000000000276),
   (-470289867408595404294085473827999400789, -161632167232272945838272730920565856785, 40500000038000000000000000000000200),
   (-470289866877017741826890567392079240124, -161632167780493144259508912267566971984, 40500000038000000000000000000000199),
   (-470289866877304535322309204332231158309, -161632167780653611543444756830557087376, 40500000037000000000000000000000197),
   (-470289866879025296294821025973142667416, -161632167781616415247059824208497779727, 40500000037000000000000000000000197),
   (-470285868513661769189033741723725230979, -161636290085394337594058939382975698744, 40500000037000000000000000000000198),
   (-470281226491724048200202857249326132499, -161633692771772460075977610386184691298, 40500000037000000000000000000000199),
   (-470281226489426794068287341985838738416, -161633692773202737907223242832908823137, 40500000037000000000000000000000194),
   (-470281226485888952378994981878812895949, -161633692776850243033817261167094265440, 40500000036000000000000000000000193),
   (-470281226464661902243240821236657841145, -161633692798735273793381371172206919257, 40500000036000000000000000000000193),
   (-470281057009394954731272834782420098985, -161633597984777251495439238508822227072, 40500000036000000000000000000000194),
   (-469663088935701802929535636393194545740, -162270721367761848215354130130279410839, 40500000036000000000000000000000190),
   (-469045120842826454610612202471815800047, -162907844785029627488358764403377107118, 40500000026000000000000000000000126),
   (-465337312285574364697071598943543325888, -166730585288636303126386570041963284791, 40500000026000000000000000000000126),
   (-466582612072869210337531458039752082984, -167647898933636960854645143083229616144, 40500000026000000000000000000000119),
   (-467828310348173608860741249748358928272, -168565599085974537875410122642768242410, 9606834734232158822361627630724341),
   (-475302500000000000000000000000000000000, -174071800000000000000000000000000000000, 10000000000000000000000000000000000),
   (-494317900000000000000000000000000000000, -175076000000000000000000000000000000000, 9300000000000000000000000000000000),
   (-469311200000000000000000000000000000000, -161084200000000000000000000000000000000, 5700000000000000000000000000000000),
   (-457305800000000000000000000000000000000, -150081500000000000000000000000000000000, 4700000000000000000000000000000000),
   (-452292700000000000000000000000000000000, -154068300000000000000000000000000000000, 7900000000000000000000000000000000),
   (-400251500000000000000000000000000000000, -190085500000000000000000000000000000000, 9500000000000000000000000000000000),
   (-439283900000000000000000000000000000000, -219114300000000000000000000000000000000, 7800000000000000000000000000000000),
   (-448295900000000000000000000000000000000, -235135000000000000000000000000000000000, 5900000000000000000000000000000000),
   (-479329000000000000000000000000000000000, -218142100000000000000000000000000000000, 2100000000000000000000000000000000),
   (-494326300000000000000000000000000000000, -193102600000000000000000000000000000000, 6500000000000000000000000000000000),
   (-480326457273871082698783263878282751148, -205042398271260154619306322227798020350, 6664583015149201085098800718550681),
   (-477993150152849596481913807857996543006, -207032364649803513722524042599097690408, 40500000002000000000000000000000001),
   (-475961323660152195948744036896521337744, -208632188852313813777744731610765771090, 40500000002000000000000000000000002),
   (-480643029772548904499301837857458407366, -212249956392202842078839041960722099713, 40500000002000000000000000000000003),
   (-481724160711392061669123509773525398650, -213085395508417298456268244882232920777, 40500000002000000000000000000000004),
   (-480261468434435717250386277255005480849, -216536641449240817299400602675290553009, 40500000002000000000000000000000005),
   (-472176850708885663979016899148363333632, -215623754772747965905026455156595621888, 40500000002000000000000000000000006),
   (-469736006026433389935332926604504101120, -214309199796654037205997212905379363646, 40500000002000000000000000000000007),
   (-468761235306585193521465008934784279264, -214905824593473001582250460873703140310, 40500000002000000000000000000000001),
   (-467552673119930165875541436229815096512, -215936549651548287070500395034602691695, 6814752410052253744299292446967641),
   (-460301300000000000000000000000000000000, -222120900000000000000000000000000000000, 6900000000000000000000000000000000),
   (-431272900000000000000000000000000000000, -192086400000000000000000000000000000000, 9600000000000000000000000000000000),
   (-417268200000000000000000000000000000000, -156069700000000000000000000000000000000, 7900000000000000000000000000000000),
   (-473318800000000000000000000000000000000, -134073300000000000000000000000000000000, 4100000000000000000000000000000000),
   (-504330000000000000000000000000000000000, -176085200000000000000000000000000000000, 7600000000000000000000000000000000),
   (-479490309269348063651799851527721901593, -164527278345195960067274954326020142795, 8869784151838646084993513132721882),
   (-475350360814239407593766493449008885192, -162600958069395286745154113380356833260, 40500000015000000000000000000000049),
   (-471218656259535825696384992705586822519, -160682633838431616824209923507225905422, 40500000015000000000000000000000050),
   (-470286891269640932745999307311454385027, -161643281000148521690556799833773184824, 40500000015000000000000000000000051),
   (-470279112921654580510932997455042486377, -161638928842952432514326833178160916850, 40500000015000000000000000000000052),
   (-470277816530323521805088612478973836602, -161638203483419750984955172068892205521, 40500000025000000000000000000000112),
   (-470277053304225007027848385757615446539, -161637995259332122693998642298500667952, 40500000025000000000000000000000113),
   (-470281226450546702031540310591110074999, -161633692756863321123969127146018225121, 40500000025000000000000000000000114),
   (-470281226454017850531772915613684587320, -161633692753284576493284415154416598301, 40500000061000000000000000000000435),
   (-470281226456755385211576853111272662009, -161633692751016975584159013538216263257, 40500000061000000000000000000000436),
   (-470285868513472193738562808778052629379, -161636290084098519392328924552819382072, 40500000061000000000000000000000437),
   (-470289866877339672926922379908945658008, -161632167781863018365357660763248305167, 40500000061000000000000000000000438),
   (-470289865986474472132619626165100688989, -161632167283404296643830031674290234078, 40500000061000000000000000000000439),
   (-470289866679116167606953206229803436474, -161632166569292598887015333731331293440, 40500000061000000000000000000000440),
   (-470289866680659990190803147741035783840, -161632166569713786068124131648386737297, 40500000061000000000000000000000435),
   (-470289866683282277633921768687567192967, -161632166571181013708981466671716894753, 40500000041000000000000000000000235),
   (-470289866699016002292633494366755647727, -161632166579984379554125476811697839493, 40500000041000000000000000000000235),
   (-470289866711568487809615935867718059247, -161632166567042801242901325077001424488, 40500000041000000000000000000000236),
   (-470289866713660568729113009451211794500, -161632166564885871524363966454552021988, 40500000043000000000000000000000250),
   (-470289866715385842738395749409651264409, -161632166563384513666606262882364311903, 40500000043000000000000000000000251),
   (-470284631972851357754232144347687842691, -161629237609520388972034016016833189688, 40500000043000000000000000000000252),
   (-470284331373157912101694983159033098853, -161629424763858971466078483280801409961, 40500000043000000000000000000000253),
   (-470283868439791416673447509717194338631, -161629902046896444306368312810742431770, 40500000043000000000000000000000254),
   (-464395394519848183165730047105351961227, -167700902588219196817848761432388679974, 40500000043000000000000000000000255),
   (-464395394519436152471151809133945406815, -167700902587834773794580042685211977648, 40500000043000000000000000000000256),
   (-464395394519367480688722102805377647747, -167700902587770703290701922894015860593, 40500000050000000000000000000000298),
   (-464395394519300915678939380449946649510, -167700902587708676218660544785145100083, 40500000050000000000000000000000299),
   (-464395394519822356837982924611561932292, -167700902587171071806743265205609389343, 40500000050000000000000000000000300),
   (-457301899999997476058163803460512776192, -161082700000001017378463252165209096192, 40500000050000000000000000000000301),
   (-457439455207483098019501180123595150265, -158524138605190370659586204069240808332, 40500000050000000000000000000000302),
   (-457109479136930204936412828801592053200, -159093619800128702509027923703576116560, 40500000050000000000000000000000303),
   (-456779503066378045201462391757694535655, -159663100995056171628961004701044627220, 40500000050000000000000000000000304),
   (-454799646643097018380268124486468494449, -163079988164571646923609848763539091883, 40500000050000000000000000000000305),
   (-455037597973817033994786459379773952536, -162667944199040658207448355930653943023, 40500000050000000000000000000000306),
   (-456465305958299482601992443273855362053, -160195680405538886252621150080426383499, 40500000050000000000000000000000307),
   (-456450010417132202432673075344792053637, -160183258203699245563267916427026134394, 40500000050000000000000000000000308),
   (-456427466071827802991589759009973529348, -160166649888884694856941155218488808041, 40500000050000000000000000000000309),
   (-456292200000001270824762193420388139008, -160066999999997290781782599564269715456, 40500000050000000000000000000000310),
   (-452297499999994709362536899125664808960, -159079799999995669264394858175339167744, 40500000050000000000000000000000311),
   (-454423745622122784129514082037481302196, -163582776104175220969840417544118998615, 40500000050000000000000000000000312),
   (-454277874975502010151971278289371924172, -163793674519446477969980452659557579538, 40500000050000000000000000000000298),
   (-454132004328878582186832501179669849315, -164004572934718988147880388133389623245, 40500000010000000000000000000000039),
   (-453256780449138014395999838521457400177, -165269963426354049215280000976381885488, 40500000010000000000000000000000038),
   (-452405683242118298053714147304106343009, -166245311508303470755954286551184473275, 6497517032700343705200266251829543),
   (-447299100000000000000000000000000000000, -172097400000000000000000000000000000000, 4600000000000000000000000000000000),
   (-446306200000000000000000000000000000000, -201130700000000000000000000000000000000, 2000000000000000000000000000000000),
   (-472326800000000000000000000000000000000, -215144500000000000000000000000000000000, 1200000000000000000000000000000000),
   (-516337200000000000000000000000000000000, -220114000000000000000000000000000000000, 8000000000000000000000000000000000),
   (-510339900000000000000000000000000000000, -190104500000000000000000000000000000000, 5700000000000000000000000000000000),
   (-519338400000000000000000000000000000000, -193093600000000000000000000000000000000, 8300000000000000000000000000000000),
   (-495935266141485268192223285226656727986, -152274306953822302305383512479923299989, 8843840296388471474464463744730064),
   (-493547668977758192433909519010942990532, -148109906199137071896009437460091267228, 40500000022000000000000000000000088),
   (-486163089494662128598601146961371572483, -148131856302555074305038588069248625870, 40500000022000000000000000000000089),
   (-484932326247479451292716418286443002808, -148135514653124741373210113170774852310, 40500000051000000000000000000000312),
   (-483701563050189401735325713162076638829, -148139172966866027491362767951210420447, 40500000051000000000000000000000313),
   (-504330000194300176240929090527507251200, -176085200158805309023582065185500692480, 40500000051000000000000000000000314),
   (-479490309243186785276696815931336613401, -164527278401420433927239836619179505355, 40500000051000000000000000000000315),
   (-475350360788101406323289707311703698888, -162600958125630591454606542638993752044, 40500000051000000000000000000000316),
   (-471218656273378024049701876976142155127, -160682633913229474756345591297878542606, 40500000051000000000000000000000317),
   (-470526038187915865554801512224614257041, -161396721269128170651961032149496980729, 40500000051000000000000000000000318),
   (-470410601840338839138984784766026274026, -161515735828444619967896938958100053749, 40500000057000000000000000000000377),
   (-470295165493123423550123394516940527684, -161634750387114784069176830653927463153, 40500000057000000000000000000000378),
   (-494317900003138306913117865947420426240, -175076000000907337466400216691203112960, 40500000057000000000000000000000379),
   (-475302499999739381824282000362997547008, -174071800000727840817672923312956637184, 40500000057000000000000000000000380),
   (-467828310347734358935407261239274379152, -168565599086570781510133697528165017322, 40500000057000000000000000000000381),
   (-466582612072429974835515716042705258024, -167647898934233215114960495921360246800, 40500000057000000000000000000000382),
   (-465337312284452240303019760763142501568, -166730585288729527268914087970608220471, 40500000057000000000000000000000383),
   (-469045120842294860795524938217685673199, -162907844784514016215581237055273365678, 40500000057000000000000000000000384),
   (-469663088935170209117381938362483860044, -162270721367246236939552103992201653399, 40500000057000000000000000000000385),
   (-470281057009259735631242007563333623721, -161633597983852978982482967254848858240, 40500000057000000000000000000000386),
   (-470281184074604792180419012232580656734, -161633669079715086426678791135433204093, 40500000057000000000000000000000387),
   (-470281205252162301605281846344121828903, -161633680929025437667378095115530595068, 40500000062000000000000000000000440),
   (-470281226429717587525250761775927008752, -161633692778333632253586992219701097596, 40500000062000000000000000000000441),
   (-470281226450544478526646391911374082679, -161633692756861164469478720270091336673, 40500000062000000000000000000000442),
   (-470281226454015744547796584048775781176, -161633692753282298675048700394362453277, 40500000062000000000000000000000443),
   (-470281226456755044563919511385348269049, -161633692751013235472761723141077319257, 40500000062000000000000000000000444),
   (-470285868513471628155715257955228349315, -161636290084094653424733320598305118008, 40500000062000000000000000000000445),
   (-470289866876256683001094825255751003375, -161632167782975128941347712709501927541, 40500000062000000000000000000000446),
   (-470289866877153108888326995062009789451, -161632167783476698989733748179319459090, 40500000062000000000000000000000447),
   (-470289866877155909682638507809521709233, -161632167783474955206162752787470716860, 40500000062000000000000000000000440),
   (-470289866877160222991619321561721267543, -161632167783470508196374915428640232038, 40500000060000000000000000000000429),
   (-470289866877186102845504204074918617404, -161632167783443826137647891275657323107, 40500000060000000000000000000000429),
   (-470290167985627392059252034817910113398, -161632336260255593800746653018569983065, 40500000060000000000000000000000430),
   (-470290397041756625899117402316492782486, -161632100104011467081078740842941619027, 40500000060000000000000000000000431),
   (-470290398055490909015270226106037824406, -161632100380579441643460123983578646011, 40500000060000000000000000000000432),
   (-470290399777336544479295103590396828566, -161632101343990038095032848559108649123, 40500000060000000000000000000000433),
   (-470290410108347503991140618711935073172, -161632107124418449012820573605120110739, 40500000060000000000000000000000434),
   (-470290420407093841952990080403277817485, -161632096506439080715839374689514332887, 40500000060000000000000000000000435),
   (-470290418713114258166765955203766778158, -161632095558634264659022923558237662351, 40500000060000000000000000000000422),
   (-470290417019100294132587176827318946767, -161632094610796102007676594881549317702, 40500000039000000000000000000000215),
   (-470290406855016509927514506568631958420, -161632088923767126099598622821419249811, 40500000039000000000000000000000215),
   (-470290377383499315565785399923704104112, -161632118954751585045053402859497577228, 40500000039000000000000000000000200),
   (-470290347443786554382210084922739346893, -161632149822513733840553475968049137029, 40500000028000000000000000000000133),
   (-470290167805509987280758194916950803574, -161632335029086626613553914619358495833, 40500000028000000000000000000000133),
   (-470284631972830966147592237045050012547, -161629237608648171004086235221619644216, 40500000028000000000000000000000134),
   (-470284331372682749578718746661540065893, -161629424763269895337291854304851897257, 40500000028000000000000000000000127),
   (-470283868439252184243813170068264284487, -161629902046373424076494044395044028442, 7531953747985905429945818941581861),
   (-461842684784500756939545267285541233495, -170332739357724667210851399521606943188, 7795531522338495165101910755664528),
   (-461417233161947228520053100635816058062, -170771378819484228581127315127884798108, 40500000003000000000000000000000007),
   (-459242386644491417959396411133418795116, -174503302661489266348455395096244676785, 40500000003000000000000000000000008),
   (-459081024700221659789137543287055465802, -174330436917133806964278813936121192078, 40500000003000000000000000000000008),
   (-459054131042843366760761065312661577583, -174301625959741230400249383742767277960, 40500000006000000000000000000000018),
   (-455072529843007859031839497310496651182, -180483461966055804685663382806116430051, 40500000006000000000000000000000019),
   (-454408929643035274410352569310135830115, -181513767967108233733232382650007955400, 40500000008000000000000000000000020),
   (-453745438257005434579764522732528276760, -182543965165088984750975077704121474732, 40500000008000000000000000000000021),
   (-463308326466717651135042858275458514944, -192107808851467006593408164490842734592, 40500000008000000000000000000000022),
   (-469313721909023604638320450559721603072, -204118199736382486653975440345081577472, 40500000008000000000000000000000023),
   (-480341643234221823868456275423375837126, -212639976807589525418584186069793959425, 40500000008000000000000000000000024),
   (-481122021478405011594567970144497775738, -213243010618952843603870147161210440393, 40500000008000000000000000000000025),
   (-479951202975676626135564274039849625489, -216005575697501495675329176066799418033, 40500000008000000000000000000000026),
   (-472326753201874262080043463977157525504, -215144649572064988663976137886531584000, 40500000008000000000000000000000027),
   (-446306042947107748343780324601510232064, -201130790192640725956806271466133782528, 40500000008000000000000000000000028),
   (-446559749732349955979680636491234089592, -193712172801188830543550022492992357511, 40500000008000000000000000000000029),
   (-446559737338681242457575055286537735454, -193712437092975507443587042172134441407, 40500000008000000000000000000000020),
   (-446559571156451044440661388002861547461, -193712696125399221884830876566841048824, 40500000007000000000000000000000020),
   (-446558574063069856339179384300804419498, -193714250319941508532293882935080693320, 40500000007000000000000000000000020),
   (-446255819798713452182480769965974515962, -177088828352269401340128235419544002046, 40500000007000000000000000000000019),
   (-445383223495046337553197058837002940090, -177089304136551805415679684630908296214, 6919172689638916864063073818340759),
   (-411278100000000000000000000000000000000, -177107900000000000000000000000000000000, 3200000000000000000000000000000000),
   (-396265200000000000000000000000000000000, -102051400000000000000000000000000000000, 4000000000000000000000000000000000),
   (-404261500000000000000000000000000000000, -98033100000000000000000000000000000000, 7100000000000000000000000000000000),
   (-409840215839560057650438000224877595037, -98357936784608150790649180730034447159, 7788908551481636700023509930390163),
   (-410770001812820067258844333595690527543, -98412076248709509255757377518373521686, 40500000055000000000000000000000342),
   (-411699787785042750271654715982151748817, -98466215713134389533814036628419587828, 40500000055000000000000000000000343),
   (-401271999999049587868313922836409352192, -65031000000602200657302115614063591424, 40500000055000000000000000000000344),
   (-314197899999239030758482814255509798912, 15046999999223577527497446055542259712, 40500000055000000000000000000000345),
   (-224137299998096365676337186513660936192, 109108800000417008777386582407366311936, 40500000055000000000000000000000346),
   (-338226099999834767974438973633023967232, 154125300001102937519318297899201200128, 40500000055000000000000000000000347),
   (-491346700001086700896462797193313517568, 142094400001004571396199812109598457856, 40500000055000000000000000000000348),
   (-491319700001086405600805056458826711040, -144060800002125072603800810244525785088, 40500000055000000000000000000000349),
   (-486265990488917732903760375853175388691, -140410660219238807691808718901411645697, 40500000055000000000000000000000350),
   (-485450310267967970440310950847892009331, -139821519348076125286559595248012714854, 40500000055000000000000000000000351),
   (-483975450576695509723681854139465208398, -137063443537372769826535984695478480355, 40500000055000000000000000000000352),
   (-483729640628138401915521245544352697630, -136603764235567001872500757826843766691, 40500000055000000000000000000000353),
   (-483574620547949772060317300457509980141, -136202319521352534824777631472182325602, 40500000055000000000000000000000354),
   (-484820499306548770807791908618278999616, -134259948631342064947349564441055321001, 40500000055000000000000000000000355),
   (-485028145766265590040232016598070395726, -133936220149751107122807719543801354251, 40500000055000000000000000000000356),
   (-485235583364264846644894539088065130588, -133612611416266924341205179116328146028, 40500000055000000000000000000000357),
   (-485190223195499715677414556007814095633, -133533495087973382449228332417517471632, 40500000055000000000000000000000358),
   (-485182639315344168224648397765333055023, -133520267431012229222122399674418409494, 40500000055000000000000000000000359),
   (-485181554209307276092574181637850630477, -133511793516928870902190507743047096476, 40500000055000000000000000000000360),
   (-483686251242709636293625065041922066621, -135843025937434709787485799407902796957, 40500000055000000000000000000000361),
   (-483437833252931673291734033384400368464, -136230318736649162651903139022023869768, 40500000055000000000000000000000362),
   (-483391094497042760374581402789091007971, -136502548168288370294773707027936271859, 40500000055000000000000000000000363),
   (-487614615677299372729854814247727398912, -144104785017364286057700251366739410944, 40500000055000000000000000000000364),
   (-484679813168643509975502919689583683755, -147130558394466528123880253373330255675, 40500000055000000000000000000000365),
   (-484190679417294474662770090774259126130, -147634853957220391714513717072105647215, 40500000055000000000000000000000366),
   (-483701545691389894329770833718201497145, -148139149501004613292815989017428748707, 40500000055000000000000000000000367),
   (-504330000099997867752128127333736382464, -176085200081730200133142554094602289152, 40500000055000000000000000000000368),
   (-479490309255883989116240611742141832729, -164527278374132256524928005145938048715, 40500000055000000000000000000000369),
   (-475350360800787312773692338759729327560, -162600958098337157370961057537835778028, 40500000055000000000000000000000370),
   (-471218656266659804413817217327740910967, -160682633876926827947258837838937213198, 40500000055000000000000000000000371),
   (-470526038165851877522716921532467787884, -161396721248646969179468625704037289099, 40500000055000000000000000000000372),
   (-470410601815717223040866872233255600703, -161515735810600326051503590348220635083, 40500000059000000000000000000000407),
   (-470295165465584787799755819693832195091, -161634750372549716608454872387197641482, 40500000059000000000000000000000408),
   (-494317900000019260094095375482518241280, -175076000000005568418087498709444067328, 40500000059000000000000000000000409),
   (-475302499999998400560962883347724369920, -174071800000004466829734287699940999168, 40500000059000000000000000000000410),
   (-467828310348170913141320705764945827728, -168565599085978197080461274196737500906, 40500000059000000000000000000000411),
   (-466582612072866514706628217904081323560, -167647898933640620124906582581818660880, 40500000059000000000000000000000412),
   (-465337312285567478110764244084901377216, -166730585288636875251996571926408431927, 40500000059000000000000000000000413),
   (-469045120842823192167778359786470008047, -162907844785026463131938166441894277294, 40500000059000000000000000000000414),
   (-469663088935698540486719797288409358924, -162270721367758683858914970525955337367, 40500000059000000000000000000000415),
   (-470281057009394124878533066143361490857, -161633597984771579145327495835254089856, 40500000059000000000000000000000416),
   (-470281226429193644211622591155515662796, -161633692778884793388099147950129689394, 40500000059000000000000000000000417),
   (-470277053304233627091996677788292045323, -161637995259329763357465440466325723696, 40500000059000000000000000000000418),
   (-470277816530325255172772088498133597498, -161638203483415512813184352212946641361, 40500000059000000000000000000000419),
   (-470279112921656799751671994214831267945, -161638928842948466199243150572954577266, 40500000059000000000000000000000420),
   (-470286891269640102893223636287538623363, -161643281000142849340424968986128815928, 40500000059000000000000000000000421),
   (-470295165414497297075174625152929510297, -161634750379375916742528038696664341285, 40500000059000000000000000000000422),
   (-470295165414492626887841102628851113305, -161634750379374642617470643138377436116, 40500000059000000000000000000000407),
   (-470295165414484694257673737419426924312, -161634750379370204135992649619144572035, 40500000056000000000000000000000376),
   (-470295165414437098476669546162881790359, -161634750379343573247124688503747387549, 40500000056000000000000000000000376),
   (-470295165424606830236576537480421170651, -161634750368858607556710672357366711125, 40500000056000000000000000000000377),
   (-470172169745336333513711085971625173536, -161565931574507524813217268321582660330, 40500000056000000000000000000000373),
   (-470049174066015392290421029101811459684, -161497112780107514199740486797935915648, 40500000054000000000000000000000341),
   (-469311199990089744950680687882929176576, -161084200013707450518879797656055447552, 40500000054000000000000000000000341),
   (-457865763611793501726926612452248817834, -150594695054315837135069267775186059649, 40500000054000000000000000000000342),
   (-457795280670252134756954996018608848532, -151905695661688337172468117238405015889, 40500000054000000000000000000000333),
   (-457724797717358972648818568015950441599, -153216696281447146147829814775775727905, 6700759461353055355812841803985166),
   (-457301900000000000000000000000000000000, -161082700000000000000000000000000000000, 6000000000000000000000000000000000)]


def w157PicZ3 : List (ℤ × ℤ × ℤ) :=
  [(-472305500000000000000000000000000000000, -175081000000000000000000000000000000000, 8300000000000000000000000000000000),
   (-515306990380863697992819285933175384719, -177055083953552781155481318042876554560, 10324322294224454684854363185249983),
   (-591319500000000000000000000000000000000, -370102000000000000000000000000000000000, 31400000000000000000000000000000000),
   (-421274900000000000000000000000000000000, -233130100000000000000000000000000000000, 6600000000000000000000000000000000),
   (-437132700033941908900513344178914272634, -208407205454327986270296526419514540121, 6949582838684787485443344237231570),
   (-443545921863577041855201390799023284939, -198408756321869216996713592144908912062, 7090961358247427921167643540616682),
   (-446281368717461107080540004147826811836, -194144093887034924584774641984146526174, 7151263876516379480370676912453140),
   (-446306114052522174504811832765025615872, -201130749358084895346955446394153861120, 40500000009000000000000000000000031),
   (-479951159121620626939559428802181474193, -216005500634723611287576231025495227057, 40500000009000000000000000000000033),
   (-453731099068526566961926961363896587355, -182529723074543196115420425801195753361, 40500000009000000000000000000000038),
   (-463125310791105263390672644146138007250, -167883767566310305976207459176354865615, 40500000027000000000000000000000126),
   (-464395395774672734725907570417415113354, -167700952860988805676064681363835992358, 40500000027000000000000000000000127),
   (-464395420776414679542633558117620445132, -167700927084465435605546025103421931944, 40500000027000000000000000000000127),
   (-464395420776414679551475114384738828908, -167700927084465435596430476984806986385, 40500000027000000000000000000000127),
   (-464395420776414679558159613647419998930, -167700927084465435589538831121009819295, 40500000027000000000000000000000127),
   (-464395420776414679570350279494806117907, -167700927084465435576970387537941220126, 40500000027000000000000000000000127),
   (-470280618380045494971184341552192747665, -161633352516969244463295432343321850712, 40500000027000000000000000000000126),
   (-470289867557538152996579910803810288459, -161632167078422307032490553925316231401, 40500000080000000000000000000000599),
   (-470285868513197869536590440822950992003, -161636290082223412181939574341196312376, 40500000080000000000000000000000600),
   (-470280618380045494980396137142827721873, -161633352516969244526262327365871520600, 40500000080000000000000000000000602),
   (-464395420946301569922602678830285173273, -167700926909313903858511554293924423401, 40500000080000000000000000000000603),
   (-465131070476872549294573238822524609947, -166942480263532976966017070838134133514, 40500000080000000000000000000000604),
   (-475302499999869690912141000181498773504, -174071800000363920408836461656478318592, 40500000058000000000000000000000405),
   (-504330000193186583114335258479542927360, -176085200157895147725653114820155670528, 40500000052000000000000000000000325),
   (-483701554773710212171501038422719453391, -148139161755043940793536357391598007943, 40500000052000000000000000000000326),
   (-498579034353490798345826640384571614626, -141909277658747392526034111644497151405, 7303883090900905321423227757987348),
   (-532359200000000000000000000000000000000, -196115200000000000000000000000000000000, 4400000000000000000000000000000000),
   (-513345300000000000000000000000000000000, -238143600000000000000000000000000000000, 4600000000000000000000000000000000),
   (-479993058542989245712379558363209395489, -216553605548369155357626159860474912968, 40500000001000000000000000000000001),
   (-479750418528914947806596281634674113823, -216478935486434629104760057344034772028, 40500000001000000000000000000000001),
   (-479939791373607569521520639396505942201, -216032107215140543437886394937796049839, 40500000001000000000000000000000002),
   (-479951057659105554852635332662496412644, -216005524233398142916262604774267022007, 40500000001000000000000000000000002),
   (-479951097544733683916629275762661953070, -216005430122617395465215955282980447805, 40500000001000000000000000000000001),
   (-446306194396829814383212150575098494976, -201130703217799482915273231159126917120, 40500000044000000000000000000000260),
   (-452297499999994708367972635549823401984, -159079799999995668450278431201532313600, 40500000049000000000000000000000286),
   (-457301899999997476622934111209861939200, -161082700000001017150809373796011606016, 40500000049000000000000000000000296),
   (-464395394519825044756268579232524776197, -167700902587171067967394994299292928420, 40500000075000000000000000000000558),
   (-464395420776414679578123577643672308503, -167700927084465435619243932967967978598, 40500000075000000000000000000000560),
   (-470280618380045494977577023478375427217, -161633352516969244506992378047123444568, 40500000075000000000000000000000561),
   (-470285868513197869533771284692722850691, -161636290082223412162669601261910357816, 40500000075000000000000000000000563),
   (-470289867557538552226763953282033460263, -161632167078421895390810652363357225255, 40500000075000000000000000000000564),
   (-470289867557537789825582273433066546645, -161632167078422683114345365895377617894, 40500000070000000000000000000000523),
   (-470289867557538131330509889368241176580, -161632167078422329380823977629339782542, 40500000085000000000000000000000658),
   (-470285868513197869537953449773585161859, -161636290082223412191256243788454169912, 40500000085000000000000000000000660),
   (-470280618380045494981759125562058200593, -161633352516969244535578985325356336984, 40500000085000000000000000000000662),
   (-464395420946301570442341103303169421849, -167700926909313903322666904979421030121, 40500000085000000000000000000000663),
   (-465131070476872549289214792329379577243, -166942480263532976960819686593405292298, 40500000085000000000000000000000664),
   (-470280618380046601896347204532440941265, -161633352516976810810143018823063527256, 40500000085000000000000000000000666),
   (-470285868513198976469215559086966849603, -161636290082230978475149764895534063928, 40500000085000000000000000000000668),
   (-470289866876726048288534770801192806165, -161632167783241298679801361440930836844, 40500000034000000000000000000000177),
   (-470290167985636137206874996267271586934, -161632336260315370113758167943578272857, 40500000034000000000000000000000176),
   (-470295165442390726745559991204739317839, -161634750394903717067404889640054774182, 40500000053000000000000000000000328),
   (-483701545689968796055428473349783631417, -148139149500909070271559009951549876643, 40500000053000000000000000000000333),
   (-338226100000000000000000000000000000000, 154125300000000000000000000000000000000, 3500000000000000000000000000000000),
   (-430741092485773695611999905913017935954, -159519446095718331211907557896077136696, 5932396847709805712530088838647317),
   (-435285300000000000000000000000000000000, -174089800000000000000000000000000000000, 6400000000000000000000000000000000),
   (-446129391224583891166114181219786585700, -180785714968520568483320984986165047135, 40500000004000000000000000000000008),
   (-446249613572534590865437868947406848000, -201163196563732013907290070868666875904, 40500000005000000000000000000000011),
   (-472309938554727520614986890788659527680, -215198391072523328440017649064902393856, 40500000005000000000000000000000012),
   (-479986005627099193213581472845765158801, -216065145642264821981898847866567244465, 40500000005000000000000000000000013),
   (-481189563775627893067845612018817643642, -213225330843147837955237267393888602825, 40500000005000000000000000000000014),
   (-459356065223683830580974473167084456909, -174028473004311321079149697811182009329, 7130131333676410020166468480596083),
   (-457301899999994471732493093946930495488, -161082700000002228395369482275134636032, 40500000048000000000000000000000279),
   (-464395394519822116215409465673189051019, -167700902587174861347808113430137157926, 40500000048000000000000000000000280),
   (-464395420776414679579011030362991563799, -167700927084465435654801293807616840806, 40500000074000000000000000000000554),
   (-464395420861358124855482626444797284829, -167700926996889669648736844477942272466, 40500000074000000000000000000000555),
   (-464395420946301570179491338265268111024, -167700926909313903593662147082833139695, 40500000074000000000000000000000556),
   (-464395420946301570355717871999618487169, -167700926909313903411974512066996177273, 40500000074000000000000000000000556),
   (-464395420946301570485653074252603171352, -167700926909313903278012735129159259194, 40500000074000000000000000000000556),
   (-464395420946301570572276354881933097555, -167700926909313903188705077188269033742, 40500000074000000000000000000000556),
   (-470280618380045494982213460704669671569, -161633352516969244538684576732416602968, 40500000074000000000000000000000555),
   (-470285868513197869538407791760083266435, -161636290082223412194361839024819902264, 40500000074000000000000000000000557),
   (-470289867557538109842808967985382862526, -161632167078422351624848928872348887091, 40500000047000000000000000000000277),
   (-470289866877017741826890567392079240124, -161632167780493144259508912267566971984, 40500000038000000000000000000000199),
   (-470289866879025296294821025973142667416, -161632167781616415247059824208497779727, 40500000037000000000000000000000197),
   (-470285868513661769189033741723725230979, -161636290085394337594058939382975698744, 40500000037000000000000000000000198),
   (-466582612072869210337531458039752082984, -167647898933636960854645143083229616144, 40500000026000000000000000000000119),
   (-494317900000000000000000000000000000000, -175076000000000000000000000000000000000, 9300000000000000000000000000000000),
   (-470295165450681553322779815855729820963, -161634750364216236359922365905545334209, 5841653061877560492268365561254678),
   (-457305800000000000000000000000000000000, -150081500000000000000000000000000000000, 4700000000000000000000000000000000),
   (-428625351572128538812133905804947687361, -170448237853015149379637877063596499597, 8627649583110964733722238355612164),
   (-421545376631593949671094683685938497208, -175348218511190256871598820910102302761, 8845322501968626406121467339386841),
   (-400251500000000000000000000000000000000, -190085500000000000000000000000000000000, 9500000000000000000000000000000000),
   (-448295900000000000000000000000000000000, -235135000000000000000000000000000000000, 5900000000000000000000000000000000),
   (-479329000000000000000000000000000000000, -218142100000000000000000000000000000000, 2100000000000000000000000000000000),
   (-480401399787167232426898748483975214798, -216351620749016561890918284446900616051, 2414627237138406425046807980735929),
   (-494326300000000000000000000000000000000, -193102600000000000000000000000000000000, 6500000000000000000000000000000000),
   (-481724160711392061669123509773525398650, -213085395508417298456268244882232920777, 40500000002000000000000000000000004),
   (-480261468434435717250386277255005480849, -216536641449240817299400602675290553009, 40500000002000000000000000000000005),
   (-472176850708885663979016899148363333632, -215623754772747965905026455156595621888, 40500000002000000000000000000000006),
   (-460301300000000000000000000000000000000, -222120900000000000000000000000000000000, 6900000000000000000000000000000000),
   (-431272900000000000000000000000000000000, -192086400000000000000000000000000000000, 9600000000000000000000000000000000),
   (-424763758792629064885127314713303223075, -175346463684083432079813559436091326093, 8809869540045085600171116483224595),
   (-417268200000000000000000000000000000000, -156069700000000000000000000000000000000, 7900000000000000000000000000000000),
   (-473318800000000000000000000000000000000, -134073300000000000000000000000000000000, 4100000000000000000000000000000000),
   (-470295165425656486890553436542662738163, -161634750367877350423315325805838843170, 40500000015000000000000000000000051),
   (-470286891269640932745999307311454385027, -161643281000148521690556799833773184824, 40500000015000000000000000000000051),
   (-470281226456755385211576853111272662009, -161633692751016975584159013538216263257, 40500000061000000000000000000000436),
   (-470285868513472193738562808778052629379, -161636290084098519392328924552819382072, 40500000061000000000000000000000437),
   (-470289866875987276148262575899566776565, -161632167781108108573534419025177794806, 40500000073000000000000000000000547),
   (-470285868513198976468761217100468745091, -161636290082230978472044169659168331576, 40500000073000000000000000000000548),
   (-470280618380046601895892869389829470353, -161633352516976810807037427416003261272, 40500000073000000000000000000000550),
   (-464395420946301570572278287234260868901, -167700926909313903188703084953573423538, 40500000078000000000000000000000578),
   (-464395420946301570485654683439444000482, -167700926909313903278011076073532141554, 40500000078000000000000000000000579),
   (-464395420946301570355720373287219454250, -167700926909313903411971933263673293663, 40500000078000000000000000000000579),
   (-464395420946301570179487533612288761186, -167700926909313903593666069633413701504, 40500000078000000000000000000000579),
   (-464395420776414679621026545911790615721, -167700927084465435609472896401611234099, 40500000078000000000000000000000578),
   (-464395420776414679555113325740452818852, -167700927084465435624847214218943174788, 40500000077000000000000000000000572),
   (-464395420776414679566810381678690068821, -167700927084465435612787677070752486554, 40500000077000000000000000000000572),
   (-464395394519822356837982924611561932292, -167700902587171071806743265205609389343, 40500000050000000000000000000000300),
   (-457301899999997476058163803460512776192, -161082700000001017378463252165209096192, 40500000050000000000000000000000301),
   (-452297499999994709362536899125664808960, -159079799999995669264394858175339167744, 40500000050000000000000000000000311),
   (-446306200000000000000000000000000000000, -201130700000000000000000000000000000000, 2000000000000000000000000000000000),
   (-479951229503308587070816093778917092431, -216005423836563449172205219176247625353, 2378042476834984278296707998487545),
   (-479979919041545855538964004924047259564, -216008663358591653997711486886509844410, 2382475266812203880559032262454361),
   (-480235364246754387297433376678986436282, -216037507335180910141116535305432877119, 2421943833228733063606487589685798),
   (-480514628518278603117103947350064851320, -216069040877192334497992476013763730362, 2465092658196574018784351925464006),
   (-519338400000000000000000000000000000000, -193093600000000000000000000000000000000, 8300000000000000000000000000000000),
   (-495935266141485268192223285226656727986, -152274306953822302305383512479923299989, 8843840296388471474464463744730064),
   (-504330000194300176240929090527507251200, -176085200158805309023582065185500692480, 40500000051000000000000000000000314),
   (-475302499999739381824282000362997547008, -174071800000727840817672923312956637184, 40500000057000000000000000000000380),
   (-464395420946301569564178365081395245593, -167700926909313904228043114138381379305, 40500000079000000000000000000000588),
   (-470280618380045494979456187033682278033, -161633352516969244519837332448575972184, 40500000079000000000000000000000589),
   (-470280681044121445858752729013757534466, -161633387578901362262433497316782438274, 40500000076000000000000000000000567),
   (-470280618380045494974618941189621807761, -161633352516969244486772513731704619864, 40500000076000000000000000000000568),
   (-464395420776414679577557376044686623383, -167700927084465435596558065738259989606, 40500000076000000000000000000000569),
   (-464395394519821498298767234648503613855, -167700902587167741449645393020922231337, 7715822612057257729840463049688573),
   (-464395394519820210633470034088865019413, -167700902587169069029052660308706398754, 7715822612057297937466197640345945),
   (-464395394519819188533379563380224218537, -167700902587170122811456538820917731865, 7715822612057329852761259394723433),
   (-464395366080628104160840466132214775084, -167700931907898517864162614836970633777, 7715823500077185478999779358502479),
   (-461417233161947228520053100635816058062, -170771378819484228581127315127884798108, 40500000003000000000000000000000007),
   (-481122021478405011594567970144497775738, -213243010618952843603870147161210440393, 40500000008000000000000000000000025),
   (-479951202975676626135564274039849625489, -216005575697501495675329176066799418033, 40500000008000000000000000000000026),
   (-472326753201874262080043463977157525504, -215144649572064988663976137886531584000, 40500000008000000000000000000000027),
   (-446306042947107748343780324601510232064, -201130790192640725956806271466133782528, 40500000008000000000000000000000028),
   (-446255819798713452182480769965974515962, -177088828352269401340128235419544002046, 40500000007000000000000000000000019),
   (-445383223495046337553197058837002940090, -177089304136551805415679684630908296214, 6919172689638916864063073818340759),
   (-432796657990272499211666600218207519374, -177096166977949888223910178969537786361, 5546604410022355217964206092442730),
   (-422227288146466233431805777345876828027, -177101929940760371370617239513992488167, 4394011847925725876552097201502368),
   (-224137299998096365676337186513660936192, 109108800000417008777386582407366311936, 40500000055000000000000000000000346),
   (-224137299998303891994603611159319965726, 109108800000498893313872552152523677978, 40500000055000000000000000000000347),
   (-224137299998511418312870035804978995259, 109108800000580777850358521897681044021, 40500000055000000000000000000000349),
   (-338226099999834767974438973633023967232, 154125300001102937519318297899201200128, 40500000055000000000000000000000347),
   (-483701545691389894329770833718201497145, -148139149501004613292815989017428748707, 40500000055000000000000000000000367),
   (-494317900000019260094095375482518241280, -175076000000005568418087498709444067328, 40500000059000000000000000000000409),
   (-466582612072866514706628217904081323560, -167647898933640620124906582581818660880, 40500000059000000000000000000000412),
   (-465131070476872549291000932535665406875, -166942480263532976962552139642792386314, 40500000084000000000000000000000647),
   (-464395420946301570269095798364460003865, -167700926909313903501280925608003954409, 40500000084000000000000000000000648),
   (-470280618380045494981304798282798452113, -161633352516969244532473447667951886168, 40500000084000000000000000000000649),
   (-470285868513197869537499115650557229571, -161636290082223412188150702301810529080, 40500000084000000000000000000000651),
   (-470289867557538152927287261899084948299, -161632167078422307103942474585302261993, 40500000084000000000000000000000652),
   (-470295165424606830236576537480421170651, -161634750368858607556710672357366711125, 40500000056000000000000000000000377),
   (-457724797717358972648818568015950441599, -153216696281447146147829814775775727905, 6700759461353055355812841803985166),
   (-464395420776414679583778356109244119773, -167700927084465435576635245029461726641, 7087412206787288586918487499750825),
   (-464395420776414679596580828251230751005, -167700927084465435588579901364286132782, 7087412206787288588881062210258254),
   (-464395420776414679610960639320826901475, -167700927084465435601996208736885228541, 7087412206787288591085437524187655),
   (-464395420776414679620245921947604912899, -167700927084465435610659341038094714085, 7087412206787288592508839243880891)]

def ws2_enn (idx x y z : ℕ) : Z3DeltaMove :=
  Z3DeltaMove.expand idx (Int.negSucc x, Int.negSucc y, Int.ofNat z)


def ws2_enp (idx x y z : ℕ) : Z3DeltaMove :=
  Z3DeltaMove.expand idx (Int.negSucc x, Int.ofNat y, Int.ofNat z)


def ws2_con (idx : ℕ) : Z3DeltaMove :=
  Z3DeltaMove.contract idx


def ws2_eqPt (p q : ℤ × ℤ × ℤ) : Bool :=
  fle_eqZ p.1 q.1 && fle_eqZ p.2.1 q.2.1 && fle_eqZ p.2.2 q.2.2


def ws2_eqList : List (ℤ × ℤ × ℤ) → List (ℤ × ℤ × ℤ) → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | p :: ps, q :: qs => ws2_eqPt p q && ws2_eqList ps qs


def ws2_eqOpt (o : Option (List (ℤ × ℤ × ℤ))) (target : List (ℤ × ℤ × ℤ)) : Bool :=
  match o with
  | some V => ws2_eqList V target
  | none => false

