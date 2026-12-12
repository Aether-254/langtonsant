import VirginWidePatch

/-!
# Asymmetric endpoint charges in an occupied three-line strip

The east endpoint is a 4×3 crop (flag false), with its westmost
column restored; the west endpoint after a quarter-turn is a 3×5
crop (flag true), with the bottom two rows restored. Both are open
on the left and bottom, closed on the right and top. The supplied
lists are induction witnesses, checked over every legal entrance.
-/
namespace LangtonsAnt.LowBlack.Caps

def width (b : Bool) : Nat := if b then 3 else 4
def height (b : Bool) : Nat := if b then 5 else 3
def cost (b : Bool) : Nat := if b then 3 else 2
def Inside (b : Bool) (p : Point) : Prop :=
  0 ≤ p.1 ∧ p.1 < (width b : Int) ∧ 0 ≤ p.2 ∧ p.2 < (height b : Int)
def Legal (b : Bool) (p : Point) : Prop :=
  (0 ≤ p.2 → p.1 < (width b : Int)) ∧ (0 ≤ p.1 → p.2 < (height b : Int))
def Gap (b : Bool) (p : Point) : Prop := if b then p.2 ≤ 1 else p.1 = 0
def Edge (b : Bool) (p : Point) : Prop := if b then p.1 = 2 else p.2 = 2

instance (b : Bool) (p : Point) : Decidable (Inside b p) := by unfold Inside;infer_instance
instance (b : Bool) (p : Point) : Decidable (Legal b p) := by unfold Legal;infer_instance
instance (b : Bool) (p : Point) : Decidable (Gap b p) := by unfold Gap;split <;> infer_instance
instance (b : Bool) (p : Point) : Decidable (Edge b p) := by unfold Edge;split <;> infer_instance

def grid (b : Bool) : List Point :=
  (List.range (height b)).flatMap (fun (y : Nat) => (List.range (width b)).map fun (x : Nat) => ((x : Int),(y : Int)))

def entries (b : Bool) : List (Point × Direction) :=
  ((List.range (height b)).map fun (y : Nat) => (((0,y) : Point),Direction.east)) ++
  ((List.range (width b)).map fun (x : Nat) => (((x,0) : Point),Direction.north))

def idx (b : Bool) (p : Point) := p.1.toNat + width b*p.2.toNat

private def set0_0 : List Nat :=
  [0,2,3,8,9,10,11,12,14,15,16,17,18,19,24,25,
  26,27,28,29,30,31,64,65,66,67,70,71,72,73,74,75,
  76,77,78,79,80,81,82,83,86,87,88,89,90,91,92,93,
  94,95,104,105,106,107,108,110,111,120,121,122,123,124,125,126,
  127,514,520,522,523,526,530,531,536,537,538,539,542,543,560,561,
  562,563,568,569,570,571,572,573,574,575,576,578,579,582,584,585,
  586,587,588,589,590,591,592,593,594,595,596,598,599,600,601,602]

private def set0_1 : List Nat :=
  [603,604,605,606,607,616,617,618,619,622,623,624,625,626,627,630,
  631,632,633,634,635,636,637,638,639,840,841,842,843,846,856,857,
  858,859,862,863,872,874,875,878,888,889,890,891,894,895,2056,2058,
  2059,2072,2073,2074,2075,2104,2105,2106,2107,2120,2121,2122,2123,2126,2127,2136,
  2137,2138,2139,2142,2143,2248,2250,2251,2254,2264,2265,2266,2267,2270,2271,2296,
  2297,2298,2299,2300,2301,2302,2303,2568,2570,2571,2584,2585,2586,2587,2616,2617,
  2618,2619,2632,2633,2634,2635,2636,2637,2638,2639,2648,2649,2650,2651,2652,2653]

private def set0_2 : List Nat :=
  [2654,2655,2680,2681,2682,2683,2686,2687,2760,2762,2763,2766,2776,2777,2778,2779,
  2782,2783,2808,2809,2810,2811,2814,2815,2888,2889,2890,2891,2892,2893,2894,2895,
  2904,2905,2906,2907,2908,2909,2910,2911]

private def masks0 := set0_0 ++ set0_1 ++ set0_2

private def set1_0 : List Nat :=
  [0,1,4,5,6,7,32,33,35,36,37,38,39,52,53,54,
  55,128,129,131,132,133,134,135,140,141,143,160,161,163,164,165,
  166,167,172,173,175,180,181,182,183,256,257,260,261,262,263,272,
  273,276,277,278,279,288,289,290,291,292,293,294,295,304,305,307,
  308,309,310,311,384,385,386,387,388,389,390,391,396,397,398,399,
  400,401,403,404,405,406,407,412,413,415,416,417,418,419,420,421,
  422,423,428,429,430,431,432,433,434,435,436,437,438,439,444,445]

private def set1_1 : List Nat :=
  [446,447,1028,1029,1044,1045,1060,1061,1063,1124,1125,1126,1127,1140,1141,1142,
  1143,1156,1157,1172,1173,1184,1185,1186,1187,1188,1189,1190,1191,1192,1193,1196,
  1197,1198,1199,1200,1201,1202,1203,1204,1205,1206,1207,1208,1209,1212,1213,1214,
  1215,1252,1253,1254,1255,1268,1269,1270,1271,1284,1285,1300,1301,1316,1317,1318,
  1319,1332,1333,1335,1380,1381,1382,1383,1396,1397,1398,1399,1412,1413,1428,1429,
  1440,1441,1442,1443,1444,1445,1446,1447,1448,1449,1452,1453,1454,1455,1456,1457,
  1458,1459,1460,1461,1462,1463,1464,1465,1468,1469,1470,1471,1508,1509,1510,1511]

private def set1_2 : List Nat :=
  [1524,1525,1526,1527]

private def masks1 := set1_0 ++ set1_1 ++ set1_2

private def set2_0 : List Nat :=
  [0,2,3,8,9,10,11,32,33,34,35,38,39,40,41,42,
  43,46,47,130,138,139,152,153,154,155,160,162,163,166,168,169,
  170,171,172,174,175,184,185,186,187,190,191,512,513,514,515,520,
  521,522,523,544,545,546,547,550,551,552,553,554,555,558,559,576,
  578,579,584,585,586,587,608,609,610,611,614,615,616,617,618,619,
  622,623,640,641,642,643,648,649,650,651,656,657,658,659,664,665,
  666,667,672,673,674,675,676,677,678,679,680,681,682,683,684,685]

private def set2_1 : List Nat :=
  [686,687,688,689,690,691,694,695,696,697,698,699,702,703,706,714,
  715,728,729,730,731,736,738,739,742,744,745,746,747,748,750,751,
  760,761,762,763,766,767,8322,8330,8331,8338,8346,8347,8352,8353,8354,8355,
  8356,8357,8358,8359,8360,8361,8362,8363,8364,8365,8366,8367,8368,8370,8371,8374,
  8376,8377,8378,8379,8382,8383,8832,8833,8834,8835,8840,8841,8842,8843,8850,8851,
  8858,8859,8864,8865,8866,8867,8868,8869,8870,8871,8872,8873,8874,8875,8876,8877,
  8878,8879,8880,8881,8882,8883,8886,8887,8888,8889,8890,8891,8894,8895,8898,8906]

private def set2_2 : List Nat :=
  [8907,8914,8922,8923,8928,8929,8930,8931,8932,8933,8934,8935,8936,8937,8938,8939,
  8940,8941,8942,8943,8944,8946,8947,8950,8952,8953,8954,8955,8958,8959,9728,9729,
  9730,9731,9736,9737,9738,9739,9760,9761,9762,9763,9766,9767,9768,9769,9770,9771,
  9774,9775,9792,9794,9795,9800,9801,9802,9803,9824,9825,9826,9827,9830,9831,9832,
  9833,9834,9835,9838,9839,9856,9857,9858,9859,9864,9865,9866,9867,9872,9873,9874,
  9875,9880,9881,9882,9883,9888,9889,9890,9891,9892,9893,9894,9895,9896,9897,9898,
  9899,9900,9901,9902,9903,9904,9905,9906,9907,9910,9911,9912,9913,9914,9915,9918]

private def set2_3 : List Nat :=
  [9919,9922,9930,9931,9944,9945,9946,9947,9952,9954,9955,9958,9960,9961,9962,9963,
  9964,9966,9967,9976,9977,9978,9979,9982,9983,10752,10754,10755,10758,10760,10761,10762,
  10763,10766,10767,10776,10777,10778,10779,10782,10783,10784,10785,10786,10787,10788,10789,10790,
  10791,10792,10793,10794,10795,10796,10797,10798,10799,10848,10849,10850,10851,10852,10853,10854,
  10855,10856,10857,10858,10859,10860,10861,10862,10863,10880,10882,10883,10886,10888,10889,10890,
  10891,10894,10895,10904,10905,10906,10907,10910,10911,10912,10913,10914,10915,10916,10917,10918,
  10919,10920,10921,10922,10923,10924,10925,10926,10927,10936,10937,10938,10939,10940,10941,10942]

private def set2_4 : List Nat :=
  [10943,10976,10977,10978,10979,10980,10981,10982,10983,10984,10985,10986,10987,10988,10989,10990,
  10991,11008,11009,11010,11011,11016,11017,11018,11019,11024,11025,11026,11027,11032,11033,11034,
  11035,11040,11041,11042,11043,11044,11045,11046,11047,11048,11049,11050,11051,11052,11053,11054,
  11055,11056,11057,11058,11059,11062,11063,11064,11065,11066,11067,11070,11071,11136,11137,11138,
  11139,11144,11145,11146,11147,11154,11155,11160,11161,11162,11163,11168,11169,11170,11171,11172,
  11173,11174,11175,11176,11177,11178,11179,11180,11181,11182,11183,11184,11185,11186,11187,11190,
  11191,11192,11193,11194,11195,11196,11197,11198,11199,11202,11210,11211,11218,11226,11227,11232]

private def set2_5 : List Nat :=
  [11233,11234,11235,11236,11237,11238,11239,11240,11241,11242,11243,11244,11245,11246,11247,11248,
  11250,11251,11254,11256,11257,11258,11259,11262,11263]

private def masks2 := set2_0 ++ set2_1 ++ set2_2 ++ set2_3 ++ set2_4 ++ set2_5

private def set3_0 : List Nat :=
  [0,1,4,5,6,7,16,17,19,20,21,22,23,28,29,30,
  31,64,65,68,69,70,71,72,73,76,77,78,79,80,81,82,
  83,84,85,86,87,88,89,91,92,93,94,95,260,261,268,269,
  276,277,279,308,309,310,311,316,317,318,319,324,325,332,333,340,
  341,342,343,348,349,351,372,373,374,375,380,381,382,383,1040,1041,
  1042,1043,1044,1045,1046,1047,1104,1105,1106,1107,1108,1109,1110,1111,1112,1113,
  1114,1115,1116,1117,1118,1119,1216,1217,1220,1221,1222,1223,1224,1225,1228,1229]

private def set3_1 : List Nat :=
  [1230,1231,1232,1233,1234,1235,1236,1237,1238,1239,1240,1241,1243,1244,1245,1246,
  1247,1284,1285,1300,1301,1302,1303,1309,1332,1333,1334,1335,1344,1345,1347,1348,
  1349,1350,1351,1356,1357,1360,1361,1363,1364,1365,1366,1367,1372,1373,1374,1375,
  1376,1377,1378,1379,1380,1381,1382,1383,1392,1393,1394,1395,1396,1397,1398,1399,
  1400,1401,1402,1403,1404,1405,1406,1407,1476,1477,1484,1485,1492,1493,1494,1495,
  1500,1501,1503,1524,1525,1526,1527,1532,1533,1534,1535,4096,4097,4100,4101,4102,
  4103,4104,4105,4108,4109,4110,4111,4112,4113,4114,4115,4116,4117,4118,4119,4120]

private def set3_2 : List Nat :=
  [4121,4123,4124,4125,4126,4127,4160,4161,4164,4165,4166,4167,4168,4169,4172,4173,
  4174,4175,4176,4177,4178,4179,4180,4181,4182,4183,4184,4185,4186,4187,4188,4189,
  4190,4191,4356,4357,4364,4365,4372,4373,4374,4375,4380,4381,4383,4400,4401,4402,
  4403,4404,4405,4406,4407,4408,4409,4411,4412,4413,4414,4415,4420,4421,4428,4429,
  4436,4437,4438,4439,4444,4445,4446,4447,4464,4465,4466,4467,4468,4469,4470,4471,
  4472,4473,4474,4475,4476,4477,4478,4479,4608,4609,4612,4613,4614,4615,4624,4625,
  4627,4628,4629,4630,4631,4636,4637,4638,4639,4672,4673,4676,4677,4678,4679,4680]

private def set3_3 : List Nat :=
  [4681,4684,4685,4686,4687,4688,4689,4690,4691,4692,4693,4694,4695,4696,4697,4699,
  4700,4701,4702,4703,4868,4869,4876,4877,4884,4885,4887,4916,4917,4918,4919,4924,
  4925,4926,4927,4932,4933,4940,4941,4948,4949,4950,4951,4956,4957,4959,4980,4981,
  4982,4983,4988,4989,4990,4991,5120,5121,5122,5123,5124,5125,5126,5127,5128,5129,
  5131,5132,5133,5134,5135,5136,5137,5138,5139,5140,5141,5142,5143,5144,5145,5146,
  5147,5148,5149,5150,5151,5184,5185,5186,5187,5188,5189,5190,5191,5192,5193,5194,
  5195,5196,5197,5198,5199,5200,5201,5202,5203,5204,5205,5206,5207,5208,5209,5210]

private def set3_4 : List Nat :=
  [5211,5212,5213,5214,5215,5248,5249,5252,5253,5254,5255,5256,5257,5260,5261,5262,
  5263,5264,5265,5266,5267,5268,5269,5270,5271,5272,5273,5275,5276,5277,5278,5279,
  5312,5313,5316,5317,5318,5319,5320,5321,5324,5325,5326,5327,5328,5329,5330,5331,
  5332,5333,5334,5335,5336,5337,5338,5339,5340,5341,5342,5343,5376,5377,5379,5380,
  5381,5382,5383,5388,5389,5391,5392,5393,5395,5396,5397,5398,5399,5404,5405,5406,
  5407,5408,5409,5410,5411,5412,5413,5414,5415,5420,5421,5422,5423,5424,5425,5426,
  5427,5428,5429,5430,5431,5432,5433,5434,5435,5436,5437,5438,5439,5440,5441,5442]

private def set3_5 : List Nat :=
  [5443,5444,5445,5446,5447,5448,5449,5451,5452,5453,5454,5455,5456,5457,5458,5459,
  5460,5461,5462,5463,5464,5465,5466,5467,5468,5469,5470,5471,5472,5473,5474,5475,
  5476,5477,5478,5479,5480,5481,5482,5483,5484,5485,5486,5487,5488,5489,5490,5491,
  5492,5493,5494,5495,5496,5497,5498,5499,5500,5501,5502,5503,5508,5509,5516,5517,
  5524,5525,5526,5527,5532,5533,5535,5556,5557,5558,5559,5564,5565,5566,5567,5572,
  5573,5580,5581,5588,5589,5590,5591,5596,5597,5598,5599,5616,5617,5618,5619,5620,
  5621,5622,5623,5624,5625,5626,5627,5628,5629,5630,5631,5648,5649,5650,5651,5652]

private def set3_6 : List Nat :=
  [5653,5654,5655,5712,5713,5714,5715,5716,5717,5718,5719,5720,5721,5722,5723,5724,
  5725,5726,5727,5824,5825,5828,5829,5830,5831,5832,5833,5836,5837,5838,5839,5840,
  5841,5842,5843,5844,5845,5846,5847,5848,5849,5851,5852,5853,5854,5855,5892,5893,
  5908,5909,5910,5911,5917,5940,5941,5942,5943,5952,5953,5955,5956,5957,5958,5959,
  5964,5965,5968,5969,5971,5972,5973,5974,5975,5980,5981,5982,5983,5984,5985,5986,
  5987,5988,5989,5990,5991,6000,6001,6002,6003,6004,6005,6006,6007,6008,6009,6010,
  6011,6012,6013,6014,6015,6084,6085,6092,6093,6100,6101,6102,6103,6108,6109,6111]

private def set3_7 : List Nat :=
  [6132,6133,6134,6135,6140,6141,6142,6143]

private def masks3 := set3_0 ++ set3_1 ++ set3_2 ++ set3_3 ++ set3_4 ++ set3_5 ++ set3_6 ++ set3_7

def masks (b : Bool) (a : Int) :=
  if b then (if a = 0 then masks2 else masks3) else (if a = 0 then masks0 else masks1)

def table : List Nat → Nat
  | [] => 0
  | m::ms => 2^m ||| table ms

theorem table_mem (ms : List Nat) (m : Nat) :
    (table ms).testBit m = true ↔ m ∈ ms := by
  induction ms with
  | nil => simp [table]
  | cons b ms ih =>
    rw [table,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,
      List.mem_cons,eq_comm (a := b)]


def check (b : Bool) (a : Int) : Nat → Nat → Point → Direction → Bool
  | 0,m,p,_ => !decide (Legal b p) || (!decide (Inside b p) && (table (masks b a)).testBit m)
  | n+1,m,p,d =>
    if ¬ Legal b p then true
    else if Inside b p then
      let e := turn (m.testBit (idx b p)) d
      check b a n (m ^^^ 2^(idx b p)) (move p e) e
    else (table (masks b a)).testBit m

def cells (b : Bool) (m : Nat) :=
  (grid b).filter fun p => m.testBit (idx b p)

def tests (b : Bool) (a : Int) (m : Nat) : Bool :=
  (entries b).all (fun e =>
    if axisParity ⟨blank.board,e.1,e.2⟩ = a then check b a 30 m e.1 e.2 else true) &&
  ((cells b m).any (fun p => decide (Gap b p)) ||
    !(cells b m).any (fun p => decide (Edge b p)) || decide (cost b ≤ (cells b m).length))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem checked0_0 : set0_0.all (tests false 0) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem checked0_1 : set0_1.all (tests false 0) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem checked0_2 : set0_2.all (tests false 0) = true := by decide +kernel

private theorem accepted0 : masks0.all (tests false 0) = true := by
  simp only [masks0,List.all_append,checked0_0,checked0_1,checked0_2,Bool.true_and]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem checked1_0 : set1_0.all (tests false 1) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem checked1_1 : set1_1.all (tests false 1) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem checked1_2 : set1_2.all (tests false 1) = true := by decide +kernel

private theorem accepted1 : masks1.all (tests false 1) = true := by
  simp only [masks1,List.all_append,checked1_0,checked1_1,checked1_2,Bool.true_and]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem checked2_0 : set2_0.all (tests true 0) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem checked2_1 : set2_1.all (tests true 0) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem checked2_2 : set2_2.all (tests true 0) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem checked2_3 : set2_3.all (tests true 0) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem checked2_4 : set2_4.all (tests true 0) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem checked2_5 : set2_5.all (tests true 0) = true := by decide +kernel

private theorem accepted2 : masks2.all (tests true 0) = true := by
  simp only [masks2,List.all_append,checked2_0,checked2_1,checked2_2,checked2_3,checked2_4,checked2_5,Bool.true_and]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem checked3_0 : set3_0.all (tests true 1) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem checked3_1 : set3_1.all (tests true 1) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem checked3_2 : set3_2.all (tests true 1) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem checked3_3 : set3_3.all (tests true 1) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem checked3_4 : set3_4.all (tests true 1) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem checked3_5 : set3_5.all (tests true 1) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem checked3_6 : set3_6.all (tests true 1) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem checked3_7 : set3_7.all (tests true 1) = true := by decide +kernel

private theorem accepted3 : masks3.all (tests true 1) = true := by
  simp only [masks3,List.all_append,checked3_0,checked3_1,checked3_2,checked3_3,checked3_4,checked3_5,checked3_6,checked3_7,Bool.true_and]

theorem certified (b : Bool) (a : Int) (ha : a = 0 ∨ a = 1) :
    (masks b a).all (tests b a) = true := by
  cases b <;> rcases ha with rfl | rfl
  · exact accepted0
  · exact accepted1
  · exact accepted2
  · exact accepted3

theorem seed (b : Bool) (a : Int) : 0 ∈ masks b a := by
  unfold masks
  split <;> split <;> exact List.mem_cons.mpr (Or.inl rfl)

end LangtonsAnt.LowBlack.Caps

