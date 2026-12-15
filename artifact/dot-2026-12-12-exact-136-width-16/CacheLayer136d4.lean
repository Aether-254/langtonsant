import Exact136SmallRoots
import CursorCache
import CacheLayer136d3

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false

private def payload_0_0_10_9 : Cursor := ⟨(fun sel side => if sel then (if side then [] else [⟨0,1434750292913653456071244100098006647292051456,129⟩,⟨3,1421857576232130796602917692366104073561178120,129⟩,⟨4,1421509124347641745720137250326315183356510212,129⟩,⟨5,1421160672545438430594582011533715927489576960,129⟩]) else (if side then [⟨0,1434750292913653456071244100098006647292051456,195⟩,⟨1,1434401841111450140950478521510657929083093144,195⟩,⟨4,1421509124347641745720137250326315183356510212,195⟩] else [⟨7,1427607030886199760328745215399667214355005514,195⟩])), 3, 6, 5⟩

def cache_0_0_10_9 : Work := Work.root p136_0.q 8 payload_0_0_10_9

theorem cache_0_0_10_9_correct : (((((cache_0_0_10).drop 5).drop 2).drop 1).drop 1).step=cache_0_0_10_9 := by
  have h : ((((((cache_0_0_10).drop 5).drop 2).drop 1).drop 1).step).cursor = payload_0_0_10_9 := asTuple_injective (by rfl)
  change Work.root p136_0.q 8 ((((((cache_0_0_10).drop 5).drop 2).drop 1).drop 1).step).cursor = _
  rw [h] <;> rfl


private def payload_0_0_1_76 : Cursor := ⟨(fun sel side => if sel then (if side then [⟨4,1440848196793045586190407625744896004102307918,129⟩,⟨7,1427955480111522926717312218161105447411269562,129⟩] else [⟨3,1421149931053648916850746736511327958986653774,129⟩]) else (if side then [⟨1,1433694195932968261198307565655881814508568798,195⟩] else [⟨4,1440848196793045586190407625744896004102307918,195⟩,⟨5,1440499744990842271064873047305659302933184586,195⟩])), 3, 5, 6⟩

def cache_0_0_1_76 : Work := Work.root p136_0.q 8 payload_0_0_1_76

theorem cache_0_0_1_76_correct : ((((((((cache_0_0_1).drop 38).drop 19).drop 10).drop 5).drop 2).drop 1).drop 1).step=cache_0_0_1_76 := by
  have h : (((((((((cache_0_0_1).drop 38).drop 19).drop 10).drop 5).drop 2).drop 1).drop 1).step).cursor = payload_0_0_1_76 := asTuple_injective (by rfl)
  change Work.root p136_0.q 8 (((((((((cache_0_0_1).drop 38).drop 19).drop 10).drop 5).drop 2).drop 1).drop 1).step).cursor = _
  rw [h] <;> rfl


private def payload_0_0_2_76 : Cursor := ⟨(fun sel side => if sel then (if side then [⟨8,1427258488778088232158125365108141465495142400,129⟩] else [⟨0,1446946015602576161563729178339905585147297792,129⟩,⟨3,1434053298921053502095402770608003011416424526,129⟩]) else (if side then [⟨0,1446946015602576161563729178339905585147297792,195⟩,⟨1,1446597563800372846442963599752556866938339550,195⟩] else [⟨6,1439802753657407576505686194252695321017057424,195⟩])), 3, 5, 6⟩

def cache_0_0_2_76 : Work := Work.root p136_0.q 8 payload_0_0_2_76

theorem cache_0_0_2_76_correct : ((((((((cache_0_0_2).drop 38).drop 19).drop 10).drop 5).drop 2).drop 1).drop 1).step=cache_0_0_2_76 := by
  have h : (((((((((cache_0_0_2).drop 38).drop 19).drop 10).drop 5).drop 2).drop 1).drop 1).step).cursor = payload_0_0_2_76 := asTuple_injective (by rfl)
  change Work.root p136_0.q 8 (((((((((cache_0_0_2).drop 38).drop 19).drop 10).drop 5).drop 2).drop 1).drop 1).step).cursor = _
  rw [h] <;> rfl


private def payload_0_0_5_9 : Cursor := ⟨(fun sel side => if sel then (if side then [⟨3,1440848199452211462251110865010734772338835534,129⟩,⟨6,1427955482770688802782784420736624822123773882,129⟩,⟨7,1427607030886199124104871932435599659571085394,129⟩,⟨8,1427247793728038010176713612357763826646253646,129⟩] else []) else (if side then [⟨1,1433694152068799339910876816223715113511682200,195⟩] else [⟨3,1440848199452211462251110865010734772338835534,195⟩,⟨4,1440499747650008147130345249881178677645688906,195⟩,⟨7,1427607030886199124104871932435599659571085394,195⟩])), 3, 6, 5⟩

def cache_0_0_5_9 : Work := Work.root p136_0.q 8 payload_0_0_5_9

theorem cache_0_0_5_9_correct : (((((cache_0_0_5).drop 5).drop 2).drop 1).drop 1).step=cache_0_0_5_9 := by
  have h : ((((((cache_0_0_5).drop 5).drop 2).drop 1).drop 1).step).cursor = payload_0_0_5_9 := asTuple_injective (by rfl)
  change Work.root p136_0.q 8 ((((((cache_0_0_5).drop 5).drop 2).drop 1).drop 1).step).cursor = _
  rw [h] <;> rfl


private def payload_0_1_0_1 : Cursor := ⟨(fun sel side => if sel then (if side then [⟨5,187256325586956509286970284051319325161959794671694,129⟩,⟨7,187164981037719722798281998533390237105538624389128,129⟩,⟨8,187119308763016259287042778000923422260598225502212,129⟩,⟨9,187072216373119193139636446314513376603008557121536,129⟩] else [⟨0,188009918118074921217468003374642360525706133782528,129⟩,⟨3,186411388506516240275423236772933001503606058254340,129⟩,⟨4,936281281178729291539028135469760751043451813888,129⟩]) else (if side then [⟨0,188009918118074921217468003374642360525706133782528,195⟩,⟨1,187964245843456528297959017458041389332623676932174,195⟩,⟨4,936281281178729291539028135469760751043451813888,195⟩] else [⟨5,187256325586956509286970284051319325161959794671694,195⟩,⟨6,187210653312338116366830490313449997382549052850250,195⟩,⟨7,187164981037719722798281998533390237105538624389128,195⟩,⟨9,187072216373119193139636446314513376603008557121536,195⟩])), 3, 8, 3⟩

def cache_0_1_0_1 : Work := Work.root p136_0.q 8 payload_0_1_0_1

theorem cache_0_1_0_1_correct : ((((cache_0_1_0).take 5).take 2).drop 1).step=cache_0_1_0_1 := by
  have h : (((((cache_0_1_0).take 5).take 2).drop 1).step).cursor = payload_0_1_0_1 := asTuple_injective (by rfl)
  change Work.root p136_0.q 8 (((((cache_0_1_0).take 5).take 2).drop 1).step).cursor = _
  rw [h] <;> rfl


private def payload_0_1_0_4 : Cursor := ⟨(fun sel side => if sel then (if side then [] else [⟨0,636847659562859897081154781184,129⟩,⟨3,631122143198941777850462633988,129⟩,⟨4,3022314549369839446630334464,129⟩]) else (if side then [⟨0,636847659562859897081154781184,195⟩,⟨1,636692915877348596561406328980,195⟩,⟨4,3022314549369839446630334464,195⟩] else [])), 3, 4, 3⟩

def cache_0_1_0_4 : Work := Work.root p136_0.q 8 payload_0_1_0_4

theorem cache_0_1_0_4_correct : (((((cache_0_1_0).take 5).drop 2).drop 1).drop 1).step=cache_0_1_0_4 := by
  have h : ((((((cache_0_1_0).take 5).drop 2).drop 1).drop 1).step).cursor = payload_0_1_0_4 := asTuple_injective (by rfl)
  change Work.root p136_0.q 8 ((((((cache_0_1_0).take 5).drop 2).drop 1).drop 1).step).cursor = _
  rw [h] <;> rfl


private def payload_0_1_0_6 : Cursor := ⟨(fun sel side => if sel then (if side then [⟨4,1428652386375095438285600922013385286740082762,129⟩,⟨6,1427955482770688803087478626496960727520378888,129⟩,⟨7,1427607030967836450859396194456045697270284292,129⟩,⟨8,1427247744545892281643954821116124239833333760,129⟩] else [⟨0,1434401841110801095714324976909345702344671232,129⟩,⟨3,1422206028034334108546623855813958755284942848,129⟩]) else (if side then [⟨0,1434401841110801095714324976909345702344671232,195⟩,⟨1,1434053389308597780593559398321996984135712846,195⟩] else [⟨4,1428652386375095438285600922013385286740082762,195⟩,⟨5,1428303934572892123160021481092561323941429318,195⟩,⟨6,1427955482770688803087478626496960727520378888,195⟩,⟨8,1427247744545892281643954821116124239833333760,195⟩])), 3, 7, 3⟩

def cache_0_1_0_6 : Work := Work.root p136_0.q 8 payload_0_1_0_6

theorem cache_0_1_0_6_correct : ((((cache_0_1_0).drop 5).take 2).drop 1).step=cache_0_1_0_6 := by
  have h : (((((cache_0_1_0).drop 5).take 2).drop 1).step).cursor = payload_0_1_0_6 := asTuple_injective (by rfl)
  change Work.root p136_0.q 8 (((((cache_0_1_0).drop 5).take 2).drop 1).step).cursor = _
  rw [h] <;> rfl


private def payload_0_1_0_8 : Cursor := ⟨(fun sel side => if sel then (if side then [⟨4,10897094227393280968970171849627763212362,129⟩,⟨6,10891777274840056018485259824612429266948,129⟩,⟨7,10889118149528814522548816919712827703296,129⟩] else [⟨0,10940958436874431014667109022170255736832,129⟩,⟨3,10847912416321793842072535610513305894912,129⟩]) else (if side then [⟨0,10940958436874431014667109022170255736832,195⟩,⟨1,10938299960600296835584119683582695309386,195⟩] else [⟨4,10897094227393280968970171849627763212362,195⟩,⟨5,10894435751119141976024849035795613089862,195⟩,⟨6,10891777274840056018485259824612429266948,195⟩])), 3, 6, 3⟩

def cache_0_1_0_8 : Work := Work.root p136_0.q 8 payload_0_1_0_8

theorem cache_0_1_0_8_correct : (((((cache_0_1_0).drop 5).drop 2).drop 1).take 1).step=cache_0_1_0_8 := by
  have h : ((((((cache_0_1_0).drop 5).drop 2).drop 1).take 1).step).cursor = payload_0_1_0_8 := asTuple_injective (by rfl)
  change Work.root p136_0.q 8 ((((((cache_0_1_0).drop 5).drop 2).drop 1).take 1).step).cursor = _
  rw [h] <;> rfl


private def payload_0_1_0_9 : Cursor := ⟨(fun sel side => if sel then (if side then [] else [⟨0,4858762042098640627449856,129⟩,⟨3,4815079818863181343752192,129⟩]) else (if side then [⟨0,4858762042098640627449856,195⟩,⟨1,4857581441470655241388176,195⟩] else [])), 3, 3, 3⟩

def cache_0_1_0_9 : Work := Work.root p136_0.q 8 payload_0_1_0_9

theorem cache_0_1_0_9_correct : (((((cache_0_1_0).drop 5).drop 2).drop 1).drop 1).step=cache_0_1_0_9 := by
  have h : ((((((cache_0_1_0).drop 5).drop 2).drop 1).drop 1).step).cursor = payload_0_1_0_9 := asTuple_injective (by rfl)
  change Work.root p136_0.q 8 ((((((cache_0_1_0).drop 5).drop 2).drop 1).drop 1).step).cursor = _
  rw [h] <;> rfl


private def payload_0_1_1_0 : Cursor := ⟨(fun sel side => if sel then (if side then [⟨3,634139622044699893541849268232,129⟩,⟨4,633984878322313119273191211012,129⟩,⟨5,633825323135651304875311497216,129⟩] else [⟨0,637002380189783479408285728768,129⟩]) else (if side then [⟨0,637002380189783479408285728768,195⟩,⟨1,636847636504272178888537276494,195⟩] else [⟨3,634139622044699893541849268232,195⟩,⟨5,633825323135651304875311497216,195⟩])), 3, 5, 2⟩

def cache_0_1_1_0 : Work := Work.root p136_0.q 8 payload_0_1_1_0

theorem cache_0_1_1_0_correct : ((cache_0_1_1).take 1).step=cache_0_1_1_0 := by
  have h : (((cache_0_1_1).take 1).step).cursor = payload_0_1_1_0 := asTuple_injective (by rfl)
  change Work.root p136_0.q 8 (((cache_0_1_1).take 1).step).cursor = _
  rw [h] <;> rfl


private def payload_0_1_1_1 : Cursor := ⟨(fun sel side => if sel then (if side then [⟨3,4836920763847724772884484,129⟩,⟨4,4835703278738791222476800,129⟩] else [⟨0,4858724990984506250379264,129⟩]) else (if side then [⟨0,4858724990984506250379264,195⟩,⟨1,4857544390356520864317514,195⟩] else [⟨3,4836920763847724772884484,195⟩])), 3, 4, 2⟩

def cache_0_1_1_1 : Work := Work.root p136_0.q 8 payload_0_1_1_1

theorem cache_0_1_1_1_correct : ((cache_0_1_1).drop 1).step=cache_0_1_1_1 := by
  have h : (((cache_0_1_1).drop 1).step).cursor = payload_0_1_1_1 := asTuple_injective (by rfl)
  change Work.root p136_0.q 8 (((cache_0_1_1).drop 1).step).cursor = _
  rw [h] <;> rfl


private def payload_1_1_0_0 : Cursor := ⟨(fun sel side => if sel then (if side then [⟨5,188717838374660011470485539651894744507995520237712,129⟩,⟨6,188672166100041618550348299165356442825401757859980,129⟩,⟨7,187164981037719640451699007707608315600695199006728,129⟩,⟨9,187072221774080920908771738405195145761098769367040,129⟩] else [⟨0,188009918118074921217468003374642360525706133782528,129⟩,⟨3,187872901283426328786584537911078612112138939924550,129⟩,⟨4,1644201537722613161679230066998479496779506384896,129⟩]) else (if side then [⟨0,188009918118074921217468003374642360525706133782528,59⟩,⟨1,187964245843456528297959017458041389332623676932174,59⟩,⟨4,1644201537722613161679230066998479496779506384896,59⟩] else [⟨5,188717838374660011470485539651894744507995520237712,59⟩,⟨7,187164981037719640451699007707608315600695199006728,59⟩,⟨8,187119308752222845614686270287162587426278402162692,59⟩,⟨9,187072221774080920908771738405195145761098769367040,59⟩])), 3, 8, 3⟩

def cache_1_1_0_0 : Work := Work.root p136_1.q 8 payload_1_1_0_0

theorem cache_1_1_0_0_correct : ((((cache_1_1_0).take 5).take 2).take 1).step=cache_1_1_0_0 := by
  have h : (((((cache_1_1_0).take 5).take 2).take 1).step).cursor = payload_1_1_0_0 := asTuple_injective (by rfl)
  change Work.root p136_1.q 8 (((((cache_1_1_0).take 5).take 2).take 1).step).cursor = _
  rw [h] <;> rfl


private def payload_1_1_1_0 : Cursor := ⟨(fun sel side => if sel then (if side then [⟨3,634139622044699895878329303110,129⟩,⟨4,633984878322452733198119731266,129⟩,⟨5,633825301294706322668362399744,129⟩] else [⟨0,631741094882538875661767426048,129⟩]) else (if side then [⟨0,631741094882538875661767426048,59⟩,⟨1,631586351197027575142018973700,59⟩] else [⟨3,634139622044699895878329303110,59⟩,⟨5,633825301294706322668362399744,59⟩])), 3, 5, 2⟩

def cache_1_1_1_0 : Work := Work.root p136_1.q 8 payload_1_1_1_0

theorem cache_1_1_1_0_correct : ((cache_1_1_1).take 1).step=cache_1_1_1_0 := by
  have h : (((cache_1_1_1).take 1).step).cursor = payload_1_1_1_0 := asTuple_injective (by rfl)
  change Work.root p136_1.q 8 (((cache_1_1_1).take 1).step).cursor = _
  rw [h] <;> rfl


private def payload_1_1_1_1 : Cursor := ⟨(fun sel side => if sel then (if side then [⟨3,4836920763850061252919366,129⟩,⟨4,4835703427359915405738050,129⟩] else [⟨0,4818584718254127308095488,129⟩]) else (if side then [⟨0,4818584718254127308095488,59⟩,⟨1,4817404117626141922033668,59⟩] else [⟨3,4836920763850061252919366,59⟩])), 3, 4, 2⟩

def cache_1_1_1_1 : Work := Work.root p136_1.q 8 payload_1_1_1_1

theorem cache_1_1_1_1_correct : ((cache_1_1_1).drop 1).step=cache_1_1_1_1 := by
  have h : (((cache_1_1_1).drop 1).step).cursor = payload_1_1_1_1 := asTuple_injective (by rfl)
  change Work.root p136_1.q 8 (((cache_1_1_1).drop 1).step).cursor = _
  rw [h] <;> rfl


private def payload_2_1_0_1 : Cursor := ⟨(fun sel side => if sel then (if side then [⟨5,187256325586956509286970284051319325161959794671694,129⟩,⟨7,187164981037719722798281998533390237105538624389128,129⟩,⟨8,187119308763016259287042778000923422260598225502212,129⟩,⟨9,187072216373119193139636446314513376603008557121536,129⟩] else [⟨0,188009918118074921217468003374642360525706133782528,129⟩,⟨3,186411388506516240275423236772933001503606058254340,129⟩,⟨4,936281281178729291539028135469760751043451813888,129⟩]) else (if side then [⟨0,188009918118074921217468003374642360525706133782528,195⟩,⟨1,187964245843456528297959017458041389332623676932174,195⟩,⟨4,936281281178729291539028135469760751043451813888,195⟩] else [⟨5,187256325586956509286970284051319325161959794671694,195⟩,⟨6,187210653312338116366830490313449997382549052850250,195⟩,⟨7,187164981037719722798281998533390237105538624389128,195⟩,⟨9,187072216373119193139636446314513376603008557121536,195⟩])), 3, 8, 3⟩

def cache_2_1_0_1 : Work := Work.root p136_2.q 7 payload_2_1_0_1

theorem cache_2_1_0_1_correct : ((((cache_2_1_0).take 5).take 2).drop 1).step=cache_2_1_0_1 := by
  have h : (((((cache_2_1_0).take 5).take 2).drop 1).step).cursor = payload_2_1_0_1 := asTuple_injective (by rfl)
  change Work.root p136_2.q 7 (((((cache_2_1_0).take 5).take 2).drop 1).step).cursor = _
  rw [h] <;> rfl


private def payload_2_1_0_4 : Cursor := ⟨(fun sel side => if sel then (if side then [] else [⟨0,636847659562859897081154781184,129⟩,⟨3,631122143198941777850462633988,129⟩,⟨4,3022314549369839446630334464,129⟩]) else (if side then [⟨0,636847659562859897081154781184,195⟩,⟨1,636692915877348596561406328980,195⟩,⟨4,3022314549369839446630334464,195⟩] else [])), 3, 4, 3⟩

def cache_2_1_0_4 : Work := Work.root p136_2.q 7 payload_2_1_0_4

theorem cache_2_1_0_4_correct : (((((cache_2_1_0).take 5).drop 2).drop 1).drop 1).step=cache_2_1_0_4 := by
  have h : ((((((cache_2_1_0).take 5).drop 2).drop 1).drop 1).step).cursor = payload_2_1_0_4 := asTuple_injective (by rfl)
  change Work.root p136_2.q 7 ((((((cache_2_1_0).take 5).drop 2).drop 1).drop 1).step).cursor = _
  rw [h] <;> rfl


private def payload_2_1_0_9 : Cursor := ⟨(fun sel side => if sel then (if side then [] else [⟨0,4858762042098640627449856,129⟩,⟨3,4815079818863181343752192,129⟩]) else (if side then [⟨0,4858762042098640627449856,195⟩,⟨1,4857581441470655241388176,195⟩] else [])), 3, 3, 3⟩

def cache_2_1_0_9 : Work := Work.root p136_2.q 7 payload_2_1_0_9

theorem cache_2_1_0_9_correct : (((((cache_2_1_0).drop 5).drop 2).drop 1).drop 1).step=cache_2_1_0_9 := by
  have h : ((((((cache_2_1_0).drop 5).drop 2).drop 1).drop 1).step).cursor = payload_2_1_0_9 := asTuple_injective (by rfl)
  change Work.root p136_2.q 7 ((((((cache_2_1_0).drop 5).drop 2).drop 1).drop 1).step).cursor = _
  rw [h] <;> rfl


end LangtonsAnt.RankPorts.ChartWork
