import Exact136SmallRoots
import CursorCache
import CacheLayer136d2

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false

private def payload_0_0_1 : Cursor := ⟨(fun sel side => if sel then (if side then [⟨0,10940959085916494923839504945789507485696,197⟩,⟨1,10850570891967673471878556831611273347080,197⟩,⟨3,51840267062897399951743320116311883776,197⟩] else [⟨5,10894435751119141996685211407815179763786,197⟩,⟨6,10891777274216753247664891579716313808966,197⟩,⟨7,10889036116697316511699913053607712784384,197⟩]) else (if side then [⟨4,10897094227393280968970180859094760701886,127⟩,⟨5,10894435751119141996685211407815179763786,127⟩,⟨7,10889036116697316511699913053607712784384,127⟩] else [⟨1,10850570891967673471878556831611273347080,127⟩,⟨2,10847912415693539292795567493021567025156,127⟩,⟨3,51840267062897399951743320116311883776,127⟩])), 2, 2, 6⟩

def cache_0_0_1 : Work := Work.root p136_0.q 9 payload_0_0_1

theorem cache_0_0_1_correct : (((((cache_0_0).take 8).take 4).take 2).drop 1).step=cache_0_0_1 := by
  have h : ((((((cache_0_0).take 8).take 4).take 2).drop 1).step).cursor = payload_0_0_1 := asTuple_injective (by rfl)
  change Work.root p136_0.q 9 ((((((cache_0_0).take 8).take 4).take 2).drop 1).step).cursor = _
  rw [h] <;> rfl


private def payload_0_0_10 : Cursor := ⟨(fun sel side => if sel then (if side then [⟨1,83452610847541769714319786686546060,197⟩,⟨2,83432328283194432532595317558214792,197⟩] else [⟨3,83807555728413408943839623322026050,197⟩,⟨4,83117948540642867719462443527438410,197⟩,⟨6,83076755152546094521648632681988162,197⟩]) else (if side then [⟨4,83117948540642867719462443527438410,127⟩,⟨5,83097665971463369034141612062801990,127⟩,⟨6,83076755152546094521648632681988162,127⟩] else [⟨0,83472893416682345445385917826613248,127⟩,⟨1,83452610847541769714319786686546060,127⟩])), 2, 2, 5⟩

def cache_0_0_10 : Work := Work.root p136_0.q 9 payload_0_0_10

theorem cache_0_0_10_correct : (((((cache_0_0).drop 8).take 4).drop 2).take 1).step=cache_0_0_10 := by
  have h : ((((((cache_0_0).drop 8).take 4).drop 2).take 1).step).cursor = payload_0_0_10 := asTuple_injective (by rfl)
  change Work.root p136_0.q 9 ((((((cache_0_0).drop 8).take 4).drop 2).take 1).step).cursor = _
  rw [h] <;> rfl


private def payload_0_0_2 : Cursor := ⟨(fun sel side => if sel then (if side then [⟨1,10938300609008994839995332087849068527756,197⟩,⟨2,10935642132734860660912342749259379507336,197⟩,⟨3,95705125581004813199343108447080808514,197⟩] else [⟨4,10984823944434602337086956115332573184066,197⟩,⟨5,10894435751119141957725390684297457565770,197⟩,⟨7,10889036451354521701141538590161527111746,197⟩]) else (if side then [⟨5,10894435751119141957725390684297457565770,127⟩,⟨6,10891777274211646706043018662564632723526,127⟩,⟨7,10889036451354521701141538590161527111746,127⟩] else [⟨0,10940959085911388382217632028637826400256,127⟩,⟨1,10938300609008994839995332087849068527756,127⟩,⟨3,95705125581004813199343108447080808514,127⟩])), 2, 2, 6⟩

def cache_0_0_2 : Work := Work.root p136_0.q 9 payload_0_0_2

theorem cache_0_0_2_correct : (((((cache_0_0).take 8).take 4).drop 2).take 1).step=cache_0_0_2 := by
  have h : ((((((cache_0_0).take 8).take 4).drop 2).take 1).step).cursor = payload_0_0_2 := asTuple_injective (by rfl)
  change Work.root p136_0.q 9 ((((((cache_0_0).take 8).take 4).drop 2).take 1).step).cursor = _
  rw [h] <;> rfl


private def payload_0_0_5 : Cursor := ⟨(fun sel side => if sel then (if side then [⟨0,83452610852373968269032621991280640,197⟩,⟨1,82762375405201364779798542820573192,197⟩,⟨3,375227285680908494844765378445312,197⟩] else [⟨5,83097665971502365608741757475618890,197⟩,⟨6,83076755152585091096527779170353222,197⟩]) else (if side then [⟨4,83117948540642904770578916495867838,127⟩,⟨5,83097665971502365608741757475618890,127⟩] else [⟨1,82762375405201364779798542820573192,127⟩,⟨2,82742092840854027598074073674940420,127⟩,⟨3,375227285680908494844765378445312,127⟩])), 2, 2, 5⟩

def cache_0_0_5 : Work := Work.root p136_0.q 9 payload_0_0_5

theorem cache_0_0_5_correct : (((((cache_0_0).take 8).drop 4).take 2).drop 1).step=cache_0_0_5 := by
  have h : ((((((cache_0_0).take 8).drop 4).take 2).drop 1).step).cursor = payload_0_0_5 := asTuple_injective (by rfl)
  change Work.root p136_0.q 9 ((((((cache_0_0).take 8).drop 4).take 2).drop 1).step).cursor = _
  rw [h] <;> rfl


private def payload_0_0_6 : Cursor := ⟨(fun sel side => if sel then (if side then [⟨1,83431694767378184401495550339317896,197⟩,⟨2,83411412203030847219771081210462340,197⟩,⟨3,709884490870350269000106895999042,197⟩] else [⟨4,83787268057563409894569175805608002,197⟩,⟨5,83097665971462225196397522341593158,197⟩]) else (if side then [⟨5,83097665971462225196397522341593158,127⟩,⟨6,83076749891299783721317375715049538,127⟩] else [⟨0,83452605745832346396115470310195200,127⟩,⟨1,83431694767378184401495550339317896,127⟩,⟨3,709884490870350269000106895999042,127⟩])), 2, 2, 5⟩

def cache_0_0_6 : Work := Work.root p136_0.q 9 payload_0_0_6

theorem cache_0_0_6_correct : (((((cache_0_0).take 8).drop 4).drop 2).take 1).step=cache_0_0_6 := by
  have h : ((((((cache_0_0).take 8).drop 4).drop 2).take 1).step).cursor = payload_0_0_6 := asTuple_injective (by rfl)
  change Work.root p136_0.q 9 ((((((cache_0_0).take 8).drop 4).drop 2).take 1).step).cursor = _
  rw [h] <;> rfl


private def payload_0_0_9 : Cursor := ⟨(fun sel side => if sel then (if side then [⟨0,83472893416721305266109435548811264,197⟩,⟨1,82783286224117421937507976769175556,197⟩] else [⟨4,83117948540642868007695087421358150,197⟩,⟨5,83097665971501148254237213118431298,197⟩,⟨6,83076752599314243405913574554992640,197⟩]) else (if side then [⟨3,83138231104990241767655730053398462,127⟩,⟨4,83117948540642868007695087421358150,127⟩,⟨6,83076752599314243405913574554992640,127⟩] else [⟨1,82783286224117421937507976769175556,127⟩,⟨2,82763003659770084755783507623018496,127⟩])), 2, 2, 5⟩

def cache_0_0_9 : Work := Work.root p136_0.q 9 payload_0_0_9

theorem cache_0_0_9_correct : (((((cache_0_0).drop 8).take 4).take 2).drop 1).step=cache_0_0_9 := by
  have h : ((((((cache_0_0).drop 8).take 4).take 2).drop 1).step).cursor = payload_0_0_9 := asTuple_injective (by rfl)
  change Work.root p136_0.q 9 ((((((cache_0_0).drop 8).take 4).take 2).drop 1).step).cursor = _
  rw [h] <;> rfl


private def payload_0_1_0 : Cursor := ⟨(fun sel side => if sel then (if side then [⟨1,9007201402224706,197⟩] else [⟨2,36902776823807230018,197⟩,⟨3,36893488147428278338,197⟩]) else (if side then [⟨3,36893488147428278338,127⟩] else [⟨0,36754156902223986688,127⟩,⟨1,9007201402224706,127⟩])), 2, 1, 3⟩

def cache_0_1_0 : Work := Work.root p136_0.q 9 payload_0_1_0

theorem cache_0_1_0_correct : (((cache_0_1).take 2).take 1).step=cache_0_1_0 := by
  have h : ((((cache_0_1).take 2).take 1).step).cursor = payload_0_1_0 := asTuple_injective (by rfl)
  change Work.root p136_0.q 9 ((((cache_0_1).take 2).take 1).step).cursor = _
  rw [h] <;> rfl


private def payload_0_1_1 : Cursor := ⟨(fun sel side => if sel then (if side then [⟨1,2147483714,197⟩] else [⟨2,281477133385794,197⟩]) else (if side then [] else [⟨0,280343253368832,127⟩,⟨1,2147483714,127⟩])), 2, 1, 2⟩

def cache_0_1_1 : Work := Work.root p136_0.q 9 payload_0_1_1

theorem cache_0_1_1_correct : (((cache_0_1).take 2).drop 1).step=cache_0_1_1 := by
  have h : ((((cache_0_1).take 2).drop 1).step).cursor = payload_0_1_1 := asTuple_injective (by rfl)
  change Work.root p136_0.q 9 ((((cache_0_1).take 2).drop 1).step).cursor = _
  rw [h] <;> rfl


private def payload_1_0_11 : Cursor := ⟨(fun sel side => if sel then (if side then [⟨1,82803568793259178269201955855286144,61⟩,⟨2,82783286228911841087477488839311228,61⟩] else [⟨4,83117948540642904306705887133974462,61⟩,⟨5,83097665976258968784739180383846330,61⟩,⟨6,83076752444552258584879212612026368,61⟩]) else (if side then [⟨3,83138231104990241767655661334446018,127⟩,⟨4,83117948540642904306705887133974462,127⟩,⟨6,83076752444552258584879212612026368,127⟩] else [⟨0,83452610852337369464917352878981120,127⟩,⟨1,82803568793259178269201955855286144,127⟩])), 2, 2, 5⟩

def cache_1_0_11 : Work := Work.root p136_1.q 9 payload_1_0_11

theorem cache_1_0_11_correct : (((((cache_1_0).drop 8).take 4).drop 2).drop 1).step=cache_1_0_11 := by
  have h : ((((((cache_1_0).drop 8).take 4).drop 2).drop 1).step).cursor = payload_1_0_11 := asTuple_injective (by rfl)
  change Work.root p136_1.q 9 ((((((cache_1_0).drop 8).take 4).drop 2).drop 1).step).cursor = _
  rw [h] <;> rfl


private def payload_1_0_15 : Cursor := ⟨(fun sel side => if sel then (if side then [⟨1,631586351233763437302480125824,61⟩,⟨2,631431607548252136782715436924,61⟩] else [⟨4,633984878358909370051363880894,61⟩,⟨5,633830098075057827291865038778,61⟩]) else (if side then [⟨3,634139622044699895878313066434,127⟩,⟨4,633984878358909370051363880894,127⟩] else [⟨0,636538112571505586387462668288,127⟩,⟨1,631586351233763437302480125824,127⟩])), 2, 2, 4⟩

def cache_1_0_15 : Work := Work.root p136_1.q 9 payload_1_0_15

theorem cache_1_0_15_correct : (((((cache_1_0).drop 8).drop 4).drop 2).drop 1).step=cache_1_0_15 := by
  have h : ((((((cache_1_0).drop 8).drop 4).drop 2).drop 1).step).cursor = payload_1_0_15 := asTuple_injective (by rfl)
  change Work.root p136_1.q 9 ((((((cache_1_0).drop 8).drop 4).drop 2).drop 1).step).cursor = _
  rw [h] <;> rfl


private def payload_1_0_3 : Cursor := ⟨(fun sel side => if sel then (if side then [⟨1,10853229368870067014100847765132056477568,61⟩,⟨2,10850570892595932835017858426544479813500,61⟩,⟨3,49181790786364693743477442191643115520,61⟩] else [⟨5,10894435751119146753288563045692275441598,61⟩,⟨6,10891777274840215556553342858539480924090,61⟩,⟨7,10889036096412353637237297163816646737920,61⟩]) else (if side then [⟨4,10897094227393280968970171851826787008450,127⟩,⟨5,10894435751119146753288563045692275441598,127⟩,⟨7,10889036096412353637237297163816646737920,127⟩] else [⟨0,10938300609637563690505656283821788119040,127⟩,⟨1,10853229368870067014100847765132056477568,127⟩,⟨3,49181790786364693743477442191643115520,127⟩])), 2, 2, 6⟩

def cache_1_0_3 : Work := Work.root p136_1.q 9 payload_1_0_3

theorem cache_1_0_3_correct : (((((cache_1_0).take 8).take 4).drop 2).drop 1).step=cache_1_0_3 := by
  have h : ((((((cache_1_0).take 8).take 4).drop 2).drop 1).step).cursor = payload_1_0_3 := asTuple_injective (by rfl)
  change Work.root p136_1.q 9 ((((((cache_1_0).take 8).take 4).drop 2).drop 1).step).cursor = _
  rw [h] <;> rfl


private def payload_1_0_7 : Cursor := ⟨(fun sel side => if sel then (if side then [⟨1,82783286228911841263117943043014528,61⟩,⟨2,82763003664564504081393476027039612,61⟩,⟨3,354942322806446036580961270366208,61⟩] else [⟨5,83097665976258968960379634571296702,61⟩,⟨6,83077378614893979547806602337468346,61⟩]) else (if side then [⟨4,83117948540642904761571648522174402,127⟩,⟨5,83097665976258968960379634571296702,127⟩] else [⟨0,83432323490972380227984774832603136,127⟩,⟨1,82783286228911841263117943043014528,127⟩,⟨3,354942322806446036580961270366208,127⟩])), 2, 2, 5⟩

def cache_1_0_7 : Work := Work.root p136_1.q 9 payload_1_0_7

theorem cache_1_0_7_correct : (((((cache_1_0).take 8).drop 4).drop 2).drop 1).step=cache_1_0_7 := by
  have h : ((((((cache_1_0).take 8).drop 4).drop 2).drop 1).step).cursor = payload_1_0_7 := asTuple_injective (by rfl)
  change Work.root p136_1.q 9 ((((((cache_1_0).take 8).drop 4).drop 2).drop 1).step).cursor = _
  rw [h] <;> rfl


private def payload_1_1_0 : Cursor := ⟨(fun sel side => if sel then (if side then [⟨1,166634390951034880,61⟩] else [⟨2,36902776823789404090,61⟩,⟨3,36893489350010470400,61⟩]) else (if side then [⟨3,36893489350010470400,127⟩] else [⟨0,37060404013347389440,127⟩,⟨1,166634390951034880,127⟩])), 2, 1, 3⟩

def cache_1_1_0 : Work := Work.root p136_1.q 9 payload_1_1_0

theorem cache_1_1_0_correct : (((cache_1_1).take 2).take 1).step=cache_1_1_0 := by
  have h : ((((cache_1_1).take 2).take 1).step).cursor = payload_1_1_0 := asTuple_injective (by rfl)
  change Work.root p136_1.q 9 ((((cache_1_1).take 2).take 1).step).cursor = _
  rw [h] <;> rfl


private def payload_1_1_1 : Cursor := ⟨(fun sel side => if sel then (if side then [⟨1,1204738326528,61⟩] else [⟨2,281477115559866,61⟩]) else (if side then [] else [⟨0,282679715577856,127⟩,⟨1,1204738326528,127⟩])), 2, 1, 2⟩

def cache_1_1_1 : Work := Work.root p136_1.q 9 payload_1_1_1

theorem cache_1_1_1_correct : (((cache_1_1).take 2).drop 1).step=cache_1_1_1 := by
  have h : ((((cache_1_1).take 2).drop 1).step).cursor = payload_1_1_1 := asTuple_injective (by rfl)
  change Work.root p136_1.q 9 ((((cache_1_1).take 2).drop 1).step).cursor = _
  rw [h] <;> rfl


private def payload_2_0_1 : Cursor := ⟨(fun sel side => if sel then (if side then [⟨0,10940959085916494923839504945789507485696,197⟩,⟨1,10850570891967673471878556831611273347080,197⟩,⟨3,51840267062897399951743320116311883776,197⟩] else [⟨5,10894435751119141996685211407815179763786,197⟩,⟨6,10891777274216753247664891579716313808966,197⟩,⟨7,10889036116697316511699913053607712784384,197⟩]) else (if side then [⟨4,10897094227393280968970180859094760701886,127⟩,⟨5,10894435751119141996685211407815179763786,127⟩,⟨7,10889036116697316511699913053607712784384,127⟩] else [⟨1,10850570891967673471878556831611273347080,127⟩,⟨2,10847912415693539292795567493021567025156,127⟩,⟨3,51840267062897399951743320116311883776,127⟩])), 2, 2, 6⟩

def cache_2_0_1 : Work := Work.root p136_2.q 8 payload_2_0_1

theorem cache_2_0_1_correct : (((((cache_2_0).take 8).take 4).take 2).drop 1).step=cache_2_0_1 := by
  have h : ((((((cache_2_0).take 8).take 4).take 2).drop 1).step).cursor = payload_2_0_1 := asTuple_injective (by rfl)
  change Work.root p136_2.q 8 ((((((cache_2_0).take 8).take 4).take 2).drop 1).step).cursor = _
  rw [h] <;> rfl


private def payload_2_0_2 : Cursor := ⟨(fun sel side => if sel then (if side then [⟨1,10938300609008994839995332087849068527756,197⟩,⟨2,10935642132734860660912342749259379507336,197⟩,⟨3,95705125581004813199343108447080808514,197⟩] else [⟨4,10984823944434602337086956115332573184066,197⟩,⟨5,10894435751119141957725390684297457565770,197⟩,⟨7,10889036451354521701141538590161527111746,197⟩]) else (if side then [⟨5,10894435751119141957725390684297457565770,127⟩,⟨6,10891777274211646706043018662564632723526,127⟩,⟨7,10889036451354521701141538590161527111746,127⟩] else [⟨0,10940959085911388382217632028637826400256,127⟩,⟨1,10938300609008994839995332087849068527756,127⟩,⟨3,95705125581004813199343108447080808514,127⟩])), 2, 2, 6⟩

def cache_2_0_2 : Work := Work.root p136_2.q 8 payload_2_0_2

theorem cache_2_0_2_correct : (((((cache_2_0).take 8).take 4).drop 2).take 1).step=cache_2_0_2 := by
  have h : ((((((cache_2_0).take 8).take 4).drop 2).take 1).step).cursor = payload_2_0_2 := asTuple_injective (by rfl)
  change Work.root p136_2.q 8 ((((((cache_2_0).take 8).take 4).drop 2).take 1).step).cursor = _
  rw [h] <;> rfl


private def payload_2_1_0 : Cursor := ⟨(fun sel side => if sel then (if side then [⟨1,9007201402224706,197⟩] else [⟨2,36902776823807230018,197⟩,⟨3,36893488147428278338,197⟩]) else (if side then [⟨3,36893488147428278338,127⟩] else [⟨0,36754156902223986688,127⟩,⟨1,9007201402224706,127⟩])), 2, 1, 3⟩

def cache_2_1_0 : Work := Work.root p136_2.q 8 payload_2_1_0

theorem cache_2_1_0_correct : (((cache_2_1).take 2).take 1).step=cache_2_1_0 := by
  have h : ((((cache_2_1).take 2).take 1).step).cursor = payload_2_1_0 := asTuple_injective (by rfl)
  change Work.root p136_2.q 8 ((((cache_2_1).take 2).take 1).step).cursor = _
  rw [h] <;> rfl


private def payload_2_1_1 : Cursor := ⟨(fun sel side => if sel then (if side then [⟨1,2147483714,197⟩] else [⟨2,281477133385794,197⟩]) else (if side then [] else [⟨0,280343253368832,127⟩,⟨1,2147483714,127⟩])), 2, 1, 2⟩

def cache_2_1_1 : Work := Work.root p136_2.q 8 payload_2_1_1

theorem cache_2_1_1_correct : (((cache_2_1).take 2).drop 1).step=cache_2_1_1 := by
  have h : ((((cache_2_1).take 2).drop 1).step).cursor = payload_2_1_1 := asTuple_injective (by rfl)
  change Work.root p136_2.q 8 ((((cache_2_1).take 2).drop 1).step).cursor = _
  rw [h] <;> rfl


end LangtonsAnt.RankPorts.ChartWork
