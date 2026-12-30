import Cert1.Common
import Cert1.RootVisits
import Cert1.Rays0
import Cert1.Rays1
import Cert1.Rays2
import Cert1.Rays3
import Cert1.Walks00
import Cert1.Walks01
import Cert1.Walks02
import Cert1.Walks03
import Cert1.Walks04
import Cert1.Walks05
import Cert1.Walks06
import Cert1.Walks07
import Cert1.Walks08
import Cert1.Walks09
import Cert1.Walks10
import Cert1.Walks11
import Cert1.Walks12
import Cert1.Walks13
import Cert1.Walks14
import Cert1.Walks15
import Cert1.Walks16
import Cert1.Walks17
import Cert1.Walks18
import Cert1.Walks19
import Cert1.Walks20
import Cert1.Walks21
import Cert1.Walks22
import Cert1.Walks23
import Cert1.Walks24
import Cert1.Walks25
import Cert1.Walks26
import Cert1.Walks27
import Cert1.Walks28
import Cert1.Walks29
import Cert1.Walks30
import Cert1.Walks31

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8000

namespace Cert1
open AntSurgery AntSurgery.Walk AntSurgery.Trail AntSurgery.Grid Cert1.RootVisits

def walkShards : List (List (Square × Grid.Record × Nat × Nat)) := [
  Walks00.entries, Walks01.entries, Walks02.entries, Walks03.entries, Walks04.entries, Walks05.entries, Walks06.entries, Walks07.entries, Walks08.entries, Walks09.entries, Walks10.entries, Walks11.entries, Walks12.entries, Walks13.entries, Walks14.entries, Walks15.entries, Walks16.entries, Walks17.entries, Walks18.entries, Walks19.entries, Walks20.entries, Walks21.entries, Walks22.entries, Walks23.entries, Walks24.entries, Walks25.entries, Walks26.entries, Walks27.entries, Walks28.entries, Walks29.entries, Walks30.entries, Walks31.entries
]

def allWalkEntries : List (Square × Grid.Record × Nat × Nat) := walkShards.flatten

theorem allWalkEntries_valid : ∀ e ∈ allWalkEntries, e.2.1.finish.Valid [e.1] := by
  intro e he
  obtain ⟨L, hL, heL⟩ := List.mem_flatten.mp he
  simp only [walkShards, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Walks00.all_valid e heL
  · exact Walks01.all_valid e heL
  · exact Walks02.all_valid e heL
  · exact Walks03.all_valid e heL
  · exact Walks04.all_valid e heL
  · exact Walks05.all_valid e heL
  · exact Walks06.all_valid e heL
  · exact Walks07.all_valid e heL
  · exact Walks08.all_valid e heL
  · exact Walks09.all_valid e heL
  · exact Walks10.all_valid e heL
  · exact Walks11.all_valid e heL
  · exact Walks12.all_valid e heL
  · exact Walks13.all_valid e heL
  · exact Walks14.all_valid e heL
  · exact Walks15.all_valid e heL
  · exact Walks16.all_valid e heL
  · exact Walks17.all_valid e heL
  · exact Walks18.all_valid e heL
  · exact Walks19.all_valid e heL
  · exact Walks20.all_valid e heL
  · exact Walks21.all_valid e heL
  · exact Walks22.all_valid e heL
  · exact Walks23.all_valid e heL
  · exact Walks24.all_valid e heL
  · exact Walks25.all_valid e heL
  · exact Walks26.all_valid e heL
  · exact Walks27.all_valid e heL
  · exact Walks28.all_valid e heL
  · exact Walks29.all_valid e heL
  · exact Walks30.all_valid e heL
  · exact Walks31.all_valid e heL

def walkNodes : List (Node × How) :=
  allWalkEntries.map fun e => (walkNode e.1, .walk ⟨e.2.1.finish, 0⟩)

def rayNodes : List (Node × How) := [
  (cleanNode (-47, -24), .reasons (fun _ => ⟨Rays3.rec0.finish, 0⟩) (fun _ => 0) 0),
  (cleanNode (-35, -11), .reasons (fun _ => ⟨Rays0.rec1.finish, 0⟩) (fun _ => 0) 0),
  (cleanNode (-49, -28), .reasons (fun _ => ⟨Rays2.rec2.finish, 0⟩) (fun _ => 0) 0),
  (cleanNode (-55, -35), .reasons (fun _ => ⟨Rays1.rec3.finish, 0⟩) (fun _ => 0) 0),
  (cleanNode (-56, -35), .reasons (fun _ => ⟨Rays1.rec4.finish, 0⟩) (fun _ => 0) 0),
  (cleanNode (-34, -15), .reasons (fun _ => ⟨Rays2.rec5.finish, 0⟩) (fun _ => 0) 0),
  (cleanNode (-46, -28), .reasons (fun _ => ⟨Rays2.rec6.finish, 0⟩) (fun _ => 0) 0),
  (cleanNode (-53, -34), .reasons (fun _ => ⟨Rays0.rec7.finish, 0⟩) (fun _ => 0) 0),
  (cleanNode (-38, -18), .reasons (fun _ => ⟨Rays0.rec8.finish, 0⟩) (fun _ => 0) 0),
  (cleanNode (-31, -13), .reasons (fun _ => ⟨Rays0.rec9.finish, 0⟩) (fun _ => 0) 0),
  (cleanNode (-33, -7), .reasons (fun _ => ⟨Rays2.rec10.finish, 0⟩) (fun _ => 0) 0),
  (cleanNode (-34, -7), .reasons (fun _ => ⟨Rays1.rec11.finish, 0⟩) (fun _ => 0) 0),
  (cleanNode (-44, -16), .reasons (fun _ => ⟨Rays2.rec12.finish, 0⟩) (fun _ => 0) 0),
  (cleanNode (-34, -8), .reasons (fun _ => ⟨Rays2.rec13.finish, 0⟩) (fun _ => 0) 0),
  (cleanNode (-55, -28), .reasons (fun _ => ⟨Rays3.rec14.finish, 0⟩) (fun _ => 0) 0),
  (cleanNode (-67, -39), .reasons (fun _ => ⟨Rays3.rec15.finish, 0⟩) (fun _ => 0) 0),
  (cleanNode (-43, -18), .reasons (fun _ => ⟨Rays3.rec16.finish, 0⟩) (fun _ => 0) 0),
  (cleanNode (-46, -21), .reasons (fun _ => ⟨Rays1.rec17.finish, 0⟩) (fun _ => 0) 0),
  (cleanNode (-45, -23), .reasons (fun _ => ⟨Rays1.rec18.finish, 0⟩) (fun _ => 0) 0),
  (cleanNode (-36, -13), .reasons (fun _ => ⟨Rays3.rec19.finish, 0⟩) (fun _ => 0) 0),
  (cleanNode (-36, -12), .reasons (fun _ => ⟨Rays3.rec20.finish, 0⟩) (fun _ => 0) 0),
  (cleanNode (-56, -34), .reasons (fun _ => ⟨Rays2.rec21.finish, 0⟩) (fun _ => 0) 0)
]

def certTree : List (Node × How) :=
  (rootNode, .walk rootHalt) :: (walkNodes ++ rayNodes)

-- O(1) bitmask membership into `allWalkEntries` (shifted by +96, +96 so all coords are in [0, 191]^2)
def shift96 (z : Square) : Nat × Nat := ((z.1 + 96).toNat, (z.2 + 96).toNat)
def inBox96 (z : Square) : Bool := decide (-96 ≤ z.1 ∧ z.1 < 96 ∧ -96 ≤ z.2 ∧ z.2 < 96)

def walkMask : Nat := paintL (allWalkEntries.map (fun e => shift96 e.1))

theorem allWalk_inBox96 : (walkShards.all fun L => L.all fun e => inBox96 e.1) = true := by decide +kernel

theorem walkMask_mem {z : Square} (hb : inBox96 z = true)
    (hd : dark walkMask (digit (z.1 + 96).toNat (z.2 + 96).toNat) = true) :
    ∃ e ∈ allWalkEntries, e.1 = z := by
  have hboxAll : ∀ e ∈ allWalkEntries, inBox96 e.1 = true := by
    intro e he
    obtain ⟨L, hL, heL⟩ := List.mem_flatten.mp he
    exact List.all_eq_true.mp (List.all_eq_true.mp allWalk_inBox96 L hL) e heL
  have hL : ∀ p ∈ allWalkEntries.map (fun e => shift96 e.1), p.1 < 192 := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    have hbe := hboxAll e he
    simp only [inBox96, decide_eq_true_eq] at hbe
    unfold shift96; omega
  have hbz := hb
  simp only [inBox96, decide_eq_true_eq] at hbz
  have hmem := dark_paintL hL (by omega) hd
  obtain ⟨e, he, hsh⟩ := List.mem_map.mp hmem
  have hbe := hboxAll e he
  simp only [inBox96, decide_eq_true_eq] at hbe
  unfold shift96 at hsh
  have h1 := congrArg Prod.fst hsh
  have h2 := congrArg Prod.snd hsh
  refine ⟨e, he, Prod.ext (by omega) (by omega)⟩

theorem handled_of_walkMask {z : Square} (hb : inBox96 z = true)
    (hd : dark walkMask (digit (z.1 + 96).toNat (z.2 + 96).toNat) = true) :
    Handled certTree rootNode z := by
  obtain ⟨e, he, rfl⟩ := walkMask_mem hb hd
  obtain ⟨idx, hlt, hget⟩ := List.mem_iff_getElem.mp he
  have hat : certTree[idx + 1]? = some (walkNode e.1, .walk ⟨e.2.1.finish, 0⟩) := by
    simp only [certTree, List.getElem?_cons_succ]
    have hltW : idx < walkNodes.length := by simp only [walkNodes, List.length_map]; exact hlt
    rw [List.getElem?_append_left hltW, walkNodes, List.getElem?_map, List.getElem?_eq_getElem hlt, hget]
    rfl
  exact handled_of_walk_node hat

-- Check all 1410 nearCoords in ONE O(N) bitmask pass!
theorem near_in_walkMask : nearCoords.all (fun p =>
    let z : Square := ((p.1 : Int) - 28, (p.2 : Int) - 23)
    inBox96 z && dark walkMask (digit (z.1 + 96).toNat (z.2 + 96).toNat)) = true := by
  decide +kernel

theorem near_all_handled : ∀ p ∈ nearCoords, Handled certTree rootNode ((p.1 : Int) - 28, (p.2 : Int) - 23) := by
  intro p hp
  have h := List.all_eq_true.mp near_in_walkMask p hp
  simp only [Bool.and_eq_true] at h
  exact handled_of_walkMask h.1 h.2

-- Ray lookup (22 rays)
def raySquares : List Square := [
  (-47, -24), (-35, -11), (-49, -28), (-55, -35), (-56, -35), (-34, -15), (-46, -28), (-53, -34), (-38, -18), (-31, -13), (-33, -7), (-34, -7), (-44, -16), (-34, -8), (-55, -28), (-67, -39), (-43, -18), (-46, -21), (-45, -23), (-36, -13), (-36, -12), (-56, -34)
]

theorem walkNodes_length : walkNodes.length = 1670 := by
  have h1 : walkNodes.length = (walkShards.map List.length).sum := by
    simp only [walkNodes, allWalkEntries, List.length_map, List.length_flatten]
  rw [h1]; decide

theorem rayNode_at {ridx : Nat} {q : Square} (h : raySquares[ridx]? = some q) :
    ∃ how, certTree[1671 + ridx]? = some (cleanNode q, how) := by
  have hr : ridx < 22 := by
    have := (List.getElem?_eq_some_iff.mp h).1; simpa [raySquares] using this
  have h22 : ∀ r, r < 22 → ∀ q', raySquares[r]? = some q' → ∃ how, rayNodes[r]? = some (cleanNode q', how) := by
    intro r hr' q' hq'
    rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r <;>
      first
      | omega
      | (simp only [raySquares, rayNodes, List.getElem?_cons_zero, List.getElem?_cons_succ] at hq' ⊢; cases hq'; exact ⟨_, rfl⟩)
  obtain ⟨how, hray⟩ := h22 ridx hr q h
  refine ⟨how, ?_⟩
  rw [show 1671 + ridx = (1670 + ridx) + 1 by omega]
  simp only [certTree, List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by rw [walkNodes_length]; omega), walkNodes_length, show 1670 + ridx - 1670 = ridx by omega]
  exact hray

-- Far period table for all 104 phases i < 104 (using O(1) walkMask!)
inductive FarEntry where
  | dup (j : Nat)
  | fresh (b ridx : Nat)

def farTable : List FarEntry := [
  .fresh 13 0,
  .fresh 7 1,
  .fresh 8 19,
  .fresh 18 21,
  .fresh 15 2,
  .fresh 18 3,
  .fresh 18 4,
  .dup 3,
  .dup 4,
  .fresh 13 18,
  .dup 2,
  .dup 3,
  .dup 4,
  .dup 5,
  .fresh 8 5,
  .fresh 14 6,
  .fresh 17 7,
  .dup 5,
  .dup 14,
  .fresh 10 8,
  .fresh 18 7,
  .fresh 19 3,
  .fresh 19 4,
  .fresh 19 21,
  .fresh 16 2,
  .fresh 14 18,
  .fresh 9 19,
  .dup 23,
  .dup 24,
  .dup 21,
  .dup 22,
  .dup 19,
  .dup 20,
  .fresh 7 9,
  .dup 14,
  .dup 19,
  .dup 20,
  .dup 21,
  .dup 22,
  .dup 23,
  .dup 24,
  .dup 25,
  .fresh 20 4,
  .fresh 20 21,
  .fresh 15 0,
  .fresh 9 1,
  .fresh 14 17,
  .fresh 9 20,
  .fresh 12 16,
  .fresh 8 1,
  .fresh 13 17,
  .fresh 8 20,
  .fresh 14 0,
  .dup 9,
  .dup 2,
  .dup 51,
  .dup 52,
  .dup 49,
  .dup 50,
  .fresh 7 13,
  .fresh 17 14,
  .fresh 6 10,
  .fresh 6 11,
  .fresh 11 12,
  .dup 60,
  .dup 61,
  .dup 50,
  .dup 59,
  .dup 48,
  .dup 49,
  .dup 50,
  .dup 59,
  .dup 60,
  .dup 61,
  .dup 62,
  .fresh 6 13,
  .fresh 16 14,
  .fresh 22 15,
  .dup 62,
  .dup 75,
  .fresh 11 16,
  .dup 1,
  .dup 2,
  .dup 51,
  .dup 80,
  .dup 1,
  .fresh 12 17,
  .dup 75,
  .dup 80,
  .dup 1,
  .dup 2,
  .dup 3,
  .dup 0,
  .fresh 12 18,
  .fresh 7 19,
  .fresh 7 20,
  .dup 0,
  .dup 93,
  .dup 6,
  .dup 3,
  .dup 0,
  .dup 93,
  .dup 94,
  .fresh 17 21
]

def checkFarEntry (i : Nat) (e : FarEntry) : Bool :=
  match periodCoords[i]? with
  | none => false
  | some p =>
    let z : Square := ((p.1 : Int) - 28, (p.2 : Int) - 23)
    match e with
    | .dup j => decide (j < i) && decide (periodCoords[j]? = some p)
    | .fresh b ridx =>
      decide (31 ≤ along (-1) (-1) (target z (-2, -2) b)) &&
      decide (raySquares[ridx]? = some (target z (-2, -2) b)) &&
      ((List.range b).all fun m =>
        let zm := target z (-2, -2) m
        inBox96 zm && dark walkMask (digit (zm.1 + 96).toNat (zm.2 + 96).toNat))

theorem farTable_ok : (farTable.zipIdx.all fun p => checkFarEntry p.2 p.1) = true ∧ farTable.length = 104 := by
  decide +kernel

theorem cert1 : Certified 1 certTree where
  root := ⟨(rootNode, .walk rootHalt), List.mem_cons_self, rfl, rfl, rfl⟩
  settled := by
    intro e he hne
    rcases List.mem_cons.mp he with rfl | he
    · exact root_settled
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp he
        exact ⟨rfl, rfl, allWalkEntries_valid w hw⟩
      · simp only [rayNodes, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Rays3.settled_0
        · exact Rays0.settled_1
        · exact Rays2.settled_2
        · exact Rays1.settled_3
        · exact Rays1.settled_4
        · exact Rays2.settled_5
        · exact Rays2.settled_6
        · exact Rays0.settled_7
        · exact Rays0.settled_8
        · exact Rays0.settled_9
        · exact Rays2.settled_10
        · exact Rays1.settled_11
        · exact Rays2.settled_12
        · exact Rays2.settled_13
        · exact Rays3.settled_14
        · exact Rays3.settled_15
        · exact Rays3.settled_16
        · exact Rays1.settled_17
        · exact Rays1.settled_18
        · exact Rays3.settled_19
        · exact Rays3.settled_20
        · exact Rays2.settled_21
  margins := by
    intro e he _ hlt
    rcases List.mem_cons.mp he with rfl | he
    · exact root_margins
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨w, _, rfl⟩ := List.mem_map.mp he; simp [walkNode] at hlt
      · simp only [rayNodes, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [cleanNode] at hlt
  parts := by
    intro i e hat hsp
    have he : e ∈ certTree := List.mem_of_getElem? hat
    rcases List.mem_cons.mp he with rfl | he
    · cases hsp
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨w, _, rfl⟩ := List.mem_map.mp he; cases hsp
      · simp only [rayNodes, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hsp
  near := by
    intro e he _ hlt n hn _
    rcases List.mem_cons.mp he with rfl | he
    · have hn' : n < 10137 := by simpa [How.halt, rootHalt, rootFinish, rootRecord, Halt.last] using hn
      obtain ⟨p, hp, hpos⟩ := root_near_in_coords n hn'
      change Handled certTree rootNode (run n (start [])).pos
      rw [hpos]
      exact near_all_handled p hp
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨w, _, rfl⟩ := List.mem_map.mp he; simp [walkNode] at hlt
      · simp only [rayNodes, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [cleanNode] at hlt
  far := by
    intro e he _ hlt i hi hfresh
    rcases List.mem_cons.mp he with rfl | he
    · have hlenF : farTable.length = 104 := farTable_ok.2
      have hiF : i < farTable.length := hlenF ▸ hi
      have hmem : (farTable[i], i) ∈ farTable.zipIdx := by
        rw [List.mem_iff_getElem]
        refine ⟨i, by rw [List.length_zipIdx]; exact hiF, by simp⟩
      have hchk := List.all_eq_true.mp farTable_ok.1 _ hmem
      have hiP : i < periodCoords.length := by simpa [periodCoords] using hi
      have hp : periodCoords[i]? = some (periodCoords[i]'hiP) := List.getElem?_eq_getElem hiP
      unfold checkFarEntry at hchk
      rw [hp] at hchk
      dsimp only at hchk
      have hz : rootFinish.atStep [] i = (((periodCoords[i]'hiP).1 : Int) - 28, ((periodCoords[i]'hiP).2 : Int) - 23) :=
        root_period_pos i hi
      cases hfe : farTable[i]'hiF with
      | dup j =>
        simp only [hfe] at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        have hj : j < 104 := by omega
        have hjP : j < periodCoords.length := by simpa [periodCoords] using hj
        have hpj : periodCoords[j]? = some (periodCoords[j]'hjP) := List.getElem?_eq_getElem hjP
        rw [hpj] at hchk
        have hpeq : periodCoords[j]'hjP = periodCoords[i]'hiP := Option.some.inj hchk.2
        have hposj := root_period_pos j hj
        have hcontra := hfresh j (by simpa [How.halt, rootHalt] using hchk.1)
        simp only [How.halt, rootHalt, Nat.zero_add] at hcontra
        exact absurd (hposj.trans (by rw [hpeq]; exact hz.symm)) hcontra
      | fresh b ridx =>
        simp only [hfe] at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        let z : Square := (((periodCoords[i]'hiP).1 : Int) - 28, ((periodCoords[i]'hiP).2 : Int) - 23)
        refine ⟨b, z, (-2, -2), by simpa [How.halt, rootHalt, rootNode, z] using hz.symm, rfl, ?_, ray_away _, ?_⟩
        · intro m hm
          have hokM := List.all_eq_true.mp hchk.2 m (List.mem_range.mpr hm)
          simp only [Bool.and_eq_true] at hokM
          exact handled_of_walkMask hokM.1 hokM.2
        · obtain ⟨how, hat⟩ := rayNode_at hchk.1.2
          exact ray_known_of_clean_node hat hchk.1.1
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨w, _, rfl⟩ := List.mem_map.mp he; simp [walkNode] at hlt
      · simp only [rayNodes, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [cleanNode] at hlt

/-- **Every start with at most 1 black square ends on the highway**, proved via `AntSurgery.Certified 1`
    in pure Lean 4 kernel (zero `sorry`, zero `native_decide`). -/
theorem all_one_square_highway (S : List Square) (h : S.length ≤ 1) : Highway (start S) :=
  cert1.highway S h

#print axioms cert1
#print axioms all_one_square_highway

end Cert1
