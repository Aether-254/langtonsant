import TenSeed
import HighwayEntrance

/-! Agreement only on the future footprint of the phased standard seed.
The western slack can contain arbitrary marks, even within the same strip. -/
namespace LangtonsAnt.Fourteen

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def seedStart (j : Nat) : Nat := ([0,0,0,0,0,1,1,2,4,5,6] : List Nat).getD j 0
def seedColumn (i : Nat) : Nat := ([1626,1360,1776,1440,1920,1536] : List Nat).getD i 0

def seedPoint (X B : Int) (i j : Nat) : Point :=
  (X + i, B + j - (X + i))

def SeedMatch (X B : Int) (a : Board) : Prop :=
  ∀ i j : Nat, j≤10 → seedStart j≤i →
    a (seedPoint X B i j) = (seedColumn i).testBit j

def SeedLive (X B : Int) (p : Point) : Prop :=
  X≤p.1 ∧ B≤weight p ∧ weight p≤B+10 ∧
    seedStart (weight p-B).toNat ≤ (p.1-X).toNat

private instance (X B : Int) (p : Point) : Decidable (SeedLive X B p) := by
  unfold SeedLive
  infer_instance

private def seedRef : FiniteState :=
  ⟨[(0,1),(0,3),(0,4),(0,6),(0,9),(0,10),(1,3),(1,5),(1,7),(1,9),
    (2,2),(2,3),(2,4),(2,5),(2,7),(2,8),(3,2),(3,4),(3,5),(3,7),
    (4,3),(4,4),(4,5),(4,6),(5,4),(5,5)], (0,2), .east⟩

private abbrev refState := seedRef.toState

private theorem phaseFacts :
    (∀ t : Fin 104, SeedLive 0 0 (seedRef.run t.val).pos) ∧
    (seedRef.run 104).pos=(2,0) ∧ (seedRef.run 104).dir=.east := by
  decide +kernel

private theorem sampleBoard (f : Fin 2) :
    let t := 104*f.val
    let X : Int := 2*f.val
    (∀ p ∈ (seedRef.run t).black, p.1<X+6) ∧
    (∀ i : Fin 6, ∀ j : Fin 11,
      decide (seedPoint X 0 i.val j.val ∈ (seedRef.run t).black) =
        (seedColumn i.val).testBit j.val) := by
  have hh : ∀ f : Fin 2,
    let t := 104*f.val
    let X : Int := 2*f.val
    (∀ p ∈ (seedRef.run t).black, p.1<X+6) ∧
    (∀ i : Fin 6, ∀ j : Fin 11,
      decide (seedPoint X 0 i.val j.val ∈ (seedRef.run t).black) =
        (seedColumn i.val).testBit j.val) := by decide +kernel
  exact hh f

private theorem seedColumn_of_ge {i : Nat} (hi : 6≤i) : seedColumn i = 0 := by
  unfold seedColumn
  obtain ⟨k,rfl⟩ : ∃ k, i=k+6 := ⟨i-6, by omega⟩
  rfl

private theorem sample_tape (f : Fin 2) {i j : Nat} (hj : j≤10) :
    (run refState (104*f.val)).board (seedPoint (2*f.val : Int) 0 i j) =
      (seedColumn i).testBit j := by
  rw [← FiniteState.toState_run]
  change decide (seedPoint (2*f.val : Int) 0 i j ∈ (seedRef.run (104*f.val)).black) = _
  by_cases hi : i<6
  · exact (sampleBoard f).2 ⟨i,hi⟩ ⟨j,by omega⟩
  · rw [seedColumn_of_ge (by omega), Nat.zero_testBit, decide_eq_false_iff_not]
    intro hp
    have hh := (sampleBoard f).1 _ hp
    change (seedPoint (2*f.val : Int) 0 i j).1 < (2*f.val : Int)+6 at hh
    simp only [seedPoint] at hh
    omega

private theorem seedPoint_live {X B : Int} {i j : Nat}
    (hj : j≤10) (hji : seedStart j≤i) : SeedLive X B (seedPoint X B i j) := by
  unfold SeedLive seedPoint weight
  change X≤X+(i:Int) ∧ B≤X+(i:Int)+(B+(j:Int)-(X+(i:Int))) ∧ _ ∧ _
  have h₀ : X+(i:Int)+(B+(j:Int)-(X+(i:Int))) = B+j := by omega
  rw [h₀]
  have h₁ : (B+(j:Int)-B).toNat=j := by omega
  have h₂ : (X+(i:Int)-X).toNat=i := by omega
  rw [h₁,h₂]
  exact ⟨by omega,by omega,by omega,hji⟩

private theorem seedLive_reassemble {X B : Int} {p : Point} (h : SeedLive X B p) :
    let i := (p.1-X).toNat
    let j := (weight p-B).toNat
    seedPoint X B i j = p ∧ j≤10 ∧ seedStart j≤i := by
  obtain ⟨hx,hb,ht,hs⟩ := h
  dsimp only
  refine ⟨?_,by omega,hs⟩
  apply Prod.ext
  · simp only [seedPoint]
    omega
  · simp only [seedPoint]
    unfold weight at *
    omega

private theorem translated_live {X B : Int} {p : Point} (h : SeedLive 0 0 p) :
    SeedLive X B (addPoint (X,B-X) p) := by
  obtain ⟨e,h0,h1⟩ := seedLive_reassemble h
  rw [← e]
  have hx (i j : Nat) : addPoint (X,B-X) (seedPoint 0 0 i j) = seedPoint X B i j := by
    apply Prod.ext <;> simp only [seedPoint,addPoint] <;> omega
  rw [hx]
  exact seedPoint_live h0 h1

private theorem tape_translated (X B : Int) (f : Fin 2) {i j : Nat} (hj : j≤10) :
    (run (translate (X,B-X) refState) (104*f.val)).board
      (seedPoint (X+2*f.val) B i j) = (seedColumn i).testBit j := by
  rw [translate_run]
  change (run refState (104*f.val)).board
    (subPoint (seedPoint (X+2*f.val) B i j) (X,B-X)) = _
  rw [show subPoint (seedPoint (X+2*f.val) B i j) (X,B-X) =
      seedPoint (2*f.val : Int) 0 i j by
    apply Prod.ext <;> simp only [seedPoint,subPoint] <;> omega]
  exact sample_tape f hj

private theorem agreement {R : Point → Prop} {s t : State}
    (hp : s.pos=t.pos) (hd : s.dir=t.dir)
    (ha : ∀ p, R p → s.board p=t.board p)
    (n : Nat) (ht : ∀ k<n, R (run t k).pos) :
    (run s n).pos=(run t n).pos ∧ (run s n).dir=(run t n).dir ∧
      ∀ p, R p → (run s n).board p=(run t n).board p := by
  induction n with
  | zero => exact ⟨hp,hd,ha⟩
  | succ n ih =>
    obtain ⟨hp,hd,hb⟩ := ih (fun k hk => ht k (by omega))
    have hc := hb (run t n).pos (ht n (by omega))
    simp only [run_succ, step]
    refine ⟨by rw [hp,hd,hc],by rw [hp,hd,hc],?_⟩
    intro p hr
    simp only [flip,hp,hb p hr]

private theorem same_block {X B : Int} {s : State}
    (hp : s.pos=(X,B+2-X)) (hd : s.dir=.east) (hb : SeedMatch X B s.board)
    (j : Nat) (hj : j≤104) :
    let t := translate (X,B-X) refState
    (run s j).pos=(run t j).pos ∧ (run s j).dir=(run t j).dir ∧
      ∀ p, SeedLive X B p → (run s j).board p=(run t j).board p := by
  let t := translate (X,B-X) refState
  have he : s.pos=t.pos := by
    change s.pos=(X+0,B-X+2)
    rw [hp]
    congr 1 <;> omega
  have hc : s.dir=t.dir := hd
  have ha : ∀ p, SeedLive X B p → s.board p=t.board p := by
    intro p hl
    obtain ⟨e,h₀,h₁⟩ := seedLive_reassemble hl
    rw [←e,hb _ _ h₀ h₁]
    simpa [t] using (tape_translated X B 0 (i:=(p.1-X).toNat) h₀).symm
  have ht : ∀ n<j, SeedLive X B (run t n).pos := by
    intro n hn
    have hh := phaseFacts.1 ⟨n,by omega⟩
    rw [show t = translate (X,B-X) refState by rfl, translate_run]
    change SeedLive X B (addPoint (X,B-X) (run refState n).pos)
    rw [←FiniteState.toState_run]
    exact translated_live hh
  exact agreement he hc ha j ht

private theorem block_end {X B : Int} {s : State}
    (hp : s.pos=(X,B+2-X)) (hd : s.dir=.east) (hb : SeedMatch X B s.board) :
    (run s 104).pos=(X+2,B+2-(X+2)) ∧ (run s 104).dir=.east ∧
      SeedMatch (X+2) B (run s 104).board := by
  have h := same_block hp hd hb 104 (by decide)
  dsimp only at h
  refine ⟨?_,?_,?_⟩
  · rw [h.1,translate_run]
    change addPoint (X,B-X) (run refState 104).pos = _
    rw [←FiniteState.toState_run]
    change addPoint (X,B-X) (seedRef.run 104).pos = _
    rw [phaseFacts.2.1]
    apply Prod.ext <;> simp only [addPoint] <;> omega
  · rw [h.2.1,translate_run]
    change (run refState 104).dir = _
    rw [←FiniteState.toState_run]
    exact phaseFacts.2.2
  · intro i j hj hji
    have hl : SeedLive X B (seedPoint (X+2) B i j) := by
      rw [show seedPoint (X+2) B i j = seedPoint X B (i+2) j by
        apply Prod.ext <;> simp only [seedPoint, Int.natCast_add] <;> omega]
      exact seedPoint_live hj (by omega)
    exact (h.2.2 _ hl).trans (tape_translated X B 1 hj)

private theorem block_pose {X B : Int} {s : State}
    (hp : s.pos=(X,B+2-X)) (hd : s.dir=.east) (hb : SeedMatch X B s.board)
    (k : Nat) :
    let X' := X+2*(k:Int)
    (run s (104*k)).pos=(X',B+2-X') ∧
      (run s (104*k)).dir=.east ∧ SeedMatch X' B (run s (104*k)).board := by
  induction k with
  | zero => simpa using And.intro hp (And.intro hd hb)
  | succ k ih =>
    have h := block_end ih.1 ih.2.1 ih.2.2
    rw [Nat.mul_succ,run_add,show X+2*((k+1:Nat):Int)=X+2*(k:Int)+2 by
      simp only [Int.natCast_succ]; omega]
    exact h

private theorem phase_pose {X B : Int} {s : State}
    (hp : s.pos=(X,B+2-X)) (hd : s.dir=.east) (hb : SeedMatch X B s.board)
    (k j : Nat) (hj : j<104) :
    let v : Point := (X+2*(k:Int),B-(X+2*(k:Int)))
    (run s (104*k+j)).pos=addPoint v (run refState j).pos ∧
      (run s (104*k+j)).dir=(run refState j).dir ∧
      readColor s (104*k+j)=readColor refState j := by
  let X' := X+2*(k:Int)
  let v : Point := (X',B-X')
  let u := translate v refState
  have hc := block_pose hp hd hb k
  have hh := same_block hc.1 hc.2.1 hc.2.2 j (by omega)
  change (run (run s (104*k)) j).pos=(run u j).pos ∧
    (run (run s (104*k)) j).dir=(run u j).dir ∧
    ∀ q, SeedLive X' B q → (run (run s (104*k)) j).board q=(run u j).board q at hh
  have hl : SeedLive X' B (run u j).pos := by
    rw [show u = translate v refState by rfl,translate_run]
    change SeedLive X' B (addPoint (X',B-X') (run refState j).pos)
    rw [←FiniteState.toState_run]
    exact translated_live (phaseFacts.1 ⟨j,hj⟩)
  have hr : readColor s (104*k+j) = readColor u j := by
    unfold readColor
    rw [run_add,hh.1]
    exact hh.2.2 _ hl
  have hu : (run u j).pos=addPoint v (run refState j).pos ∧
      (run u j).dir=(run refState j).dir := by
    rw [show u = translate v refState by rfl,translate_run]
    exact ⟨rfl,rfl⟩
  dsimp only
  rw [run_add]
  exact ⟨hh.1.trans hu.1,hh.2.1.trans hu.2,
    hr.trans (translate_readColor v refState j)⟩

private theorem seedRef_match : SeedMatch 0 0 refState.board := by
  intro i j hj _
  exact sample_tape 0 hj

private theorem tracks_ref {X B : Int} {s : State}
    (hp : s.pos=(X,B+2-X)) (hd : s.dir=.east) (hb : SeedMatch X B s.board)
    (n : Nat) :
    (run s n).pos=addPoint (X,B-X) (run refState n).pos ∧
      (run s n).dir=(run refState n).dir ∧ readColor s n=readColor refState n := by
  let k := n/104
  let j := n%104
  have hj : j<104 := Nat.mod_lt _ (by decide)
  have he : 104*k+j=n := Nat.div_add_mod n 104
  have hs := phase_pose hp hd hb k j hj
  have ht := phase_pose (s:=refState) (X:=0) (B:=0) rfl rfl seedRef_match k j hj
  dsimp only at hs ht
  rw [he] at hs ht
  refine ⟨?_,hs.2.1.trans ht.2.1.symm,hs.2.2.trans ht.2.2.symm⟩
  rw [hs.1,ht.1]
  apply Prod.ext <;> simp only [addPoint] <;> omega

private theorem seed_bits (i j : Nat) (hj : j≤10) :
    (seedColumn i).testBit j = (0x300780b41bc2a865a : Nat).testBit (11*i+j) := by
  by_cases hi : i<6
  · have hh : ∀ i : Fin 6, ∀ j : Fin 11,
      (seedColumn i.val).testBit j.val =
        (0x300780b41bc2a865a : Nat).testBit (11*i.val+j.val) := by decide +kernel
    exact hh ⟨i,hi⟩ ⟨j,by omega⟩
  · rw [seedColumn_of_ge (by omega),Nat.zero_testBit]
    symm
    apply Nat.testBit_lt_two_pow
    exact Nat.lt_of_lt_of_le (show (0x300780b41bc2a865a : Nat)<2^66 by decide)
      (Nat.pow_le_pow_right (by decide) (by omega))

private theorem ref_mask : WidthTen.CellMask 0 0 refState.board 0x300780b41bc2a865a := by
  intro q hx hb ht
  let i := q.1.toNat
  let j := (weight q).toNat
  have hi : (i:Int)=q.1 := Int.toNat_of_nonneg hx
  have hj : (j:Int)=weight q := Int.toNat_of_nonneg hb
  have hJ : j≤10 := by omega
  have he : seedPoint 0 0 i j=q := by
    apply Prod.ext <;> simp only [seedPoint,Int.zero_add,hi,hj,weight] <;> omega
  have hh := (sample_tape 0 (i:=i) hJ).trans (seed_bits i j hJ)
  change refState.board (seedPoint 0 0 i j) = _ at hh
  rw [he] at hh
  simpa only [Int.sub_zero] using hh

/-- The seed need only match the occupied future half-strip footprint, not the
entire eastern strip. Colors outside this footprint play no role. -/
theorem seed_standard {s : State} (hd : s.dir=.east)
    (hm : SeedMatch s.pos.1 (weight s.pos-2) s.board) : EventuallyStandard s := by
  let X := s.pos.1
  let B := weight s.pos-2
  have hp : s.pos=(X,B+2-X) := by
    apply Prod.ext
    · rfl
    · dsimp only [X,B,weight]
      omega
  let h := tracks_ref hp hd hm
  obtain ⟨T,hT⟩ := WidthTen.canonical_seed (X:=0) (B:=0) (s:=refState) rfl rfl rfl ref_mask
  refine ⟨T,(2,-2),by unfold DiagonalDrift; decide,?_,?_⟩
  · intro n hn
    obtain ⟨hpos,hdir⟩ := hT.1 n hn
    constructor
    · rw [(h (n+104)).1,(h n).1,hpos]
      apply Prod.ext <;> simp only [addPoint] <;> omega
    · exact (h (n+104)).2.1.trans (hdir.trans (h n).2.1.symm)
  · intro k
    exact (h (T+k)).2.2.trans (hT.2 k)

theorem seed_standard_rows {s : State} (hd : s.dir=.east)
    (hm : ∀ i j : Nat, j≤10 → seedStart j≤i →
      s.board (s.pos.1+i,s.pos.2+(j:Int)-2-i) = (seedColumn i).testBit j) :
    EventuallyStandard s := by
  apply seed_standard hd
  intro i j hj hji
  rw [show seedPoint s.pos.1 (weight s.pos-2) i j =
    (s.pos.1+i,s.pos.2+(j:Int)-2-i) by
    apply Prod.ext <;> simp only [seedPoint,weight] <;> omega]
  exact hm i j hj hji

private theorem live_left {X Y B : Int} {p : Point} (hXY : X≤Y)
    (h : SeedLive Y B p) : SeedLive X B p := by
  obtain ⟨hy,hb,ht,hs⟩ := h
  exact ⟨by omega,hb,ht,Nat.le_trans hs (by omega)⟩

/-- Every future query stays in the row-dependent live half-strip. -/
theorem seed_stays {s : State} (hd : s.dir=.east)
    (hm : SeedMatch s.pos.1 (weight s.pos-2) s.board) (n : Nat) :
    SeedLive s.pos.1 (weight s.pos-2) (run s n).pos := by
  let X := s.pos.1
  let B := weight s.pos-2
  have hp : s.pos=(X,B+2-X) := by
    apply Prod.ext
    · rfl
    · dsimp only [X,B,weight]
      omega
  let k := n/104
  let j := n%104
  have hj : j<104 := Nat.mod_lt _ (by decide)
  have he : 104*k+j=n := Nat.div_add_mod n 104
  have hh := phase_pose hp hd hm k j hj
  dsimp only at hh
  rw [he] at hh
  rw [hh.1]
  apply live_left (Y:=X+2*(k:Int)) (by omega)
  apply translated_live
  rw [←FiniteState.toState_run]
  exact phaseFacts.1 ⟨j,hj⟩

private def minimumPhase (j : Nat) : Nat :=
  ([4,1,0,77,76,75,74,73,52,51,64] : List Nat).getD j 0

private theorem minimumFacts (j : Fin 11) :
    let n := minimumPhase j.val
    n<104 ∧ (seedRef.run n).pos=seedPoint 0 0 (seedStart j.val) j.val := by
  have h : ∀ j : Fin 11, let n := minimumPhase j.val
    n<104 ∧ (seedRef.run n).pos=seedPoint 0 0 (seedStart j.val) j.val := by decide +kernel
  exact h j

/-- The western threshold is attained in every row during the first block. -/
theorem seed_leftmost {s : State} (hd : s.dir=.east)
    (hm : SeedMatch s.pos.1 (weight s.pos-2) s.board) {j : Nat} (hj : j≤10) :
    ∃ n<104, (run s n).pos = seedPoint s.pos.1 (weight s.pos-2) (seedStart j) j := by
  let X := s.pos.1
  let B := weight s.pos-2
  have hp : s.pos=(X,B+2-X) := by
    apply Prod.ext
    · rfl
    · dsimp only [X,B,weight]
      omega
  have hf := minimumFacts ⟨j,by omega⟩
  dsimp only at hf
  let n := minimumPhase j
  have hk := phase_pose hp hd hm 0 n hf.1
  refine ⟨n,hf.1,?_⟩
  dsimp only at hk
  rw [Nat.mul_zero,Nat.zero_add] at hk
  rw [hk.1,←FiniteState.toState_run]
  rw [show (seedRef.run n).toState.pos = seedPoint 0 0 (seedStart j) j from hf.2]
  apply Prod.ext <;> simp only [seedPoint,addPoint,Int.natCast_zero] <;> omega

#print axioms seed_standard
#print axioms seed_standard_rows
#print axioms seed_stays
#print axioms seed_leftmost
end LangtonsAnt.Fourteen
