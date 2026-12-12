import TenMask
import BlankHighway

namespace LangtonsAnt.WidthTen

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def canon : Nat := 0x300780b41bc2a865a

private def canonicalExample : FiniteState :=
  ⟨[(0,1),(0,3),(0,4),(0,6),(0,9),(0,10),(1,3),(1,5),(1,7),(1,9),
    (2,2),(2,3),(2,4),(2,5),(2,7),(2,8),(3,2),(3,4),(3,5),(3,7),
    (4,3),(4,4),(4,5),(4,6),(5,4),(5,5)], (0,2), .east⟩

private abbrev z := canonicalExample.toState

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blockFacts :
    (∀ j : Fin 104, let p := (canonicalExample.run j.val).pos
      0 ≤ p.1 ∧ 0 ≤ weight p ∧ weight p ≤ 10 ∧
      decide (p ∈ (canonicalExample.run j.val).black) = certifiedColor (j.val+2)) ∧
    (canonicalExample.run 104).pos = (2,0) ∧ (canonicalExample.run 104).dir = .east := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem boardFacts (f : Fin 2) :
  let t := if f.val = 0 then 0 else 104
  let X := (2 * f.val : Nat)
  (∀ p ∈ (canonicalExample.run t).black, p.1 < (X : Int)+6) ∧
  (∀ i : Fin 6, ∀ h : Fin 11,
    let x := (X : Int)+i.val
    decide ((x, (h.val : Int)-x) ∈ (canonicalExample.run t).black) =
      canon.testBit (11*i.val+h.val)) := by
  have h : ∀ f : Fin 2,
      let t := if f.val = 0 then 0 else 104
      let X := (2*f.val : Nat)
      (∀ p ∈ (canonicalExample.run t).black, p.1 < (X : Int)+6) ∧
      (∀ i : Fin 6, ∀ h : Fin 11,
        let x := (X : Int)+i.val
        decide ((x, (h.val : Int)-x) ∈ (canonicalExample.run t).black) =
          canon.testBit (11*i.val+h.val)) := by decide +kernel
  exact h f

private theorem seedMasks (f : Fin 2) :
    CellMask ((2*f.val : Nat) : Int) 0
      (run z (if f.val = 0 then 0 else 104)).board canon := by
  let t := if f.val = 0 then 0 else 104
  let X : Int := ((2*f.val : Nat) : Int)
  change CellMask X 0 (run z t).board canon
  rw [← FiniteState.toState_run]
  intro p hx hlo hhi
  let i := (p.1-X).toNat
  let h := (weight p).toNat
  have hi0 : (i : Int) = p.1-X := by dsimp [i]; omega
  have hh0 : (h : Int) = weight p := by dsimp [h]; omega
  have hh : h < 11 := by omega
  have hb := boardFacts f
  change (∀ p ∈ (canonicalExample.run t).black, p.1 < X+6) ∧
    (∀ i : Fin 6, ∀ h : Fin 11, let x := X+(i.val : Int)
      decide ((x,(h.val : Int)-x) ∈ (canonicalExample.run t).black) =
        canon.testBit (11*i.val+h.val)) at hb
  change decide (p ∈ (canonicalExample.run t).black) = canon.testBit
      (11*i + (weight p - 0).toNat)
  rw [Int.sub_zero]
  by_cases hi : i < 6
  · have he : (X+(i:Int), (h:Int)-(X+(i:Int))) = p := by
      apply Prod.ext <;> simp only <;> unfold weight at hh0 <;> omega
    simpa only [he] using hb.2 ⟨i,hi⟩ ⟨h,hh⟩
  · have hm : p ∉ (canonicalExample.run t).black := by
      intro hp
      have := hb.1 p hp
      omega
    rw [decide_eq_false hm]
    symm
    apply Nat.testBit_lt_two_pow
    exact Nat.lt_of_lt_of_le (show canon < 2^66 by decide)
      (Nat.pow_le_pow_right (by decide) (by omega))

private theorem seedMask : CellMask 0 0 z.board canon := seedMasks 0
private theorem endMask : CellMask 2 0 (run z 104).board canon := seedMasks 1

private theorem blockGeo (j : Nat) (hj : j < 104) :
    0 ≤ (run z j).pos.1 ∧ 0 ≤ weight (run z j).pos ∧ weight (run z j).pos ≤ 10 ∧
      readColor z j = certifiedColor (j+2) := by
  unfold readColor
  rw [← FiniteState.toState_run]
  exact blockFacts.1 ⟨j,hj⟩

private theorem regionPrefix {s t : State} {X B : Int}
    (hp : s.pos = t.pos) (hd : s.dir = t.dir)
    (ha : ∀ p : Point, X ≤ p.1 → B ≤ weight p → weight p ≤ B+10 → s.board p = t.board p)
    (n : Nat) (hpath : ∀ j < n, X ≤ (run t j).pos.1 ∧
      B ≤ weight (run t j).pos ∧ weight (run t j).pos ≤ B+10) :
    (run s n).pos = (run t n).pos ∧ (run s n).dir = (run t n).dir ∧
      ∀ p : Point, X ≤ p.1 → B ≤ weight p → weight p ≤ B+10 →
        (run s n).board p = (run t n).board p := by
  induction n with
  | zero => exact ⟨hp,hd,ha⟩
  | succ n ih =>
    obtain ⟨hp',hd',hb'⟩ := ih (fun j hj => hpath j (by omega))
    have hh := hpath n (by omega)
    have hr := hb' _ hh.1 hh.2.1 hh.2.2
    simp only [run_succ, step]
    refine ⟨by rw [hp',hd',hr], by rw [hp',hd',hr], ?_⟩
    intro p hx hlo hhi
    simp only [flip, hp', hb' p hx hlo hhi]

private def translated (X B : Int) : State := translate (X,B-X) z

private theorem translated_mask (X B : Int) :
    CellMask X B (translated X B).board canon := by
  intro p hx hl hu
  have he := seedMask (subPoint p (X,B-X)) (by simp [subPoint]; omega)
    (by simp [weight, subPoint] at *; omega) (by simp [weight, subPoint] at *; omega)
  change z.board (subPoint p (X,B-X)) = _
  rw [he]
  congr 1
  simp only [subPoint, weight, Int.sub_zero]
  unfold weight at *
  omega

private theorem at_end_mask (X B : Int) :
    CellMask (X+2) B (run (translated X B) 104).board canon := by
  rw [translated, translate_run]
  intro p hx hl hu
  have he := endMask (subPoint p (X,B-X)) (by simp [subPoint]; omega)
    (by simp [weight, subPoint] at *; omega) (by simp [weight, subPoint] at *; omega)
  change (run z 104).board (subPoint p (X,B-X)) = _
  rw [he]
  congr 1
  simp only [subPoint, weight, Int.sub_zero]
  omega

private theorem seedBlock {X B : Int} {s : State}
    (hx : s.pos.1 = X) (hy : weight s.pos = B+2) (hd : s.dir = .east)
    (hb : CellMask X B s.board canon) (j : Nat) (hj : j ≤ 104) :
    (run s j).pos = addPoint (X,B-X) (run z j).pos ∧
      (run s j).dir = (run z j).dir ∧
      (j < 104 → readColor s j = certifiedColor (j+2)) ∧
      (j = 104 → CellMask (X+2) B (run s j).board canon) := by
  let t := translated X B
  have hp : s.pos = t.pos := by
    change s.pos = (X+0, B-X+2)
    unfold weight at hy
    apply Prod.ext <;> simp only <;> omega
  have hr : s.dir = t.dir := hd
  have ha (p : Point) (hx : X ≤ p.1) (hy : B ≤ weight p) (hz : weight p ≤ B+10) :=
    (hb p hx hy hz).trans ((translated_mask X B) p hx hy hz).symm
  have hg (i : Nat) (hi : i < 104) : X ≤ (run t i).pos.1 ∧
      B ≤ weight (run t i).pos ∧ weight (run t i).pos ≤ B+10 := by
    rw [show t = translated X B by rfl, translated, translate_run]
    have h := blockGeo i hi
    change X ≤ X+(run z i).pos.1 ∧
      B ≤ weight (addPoint (X,B-X) (run z i).pos) ∧
        weight (addPoint (X,B-X) (run z i).pos) ≤ B+10
    simp only [weight, addPoint] at h ⊢
    omega
  obtain ⟨hp',hr',hboard⟩ := regionPrefix hp hr ha j (fun i hi => hg i (by omega))
  rw [show t = translated X B by rfl, translated, translate_run] at hp' hr'
  refine ⟨hp',hr', ?_, ?_⟩
  · intro ht
    have ha := hg j ht
    have he : (run s j).pos = (run t j).pos := by
      simp only [t, translated, translate_run]
      exact hp'
    calc
      readColor s j = readColor t j := by
        unfold readColor
        rw [he]
        exact hboard _ ha.1 ha.2.1 ha.2.2
      _ = readColor z j := translate_readColor _ _ _
      _ = _ := (blockGeo j ht).2.2.2
  · intro he
    subst j
    intro p hxp hlo hhi
    exact (hboard p (by omega) hlo hhi).trans (at_end_mask X B p hxp hlo hhi)

private theorem checkpoint {X B : Int} {s : State}
    (hx : s.pos.1 = X) (hy : weight s.pos = B+2) (hd : s.dir = .east)
    (hb : CellMask X B s.board canon) (k : Nat) :
    (run s (104*k)).pos.1 = X+2*(k:Int) ∧
      weight (run s (104*k)).pos = B+2 ∧ (run s (104*k)).dir = .east ∧
      CellMask (X+2*(k:Int)) B (run s (104*k)).board canon := by
  induction k with
  | zero => simpa using And.intro hx (And.intro hy (And.intro hd hb))
  | succ k ih =>
    have h := seedBlock ih.1 ih.2.1 ih.2.2.1 ih.2.2.2 104 (by decide)
    have hp : (run z 104).pos = (2,0) := by
      rw [← FiniteState.toState_run]
      exact blockFacts.2.1
    have hdir : (run z 104).dir = .east := by
      rw [← FiniteState.toState_run]
      exact blockFacts.2.2
    have hs := h.2.2.2 rfl
    rw [Nat.mul_succ, run_add, h.1, h.2.1, hp, hdir]
    refine ⟨?_,?_,rfl,?_⟩
    · simp only [addPoint, Int.natCast_succ]
      omega
    · simp only [weight, addPoint]
      omega
    · rw [show X + 2 * (↑(k+1) : Int) = X + 2 * (k : Int) + 2 by simp only [Int.natCast_succ]; omega]
      exact hs

private theorem seedPose {X B : Int} {s : State}
    (hx : s.pos.1 = X) (hy : weight s.pos = B+2) (hd : s.dir = .east)
    (hb : CellMask X B s.board canon) (k j : Nat) (hj : j < 104) :
    (run s (104*k+j)).pos =
      addPoint (X+2*(k:Int), B-(X+2*(k:Int))) (run z j).pos ∧
      (run s (104*k+j)).dir = (run z j).dir ∧
      readColor s (104*k+j) = certifiedColor (j+2) := by
  have hc := checkpoint hx hy hd hb k
  have h := seedBlock hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 j (by omega)
  have hr : readColor (run s (104*k)) j = readColor s (104*k+j) := by
    simp only [readColor, run_add]
  rw [hr] at h
  rw [run_add]
  exact ⟨h.1,h.2.1,h.2.2.1 hj⟩

/-- The verified eastern half-strip mask enters the ordinary standard highway
at phase two. No restriction is placed on cells west of or outside the strip. -/
theorem canonical_seed {X B : Int} {s : State}
    (hx : s.pos.1 = X) (hy : weight s.pos = B+2) (hd : s.dir = .east)
    (hb : CellMask X B s.board 0x300780b41bc2a865a) :
    ∃ T, StandardHighwayFrom s T (2,-2) := by
  have hh : HighwayFrom s 0 104 (2,-2) := by
    intro n _
    let k := n/104
    let j := n%104
    have hlt : j < 104 := Nat.mod_lt _ (by decide)
    have he : 104*k+j = n := Nat.div_add_mod n 104
    have hn : 104*(k+1)+j = n+104 := by omega
    have h₁ := seedPose hx hy hd hb k j hlt
    have h₂ := seedPose hx hy hd hb (k+1) j hlt
    rw [he] at h₁
    rw [hn] at h₂
    refine ⟨?_,h₂.2.1.trans h₁.2.1.symm⟩
    rw [h₂.1,h₁.1]
    apply Prod.ext <;> simp only [addPoint, Int.natCast_succ] <;> omega
  refine ⟨102,fun n hn => hh n (by omega), ?_⟩
  intro n
  let N := 102+n
  have he : 104*(N/104)+N%104 = 102+n := Nat.div_add_mod N 104
  have h := (seedPose hx hy hd hb (N/104) (N%104) (Nat.mod_lt _ (by decide))).2.2
  rw [he] at h
  rw [h, standardColor_eq_certifiedColor]
  have he' : (N%104+2)%104 = n%104 := by
    dsimp [N]
    omega
  simp only [certifiedColor,he']

#print axioms canonical_seed

end LangtonsAnt.WidthTen
