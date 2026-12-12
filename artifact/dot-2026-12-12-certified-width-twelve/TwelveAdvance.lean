import TwelveReplay
import TwelveGateVector
import ProjectedControl

/-!
# From a span-twelve roster to actual geometric progress

Every left launch is filtered using the four-row history gate, then one
column pair is processed in parallel.  Whenever that pair enters the
right suffix, a checked replay either finds an embedded seed or yields a
strictly higher suffix rank. A direct projection may retain a cut east of
the leading column. Ordinary returns process one more pair there and
repeat if necessary. Short two-step left bounces increase the leading
digit rank even when the suffix is unchanged.
-/
namespace LangtonsAnt.Twelve
open WidthTen (pairStep)
open Subband.ProjectedControl

private structure Context (s : State) (X B : Int) : Prop where
  west : s.pos.1 < X-4
  fresh : ∀ p : Point, X-4 ≤ p.1 → s.board p=false
  axis : (B+1)%2 = axisParity s
  band : ∀ i, B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B+12

private theorem Context.port {s : State} {X B : Int} {u : Nat}
    (ctx : Context s X B) (hu : 0<u) (he : (run s u).dir=.east) :
    weight (run s u).pos-B ∈ ports := by
  have hm : (run s u).pos = move (run s (u-1)).pos (run s u).dir := by
    cases u with
    | zero => omega
    | succ u => rfl
  rw [he] at hm
  have hw : weight (run s u).pos = weight (run s (u-1)).pos+1 := by
    rw [hm]; simp [weight,move];omega
  have hp := ctx.axis.trans (axisParity_run s u).symm
  simp only [axisParity,he,Direction.horizontal,ite_true] at hp
  have hl := ctx.band (u-1)
  have hh := ctx.band u
  simp only [ports,List.mem_cons,List.not_mem_nil,or_false]
  omega

private theorem Context.gate {s : State} {X B Y : Int} {t b : Nat}
    (ctx : Context s X B) (hy : X ≤ Y)
    (he : (run s t).dir=.east) (hp : (run s t).pos.1=Y)
    (hh : weight (run s t).pos-B ∈ ports)
    (hm : Tape Y B (run s t).board b) :
    gate b (weight (run s t).pos-B).toNat = true := by
  simp only [ports,List.mem_cons,List.not_mem_nil,or_false] at hh
  exact gate_sound (by have := ctx.west;omega) (fun p h => ctx.fresh p (by omega))
    ctx.axis (fun i _ => ctx.band i) he hp (by omega) (by omega) hm

private structure AtRight (s : State) (X B : Int) (r : Row) (u a : Nat) : Prop where
  small : a < 8192
  col : ColMask X B (run s u).board a
  tape : Tape (X+1) B (run s u).board r.z
  xpos : (run s u).pos.1 = X+1
  dir : (run s u).dir = .east
  bit : (r.l.east (weight (run s u).pos-B)).testBit a = true

private structure AtWest (s : State) (X B : Int) (r : Row) (u a : Nat) : Prop where
  small : a < 8192
  col : ColMask X B (run s u).board a
  tape : Tape (X+1) B (run s u).board r.z
  xpos : (run s u).pos.1 < X
  bit : r.l.w.testBit a = true

private theorem process_pair {s : State} {X B : Int} {r : Row} {u a A : Nat}
    (ctx : Context s X B) (ha : a < 8192) (hA : A.testBit a = true)
    (hc : ColMask X B (run s u).board a) (hz : Tape (X+1) B (run s u).board r.z)
    (hx : (run s u).pos.1=X) (hd : (run s u).dir.horizontal = true)
    (ht : transfer A r.l (weight (run s u).pos-B) (run s u).dir = true) :
    ∃ c, AtRight s X B r (u+2) c ∨
      (AtWest s X B r (u+2) c ∧
       ((run s u).dir=.east → weight (run s u).pos-B ∈ ports → digitRank a < digitRank c)) := by
  have h := ctx.band u
  obtain ⟨hv,hc',hx',hy',hd',hh,hz',hg⟩ :=
    pair_step hc hz hx hd h (ctx.band (u+1)) (ctx.band (u+2))
  obtain ⟨ha',hA'⟩ := transfer_sound ht hA ha (by omega) hv hg
  let out := pairStep a (weight (run s u).pos-B) (run s u).dir
  refine ⟨out.1,?_⟩
  change (run s (u+2)).pos.1=X+WidthTen.dx out.2.2 at hx'
  change (run s (u+2)).dir=out.2.2 at hd'
  change out.2.2.horizontal=true at hh
  change weight (run s (u+2)).pos-B=out.2.1 at hy'
  change (r.l.target out.2.2 out.2.1).testBit out.1=true at hA'
  cases he : out.2.2 <;> rw [he] at hh hx' hd' hA'
  · contradiction
  · exact Or.inl ⟨ha',hc',hz',hx',hd',by rw [hy']; exact hA'⟩
  · contradiction
  · refine Or.inr ⟨⟨ha',hc',hz',?_,hA'⟩,?_⟩
    · change (run s (u+2)).pos.1=X+(-1) at hx'
      omega
    · intro heast hport
      dsimp only [out] at he ⊢
      rw [heast] at he hv ⊢
      exact bounce_rank hport hv he

private def Improves (D : Row → Prop) (s : State) (X B : Int) (u old : Nat) : Prop :=
  (∃ j, u ≤ j ∧ Subband.Embedded 13 B (run s j)) ∨
  (∃ j Y b, u ≤ j ∧ X ≤ Y ∧ (run s j).pos.1 < Y ∧ Tape Y B (run s j).board b ∧
    Recognizes D b ∧ tailRank old < tailRank (b >>> 13))

private theorem Improves.earlier {D : Row → Prop} {s : State} {X B : Int} {u v z z' : Nat}
    (h : Improves D s X B v z') (hu : u ≤ v) (ht : tailRank z < tailRank z') :
    Improves D s X B u z := by
  rcases h with ⟨j,hj,hs⟩ | ⟨j,Y,b,hj,hY,hpos,hm,hg,hr⟩
  · exact Or.inl ⟨j,by omega,hs⟩
  · exact Or.inr ⟨j,Y,b,by omega,hY,hpos,hm,hg,by omega⟩

private theorem process_right {s : State} {X B : Int} {D : Row → Prop}
    {r : Row} {k u a : Nat}
    (ctx : Context s X B) (h : Roster D gateVector (replay k)) (hr : D r)
    (active : AtRight s X B r u a) :
    Improves D s X B u r.z := by
  suffices aux : ∀ n, 2^130 - tailRank r.z ≤ n → Improves D s X B u r.z from
    aux _ (Nat.le_refl _)
  intro n
  induction n generalizing r u a with
  | zero =>
    have hh := tailRank_bound (h.bound _ hr)
    omega
  | succ n ih =>
    intro hcap
    have hp := Lanes.east_mem active.bit
    have hg := ctx.gate (by omega) active.dir active.xpos hp active.tape
    obtain ⟨t,d,ht,hc⟩ := h.right r hr _ hp
    have hc' := rightCheck_sound hc active.bit hg
    have he := replay_sound k ctx.band active.xpos active.dir active.col active.tape
    cases ho : replay k r.z (weight (run s u).pos-B) with
    | timeout => rw [ho] at hc'; exact False.elim hc'
    | wall => rw [ho] at he; exact False.elim he
    | seed => rw [ho] at he; exact Or.inl he
    | west z y =>
      rw [ho] at he hc'
      obtain ⟨j,hj,hx,hd,hy,ha,hz⟩ := he
      obtain ⟨htail,hh⟩ := hc'
      rcases hh with ⟨hzt,htr⟩ | hfits
      · subst z
        rw [←hy,←hd] at htr
        have hor : (run s j).dir.horizontal = true := by rw [hd]; rfl
        obtain ⟨c,hc | ⟨hw,_⟩⟩ := process_pair ctx active.small active.bit ha hz hx hor htr
        · have hn : 2^130-tailRank t.z ≤ n := by omega
          exact (ih ht hc hn).earlier (by omega) htail
        · refine Or.inr ⟨j+2,X,2^13*t.z+c,by omega,by omega,hw.xpos,
            hw.col.join hw.tape hw.small,⟨_,ht,fits_leading hw.small hw.bit⟩,?_⟩
          rwa [suffix_lead t.z hw.small]
      · let Y := X+1+((d-1 : Nat):Int)
        have hshift := hz.shift (show X+1 ≤ Y by dsimp [Y];omega)
        rw [show (Y-(X+1)).toNat=d-1 by dsimp [Y];omega] at hshift
        refine Or.inr ⟨j,Y,_,hj,by dsimp [Y];omega,by dsimp [Y];omega,hshift,
          ⟨_,ht,hfits⟩,?_⟩
        rwa [hfits.1]

/-- The finite vector roster supplies the actual renewal contract, with
a four-column fresh margin and a capacity of eleven packed columns. -/
theorem Roster.advance {D : Row → Prop} {k : Nat} {s : State} {B : Int}
    (h : Roster D gateVector (replay k)) (ha : (B+1)%2 = axisParity s)
    (hs : ∀ i, B ≤ weight (run s i).pos ∧ weight (run s i).pos < B+(13:Nat)) :
    AdvanceControl s 13 4 B (Recognizes D) boardRank (fun _ => 11) := by
  intro X t b snap hb _ u hu hx hd hm
  have ctx : Context s X B :=
    ⟨snap.initialWest,snap.freshMargin,ha,fun i => by have := hs i;omega⟩
  have hp := ctx.port (by omega) hd
  have hgate := ctx.gate (Int.le_refl _) hd hx hp hm
  obtain ⟨r,hr,hz,hbit⟩ := hb
  let a := b%8192
  have hsmall : a < 8192 := Nat.mod_lt _ (by decide)
  have hjoin : 2^13*r.z+a = b := by
    rw [←hz,Nat.shiftRight_eq_div_pow]
    exact Nat.div_add_mod b 8192
  obtain ⟨hc,ht⟩ := Tape.splitColumn hm
  rw [hz] at ht
  have hgate' : gate (2^13*r.z+a) (weight (run s u).pos-B).toNat = true := by
    rwa [hjoin]
  obtain ⟨A,hA,htr⟩ := leftCheck_sound (fun h₁ h₂ => gateVector_sound h₁ h₂)
    (h.left r hr) hsmall hbit hp hgate'
  rw [←hd] at htr
  have hor : (run s u).dir.horizontal = true := by rw [hd];rfl
  obtain ⟨c,hact | ⟨hw,hinc⟩⟩ := process_pair ctx hsmall hA hc ht hx hor htr
  · rcases process_right ctx h hr hact with ⟨j,hj,he⟩ | ⟨j,Y,b',hj,hY,hpos,hb',hg,hrank⟩
    · exact Or.inl ⟨j,by omega,he⟩
    · refine Or.inr (Or.inr ⟨j,Y,b',by omega,hY,hpos,hb',hg,boardRank_step ?_⟩)
      rwa [hz]
  · refine Or.inr (Or.inr ⟨u+2,X,2^13*r.z+c,by omega,by omega,hw.xpos,
      hw.col.join hw.tape hw.small,⟨_,hr,fits_leading hw.small hw.bit⟩,?_⟩)
    have hstep := boardRank_bounce r.z hsmall hw.small (hinc hd hp)
    rwa [hjoin] at hstep

/-- Direct instance for arbitrary finite support and eventual
east-escaping aligned band confinement. -/
theorem Roster.eventual {D : Row → Prop} {k : Nat} {s : State} {B : Int}
    (h : Roster D gateVector (replay k)) (hf : FiniteSupport s.board)
    (he : DiagonalStrip.EscapesEast s) (ha : (B+1)%2 = axisParity s)
    (hs : ∃ n, ∀ i, n ≤ i → B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B+12) :
    ∃ T, StandardHighwayFrom s T (2,-2) := by
  apply standard_of_eventual_east_band (w:=13) (margin:=4) (B:=B) (cap:=2^143)
    (rank:=boardRank) (len:=fun _ => 11) hf he ?_ h.start ?_ ?_
  · obtain ⟨n,hn⟩ := hs
    exact ⟨n,fun i hi => by have := hn i hi;omega⟩
  · intro b hb
    have hh := bounded h.bound hb
    exact ⟨Nat.le_of_lt hh.1,hh.2⟩
  · intro a hax hband
    exact h.advance (ha.trans hax.symm) hband

#print axioms Roster.advance
#print axioms Roster.eventual

end LangtonsAnt.Twelve
