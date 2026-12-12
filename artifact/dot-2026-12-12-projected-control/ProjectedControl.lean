import SubbandMask
import DiagonalStripPeriodicity
import TraceHull

namespace LangtonsAnt.Subband.ProjectedControl

open DiagonalStrip EastExcursionReplay

/-- At a renewal checkpoint the head is west of the retained cut. The
optional fresh margin is an assertion about time zero, not the current
board; it survives any monotone eastward projection. -/
structure Snapshot (s : State) (w margin : Nat) (B X : Int) (t b : Nat) : Prop where
  initialWest : s.pos.1 < X-margin
  west : (run s t).pos.1 < X
  freshMargin : ∀ p : Point, X-margin ≤ p.1 → s.board p = false
  mask : Mask w X B (run s t).board b

theorem Snapshot.init {s : State} {w margin : Nat} {B X : Int}
    (hx : s.pos.1<X-margin) (hf : ∀ p : Point, X-margin ≤ p.1 → s.board p=false) :
    Snapshot s w margin B X 0 0 := by
  refine ⟨hx,by simpa only [run_zero] using (show s.pos.1<X by omega),hf,fun p hp _ _ => ?_⟩
  simp [hf p (by omega)]

theorem Snapshot.project {s : State} {w margin : Nat} {B X : Int} {t b c u : Nat}
    (h : Snapshot s w margin B X t b)
    (hw : (run s u).pos.1 < X)
    (hm : Mask w X B (run s u).board c) (d : Nat) :
    Snapshot s w margin B (X+d) u (c >>> (w*d)) := by
  have hshift := hm.shift (show X ≤ X+(d:Int) by omega)
  have hd : (X+(d:Int)-X).toNat=d := by omega
  rw [hd] at hshift
  exact ⟨by have := h.initialWest; omega,by omega,
    fun p hp => h.freshMargin p (by omega),hshift⟩

private theorem mask_until_west {s : State} {w : Nat} {B X : Int} {b n : Nat}
    (hm : Mask w X B s.board b) (h : ∀ j<n, (run s j).pos.1 < X) :
    Mask w X B (run s n).board b := by
  induction n with
  | zero => exact hm
  | succ n ih =>
    exact (ih (fun j hj => h j (by omega))).west (h n (by omega))

theorem first_east_entry {s : State} {w : Nat} {B X : Int} {b : Nat}
    (hw : s.pos.1<X) (hb : Mask w X B s.board b) (hes : EscapesEast s) :
    ∃ u : Nat, 0<u ∧ (run s u).pos.1=X ∧ (run s u).dir=.east ∧
      Mask w X B (run s u).board b ∧ ∀ i<u, (run s i).pos.1<X := by
  obtain ⟨T,hT⟩ := hes X
  obtain ⟨u,_,hu,hprev⟩ := least_witness (fun i => X ≤ (run s i).pos.1) T
    (Int.le_of_lt (hT T (Nat.le_refl _)))
  cases u with
  | zero => change X ≤ s.pos.1 at hu; omega
  | succ u =>
    have hh := eastEntry_positions (cut:=X-1) (s:=s) (t:=u)
      ⟨by have := hprev u (by omega); omega,by omega⟩
    have west (i : Nat) (hi : i<u+1) := Int.lt_of_not_ge (hprev i hi)
    exact ⟨u+1,by omega,by omega,hh.2.2,mask_until_west hb west,west⟩

theorem Snapshot.first_entry {s : State} {w margin : Nat} {B X : Int} {b t : Nat}
    (h : Snapshot s w margin B X t b) (he : EscapesEast s) :
    ∃ u : Nat, t<u ∧ (run s u).pos.1=X ∧ (run s u).dir=.east ∧
      Mask w X B (run s u).board b ∧ ∀ i, t≤i → i<u → (run s i).pos.1<X := by
  have he' : EscapesEast (run s t) := by
    intro x
    obtain ⟨T,hT⟩ := he x
    refine ⟨T,fun j hj => ?_⟩
    rw [←run_add]
    exact hT _ (by omega)
  obtain ⟨j,hj,hw,hd,hm,hpre⟩ := first_east_entry h.west h.mask he'
  rw [←run_add] at hw hd hm
  refine ⟨t+j,by omega,hw,hd,hm,fun i hi hi' => ?_⟩
  have heq : t+(i-t)=i := by omega
  simpa only [←run_add,heq] using hpre (i-t) (by omega)

/-- An aligned span-twelve launch has positive even relative height,
including when the current cut was moved east after a western return. -/
theorem Snapshot.first_twelve_entry {s : State} {margin : Nat} {B X : Int} {b t : Nat}
    (h : Snapshot s 13 margin B X t b) (he : EscapesEast s)
    (ha : (B+1)%2=axisParity s)
    (hs : ∀ i, B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B+12) :
    ∃ u j : Nat, t<u ∧ (run s u).pos.1=X ∧ (run s u).dir=.east ∧
      Mask 13 X B (run s u).board b ∧
      weight (run s u).pos=B+j ∧ 2 ≤ j ∧ j ≤ 12 ∧ j%2=0 := by
  obtain ⟨u,hu,hx,hd,hm,_⟩ := h.first_entry he
  have hprev := hs (u-1)
  have hcurr := hs u
  have heq : u-1+1=u := by omega
  have hmove : (run s (u-1+1)).pos = move (run s (u-1)).pos (run s (u-1+1)).dir := rfl
  rw [heq,hd] at hmove
  have hweight : weight (run s u).pos = weight (run s (u-1)).pos+1 := by
    rw [hmove]
    simp only [move,weight]
    omega
  have hp := ha.trans (axisParity_run s u).symm
  simp only [axisParity,hd,Direction.horizontal,ite_true] at hp
  let j := (weight (run s u).pos-B).toNat
  have hj : (j:Int)=weight (run s u).pos-B := by dsimp [j]; omega
  exact ⟨u,j,hu,hx,hd,hm,by omega,by omega,by omega,by omega⟩

/-- A shorter retained mask also gives an exact bound on the old right
record. This needs the white initial suffix, a west checkpoint, and full
strip confinement through that checkpoint, not just a simulation budget. -/
theorem Snapshot.right_history {s : State} {w margin : Nat} {B X : Int} {b t L : Nat}
    (h : Snapshot s w margin B X t b)
    (hbits : b < 2^(w*L))
    (hs : ∀ n≤t, B ≤ weight (run s n).pos ∧ weight (run s n).pos < B+w) :
    ∀ n≤t, (run s n).pos.1 < X+L := by
  intro n hn
  apply Int.lt_of_not_ge
  intro hx
  obtain ⟨p,hp,hmark,_⟩ := TraceHull.record_mark s t (X+L)
    (by have := h.initialWest; omega) (by have := h.west; omega) ⟨n,hn,hx⟩
  obtain ⟨i,hi,he⟩ : ∃ i<t, (run s i).pos=p := by
    apply Classical.byContradiction
    intro hn
    have he := TraceHull.untouched s t p (fun j hj hq => hn ⟨j,hj,hq⟩)
    exact hmark he.symm
  have hB := hs i (by omega)
  rw [he] at hB
  have hbit := h.mask p (by omega) hB.1 hB.2
  have hindex : w*L ≤ w*(p.1-X).toNat+(weight p-B).toNat := by
    have hm := Nat.mul_le_mul_left w (show L ≤ (p.1-X).toNat by omega)
    omega
  have hz : b.testBit (w*(p.1-X).toNat+(weight p-B).toNat)=false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hbits (Nat.pow_le_pow_right (by decide) hindex))
  exact hmark ((h.freshMargin p (by omega)).trans (hbit.trans hz).symm)

/-- Abstract kernel-checked replay contract at an east launch. The
instance can supply a seed, an impossible strip exit, or a west return
with a safely shifted good mask and a strict increase in a bounded rank.
The initial fresh margin and historical right edge are available for
local fresh-record restrictions. -/
def ReplayControl (s : State) (w margin : Nat) (B : Int)
    (good : Nat → Prop) (rank len : Nat → Nat) : Prop :=
  ∀ X t b, Snapshot s w margin B X t b → good b →
    (∀ n≤t, (run s n).pos.1 < X+len b) →
    ∀ u, t<u → (run s u).pos.1=X → (run s u).dir=.east →
      Mask w X B (run s u).board b →
      (∃ v, u≤v ∧ Embedded w B (run s v)) ∨
      (∃ v, u≤v ∧ ¬ (B ≤ weight (run s v).pos ∧ weight (run s v).pos < B+w)) ∨
      (∃ v m' d : Nat, u<v ∧ (run s v).pos.1 < X ∧ Mask w X B (run s v).board m' ∧
        let b' := m' >>> (w*d)
        good b' ∧ rank b < rank b')

/-- Successive projected western returns cannot continue indefinitely:
east escape supplies a fresh launch at every increasing cut, while
each admissible projection increases the same bounded natural rank. -/
theorem Snapshot.at_later_cut {s : State} {w margin : Nat} {B X Y : Int} {t b c v : Nat}
    (h : Snapshot s w margin B X t b) (hXY : X≤Y)
    (hwest : (run s v).pos.1 < Y) (hmask : Mask w Y B (run s v).board c) :
    Snapshot s w margin B Y v c :=
  ⟨by have := h.initialWest; omega, hwest, fun p hp => h.freshMargin p (by omega), hmask⟩

/-- A successful excursion can end west of the chosen larger cut without
returning west of the original cut. -/
def AdvanceControl (s : State) (w margin : Nat) (B : Int)
    (good : Nat → Prop) (rank len : Nat → Nat) : Prop :=
  ∀ X t b, Snapshot s w margin B X t b → good b →
    (∀ n≤t, (run s n).pos.1 < X+len b) →
    ∀ u, t<u → (run s u).pos.1=X → (run s u).dir=.east →
      Mask w X B (run s u).board b →
      (∃ v, u≤v ∧ Embedded w B (run s v)) ∨
      (∃ v, u≤v ∧ ¬ (B ≤ weight (run s v).pos ∧ weight (run s v).pos < B+w)) ∨
      (∃ v Y b', u<v ∧ X≤Y ∧ (run s v).pos.1<Y ∧ Mask w Y B (run s v).board b' ∧
        good b' ∧ rank b < rank b')

theorem ReplayControl.advance {s : State} {w margin : Nat} {B : Int}
    {good : Nat → Prop} {rank len : Nat → Nat}
    (hr : ReplayControl s w margin B good rank len) : AdvanceControl s w margin B good rank len := by
  intro X t b h hg hright u hu hx hd hm
  rcases hr X t b h hg hright u hu hx hd hm with hs | hw | ⟨v,c,d,hv,hwest,hmask,hnew,hrank⟩
  · exact .inl hs
  · exact .inr (.inl hw)
  · have h' := h.project hwest hmask d
    exact .inr (.inr ⟨v,X+d,c >>> (w*d),hv,by omega,h'.west,h'.mask,hnew,hrank⟩)

theorem advanced_table_finds_seed {s : State} {w margin : Nat} {B X : Int}
    {good : Nat → Prop} {rank len : Nat → Nat} {t b cap : Nat}
    (h0 : Snapshot s w margin B X t b) (hg : good b)
    (hb : ∀ c, good c → rank c ≤ cap ∧ c < 2^(w*len c))
    (hs : ∀ n, B ≤ weight (run s n).pos ∧ weight (run s n).pos < B+w)
    (he : EscapesEast s) (hr : AdvanceControl s w margin B good rank len) :
    ∃ v, Embedded w B (run s v) := by
  apply Classical.byContradiction
  intro hn
  have chain (n : Nat) :
      ∃ Y u c, Snapshot s w margin B Y u c ∧ good c ∧ n ≤ rank c := by
    induction n with
    | zero => exact ⟨X,t,b,h0,hg,by omega⟩
    | succ n ih =>
      obtain ⟨Y,u,c,h,hc,hcount⟩ := ih
      obtain ⟨v,hv,hpos,hdir,hmask,_⟩ := h.first_entry he
      have hh := hr Y u c h hc (h.right_history (hb c hc).2 (fun i _ => hs i))
        v hv hpos hdir hmask
      rcases hh with ⟨j,_,hseed⟩ | ⟨j,_,hwall⟩ | ⟨j,Z,c',_,hcut,hwest,hm,hnew,hrank⟩
      · exact (hn ⟨j,hseed⟩).elim
      · exact (hwall (hs j)).elim
      · exact ⟨Z,j,c',h.at_later_cut hcut hwest hm,hnew,by omega⟩
  obtain ⟨_,_,c,_,hc,hc'⟩ := chain (cap+1)
  have hcap := (hb c hc).1
  omega

theorem advanced_table_standard {s : State} {w margin : Nat} {B X : Int}
    {good : Nat → Prop} {rank len : Nat → Nat} {t b cap : Nat}
    (h0 : Snapshot s w margin B X t b) (hg : good b)
    (hb : ∀ c, good c → rank c ≤ cap ∧ c < 2^(w*len c))
    (hs : ∀ n, B ≤ weight (run s n).pos ∧ weight (run s n).pos < B+w)
    (he : EscapesEast s) (hr : AdvanceControl s w margin B good rank len) :
    ∃ T, StandardHighwayFrom s T (2,-2) := by
  obtain ⟨v,h⟩ := advanced_table_finds_seed h0 hg hb hs he hr
  obtain ⟨u,hu⟩ := embedded_standard h
  exact ⟨v+u,WidthTen.standard_of_suffix hu⟩

private theorem exists_fresh_margin (s : State) (hf : FiniteSupport s.board) (margin : Nat) :
    ∃ X : Int, s.pos.1 < X-margin ∧ ∀ p : Point, X-margin ≤ p.1 → s.board p = false := by
  obtain ⟨cells,hcells⟩ := hf
  have bound (l : List Point) : ∃ R : Int, ∀ p ∈ l, p.1 < R := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons p l ih =>
      obtain ⟨R,hR⟩ := ih
      refine ⟨max (p.1+1) R, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · have := Int.le_max_left (q.1+1) R
        omega
      · have := Int.le_max_right (p.1+1) R
        have := hR q hq
        omega
  obtain ⟨R,hR⟩ := bound cells
  let X := max R (s.pos.1+1)+(margin:Int)
  refine ⟨X, ?_, ?_⟩
  · have := Int.le_max_right R (s.pos.1+1)
    dsimp [X]
    omega
  · intro p hp
    cases h : s.board p
    · rfl
    · have hlt := hR p (hcells p h)
      have := Int.le_max_left R (s.pos.1+1)
      dsimp [X] at hp
      omega

/-- A classifier instantiated for arbitrary finite-support, band-confined
suffixes needs only eventual confinement on the original finite board. -/
theorem standard_of_eventual_east_band {s : State} {w margin cap : Nat} {B : Int}
    {good : Nat → Prop} {rank len : Nat → Nat}
    (hf : FiniteSupport s.board) (he : EscapesEast s)
    (hs : ∃ n, ∀ t, n≤t → B ≤ weight (run s t).pos ∧ weight (run s t).pos < B+w)
    (hzero : good 0) (hb : ∀ c, good c → rank c ≤ cap ∧ c < 2^(w*len c))
    (hc : ∀ a : State, axisParity a = axisParity s →
      (∀ t, B ≤ weight (run a t).pos ∧ weight (run a t).pos < B+w) →
      AdvanceControl a w margin B good rank len) :
    ∃ T, StandardHighwayFrom s T (2,-2) := by
  obtain ⟨n,hn⟩ := hs
  let a := run s n
  have hbnd (t : Nat) : B ≤ weight (run a t).pos ∧ weight (run a t).pos < B+w := by
    simpa only [a,←run_add] using hn (n+t) (by omega)
  have hea : EscapesEast a := by
    intro x
    obtain ⟨N,hN⟩ := he x
    refine ⟨N,fun t ht => ?_⟩
    simpa only [a,←run_add] using hN (n+t) (by omega)
  obtain ⟨X,hX,hfresh⟩ := exists_fresh_margin a (finiteSupport_run s hf n) margin
  obtain ⟨T,hT⟩ := advanced_table_standard (Snapshot.init (w:=w) (B:=B) hX hfresh)
    hzero hb hbnd hea (hc a (axisParity_run s n) hbnd)
  exact ⟨n+T,WidthTen.standard_of_suffix hT⟩

#print axioms standard_of_eventual_east_band

#print axioms Snapshot.project
#print axioms Snapshot.first_entry
#print axioms Snapshot.first_twelve_entry
#print axioms Snapshot.right_history
#print axioms advanced_table_standard

end LangtonsAnt.Subband.ProjectedControl
