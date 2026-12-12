import TenFootprint
import TenRectangle

namespace LangtonsAnt.WidthTen

/-- Every active nonseed east launch stays within the measured cap.
Seed outcomes are allowed past the cap: the actual trajectory then
certifiably reaches that seed even without continuation of the guard. -/
def FootprintRight (D : Row → Prop) (k : Nat) (cap : Int) : Prop :=
  ∀ r, D r → ∀ y ∈ launches, r.l.east y ≠ 0 →
    let q := footprint (2*k+1) r.z 0 y .east
    q.outcome = .seed ∨ q.maxX ≤ cap

private theorem footprint_col_preserved {X B : Int} {s : State} {a j : Nat}
    (ha : ColMask X B s.board a) (hp : ∀ i < j, X+1 ≤ (run s i).pos.1) :
    ColMask X B (run s j).board a := by
  induction j with
  | zero => exact ha
  | succ j ih =>
    intro p hpx hlo hhi
    have h := hp j (by omega)
    have hn : p ≠ (run s j).pos := fun heq => by rw [heq] at hpx; omega
    change flip (run s j).board (run s j).pos p = _
    rw [flip_other _ hn]
    exact ih (fun i hi => hp i (by omega)) p hpx hlo hhi

private theorem near_stop {X : Int} {s : State} {j : Nat}
    (hx : X+1 ≤ s.pos.1) (h : ∀ i < j, X+1 ≤ (run s i).pos.1) :
    X ≤ (run s j).pos.1 := by
  cases j with
  | zero => change X ≤ s.pos.1; omega
  | succ i =>
    have hi := h i (by omega)
    have hd := crossing_displacement (run s i) 1
    rw [← run_add] at hd
    omega

private theorem west_at_stop {X : Int} {s : State} {j : Nat}
    (hx : X+1 ≤ s.pos.1) (h : ∀ i < j, X+1 ≤ (run s i).pos.1)
    (hw : (run s j).pos.1 < X+1) :
    0 < j ∧ (run s j).pos.1=X ∧ (run s j).dir=.west := by
  cases j with
  | zero => change s.pos.1 < X+1 at hw; omega
  | succ i =>
    have hp := h i (by omega)
    have he : (run s (i+1)).pos = move (run s i).pos (run s (i+1)).dir := rfl
    refine ⟨by omega, ?_⟩
    cases hd : (run s (i+1)).dir with
    | north =>
      rw [hd] at he
      have e := congrArg Prod.fst he
      change (run s (i+1)).pos.1 = (run s i).pos.1 at e
      omega
    | east =>
      rw [hd] at he
      have e := congrArg Prod.fst he
      change (run s (i+1)).pos.1 = (run s i).pos.1+1 at e
      omega
    | south =>
      rw [hd] at he
      have e := congrArg Prod.fst he
      change (run s (i+1)).pos.1 = (run s i).pos.1 at e
      omega
    | west =>
      rw [hd] at he
      have e := congrArg Prod.fst he
      change (run s (i+1)).pos.1 = (run s i).pos.1-1 at e
      exact ⟨by omega,rfl⟩

private theorem no_seed_if_nonstandard {s : State}
    (h : ¬ (∃ T, StandardHighwayFrom s T (2,-2))) (B : Int) :
    ∀ i, ¬ AtSeed B (run s i) := by
  rintro i ⟨hw,hd,hm⟩
  obtain ⟨T,ht⟩ := canonical_seed (s := run s i) rfl hw hd hm
  exact h ⟨i+T,standard_of_suffix ht⟩

/-- Nonstandard prefixes cannot cross farther than the checked footprint,
regardless of the (potentially much larger) step budget of one replay. -/
theorem endpoint_of_footprint {D : Row → Prop} {X B cap : Int} {s : State} {N k : Nat}
    (h : AtRow D X B s) (hr : Roster D) (hu : TimedRight D k)
    (hf : FootprintRight D k cap) (hc : 0 ≤ cap)
    (ha : (B+1)%2 = axisParity s) (hs : Corridor s X B N)
    (hn : ¬ (∃ T, StandardHighwayFrom s T (2,-2))) :
    (run s N).pos.1 ≤ X+1+cap := by
  induction N using Nat.strongRecOn generalizing s with
  | ind N ih =>
    have next (j : Nat) (hjp : 0<j) (hj : j≤N) (hrow : AtRow D X B (run s j)) :
        (run s N).pos.1 ≤ X+1+cap := by
      have hn' : ¬ (∃ T, StandardHighwayFrom (run s j) T (2,-2)) := by
        rintro ⟨T,hT⟩
        exact hn ⟨j+T,standard_of_suffix hT⟩
      have ht := ih (N-j) (by omega) hrow (ha.trans (axisParity_run s j).symm)
        (hs.tail hj) hn'
      rwa [← run_add,show j+(N-j)=N by omega] at ht
    obtain ⟨r,a,hr',ha',hcol,hz,hcase⟩ := h
    rcases hcase with ⟨hA,hw|⟨hx,hd,hy⟩⟩ | ⟨hx,hd,hA⟩
    · by_cases hN : 1 ≤ N
      · have hc' : ColMask X B (step s).board a := by
          intro p hp hl hv
          change flip s.board s.pos p = _
          rw [flip_other _ (show p ≠ s.pos by intro h; subst p; omega)]
          exact hcol _ hp hl hv
        have hz' : CellMask (X+1) B (step s).board r.z := hz.west (by omega)
        apply next 1 (by decide) hN
        refine ⟨r,a,hr',ha',hc',hz',Or.inl ⟨hA,?_⟩⟩
        by_cases hw' : (step s).pos.1 < X
        · exact Or.inl hw'
        have hb := crossing_displacement s 1
        rw [show run s 1 = step s by rfl] at hb
        have hlo : X-1 ≤ s.pos.1 := by omega
        have hhi : X-1 ≤ (step s).pos.1 := by omega
        exact Or.inr (launch_mem hw (by omega : X ≤ (step s).pos.1)
          (hs 0 (by omega) hlo).1 (hs 1 hN hhi).2 ha)
      · have := crossing_displacement s N
        omega
    · by_cases hN : 2 ≤ N
      · have hnz : r.l.w ≠ 0 := by intro he; simp [he] at hA
        have hl := hr.left r hr'
        simp only [leftCheck,Bool.or_eq_true,beq_iff_eq,List.all_eq_true] at hl
        have ht := (hl.resolve_left hnz) _ hy
        rw [← hd] at ht
        exact next 2 (by decide) hN
          (footprint_transfer (s := s) hr' hA ha' hcol hz hx (by rw [hd];rfl) hs hN ht)
      · have := crossing_displacement s N
        omega
    · let y := weight s.pos-B
      let f := 2*k+1
      let o := footprint f r.z 0 y .east
      have hy := Lanes.east_mem hA
      obtain ⟨t,ht,hcheck⟩ := hu r hr' _ hy
      have hnz : r.l.east y ≠ 0 := by
        intro he
        change (r.l.east y).testBit a = true at hA
        simp [he] at hA
      have hCap : o.outcome = .seed ∨ o.maxX ≤ cap := hf r hr' y hy hnz
      have hm := footprint_sound hz f
      rw [hx,Int.sub_self,hd] at hm
      change o.ticks ≤ f ∧ Terminal (X+1) B (run s o.ticks) o.outcome ∧
        (∀ j ≤ o.ticks, (run s j).pos.1-(X+1) ≤ o.maxX) ∧
        ∀ j < o.ticks, X+1 ≤ (run s j).pos.1 at hm
      rcases hCap with hseed | hCap
      · have h := hm.2.1
        rw [hseed] at h
        exact (no_seed_if_nonstandard hn B o.ticks h).elim
      by_cases hN : N ≤ o.ticks
      · have := hm.2.2.1 N hN
        omega
      rw [rightCheck,ite_eq_right hnz,← footprint_refines] at hcheck
      change (match o.outcome with
        | .wall | .seed => true
        | .timeout => false
        | .west z' h => z' == t.z && transfer (r.l.east y) t.l h .west) = true at hcheck
      cases ho : o.outcome with
      | seed =>
        have h := hm.2.1
        rw [ho] at h
        exact (no_seed_if_nonstandard hn B o.ticks h).elim
      | timeout => simp [ho] at hcheck
      | wall =>
        have hb := near_stop (by omega : X+1 ≤ s.pos.1) hm.2.2.2
        have hh := hs o.ticks (by omega) (by omega)
        have he := hm.2.1
        rw [ho] at he
        unfold Terminal at he
        omega
      | west z' l =>
        rw [ho] at hcheck
        simp only [Bool.and_eq_true] at hcheck
        obtain ⟨hkey,htrans⟩ := hcheck
        have he := hm.2.1
        rw [ho] at he
        obtain ⟨hwest,hl,hmask⟩ := he
        have hkey' : z' = t.z := beq_iff_eq.mp hkey
        rw [hkey'] at hmask
        obtain ⟨hpos,hw,hdw⟩ := west_at_stop (by omega : X+1 ≤ s.pos.1) hm.2.2.2 hwest
        by_cases hshort : o.ticks+2 ≤ N
        · apply next (o.ticks+2) (by omega) hshort
          rw [run_add]
          rw [← hl,← hdw] at htrans
          exact footprint_transfer (s := run s o.ticks) ht hA ha'
            (footprint_col_preserved hcol hm.2.2.2) hmask hw
            (by rw [hdw];rfl) (hs.tail (by omega)) (by omega) htrans
        · have haveq : run (run s o.ticks) (N-o.ticks)=run s N := by
            rw [← run_add,show o.ticks+(N-o.ticks)=N by omega]
          have hb := crossing_displacement (run s o.ticks) (N-o.ticks)
          rw [haveq,hw] at hb
          omega

theorem finite_crossing_standard_of_footprint {D : Row → Prop} {X B cap : Int} {s : State}
    {N k : Nat} (hr : Roster D) (hu : TimedRight D k) (hf : FootprintRight D k cap)
    (hc : 0 ≤ cap) (hw : s.pos.1<X) (hb : CellMask X B s.board 0)
    (ha : (B+1)%2 = axisParity s) (hs : Corridor s X B N)
    (he : X+cap+2 ≤ (run s N).pos.1) : ∃ T, StandardHighwayFrom s T (2,-2) := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨r,hr',hz,hA⟩ := hr.start
  have hi : AtRow D X B s := by
    have h := hb.splitColumn
    refine ⟨r,0,hr',by decide,h.1,?_,Or.inl ⟨hA,Or.inl hw⟩⟩
    rw [hz]
    exact h.2
  have := endpoint_of_footprint hi hr hu hf hc ha hs hn
  omega

theorem rectangle_eleven_standard_of_footprint
    {D : Row → Prop} {X B cap : Int} {s : State} {N k : Nat}
    (hr : Roster D) (hu : TimedRight D k) (hf : FootprintRight D k cap) (hc : 0 ≤ cap)
    (hw : s.pos.1 < X) (hb : ClearBand s X B (B+11))
    (hg : RectangleGuard s X (X+cap+4) B (B+11) N)
    (he : X+cap+4 ≤ (run s N).pos.1) :
    ∃ T, StandardHighwayFrom s T (2,-2) := by
  obtain ⟨M,_,hm,hguard⟩ := first_rectangle hw (by omega) hg he
  obtain ⟨b,_,ha,hmask,h⟩ := local_eleven_to_ten hw hb hguard
  exact finite_crossing_standard_of_footprint hr hu hf hc (by omega) hmask ha h (by omega)

private theorem footprint_initial_le (f b : Nat) (x y : Int) (d : Direction) :
    x ≤ (footprint f b x y d).maxX := by
  cases f
  · exact Int.le_refl _
  · by_cases hw : y < 0 ∨ 10 < y
    · simp only [footprint,ite_eq_left hw,Int.le_refl]
    by_cases hx : x < 0
    · simp only [footprint,ite_eq_right hw,ite_eq_left hx,Int.le_refl]
    by_cases hs : y=2 ∧ d=.east ∧ b >>> (11*x.toNat)=seedBits
    · simp only [footprint,ite_eq_right hw,ite_eq_right hx,ite_eq_left hs,Int.le_refl]
    simp only [footprint,ite_eq_right hw,ite_eq_right hx,ite_eq_right hs,Int.le_max_left]

/-- Tail-recursive cap checker. It stops tracking the maximum as soon as
the cap is exceeded; only a subsequent seed can then certify success. -/
def capCheck (cap : Int) : Nat → Nat → Int → Int → Direction → Bool
  | f, b, x, y, d =>
    if cap < x then decide (go f b x y d = .seed)
    else match f with
    | 0 => true
    | f+1 =>
      if y < 0 ∨ 10 < y then true
      else if x < 0 then true
      else if y = 2 ∧ d = .east ∧ b >>> (11*x.toNat) = seedBits then true
      else
        let j := 11*x.toNat + y.toNat
        let e := turn (b.testBit j) d
        capCheck cap f (b ^^^ 2^j) (x+dx e) (y+dy e) e

theorem capCheck_iff (cap : Int) (f b : Nat) (x y : Int) (d : Direction) :
    capCheck cap f b x y d = true ↔
      (footprint f b x y d).outcome = .seed ∨ (footprint f b x y d).maxX ≤ cap := by
  induction f generalizing b x y d with
  | zero =>
    by_cases hc : cap < x
    · have hnc : ¬ x ≤ cap := by omega
      simp [capCheck,go,footprint,hc,hnc]
    · have hx : x ≤ cap := by omega
      simp [capCheck,footprint,hc,hx]
  | succ f ih =>
    by_cases hc : cap < x
    · simp only [capCheck,ite_eq_left hc,decide_eq_true_eq,footprint_refines]
      have h := footprint_initial_le (f+1) b x y d
      constructor
      · exact Or.inl
      · rintro (he|hb)
        · exact he
        · omega
    have hxcap : x ≤ cap := by omega
    by_cases hw : y < 0 ∨ 10 < y
    · simp only [capCheck,footprint,ite_eq_right hc,ite_eq_left hw,hxcap,or_true]
    by_cases hx : x < 0
    · simp only [capCheck,footprint,ite_eq_right hc,ite_eq_right hw,ite_eq_left hx,hxcap,or_true]
    by_cases hs : y=2 ∧ d=.east ∧ b >>> (11*x.toNat)=seedBits
    · simp only [capCheck,footprint,ite_eq_right hc,ite_eq_right hw,ite_eq_right hx,ite_eq_left hs,
        true_or]
    simp only [capCheck,footprint,ite_eq_right hc,ite_eq_right hw,ite_eq_right hx,ite_eq_right hs,ih]
    constructor
    · rintro (he|hb)
      · exact .inl he
      · exact .inr (Int.max_le.2 ⟨hxcap,hb⟩)
    · rintro (he|hb)
      · exact .inl he
      · exact .inr (Int.max_le.1 hb).2

def checkFootprintRow (k : Nat) (cap : Int) (r : Row) : Bool :=
  launches.all fun y =>
    if r.l.east y = 0 then true else capCheck cap (2*k+1) r.z 0 y .east

def checkFootprintChunk (w n k : Nat) (cap : Int) (rows : Nat → Row) (j : Nat) : Bool :=
  (List.range w).all fun i => if j*w+i < n then checkFootprintRow k cap (rows (j*w+i)) else true

theorem footprintRight_of_chunks {w n k : Nat} {cap : Int} {rows : Nat → Row}
    (hw : 0 < w)
    (hc : ∀ j < (n+w-1)/w, checkFootprintChunk w n k cap rows j = true) :
    FootprintRight (RowAt rows n) k cap := by
  rintro _ ⟨i,hi,rfl⟩ y hy hn
  let j := i/w
  let a := i%w
  have hj : j < (n+w-1)/w := by
    dsimp [j]
    have h := Nat.mod_lt i hw
    have hh := Nat.div_add_mod i w
    apply (Nat.lt_div_iff_mul_lt hw).2
    rw [Nat.mul_comm]
    omega
  have h := hc j hj
  simp only [checkFootprintChunk,List.all_eq_true,List.mem_range] at h
  have hh := h a (Nat.mod_lt _ hw)
  have he : j*w+a=i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i w
  rw [he,ite_eq_left hi] at hh
  simp only [checkFootprintRow,List.all_eq_true] at hh
  have hh' := hh y hy
  rw [ite_eq_right hn] at hh'
  exact (capCheck_iff _ _ _ _ _ _).1 hh'

theorem checkFootprintChunk_join {w n k : Nat} {cap : Int} {rows : Nat → Row} {j : Nat}
    (hl : checkFootprintChunk w n k cap rows (2*j) = true)
    (hr : checkFootprintChunk w n k cap rows (2*j+1) = true) :
    checkFootprintChunk (w+w) n k cap rows j = true := by
  simp only [checkFootprintChunk,List.all_eq_true,List.mem_range] at *
  intro off hoff
  by_cases h : off < w
  · have he : 2*j*w+off=j*(w+w)+off := by rw [Nat.mul_add,Nat.mul_assoc]; omega
    rw [← he]
    exact hl off h
  · have he : (2*j+1)*w+(off-w)=j*(w+w)+off := by
      rw [Nat.succ_mul,Nat.mul_add,Nat.mul_assoc]
      omega
    rw [← he]
    exact hr (off-w) (by omega)

#print axioms endpoint_of_footprint
#print axioms finite_crossing_standard_of_footprint
#print axioms rectangle_eleven_standard_of_footprint
#print axioms capCheck_iff
#print axioms footprintRight_of_chunks
#print axioms checkFootprintChunk_join

end LangtonsAnt.WidthTen
