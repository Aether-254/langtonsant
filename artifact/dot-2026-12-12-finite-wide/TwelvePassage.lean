import TwelveTimed
import TwelveAdvance

/-!
# A price on projected cuts

Give every row a positive eastern clearance. An arc to a nonzero
successor pays for all dropped columns, without consulting the replay.
Arcs to row zero need no price: a successful return raises tailRank,
and row zero has minimum rank along paths from this initial row.
-/
namespace LangtonsAnt.Twelve

abbrev Hints := Nat → Int → Nat

def costCheck (target : Hints) (cost : Nat → Nat) (i : Nat) : Bool :=
  ports.all fun e =>
    let h := target i e
    h < 16 || cost (h/16) + h%16 ≤ cost i

def radiusCheck (k : Nat) (rows : Nat → Row) (target : Hints) (cost : Nat → Nat) (i : Nat) : Bool :=
  0 < cost i && ports.all fun e =>
    let r := rows i
    target i e % 16 == 15 || r.l.east e == 0 ||
      clearBefore (cost i) k r.z 1 (e.toNat+1) true

structure Rated (n k : Nat) (rows : Nat → Row) (target : Hints) (cost : Nat → Nat) : Prop where
  valid : Span (rowCheck gateVector (replay k) n rows target) 0 n
  room : ∀ i, i < n → 0 < cost i
  pays : ∀ i, i < n → ∀ e ∈ ports, target i e/16 ≠ 0 →
    cost (target i e/16) + target i e%16 ≤ cost i
  clear : ∀ i, i < n → ∀ e ∈ ports, target i e % 16 ≠ 15 →
    (rows i).l.east e ≠ 0 → clearBefore (cost i) k (rows i).z 1 (e.toNat+1) true = true

theorem costCheck_sound {n : Nat} {target : Hints} {cost : Nat → Nat}
    (hc : Span (costCheck target cost) 0 n) :
    ∀ i, i < n → ∀ e ∈ ports, target i e/16 ≠ 0 →
      cost (target i e/16) + target i e%16 ≤ cost i := by
  intro i hi e he hne
  have h := List.all_eq_true.mp (hc i (Nat.zero_le _) hi) e he
  simp only [Bool.or_eq_true,decide_eq_true_eq] at h
  omega

theorem rated_of_fuel {n k : Nat} {rows : Nat → Row} {target : Hints} {cost : Nat → Nat}
    (hv : Span (rowCheck gateVector (replay k) n rows target) 0 n)
    (hc : Span (costCheck target cost) 0 n) :
    Rated n k rows target (fun i => cost i + k + 1) := by
  refine ⟨hv,fun i _ => by omega,?_,?_⟩
  · intro i hi e he hn
    have := costCheck_sound hc i hi e he hn
    omega
  · intro i _ _ _ _ _
    exact clearBefore_fuel (by omega)

theorem rated_of_checks {n k : Nat} {rows : Nat → Row} {target : Hints} {cost : Nat → Nat}
    (hv : Span (rowCheck gateVector (replay k) n rows target) 0 n)
    (hc : Span (costCheck target cost) 0 n)
    (hr : Span (radiusCheck k rows target cost) 0 n) :
    Rated n k rows target cost := by
  have h (i : Nat) (hi : i < n) := Bool.and_eq_true_iff.mp (hr i (Nat.zero_le _) hi)
  refine ⟨hv,fun i hi => of_decide_eq_true (h i hi).1,costCheck_sound hc,?_⟩
  intro i hi e he hd hn
  simpa only [Bool.or_eq_true,beq_iff_eq,hd,hn,false_or] using
    List.all_eq_true.mp (h i hi).2 e he

theorem Rated.row {n k i : Nat} {rows : Nat → Row} {target : Hints} {cost : Nat → Nat}
    (h : Rated n k rows target cost) (hi : i < n) :
    (((rows i).z < 2^130 ∧ leftCheck gateVector (rows i) = true) ∧
      ∀ e ∈ ports, target i e / 16 < n ∧
        rightCheck (replay k) (rows i) (rows (target i e/16)) e (target i e%16) = true) := by
  simpa only [rowCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] using
    h.valid i (Nat.zero_le _) hi

/-- Unlike the rank-only contract, this lemma retains the exact dispatch
tag, because a projected return must pay for the columns it drops. -/
theorem rightCheck_west {f : Replay} {r t : Row} {a d z : Nat} {e y : Int}
    (hc : rightCheck f r t e d = true) (he : (r.l.east e).testBit a = true)
    (hg : gate r.z e.toNat = true) (ho : f r.z e = .west z y) :
    tailRank r.z < tailRank t.z ∧
    ((d = 0 ∧ z = t.z ∧ transfer (r.l.east e) t.l y .west = true) ∨
     (0 < d ∧ Fits t (z >>> (13*(d-1))))) := by
  have hn : r.l.east e ≠ 0 := by intro h; simp [h] at he
  by_cases hd : d=15
  · simp [rightCheck,hn,hd,hg] at hc
  simp only [rightCheck,hn,hd,↓reduceIte,ho,Bool.and_eq_true,decide_eq_true_eq] at hc
  refine ⟨hc.1,?_⟩
  have hs := hc.2
  split at hs
  · left
    exact ⟨by assumption,by simpa only [Bool.and_eq_true,beq_iff_eq] using hs⟩
  · right
    exact ⟨by omega,by simpa only [Bool.and_eq_true,beq_iff_eq,Fits] using hs⟩

open WidthTen (pairStep)
open DiagonalStrip EastExcursionReplay

private theorem Guard.port {s : State} {X B : Int} {u N : Nat}
    (ctx : Guard s X B N) (axis : (B+1)%2=axisParity s) (hu : 0<u)
    (ht : u≤N) (hx : X ≤ (run s u).pos.1) (he : (run s u).dir=.east) :
    weight (run s u).pos-B ∈ ports := by
  have hm : (run s u).pos = move (run s (u-1)).pos (run s u).dir := by
    cases u with
    | zero => omega
    | succ u => rfl
  rw [he] at hm
  have hw : weight (run s u).pos = weight (run s (u-1)).pos+1 := by
    rw [hm]; simp [weight,move];omega
  have hp := axis.trans (axisParity_run s u).symm
  simp only [axisParity,he,Direction.horizontal,ite_true] at hp
  have hx' : (run s u).pos.1 = (run s (u-1)).pos.1+1 := by rw [hm];rfl
  have hl := ctx (u-1) (by omega) (by omega)
  have hh := ctx u ht (by omega)
  simp only [ports,List.mem_cons,List.not_mem_nil,or_false]
  omega

private theorem guarded_pair {s : State} {X B : Int} {r : Row} {u a A N : Nat}
    (ctx : Guard s X B N) (htime : u+2≤N) (ha : a < 8192) (hA : A.testBit a = true)
    (hc : ColMask X B (run s u).board a) (hz : Tape (X+1) B (run s u).board r.z)
    (hx : (run s u).pos.1=X) (hd : (run s u).dir.horizontal = true)
    (ht : transfer A r.l (weight (run s u).pos-B) (run s u).dir = true) :
    ∃ c, AtRight s X B r (u+2) c ∨ AtWest s X B r (u+2) c := by
  have h := ctx u (by omega) (by omega)
  have hx' : (run s (u+1)).pos.1 = X := (same_x_after_turn hd).trans hx
  have hx'' : X-5 ≤ (run s (u+2)).pos.1 := by
    change X-5 ≤ (move (run s (u+1)).pos (run s (u+2)).dir).1
    cases (run s (u+2)).dir <;> simp only [move] <;> omega
  obtain ⟨hv,hc',hx',hy',hd',hh,hz',hg⟩ :=
    pair_step hc hz hx hd h (ctx (u+1) (by omega) (by omega)) (ctx (u+2) htime hx'')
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
  · refine Or.inr ⟨ha',hc',hz',?_,hA'⟩
    change (run s (u+2)).pos.1=X+(-1) at hx'
    omega

private theorem entry_before {s : State} {X B : Int} {b t N : Nat}
    (hw : (run s t).pos.1 < X) (ht : t ≤ N) (hn : X ≤ (run s N).pos.1)
    (hb : Tape X B (run s t).board b) :
    ∃ u, t < u ∧ u ≤ N ∧ (run s u).pos.1=X ∧ (run s u).dir=.east ∧
      Tape X B (run s u).board b := by
  obtain ⟨u,hu,⟨ht',hx⟩,hp⟩ := least_witness (fun i => t ≤ i ∧ X ≤ (run s i).pos.1)
    N ⟨ht,hn⟩
  have htu : t < u := by
    by_cases he : t=u
    · subst u;omega
    omega
  have hw' (i : Nat) (hi : t ≤ i) (hi' : i < u) : (run s i).pos.1 < X :=
    Int.lt_of_not_ge (fun h => hp i hi' ⟨hi,h⟩)
  have hm (i : Nat) (hi : t ≤ i) (hi' : i ≤ u) : Tape X B (run s i).board b := by
    induction i with
    | zero =>
      rw [show t=0 by omega] at hb
      exact hb
    | succ i ih =>
      by_cases he : t=i+1
      · rwa [←he]
      exact (ih (by omega) (by omega)).west (hw' i (by omega) (by omega))
  cases u with
  | zero => omega
  | succ u =>
    have hh := eastEntry_positions (cut:=X-1) (s:=s) (t:=u)
      ⟨by have := hw' u (by omega) (by omega);omega,by omega⟩
    exact ⟨u+1,htu,hu,by omega,hh.2.2,hm _ ht' (by omega)⟩

private structure OpenCut (s : State) (X B : Int) (N : Nat) : Prop where
  west : s.pos.1 < X-4
  fresh : ∀ p : Point, X-4 ≤ p.1 → s.board p=false
  axis : (B+1)%2=axisParity s
  guard : Guard s X B N

private theorem OpenCut.later {s : State} {X Y B : Int} {N : Nat}
    (h : OpenCut s X B N) (hxy : X ≤ Y) : OpenCut s Y B N :=
  ⟨by have := h.west;omega,fun p hp => h.fresh p (by omega),h.axis,
    h.guard.weaken hxy (Nat.le_refl _)⟩

private theorem OpenCut.gate {s : State} {X B : Int} {t b N : Nat}
    (h : OpenCut s X B N) (ht : t ≤ N)
    (he : (run s t).dir=.east) (hp : (run s t).pos.1=X)
    (hh : weight (run s t).pos-B ∈ ports)
    (hm : Tape X B (run s t).board b) :
    LangtonsAnt.Twelve.gate b (weight (run s t).pos-B).toNat = true := by
  simp only [ports,List.mem_cons,List.not_mem_nil,or_false] at hh
  exact gate_local h.west h.fresh h.axis (h.guard.weaken (Int.le_refl _) ht)
    he hp (by omega) (by omega) hm

private def Here (s : State) (X B : Int) (r : Row) (t : Nat) : Prop :=
  ∃ a, AtRight s X B r t a ∨ AtWest s X B r t a

private theorem western_launch {s : State} {X B : Int} {r : Row} {t N a : Nat}
    (h : OpenCut s X B N) (ht : t ≤ N) (hn : X < (run s N).pos.1)
    (hl : leftCheck gateVector r = true)
    (hw : AtWest s X B r t a) :
    ∃ v, t < v ∧ v ≤ N ∧ Here s X B r v := by
  obtain ⟨u,hu,hu',hx,hd,hm⟩ := entry_before hw.xpos ht (Int.le_of_lt hn)
    (hw.col.join hw.tape hw.small)
  have hp := h.guard.port h.axis (by omega) hu' (by omega) hd
  have hg := h.gate hu' hd hx hp hm
  obtain ⟨A,hA,htr⟩ := leftCheck_sound (fun h₁ h₂ => gateVector_sound h₁ h₂)
    hl hw.small hw.bit hp hg
  rw [←hd] at htr
  obtain ⟨hc,hz⟩ := Tape.splitColumn hm
  rw [low_lead _ hw.small] at hc
  rw [suffix_lead _ hw.small] at hz
  have hor : (run s u).dir.horizontal=true := by rw [hd];rfl
  have ht' := room_for_pair hu' hor (by omega)
  exact ⟨u+2,by omega,ht',guarded_pair h.guard ht' hw.small hA hc hz hx hor htr⟩

private theorem shifted_west {s : State} {X B : Int} {r : Row} {t b d : Nat}
    (h : Tape (X+1) B (run s t).board b) (hx : (run s t).pos.1=X) (hd : 0 < d)
    (hf : Fits r (b >>> (13*(d-1)))) :
    Here s (X+d) B r t := by
  have hm := h.shift (show X+1 ≤ X+(d:Int) by omega)
  rw [show (X+(d:Int)-(X+1)).toNat=d-1 by omega] at hm
  obtain ⟨hc,hz⟩ := Tape.splitColumn hm
  rw [hf.1] at hz
  exact ⟨_,Or.inr ⟨Nat.mod_lt _ (by decide),hc,hz,by omega,hf.2⟩⟩

private theorem Rated.continue {s : State} {X B : Int} {n k i t N : Nat}
    {rows : Nat → Row} {target : Hints} {cost : Nat → Nat}
    (h : Rated n k rows target cost) (ctx : OpenCut s X B N) (hi : i < n)
    (ht : t ≤ N) (hn : X + cost i ≤ (run s N).pos.1)
    (hr : tailRank (rows 0).z ≤ tailRank (rows i).z) (ha : Here s X B (rows i) t) :
    ∃ j, j ≤ N ∧ Subband.Embedded 13 B (run s j) := by
  suffices aux : ∀ m, N-t ≤ m → ∃ j, j ≤ N ∧ Subband.Embedded 13 B (run s j) from
    aux _ (Nat.le_refl _)
  intro m
  induction m using Nat.strongRecOn generalizing X i t with
  | ind m ih =>
    intro hm
    have hroom := h.room i hi
    obtain ⟨a,act | west⟩ := ha
    case inr =>
      obtain ⟨v,hv,hv',ha'⟩ := western_launch ctx ht (by omega) (h.row hi).1.2 west
      exact ih (N-v) (by omega) ctx hi hv' hn hr ha' (Nat.le_refl _)
    have hp := Lanes.east_mem act.bit
    have hg := (ctx.later (show X ≤ X+1 by omega)).gate ht act.dir act.xpos hp act.tape
    obtain ⟨hj,hc⟩ := (h.row hi).2 _ hp
    let e := weight (run s t).pos-B
    let j := target i e / 16
    let d := target i e % 16
    change j < n at hj
    change rightCheck (replay k) (rows i) (rows j) e d = true at hc
    have hne : (rows i).l.east e ≠ 0 := by
      have hb : ((rows i).l.east e).testBit a = true := act.bit
      intro hz
      simp [hz] at hb
    have hd : d ≠ 15 := by
      intro he
      change gate (rows i).z e.toNat = true at hg
      simp [rightCheck,hne,he,hg] at hc
    have he := timed_replay ctx.guard ht hn act.xpos act.dir act.col act.tape
      (h.clear i hi e hp hd hne)
    change Timed s X B a t N (replay k (rows i).z e) at he
    cases ho : replay k (rows i).z e with
    | timeout =>
      have hno := rightCheck_sound hc act.bit hg
      rw [ho] at hno
      exact False.elim hno
    | wall => rw [ho] at he; exact False.elim he
    | seed =>
      rw [ho] at he
      obtain ⟨v,_,hv,hs⟩ := he
      exact ⟨v,hv,hs⟩
    | west z y =>
      rw [ho] at he
      obtain ⟨v,hv,hv',hx,hdir,hy,hcol,hz⟩ := he
      have htv : t < v := by
        have := act.xpos
        by_cases heq : t=v
        · subst v;omega
        omega
      obtain ⟨hinc,hret⟩ := rightCheck_west hc act.bit hg ho
      have hj' : j ≠ 0 := by
        intro heq
        rw [heq] at hinc
        omega
      have hpays : cost j + d ≤ cost i := h.pays i hi e hp hj'
      have hr' : tailRank (rows 0).z ≤ tailRank (rows j).z := by omega
      rcases hret with ⟨h₀,hz',htr⟩ | ⟨hd',hf⟩
      · subst z
        rw [←hy,←hdir] at htr
        have hor : (run s v).dir.horizontal=true := by rw [hdir];rfl
        have htime := room_for_pair hv' hor (by omega)
        have hnext := guarded_pair ctx.guard htime act.small act.bit hcol hz hx hor htr
        exact ih (N-(v+2)) (by omega) ctx hj htime (by omega) hr' hnext (Nat.le_refl _)
      · have hnext := shifted_west hz hx hd' hf
        exact ih (N-v) (by omega) (ctx.later (show X ≤ X+(d:Int) by omega))
          hj hv' (by omega) hr' hnext (Nat.le_refl _)

/-- A bounded guarded passage forces a real seed no later than its end.
Only weights within the observed x interval are constrained. The entire
suffix from X−4 is initially white, as required by the seed test. -/
theorem Rated.embedded_before {s : State} {X B : Int} {n k N : Nat}
    {rows : Nat → Row} {target : Hints} {cost : Nat → Nat}
    (h : Rated n k rows target cost) (hn : 0<n) (hz : (rows 0).z=0)
    (hw : (rows 0).l.w.testBit 0 = true)
    (hwest : s.pos.1 < X-4) (fresh : ∀ p : Point, X-4 ≤ p.1 → s.board p=false)
    (axis : (B+1)%2=axisParity s)
    (band : ∀ i, i≤N → X-5 ≤ (run s i).pos.1 → (run s i).pos.1 ≤ X+cost 0 →
      B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B+12)
    (reach : X+cost 0 ≤ (run s N).pos.1) :
    ∃ j, j ≤ N ∧ Subband.Embedded 13 B (run s j) := by
  obtain ⟨t,ht,hx,hp⟩ := least_witness (fun i => X+cost 0 ≤ (run s i).pos.1) N reach
  have hub (i : Nat) (hi : i ≤ t) : (run s i).pos.1 ≤ X+cost 0 := by
    by_cases he : i=t
    · subst i
      cases t with
      | zero => rw [run_zero];omega
      | succ t =>
        have he' := eastEntry_positions (cut:=X+cost 0-1) (s:=s) (t:=t)
          ⟨by have := hp t (by omega);omega,by omega⟩
        omega
    have := hp i (by omega)
    omega
  have ctx : OpenCut s X B t :=
    ⟨hwest,fresh,axis,fun i hi hX => band i (by omega) hX (hub i hi)⟩
  have start : Here s X B (rows 0) 0 := by
    refine ⟨0,Or.inr ⟨by decide,?_,?_,by rw [run_zero];omega,hw⟩⟩
    · intro p hx _ _
      rw [run_zero,fresh p (by omega)]
      simp
    · intro p hx _ _
      rw [run_zero,fresh p (by omega),hz]
      simp
  obtain ⟨j,hj,he⟩ := h.continue ctx hn (Nat.zero_le _) hx (Nat.le_refl _) start
  exact ⟨j,by omega,he⟩

#print axioms Rated.embedded_before
#print axioms rated_of_fuel
#print axioms rated_of_checks

end LangtonsAnt.Twelve

