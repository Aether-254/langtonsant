import FourteenReplayBudget

/-! Executable path certificates for visible launches. One checked care
mask can drive every compatible physical tape. -/
namespace LangtonsAnt.Fourteen.Table
open ReplayMask

set_option maxHeartbeats 0
set_option maxRecDepth 12000

structure Pattern where
  e : Nat
  price : Nat
  steps : Nat
  kind : Nat
  care : Nat
  want : Nat
  flips : Nat
  finalP : Nat
  finalH : Nat
  deriving Repr, DecidableEq

def Pattern.seedValid (r : Pattern) : Bool :=
  match replayFlight r.steps r.want r.e r.price with
  | none => false
  | some g => decide
      (g.care=r.care ∧ g.flips=r.flips ∧
        g.l=2*(r.finalP:Int) ∧ g.h=r.finalH ∧ g.d=.east ∧ r.finalH≤14 ∧ r.finalP<r.price)

def Pattern.traceValid (r : Pattern) : Bool :=
  let t := replayTrace r.steps r.want r.e r.price
  decide (t.care=r.care ∧ t.flips=r.flips) &&
    (if r.kind=0 then decide (t.stop=.wall)
     else decide (1≤r.kind ∧ r.kind≤13 ∧ r.kind%2=1 ∧ t.stop=.west r.kind))

def Pattern.valid (r : Pattern) : Bool :=
  decide (0<r.price ∧ (r.want &&& r.care)=r.want) &&
    if r.kind=15 then r.seedValid else r.traceValid

def Pattern.fits (r : Pattern) (b e q : Nat) : Bool :=
  decide (r.e=e ∧ r.price≤q ∧ (b &&& r.care)=r.want) &&
    if r.kind=15 then decide (r.finalP<r.price) && seed (b ^^^ r.flips) r.finalP r.finalH
    else true

private theorem Pattern.valid_parts {r : Pattern} (h : r.valid=true) :
    (0<r.price ∧ (r.want &&& r.care)=r.want) ∧
    (if r.kind=15 then r.seedValid else r.traceValid)=true := by
  simpa only [Pattern.valid,Bool.and_eq_true,decide_eq_true_eq] using h

private theorem Pattern.fit_parts {r : Pattern} {b e q : Nat} (h : r.fits b e q=true) :
    (r.e=e ∧ r.price≤q ∧ (b &&& r.care)=r.want) ∧
    (if r.kind=15 then decide (r.finalP<r.price) && seed (b ^^^ r.flips) r.finalP r.finalH
     else true)=true := by
  simpa only [Pattern.fits,Bool.and_eq_true,decide_eq_true_eq] using h

private theorem Pattern.trace_parts {r : Pattern} (hv : r.valid=true) (hn : r.kind≠15) :
    let t := replayTrace r.steps r.want r.e r.price
    t.care=r.care ∧ t.flips=r.flips ∧
      (if r.kind=0 then decide (t.stop=.wall)
       else decide (1≤r.kind ∧ r.kind≤13 ∧ r.kind%2=1 ∧ t.stop=.west r.kind))=true := by
  have h := (r.valid_parts hv).2
  rw [ite_eq_right hn] at h
  simpa only [Pattern.traceValid,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h

/-- A checked nonterminal record yields just its certified west tape,
or an earlier true seed. -/
theorem Pattern.west {r : Pattern} {b e q : Nat} (hv : r.valid=true)
    (hf : r.fits b e q=true) (hw : 1≤r.kind ∧ r.kind≤13) :
    ∃ fuel, replay fuel b e q=.seed ∨ replay fuel b e q=.west (b ^^^ r.flips) r.kind := by
  obtain ⟨_,hcanon⟩ := (r.valid_parts hv).1
  obtain ⟨he,hq,hb⟩ := (r.fit_parts hf).1
  subst e
  let t := replayTrace r.steps r.want r.e r.price
  obtain ⟨hc,hflip,hstop⟩ := r.trace_parts hv (by omega)
  change t.care=r.care at hc
  change t.flips=r.flips at hflip
  change (if r.kind=0 then decide (t.stop=.wall) else _) = true at hstop
  rw [ite_eq_right (show r.kind≠0 by omega)] at hstop
  have hs : t.stop=.west r.kind := (of_decide_eq_true hstop).2.2.2
  have ht := replayTrace_raise hq (show replayTrace r.steps r.want r.e r.price=t from rfl)
    (by simp [hs])
  have ha : b &&& (replayTrace r.steps r.want r.e q).care =
      r.want &&& (replayTrace r.steps r.want r.e q).care := by
    rw [ht,hc,hb,hcanon]
  have h := replay_agrees ha
  rw [ht] at h
  refine ⟨r.steps,h.imp_right ?_⟩
  intro hu
  simpa only [Trace.finish,hs,hflip] using hu

/-- A checked terminal record returns a wall or an actual seed. A
masked seed prefix still tests the final seed on the input tape. -/
theorem Pattern.done {r : Pattern} {b e q : Nat} (hv : r.valid=true)
    (hf : r.fits b e q=true) (hd : r.kind=0 ∨ r.kind=15) :
    ∃ fuel, replay fuel b e q=.seed ∨ replay fuel b e q=.wall := by
  obtain ⟨_,hcanon⟩ := (r.valid_parts hv).1
  obtain ⟨⟨he,hq,hb⟩,hguards⟩ := r.fit_parts hf
  subst e
  rcases hd with hwall|hseed
  · let t := replayTrace r.steps r.want r.e r.price
    obtain ⟨hc,_,hs⟩ := r.trace_parts hv (by omega)
    change t.care=r.care at hc
    change (if r.kind=0 then decide (t.stop=.wall) else _) = true at hs
    rw [ite_eq_left hwall] at hs
    have hstop : t.stop=.wall := of_decide_eq_true hs
    have ht := replayTrace_raise hq (show replayTrace r.steps r.want r.e r.price=t from rfl)
      (by simp [hstop])
    have ha : b &&& (replayTrace r.steps r.want r.e q).care =
        r.want &&& (replayTrace r.steps r.want r.e q).care := by
      rw [ht,hc,hb,hcanon]
    have h := replay_agrees ha
    rw [ht] at h
    refine ⟨r.steps,h.imp_right ?_⟩
    intro hu
    simpa only [Trace.finish,hstop] using hu
  · have h := (r.valid_parts hv).2
    rw [ite_eq_left hseed] at h hguards
    obtain ⟨_,hseedcheck⟩ := Bool.and_eq_true_iff.mp hguards
    unfold Pattern.seedValid at h
    cases hg : replayFlight r.steps r.want r.e r.price with
    | none => rw [hg] at h; contradiction
    | some g =>
      rw [hg] at h
      obtain ⟨hc,hflip,hL,hH,hD,hh,hp⟩ := of_decide_eq_true h
      have hhf := replayFlight_raise hq hg
      have ha : b &&& g.care = r.want &&& g.care := by rw [hc,hb,hcanon]
      have hP0 : (g.l/2).toNat = r.finalP := by omega
      have hH0 : g.h.toNat = r.finalH := by omega
      have hcheck : g.checkSeed b q=true := by
        unfold Flight.checkSeed
        apply Bool.and_eq_true_iff.mpr
        refine ⟨decide_eq_true ?_,?_⟩
        · exact ⟨by omega,by omega,by omega,by omega,hD⟩
        · rw [hflip,hP0,hH0]
          exact hseedcheck
      exact ⟨r.steps+1,Or.inl (replay_seed_of_flight (by omega) hhf ha hcheck)⟩

#print axioms Pattern.west
#print axioms Pattern.done
end LangtonsAnt.Fourteen.Table
