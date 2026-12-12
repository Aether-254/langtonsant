import CertifiedWidthTwelve
import Axial104

namespace LangtonsAnt

/-- It suffices to bound the cyclic layers of consistent words in one
physical frame and one heading. No uniqueness of words is assumed. -/
def DiagonalSpanBound (P : Nat) : Prop :=
  ∀ {w : Nat → Bool}, ConsistentWord P w → wordDrift P w=(2,-2) →
    layerWidth P w ≤ 13

abbrev Period104SpanBound : Prop := DiagonalSpanBound 104

private theorem no_north_pair (s : State)
    (h₁ : (step s).dir≠.north) (h₂ : (step (step s)).dir≠.north) :
    (step (step s)).pos.2=s.pos.2-1 := by
  have axis (q : State) : (step q).dir.horizontal = !q.dir.horizontal := by
    cases hd : q.dir <;> cases hc : q.board q.pos <;>
      simp [step,hd,hc,turn,Direction.left,Direction.right,Direction.horizontal]
  have haxis := axis (step s)
  have hm₁ : (step s).pos=move s.pos (step s).dir := rfl
  have hm₂ : (step (step s)).pos=move (step s).pos (step (step s)).dir := rfl
  rw [hm₂,hm₁]
  cases hd : (step s).dir <;> cases he : (step (step s)).dir <;>
    simp [hd,he,Direction.horizontal,move] at h₁ h₂ haxis ⊢ <;> omega

private theorem no_north_interval (s : State) (k : Nat)
    (h : ∀ j, 0<j → j≤2*k → (run s j).dir≠.north) :
    (run s (2*k)).pos.2=s.pos.2-k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (fun j h₁ h₂ => h j h₁ (by omega))
    have ha : (step (run s (2*k))).dir≠.north := h (2*k+1) (by omega) (by omega)
    have hb : (step (step (run s (2*k)))).dir≠.north := h (2*k+1+1) (by omega) (by omega)
    have hc := no_north_pair (run s (2*k)) ha hb
    change (run s (2*k+1+1)).pos.2=(run s (2*k)).pos.2-1 at hc
    rw [show 2*(k+1)=2*k+1+1 by omega,hc,hprev]
    omega

private theorem north_phase_of_se {s : State} {T P : Nat}
    (hP : 4<P) (h : HighwayFrom s T P (2,-2)) :
    ∃ j, 0<j ∧ j≤P ∧ (run s (T+j)).dir=.north := by
  apply Classical.byContradiction
  intro hn
  have hclock := h.x_clock
  change (2*2-(P:Int))%4=0 at hclock
  have hp : 2*(P/2)=P := by omega
  have hh (j : Nat) (h₁ : 0<j) (h₂ : j≤2*(P/2)) :
      (run (run s T) j).dir≠.north := by
    rw [←run_add]
    intro hd
    exact hn ⟨j,h₁,by omega,hd⟩
  have hyp := no_north_interval (run s T) (P/2) hh
  rw [←run_add,hp] at hyp
  have ht := congrArg Prod.snd (h T (Nat.le_refl _)).1
  change (run s (T+P)).pos.2=(run s T).pos.2+(-2) at ht
  omega

private theorem southeast_captured {s : State} {T P : Nat}
    (sound : DiagonalSpanBound P) (hP : 4<P) (hf : FiniteSupport s.board)
    (h : HighwayFrom s T P (2,-2)) :
    EventuallyStandard s := by
  obtain ⟨j,_,_,hd⟩ := north_phase_of_se hP h
  let U := T+j
  let w : Nat → Bool := fun i => readColor s (U+i)
  have hu : HighwayFrom s U P (2,-2) := fun n hn => h n (by dsimp [U] at hn; omega)
  have hw : ConsistentWord P w := periodic_tail_consistent_at_start hf (by omega) hu
  have hdw : wordDrift P w=(2,-2) := by
    change (run s U).dir=.north at hd
    rw [show w=(fun i=>readColor s (U+i)) from rfl,UnitDiagonal.wordDrift_of_highway hu,hd]
    rfl
  have hspan := sound hw hdw
  let u := run s U
  let t := translate (negPoint u.pos) u
  have hstart : t.pos=(0,0) := by
    change addPoint (negPoint u.pos) u.pos=(0,0)
    apply Prod.ext <;> simp [addPoint,negPoint] <;> omega
  have hdir : t.dir=.north := hd
  have hr : readColor t=w := by
    funext i
    dsimp only [t,w]
    rw [translate_readColor]
    simp only [readColor,u,←run_add]
  have hpositions (i : Nat) :
      weight (wordPos w i)=weight (run s (U+i)).pos-weight u.pos := by
    rw [←hr,wordPos_reads hstart hdir,show t=translate (negPoint u.pos) u from rfl,translate_run,←run_add]
    change weight (addPoint (negPoint u.pos) (run s (U+i)).pos) = _
    simp only [weight,negPoint,addPoint]
    omega
  let B := botLayer P w+weight u.pos
  have hband (n : Nat) : B≤weight (run s (U+n)).pos ∧
      weight (run s (U+n)).pos≤B+13 := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hn : n<P
      · have hlo := botLayer_le_layer (w:=w) hn
        have hhi := layer_le_topLayer (w:=w) hn
        change botLayer P w≤weight (wordPos w n) at hlo
        change weight (wordPos w n)≤topLayer P w at hhi
        rw [hpositions] at hlo hhi
        unfold layerWidth at hspan
        dsimp [B]
        omega
      · have hk := ih (n-P) (by omega)
        have hs := congrArg weight (hu (U+(n-P)) (by omega)).1
        rw [show U+(n-P)+P=U+n by omega] at hs
        simp only [weight] at hs
        change B ≤ (run s (U+(n-P))).pos.1+(run s (U+(n-P))).pos.2 ∧ _ at hk
        unfold weight at hk ⊢
        omega
  apply Twelve.Certified.span_thirteen_standard hf B U
  intro n hn
  simpa only [show U+(n-U)=n by omega] using hband (n-U)

theorem diagonal_standard_of_span {P : Nat} (sound : DiagonalSpanBound P) {s : State} {T : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hP : 4<P) (hd : DiagonalDrift v) (h : HighwayFrom s T P v) :
    EventuallyStandard s := by
  obtain ⟨r,hr⟩ : ∃ r, rotatePoint r v=(2,-2) := by
    obtain ⟨x,y⟩ := v
    unfold DiagonalDrift at hd
    dsimp at hd
    rcases hd with ⟨hx|hx,hy|hy⟩ <;> rw [hx,hy]
    · exact ⟨.east,rfl⟩
    · exact ⟨.north,rfl⟩
    · exact ⟨.south,rfl⟩
    · exact ⟨.west,rfl⟩
  have hh := h.rotate r
  rw [hr] at hh
  obtain ⟨V,z,hz,hV⟩ := southeast_captured sound hP (finiteSupport_rotate hf r) hh
  have hout := hV.rotate (inverseRotation r)
  rw [rotateState_inverse] at hout
  refine ⟨V,_,?_,hout⟩
  obtain ⟨x,y⟩ := z
  rcases hz with ⟨hx,hy⟩
  cases r <;> simp [DiagonalDrift,rotatePoint,inverseRotation] at hx hy ⊢ <;> omega

theorem period104_standard_of_span (sound : Period104SpanBound) {s : State} {T : Nat} {v : Point}
    (hf : FiniteSupport s.board) (h : HighwayFrom s T 104 v) :
    EventuallyStandard s :=
  diagonal_standard_of_span sound hf (by decide) (h.period104_diagonal hf) h

/-- A diagonal orbit of short period cannot lie in a checked narrow
class unless its asserted period is 104. -/
theorem short_diagonal_period_of_span {P : Nat} (sound : DiagonalSpanBound P)
    {s : State} {T : Nat} {v : Point} (hf : FiniteSupport s.board)
    (h₁ : 4<P) (h₂ : P≤104) (hd : DiagonalDrift v)
    (h : HighwayFrom s T P v) : P=104 := by
  obtain ⟨U,w,hw,hU⟩ := diagonal_standard_of_span sound hf h₁ hd h
  have hp := hU.1.period_dvd_of_diagonal104 hw h
  omega

theorem standard_iff_read_period104_of_span (sound : Period104SpanBound) {s : State}
    (hf : FiniteSupport s.board) :
    EventuallyStandard s ↔ ∃ T, ∀ n≥T, readColor s (n+104)=readColor s n := by
  constructor
  · rintro ⟨T,v,_,h⟩
    exact ⟨T,highwayFrom_iff_reads.1 ⟨v,h.1⟩⟩
  · rintro ⟨T,h⟩
    obtain ⟨v,hv⟩ := highwayFrom_iff_reads.2 h
    exact period104_standard_of_span sound hf hv

/-- Every 104-step consistent word is a cyclic phase of the standard
read word, once the period's shape bound has been checked. -/
theorem consistent104_is_cyclic_of_span (sound : Period104SpanBound) {w : Nat → Bool}
    (h : ConsistentWord 104 w) :
    ∃ t<104, ∀ i, w ((t+i)%104)=standardColor i := by
  obtain ⟨s,hf,hh,hr⟩ := h.realizable (by decide)
  obtain ⟨T,v,_,hT⟩ := period104_standard_of_span sound hf hh
  refine ⟨T%104,Nat.mod_lt _ (by decide),fun i => ?_⟩
  have he := hT.2 i
  rw [hr] at he
  simpa only [Nat.add_mod,Nat.mod_mod] using he

#print axioms short_diagonal_period_of_span
#print axioms standard_iff_read_period104_of_span
#print axioms consistent104_is_cyclic_of_span

#print axioms period104_standard_of_span

end LangtonsAnt
