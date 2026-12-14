import DiagonalCapacity

/-!
# Projection rank, dwell, and the next pair record

A completed visit to the two levels is distinguished from the unfinished
final transfer into the next pair. The latter contributes exactly one
additional east entry. The rank is computed directly from current ink.
-/
namespace LangtonsAnt.DiagonalLedger

def rank (q : State) (X B : Int) (r : Nat) : Nat :=
  3*oddInk q X B r - evenInk q X B r

def frontHit (L : Int) (q : State) : Nat := if level q.pos=L+1 then 1 else 0

def westHit (L : Int) (q : State) : Nat :=
  if level q.pos=L ∧ q.dir=.west then 1 else 0

def pairHit (L : Int) (q : State) : Nat :=
  if level q.pos=L ∨ level q.pos=L+1 then 1 else 0

private def portion (X B : Int) (k : Nat) (q : State) : Nat :=
  if level q.pos=2*X-B+1 ∧ B≤weight q.pos ∧
    weight q.pos≤B+2*(k:Int) then 1 else 0

variable {s : State} {X B L : Int} {r n t u : Nat}

theorem tally_mono (s : State) (f : State → Nat) (ht : t≤n) :
    tally s f t ≤ tally s f n := by
  induction n with
  | zero => rw [show t=0 by omega];exact Nat.le_refl _
  | succ n ih =>
    by_cases h : t=n+1
    · rw [h];exact Nat.le_refl _
    rw [tally];exact Nat.le_trans (ih (by omega)) (by omega)

theorem Passage.rank_eq (w : Passage s X B r n) :
    rank (run s n) X B r = tally s (layer (2*X-B)) n := by
  unfold rank
  have := w.balance
  omega

theorem Passage.before (w : Passage s X B r n) (ht : t≤n)
    (hx : level (run s t).pos < 2*X-B) : Passage s X B r t :=
  ⟨⟨w.pair.aligned,w.pair.start,hx,fun i hi => w.pair.ceiling i (by omega)⟩,
    w.clear,fun i hi => w.band i (by omega)⟩

theorem Passage.rises (w : Passage s X B r n)
    (hx : level (run s t).pos<2*X-B) (ht : t≤u) (hu : u<n)
    (h : level (run s u).pos=2*X-B) (he : (run s u).dir=.east) :
    rank (run s t) X B r < rank (run s n) X B r := by
  rw [(w.before (by omega) hx).rank_eq,w.rank_eq]
  have hm := tally_mono s (layer (2*X-B)) ht
  have hn := tally_mono s (layer (2*X-B)) (show u+1≤n by omega)
  rw [tally,show layer (2*X-B) (run s u)=1 by simp [layer,h,he]] at hn
  omega

private theorem portion_zero (q : State) (X B : Int) : portion X B 0 q=0 := by
  unfold portion level weight;split <;> omega

private theorem portion_step (q : State) (X B : Int) (k : Nat) :
    portion X B (k+1) q = portion X B k q + atSite (throat X B (k+1)) q := by
  unfold portion atSite
  have h : q.pos=throat X B (k+1) ↔
      level q.pos=2*X-B+1 ∧ weight q.pos=B+2*((k+1:Nat):Int)-1 := by
    simp [throat,port,move,level,weight,Prod.ext_iff];omega
  by_cases h₁ : level q.pos=2*X-B+1
  · by_cases h₂ : B≤weight q.pos
    · have parity : weight q.pos ≤ B + 2*(k:Int) ∨
          weight q.pos = B+2*((k+1:Nat):Int)-1 ∨ B+2*((k+1:Nat):Int)<weight q.pos := by
        simp only [weight,level] at h₁ ⊢;omega
      simp only [h,h₁,h₂,true_and]
      split <;> split <;> split <;> omega
    simp [h,h₂,h₁];omega
  simp [h,h₁]

private theorem tally_add (s : State) (f g : State → Nat) (n : Nat) :
    tally s (fun q => f q + g q) n = tally s f n + tally s g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tally,tally,tally,ih];omega

theorem Passage.front_count (w : Passage s X B r n) :
    tally s (frontHit (2*X-B)) n = oddInk (run s n) X B r := by
  have h (k : Nat) : tally s (portion X B k) n = oddInk (run s n) X B k := by
    induction k with
    | zero =>
      rw [oddInk]
      clear w
      induction n <;> simp_all [tally,portion_zero]
    | succ k ih =>
      have hc : s.board (throat X B (k+1))=false :=
        w.clear _ (by simp [throat,port,move];omega)
      have hs : portion X B (k+1) =
          fun q => portion X B k q + atSite (throat X B (k+1)) q :=
        funext (fun q => portion_step q X B k)
      rw [hs,tally_add,ih,w.pair.front_ink (throat_level X B (k+1)) hc,oddInk]
  rw [←h]
  apply tally_congr;intro i hi
  have h' := w.band i (by omega)
  simp [frontHit,portion,h'.1,h'.2]

theorem Exposed.west_total (w : Exposed s L n) :
    tally s (westHit L) n=tally s (frontHit L) n := by
  have shift (i : Nat) (hi : i<n) :
      frontHit L (run s i) = westHit L (run s (i+1)) := by
    have hm : (run s (i+1)).pos=move (run s i).pos (run s (i+1)).dir := rfl
    by_cases h : level (run s i).pos=L+1
    · have hd := (w.front h hi rfl).2.2
      simp only [frontHit,westHit,h,hm,hd,and_true,↓reduceIte]
      have hx : level (move (run s i).pos .west)=L := by
        simp only [level,move] at h ⊢;omega
      simp [hx]
    have hn : ¬ (level (run s (i+1)).pos=L ∧ (run s (i+1)).dir=.west) := by
      rintro ⟨he,hd⟩
      rw [hm,hd] at he
      simp only [level,move] at h he
      omega
    simp only [frontHit,westHit,h,hn,↓reduceIte]
  have h (k : Nat) (hk : k≤n) : tally s (westHit L) k + westHit L (run s k) =
      tally s (frontHit L) k := by
    induction k with
    | zero =>
      have hx := w.start
      simp [tally,westHit,show level s.pos≠L by omega]
    | succ k ih =>
      specialize ih (by omega)
      rw [tally,tally,shift k hk]
      omega
  have hf := h n (Nat.le_refl _)
  simpa only [westHit,show level (run s n).pos≠L by have := w.stop;omega,
    false_and,↓reduceIte,Nat.add_zero] using hf

theorem Exposed.total_visits (w : Exposed s L n) :
    tally s (pairHit L) n=tally s (layer L) n + 2*tally s (frontHit L) n := by
  have h : tally s (pairHit L) n =
      tally s (fun q => layer L q+(westHit L q+frontHit L q)) n := by
    apply tally_congr;intro i _
    by_cases hp : level (run s i).pos=L
    · have hd := w.horizontal hp i rfl
      cases hx : (run s i).dir <;> simp [hx,Direction.horizontal,pairHit,layer,
        frontHit,westHit,hp] at hd ⊢ <;> omega
    simp [pairHit,layer,frontHit,westHit,hp]
  rw [h,tally_add,tally_add,w.west_total]
  omega

theorem oddInk_le (q : State) (X B : Int) (k : Nat) : oddInk q X B k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have := ink_le q (throat X B (k+1))
    rw [oddInk];omega

theorem Passage.dwell (w : Passage s X B r n) (hr : 0<r) :
    tally s (pairHit (2*X-B)) n≤5*r-2 ∧
    (tally s (pairHit (2*X-B)) n=5*r-2 ↔ Full (run s n) X B r) := by
  rw [w.pair.total_visits,w.front_count]
  have hc := w.capacity hr
  have := oddInk_le (run s n) X B r
  refine ⟨by omega,?_⟩
  constructor
  · intro he;exact hc.2.mp (by omega)
  · intro hf
    have hp (k : Nat) (hk : k≤r) : oddInk (run s n) X B k=k := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [oddInk,ih (by omega),hf.2.2.1 (k+1) (by omega) hk]
    have := hp r (Nat.le_refl _)
    have := hc.2.mpr hf
    omega

structure Advance (s : State) (X B : Int) (r n : Nat) : Prop where
  aligned : (B+1)%2=axisParity s
  start : level s.pos<2*X-B
  clear : ∀ p : Point, X≤p.1 → s.board p=false
  band : ∀ i, i≤n → B≤weight (run s i).pos ∧ weight (run s i).pos≤B+2*(r:Int)
  record : level (run s n).pos=2*X-B+2
  prior : ∀ i, i<n → level (run s i).pos≤2*X-B+1

private theorem below_last (s : State) (L : Int) (h : level s.pos<L) (n : Nat) :
    ∃ u, u≤n ∧ level (run s u).pos<L ∧ ∀ i, u<i → i≤n → L≤level (run s i).pos := by
  induction n with
  | zero => exact ⟨0,by omega,h,by intros;omega⟩
  | succ n ih =>
    by_cases h' : level (run s (n+1)).pos<L
    · exact ⟨n+1,by omega,h',by intros;omega⟩
    obtain ⟨u,hu,hx,hi⟩ := ih
    refine ⟨u,by omega,hx,?_⟩
    intro i h₁ h₂
    by_cases he : i=n+1
    · rw [he];omega
    exact hi i h₁ (by omega)

theorem Advance.last (w : Advance s X B r n) :
    ∃ u, u+1<n ∧ Passage s X B r u ∧
      (∀ i, u<i → i≤n → 2*X-B≤level (run s i).pos) ∧
      tally s (layer (2*X-B)) n = tally s (layer (2*X-B)) u+1 := by
  obtain ⟨u,hu,hp,hafter⟩ := below_last s _ w.start n
  have hn := w.record
  have hl : u<n := by
    apply Nat.lt_of_not_ge;intro he
    rw [show u=n by omega] at hp;omega
  have ax : (2*X-B+1)%2=axisParity s := by have := w.aligned;omega
  have wf : Passage s X B r u :=
    ⟨⟨ax,w.start,hp,fun i hi => w.prior i (by omega)⟩,w.clear,fun i hi => w.band i (by omega)⟩
  have hx := hafter (u+1) (by omega) hl
  have mv : (run s (u+1)).pos = move (run s u).pos (run s (u+1)).dir := rfl
  have he : level (run s (u+1)).pos=2*X-B ∧ (run s (u+1)).dir=.east := by
    have hw := ax.trans (axisParity_run s (u+1)).symm
    cases hd : (run s (u+1)).dir <;> rw [hd] at mv <;>
      simp only [level,mv,axisParity,hd,Direction.horizontal,Bool.false_eq_true,
        ↓reduceIte,move,weight,and_true,reduceCtorEq] at hp hx hw ⊢ <;> omega
  have hu' : u+1<n := by
    apply Nat.lt_of_not_ge;intro h
    rw [show n=u+1 by omega] at hn;omega
  refine ⟨u,hu',wf,hafter,?_⟩
  have key (i : Nat) (hi : u+1<i) (he : i≤n) : layer (2*X-B) (run s i)=0 := by
    cases i with
    | zero => omega
    | succ i =>
      unfold layer
      apply ite_eq_right
      rintro ⟨hh,hd⟩
      have h := hafter i (by omega) (by omega)
      change level (move (run s i).pos (run s (i+1)).dir)=_ at hh
      rw [hd] at hh
      simp only [level,move] at h hh;omega
  have htail (k : Nat) (hk : u+1<k) (hle : k≤n) :
      tally s (layer (2*X-B)) k = tally s (layer (2*X-B)) u+1 := by
    induction k with
    | zero => omega
    | succ k ih =>
      rw [tally]
      by_cases hz : k=u+1
      · subst k;rw [tally,show layer (2*X-B) (run s (u+1))=1 by simp only [layer,he.1,he.2,true_and,↓reduceIte]]
        have := wf.pair.stop
        rw [show layer (2*X-B) (run s u)=0 by simp [layer,show level (run s u).pos≠2*X-B by omega]]
      rw [key k (by omega) (by omega),Nat.add_zero,ih (by omega) (by omega)]
  exact htail n hu' (Nat.le_refl _)

theorem Advance.capacity (w : Advance s X B r n) (hr : 0<r) :
    tally s (layer (2*X-B)) n≤3*r-1 ∧
    (tally s (layer (2*X-B)) n=3*r-1 →
      ∃ u, u+1<n ∧ Passage s X B r u ∧ Full (run s u) X B r) := by
  obtain ⟨u,hu,wt,_,ha⟩ := w.last
  have hc := wt.capacity hr
  exact ⟨by omega,fun h => ⟨u,hu,wt,hc.2.mp (by omega)⟩⟩

theorem Advance.span14 (w : Advance s X B 7 n) :
    tally s (layer (2*X-B)) n ≤ 20 := (w.capacity (by decide)).1

#print axioms Passage.rises
#print axioms Passage.dwell
#print axioms Advance.capacity
#print axioms Advance.span14
end LangtonsAnt.DiagonalLedger
