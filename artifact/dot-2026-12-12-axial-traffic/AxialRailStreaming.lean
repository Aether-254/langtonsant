import AxialRailSearch

/-!
# Sharing partial-row contradictions across all larger cut sizes

Rather than guessing the next cut multiplicity up front, grow both
streams to the next possible stopping point. Check one child for
ending the row here, the other for at least one additional pair.
A partial contradiction can use the entire remaining budget as the
index stride: a realized stream is no longer than this upper bound.
-/

namespace LangtonsAnt.AxialRails.Search.Stream

inductive Work where
  | fixed (j : Job)
  | grow (f : Bool) (g : Graph) (h budget n : Nat) (p r : List Bool)

def Witness : Work → Prop
  | .fixed j => Possible j
  | .grow f g h budget n p r => ∃ w : Instance f g h budget,
      n ≤ w.b.size ∧ p <+: w.q.map Prod.snd ∧ r <+: w.c.map Prod.snd

def Closed (s : Work) : Prop := ¬ Witness s

def start (f : Bool) (g : Graph) (h budget : Nat) : Work :=
  .grow f g h budget 1 [] []

def branch (d : Bool) : Work → Work
  | .fixed j => .fixed j
  | .grow f g h budget n p r =>
    let k := g.enter.length+n
    if p.length ≤ r.length ∧ p.length < k then
      .grow f g h budget n (p++[d]) r
    else if r.length < k then
      .grow f g h budget n p (r++[d])
    else if d then .grow f g h budget (n+1) p r
    else .fixed (.row f g h budget n p r)

private theorem next {p u : List Bool} (hp : p <+: u) (hl : p.length < u.length) :
    ∃ d, p++[d] <+: u := by
  obtain ⟨l,rfl⟩ := hp
  cases l with
  | nil => simp at hl
  | cons d l => exact ⟨d,⟨l,by simp⟩⟩

theorem branch_ok {s : Work} (hs : Witness s) : ∃ d, Witness (branch d s) := by
  cases s with
  | fixed j => exact ⟨false,hs⟩
  | grow f g h budget n p r =>
    obtain ⟨w,hw,hp,hr⟩ := hs
    simp only [branch]
    by_cases hp' : p.length ≤ r.length ∧ p.length < g.enter.length+n
    · obtain ⟨d,hd⟩ := next hp (by rw [List.length_map,w.lengths.1]; omega)
      simp only [ite_eq_left hp']
      exact ⟨d,w,hw,hd,hr⟩
    simp only [ite_eq_right hp']
    by_cases hr' : r.length < g.enter.length+n
    · obtain ⟨d,hd⟩ := next hr (by rw [List.length_map,w.lengths.2]; omega)
      simp only [ite_eq_left hr']
      exact ⟨d,w,hw,hp,hd⟩
    simp only [ite_eq_right hr']
    by_cases e : n = w.b.size
    · exact ⟨false,w,e,hp,hr⟩
    exact ⟨true,w,by omega,hp,hr⟩

def openJob : Job → Work
  | .choose f g h b n => .grow f g h b n [] []
  | j => .fixed j

theorem open_ok {j : Job} (h : Possible j) : Witness (openJob j) := by
  cases j with
  | choose f g h' b n =>
    obtain ⟨w,hw⟩ := h
    exact ⟨w,hw,List.nil_prefix,List.nil_prefix⟩
  | row => exact h

def descend : Work → Work
  | .fixed j => openJob (Search.descend j)
  | s => s

theorem descend_ok {s : Work} (hs : Witness s) : Witness (descend s) := by
  cases s with
  | fixed j => exact open_ok (descend_possible hs)
  | grow => exact hs

def impossible : Work → Bool
  | .fixed j => Search.impossible j
  | .grow _ g h budget n p r =>
    decide (budget < n+h) || overflow p g.enter.length (budget-h) ||
      overflow r g.enter.length (budget-h)

private theorem cost {m : Int} {f : Bool} {a : Boundary} {h k : Nat}
    (hc : Chain m f a h k) : h ≤ k := by
  induction hc with
  | done => omega
  | more => omega

theorem count_ok {s : Work} (hs : Witness s) : impossible s = false := by
  cases s with
  | fixed j => exact possible_not_impossible hs
  | grow f g h budget n p r =>
    obtain ⟨w,hw,hp,hr⟩ := hs
    have := cost w.tail
    have := w.cap
    have := w.counts
    have hp' : overflow p g.enter.length (budget-h) = false := by
      have := hp.sublist.count_le true
      have := hp.sublist.count_le false
      exact decide_eq_false (by omega)
    have hr' : overflow r g.enter.length (budget-h) = false := by
      have := hr.sublist.count_le true
      have := hr.sublist.count_le false
      exact decide_eq_false (by omega)
    simp only [impossible,hp',hr',Bool.or_false]
    exact decide_eq_false (by omega)

def refuted (is : List Nat) : Work → Bool
  | .fixed _ => false
  | .grow f g _ budget _ p r =>
    clash (expand f g (g.enter.length+budget) p r).edges is

theorem cycle_ok {s : Work} (hs : Witness s) (is : List Nat) : refuted is s = false := by
  cases s with
  | fixed => rfl
  | grow f g h budget n p r =>
    obtain ⟨w,_,hp,hr⟩ := hs
    have := w.cap
    have hq : w.q.length ≤ g.enter.length+budget := by rw [w.lengths.1]; omega
    have hc : w.c.length ≤ g.enter.length+budget := by rw [w.lengths.2]; omega
    exact no_clash (expand_good_le w.holds w.fits hq hc hp hr) w.range _

def verify : Proof → Work → Bool
  | .count,s => impossible s
  | .cycle code,s => refuted (unpack 48 code) s
  | .fork l r,s => verify l (branch false s) && verify r (branch true s)
  | .step p,s => verify p (descend s)

theorem closed_fork {s : Work}
    (ha : Closed (branch false s)) (hb : Closed (branch true s)) : Closed s := by
  intro h
  obtain ⟨d,hs⟩ := branch_ok h
  cases d
  · exact ha hs
  · exact hb hs

theorem closed_step {s : Work} (h : Closed (descend s)) : Closed s :=
  fun hs => h (descend_ok hs)

theorem verified (s : Work) (p : Proof) (h : verify p s = true) : Closed s := by
  induction p generalizing s with
  | count =>
    intro hs
    rw [verify,count_ok hs] at h
    contradiction
  | cycle code =>
    intro hs
    rw [verify,cycle_ok hs] at h
    contradiction
  | fork l r ih₁ ih₂ =>
    rw [verify,Bool.and_eq_true] at h
    exact closed_fork (ih₁ _ h.1) (ih₂ _ h.2)
  | step t ih => exact closed_step (ih _ h)

theorem close_start {f : Bool} {g : Graph} {h cap : Nat}
    (hs : Closed (start f g h cap)) : Search.Closed (.choose f g h cap 1) :=
  fun he => hs (open_ok he)

end LangtonsAnt.AxialRails.Search.Stream
