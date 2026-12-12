import AxialRailGraph

/-!
# Exhausting the two tagged event streams

A choice node splits on the next cut multiplicity. A row node splits
on the next tag in either stream. A branch can end only by exhausting
its traffic budget, by an incompatible event count, or by a verified
cycle in its integer difference constraints.
-/

namespace LangtonsAnt.AxialRails.Search

private theorem count_port (xs : Events) (d : Bool) :
    (xs.map Prod.snd).count d = (port xs d).length := by
  rw [List.count_eq_length_filter,List.filter_map,port,List.length_map,List.length_map]
  rfl

private theorem count_sum (xs : List Bool) :
    xs.count true + xs.count false = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> rw [List.count_cons,List.count_cons,List.length_cons] <;>
      simp <;> omega

private theorem traffic_ge {m : Int} {f : Bool} {a : Boundary} {h k : Nat}
    (hc : Chain m f a h k) : h ≤ k := by
  induction hc with
  | done => omega
  | more => omega

/-- The data in one possible continuation. The solver need not guess
actual times; they supply a satisfying assignment in the soundness proof. -/
structure Instance (f : Bool) (g : Graph) (h budget : Nat) where
  m : Int
  range : 4 ≤ m
  σ : Nat → Int
  a : Boundary
  b : Boundary
  q : Events
  c : Events
  cost : Nat
  holds : Holds m σ g a
  bal : a.leave.length = a.size
  fits : Fits m f a b q c
  positive : 0 < b.size
  bal' : b.leave.length = b.size
  tail : Chain m f b h cost
  cap : b.size+cost ≤ budget

variable {f : Bool} {g : Graph} {h budget n : Nat}

theorem Instance.width (w : Instance f g h budget) :
    w.a.size = g.enter.length := by
  rw [Boundary.size,← w.holds.1,List.length_map]

theorem Instance.counts (w : Instance f g h budget) :
    (w.q.map Prod.snd).count true = g.enter.length ∧
    (w.q.map Prod.snd).count false = w.b.size ∧
    (w.c.map Prod.snd).count true = g.enter.length ∧
    (w.c.map Prod.snd).count false = w.b.size := by
  simp only [count_port,w.fits.qIn,w.fits.qOut,w.fits.cIn,w.fits.cOut,w.bal,w.bal',w.width]
  exact ⟨trivial,rfl,w.width,trivial⟩

theorem Instance.lengths (w : Instance f g h budget) :
    w.q.length = g.enter.length+w.b.size ∧ w.c.length = g.enter.length+w.b.size := by
  have hq := count_sum (w.q.map Prod.snd)
  have hc := count_sum (w.c.map Prod.snd)
  rw [List.length_map] at hq hc
  have := w.counts
  omega

inductive Job where
  | choose (f : Bool) (g : Graph) (h budget n : Nat)
  | row (f : Bool) (g : Graph) (h budget n : Nat) (p r : List Bool)
  deriving Repr

def Possible : Job → Prop
  | .choose f g h budget n => ∃ w : Instance f g h budget, n ≤ w.b.size
  | .row f g h budget n p r => ∃ w : Instance f g h budget,
      n = w.b.size ∧ p <+: w.q.map Prod.snd ∧ r <+: w.c.map Prod.snd

def Closed (j : Job) : Prop := ¬ Possible j

def branch (bit : Bool) : Job → Job
  | .choose f g h budget n =>
      if bit then .choose f g h budget (n+1) else .row f g h budget n [] []
  | .row f g h budget n p r =>
      let k := g.enter.length+n
      if p.length ≤ r.length ∧ p.length < k then .row f g h budget n (p ++ [bit]) r
      else if r.length < k then .row f g h budget n p (r ++ [bit])
      else .row f g h budget n p r

private theorem next_bit {p u : List Bool} (hp : p <+: u) (hl : p.length < u.length) :
    ∃ bit : Bool, p ++ [bit] <+: u := by
  obtain ⟨l,rfl⟩ := hp
  cases l with
  | nil => simp at hl
  | cons b l => exact ⟨b,⟨l,by simp⟩⟩

theorem choose_bit {j : Job} (hs : Possible j) : ∃ bit, Possible (branch bit j) := by
  cases j with
  | choose f g h budget n =>
    obtain ⟨w,hw⟩ := hs
    by_cases he : n = w.b.size
    · exact ⟨false,w,he,List.nil_prefix,List.nil_prefix⟩
    exact ⟨true,w,by omega⟩
  | row f g h budget n p r =>
    obtain ⟨w,hw,hp,hr⟩ := hs
    by_cases hq : p.length ≤ r.length ∧ p.length < g.enter.length+n
    · obtain ⟨b,hb⟩ := next_bit hp (by rw [List.length_map,w.lengths.1]; omega)
      refine ⟨b,?_⟩
      rw [branch]
      simp only [ite_eq_left hq]
      exact ⟨w,hw,hb,hr⟩
    by_cases hc : r.length < g.enter.length+n
    · obtain ⟨b,hb⟩ := next_bit hr (by rw [List.length_map,w.lengths.2]; omega)
      refine ⟨b,?_⟩
      simp only [branch,ite_eq_right hq,ite_eq_left hc]
      exact ⟨w,hw,hp,hb⟩
    refine ⟨false,?_⟩
    simp only [branch,ite_eq_right hq,ite_eq_right hc]
    exact ⟨w,hw,hp,hr⟩

def descend : Job → Job
  | .row f g (h+1) budget n p r =>
    let k := g.enter.length+n
    if p.length = k ∧ r.length = k then
      .choose f (expand f g k p r) h (budget-n) 1
    else .row f g (h+1) budget n p r
  | j => j

theorem descend_possible {j : Job} (hs : Possible j) : Possible (descend j) := by
  cases j with
  | choose => exact hs
  | row f g h budget n p r =>
    cases h with
    | zero => exact hs
    | succ h =>
      simp only [descend]
      split
      · rename_i he
        obtain ⟨w,rfl,hp,hr⟩ := hs
        have ep := hp.eq_of_length (by rw [List.length_map,w.lengths.1]; exact he.1)
        have er := hr.eq_of_length (by rw [List.length_map,w.lengths.2]; exact he.2)
        subst p r
        have hnew := expand_full w.holds w.fits w.lengths.1 w.lengths.2
        have ht := w.tail
        have hcap := w.cap
        generalize w.cost = cost at ht hcap
        cases ht with
        | @more a b q c h' k fit nz eq rest =>
          refine ⟨⟨w.m,w.range,_,w.b,b,q,c,k,hnew,w.bal',fit,nz,eq,rest,by omega⟩,nz⟩
      exact hs

def overflow (p : List Bool) (a b : Nat) : Bool :=
  decide (a < p.count true ∨ b < p.count false)

def impossible : Job → Bool
  | .choose _ _ h budget n => decide (budget < n+h)
  | .row _ g _ _ n p r =>
    let a := g.enter.length
    let k := a+n
    overflow p a n || overflow r a n ||
      (if p.length = k ∧ r.length = k then
        decide ((pins (mix (wire 0 p)) true).length ≠
          (pins (mix (wire k r)) true).length)
      else false)

private theorem polarity (w : Instance f g h budget) :
    (pins (mix (wire 0 (w.q.map Prod.snd))) true).length =
      (pins (mix (wire (g.enter.length+w.b.size) (w.c.map Prod.snd))) true).length := by
  let k := g.enter.length+w.b.size
  let τ := extend k w.q w.c w.σ
  have ha := congrArg List.length (w.fits.shift true)
  rw [List.length_map] at ha
  have h₁ : label τ (wire 0 (w.q.map Prod.snd)) = w.q := label_q _ _ w.lengths.1
  have h₂ : label τ (wire k (w.c.map Prod.snd)) = w.c := label_c _ _ w.lengths.2
  have he₁ := (label_mix _ _).trans (congrArg alternate h₁)
  have he₂ := (label_mix _ _).trans (congrArg alternate h₂)
  rw [← he₁,← he₂,← label_pins,← label_pins,List.length_map,List.length_map] at ha
  exact ha

theorem possible_not_impossible {j : Job} (hs : Possible j) : impossible j = false := by
  cases j with
  | choose f g h budget n =>
    obtain ⟨w,hw⟩ := hs
    have := traffic_ge w.tail
    have := w.cap
    exact decide_eq_false (by omega)
  | row f g h budget n p r =>
    obtain ⟨w,rfl,hp,hr⟩ := hs
    have h₁ : overflow p g.enter.length w.b.size = false := by
      have := hp.sublist.count_le true
      have := hp.sublist.count_le false
      have := w.counts
      exact decide_eq_false (by omega)
    have h₂ : overflow r g.enter.length w.b.size = false := by
      have := hr.sublist.count_le true
      have := hr.sublist.count_le false
      have := w.counts
      exact decide_eq_false (by omega)
    simp only [impossible,h₁,h₂,Bool.false_or]
    split
    · rename_i he
      rw [hp.eq_of_length (by rw [List.length_map,w.lengths.1]; exact he.1),
        hr.eq_of_length (by rw [List.length_map,w.lengths.2]; exact he.2)]
      exact decide_eq_false (fun hn => hn (polarity w))
    rfl

def refuted (is : List Nat) : Job → Bool
  | .choose .. => false
  | .row f g _ _ n p r => clash (expand f g (g.enter.length+n) p r).edges is

theorem possible_not_refuted {j : Job} (hs : Possible j) (is : List Nat) :
    refuted is j = false := by
  cases j with
  | choose => rfl
  | row f g h budget n p r =>
    obtain ⟨w,rfl,hp,hr⟩ := hs
    exact no_clash (expand_good w.holds w.fits w.lengths.1 w.lengths.2 hp hr) w.range _

/-- Packed positive-cycle witness, least significant byte first.
The bound 48 is only a certificate-size limit; the verifier still checks
every selected edge, adjacency and the strict sign of the whole cycle. -/
def unpack : Nat → Nat → List Nat
  | 0,_ => []
  | fuel+1,n => if n = 0 then [] else (n%256-1) :: unpack fuel (n/256)

inductive Proof where
  | count
  | cycle (code : Nat)
  | fork (left right : Proof)
  | step (child : Proof)

/-- Every branch is checked. A step with an incomplete row, or a fork
after the last bit, keeps the same job rather than silently accepting. -/
def verify : Proof → Job → Bool
  | .count,j => impossible j
  | .cycle code,j => refuted (unpack 48 code) j
  | .fork l r,j => verify l (branch false j) && verify r (branch true j)
  | .step t,j => verify t (descend j)

theorem closed_fork {j : Job}
    (ha : Closed (branch false j)) (hb : Closed (branch true j)) : Closed j := by
  intro h
  obtain ⟨b,hs⟩ := choose_bit h
  cases b
  · exact ha hs
  · exact hb hs

theorem closed_step {j : Job} (h : Closed (descend j)) : Closed j :=
  fun hj => h (descend_possible hj)

theorem verified (j : Job) (p : Proof) (h : verify p j = true) : Closed j := by
  induction p generalizing j with
  | count =>
    intro hj
    rw [verify,possible_not_impossible hj] at h
    contradiction
  | cycle is =>
    intro hj
    rw [verify,possible_not_refuted hj] at h
    contradiction
  | fork l r ih₁ ih₂ =>
    rw [verify,Bool.and_eq_true] at h
    exact closed_fork (ih₁ _ h.1) (ih₂ _ h.2)
  | step t ih =>
    exact closed_step (ih _ h)

theorem traffic_bound {m : Int} {k cap : Nat} (hm : 4 ≤ m)
    (hs : Closed (.choose f root h cap 1)) (hc : Chain m f blank (h+1) k) : cap < k := by
  by_cases he : cap < k
  · exact he
  apply False.elim
  apply hs
  cases hc with
  | @more a b q c h' k fit nz eq rest =>
    exact ⟨⟨m,hm,fun _ => 0,blank,b,q,c,k,⟨rfl,rfl,by intro e hi; contradiction⟩,
      rfl,fit,nz,eq,rest,by omega⟩,nz⟩

end LangtonsAnt.AxialRails.Search
