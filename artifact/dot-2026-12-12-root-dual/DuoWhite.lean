import DuoScan

/-!
# Normalizing the first site to a white origin

The scan is for arbitrary second sites, so a common translation,
rotation or reflection of the two targets is harmless. Reflection
also complements the board. It need not preserve finite support.
-/

namespace LangtonsAnt.RangePower.Root.Duo
open Phase (inside)

def Pace (p q : Point) (s : State) (c L n : Nat) : Prop :=
  ∀ k≤n, c*k ≤ L*inside [p,q] s k

variable {s : State} {p q : Point} {c L m n : Nat}

theorem swap (p q : Point) (s : State) (n : Nat) :
    inside [p,q] s n=inside [q,p] s n := by
  unfold inside Mouth.tally Mouth.times
  apply congrArg List.length
  apply List.filter_congr
  intro i _
  simp [or_comm]

theorem reflected (q : Point) (s : State) (n : Nat) :
    inside [O,reflect q] (mirror s) n=inside [O,q] s n := by
  unfold inside Mouth.tally Mouth.times mirror
  apply congrArg List.length
  apply List.filter_congr
  intro i _
  rw [StripRow.view_run]
  simp [StripRow.view,StripRow.point,StripRow.signed,reflect,Prod.ext_iff,O]

theorem toll_symm (p q : Point) : toll p q=toll q p := by
  have h (x y : Int) : (x-y).natAbs=(y-x).natAbs := by omega
  simp only [toll,h p.1 q.1,h p.2 q.2]

theorem toll_flip (q : Point) : toll O (reflect q)=toll O q := by
  simp [toll,reflect]

theorem toll_rotate (d : Direction) (p : Point) : toll O (rotatePoint d p)=toll O p := by
  cases d <;> simp [toll,rotatePoint,Nat.add_comm,and_comm]

theorem toll_shift (s : State) (q : Point) :
    toll O (Adaptive.relocate s q)=toll s.pos q := by
  rw [Adaptive.relocate,toll_rotate]
  have h (x y : Int) : (0-(-x+y)).natAbs=(x-y).natAbs := by omega
  simp only [toll,addPoint,negPoint,h]

theorem bleach (h : Canonical s) (q : Point) :
    ∃ t z, Profile.white.Good t ∧ toll O z=toll O q ∧
      ∀ k, inside [O,z] t k = inside [O,q] s k := by
  cases hb : s.board O
  · exact ⟨s,q,Profile.good_white h hb,rfl,fun _ => rfl⟩
  · have hc : Canonical (mirror s) := by
      simp [Canonical,mirror,StripRow.view,StripRow.dir,StripRow.point,StripRow.signed,
        h.1,h.2,O]
    have hw : (mirror s).board O=false := by
      change (!s.board O)=false
      rw [hb];rfl
    exact ⟨_,_,Profile.good_white hc hw,toll_flip q,reflected q s⟩

theorem normalize_sites (hs : s.pos=p) (q : Point) :
    ∃ t z, Profile.white.Good t ∧ toll O z=toll p q ∧
      ∀ k, inside [O,z] t k = inside [p,q] s k := by
  subst p
  obtain ⟨t,z,hg,he,hw⟩ := bleach (normalized s s.pos rfl) (Adaptive.relocate s q)
  refine ⟨t,z,hg,he.trans (toll_shift s q),?_⟩
  intro k
  rw [hw,←Adaptive.relocate_inside s]
  simp only [List.map_cons,List.map_nil]
  have ht : Adaptive.relocate s s.pos=O := by
    cases hd : s.dir <;> simp [Adaptive.relocate,hd,negPoint,addPoint,O,rotatePoint,inverseRotation] <;> omega
  rw [ht]

theorem at_first (hc : seek m 0 0 0 Profile.white=true)
    (hd : 5*L<24*c) (h : Pace p q s c L n) (hs : s.pos=p) :
    Bounds c L n (inside [p,q] s n) (toll p q) := by
  obtain ⟨t,z,hg,he,hw⟩ := normalize_sites hs q
  have hl : Ledger z c L 0 0 n t := by
    intro k hk
    rw [Nat.zero_add,Nat.zero_add,hw]
    exact h _ hk
  have ht := seek_bounds hc hd hg hl (by simp) (by simp [Bounds,grade,Shape])
  rwa [Nat.zero_add,Nat.zero_add,hw,he] at ht

theorem pace_bounds (hc : seek m 0 0 0 Profile.white=true)
    (hd : 5*L<24*c) (h : Pace p q s c L n) :
    Bounds c L n (inside [p,q] s n) (toll p q) := by
  by_cases hn : 0<n
  · have hp : s.pos∈[p,q] := by
      apply Classical.byContradiction
      intro he
      have hh : inside [p,q] s 1=0 := by
        rw [inside,Mouth.tally_step,ite_eq_right he]
        rfl
      have hu := h 1 hn
      rw [hh,Nat.mul_zero,Nat.mul_one] at hu
      omega
    rcases List.mem_cons.mp hp with he|he
    · exact at_first hc hd h he
    · have ht : Pace q p s c L n := fun k hk => by rw [swap];exact h _ hk
      rw [swap,toll_symm]
      exact at_first hc hd ht (List.mem_singleton.mp he)
  · rw [show n=0 by omega,show inside [p,q] s 0=0 by rfl]
    simp [Bounds,grade,Shape]

end LangtonsAnt.RangePower.Root.Duo
