import ShuttlePad

/-!
# Exact black counts and a fixed rectangle for a whole interval of delays

For M≥44 let n=⌊(M−44)/10⌋. Every prescribed delay up to
8n²+60n+41 has a seed with exactly M black cells. Its black bounding
rectangle, independent of the delay, has five columns and 4n+19 rows.
The starting pose may vary; all prefix positions stay inside the box.
-/
namespace LangtonsAnt.Shuttle.Pad

def base (n d : Nat) := (thin n).run d

theorem base_state (n d : Nat) : (base n d).toState=run (thin n).toState d :=
  FiniteState.toState_run _ _

theorem base_marks (n d : Nat) (p : Point) (h : p ∈ (base n d).black) :
    (run (thin n).toState d).board p=true := by
  rw [← base_state]
  exact decide_eq_true h

theorem base_range (n d : Nat) (hd : d≤physicalStart n) :
    10*n+32≤(base n d).black.length ∧ (base n d).black.length≤10*n+42 := by
  have he := (marked_balance (thin n) (thin_nodup n) d).2
  rw [thin_balance,show (thin n).black=thinMarks n from rfl,thin_length] at he
  have hb := (control n d hd).2
  unfold base
  omega

def pad (n d k : Nat) : FiniteState :=
  {base n d with black := (base n d).black ++ (spares n).take k}

theorem pad_nodup (n d k : Nat) : (pad n d k).black.Nodup := by
  simp only [pad,List.nodup_append]
  refine ⟨(marked_balance (thin n) (thin_nodup n) d).1,
    (spares_nodup n).sublist (List.take_sublist k _),?_⟩
  intro p hp q hq he
  subst q
  exact (spares_safe (List.mem_of_mem_take hq)).2 (live n d p (base_marks n d p hp))

theorem pad_open (n d k : Nat) (p : Point) (hp : Domain n p) :
    (pad n d k).toState.board p=(base n d).toState.board p := by
  have hn : p ∉ (spares n).take k :=
    fun h => (spares_safe (List.mem_of_mem_take h)).2 hp
  simp [pad,FiniteState.toState,hn]

theorem base_active (n d j : Nat) :
    Domain n (run (base n d).toState j).pos := by
  rw [base_state,← run_add]
  exact home n (d+j)

theorem coupling (n d k j : Nat) :
    (run (pad n d k).toState j).pos=(run (base n d).toState j).pos ∧
    (run (pad n d k).toState j).dir=(run (base n d).toState j).dir ∧
    ∀ p, Domain n p →
      (run (pad n d k).toState j).board p=(run (base n d).toState j).board p := by
  induction j with
  | zero => exact ⟨rfl,rfl,pad_open n d k⟩
  | succ j ih =>
    obtain ⟨hp,hd,hb⟩ := ih
    have hc := hb _ (base_active n d j)
    simp only [run_succ,step,hp,hd,hc,true_and]
    intro p hk
    simp [flip,hb p hk]

theorem unaltered (n d k T U : Nat) :
    Paired (pad n d k).toState T U ↔ Paired (base n d).toState T U := by
  have hp := fun j => (coupling n d k j).1
  have hd := fun j => (coupling n d k j).2.1
  have hf : ∀ j, readColor (pad n d k).toState j=readColor (base n d).toState j := by
    intro j
    unfold readColor
    rw [hp]
    exact (coupling n d k j).2.2 _ (base_active n d j)
  simp only [Paired,StandardHighwayFrom,HighwayFrom,hp,hd,hf]

structure Fixed (n M N : Nat) (r : FiniteState) : Prop where
  nodup : r.black.Nodup
  length : r.black.length=M
  frame : ∀ p ∈ r.black, Frame n p
  left : (0,ceiling n+3) ∈ r.black
  right : (4,ceiling n+3) ∈ r.black
  foot : (2,floorY n-6) ∈ r.black
  path : ∀ j, j≤N → withinHead n (run r.toState j).pos
  first : Paired r.toState N (N+25)

theorem fixed (n M d N : Nat) (hm : 10*n+44≤M) (hm' : M≤10*n+53)
    (he : d+N=physicalStart n) :
    Fixed n M N (pad n d (M-(base n d).black.length)) := by
  let k := M-(base n d).black.length
  have hd : d≤physicalStart n := by omega
  have hb := base_range n d hd
  have hk : 2≤k ∧ k≤22 := by unfold k;omega
  have hc := corners n k hk.1
  obtain ⟨ha,ht⟩ := thin_delay n d N he
  change Fixed n M N (pad n d k)
  refine ⟨pad_nodup _ _ _,?_,?_,List.mem_append.mpr (Or.inr hc.1),
    List.mem_append.mpr (Or.inr hc.2),List.mem_append.mpr (Or.inl (bottom n d hd)),
    ?_,(unaltered n d k _ _).mpr ha⟩
  · change ((base n d).black ++ (spares n).take k).length=M
    rw [List.length_append,List.length_take,spares_length]
    unfold k at hk ⊢
    omega
  · intro p hp
    rcases List.mem_append.mp hp with h|h
    · have hh := thin_ink n d hd p (base_marks n d p h)
      unfold inFive at hh
      simp only [Frame,ceiling,floor_eq]
      omega
    · exact (spares_safe (List.mem_of_mem_take h)).1
  · intro j hj
    rw [(coupling n d k j).1]
    exact (ht j hj).1

def index (M : Nat) := (M-44)/10

def arrange (M N : Nat) : FiniteState :=
  let n := index M
  let d := physicalStart n-N
  pad n d (M-(base n d).black.length)

/-- The exact same black count and the same bounding rectangle
support every delay from zero to the stated quadratic horizon. -/
theorem all_delays (M N : Nat) (hm : 44≤M) (hn : N≤physicalStart (index M)) :
    Fixed (index M) M N (arrange M N) := by
  have h₀ : 10*index M+44≤M := by unfold index;omega
  have h₁ : M≤10*index M+53 := by unfold index;omega
  exact fixed (index M) M (physicalStart (index M)-N) N h₀ h₁ (by omega)

end LangtonsAnt.Shuttle.Pad
