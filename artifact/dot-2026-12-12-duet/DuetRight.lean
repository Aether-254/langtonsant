import DuetStages

/-!
# Right reflection in the two-column verifier

A live trajectory entering X+1 must complete a pair before ending
strictly west. The eastern step of that pair would cross the exposed
edge; the reflected west step instead activates an incoming lane.
-/
namespace LangtonsAnt.ExposedColumn.Duet
open WidthTen (dy dx pairStep)

variable {T : Table} {s : State} {X B : Int} {N t a b : Nat}

theorem east_stay {q : State} (h : q.dir=.east) : (step q).pos.1=q.pos.1 := by
  simp only [step,h]
  cases q.board q.pos <;> rfl

theorem only_horizontal {d : Direction} (hd : d.horizontal=true) :
    d=.west ∨ d=.east := by cases d <;> simp [Direction.horizontal] at hd ⊢

theorem ColMask.keep {q : Board} {p : Point} (hc : ColMask X B q a) (hp : p.1 ≠ X) :
    ColMask X B (flip q p) a := by
  intro r hr hl hu
  have hn : r ≠ p := by intro h;subst r;omega
  exact (flip_other _ hn).trans (hc r hr hl hu)

private theorem returned {u : Nat} (htab : Closed T) (c : Context s X B N) (hu : u≤N)
    (d : Deck T X B (run s u).board a b)
    (hx : (run s u).pos.1=X) (hd : (run s u).dir=.west)
    (hi : (T.row b (head (weight (run s u).pos-B))).testBit a = true) :
    Stage T s X B u a b := by
  have hp := c.axis.trans (axisParity_run s u).symm
  simp only [axisParity,hd,Direction.horizontal,ite_true] at hp
  have hk : weight (run s u).pos-B ∈ 0::ports := by
    have := c.band u hu
    simp only [ports,List.mem_cons,List.not_mem_nil,or_false]
    omega
  have chk := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (htab.2 b d.live)).2 _ hk
  refine .inside hx (by rw [hd];rfl) ⟨_,hi,?_⟩
  rw [hd]
  exact line_ok chk hi

private theorem incoming {h : Int}
    (hT : (View.target ⟨T,b⟩ .east h).testBit a = true)
    (hv : 0 ≤ vert b h .east ∧ vert b h .east ≤ 14)
    (he : (pairStep b h .east).2.2=.west)
    (hh : 0 ≤ (pairStep b h .east).2.1 ∧ (pairStep b h .east).2.1 ≤ 14) :
    let r := pairStep b h .east
    T.live.testBit r.1 = true ∧ (T.row r.1 (head r.2.1)).testBit a = true := by
  simp only [View.target,reduceCtorEq,ite_false,he,ne_eq,
    not_true_eq_false,false_or] at hT
  rw [ite_eq_right (by omega)] at hT
  split at hT
  next h => exact ⟨h,hT⟩
  next => simp at hT

theorem reflect (htab : Closed T) (c : Context s X B N) (ht : t≤N)
    (d : Deck T X B (run s t).board a b)
    (hx : (run s t).pos.1=X+1) (hd : (run s t).dir=.east)
    (hT : (View.target ⟨T,b⟩ .east (weight (run s t).pos-B)).testBit a = true) :
    ∃ b', t+2≤N ∧ Deck T X B (run s (t+2)).board a b' ∧ Stage T s X B (t+2) a b' := by
  have hx' : (run s (t+1)).pos.1=X+1 := (east_stay hd).trans hx
  have fe := c.finalWest
  have ht' : t+2≤N := by
    by_cases k : t=N
    · subst t;omega
    by_cases k : t+1=N
    · subst N;omega
    omega
  obtain ⟨hb,hz⟩ := d.right.splitColumn
  rw [Nat.mod_eq_of_lt d.hb] at hb
  rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt d.hb] at hz
  let y := weight (run s t).pos-B
  let r := pairStep b y .east
  have pair := pair_step hb hz hx (by rw [hd];rfl)
    (c.band t ht) (c.band (t+1) (by omega)) (c.band (t+2) ht')
  rw [hd] at pair
  obtain ⟨hv,hcol,hpx,hpy,hdir,hhor,htape,hbound⟩ := pair
  change (run s (t+2)).pos.1 = X+1 + dx r.2.2 at hpx
  change (run s (t+2)).dir = r.2.2 at hdir
  change weight (run s (t+2)).pos-B = r.2.1 at hpy
  have hw : r.2.2=.west := by
    rcases only_horizontal hhor with h|h
    · exact h
    have : dx r.2.2 = 1 := by change r.2.2=.east at h; rw [h];rfl
    have := c.edge (t+2) ht'
    omega
  have hw' : dx r.2.2 = -1 := by rw [hw];rfl
  obtain ⟨hl,hin⟩ := incoming hT hv hw hbound
  have hb' : r.1 < 2^15 := by
    have hy : y.toNat<15 := by have := c.band t ht;unfold y;omega
    have hj : (vert b y .east).toNat<15 := by change 0 ≤ vert b y .east ∧ vert b y .east ≤ 14 at hv;omega
    exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (n:=15) d.hb
      (Nat.pow_lt_pow_right (by decide) hy)) (Nat.pow_lt_pow_right (by decide) hj)
  have left' : ColMask X B (run s (t+1)).board a :=
    d.left.keep (p:=(run s t).pos) (by omega)
  have dn : Deck T X B (run s (t+2)).board a r.1 := by
    refine ⟨d.ha,hb',hl,left'.keep (p:=(run s (t+1)).pos) (by omega),?_⟩
    have h := hcol.join htape hb'
    rw [Nat.mul_zero,Nat.zero_add] at h
    exact h
  refine ⟨r.1,ht',dn,returned htab c ht' dn (by omega) (hdir.trans hw) ?_⟩
  rw [hpy]
  exact hin

#print axioms reflect
end LangtonsAnt.ExposedColumn.Duet

