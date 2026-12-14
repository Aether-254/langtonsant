import RootPartial

/-!
# A decision procedure for the rooted prefix obstruction

A ledger starts at elapsed time T with V already counted visits. The
distance pruning step uses only the fact that no visit can occur before
that many further steps. Both directions are proved, including realizing
a successful branch by a bona fide ant trajectory.
-/

namespace LangtonsAnt.RangePower.Root

def Ledger (c L T V m : Nat) (s : State) : Prop :=
  ∀ k ≤ m, c*(T+k) ≤ L*(V+visits s k O)

variable {c L T V m : Nat} {s : State} {x : Partial}

theorem Ledger.eligible (h : Ledger c L T V m s) :
    c*(T+min m (dist s.pos s.dir)) ≤ L*V := by
  have he := h _ (Nat.min_le_left m (dist s.pos s.dir))
  rwa [distance_free (Nat.min_le_right _ _),Nat.add_zero] at he

theorem Ledger.next (h : Ledger c L T V (m+1) s) :
    Ledger c L (T+1) (V+tick s.pos) m (step s) := by
  intro k hk
  have he := h (k+1) (Nat.succ_le_succ hk)
  rwa [split_one,←Nat.add_assoc V,show T+(k+1)=T+1+k by omega] at he

theorem Ledger.cons (ha : c*T ≤ L*V)
    (h : Ledger c L (T+1) (V+tick s.pos) m (step s)) : Ledger c L T V (m+1) s := by
  rintro (_|k) hk
  · simpa [visits,DiagonalStrip.visitTimes] using ha
  · rw [split_one,←Nat.add_assoc V,show T+(k+1)=T+1+k by omega]
    exact h _ (Nat.le_of_succ_le_succ hk)

def fork (o : Option Bool) (f : Bool → Bool) : Bool :=
  match o with
  | none => f false || f true
  | some b => f b

theorem fork_iff (o : Option Bool) (f : Bool → Bool) :
    fork o f=true ↔ ∃ b, Allowed o b ∧ f b=true := by
  cases o <;> simp [fork,Allowed,Bool.exists_bool]

def search (c L : Nat) : Nat → Nat → Nat → Partial → Bool
  | 0,T,V,_ => decide (c*T ≤ L*V)
  | m+1,T,V,x =>
      if c*(T+min (m+1) (dist x.pos x.dir)) ≤ L*V then
        fork (x.board x.pos) (fun b =>
          search c L m (T+1) (V+tick x.pos) (x.advance b))
      else false

theorem search_iff :
    search c L m T V x=true ↔ ∃ s, x.Extends s ∧ Ledger c L T V m s := by
  induction m generalizing T V x with
  | zero =>
    rw [search,decide_eq_true_eq]
    constructor
    · intro ha
      obtain ⟨s,hx⟩ := x.completion
      refine ⟨s,hx,?_⟩
      intro k hk
      simpa [Nat.eq_zero_of_le_zero hk,visits,DiagonalStrip.visitTimes] using ha
    · rintro ⟨s,_,hs⟩
      simpa [visits,DiagonalStrip.visitTimes] using hs 0 (Nat.le_refl 0)
  | succ m ih =>
    rw [search]
    constructor
    · intro h
      split at h
      next he =>
        obtain ⟨b,hb,hw⟩ := (fork_iff _ _).mp h
        obtain ⟨t,ht,hl⟩ := ih.mp hw
        obtain ⟨s,hx,_,hs⟩ := Partial.restore hb ht
        rw [hx.1,←hs] at hl
        exact ⟨s,hx,Ledger.cons
          (Nat.le_trans (Nat.mul_le_mul_left c (Nat.le_add_right _ _)) he) hl⟩
      next => contradiction
    · rintro ⟨s,hx,hl⟩
      have he := hl.eligible
      rw [←hx.1,←hx.2.1] at he
      rw [ite_eq_left he,fork_iff]
      refine ⟨s.board s.pos,hx.forward.1,ih.mpr ⟨step s,hx.forward.2,?_⟩⟩
      rw [hx.1]
      exact hl.next

def blank : Partial := ⟨fun _ => none,O,.north⟩

def test (c L m : Nat) := search c L m 0 0 blank

theorem test_iff :
    test c L m=true ↔ ∃ s, Canonical s ∧ Through s O c L m := by
  rw [test,search_iff]
  simp [Canonical,Partial.Extends,blank,Ledger,Through,eq_comm,and_assoc]

theorem obstruction_iff (hc : 0 < c) :
    UniformGap c L ↔ ∃ m, 0 < m ∧ test c L m=false := by
  constructor
  · rintro ⟨D,N,_,h⟩
    refine ⟨N+1,Nat.zero_lt_succ _,Bool.eq_false_iff.mpr ?_⟩
    intro he
    obtain ⟨s,_,ht⟩ := test_iff.mp he
    exact incompatible (Nat.zero_lt_succ N) (ht _ (Nat.le_refl _)) (h s O _ (Nat.le_succ _))
  · rintro ⟨m,hm,hf⟩
    apply uniform_of_test hm
    intro s p ht
    exact Bool.eq_false_iff.mp hf
      (test_iff.mpr ⟨_,normalized s p (start hc hm ht),ht.normalize⟩)

theorem deadline (hc : 0 < c) (hm : 0 < m) (hf : test c L m=false)
    (s : State) (p : Point) : ¬Through s p c L m := by
  intro ht
  exact Bool.eq_false_iff.mp hf
    (test_iff.mpr ⟨_,normalized s p (start hc hm ht),ht.normalize⟩)

theorem deadline_ineq (hc : 0 < c) (hm : 0 < m) (hf : test c L m=false)
    (s : State) (p : Point) (n : Nat) :
    m*(L*visits s n p) + n ≤ m*(c*n) + (m*(L*m)+m) := by
  simpa [remainder] using budget (s:=s) (p:=p) (U:=0)
    (fun _ _ => deadline hc hm hf _ _) n

end LangtonsAnt.RangePower.Root
