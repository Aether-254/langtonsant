import RibbonGuard

/-!
# One selected lane of the symbolic corner checker
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

theorem Chart.injective {f : Chart} (h : f.perp) {p q : Point}
    (hu : f.u p=f.u q) (hv : f.v p=f.v q) : p=q := by
  obtain ⟨d,e,X,Y⟩ := f
  cases d <;> cases e <;>
    simp [perp,u,v,Direction.horizontal,along,Prod.ext_iff] at * <;> omega

namespace Paint

def agrees (s : State) (f : Chart) (W H X Y : Nat) : Prop :=
  ∀ (p : Point) (u v : Nat), f.u p=(u:Int) → f.v p=(v:Int) → u<32 → v<32 →
    (u<W → s.board p=X.testBit (atCell u v)) ∧
    (v<H → s.board p=Y.testBit (atCell v u))

structure Lane (s : State) (f : Chart) (b : Batch) (i x y : Nat) : Prop where
  same : agrees s f b.W b.H ((b.cols >>> i) ^^^ x) ((b.rows >>> i) ^^^ y)
  pair : ∀ u v, u<32 → v<32 → x.testBit (atCell u v)=y.testBit (atCell v u)

variable {s : State} {f : Chart} {b : Batch} {i x y m u v : Nat}

theorem Lane.of_agrees (h : agrees s f b.W b.H (b.cols >>> i) (b.rows >>> i)) :
    Lane s f b i 0 0 :=
  ⟨by simpa using h,by simp⟩

private theorem low (x j : Nat) :
    Nat.beq (Nat.land 1 (Nat.shiftRight x j)) 0= !(x.testBit j) := by
  change Nat.beq (1 &&& (x >>> j)) 0=_
  rw [Nat.one_and_eq_mod_two,← Nat.add_zero j,← Nat.testBit_shiftRight]
  simp only [Nat.add_zero,Nat.testBit_zero]
  rw [Bool.eq_iff_iff,Nat.beq_eq]
  rw [Bool.not_eq_true',decide_eq_false_iff_not]
  omega

private theorem dark_read (b : Batch) (x m u v : Nat) (hm : m.testBit i=true) :
    (dark b x m u v).testBit i=
      ((column b u v).testBit i ^^ x.testBit (atCell u v)) := by
  rw [dark,low,Nat.land_eq,Nat.xor_eq]
  cases x.testBit (atCell u v) <;>
    simp [Nat.testBit_xor,Nat.testBit_and,hm]

theorem Lane.read (h : Lane s f b i x y) {p : Point}
    (hu : f.u p=(u:Int)) (hv : f.v p=(v:Int)) (hU : u<32) (hV : v<32)
    (hm : m.testBit i=true) (hvis : hidden b u v=false) :
    (dark b x m u v).testBit i=s.board p := by
  rw [dark_read _ _ _ _ _ hm]
  obtain ⟨hc,hr⟩ := h.same p u v hu hv hU hV
  by_cases he : b.W≤u
  · have hh : v<b.H := by
      simp [hidden,Nat.ble_eq,he] at hvis
      apply Nat.lt_of_not_ge
      intro hg
      rw [Nat.ble_eq.mpr hg] at hvis
      contradiction
    rw [column,Nat.ble_eq.mpr he,Bool.cond_true,h.pair u v hU hV,hr hh,Nat.testBit_xor]
    change ((b.rows >>> atCell v u).testBit i ^^ y.testBit (atCell v u)) = _
    rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight,Nat.add_comm i]
  rw [column,show Nat.ble b.W u=false by exact Bool.eq_false_iff.mpr (fun h' => he (Nat.ble_eq.mp h')),Bool.cond_false,
    hc (Nat.lt_of_not_ge he),Nat.testBit_xor]
  change ((b.cols >>> atCell u v).testBit i ^^ x.testBit (atCell u v)) = _
  rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight,Nat.add_comm i]

theorem Lane.keeps (h : Lane s f b i x y) {p : Point} {c : Bool}
    (hu : f.u p=(u:Int)) (hv : f.v p=(v:Int)) (hU : u<32) (hV : v<32)
    (hm : m.testBit i=true) (hc : s.board p=c) :
    (select b x m u v c).testBit i=true := by
  rw [select]
  cases he : hidden b u v
  · have ha := h.read hu hv hU hV hm he
    rw [hc] at ha
    cases c <;> simp [Nat.xor_eq,Nat.testBit_xor,hm,ha]
  exact hm

private theorem flipAt_bit {a b : Nat} (hv : v<32) (hb : b<32) :
    (flipAt x u v).testBit (atCell a b)=
      (x.testBit (atCell a b) ^^ decide (u=a ∧ v=b)) := by
  change (x ^^^ (1 <<< atCell u v)).testBit (atCell a b)=_
  rw [Nat.testBit_xor,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
  have he : atCell u v=atCell a b ↔ u=a ∧ v=b := by
    simp only [atCell,Nat.mul_eq,Nat.add_eq];omega
  simp [he]

private theorem update {p q : Point} {a b : Nat} (hf : f.perp)
    (hu : f.u p=(u:Int)) (hv : f.v p=(v:Int))
    (ha : f.u q=(a:Int)) (hb : f.v q=(b:Int)) :
    flip s.board p q=(s.board q ^^ decide (u=a ∧ v=b)) := by
  by_cases he : p=q
  · subst q
    have : u=a ∧ v=b := by omega
    simp [flip_same,this]
  have hn : ¬(u=a ∧ v=b) := by
    intro h; apply he; exact Chart.injective hf (by omega) (by omega)
  simp [flip_other s.board (Ne.symm he),hn]

theorem Lane.step (h : Lane s f b i x y) (hf : f.perp)
    (hu : f.u s.pos=(u:Int)) (hv : f.v s.pos=(v:Int))
    (hU : u<32) (hV : v<32) :
    Lane (LangtonsAnt.step s) f b i (flipAt x u v) (flipAt y v u) := by
  constructor
  · intro q a c ha hc hA hC
    obtain ⟨hh,hk⟩ := h.same q a c ha hc hA hC
    change (a<b.W → flip s.board s.pos q=_) ∧ (c<b.H → flip s.board s.pos q=_)
    rw [update hf hu hv ha hc]
    constructor
    · intro h'
      rw [hh h',Nat.testBit_xor,Nat.testBit_xor,flipAt_bit hV hC,Bool.xor_assoc]
    intro h'
    rw [hk h',Nat.testBit_xor,Nat.testBit_xor,flipAt_bit hU hA,Bool.xor_assoc,
      show decide (v=c ∧ u=a)=decide (u=a ∧ v=c) by simp [and_comm]]
  intro a c hA hC
  rw [flipAt_bit hV hC,flipAt_bit hU hA,h.pair a c hA hC,show decide (v=c ∧ u=a)=decide (u=a ∧ v=c) by simp [and_comm]]

theorem Lane.unchanged (h : Lane s f b i x y)
    (hu : (b.W:Int)≤f.u s.pos) (hv : (b.H:Int)≤f.v s.pos) :
    Lane (LangtonsAnt.step s) f b i x y := by
  refine ⟨?_,h.pair⟩
  intro q a c ha hc hA hC
  obtain ⟨hh,hk⟩ := h.same q a c ha hc hA hC
  change (a<b.W → flip s.board s.pos q=_) ∧ (c<b.H → flip s.board s.pos q=_)
  constructor
  · intro h'
    rw [flip_other _ (show q≠s.pos by intro he;subst q;omega)]
    exact hh h'
  intro h'
  rw [flip_other _ (show q≠s.pos by intro he;subst q;omega)]
  exact hk h'

theorem Lane.hidden_span (h : Lane s f b i x y) (n : Nat)
    (hh : ∀ a<n, (b.W:Int)≤f.u (run s a).pos ∧ (b.H:Int)≤f.v (run s a).pos) :
    Lane (run s n) f b i x y := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [run_succ]
    exact (ih (fun a ha => hh a (by omega))).unchanged
      (hh n (by omega)).1 (hh n (by omega)).2

end Paint
end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Chart.injective
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Lane.read
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Lane.keeps
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Lane.step
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Lane.hidden_span
