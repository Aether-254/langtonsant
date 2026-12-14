import FourteenGraph

namespace LangtonsAnt.Fourteen.Table
open Corner
set_option maxHeartbeats 0

def Graph.edge (G : Graph) (a l r q z h d i j refs : Nat) : Bool :=
  d<q && G.low.choose false l d z h i && G.high.choose true r d z h j &&
    G.responses (z >>> (15*d)) (q-d)
      (destination (G.low.move i)) (destination (G.high.move j)) (allowed a h d) refs

def Graph.check (G : Graph) (k : Nat) : Bool :=
  let t := G.header k
  let x := G.detail k
  let i := patternId x
  let pat := G.pattern i
  i<G.count && 1≤pat.kind && pat.kind≤13 &&
    pat.fits (visible t) (entrance (label t)) (price t) &&
    G.edge (label t) (lowId t) (highId t) (price t) (visible t ^^^ pat.flips)
      pat.kind (dropCount x) (lowMove x) (highMove x) (stream x)

def Graph.initial (G : Graph) (q : Nat) : Bool :=
  0<q && 0<G.low.np && 0<G.high.np &&
    (bits G.low.sets (G.low.panel 0) 0).testBit 0 &&
    (bits G.high.sets (G.high.panel 0) 0).testBit 0 &&
    G.responses 0 q 0 0 regular G.first

variable {G : Graph} {a l r q z h d i j refs x y : Nat}

theorem Checked.target {high : Bool} {A : Book} {s : Nat} (C : Checked high A)
    (hc : A.choose high s d z h i=true) : destination (A.move i) < A.np := by
  simp only [Book.choose,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hm := C.moves i (by omega) hc.1.1.1.1.2
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp hm).1

theorem Prepared.edge (P : Prepared G)
    (hc : G.edge a l r q z h d i j refs=true)
    (hl : (G.low.sets l).testBit x=true) (hr : (G.high.sets r).testBit y=true) :
    Continue G.good a x y q z h := by
  simp only [Graph.edge,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hd,hL⟩,hR⟩,hh⟩ := hc
  refine ⟨d,hd,_,_,P.low.choose_sound hL hl,P.high.choose_sound hR hr,?_⟩
  intro f u v f1 f14 hp hu hv
  exact P.responses (by omega) (P.low.target hL) (P.high.target hR)
    hh (allowed_bit f1 f14 hp) hu hv

private theorem terminal_route (G : Graph) {b : Nat} (hq : 0<q) (ht : finished b a q) :
    Route G.good b a x y q := by
  obtain ⟨fuel,hf⟩ := ht
  refine ⟨q,fuel,hq,Nat.le_refl _,?_,?_⟩
  · rcases hf with e|e <;> rw [e] <;> nofun
  · intro b' h' he
    rcases hf with e|e <;> rw [e] at he <;> contradiction

theorem Prepared.route (P : Prepared G) (all : Range G.check 0 G.n)
    {b : Nat} (ha : G.good b a x y q) : Route G.good b a x y q := by
  rcases ha with ⟨hq,done⟩|⟨k,hk,rfl,rfl,hq,hl,hr⟩
  · exact terminal_route G hq done
  have hc := all k (by omega) hk
  simp only [Graph.check,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hi,h1⟩,h13⟩,fits⟩,edge⟩ := hc
  have hc' := P.edge edge hl hr
  have hp : 0<price (G.header k) := by
    simp only [Graph.edge,Bool.and_eq_true,decide_eq_true_eq] at edge
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) edge.1.1.1
  obtain ⟨fuel,hf⟩ := Pattern.west (P.patterns _ (by omega) hi) fits ⟨h1,h13⟩
  refine ⟨price (G.header k),fuel,hp,hq,?_,?_⟩
  · rcases hf with e|e <;> rw [e] <;> nofun
  · intro b' h' he _ _
    rcases hf with e|e
    · rw [e] at he;contradiction
    · rw [e] at he
      obtain ⟨rfl,rfl⟩ := Outcome.west.inj he
      exact hc'

theorem Prepared.control (P : Prepared G) (all : Range G.check 0 G.n)
    (init : G.initial q=true) : Control q := by
  simp only [Graph.initial,Bool.and_eq_true,decide_eq_true_eq] at init
  obtain ⟨⟨⟨⟨⟨hq,hL⟩,hR⟩,h0⟩,h1⟩,hresp⟩ := init
  refine ⟨G.good,fun _ _ _ _ _ h _ _ => P.route all h,_,_,
    P.low.first hL h0,P.high.first hR h1,?_⟩
  intro f u v f1 f14 he hu hv
  exact P.responses hq hL hR hresp (regular_bit f1 f14 he) hu hv

#print axioms Prepared.control

end LangtonsAnt.Fourteen.Table
