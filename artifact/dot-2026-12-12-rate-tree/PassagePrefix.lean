import PassageTwins

/-!
# Descendants of an observed entry stack

Stacks are newest-first. A historical prefix is therefore a list
suffix; its normalization is taken before exposing the later pushes.
All claims are finite and allow unrelated western histories.
-/
namespace LangtonsAnt.FinitePassage.Catalogue
open EastExcursionReplay

/-- At time N the cut has the specified normalized historical prefix,
then exactly h additional entries (not shifts at h extra ticks). -/
def Desc (s : State) (N : Nat) (w : List Int) (h : Nat) (X : Int) : Prop :=
  ∃ p q : List Int, stack X s N=p++q ∧ p.length=h ∧ normalized q=w

def child (w : List Int) (z : Int) : List Int :=
  0 :: w.map (fun y => y+2*z)

theorem Desc.now {s : State} {N : Nat} {w : List Int} {X : Int}
    (h : Desc s N w 0 X) : shape s X N=w := by
  obtain ⟨p,q,hp,hl,hq⟩ := h
  obtain rfl := List.length_eq_zero_iff.mp hl
  simp [shape,hp,hq]

private theorem last_push {s : State} {N : Nat} {a X : Int} {q : List Int}
    (h : stack X s N=a::q) :
    ∃ e<N, Crossing X s e ∧ height s e=a ∧ stack X s e=q ∧
      ∀ t, e<t → t≤N → stack X s t=a::q := by
  induction N with
  | zero => simp [stack] at h
  | succ n ih =>
    have hh := h
    rw [stack] at h
    split at h
    · next hc =>
      obtain ⟨ha,hq⟩ := List.cons.inj h
      exact ⟨n,by omega,⟨Int.not_le.mpr hc.1,hc.2⟩,ha,hq,
        fun t ht ht' => by rw [show t=n+1 by omega];exact hh⟩
    · obtain ⟨e,he,hc,ha,hq,hf⟩ := ih h
      refine ⟨e,by omega,hc,ha,hq,?_⟩
      intro t ht ht'
      by_cases heq : t=n+1
      · rw [heq];exact hh
      exact hf t ht (by omega)

private theorem expose {s : State} {N : Nat} {X : Int} {p q : List Int}
    (h : stack X s N=p++q) : ∃ n≤N, stack X s n=q := by
  induction p generalizing N with
  | nil => exact ⟨N,Nat.le_refl _,h⟩
  | cons a p ih =>
    rw [List.cons_append] at h
    obtain ⟨e,he,_,_,hq,_⟩ := last_push h
    obtain ⟨n,hn,hs⟩ := ih hq
    exact ⟨n,by omega,hs⟩

private theorem peel {p : List Int} (h : p≠[]) : ∃ q a, p=q++[a] := by
  induction p with
  | nil => contradiction
  | cons x p ih =>
    by_cases he : p=[]
    · exact ⟨[],x,by rw [he];rfl⟩
    obtain ⟨q,a,hq⟩ := ih he
    exact ⟨x::q,a,by rw [hq];rfl⟩

/-- The first extra push charges the full interval spent at w.
Even if the cut subsequently grew many more times, this one interval
still occurred and contributes to the same prefix-slot budget. -/
theorem Desc.next {s : State} {N h : Nat} {w : List Int} {X : Int}
    (hd : Desc s N w (h+1) X) (hw : w≠[]) :
    4≤fee s X [w] N ∧ ∃ z : Int, Desc s N (child w z) h X ∧
      -(fee s X [w] N:Int)≤4*z ∧ 4*z≤(fee s X [w] N:Int) := by
  obtain ⟨p,q,hp,hl,hq⟩ := hd
  have hne : p≠[] := List.length_pos_iff.mp (by omega)
  obtain ⟨p',a,rfl⟩ := peel hne
  rw [List.append_assoc,List.singleton_append] at hp
  rw [List.length_append] at hl
  have hlen : p'.length=h := by simp at hl;exact hl
  cases q with
  | nil => exact (hw hq.symm).elim
  | cons b q =>
    obtain ⟨n,hn,hs⟩ := expose hp
    obtain ⟨f,hf,hcf,hfa,hq',_⟩ := last_push hs
    obtain ⟨e,he,hce,heb,_,hh⟩ := last_push hq'
    obtain ⟨hc,z,hz,hd,hu⟩ := crossing_delay_bound hce hcf he
    have ht : f-e≤fee s X [w] N := by
      rw [show f-e=f+1-(e+1) by omega]
      apply Nat.le_trans _ (fee_mono s X [w] (show f+1≤N by omega))
      refine fee_segment (by omega) ?_
      intro t h1 h2
      simp [shape,hh t (by omega) (by omega),hq]
    refine ⟨by omega,z,⟨p',a::b::q,hp,hlen,?_⟩,by omega⟩
    rw [normalized_cons,hq,show b-a=2*z by omega]
    rfl

theorem top_desc {s : State} {N h : Nat} {X : Int}
    (hx : (stack X s N).length=h+1) : Desc s N [0] h X := by
  have he : stack X s N≠[] := List.length_pos_iff.mp (by omega)
  obtain ⟨p,a,hp⟩ := peel he
  rw [hp] at hx
  simp at hx
  exact ⟨p,[a],hp,hx,by simp [normalized]⟩

end LangtonsAnt.FinitePassage.Catalogue

#print axioms LangtonsAnt.FinitePassage.Catalogue.Desc.now
#print axioms LangtonsAnt.FinitePassage.Catalogue.Desc.next
#print axioms LangtonsAnt.FinitePassage.Catalogue.top_desc
