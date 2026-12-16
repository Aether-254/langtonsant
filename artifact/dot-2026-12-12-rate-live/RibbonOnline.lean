import RibbonDelayed

/-!
# Known-phase lower bound at every causal delay
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

open Paint Paint.Raw

namespace Survey

/-- A positive test with a specified frame and heading n moves after
the portal. A chronological observation requires 35≤n. -/
def Case (small : Bool) (t n : Nat) (f : Survey) (q : Direction) : Prop :=
  ∃ (s : State) (a b c d : Int), InkRectangle s a b c d ∧
    accepts small s a b c d t ∧ survey s a b c d (portal small t+n)=f ∧
    (run s (portal small t+n)).dir=q

theorem cases_at (small : Bool) (K L : Nat) :
    ∃ t≥K, ∃ f, ∀ n≤L, ∀ q, Case small t n f q := by
  obtain ⟨t,ht,R,w,hp,_,hw⟩ := delayed_headings K L
  let u := if small then t+1874 else t
  have he : portal small u=t+2291 := by cases small <;> simp [portal,u]
  refine ⟨u,by unfold u;split <;> omega,anchor R,?_⟩
  intro n hn q
  obtain ⟨s,a,b,c,d,hs,hr,hf,hd⟩ := (hw n hn q).extract
  have hh : Probe.bare (Probe.bits s a b c d t)=true := by
    unfold Probe.bits
    rw [hr];exact hp
  refine ⟨s,a,b,c,d,hs,?_,by rw [he];exact hf,by rw [he];exact hd⟩
  have hl := Probe.bare_iff.mp hh
  cases small
  · exact hh
  exact ⟨hl.1.broad,hl.2⟩

theorem inject_cost {m k : Nat} (g : Fin m → Fin k)
    (h : ∀ i j, g i=g j → i=j) : m≤k := by
  have hd : ((List.finRange m).map g).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact (List.nodup_finRange m).imp (fun ne he => ne (h _ _ he))
  have hs : (List.finRange m).map g ⊆ List.finRange k :=
    fun {_} _ => List.mem_finRange _
  have := hd.length_le_of_subset hs
  simpa using this

theorem surject_cost {m k : Nat} {α : Type} (g : Fin k → α) (f : Fin m → α)
    (h : ∀ i j, f i=f j → i=j) (he : ∀ i, ∃ j, g j=f i) : m≤k := by
  let z : Fin m → Fin k := fun i => Classical.choose (he i)
  have hz (i) : g (z i)=f i := Classical.choose_spec (he i)
  apply inject_cost z
  intro i j hi
  exact h _ _ ((hz _).symm.trans ((congrArg g hi).trans (hz _)))

theorem decode_inj (i j : Fin 4) (h : decode i.val=decode j.val) : i=j := by
  have he (n : Fin 4) : code (decode n.val)=n.val := by
    have hx : n.val=0 ∨ n.val=1 ∨ n.val=2 ∨ n.val=3 := by omega
    rcases hx with e|e|e|e <;> rw [e] <;> rfl
  exact Fin.ext ((he _).symm.trans ((congrArg code h).trans (he _)))

/-- A decoder of actual poses, given only the current frame, a free
phase and an additional k-valued tag. n is a fixed delay from portal. -/
def PoseCode (small : Bool) (K n k : Nat) : Prop :=
  ∃ g : Survey → Fin 104 → Fin k → Nat → Point × Direction,
    ∀ (s : State) (a b c d : Int) (t : Nat), K≤t →
      InkRectangle s a b c d → accepts small s a b c d t →
      let T := portal small t
      ∃ i, ∀ j, g (survey s a b c d (T+n)) (cycle T (T+n)) i j=
        ((run s (T+n+j)).pos,(run s (T+n+j)).dir)

theorem pose_count (proof : Plans) (small : Bool) (K n k : Nat) (hn : 35≤n) :
    PoseCode small K n k ↔ 4≤k := by
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨t,ht,f,hw⟩ := cases_at small K n
    let T := portal small t
    refine surject_cost (fun i => (g f (cycle T (T+n)) i 0).2)
      (fun i => decode i.val) decode_inj ?_
    intro i
    obtain ⟨s,a,b,c,d,hs,hh,hf,hd⟩ := hw _ (Nat.le_refl n) (decode i.val)
    obtain ⟨j,hj⟩ := hg s a b c d t ht hs hh
    have he := hj 0
    rw [hf,Nat.add_zero,hd] at he
    exact ⟨j,congrArg Prod.snd he⟩
  intro hk
  let shrink : Fin k → Fin 4 := fun i => ⟨i.val%4,Nat.mod_lt _ (by decide)⟩
  have he (i : Fin 4) : shrink (i.castLE hk)=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  refine ⟨fun f r i j => (f.online r (shrink i)).forecast (r.val+j),?_⟩
  intro s a b c d t _ hs hh
  let T := portal small t
  let tag := cache s a b c d (T+n)
  refine ⟨tag.castLE hk,?_⟩
  intro j
  dsimp only
  rw [he]
  exact (present proof hs hh (Nat.add_le_add_left hn T) j).1

end Survey

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Survey.cases_at
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Survey.inject_cost
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Survey.surject_cost
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Survey.decode_inj
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Survey.pose_count
