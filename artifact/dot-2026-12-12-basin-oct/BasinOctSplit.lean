import BasinBlock

/-!
# The geometry of a seven-height cut

One connected component spans at least four heights and no component
is a singleton. Thus the only disconnected options have sizes 5+2
or 4+3. No separation bound on the two islands is assumed.
-/
namespace LangtonsAnt.Basin.Oct

def Divide (s : State) (N : Nat) (X Y Z : Int) (a b : Nat) :=
  ∀ y, Hit s N X y → Y≤y ∧ y<Y+a ∨ Z≤y ∧ y<Z+b

def Split (s : State) (N : Nat) (X : Int) :=
  (∃ L, Band s N X L 6) ∨
  (∃ Y Z, (Y+5<Z ∨ Z+2<Y) ∧ Divide s N X Y Z 5 2) ∨
   ∃ Y Z, (Y+4<Z ∨ Z+3<Y) ∧ Divide s N X Y Z 4 3

variable {s : State} {N : Nat} {X Y : Int}

theorem extra (hm : Many s N X 7) (ys : List Int) (hl : ys.length=6) :
    ∃ y, Hit s N X y ∧ y∉ys := by
  apply Classical.byContradiction
  intro h
  obtain ⟨zs,hn,hz,ha⟩ := hm
  have hsub : zs⊆ys := by
    intro z hm
    exact Classical.byContradiction fun he => h ⟨z,ha z hm,he⟩
  have := hn.length_le_of_subset hsub
  omega

theorem exhaust (hm : ¬Many s N X 8) (ys : List Int) (hn : ys.Nodup)
    (hl : ys.length=7) (ha : ∀ y∈ys, Hit s N X y) :
    ∀ y, Hit s N X y → y∈ys := by
  intro y hy
  by_cases h : y∈ys
  · exact h
  · refine False.elim (hm ⟨y::ys,List.nodup_cons.mpr ⟨h,hn⟩,by simp [hl],?_⟩)
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact hy
    · exact ha _ hz

theorem contiguous (hs : s.pos.1<X) (he : X+9≤(run s N).pos.1)
    (hl : Many s N X 7) (hu : ¬Many s N X 8)
    (h0 : Hit s N X Y) (h1 : Hit s N X (Y+1)) (h2 : Hit s N X (Y+2))
    (h3 : Hit s N X (Y+3)) (h4 : Hit s N X (Y+4)) (h5 : Hit s N X (Y+5)) :
    ∃ L, Band s N X L 6 := by
  obtain ⟨u,hu',hout⟩ := extra hl [Y,Y+1,Y+2,Y+3,Y+4,Y+5] rfl
  simp at hout
  have hf := exhaust hu [u,Y,Y+1,Y+2,Y+3,Y+4,Y+5] (by simp;omega) rfl (by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have hwin : Y-1≤u ∧ u≤Y+6 := by
    rcases partner hs he hu' with h|h <;> have := hf _ h <;> simp at this <;> omega
  refine ⟨min u Y,?_⟩
  intro z hz
  have := hf z hz
  simp at this; omega

theorem extend (hs : s.pos.1<X) (hc : Clear s X) (he : X+9≤(run s N).pos.1)
    (hl : Many s N X 7) (hu : ¬Many s N X 8) (h0 : Hit s N X Y)
    (h1 : Hit s N X (Y+1)) (h2 : Hit s N X (Y+2)) (h3 : Hit s N X (Y+3))
    (h4 : Hit s N X (Y+4)) : Split s N X := by
  by_cases hf : Hit s N X (Y-1)
  · left
    apply contiguous hs he hl hu hf
    · rwa [show Y-1+1=Y by omega]
    · rwa [show Y-1+2=Y+1 by omega]
    · rwa [show Y-1+3=Y+2 by omega]
    · rwa [show Y-1+4=Y+3 by omega]
    · rwa [show Y-1+5=Y+4 by omega]
  by_cases hg : Hit s N X (Y+5)
  · exact Or.inl (contiguous hs he hl hu h0 h1 h2 h3 h4 hg)
  obtain ⟨u,hu',ho⟩ := outside hs hc he Y
  have hfar (t : Int) (ht : Hit s N X t) : t≠Y-1 ∧ t≠Y+5 :=
    ⟨fun e => hf (e ▸ ht),fun e => hg (e ▸ ht)⟩
  obtain ⟨v,hv,hv',hp⟩ : ∃ v, Hit s N X v ∧ Hit s N X (v+1) ∧ (v≤Y-3 ∨ Y+6≤v) := by
    have := hfar u hu'
    rcases partner hs he hu' with h|h
    · have h' := hfar _ h
      exact ⟨u-1,h,by rwa [show u-1+1=u by omega],by omega⟩
    · have h' := hfar _ h
      exact ⟨u,hu',h,by omega⟩
  have hh := exhaust hu [v,v+1,Y,Y+1,Y+2,Y+3,Y+4] (by simp;omega) rfl (by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  right;left
  refine ⟨Y,v,by omega,?_⟩
  intro z hz
  have := hh z hz
  simp at this;omega

theorem split (hs : s.pos.1<X) (hc : Clear s X) (he : X+9≤(run s N).pos.1)
    (hl : Many s N X 7) (hu : ¬Many s N X 8) : Split s N X := by
  obtain ⟨Y,h0,h1,h2,h3⟩ : ∃ y, Hit s N X y ∧ Hit s N X (y+1) ∧
      Hit s N X (y+2) ∧ Hit s N X (y+3) := by
    obtain ⟨z,h0,h1,h2,h3⟩ := four hs hc he
    refine ⟨z-1,h0,?_,?_,?_⟩
    · rwa [show z-1+1=z by omega]
    · rwa [show z-1+2=z+1 by omega]
    · rwa [show z-1+3=z+2 by omega]
  by_cases hf : Hit s N X (Y-1)
  · apply extend hs hc he hl hu hf
    · rwa [show Y-1+1=Y by omega]
    · rwa [show Y-1+2=Y+1 by omega]
    · rwa [show Y-1+3=Y+2 by omega]
    · rwa [show Y-1+4=Y+3 by omega]
  by_cases hg : Hit s N X (Y+4)
  · exact extend hs hc he hl hu h0 h1 h2 h3 hg
  obtain ⟨u,hu',ho⟩ := outside hs hc he Y
  have hfar (t : Int) (ht : Hit s N X t) : t≠Y-1 ∧ t≠Y+4 :=
    ⟨fun e => hf (e ▸ ht),fun e => hg (e ▸ ht)⟩
  obtain ⟨v,hv,hv',hp⟩ : ∃ v, Hit s N X v ∧ Hit s N X (v+1) ∧ (v≤Y-3 ∨ Y+5≤v) := by
    have := hfar u hu'
    rcases partner hs he hu' with h|h
    · have h' := hfar _ h
      exact ⟨u-1,h,by rwa [show u-1+1=u by omega],by omega⟩
    · have h' := hfar _ h
      exact ⟨u,hu',h,by omega⟩
  obtain ⟨w,hw,hout⟩ := extra hl [v,v+1,Y,Y+1,Y+2,Y+3] rfl
  simp at hout
  have hh := exhaust hu [w,v,v+1,Y,Y+1,Y+2,Y+3] (by simp;omega) rfl (by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have hn := hfar w hw
  have hwv : w=v-1 ∨ w=v+2 := by
    rcases partner hs he hw with h|h <;> have := hh _ h <;> simp at this <;> omega
  right;right
  refine ⟨Y,min v w,by omega,?_⟩
  intro z hz
  have := hh z hz
  simp at this;omega

end LangtonsAnt.Basin.Oct
