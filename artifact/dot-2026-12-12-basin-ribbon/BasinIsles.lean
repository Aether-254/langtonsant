import BasinBoxes

/-!
# Geometry of a cut with no seventh height

Every query has a neighbouring query height. Starting with a
four-point block, if a fifth extends it then six points have to
form a single interval. Otherwise the two remaining points form
a disjoint pair, separated from the block by a nonempty gap.
-/
namespace LangtonsAnt.Basin

def Many (s : State) (N : Nat) (X : Int) (k : Nat) :=
  ∃ ys : List Int, ys.Nodup ∧ ys.length=k ∧ ∀ y∈ys, Hit s N X y

def Band (s : State) (N : Nat) (X Y : Int) (w : Nat) :=
  ∀ y, Hit s N X y → Y≤y ∧ y≤Y+w

def Apart (r : Int) := r≤-3 ∨ 5≤r

def Islands (s : State) (N : Nat) (X Y r : Int) :=
  ∀ y, Hit s N X y → Y≤y ∧ y≤Y+3 ∨ y=Y+r ∨ y=Y+(r+1)

variable {s : State} {N k : Nat} {X Y : Int}

theorem exhaust (hm : ¬Many s N X 7) (ys : List Int) (hn : ys.Nodup)
    (hl : ys.length=6) (ha : ∀ y∈ys, Hit s N X y) :
    ∀ y, Hit s N X y → y∈ys := by
  intro y hy
  by_cases h : y∈ys
  · exact h
  · refine False.elim (hm ⟨y::ys,List.nodup_cons.mpr ⟨h,hn⟩,by simp [hl],?_⟩)
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact hy
    · exact ha _ hz

theorem five_block (hs : s.pos.1<X) (hc : Clear s X) (he : X+9≤(run s N).pos.1)
    (hm : ¬Many s N X 7) (h0 : Hit s N X Y) (h1 : Hit s N X (Y+1))
    (h2 : Hit s N X (Y+2)) (h3 : Hit s N X (Y+3)) (h4 : Hit s N X (Y+4)) :
    ∃ L, Band s N X L 5 := by
  obtain ⟨u,hu,hout⟩ := outside hs hc he Y
  have hf := exhaust hm [u,Y,Y+1,Y+2,Y+3,Y+4] (by simp;omega) rfl (by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have hl : Y-1≤u ∧ u≤Y+5 := by
    rcases partner hs he hu with h|h <;> have := hf _ h <;> simp at this <;> omega
  refine ⟨min u Y,?_⟩
  intro z hz
  have := hf z hz
  simp at this; omega

theorem islands_or_band (hs : s.pos.1<X) (hc : Clear s X) (he : X+9≤(run s N).pos.1)
    (hm : ¬Many s N X 7) :
    (∃ L, Band s N X L 5) ∨ ∃ L r, Apart r ∧ Islands s N X L r := by
  obtain ⟨Y,h0,h1,h2,h3⟩ : ∃ y, Hit s N X y ∧ Hit s N X (y+1) ∧
      Hit s N X (y+2) ∧ Hit s N X (y+3) := by
    obtain ⟨z,h0,h1,h2,h3⟩ := four hs hc he
    refine ⟨z-1,h0,?_,?_,?_⟩
    · rwa [show z-1+1=z by omega]
    · rwa [show z-1+2=z+1 by omega]
    · rwa [show z-1+3=z+2 by omega]
  by_cases hl : Hit s N X (Y-1)
  · left
    apply five_block hs hc he hm hl
    · rwa [show Y-1+1=Y by omega]
    · rwa [show Y-1+2=Y+1 by omega]
    · rwa [show Y-1+3=Y+2 by omega]
    · rwa [show Y-1+4=Y+3 by omega]
  by_cases hr : Hit s N X (Y+4)
  · exact .inl (five_block hs hc he hm h0 h1 h2 h3 hr)
  obtain ⟨u,hu,ho⟩ := outside hs hc he Y
  have hfar (t : Int) (ht : Hit s N X t) : t≠Y-1 ∧ t≠Y+4 :=
    ⟨fun e => hl (e ▸ ht),fun e => hr (e ▸ ht)⟩
  obtain ⟨v,hv,hv',hp⟩ : ∃ v, Hit s N X v ∧ Hit s N X (v+1) ∧ (v≤Y-3 ∨ Y+5≤v) := by
    have := hfar u hu
    rcases partner hs he hu with h|h
    · have h' := hfar _ h
      exact ⟨u-1,h,by rwa [show u-1+1=u by omega],by omega⟩
    · have h' := hfar _ h
      exact ⟨u,hu,h,by omega⟩
  have hf := exhaust hm [v,v+1,Y,Y+1,Y+2,Y+3] (by simp;omega) rfl (by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  right
  refine ⟨Y,v-Y,by unfold Apart;omega,?_⟩
  intro z hz
  have := hf z hz
  simp at this;omega

end LangtonsAnt.Basin
