import RailLight

/-!
# Turning an unlabelled wing through a right angle

If neither row of a wing is on the perpendicular anchor list, each
needs another discrepancy. Both rows lie strictly on the same side.
At budget seven, the opposite side therefore has room for at most
three discrepancies. An occupied quadrant there supplies a mark with
an anchored old-axis coordinate. This yields a tip or a wing whose
height *is* captured by that anchor list.
-/
namespace LangtonsAnt.Hamming.Rails

def row (b : Bool) (y : Int) := if b then -y else y
def twist (b : Bool) (q : Point) : Point := (row b q.2,row (!b) q.1)

theorem row_row (b : Bool) (y : Int) : row b (row b y)=y := by
  cases b <;> simp [row]

theorem untwist (b : Bool) (q : Point) : twist (!b) (twist b q)=q := by
  simp only [twist,Bool.not_not,row_row]

def labels (b : Bool) (G : List Int) := G.map (row b) ++ G.map (fun t => row b t-1)

theorem label_mem (b : Bool) {G : List Int} {y : Int} (h : row b y∈G ∨ row b (y+1)∈G) :
    y∈labels b G := by
  apply List.mem_append.mpr
  rcases h with h|h
  · exact Or.inl (List.mem_map.mpr ⟨_,h,row_row _ _⟩)
  · exact Or.inr (List.mem_map.mpr ⟨_,h,by rw [row_row];omega⟩)

def Paid (b : Bool) (p : Point) (F G : List Int) (c : Board) (u : State) :=
  (∃ e q, Tip e c u q) ∨ (∃ e x y, y∈labels b G ∧ Wing e p F c u x y)

variable {p : Point} {b e : Bool} {F G X Y : List Int}
  {u v : State} {c d : Board} {k : Nat} {x y : Int}

private theorem quarter (h : Crowded p c u) (e f : Bool) :
    ∃ t, u.board t≠c t ∧ signed e t.1≤signed e p.1 ∧ signed f t.2≤signed f p.2 := by
  have aux (r : Direction) : ∃ t, u.board t≠c t ∧ Quadrant r p t := by
    obtain ⟨t,ht,hd⟩ := h r
    exact ⟨t,hd,ht⟩
  cases e <;> cases f
  · simpa [signed,Quadrant,rotatePoint] using aux .north
  · simpa [signed,Quadrant,rotatePoint,and_comm] using aux .west
  · simpa [signed,Quadrant,rotatePoint,and_comm] using aux .east
  · simpa [signed,Quadrant,rotatePoint] using aux .south

private theorem turn_quarter (h : Crowded (twist b p) d v) (e f : Bool) :
    ∃ t, v.board t≠d t ∧ signed f t.1≤signed f (twist b p).1 ∧
      signed e (twist (!b) t).1≤signed e p.1 := by
  obtain ⟨t,hd,hx,hy⟩ := quarter h f (if b then e else !e)
  refine ⟨t,hd,hx,?_⟩
  cases b <;> cases e <;> simp [signed,twist,row] at hy ⊢ <;> exact hy

private theorem transfer {t z : Point} (h : Paired d G v) (hv : Ball d k v) (hk : k≤7)
    (ht : v.board t≠d t) (hz : v.board z≠d z) (ht' : t.1∉G) (hz' : z.1∉G)
    (hn : t.1≠z.1) (he : signed e p.1 < signed e t.1) (hf : signed e p.1 < signed e z.1) :
    Light e p d v := by
  obtain ⟨a,ha,hat,ha'⟩ := h t ht ht'
  obtain ⟨w,hw,hwz,hw'⟩ := h z hz hz'
  have h₁ : a≠w := fun h => hn (hat.symm.trans ((congrArg Prod.fst h).trans hwz))
  have h₂ : a≠z := fun h => hn (hat.symm.trans (congrArg Prod.fst h))
  have h₃ : t≠w := fun h => hn ((congrArg Prod.fst h).trans hwz)
  have h₄ : t≠z := fun h => hn (congrArg Prod.fst h)
  have hd : [a,t,w,z].Nodup := by simp [ha,hw,h₁,h₂,h₃,h₄]
  apply opposite hv hk hd (Nat.le_refl 4)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact ⟨ha',by rwa [hat]⟩
  · exact ⟨ht,he⟩
  · exact ⟨hw',by rwa [hwz]⟩
  · exact ⟨hz,hf⟩

theorem digit {t : Point} (hw : Wing e p F c u t.1 y) (ht : u.board t≠c t) :
    t.2=y ∨ t.2=y+1 := by
  rcases hw.2.2.1.2.2.2 t ht with ⟨_,he⟩|hg
  · exact he
  · unfold Gap at hg
    omega

theorem bend (hw : Wing e p F c u x y) (hg : Screen (twist b p) G Y d v)
    (hv : Ball d k v) (hk : k≤7) (hc : Crowded (twist b p) d v)
    (he : ∀ q, u.board q≠c q ↔ v.board (twist b q)≠d (twist b q))
    (ho : ∀ q, u.board q≠c q → q.1∈F → (twist b q).1∉Y)
    (hh : p.1∈F) :
    Paid b p F G c u ∨ Paid (!b) (twist b p) G F d v := by
  by_cases h : row b y∈G ∨ row b (y+1)∈G
  · exact Or.inl (Or.inr ⟨e,x,y,label_mem _ h,hw⟩)
  right
  have hy : row b y∉G := fun h₁ => h (Or.inl h₁)
  have hz : row b (y+1)∉G := fun h₁ => h (Or.inr h₁)
  have h₁ : row b y≠(twist b p).1 := fun h => hy (h.symm ▸ hg.head)
  have h₂ : row b (y+1)≠(twist b p).1 := fun h => hz (h.symm ▸ hg.head)
  have hn : row b y≠row b (y+1) := by cases b <;> simp [row] <;> omega
  have hf : ∃ f, signed f (twist b p).1 < signed f (row b y) ∧
      signed f (twist b p).1 < signed f (row b (y+1)) := by
    by_cases h₃ : (twist b p).1 < row b y
    · exact ⟨true,h₃,by cases b <;> simp [signed,row,twist] at h₂ h₃ ⊢ <;> omega⟩
    · exact ⟨false,by change -(twist b p).1 < -row b y;omega,
        by cases b <;> simp [signed,row,twist] at h₁ h₂ h₃ ⊢ <;> omega⟩
  obtain ⟨f,h₃,h₄⟩ := hf
  have hL := transfer (p:=twist b p) (e:=f) hg.paired hv hk
    ((he _).mp (Wing.marked hw (Or.inl rfl))) ((he _).mp (Wing.marked hw (Or.inr rfl)))
    hy hz hn h₃ h₄
  obtain ⟨t,ht,hs,ht'⟩ := turn_quarter hc e f
  let q := twist (!b) t
  have hq : twist b q=t := by simp [q,twist,row_row]
  have hd := (he q).mpr (by rwa [hq])
  have hX : q.1≠x := by
    intro hx
    have hy' := digit (t:=q) (p:=p) (e:=e) (F:=F) (y:=y) (by rw [hx];exact hw) hd
    have he' : t.1=row b q.2 := (congrArg Prod.fst hq).symm
    rw [he'] at hs
    rcases hy' with hy'|hy' <;> rw [hy'] at hs <;> omega
  have ha : q.1∈F := by
    by_cases ha : q.1=p.1
    · rwa [ha]
    apply hw.2.2.2 q hd _ hX
    change signed e q.1≤signed e p.1 at ht'
    cases e <;> simp [signed] at ht' ⊢ <;> omega
  have hY : t.1∉Y := by rw [← hq];exact ho q hd ha
  have hc' : t.1≠(twist b p).1 := fun h' => hY (h'.symm ▸ hg.base hg.head)
  have hh' : signed f t.1 < signed f (twist b p).1 := by
    cases f <;> simp [signed] at hs ⊢ <;> omega
  rcases hg.reduce hL ht hh' hY with ⟨z,hz⟩|⟨w,hw⟩
  · exact Or.inl ⟨f,z,hz⟩
  · refine Or.inr ⟨f,t.1,w,label_mem _ ?_,hw⟩
    change row (!b) t.2∈F at ha
    rcases digit hw ht with h'|h' <;> rw [h'] at ha
    · exact Or.inl ha
    · exact Or.inr ha

theorem classify (hu : Ball c k u) (hv : Ball d k v) (hk : k≤7)
    (hw : Wide p c X u) (hs : Screen p F X c u) (hg : Screen (twist b p) G Y d v)
    (hc : Crowded (twist b p) d v)
    (he : ∀ q, u.board q≠c q ↔ v.board (twist b q)≠d (twist b q))
    (ho : ∀ q, u.board q≠c q → q.1∈F → (twist b q).1∉Y) :
    Paid b p F G c u ∨ Paid (!b) (twist b p) G F d v := by
  obtain ⟨⟨t,ht,ht',hl⟩,⟨z,hz,hz',hr⟩⟩ := hw
  rcases light_side p hu hk with h|h
  · rcases hs.reduce h ht hl ht' with ⟨q,hq⟩|⟨y,hy⟩
    · exact Or.inl (Or.inl ⟨true,q,hq⟩)
    · exact bend hy hg hv hk hc he ho hs.head
  · rcases hs.reduce h hz (by change -z.1 < -p.1;omega) hz' with ⟨q,hq⟩|⟨y,hy⟩
    · exact Or.inl (Or.inl ⟨false,q,hq⟩)
    · exact bend hy hg hv hk hc he ho hs.head

end LangtonsAnt.Hamming.Rails
