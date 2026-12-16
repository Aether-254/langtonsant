import SnowTwinFamily

/-!
# Preserving the opening of an outward spiral

Record the first pair of each new staircase, as well as the
positions and colors in the old trace. Once a complete initial
square hook is present, it survives all later extensions.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Spiral.Twin.Hook

structure Held (s t : Trace) (d l : Bool) (x y : Int) (m : Nat) : Prop where
  arc : Arc s t d l x y m
  keep : Preserves s t s.n
  opening : 0<m → bit t s.n=false ∧ bit t (s.n+1)=l

variable {s t : Trace} {d l : Bool} {x y : Int} {k m : Nat}

theorem Held.more (g : Held s t d l x y m)
    (hole : ∀ z, s.hit z → ¬Strip d l x y (m+1) z) :
    ∃ w, Held s w d l x y (m+1) := by
  have h := g.arc
  have h₀ := h.pose.a
  have h₁ := h.pose.b
  have hr : Strip d l x y (m+1) t.head.pos := by unfold Strip;omega
  have hf : ¬t.hit t.head.pos := by
    intro he
    rcases h.band _ he with ha|ha
    · exact hole _ ha hr
    · unfold Strip at ha
      omega
  obtain ⟨r,rt,rb,rd,rp,rk,ra,rh⟩ := record hf (color l m)
  rw [h.pose.dir,turn_first] at rd rp
  have r₀ : along d l r.head.pos=x+2*(m:Int)+1 := by
    rw [rp,(horiz d l _).1,h₀]
  have r₁ : side d l r.head.pos=y+1 := by
    rw [rp,(horiz d l _).2,h₁]
  have hs : Strip d l x y (m+1) r.head.pos := by unfold Strip;omega
  have hg : ¬r.hit r.head.pos := by
    intro he
    rcases rh _ he with ha|ha
    · rcases h.band _ ha with hb|hb
      · exact hole _ hb hs
      · unfold Strip at hb
        omega
    · rw [ha] at r₁
      omega
  obtain ⟨w,wt,wb,wd,wp,wk,wa,wh⟩ := record hg l
  rw [rd,turn_last] at wd wp
  have hn := h.time
  have kp := rk.trans wk (by omega)
  have hp : Preserves s w s.n := g.keep.trans kp (by omega)
  have hg : 0<m+1 → bit w s.n=false ∧ bit w (s.n+1)=l := by
    intro _
    by_cases hm : m=0
    · have he : t.n=s.n := by omega
      have hb := (wk.copy (by omega : t.n<r.n) ra).2
      rw [hm] at hb
      rw [←he,←rt]
      exact ⟨hb,wa.2⟩
    obtain ⟨hc,hb⟩ := g.opening (by omega)
    exact ⟨(kp _ (by omega : s.n<t.n)).2.trans hc,
      (kp _ (by omega : s.n+1<t.n)).2.trans hb⟩
  refine ⟨w,⟨⟨?_,?_,?_⟩,?_,?_,?_⟩,hp,hg⟩
  · rw [wp,(vert d l _).1,r₀]
    omega
  · rw [wp,(vert d l _).2,r₁]
    omega
  · exact wd
  · rw [wt,rt,h.time]
    omega
  · rw [wb,rb,h.paint,bill_next]
    omega
  · intro z hz
    rcases wh z hz with a|rfl
    · rcases rh z a with b|rfl
      · rcases h.band z b with c|c
        · exact .inl c
        · right
          unfold Strip at c ⊢
          omega
      · exact .inr hr
    · exact .inr hs

theorem path (h : At s d l x y (north d))
    (hole : ∀ z, s.hit z → ¬Strip d l x y m z) : ∃ t, Held s t d l x y m := by
  induction m with
  | zero =>
    refine ⟨s,⟨?_,rfl,?_,fun _ hz => .inl hz⟩,fun _ _ => ⟨rfl,rfl⟩,fun h => (Nat.lt_irrefl _ h).elim⟩
    · simpa [lead] using h
    · simp [bill]
  | succ m ih =>
    have hg (z : Point) (hz : s.hit z) : ¬Strip d l x y m z := by
      intro he
      apply hole z hz
      unfold Strip at he ⊢
      omega
    obtain ⟨t,ht⟩ := ih hg
    exact ht.more hole


theorem first_side (h : Ready s d x y k) (m : Nat) :
    ∃ t, Held s t d true x y m := by
  apply path h.pose
  intro z hz ho
  have hb := h.box z hz
  unfold Box at hb
  simp only [Strip,along,side,ite_true] at ho
  omega

theorem last_side (h : Ready s d x y k) (ht : Arc s t d true x y k) :
    ∃ w, Held t w d false y (x+2*(k:Int)) (k+1) := by
  have hp : At t d false y (x+2*(k:Int)) (north d) := by
    refine ⟨ht.pose.b,ht.pose.a,?_⟩
    simpa [lead,forward] using ht.pose.dir
  apply path hp
  intro z hz ho
  have hz' : x+2*(k:Int)≤u d z := ho.2.2.1
  rcases ht.band _ hz with hb|hb
  · have := (h.box _ hb).2.1
    omega
  · have he : u d z<x+2*(k:Int) := hb.2.1
    omega

#print axioms path
#print axioms first_side
#print axioms last_side
end LangtonsAnt.Oblique.Clock.Snow.Spiral.Twin.Hook
