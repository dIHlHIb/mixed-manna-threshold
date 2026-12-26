import Market

namespace Manna
open Scalar List
variable {I F : Type} [Scalar F]

/-- An inequality w(from) p ≤ w(to) q. -/
structure Arc (X F : Type) where
  src : X
  dst : X
  p : F
  q : F

/-- Only active arcs impose inequalities. The root has an outgoing
constraint to every other vertex. -/
structure System (X F : Type) [Scalar F] where
  nodes : List X
  root : X
  cover : ∀ i, i ∈ nodes
  arcs : List (Arc X F)
  active : Arc X F → Prop
  finite : ∀ e, active e → e ∈ arcs
  pos : ∀ e, active e → 0 < e.p ∧ 0 < e.q
  anchor : ∀ i, i ≠ root → ∃ e, active e ∧ e.src = root ∧ e.dst = i

namespace System
variable {S : System I F} {w u : I → F}

def Fits (S : System I F) (w : I → F) :=
  Pos w ∧ ∀ e, S.active e → w e.src*e.p ≤ w e.dst*e.q

def Tight (S : System I F) (w : I → F) (e : Arc I F) :=
  S.active e ∧ w e.src*e.p = w e.dst*e.q

/-- Every set containing the root and closed under tight arcs is full. -/
def Spans (S : System I F) (w : I → F) :=
  ∀ U : I → Prop, U S.root → (∀ e, S.Tight w e → U e.src → U e.dst) → ∀ i, U i

inductive Reached (S : System I F) (w : I → F) : I → Prop
  | start : Reached S w S.root
  | via (e : Arc I F) : S.Tight w e → Reached S w e.src → Reached S w e.dst

theorem spanOf (h : ∀ i, S.Reached w i) : S.Spans w := by
  intro U root step i
  induction h i with
  | start => exact root
  | via e t _ ih => exact step e t ih

theorem least (f : S.Fits w) (full : S.Spans w) (g : S.Fits u) :
    ∀ i, u S.root*w i ≤ w S.root*u i := by
  apply full (fun i => u S.root*w i ≤ w S.root*u i)
  · exact eqLe (swapMul _ _)
  intro e h a
  have b := mulR (S.pos _ h.1).1 a
  have c := mulL (f.1 S.root) (g.2 _ h.1)
  apply unmulR (S.pos _ h.1).2
  rw [times,times,← h.2]
  rw [times,times] at b
  exact chain b c

/-- Comparison of positive ratios by cross multiplication. -/
theorem fracTrans {a b c d e f : F} (pb : 0 < b) (pd : 0 < d) (pf : 0 < f)
    (x : a*d ≤ c*b) (y : c*f ≤ e*d) : a*f ≤ e*b := by
  apply unmulR pd
  rw [show a*f*d = a*d*f by ac_rfl,show e*b*d = e*d*b by ac_rfl]
  apply chain (mulR pf x)
  rw [show c*b*f = c*f*b by ac_rfl]
  exact mulR pb y

/-- Rescale everything outside a closed set. The largest entering
ratio is the first event. All old tight paths from the root survive. -/
theorem extend (f : S.Fits w) {U : I → Prop} [DecidablePred U]
    (root : U S.root) (closed : ∀ e, S.Tight w e → U e.src → U e.dst)
    {j} (out : ¬ U j) :
    ∃ u, S.Fits u ∧ (∀ i, u i*w S.root ≤ w i*u S.root) ∧
      u j*w S.root < w j*u S.root ∧
      (∀ e, S.Tight w e → U e.src → S.Tight u e) ∧
      ∃ e, S.Tight u e ∧ U e.src ∧ ¬ U e.dst := by
  let enter := fun e : Arc I F => S.active e ∧ U e.src ∧ ¬ U e.dst
  let a := fun e : Arc I F => w e.src*e.p
  let b := fun e : Arc I F => w e.dst*e.q
  have bp (e) (he : enter e) : 0 < b e := positive (f.1 _) (S.pos _ he.1).2
  obtain ⟨e,he,hs,ht⟩ := S.anchor j (by intro eq;rw [eq] at out;contradiction)
  have ne : ∃ e ∈ S.arcs, enter e :=
    ⟨e,S.finite _ he,he,by rw [hs];exact root,by rw [ht];exact out⟩
  obtain ⟨m,_,em,top⟩ := best S.arcs enter (fun x y => a y*b x ≤ a x*b y)
    (fun _ _ _ _ => total _ _) (fun x y z hx hy hz h k =>
      fracTrans (bp z hz) (bp y hy) (bp x hx) k h) ne
  have pa : 0 < a m := positive (f.1 _) (S.pos _ em.1).1
  have pb := bp m em
  have lt : a m < b m := less.mpr ⟨f.2 _ em.1,
    fun eq => em.2.2 (closed m ⟨em.1,eq⟩ em.2.1)⟩
  let u := fun i => (if U i then b m else a m)*w i
  have fit : S.Fits u := by
    constructor
    · intro i
      apply positive _ (f.1 i)
      split <;> assumption
    intro z hz
    have h := f.2 _ hz
    simp only [u,times]
    by_cases x : U z.src
    · rw [if_pos x];split
      · exact mulL pb h
      · rename_i y
        rw [swapMul (b m)]
        exact top z (S.finite z hz) ⟨hz,x,y⟩
    · rw [if_neg x];split
      · exact chain (mulL pa h) (mulR (positive (f.1 _) (S.pos _ hz).2) (weak lt))
      · exact mulL pa h
  refine ⟨u,fit,?_,?_,?_,?_⟩
  · intro i
    unfold u
    rw [if_pos root,times,show w i*(b m*w S.root) = b m*(w i*w S.root) by ac_rfl]
    split
    · exact self _
    · exact mulR (positive (f.1 _) (f.1 _)) (weak lt)
  · unfold u
    rw [if_pos root,if_neg out,times,show w j*(b m*w S.root) = b m*(w j*w S.root) by ac_rfl]
    exact mulLtR (positive (f.1 _) (f.1 _)) lt
  · intro z hz x
    refine ⟨hz.1,?_⟩
    simp only [u,if_pos x,if_pos (closed z hz x),times,hz.2]
  · refine ⟨m,⟨em.1,?_⟩,em.2⟩
    simp only [u,if_pos em.2.1,if_neg em.2.2,times]
    exact swapMul (b m) (a m)

theorem attainable (f : S.Fits w) : ∃ u, S.Fits u ∧ S.Spans u := by
  classical
  suffices h : ∀ n, ∀ l : List I, l.length = n → ∀ u, S.Fits u → (∀ i, i ∉ l → S.Reached u i) →
      ∃ v, S.Fits v ∧ S.Spans v from
    h _ S.nodes rfl w f (fun i hi => False.elim (hi (S.cover i)))
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro l len u fit done
    by_cases all : ∀ i, S.Reached u i
    · exact ⟨u,fit,spanOf all⟩
    obtain ⟨j,hj⟩ := Classical.not_forall.mp all
    obtain ⟨v,fv,_,_,keep,e,te,src,dst⟩ :=
      extend fit (U:=S.Reached u) .start (fun z => Reached.via z) hj
    have still (i) (h : S.Reached u i) : S.Reached v i := by
      induction h with
      | start => exact .start
      | via z t prev recu => exact .via z (keep z t prev) recu
    have mem : e.dst ∈ l := Classical.byContradiction (fun h => dst (done _ h))
    apply ih _ (show (l.erase e.dst).length < n by rw [length_erase_of_mem mem]; have := length_pos_of_mem mem;omega) _ rfl v fv
    intro i hi
    by_cases eq : i = e.dst
    · rw [eq]; exact .via e te (still _ src)
    · exact still i (done i (by rwa [mem_erase_of_ne eq] at hi))

#print axioms extend
#print axioms attainable
end System
end Manna
