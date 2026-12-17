import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Logic.Relation
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two-sector quantum Penrose counterexample

Lean 4.34.1 with Mathlib v4.34.1 (d13f23b723b8a846827a245b89c10fc7d3f11612).
Run with **lake env lean QuantumPenroseFormalization.lean** in that Mathlib project.

The main theorem is `strict_quantum_penrose_counterexample`. It uses the
original future-boundary prescription for the lightsheet in the regular
Kruskal spacetime. The witness includes the ADM limit from the Cartesian
metric, the affine quantum expansions, and the entropy comparison for every
compact smooth enclosing surface. The induced area is independent of the
chart cover, and each comparison entropy uses its own future exterior
boundary. The state permits an equal mixture of two asymptotic labels of
metric-independent locally constant matter. The theorem concerns the
exact mass function stated in the inequality.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumPenrose

open MeasureTheory Set Filter
open scoped BigOperators Topology

section Labels

variable {Vertex : Type*}

/-- An allowed configuration assigns the same vacuum label to adjacent vertices. -/
def Allowed (edge : Vertex → Vertex → Prop) (label : Vertex → Bool) : Prop :=
  ∀ ⦃x y⦄, edge x y → label x = label y

theorem label_eq_along_path {edge : Vertex → Vertex → Prop} {label : Vertex → Bool}
    {x y : Vertex} (allowed : Allowed edge label)
    (path : Relation.ReflTransGen edge x y) : label x = label y := by
  induction path with
  | refl => rfl
  | tail _ step ih => exact ih.trans (allowed step)

/-- The allowed configurations of a pointed connected graph are its two constant labels. -/
def configurationsEquiv (edge : Vertex → Vertex → Prop) (root : Vertex)
    (connected : ∀ x, Relation.ReflTransGen edge root x) :
    { label : Vertex → Bool // Allowed edge label } ≃ Bool where
  toFun config := config.val root
  invFun label := ⟨fun _ => label, by
    intro x y h
    rfl⟩
  left_inv config := by
    apply Subtype.ext
    funext x
    exact label_eq_along_path config.property (connected x)
  right_inv _ := rfl

/-- Evaluation at any vertex retained by a nonempty restriction distinguishes the sectors. -/
theorem restriction_distinguishes_labels {region : Set Vertex} (h : region.Nonempty) :
    Function.Injective (fun b : Bool => (fun _ : region => b)) := by
  intro a b hab
  obtain ⟨x, hx⟩ := h
  exact congrFun hab ⟨x, hx⟩

/-- Pushing the two weights forward to the observable image leaves each weight intact. -/
theorem observed_weight {Observation : Type*} [DecidableEq Observation]
    {observe : Bool → Observation} (injective : Function.Injective observe)
    (weight : Bool → ℝ) (label : Bool) :
    (∑ b : Bool, if observe b = observe label then weight b else 0) = weight label := by
  have same (b : Bool) : observe b = observe label ↔ b = label :=
    ⟨fun equal => injective equal, fun equal => congrArg observe equal⟩
  simp only [same]
  rw [Finset.sum_eq_single label]
  · simp
  · intro b _ h
    simp [h]
  · simp

end Labels

section Kruskal

/-- Pairs of Kruskal null coordinates. The sphere coordinate is suppressed. -/
abbrev UV := ℝ × ℝ

def outerWedge (v₀ : ℝ) : Set UV := {x | x.1 < 0 ∧ v₀ < x.2}

/-- The regular Kruskal coordinate region, with the sphere factor suppressed. -/
def physicalRegion : Set UV := {x | x.1 * x.2 < 1}

def timeSlice (v₀ : ℝ) : Set UV := {x | x.1 + x.2 = v₀}

/-- The right outer part of the time slice, including the horizon cut. -/
def outerSlice (v₀ : ℝ) : Set UV := {x | x ∈ timeSlice v₀ ∧ x.1 ≤ 0}

def causalLE (x y : UV) : Prop := x.1 ≤ y.1 ∧ x.2 ≤ y.2

/-- The properties of a projected inextendible causal trace used below.
Cauchy crossing means meeting the full slice, irrespective of the outer cut. -/
structure CauchyTrace (v₀ : ℝ) (trace : Set UV) : Prop where
  physical : trace ⊆ physicalRegion
  ordered : ∀ x ∈ trace, ∀ y ∈ trace, causalLE x y ∨ causalLE y x
  crosses : (trace ∩ timeSlice v₀).Nonempty

/-- A chain of regular points ordered by the two future null coordinates. -/
def IsCoordinateTrace (trace : Set UV) : Prop :=
  trace ⊆ physicalRegion ∧ ∀ x ∈ trace, ∀ y ∈ trace, causalLE x y ∨ causalLE y x

def outerDomain (v₀ : ℝ) : Set UV :=
  {x ∈ physicalRegion | ∀ trace, Maximal IsCoordinateTrace trace → x ∈ trace →
    (trace ∩ outerSlice v₀).Nonempty}

theorem timeSlice_subset_physical {v₀ : ℝ} (h₀ : 0 ≤ v₀) (h₂ : v₀ < 2) :
    timeSlice v₀ ⊆ physicalRegion := by
  intro x hx
  change x.1 + x.2 = v₀ at hx
  change x.1 * x.2 < 1
  have hsq : v₀ ^ 2 < 4 := by
    nlinarith [mul_pos (sub_pos.mpr h₂) (show 0 < 2 + v₀ by linarith)]
  nlinarith [sq_nonneg (x.1 - x.2), congrArg (fun t : ℝ => t ^ 2) hx]

theorem ordered_points_eq_of_same_time {v₀ : ℝ} {x y : UV}
    (hx : x ∈ timeSlice v₀) (hy : y ∈ timeSlice v₀)
    (h : causalLE x y ∨ causalLE y x) : x = y := by
  change x.1 + x.2 = v₀ at hx
  change y.1 + y.2 = v₀ at hy
  rcases h with hxy | hyx
  · apply Prod.ext <;> linarith [hxy.1, hxy.2]
  · apply Prod.ext <;> linarith [hyx.1, hyx.2]

/-- At a fixed time the intervals of first coordinates comparable to each
point of a chain have a common point. Its coordinates lie in the regular region. -/
theorem maximal_coordinateTrace_crosses {v₀ : ℝ} (h₀ : 0 ≤ v₀) (h₂ : v₀ < 2)
    {trace : Set UV} (hmax : Maximal IsCoordinateTrace trace) (hne : trace.Nonempty) :
    CauchyTrace v₀ trace := by
  refine ⟨hmax.prop.1, hmax.prop.2, ?_⟩
  let lower (x : UV) := min x.1 (v₀ - x.2)
  let upper (x : UV) := max x.1 (v₀ - x.2)
  have overlap (x y : UV) (hx : x ∈ trace) (hy : y ∈ trace) : lower x ≤ upper y := by
    rcases hmax.prop.2 x hx y hy with hxy | hyx
    · exact (min_le_left _ _).trans (hxy.1.trans (le_max_left _ _))
    · exact (min_le_right _ _).trans (sub_le_sub_left hyx.2 _ |>.trans (le_max_right _ _))
  let endpoints := lower '' trace
  have he : endpoints.Nonempty := hne.image lower
  have hb : BddAbove endpoints := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨upper x, by rintro _ ⟨y, hy, rfl⟩; exact overlap y x hy hx⟩
  let u := sSup endpoints
  let q : UV := (u, v₀ - u)
  have htime : q ∈ timeSlice v₀ := by
    change u + (v₀ - u) = v₀
    ring
  have hreg : q ∈ physicalRegion := timeSlice_subset_physical h₀ h₂ htime
  have comparable (x : UV) (hx : x ∈ trace) : causalLE x q ∨ causalLE q x := by
    have hlo : lower x ≤ u := le_csSup hb ⟨x, hx, rfl⟩
    have hhi : u ≤ upper x := csSup_le he (by rintro _ ⟨y, hy, rfl⟩; exact overlap y x hy hx)
    rcases le_total x.1 (v₀ - x.2) with h | h
    · have hu : x.1 ≤ u := by simpa only [lower, min_eq_left h] using hlo
      have hv : u ≤ v₀ - x.2 := by simpa only [upper, max_eq_right h] using hhi
      exact Or.inl ⟨hu, by change x.2 ≤ v₀ - u; linarith⟩
    · have hu : u ≤ x.1 := by simpa only [upper, max_eq_left h] using hhi
      have hv : v₀ - x.2 ≤ u := by simpa only [lower, min_eq_right h] using hlo
      exact Or.inr ⟨hu, by change v₀ - u ≤ x.2; linarith⟩
  have hinn : IsCoordinateTrace (insert q trace) := by
    constructor
    · intro x hx
      rcases mem_insert_iff.mp hx with rfl | hx
      · exact hreg
      · exact hmax.prop.1 hx
    · intro x hx y hy
      rcases mem_insert_iff.mp hx with rfl | hx <;>
        rcases mem_insert_iff.mp hy with rfl | hy
      · exact Or.inl ⟨le_rfl, le_rfl⟩
      · exact (comparable y hy).symm
      · exact comparable x hx
      · exact hmax.prop.2 x hx y hy
  have hsame : insert q trace = trace := (hmax.eq_of_subset hinn (subset_insert _ _)).symm
  exact ⟨q, hsame ▸ mem_insert q trace, htime⟩

theorem coordinateTrace_extends {trace : Set UV} (h : IsCoordinateTrace trace) :
    ∃ bigger, trace ⊆ bigger ∧ Maximal IsCoordinateTrace bigger := by
  apply zorn_subset_nonempty {s | IsCoordinateTrace s} ?_ trace h
  intro family hfamily hchain _
  refine ⟨⋃₀ family, ⟨?_, ?_⟩, fun _ hs => subset_sUnion_of_mem hs⟩
  · intro x hx
    obtain ⟨s, hs, hx⟩ := mem_sUnion.mp hx
    exact (hfamily hs).1 hx
  · intro x hx y hy
    obtain ⟨s, hs, hx⟩ := mem_sUnion.mp hx
    obtain ⟨t, ht, hy⟩ := mem_sUnion.mp hy
    by_cases heq : s = t
    · subst t
      exact (hfamily hs).2 x hx y hy
    · rcases hchain hs ht heq with hst | hts
      · exact (hfamily ht).2 x (hst hx) y hy
      · exact (hfamily hs).2 x hx y (hts hy)

theorem physical_between {x y z : UV}
    (hxy : causalLE x y) (hyz : causalLE y z)
    (hx : x ∈ physicalRegion) (hz : z ∈ physicalRegion) : y ∈ physicalRegion := by
  change x.1 * x.2 < 1 at hx
  change z.1 * z.2 < 1 at hz
  change y.1 * y.2 < 1
  by_contra! hy
  rcases le_total 0 y.1 with hu | hu
  · have hv : 0 ≤ y.2 := by
      by_contra! h
      linarith [mul_nonpos_of_nonneg_of_nonpos hu h.le]
    have hproducts := mul_le_mul hyz.1 hyz.2 hv (hu.trans hyz.1)
    linarith
  · have hv : y.2 ≤ 0 := by
      by_contra! h
      linarith [mul_nonpos_of_nonpos_of_nonneg hu h.le]
    have hproducts := mul_le_mul (neg_le_neg hxy.1) (neg_le_neg hxy.2)
      (neg_nonneg.mpr hv) (neg_nonneg.mpr (hxy.1.trans hu))
    nlinarith only [hproducts, hx, hy]

/-- The regular portion of a complete monotone radial-coordinate profile. -/
def profileTrace (coordinate : ℝ → UV) : Set UV := coordinate '' (coordinate ⁻¹' physicalRegion)

theorem profileTrace_is_Cauchy {v₀ : ℝ} (h₀ : 0 ≤ v₀) (h₂ : v₀ < 2)
    (coordinate : ℝ → UV)
    (hmono : ∀ ⦃s t⦄, s ≤ t → causalLE (coordinate s) (coordinate t))
    (htime : ∀ t, (coordinate t).1 + (coordinate t).2 = t) :
    CauchyTrace v₀ (profileTrace coordinate) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ht
  · rintro _ ⟨s, _, rfl⟩ _ ⟨t, _, rfl⟩
    exact (le_total s t).imp (fun h => hmono h) (fun h => hmono h)
  · have hs : coordinate v₀ ∈ timeSlice v₀ := htime v₀
    exact ⟨coordinate v₀, ⟨v₀, timeSlice_subset_physical h₀ h₂ hs, rfl⟩, hs⟩

theorem regular_profile_between (coordinate : ℝ → UV)
    (hmono : ∀ ⦃s t⦄, s ≤ t → causalLE (coordinate s) (coordinate t))
    {s t u : ℝ} (hst : s ≤ t) (htu : t ≤ u)
    (hs : coordinate s ∈ physicalRegion) (hu : coordinate u ∈ physicalRegion) :
    coordinate t ∈ physicalRegion :=
  physical_between (hmono hst) (hmono htu) hs hu

def fixedU (u : ℝ) : Set UV := {x ∈ physicalRegion | x.1 = u}
def fixedV (v : ℝ) : Set UV := {x ∈ physicalRegion | x.2 = v}

theorem fixedU_crosses {v₀ : ℝ} (h₀ : 0 ≤ v₀) (h₂ : v₀ < 2) (u : ℝ) :
    CauchyTrace v₀ (fixedU u) := by
  refine ⟨fun _ hx => hx.1, ?_, ?_⟩
  · intro x hx y hy
    have hu : x.1 = y.1 := hx.2.trans hy.2.symm
    rcases le_total x.2 y.2 with hv | hv
    · exact Or.inl ⟨hu.le, hv⟩
    · exact Or.inr ⟨hu.symm.le, hv⟩
  · have hs : (u, v₀ - u) ∈ timeSlice v₀ := by
      change u + (v₀ - u) = v₀
      ring
    exact ⟨(u, v₀ - u), ⟨timeSlice_subset_physical h₀ h₂ hs, rfl⟩, hs⟩

theorem fixedV_crosses {v₀ : ℝ} (h₀ : 0 ≤ v₀) (h₂ : v₀ < 2) (v : ℝ) :
    CauchyTrace v₀ (fixedV v) := by
  refine ⟨fun _ hx => hx.1, ?_, ?_⟩
  · intro x hx y hy
    have hv : x.2 = y.2 := hx.2.trans hy.2.symm
    rcases le_total x.1 y.1 with hu | hu
    · exact Or.inl ⟨hu, hv.le⟩
    · exact Or.inr ⟨hu, hv.symm.le⟩
  · have hs : (v₀ - v, v) ∈ timeSlice v₀ := by
      change v₀ - v + v = v₀
      ring
    exact ⟨(v₀ - v, v), ⟨timeSlice_subset_physical h₀ h₂ hs, rfl⟩, hs⟩

theorem mem_outerDomain_iff {v₀ : ℝ} (h₀ : 0 ≤ v₀) (h₂ : v₀ < 2) (x : UV) :
    x ∈ outerDomain v₀ ↔ x.1 ≤ 0 ∧ v₀ ≤ x.2 := by
  constructor
  · rintro ⟨hx, hmaximal⟩
    have hcross (trace : Set UV) (ht : CauchyTrace v₀ trace) (hxt : x ∈ trace) :
        (trace ∩ outerSlice v₀).Nonempty := by
      obtain ⟨bigger, hsub, hbigger⟩ := coordinateTrace_extends ⟨ht.physical, ht.ordered⟩
      obtain ⟨y, hy, hys⟩ := hmaximal bigger hbigger (hsub hxt)
      obtain ⟨z, hz, hzs⟩ := ht.crosses
      have heq : y = z := ordered_points_eq_of_same_time hys.1 hzs
        (hbigger.prop.2 y hy z (hsub hz))
      exact ⟨z, hz, heq ▸ hys⟩

    obtain ⟨y, hyU, hyS⟩ := hcross (fixedU x.1) (fixedU_crosses h₀ h₂ _) ⟨hx, rfl⟩
    obtain ⟨z, hzV, hzS⟩ := hcross (fixedV x.2) (fixedV_crosses h₀ h₂ _) ⟨hx, rfl⟩
    have hu : y.1 = x.1 := hyU.2
    have hv : z.2 = x.2 := hzV.2
    have hy : y.1 ≤ 0 := hyS.2
    have hz : z.1 ≤ 0 := hzS.2
    have htime : z.1 + z.2 = v₀ := hzS.1
    exact ⟨by simpa only [hu] using hy, by linarith⟩
  · rintro ⟨hu, hv⟩
    have hx : x ∈ physicalRegion := by
      change x.1 * x.2 < 1
      linarith [mul_nonpos_of_nonpos_of_nonneg hu (h₀.trans hv)]
    refine ⟨hx, ?_⟩
    intro trace hmax htrace
    have ht := maximal_coordinateTrace_crosses h₀ h₂ hmax ⟨x, htrace⟩
    obtain ⟨y, hy, htime⟩ := ht.crosses
    refine ⟨y, hy, htime, ?_⟩
    rcases ht.ordered x htrace y hy with hxy | hyx
    · have hsecond : x.2 ≤ y.2 := hxy.2
      change y.1 + y.2 = v₀ at htime
      linarith
    · exact hyx.1.trans hu

theorem interior_outerDomain {v₀ : ℝ} (h₀ : 0 ≤ v₀) (h₂ : v₀ < 2) :
    interior (outerDomain v₀) = outerWedge v₀ := by
  have hset : outerDomain v₀ = Set.Iic (0 : ℝ) ×ˢ Set.Ici v₀ := by
    ext x
    exact mem_outerDomain_iff h₀ h₂ x
  rw [hset, interior_prod_eq, interior_Iic, interior_Ici]
  rfl

theorem mem_closure_outerWedge (v₀ : ℝ) (x : UV) :
    x ∈ closure (outerWedge v₀) ↔ x.1 ≤ 0 ∧ v₀ ≤ x.2 := by
  change x ∈ closure (Set.Iio (0 : ℝ) ×ˢ Set.Ioi v₀) ↔ _
  rw [closure_prod_eq, closure_Iio, closure_Ioi]
  rfl

/-- Radial chronological past of the outer wedge in the Kruskal coordinate plane. -/
def radialPast (v₀ : ℝ) : Set UV :=
  {x | ∃ y ∈ outerWedge v₀, x.1 < y.1 ∧ x.2 < y.2}

theorem mem_radialPast_iff (v₀ : ℝ) (x : UV) :
    x ∈ radialPast v₀ ↔ x.1 < 0 := by
  constructor
  · rintro ⟨y, hy, hxy, _⟩
    exact hxy.trans hy.1
  · intro h
    refine ⟨(x.1 / 2, max x.2 v₀ + 1), ⟨?_, ?_⟩, ?_, ?_⟩
    · change x.1 / 2 < 0
      linarith
    · change v₀ < max x.2 v₀ + 1
      linarith [le_max_right x.2 v₀]
    · change x.1 < x.1 / 2
      linarith
    · change x.2 < max x.2 v₀ + 1
      linarith [le_max_left x.2 v₀]

/-- The future portion of the outer wedge boundary, in null coordinates. -/
def futureBoundary (v₀ : ℝ) : Set UV :=
  (closure (outerWedge v₀) \ outerWedge v₀) \ radialPast v₀

theorem mem_futureBoundary_iff (v₀ : ℝ) (x : UV) :
    x ∈ futureBoundary v₀ ↔ x.1 = 0 ∧ v₀ ≤ x.2 := by
  change (x ∈ closure (outerWedge v₀) ∧ x ∉ outerWedge v₀) ∧
    x ∉ radialPast v₀ ↔ _
  rw [mem_closure_outerWedge, mem_radialPast_iff]
  constructor
  · rintro ⟨⟨⟨hu, hv⟩, _⟩, hpast⟩
    exact ⟨le_antisymm hu (le_of_not_gt hpast), hv⟩
  · rintro ⟨hu, hv⟩
    have h : ¬ x.1 < 0 := by simp [hu]
    exact ⟨⟨⟨hu.le, hv⟩, fun hx => h hx.1⟩, h⟩

/-- The light sheet is the future part of the frontier of the outer domain's interior. -/
theorem mem_outerDomain_lightsheet {v₀ : ℝ} (h₀ : 0 ≤ v₀) (h₂ : v₀ < 2) (x : UV) :
    x ∈ frontier (interior (outerDomain v₀)) \ radialPast v₀ ↔
      x.1 = 0 ∧ v₀ ≤ x.2 := by
  rw [interior_outerDomain h₀ h₂]
  have hopen : IsOpen (outerWedge v₀) := isOpen_Iio.prod isOpen_Ioi
  rw [frontier, hopen.interior_eq]
  exact mem_futureBoundary_iff v₀ x

theorem kruskal_future_component_signs {scale angular du dv : ℝ} (hscale : 0 < scale)
    (hangular : 0 ≤ angular) (hfuture : 0 ≤ du + dv)
    (hcausal : -scale * du * dv + angular ≤ 0) :
    0 ≤ du ∧ 0 ≤ dv := by
  have hproduct : 0 ≤ du * dv := by
    by_contra! h
    have hnegative := mul_neg_of_pos_of_neg hscale h
    nlinarith
  constructor
  · by_contra! hu
    have hv : 0 < dv := by linarith
    exact (not_lt_of_ge hproduct) (mul_neg_of_neg_of_pos hu hv)
  · by_contra! hv
    have hu : 0 < du := by linarith
    exact (not_lt_of_ge hproduct) (mul_neg_of_pos_of_neg hu hv)

def lineSegment (x y : UV) (t : ℝ) : UV :=
  ((1 - t) * x.1 + t * y.1, (1 - t) * x.2 + t * y.2)

/-- The straight radial path used to reach the wedge stays in regular spacetime. -/
theorem lineSegment_physical_on_closed_wedge {v₀ : ℝ} (h₀ : 0 ≤ v₀) {x y : UV}
    (hx : x ∈ closure (outerWedge v₀)) (hy : y ∈ closure (outerWedge v₀))
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) : lineSegment x y t ∈ physicalRegion := by
  obtain ⟨hxu, hxv⟩ := (mem_closure_outerWedge v₀ x).1 hx
  obtain ⟨hyu, hyv⟩ := (mem_closure_outerWedge v₀ y).1 hy
  have ht₀ : 0 ≤ t := ht.1
  have ht₁ : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hu : (lineSegment x y t).1 ≤ 0 :=
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos ht₁ hxu) (mul_nonpos_of_nonneg_of_nonpos ht₀ hyu)
  have hv : 0 ≤ (lineSegment x y t).2 :=
    add_nonneg (mul_nonneg ht₁ (h₀.trans hxv)) (mul_nonneg ht₀ (h₀.trans hyv))
  exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hu hv) zero_lt_one

def physicalRadialPast (v₀ : ℝ) : Set UV :=
  {x | ∃ y ∈ outerWedge v₀, x.1 < y.1 ∧ x.2 < y.2 ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, lineSegment x y t ∈ physicalRegion}

theorem radialPast_on_closedWedge {v₀ : ℝ} (h₀ : 0 ≤ v₀) {x : UV}
    (hx : x ∈ closure (outerWedge v₀)) :
    x ∈ physicalRadialPast v₀ ↔ x ∈ radialPast v₀ := by
  constructor
  · rintro ⟨y, hy, hu, hv, _⟩
    exact ⟨y, hy, hu, hv⟩
  · rintro ⟨y, hy, hu, hv⟩
    exact ⟨y, hy, hu, hv, fun _ ht => lineSegment_physical_on_closed_wedge
      h₀ hx (subset_closure hy) ht⟩

theorem mem_physical_lightsheet {v₀ : ℝ} (h₀ : 0 ≤ v₀) (h₂ : v₀ < 2) (x : UV) :
    x ∈ frontier (interior (outerDomain v₀)) \ physicalRadialPast v₀ ↔
      x.1 = 0 ∧ v₀ ≤ x.2 := by
  have hfrontier :
      frontier (interior (outerDomain v₀)) ⊆ closure (outerWedge v₀) := by
    rw [interior_outerDomain h₀ h₂]
    exact frontier_subset_closure
  have hsheet := mem_outerDomain_lightsheet h₀ h₂ x
  constructor
  · rintro ⟨hb, hP⟩
    exact hsheet.1 ⟨hb, fun hr => hP ((radialPast_on_closedWedge h₀ (hfrontier hb)).2 hr)⟩
  · intro hx
    obtain ⟨hb, hR⟩ := hsheet.2 hx
    exact ⟨hb, fun hp => hR ((radialPast_on_closedWedge h₀ (hfrontier hb)).1 hp)⟩

/-- The usual relation between the Kruskal coordinates and the area radius. -/
def radiusRelation (R r : ℝ) (x : UV) : Prop :=
  (r / R - 1) * Real.exp (r / R) = -(x.1 * x.2)

theorem horizon_radius_of_relation {R r : ℝ} (hR : 0 < R) {x : UV}
    (hx : x.1 = 0) (hr : radiusRelation R r x) : r = R := by
  unfold radiusRelation at hr
  simp only [hx, zero_mul, neg_zero] at hr
  have hz : r / R - 1 = 0 :=
    (mul_eq_zero.mp hr).resolve_right (Real.exp_pos _).ne'
  simpa only [one_mul] using (div_eq_iff (ne_of_gt hR)).mp (sub_eq_zero.mp hz)

theorem exterior_radius_of_relation {R r v₀ : ℝ} (hR : 0 < R)
    (h₀ : 0 ≤ v₀) (h₂ : v₀ < 2) {x : UV} (hx : x ∈ outerDomain v₀)
    (hr : radiusRelation R r x) : R ≤ r := by
  obtain ⟨hu, hv⟩ := (mem_outerDomain_iff h₀ h₂ x).1 hx
  have hUV : 0 ≤ -(x.1 * x.2) :=
    neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hu (h₀.trans hv))
  by_contra! hlt
  have hratio : r / R < 1 :=
    (div_lt_iff₀ hR).2 (by simpa using hlt)
  have hneg : (r / R - 1) * Real.exp (r / R) < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr hratio) (Real.exp_pos _)
  unfold radiusRelation at hr
  rw [hr] at hneg
  exact (not_lt_of_ge hUV) hneg

def efLapse (R r : ℝ) : ℝ := 1 - R / r

/-- The radial part of the ingoing Eddington--Finkelstein metric. -/
def efInner (R r : ℝ) (x y : ℝ × ℝ) : ℝ :=
  -efLapse R r * x.1 * y.1 + x.1 * y.2 + x.2 * y.1

def outgoingNormal (R r : ℝ) : ℝ × ℝ := (1, efLapse R r / 2)
def ingoingNormal : ℝ × ℝ := (0, -1)

theorem ef_normals_are_null (R r : ℝ) :
    efInner R r (outgoingNormal R r) (outgoingNormal R r) = 0 ∧
    efInner R r ingoingNormal ingoingNormal = 0 ∧
    efInner R r (outgoingNormal R r) ingoingNormal = -1 := by
  constructor
  · unfold efInner outgoingNormal
    dsimp
    ring
  · constructor
    · simp [efInner, ingoingNormal]
    · simp [efInner, outgoingNormal, ingoingNormal]

/-- Outgoing and ingoing area expansions in the specified null normalization. -/
def outgoingExpansion (R r : ℝ) : ℝ := (1 - R / r) / r
def ingoingExpansion (r : ℝ) : ℝ := -2 / r

theorem horizon_expansions {R : ℝ} (hR : 0 < R) :
    outgoingExpansion R R = 0 ∧ ingoingExpansion R < 0 := by
  constructor
  · simp [outgoingExpansion, div_self (ne_of_gt hR)]
  · exact div_neg_of_neg_of_pos (by norm_num) hR

end Kruskal

section Vacuum

/-- Components in the order `(v, r, θ, φ)`, with `s = sin θ`. -/
def efMetric (f r s : ℝ) (i j : Fin 4) : ℝ :=
  match i.val, j.val with
  | 0, 0 => -f
  | 0, 1 | 1, 0 => 1
  | 2, 2 => r^2
  | 3, 3 => r^2 * s^2
  | _, _ => 0

def efInverse (f r s : ℝ) (i j : Fin 4) : ℝ :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => 1
  | 1, 1 => f
  | 2, 2 => 1 / r^2
  | 3, 3 => 1 / (r^2 * s^2)
  | _, _ => 0

def efMetricDerivative (df r s c : ℝ) (k i j : Fin 4) : ℝ :=
  match k.val, i.val, j.val with
  | 1, 0, 0 => -df
  | 1, 2, 2 => 2 * r
  | 1, 3, 3 => 2 * r * s^2
  | 2, 3, 3 => 2 * r^2 * s * c
  | _, _, _ => 0

/-- The Levi-Civita connection in the ingoing Schwarzschild chart. -/
def efGamma (f df r s c : ℝ) (k i j : Fin 4) : ℝ :=
  match k.val, i.val, j.val with
  | 0, 0, 0 => df / 2
  | 0, 2, 2 => -r
  | 0, 3, 3 => -r * s^2
  | 1, 0, 0 => f * df / 2
  | 1, 0, 1 | 1, 1, 0 => -(df / 2)
  | 1, 2, 2 => -r * f
  | 1, 3, 3 => -r * f * s^2
  | 2, 1, 2 | 2, 2, 1 => 1 / r
  | 2, 3, 3 => -s * c
  | 3, 1, 3 | 3, 3, 1 => 1 / r
  | 3, 2, 3 | 3, 3, 2 => c / s
  | _, _, _ => 0

theorem efInverse_spec {f r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) (i j : Fin 4) :
    (∑ k, efMetric f r s i k * efInverse f r s k j) = (if i = j then 1 else 0) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [efMetric, efInverse, Fin.sum_univ_succ] <;>
    field_simp [hr, hs]

set_option maxHeartbeats 2000000 in
theorem efGamma_spec {f df r s c : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) (k i j : Fin 4) :
    efGamma f df r s c k i j =
      (∑ a, efInverse f r s k a *
        (efMetricDerivative df r s c i j a + efMetricDerivative df r s c j i a -
         efMetricDerivative df r s c a i j)) / 2 := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [efGamma, efInverse, efMetricDerivative, Fin.sum_univ_succ] <;>
    field_simp [hr, hs]

def efGammaDerivative (f df ddf r s c : ℝ) (a k i j : Fin 4) : ℝ :=
  match a.val, k.val, i.val, j.val with
  | 1, 0, 0, 0 => ddf / 2
  | 1, 0, 2, 2 => -1
  | 1, 0, 3, 3 => -s^2
  | 1, 1, 0, 0 => (df^2 + f * ddf) / 2
  | 1, 1, 0, 1 | 1, 1, 1, 0 => -(ddf / 2)
  | 1, 1, 2, 2 => -(f + r * df)
  | 1, 1, 3, 3 => -(f + r * df) * s^2
  | 1, 2, 1, 2 | 1, 2, 2, 1 => -(1 / r^2)
  | 1, 3, 1, 3 | 1, 3, 3, 1 => -(1 / r^2)
  | 2, 0, 3, 3 => -2 * r * s * c
  | 2, 1, 3, 3 => -2 * r * f * s * c
  | 2, 2, 3, 3 => s^2 - c^2
  | 2, 3, 2, 3 | 2, 3, 3, 2 => -(s^2 + c^2) / s^2
  | _, _, _, _ => 0

def efRicci (f df ddf r s c : ℝ) (i j : Fin 4) : ℝ :=
  (∑ k, (efGammaDerivative f df ddf r s c k k i j -
          efGammaDerivative f df ddf r s c j k i k)) +
  (∑ k, ∑ a, (efGamma f df r s c k k a * efGamma f df r s c a i j -
               efGamma f df r s c k j a * efGamma f df r s c a i k))

set_option maxHeartbeats 2000000 in
theorem efRicci_formula {f df ddf r s c : ℝ} (hr : r ≠ 0) (hs : s ≠ 0)
    (i j : Fin 4) :
    efRicci f df ddf r s c i j =
      match i.val, j.val with
      | 0, 0 => f * (ddf / 2 + df / r)
      | 0, 1 | 1, 0 => -(ddf / 2 + df / r)
      | 2, 2 => 1 - f - r * df
      | 3, 3 => s^2 * (1 - f - r * df)
      | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [efRicci, efGamma, efGammaDerivative, Fin.sum_univ_succ] <;>
    field_simp [hr, hs] <;>
    ring

theorem efSchwarzschild_vacuum (R : ℝ) {r theta : ℝ}
    (hr : r ≠ 0) (hθ : Real.sin theta ≠ 0) (i j : Fin 4) :
    efRicci (1 - R / r) (R / r^2) (-2 * R / r^3) r
      (Real.sin theta) (Real.cos theta) i j = 0 := by
  have hradial : (-2 * R / r^3) / 2 + (R / r^2) / r = 0 := by
    field_simp [hr]
    ring
  have hang : 1 - (1 - R / r) - r * (R / r^2) = 0 := by
    field_simp [hr]
    ring
  rw [efRicci_formula hr hθ]
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact mul_eq_zero.mpr (Or.inr hradial)
    | exact neg_eq_zero.mpr hradial
    | exact hang
    | exact mul_eq_zero.mpr (Or.inr hang)

#print axioms QuantumPenrose.efSchwarzschild_vacuum

end Vacuum

section Area

/-- Coordinates in a local oriented orthonormal frame of the unit sphere. -/
def angularNormSq (x : ℝ × ℝ) : ℝ := x.1^2 + x.2^2
def angularDot (x y : ℝ × ℝ) : ℝ := x.1 * y.1 + x.2 * y.2
def angularDet (x y : ℝ × ℝ) : ℝ := x.1 * y.2 - x.2 * y.1

theorem angular_gram (x y : ℝ × ℝ) :
    (angularDet x y)^2 = angularNormSq x * angularNormSq y - (angularDot x y)^2 := by
  unfold angularDet angularNormSq angularDot
  ring

theorem projection_jacobian_bound {r radialX radialY : ℝ} (hr : 0 < r)
    (x y : ℝ × ℝ) (hx : 0 ≤ radialX) (hy : 0 ≤ radialY)
    (unitX : radialX + r^2 * angularNormSq x = 1)
    (unitY : radialY + r^2 * angularNormSq y = 1) :
    |angularDet x y| ≤ 1 / r^2 := by
  have hr2 : 0 < r^2 := sq_pos_of_pos hr
  have hnx : 0 ≤ angularNormSq x := by unfold angularNormSq; positivity
  have hny : 0 ≤ angularNormSq y := by unfold angularNormSq; positivity
  have hx' : angularNormSq x ≤ 1 / r^2 := by
    apply (le_div_iff₀ hr2).2
    nlinarith
  have hy' : angularNormSq y ≤ 1 / r^2 := by
    apply (le_div_iff₀ hr2).2
    nlinarith
  have hproduct := mul_le_mul hx' hy' hny (show 0 ≤ (1 : ℝ) / r^2 by positivity)
  have hdet := angular_gram x y
  by_contra! hlarge
  have hstrict := mul_pos (sub_pos.mpr hlarge)
    (show 0 < |angularDet x y| + 1 / r^2 by positivity)
  nlinarith only [hproduct, hdet, hstrict, sq_abs (angularDet x y), sq_nonneg (angularDot x y)]

/-- The integral step in the area estimate for an enclosing surface.
The integral of the signed Jacobian is its degree-one projection integral. -/
theorem area_ge_of_projection {Surface : Type*} [MeasurableSpace Surface]
    (area : Measure Surface) [IsFiniteMeasure area] {R : ℝ} (hR : 0 < R)
    (radius jacobian : Surface → ℝ) (hr : ∀ x, R ≤ radius x)
    (hJ : ∀ x, |jacobian x| ≤ 1 / (radius x)^2)
    (hint : Integrable jacobian area)
    (hdegree : (∫ x, jacobian x ∂area) = 4 * Real.pi) :
    4 * Real.pi * R^2 ≤ area.real Set.univ := by
  have hR2 : 0 < R^2 := sq_pos_of_pos hR
  have hpoint (x : Surface) : jacobian x ≤ 1 / R^2 := by
    have hrsq : R^2 ≤ (radius x)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (hr x)) (by linarith [hr x] :
        0 ≤ radius x + R)]
    calc
      jacobian x ≤ |jacobian x| := le_abs_self _
      _ ≤ 1 / (radius x)^2 := hJ x
      _ ≤ 1 / R^2 := div_le_div_of_nonneg_left (by norm_num) hR2 hrsq
  apply (le_div_iff₀ hR2).mp
  calc
    4 * Real.pi = ∫ x, jacobian x ∂area := hdegree.symm
    _ ≤ ∫ _x, 1 / R^2 ∂area := integral_mono hint (integrable_const _) hpoint
    _ = area.real Set.univ / R^2 := by rw [integral_const, smul_eq_mul, mul_one_div]

end Area

def binaryEntropy (p : ℝ) : ℝ :=
  -(p * Real.log p + (1 - p) * Real.log (1 - p))

/-- Count the configurations allowed by the edge constraints of the regulator. -/
def sectorPartition {Vertex Metric : Type*} (edge : Vertex → Vertex → Prop)
    (_ : Metric) : ℝ :=
  (Nat.card {label : Vertex → Bool // Allowed edge label} : ℝ)

theorem sectorPartition_eq_two {Vertex Metric : Type*} {edge : Vertex → Vertex → Prop}
    (root : Vertex) (connected : ∀ x, Relation.ReflTransGen edge root x) (metric : Metric) :
    sectorPartition edge metric = 2 := by
  unfold sectorPartition
  rw [Nat.card_congr (configurationsEquiv edge root connected),
      Nat.card_eq_fintype_card, Fintype.card_bool]
  rfl

theorem partition_has_zero_variation {Vertex Metric : Type*} {edge : Vertex → Vertex → Prop}
    (root : Vertex) (connected : ∀ x, Relation.ReflTransGen edge root x)
    (metricPath : ℝ → Metric) (t : ℝ) :
    HasDerivAt (fun s => sectorPartition edge (metricPath s)) 0 t := by
  simpa only [sectorPartition_eq_two root connected] using hasDerivAt_const t (2 : ℝ)

def sectorWeight (p : ℝ) (label : Bool) : ℝ := if label then 1 - p else p

theorem sectorWeight_nonnegative {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (label : Bool) :
    0 ≤ sectorWeight p label := by
  cases label
  · exact hp
  · exact sub_nonneg.mpr hp'

theorem sectorWeight_normalized (p : ℝ) : sectorWeight p false + sectorWeight p true = 1 := by
  simp [sectorWeight]

/-- The push-forward probability of an observable outcome. -/
def registeredProbability {Observation : Type*} [DecidableEq Observation]
    (observe : Bool → Observation) (p : ℝ) (outcome : Observation) : ℝ :=
  ∑ b : Bool, if observe b = outcome then sectorWeight p b else 0

def registeredEntropy {Observation : Type*} [DecidableEq Observation]
    (observe : Bool → Observation) (p : ℝ) : ℝ :=
  -(∑ outcome ∈ Finset.univ.image observe,
    registeredProbability observe p outcome * Real.log (registeredProbability observe p outcome))

theorem registeredEntropy_eq {Observation : Type*} [DecidableEq Observation]
    {observe : Bool → Observation} (hinj : Function.Injective observe) (p : ℝ) :
    registeredEntropy observe p = binaryEntropy p := by
  have h (b : Bool) : registeredProbability observe p (observe b) = sectorWeight p b :=
    observed_weight hinj (sectorWeight p) b
  unfold registeredEntropy
  rw [Finset.sum_image hinj.injOn]
  simp [h, sectorWeight, binaryEntropy]
  ring

noncomputable def restrictedEntropy {Vertex : Type*} (region : Set Vertex) (p : ℝ) : ℝ :=
  letI := Classical.decEq (region → Bool)
  registeredEntropy (fun (b : Bool) (_ : region) => b) p

theorem nonempty_restriction_entropy {Vertex : Type*} {region : Set Vertex}
    (hnonempty : region.Nonempty) (p : ℝ) :
    restrictedEntropy region p = binaryEntropy p := by
  unfold restrictedEntropy
  exact @registeredEntropy_eq (region → Bool) (Classical.decEq _) _
    (restriction_distinguishes_labels hnonempty) p

theorem binaryEntropy_half : binaryEntropy (1 / 2) = Real.log 2 := by
  have hlog : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
  unfold binaryEntropy
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hlog]
  ring

theorem binaryEntropy_pure : binaryEntropy 0 = 0 ∧ binaryEntropy 1 = 0 := by
  simp [binaryEntropy]

theorem entropy_deformation_deriv (p t : ℝ) :
    HasDerivAt (fun _ : ℝ => binaryEntropy p) 0 t :=
  hasDerivAt_const t (binaryEntropy p)

def horizonRadius (G M : ℝ) : ℝ := 2 * G * M
def horizonArea (G M : ℝ) : ℝ := 4 * Real.pi * (horizonRadius G M)^2
def genEntropy (G area entropy : ℝ) : ℝ := area / (4 * G) + entropy

theorem exterior_minimality {G area₁ area₂ : ℝ} (hG : 0 < G)
    (harea : area₁ ≤ area₂) (entropy : ℝ) :
    genEntropy G area₁ entropy ≤ genEntropy G area₂ entropy := by
  unfold genEntropy
  have hdenom : 0 ≤ 4 * G := by positivity
  exact add_le_add (div_le_div_of_nonneg_right harea hdenom) le_rfl

/-- Exterior generalized-entropy minimality for each eligible comparison surface.
The same constant entropy is present at the comparison cut and at the horizon. -/
theorem horizon_minimality_of_projection {Surface : Type*} [MeasurableSpace Surface]
    (area : MeasureTheory.Measure Surface) [MeasureTheory.IsFiniteMeasure area]
    {G M : ℝ} (hG : 0 < G) (hM : 0 < M)
    (radius jacobian : Surface → ℝ) (hr : ∀ x, horizonRadius G M ≤ radius x)
    (hJ : ∀ x, |jacobian x| ≤ 1 / (radius x)^2)
    (hint : MeasureTheory.Integrable jacobian area)
    (hdegree : (∫ x, jacobian x ∂area) = 4 * Real.pi) (entropy : ℝ) :
    genEntropy G (horizonArea G M) entropy ≤
      genEntropy G (area.real Set.univ) entropy := by
  have hR : 0 < horizonRadius G M := by
    unfold horizonRadius
    positivity
  exact exterior_minimality hG (area_ge_of_projection area hR radius jacobian hr hJ hint hdegree)
    entropy

theorem horizon_genEntropy {G M : ℝ} (hG : 0 < G) (entropy : ℝ) :
    genEntropy G (horizonArea G M) entropy = 4 * Real.pi * G * M^2 + entropy := by
  unfold genEntropy horizonArea horizonRadius
  have hden : G ≠ 0 := ne_of_gt hG
  field_simp [hden]
  ring

/-- Exact negative gap and the strict reverse of the conjectured bound. -/
theorem mixed_sector_counterexample {G M : ℝ} (hG : 0 < G) :
    let S := genEntropy G (horizonArea G M) (binaryEntropy (1 / 2))
    4 * Real.pi * G * M^2 - S = -Real.log 2 ∧
      M < Real.sqrt (S / (4 * Real.pi * G)) := by
  dsimp only
  rw [binaryEntropy_half, horizon_genEntropy hG]
  constructor
  · ring
  · let d : ℝ := 4 * Real.pi * G
    have hd : 0 < d := by
      dsimp [d]
      positivity
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hratio : M^2 < (d * M^2 + Real.log 2) / d := by
      apply (lt_div_iff₀ hd).2
      rw [mul_comm (M^2) d]
      exact lt_add_of_pos_right _ hlog
    change M < Real.sqrt ((d * M^2 + Real.log 2) / d)
    exact Real.lt_sqrt_of_sq_lt hratio

theorem fixed_sector_saturation {G M : ℝ} (hG : 0 < G) (hM : 0 ≤ M)
    {p : ℝ} (hp : p = 0 ∨ p = 1) :
    Real.sqrt (genEntropy G (horizonArea G M) (binaryEntropy p) / (4 * Real.pi * G)) = M := by
  have hEntropy : binaryEntropy p = 0 := by
    rcases hp with rfl | rfl
    · exact binaryEntropy_pure.1
    · exact binaryEntropy_pure.2
  have hd : 4 * Real.pi * G ≠ 0 := by positivity
  have hnormalize : 4 * Real.pi * G * M^2 / (4 * Real.pi * G) = M^2 :=
    (div_eq_iff hd).2 (mul_comm _ _)
  rw [hEntropy, horizon_genEntropy hG, add_zero, hnormalize,
    Real.sqrt_sq_eq_abs, abs_of_nonneg hM]

/-- The normalized derivative of the local area and matter entropy density. -/
def radialQuantumExpansion (G : ℝ) (radius entropy : ℝ → ℝ) (t : ℝ) : ℝ :=
  4 * G / (radius t)^2 * deriv (fun s => (radius s)^2 / (4 * G) + entropy s) t

theorem radial_expansion_of_zero_entropy_deriv {G speed t : ℝ} {r entropy : ℝ → ℝ}
    (hG : 0 < G) (hr : 0 < r t) (h : HasDerivAt r speed t)
    (hEntropy : HasDerivAt entropy 0 t) :
    radialQuantumExpansion G r entropy t = 2 * speed / r t := by
  have hd := HasDerivAt.add ((h.pow 2).div_const (4 * G)) hEntropy
  change HasDerivAt (fun s => (r s)^2 / (4 * G) + entropy s) _ t at hd
  unfold radialQuantumExpansion
  rw [hd.deriv]
  field_simp [ne_of_gt hG, ne_of_gt hr]
  ring

theorem radial_quantum_expansion {G p speed t : ℝ} {r : ℝ → ℝ}
    (hG : 0 < G) (hr : 0 < r t) (h : HasDerivAt r speed t) :
    radialQuantumExpansion G r (fun _ => binaryEntropy p) t = 2 * speed / r t :=
  radial_expansion_of_zero_entropy_deriv hG hr h (entropy_deformation_deriv p t)

theorem restricted_entropy_deformation_deriv {Vertex : Type*} {regions : ℝ → Set Vertex}
    {p t : ℝ} (h : ∀ᶠ s in 𝓝 t, (regions s).Nonempty) :
    HasDerivAt (fun s => restrictedEntropy (regions s) p) 0 t :=
  (entropy_deformation_deriv p t).congr_of_eventuallyEq
    (h.mono fun _ hs => nonempty_restriction_entropy hs p)

theorem horizon_restricted_expansions {Vertex : Type*} {R G p t : ℝ}
    {rOut rIn : ℝ → ℝ} {outCuts inCuts : ℝ → Set Vertex}
    (hG : 0 < G) (hR : 0 < R)
    (hOutRadius : rOut t = R) (hInRadius : rIn t = R)
    (hOut : HasDerivAt rOut (outgoingNormal R R).2 t)
    (hIn : HasDerivAt rIn ingoingNormal.2 t)
    (hOutCuts : ∀ᶠ s in 𝓝 t, (outCuts s).Nonempty)
    (hInCuts : ∀ᶠ s in 𝓝 t, (inCuts s).Nonempty) :
    radialQuantumExpansion G rOut (fun s => restrictedEntropy (outCuts s) p) t = 0 ∧
      radialQuantumExpansion G rIn (fun s => restrictedEntropy (inCuts s) p) t < 0 := by
  rw [radial_expansion_of_zero_entropy_deriv hG (hOutRadius.symm ▸ hR) hOut
       (restricted_entropy_deformation_deriv hOutCuts),
      radial_expansion_of_zero_entropy_deriv hG (hInRadius.symm ▸ hR) hIn
       (restricted_entropy_deformation_deriv hInCuts),
      hOutRadius, hInRadius]
  constructor
  · simp [outgoingNormal, efLapse, ne_of_gt hR]
  · exact div_neg_of_neg_of_pos (by norm_num [ingoingNormal]) hR

section ADM

open Filter

def radialMetricPartial (n : Fin 3 → ℝ) (a da r : ℝ) (k i j : Fin 3) : ℝ :=
  da * n k * n i * n j +
    a / r * (((if k = i then 1 else 0) - n k * n i) * n j +
      n i * ((if k = j then 1 else 0) - n k * n j))

/-- Divergence minus trace gradient for the radial metric perturbation. -/
theorem radialMetric_contraction (n : Fin 3 → ℝ) (a da r : ℝ) (i : Fin 3) :
    (∑ j : Fin 3, (radialMetricPartial n a da r j i j -
      radialMetricPartial n a da r i j j)) = 2 * (a / r) * n i := by
  have h (j : Fin 3) :
      radialMetricPartial n a da r j i j - radialMetricPartial n a da r i j j =
        a / r * (n i - (if j = i then n j else 0)) := by
    by_cases hji : j = i
    · subst j
      simp [radialMetricPartial]
    · have hij : i ≠ j := Ne.symm hji
      simp only [radialMetricPartial, hji, hij, ↓reduceIte, zero_sub, sub_zero]
      ring
  calc
    _ = ∑ j : Fin 3, a / r * (n i - (if j = i then n j else 0)) :=
      Finset.sum_congr rfl fun j _ => h j
    _ = 2 * (a / r) * n i := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      simp
      ring

theorem radialMetric_normal_flux {n : Fin 3 → ℝ} (hn : (∑ i, (n i)^2) = 1)
    (a da r : ℝ) :
    (∑ i, n i * (∑ j, (radialMetricPartial n a da r j i j -
      radialMetricPartial n a da r i j j))) = 2 * a / r := by
  simp_rw [radialMetric_contraction]
  calc
    _ = (2 * (a / r)) * ∑ i, (n i)^2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by rw [hn]; ring

def admSurfaceMass (G R r : ℝ) : ℝ :=
  (4 * Real.pi * r^2) * (2 * (R / (r - R)) / r) / (16 * Real.pi * G)

theorem admSurfaceMass_eq {G R r : ℝ} (hG : 0 < G) (hr : 0 < r) (hRr : R < r) :
    admSurfaceMass G R r = R / (2 * G) + (R^2 / (2 * G)) * (r - R)⁻¹ := by
  unfold admSurfaceMass
  have hr_ne : r ≠ 0 := ne_of_gt hr
  field_simp [Real.pi_ne_zero, ne_of_gt hG, hr_ne, sub_ne_zero.mpr hRr.ne']
  ring

theorem adm_mass_at_infinity {G M : ℝ} (hG : 0 < G) (hM : 0 < M) :
    Tendsto (admSurfaceMass G (horizonRadius G M)) atTop (𝓝 M) := by
  let R := horizonRadius G M
  have hR : 0 < R := by
    dsimp [R, horizonRadius]
    positivity
  have hshift : Tendsto (fun r : ℝ => r - R) atTop atTop := by
    refine tendsto_atTop.2 (fun b => (eventually_ge_atTop (b + R)).mono ?_)
    intro r hr
    change b + R ≤ r at hr
    change b ≤ r - R
    linarith
  have hInv : Tendsto (fun r : ℝ => (r - R)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hshift
  have hBase : R / (2 * G) = M := by
    dsimp [R, horizonRadius]
    apply (div_eq_iff (show 2 * G ≠ 0 by positivity)).2
    ring
  have hLimit : Tendsto (fun r : ℝ => R / (2 * G) + (R^2 / (2 * G)) * (r - R)⁻¹)
      atTop (𝓝 M) := by
    rw [← hBase]
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds.add (tendsto_const_nhds.mul hInv) :
        Tendsto (fun r : ℝ => R / (2 * G) + (R^2 / (2 * G)) * (r - R)⁻¹)
          atTop (𝓝 ((R / (2 * G)) + (R^2 / (2 * G)) * 0)))
  apply hLimit.congr'
  filter_upwards [eventually_gt_atTop R] with r hr
  exact (admSurfaceMass_eq hG (hR.trans hr) hr).symm

end ADM

/-- A closed angular-area form pairs equally with homologous cycles.
The hypothesis on boundaries is the Stokes identity. -/
theorem angular_integral_of_homology
    {Cycle Chain : Type*} [AddCommGroup Cycle] [AddCommGroup Chain]
    (boundary : Chain →+ Cycle) (integralAngular : Cycle →+ ℝ)
    (closed : ∀ chain, integralAngular (boundary chain) = 0)
    {cut horizon : Cycle} (homologous : ∃ chain, cut - horizon = boundary chain)
    (horizon_integral : integralAngular horizon = 4 * Real.pi) :
    integralAngular cut = 4 * Real.pi := by
  obtain ⟨chain, hchain⟩ := homologous
  rw [← horizon_integral, ← sub_eq_zero, ← map_sub, hchain, closed]

/-- A smooth enclosing cut supplies these measure and angular-projection data.
The signed integral encodes degree one, including for disconnected cuts. -/
structure ComparisonData {Surface : Type*} [MeasurableSpace Surface]
    (R : ℝ) (area : Measure Surface) where
  radius : Surface → ℝ
  jacobian : Surface → ℝ
  outside : ∀ x, R ≤ radius x
  jacobian_bound : ∀ x, |jacobian x| ≤ 1 / (radius x)^2
  integrable : Integrable jacobian area
  degree_one : (∫ x, jacobian x ∂area) = 4 * Real.pi

/-- Assemble the data from the warped metric on the exterior slice and the
Stokes pairing for an oriented enclosing cut. -/
def comparisonDataOfFrames {Surface Cycle Chain : Type*} [MeasurableSpace Surface]
    [AddCommGroup Cycle] [AddCommGroup Chain] (area : Measure Surface)
    {R : ℝ} (hR : 0 < R) (radius : Surface → ℝ) (hr : ∀ x, R ≤ radius x)
    (u v : Surface → ℝ × ℝ) (radialSqU radialSqV : Surface → ℝ)
    (hu : ∀ x, 0 ≤ radialSqU x) (hv : ∀ x, 0 ≤ radialSqV x)
    (unitU : ∀ x, radialSqU x + (radius x)^2 * angularNormSq (u x) = 1)
    (unitV : ∀ x, radialSqV x + (radius x)^2 * angularNormSq (v x) = 1)
    (integrable : Integrable (fun x => angularDet (u x) (v x)) area)
    (boundary : Chain →+ Cycle) (integralAngular : Cycle →+ ℝ)
    (closed : ∀ chain, integralAngular (boundary chain) = 0)
    (cut horizon : Cycle) (homologous : ∃ chain, cut - horizon = boundary chain)
    (horizon_integral : integralAngular horizon = 4 * Real.pi)
    (identify_integral : (∫ x, angularDet (u x) (v x) ∂area) = integralAngular cut) :
    ComparisonData R area where
  radius := radius
  jacobian x := angularDet (u x) (v x)
  outside := hr
  jacobian_bound x :=
    projection_jacobian_bound (hR.trans_le (hr x)) (u x) (v x) (hu x) (hv x) (unitU x) (unitV x)
  integrable := integrable
  degree_one := identify_integral.trans
    (angular_integral_of_homology boundary integralAngular closed homologous horizon_integral)

def lightsheet (v₀ : ℝ) : Set UV :=
  frontier (interior (outerDomain v₀)) \ physicalRadialPast v₀

/-- The horizon generalized entropy uses the restriction to the modeled
future boundary of the outer domain. -/
def mixedHorizonEntropy (G M v₀ : ℝ) : ℝ :=
  genEntropy G (horizonArea G M) (restrictedEntropy (lightsheet v₀) (1 / 2))

/-- Both areas are compared using the entropy of the same matter state
restricted to their own nonempty light sheets. -/
theorem restricted_lightsheet_minimality {Surface Space : Type*} [MeasurableSpace Surface]
    {G M v₀ p : ℝ} (hG : 0 < G) (hM : 0 < M) (h₀ : 0 < v₀) (h₂ : v₀ < 2)
    (area : Measure Surface) [IsFiniteMeasure area]
    (comparison : ComparisonData (horizonRadius G M) area)
    {comparisonLight : Set Space} (hLight : comparisonLight.Nonempty) :
    genEntropy G (horizonArea G M) (restrictedEntropy (lightsheet v₀) p) ≤
      genEntropy G (area.real Set.univ) (restrictedEntropy comparisonLight p) := by
  have hcut : (lightsheet v₀).Nonempty :=
    ⟨(0, v₀), (mem_physical_lightsheet h₀.le h₂ (0, v₀)).2 ⟨rfl, le_rfl⟩⟩
  have hHorizon := nonempty_restriction_entropy hcut p
  have hExterior := nonempty_restriction_entropy hLight p
  rw [hHorizon, hExterior]
  exact horizon_minimality_of_projection area hG hM
    comparison.radius comparison.jacobian comparison.outside
    comparison.jacobian_bound comparison.integrable comparison.degree_one (binaryEntropy p)

/-- The parts of the counterexample supplied by the coordinate model, the
comparison measure, and the (allowed) uniform two-sector state. -/
structure Counterexample (G M v₀ : ℝ) : Prop where
  vacuum_metric : ∀ (r theta : ℝ), r ≠ 0 → Real.sin theta ≠ 0 → ∀ i j : Fin 4,
    efRicci (1 - horizonRadius G M / r) (horizonRadius G M / r^2)
      (-2 * horizonRadius G M / r^3) r (Real.sin theta) (Real.cos theta) i j = 0
  on_lightsheet : (0, v₀) ∈ lightsheet v₀
  matter_entropy : restrictedEntropy (lightsheet v₀) (1 / 2) = Real.log 2
  quantum_expansions : ∀ {Vertex : Type} {t : ℝ} {rOut rIn : ℝ → ℝ}
    {outCuts inCuts : ℝ → Set Vertex},
    rOut t = horizonRadius G M → rIn t = horizonRadius G M →
    HasDerivAt rOut (outgoingNormal (horizonRadius G M) (horizonRadius G M)).2 t →
    HasDerivAt rIn ingoingNormal.2 t →
    (∀ᶠ s in 𝓝 t, (outCuts s).Nonempty) → (∀ᶠ s in 𝓝 t, (inCuts s).Nonempty) →
    radialQuantumExpansion G rOut (fun s => restrictedEntropy (outCuts s) (1 / 2)) t = 0 ∧
      radialQuantumExpansion G rIn (fun s => restrictedEntropy (inCuts s) (1 / 2)) t < 0
  exterior_minimal : ∀ {Surface Space : Type} [MeasurableSpace Surface]
    (area : Measure Surface) [IsFiniteMeasure area],
    ComparisonData (horizonRadius G M) area →
    ∀ {comparisonLight : Set Space}, comparisonLight.Nonempty →
    mixedHorizonEntropy G M v₀ ≤
      genEntropy G (area.real Set.univ) (restrictedEntropy comparisonLight (1 / 2))

  adm_limit : Tendsto (admSurfaceMass G (horizonRadius G M)) atTop (𝓝 M)
  exact_gap : 4 * Real.pi * G * M^2 - mixedHorizonEntropy G M v₀ = -Real.log 2
  violates : M < Real.sqrt (mixedHorizonEntropy G M v₀ / (4 * Real.pi * G))

theorem two_sector_counterexample {G M v₀ : ℝ}
    (hG : 0 < G) (hM : 0 < M) (h₀ : 0 < v₀) (h₂ : v₀ < 2) :
    Counterexample G M v₀ := by
  have hR : 0 < horizonRadius G M := by
    unfold horizonRadius
    positivity
  have hcut : (0, v₀) ∈ lightsheet v₀ :=
    (mem_physical_lightsheet h₀.le h₂ (0, v₀)).2 ⟨rfl, le_rfl⟩
  have hEntropy := nonempty_restriction_entropy ⟨(0, v₀), hcut⟩ (1 / 2)
  have hViolation := mixed_sector_counterexample (M := M) hG
  refine ⟨?_, hcut, hEntropy.trans binaryEntropy_half, ?_, ?_, adm_mass_at_infinity hG hM,
    ?_, ?_⟩
  · intro r theta hr htheta i j
    exact efSchwarzschild_vacuum (horizonRadius G M) hr htheta i j
  · intro Vertex t rOut rIn outCuts inCuts hOutRadius hInRadius hOut hIn hOutCuts hInCuts
    exact horizon_restricted_expansions hG hR hOutRadius hInRadius hOut hIn hOutCuts hInCuts
  · intro Surface Space _ area _ comparison comparisonLight hLight
    exact restricted_lightsheet_minimality hG hM h₀ h₂ area comparison hLight
  · simpa only [mixedHorizonEntropy, hEntropy] using hViolation.1
  · simpa only [mixedHorizonEntropy, hEntropy] using hViolation.2

#print axioms QuantumPenrose.two_sector_counterexample

#print axioms QuantumPenrose.mixed_sector_counterexample
#print axioms QuantumPenrose.mem_futureBoundary_iff
#print axioms QuantumPenrose.area_ge_of_projection
#print axioms QuantumPenrose.radial_quantum_expansion
#print axioms QuantumPenrose.adm_mass_at_infinity

section KruskalChart

def kruskalRadiusForward (y : ℝ) : ℝ := (y - 1) * Real.exp y

theorem kruskalRadiusForward_deriv (y : ℝ) :
    HasDerivAt kruskalRadiusForward (y * Real.exp y) y := by
  have h := ((hasDerivAt_id y).sub_const 1).mul (Real.hasDerivAt_exp y)
  change HasDerivAt (fun x : ℝ => (x - 1) * Real.exp x)
    (1 * Real.exp y + (y - 1) * Real.exp y) y at h
  have heq : 1 * Real.exp y + (y - 1) * Real.exp y = y * Real.exp y := by ring
  rw [heq] at h
  exact h

theorem kruskalRadiusForward_strictMono : StrictMonoOn kruskalRadiusForward (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · exact (fun y _ => (kruskalRadiusForward_deriv y).continuousAt.continuousWithinAt)
  · intro y hy
    rw [(kruskalRadiusForward_deriv y).deriv]
    have hypos : 0 < y := by simpa only [interior_Ici, mem_Ioi] using hy
    positivity

theorem kruskalRadiusForward_exists {q : ℝ} (hq : -1 < q) :
    ∃ y : ℝ, 0 < y ∧ kruskalRadiusForward y = q := by
  let b := max 0 q + 1
  have hb₁ : 1 ≤ b := by dsimp [b]; linarith [le_max_left (0 : ℝ) q]
  have hb₀ : 0 ≤ b := zero_le_one.trans hb₁
  have hqb : q ≤ b - 1 := by dsimp [b]; linarith [le_max_right (0 : ℝ) q]
  have hexp : 1 ≤ Real.exp b := by simpa using (Real.exp_le_exp.2 hb₀)
  have hupper : q ≤ kruskalRadiusForward b := by
    calc
      q ≤ b - 1 := hqb
      _ = (b - 1) * 1 := (mul_one _).symm
      _ ≤ kruskalRadiusForward b := mul_le_mul_of_nonneg_left hexp (sub_nonneg.mpr hb₁)
  have hzero : kruskalRadiusForward 0 = -1 := by simp [kruskalRadiusForward]
  have hcont : ContinuousOn kruskalRadiusForward (Icc 0 b) :=
    fun y _ => (kruskalRadiusForward_deriv y).continuousAt.continuousWithinAt
  have hmem : q ∈ Icc (kruskalRadiusForward 0) (kruskalRadiusForward b) :=
    ⟨hzero ▸ hq.le, hupper⟩
  obtain ⟨y, hy, heq⟩ := intermediate_value_Icc hb₀ hcont hmem
  refine ⟨y, lt_of_le_of_ne hy.1 ?_, heq⟩
  exact fun h => hq.ne (by rw [← heq, ← h, hzero])

private def kruskalRadiusForwardPos (y : Ioi (0 : ℝ)) : Ioi (-1 : ℝ) :=
  ⟨kruskalRadiusForward y, by
    have hy : kruskalRadiusForward 0 < kruskalRadiusForward y :=
      kruskalRadiusForward_strictMono (by simp) (show (y : ℝ) ∈ Ici (0 : ℝ) from (show 0 < (y : ℝ) from y.property).le) y.property
    simpa [kruskalRadiusForward] using hy⟩

private theorem kruskalRadiusForwardPos_strictMono :
    StrictMono kruskalRadiusForwardPos :=
  fun x y h => kruskalRadiusForward_strictMono (show (x : ℝ) ∈ Ici (0 : ℝ) from (show 0 < (x : ℝ) from x.property).le) (show (y : ℝ) ∈ Ici (0 : ℝ) from (show 0 < (y : ℝ) from y.property).le) h

def kruskalRadiusOrderIso : Ioi (0 : ℝ) ≃o Ioi (-1 : ℝ) where
  toEquiv := Equiv.ofBijective kruskalRadiusForwardPos
    ⟨kruskalRadiusForwardPos_strictMono.injective, fun q => by
      obtain ⟨y, hy, heq⟩ := kruskalRadiusForward_exists q.property
      exact ⟨⟨y, hy⟩, Subtype.ext heq⟩⟩
  map_rel_iff' := kruskalRadiusForwardPos_strictMono.le_iff_le

def kruskalScaledRadius (q : ℝ) : ℝ :=
  if h : -1 < q then (kruskalRadiusOrderIso.symm ⟨q, h⟩).val else 0

theorem kruskalScaledRadius_pos {q : ℝ} (hq : -1 < q) : 0 < kruskalScaledRadius q := by
  rw [kruskalScaledRadius, dite_eq_left hq]
  exact (kruskalRadiusOrderIso.symm ⟨q, hq⟩).property

theorem kruskalScaledRadius_spec {q : ℝ} (hq : -1 < q) :
    kruskalRadiusForward (kruskalScaledRadius q) = q := by
  rw [kruskalScaledRadius, dite_eq_left hq]
  exact congrArg Subtype.val (kruskalRadiusOrderIso.apply_symm_apply ⟨q, hq⟩)

theorem kruskalScaledRadius_continuousOn : ContinuousOn kruskalScaledRadius (Ioi (-1 : ℝ)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert continuous_subtype_val.comp kruskalRadiusOrderIso.symm.continuous using 1
  funext q
  exact dite_eq_left q.property

theorem kruskalScaledRadius_deriv {q : ℝ} (hq : -1 < q) :
    HasDerivAt kruskalScaledRadius ((kruskalScaledRadius q * Real.exp (kruskalScaledRadius q))⁻¹) q := by
  have hnear : ∀ᶠ s in 𝓝 q, -1 < s := isOpen_Ioi.mem_nhds hq
  exact HasDerivAt.of_local_left_inverse
    ((kruskalScaledRadius_continuousOn q hq).continuousAt hnear)
    (kruskalRadiusForward_deriv _)
    (mul_ne_zero (kruskalScaledRadius_pos hq).ne' (Real.exp_ne_zero _))
    (hnear.mono fun _ hs => kruskalScaledRadius_spec hs)

/-- The positive area radius on the regular Kruskal domain, obtained by inversion. -/
def kruskalAreaRadius (R U V : ℝ) : ℝ := R * kruskalScaledRadius (-(U * V))

theorem kruskalAreaRadius_pos {R U V : ℝ} (hR : 0 < R) (hUV : U * V < 1) :
    0 < kruskalAreaRadius R U V :=
  mul_pos hR (kruskalScaledRadius_pos (by linarith))

theorem kruskalAreaRadius_spec {R U V : ℝ} (hR : 0 < R) (hUV : U * V < 1) :
    kruskalRadiusForward (kruskalAreaRadius R U V / R) = -(U * V) := by
  unfold kruskalAreaRadius
  rw [mul_comm, mul_div_cancel_right₀ _ hR.ne']
  exact kruskalScaledRadius_spec (by linarith)

theorem kruskalAreaRadius_along {R t dU dV : ℝ} {U V : ℝ → ℝ}
    (hUV : U t * V t < 1) (hU : HasDerivAt U dU t) (hV : HasDerivAt V dV t) :
    let y := kruskalScaledRadius (-(U t * V t))
    HasDerivAt (fun s => kruskalAreaRadius R (U s) (V s))
      (R * ((y * Real.exp y)⁻¹ * -(dU * V t + U t * dV))) t := by
  have hq : -1 < -(U t * V t) := by linarith
  exact ((kruskalScaledRadius_deriv hq).comp t (HasDerivAt.neg (hU.mul hV))).const_mul R

def kruskalConformalFactor (R y : ℝ) : ℝ := 4 * R^2 / (y * Real.exp y)

theorem kruskalConformalFactor_pos {R y : ℝ} (hR : 0 < R) (hy : 0 < y) :
    0 < kruskalConformalFactor R y := by
  unfold kruskalConformalFactor
  positivity

theorem efAdvancedTime_along {R t dV : ℝ} {V : ℝ → ℝ}
    (hV₀ : 0 < V t) (hV : HasDerivAt V dV t) :
    HasDerivAt (fun s => 2 * R * Real.log (V s)) (2 * R * (dV / V t)) t := by
  exact (hV.log hV₀.ne').const_mul (2 * R)

/-- Pullback of the radial Eddington--Finkelstein metric by the Kruskal transition. -/
theorem ef_radial_metric_in_kruskal {R y U V : ℝ} (hy : 0 < y) (hV : V ≠ 0)
    (hcoord : kruskalRadiusForward y = -(U * V)) (a b : ℝ × ℝ) :
    let dv (w : ℝ × ℝ) := 2 * R * (w.2 / V)
    let dr (w : ℝ × ℝ) := R * ((y * Real.exp y)⁻¹ * -(w.1 * V + U * w.2));
    -(1 - 1 / y) * dv a * dv b + dv a * dr b + dr a * dv b =
      -(kruskalConformalFactor R y / 2) * (a.1 * b.2 + a.2 * b.1) := by
  dsimp only
  unfold kruskalConformalFactor
  unfold kruskalRadiusForward at hcoord
  field_simp [hy.ne', hV, Real.exp_ne_zero y]
  linear_combination -8 * R^2 * a.2 * b.2 * hcoord

end KruskalChart

section KruskalSmooth

private theorem kruskalRadiusForward_gt_neg_one {y : ℝ} (hy : 0 < y) :
    -1 < kruskalRadiusForward y := by
  have h := kruskalRadiusForward_strictMono (a := 0) (b := y) (by simp) (show 0 ≤ y from hy.le) hy
  simpa [kruskalRadiusForward] using h

def kruskalRadiusPartialHomeomorph : OpenPartialHomeomorph ℝ ℝ where
  toFun := kruskalRadiusForward
  invFun := kruskalScaledRadius
  source := Ioi 0
  target := Ioi (-1)
  map_source' := fun _ hy => kruskalRadiusForward_gt_neg_one hy
  map_target' := fun _ hq => kruskalScaledRadius_pos hq
  left_inv' := by
    intro y hy
    have hq := kruskalRadiusForward_gt_neg_one hy
    exact kruskalRadiusForward_strictMono.injOn
      (show 0 ≤ kruskalScaledRadius (kruskalRadiusForward y) from (kruskalScaledRadius_pos hq).le)
      (show 0 ≤ y from (show 0 < y from hy).le)
      (kruskalScaledRadius_spec hq)
  right_inv' := fun _ hq => kruskalScaledRadius_spec hq
  continuousOn_toFun := fun y _ => (kruskalRadiusForward_deriv y).continuousAt.continuousWithinAt
  continuousOn_invFun := kruskalScaledRadius_continuousOn
  open_source := isOpen_Ioi
  open_target := isOpen_Ioi

theorem kruskalRadiusForward_contDiff {n : WithTop ENat} : ContDiff ℝ n kruskalRadiusForward := by
  unfold kruskalRadiusForward
  exact (contDiff_id.sub contDiff_const).mul Real.contDiff_exp

theorem kruskalScaledRadius_smoothAt {n : WithTop ENat} {q : ℝ} (hq : -1 < q) :
    ContDiffAt ℝ n kruskalScaledRadius q :=
  kruskalRadiusPartialHomeomorph.contDiffAt_symm_deriv
    (mul_ne_zero (kruskalScaledRadius_pos hq).ne' (Real.exp_ne_zero _)) hq
    (kruskalRadiusForward_deriv _) kruskalRadiusForward_contDiff.contDiffAt

theorem kruskalAreaRadius_smoothAt {n : WithTop ENat} (R : ℝ) {p : ℝ × ℝ} (hp : p.1 * p.2 < 1) :
    ContDiffAt ℝ n (fun x : ℝ × ℝ => kruskalAreaRadius R x.1 x.2) p := by
  have hq : -1 < -(p.1 * p.2) := by linarith
  have hg : ContDiffAt ℝ n (fun x : ℝ × ℝ => -(x.1 * x.2)) p :=
    (contDiff_fst.contDiffAt.mul contDiff_snd.contDiffAt).neg
  have hY : ContDiffAt ℝ n (fun x : ℝ × ℝ => kruskalScaledRadius (-(x.1 * x.2))) p := by
    exact (kruskalScaledRadius_smoothAt (n := n) hq).fun_comp p hg
  exact contDiffAt_const.mul hY

theorem kruskalConformalFactor_smoothAt {n : WithTop ENat} (R : ℝ) {p : ℝ × ℝ} (hp : p.1 * p.2 < 1) :
    ContDiffAt ℝ n (fun x : ℝ × ℝ =>
      kruskalConformalFactor R (kruskalScaledRadius (-(x.1 * x.2)))) p := by
  have hq : -1 < -(p.1 * p.2) := by linarith
  have hg : ContDiffAt ℝ n (fun x : ℝ × ℝ => -(x.1 * x.2)) p :=
    (contDiff_fst.contDiffAt.mul contDiff_snd.contDiffAt).neg
  have hY : ContDiffAt ℝ n (fun x : ℝ × ℝ => kruskalScaledRadius (-(x.1 * x.2))) p := by
    exact (kruskalScaledRadius_smoothAt (n := n) hq).fun_comp p hg
  have hExp : ContDiffAt ℝ n (fun x : ℝ × ℝ => Real.exp (kruskalScaledRadius (-(x.1 * x.2)))) p := by
    exact (Real.contDiff_exp (n := n)).contDiffAt.fun_comp p hY
  exact contDiffAt_const.div (hY.mul hExp)
    (mul_ne_zero (kruskalScaledRadius_pos hq).ne' (Real.exp_ne_zero _))

end KruskalSmooth

section KruskalChronology

abbrev AngularVector := EuclideanSpace ℝ (Fin 3)
abbrev RoundSphere := ↥(Metric.sphere (0 : AngularVector) 1)

/-- Regular Kruskal null coordinates together with the actual unit sphere. -/
abbrev KruskalPoint := ↥physicalRegion × RoundSphere

def nullCoordinates (x : KruskalPoint) : UV := x.1.val

def kruskalSquare (R U V dU dV : ℝ) (angular : AngularVector) : ℝ :=
  -kruskalConformalFactor R (kruskalScaledRadius (-(U * V))) * dU * dV +
    (kruskalAreaRadius R U V)^2 * ‖angular‖^2

/-- Future-directed timelike paths for the four-dimensional warped metric in
Kruskal coordinates, with the angular path valued in the unit sphere. -/
structure KruskalTimelikePath (R : ℝ) (x y : KruskalPoint) where
  u : ℝ → ℝ
  v : ℝ → ℝ
  angle : ℝ → AngularVector
  u_continuous : ContinuousOn u (Icc 0 1)
  v_continuous : ContinuousOn v (Icc 0 1)
  angle_continuous : ContinuousOn angle (Icc 0 1)
  start_null : (u 0, v 0) = nullCoordinates x
  end_null : (u 1, v 1) = nullCoordinates y
  start_angle : angle 0 = x.2.val
  end_angle : angle 1 = y.2.val
  regular : ∀ t ∈ Icc 0 1, u t * v t < 1
  on_sphere : ∀ t ∈ Icc 0 1, angle t ∈ Metric.sphere (0 : AngularVector) 1
  timelike : ∀ t ∈ Ioo 0 1, ∃ (du dv : ℝ) (dangle : AngularVector),
    HasDerivAt u du t ∧ HasDerivAt v dv t ∧ HasDerivAt angle dangle t ∧
    0 < du + dv ∧ kruskalSquare R (u t) (v t) du dv dangle < 0

def inKruskalTimelikeFuture (R : ℝ) (x y : KruskalPoint) : Prop :=
  Nonempty (KruskalTimelikePath R x y)

theorem kruskal_timelike_components {s angular du dv : ℝ} (hs : 0 < s)
    (hangular : 0 ≤ angular) (hfuture : 0 < du + dv)
    (htime : -s * du * dv + angular < 0) : 0 < du ∧ 0 < dv := by
  have hp : 0 < du * dv := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hs.le h]
  constructor
  · by_contra! hu
    have hv : 0 < dv := by linarith
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hu hv.le)) hp
  · by_contra! hv
    have hu : 0 < du := by linarith
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hu.le hv)) hp

theorem kruskalSquare_future_components {R U V du dv : ℝ} {dangle : AngularVector}
    (hR : 0 < R) (hUV : U * V < 1) (hfuture : 0 < du + dv)
    (htime : kruskalSquare R U V du dv dangle < 0) : 0 < du ∧ 0 < dv := by
  have hq : -1 < -(U * V) := by linarith
  exact kruskal_timelike_components (kruskalConformalFactor_pos hR (kruskalScaledRadius_pos hq))
    (by positivity) hfuture htime

theorem timelike_null_coordinates_strict {R : ℝ} (hR : 0 < R) {x y : KruskalPoint}
    (h : inKruskalTimelikeFuture R x y) :
    (nullCoordinates x).1 < (nullCoordinates y).1 ∧
      (nullCoordinates x).2 < (nullCoordinates y).2 := by
  obtain ⟨p⟩ := h
  have hpos (t : ℝ) (ht : t ∈ interior (Icc (0 : ℝ) 1)) :
      0 < deriv p.u t ∧ 0 < deriv p.v t := by
    have hti : t ∈ Ioo (0 : ℝ) 1 := by simpa only [interior_Icc] using ht
    obtain ⟨du, dv, dw, hu, hv, _, hsum, hsquare⟩ := p.timelike t hti
    rw [hu.deriv, hv.deriv]
    exact kruskalSquare_future_components hR (p.regular t (Ioo_subset_Icc_self hti)) hsum hsquare
  have hu := strictMonoOn_of_deriv_pos (convex_Icc 0 1) p.u_continuous (fun t ht => (hpos t ht).1)
  have hv := strictMonoOn_of_deriv_pos (convex_Icc 0 1) p.v_continuous (fun t ht => (hpos t ht).2)
  have h01 : (0 : ℝ) < 1 := zero_lt_one
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, h01.le⟩
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨h01.le, le_rfl⟩
  exact ⟨by simpa only [← p.start_null, ← p.end_null] using hu h0 h1 h01,
    by simpa only [← p.start_null, ← p.end_null] using hv h0 h1 h01⟩

private def affineCoordinate (a b t : ℝ) : ℝ := a + t * (b - a)

private theorem affineCoordinate_derivative (a b t : ℝ) :
    HasDerivAt (affineCoordinate a b) (b - a) t := by
  have h := HasDerivAt.add (hasDerivAt_const t a) ((hasDerivAt_id t).mul_const (b - a))
  change HasDerivAt (affineCoordinate a b) (0 + 1 * (b - a)) t at h
  simpa only [one_mul, zero_add] using h

theorem radial_timelike_in_right_wedge {R : ℝ} (hR : 0 < R) (x y : KruskalPoint)
    (hAngle : x.2 = y.2)
    (hU : (nullCoordinates x).1 < (nullCoordinates y).1)
    (hV : (nullCoordinates x).2 < (nullCoordinates y).2)
    (hu : (nullCoordinates y).1 ≤ 0) (hv : 0 ≤ (nullCoordinates x).2) :
    inKruskalTimelikeFuture R x y := by
  let U₀ := (nullCoordinates x).1
  let U₁ := (nullCoordinates y).1
  let V₀ := (nullCoordinates x).2
  let V₁ := (nullCoordinates y).2
  have hregular (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      affineCoordinate U₀ U₁ t * affineCoordinate V₀ V₁ t < 1 := by
    have ht₀ : 0 ≤ t := ht.1
    have ht₁ : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hU₀ := hU.le.trans hu
    have hV₁ := hv.trans hV.le
    have hu' : affineCoordinate U₀ U₁ t ≤ 0 := by
      unfold affineCoordinate
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos ht₁ hU₀,
        mul_nonpos_of_nonneg_of_nonpos ht₀ hu]
    have hv' : 0 ≤ affineCoordinate V₀ V₁ t := by
      unfold affineCoordinate
      nlinarith only [mul_nonneg ht₁ hv, mul_nonneg ht₀ hV₁]
    exact (mul_nonpos_of_nonpos_of_nonneg hu' hv').trans_lt zero_lt_one
  refine ⟨{ u := affineCoordinate U₀ U₁, v := affineCoordinate V₀ V₁, angle := fun _ => x.2.val
            u_continuous := fun t _ =>
              (affineCoordinate_derivative _ _ t).continuousAt.continuousWithinAt
            v_continuous := fun t _ =>
              (affineCoordinate_derivative _ _ t).continuousAt.continuousWithinAt
            angle_continuous := continuous_const.continuousOn
            start_null := by simp [affineCoordinate, U₀, V₀]
            end_null := by simp [affineCoordinate, U₁, V₁]
            start_angle := rfl
            end_angle := congrArg Subtype.val hAngle
            regular := hregular
            on_sphere := fun _ _ => x.2.property
            timelike := ?_ }⟩
  intro t ht
  have huv := hregular t (Ioo_subset_Icc_self ht)
  have hUp : 0 < U₁ - U₀ := sub_pos.mpr hU
  have hVp : 0 < V₁ - V₀ := sub_pos.mpr hV
  have hscale : 0 < kruskalConformalFactor R
      (kruskalScaledRadius (-(affineCoordinate U₀ U₁ t * affineCoordinate V₀ V₁ t))) :=
    kruskalConformalFactor_pos hR (kruskalScaledRadius_pos (by linarith))
  refine ⟨U₁ - U₀, V₁ - V₀, 0, affineCoordinate_derivative _ _ _, affineCoordinate_derivative _ _ _,
    hasDerivAt_const t _, add_pos hUp hVp, ?_⟩
  simpa only [kruskalSquare, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero]
    using mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hscale) hUp) hVp

def fourDimensionalOuterWedge (v₀ : ℝ) : Set KruskalPoint :=
  nullCoordinates ⁻¹' outerWedge v₀

def chronologicalPast (R : ℝ) (s : Set KruskalPoint) : Set KruskalPoint :=
  {x | ∃ y ∈ s, inKruskalTimelikeFuture R x y}

theorem nullCoordinates_open : IsOpenMap nullCoordinates := by
  have hreg : IsOpen physicalRegion := isOpen_lt (continuous_fst.mul continuous_snd) continuous_const
  exact hreg.isOpenMap_subtype_val.comp isOpenMap_fst

theorem nullCoordinates_continuous : Continuous nullCoordinates :=
  continuous_subtype_val.comp continuous_fst

theorem mem_fourDimensionalOuterWedge_frontier (v₀ : ℝ) (p : KruskalPoint) :
    p ∈ frontier (fourDimensionalOuterWedge v₀) ↔
      ((nullCoordinates p).1 ≤ 0 ∧ v₀ ≤ (nullCoordinates p).2) ∧
        ¬ ((nullCoordinates p).1 < 0 ∧ v₀ < (nullCoordinates p).2) := by
  unfold fourDimensionalOuterWedge
  rw [← nullCoordinates_open.preimage_frontier_eq_frontier_preimage nullCoordinates_continuous]
  have hopen : IsOpen (outerWedge v₀) := isOpen_Iio.prod isOpen_Ioi
  rw [frontier, hopen.interior_eq]
  change (nullCoordinates p ∈ closure (outerWedge v₀) ∧ nullCoordinates p ∉ outerWedge v₀) ↔ _
  rw [mem_closure_outerWedge]
  rfl

theorem mem_wedge_chronologicalPast {R v₀ : ℝ} (hR : 0 < R) (h₀ : 0 ≤ v₀)
    {p : KruskalPoint} (hp : v₀ ≤ (nullCoordinates p).2) :
    p ∈ chronologicalPast R (fourDimensionalOuterWedge v₀) ↔ (nullCoordinates p).1 < 0 := by
  constructor
  · rintro ⟨q, hq, htimelike⟩
    exact (timelike_null_coordinates_strict hR htimelike).1.trans hq.1
  · intro hu
    let u := (nullCoordinates p).1 / 2
    let v := max (nullCoordinates p).2 v₀ + 1
    have huu : u < 0 := by dsimp [u]; linarith
    have hvv : v₀ < v := by dsimp [v]; linarith [le_max_right (nullCoordinates p).2 v₀]
    let q : KruskalPoint :=
      (⟨(u, v), (mul_nonpos_of_nonpos_of_nonneg huu.le (h₀.trans hvv.le)).trans_lt zero_lt_one⟩, p.2)
    refine ⟨q, ⟨huu, hvv⟩, radial_timelike_in_right_wedge hR p q rfl ?_ ?_ huu.le (h₀.trans hp)⟩
    · change (nullCoordinates p).1 < (nullCoordinates p).1 / 2
      linarith
    · change (nullCoordinates p).2 < max (nullCoordinates p).2 v₀ + 1
      linarith [le_max_left (nullCoordinates p).2 v₀]

/-- The future boundary computed using all four coordinates and the
chronological past of the warped metric. -/
theorem mem_four_dimensional_future_wedge_boundary {R v₀ : ℝ}
    (hR : 0 < R) (h₀ : 0 ≤ v₀) (p : KruskalPoint) :
    p ∈ frontier (fourDimensionalOuterWedge v₀) \
      chronologicalPast R (fourDimensionalOuterWedge v₀) ↔
        (nullCoordinates p).1 = 0 ∧ v₀ ≤ (nullCoordinates p).2 := by
  constructor
  · rintro ⟨hf, hpast⟩
    obtain ⟨⟨hu, hv⟩, _⟩ := (mem_fourDimensionalOuterWedge_frontier v₀ p).1 hf
    have hn := fun h => hpast ((mem_wedge_chronologicalPast hR h₀ hv).2 h)
    exact ⟨le_antisymm hu (le_of_not_gt hn), hv⟩
  · rintro ⟨hu, hv⟩
    have hz : ¬ (nullCoordinates p).1 < 0 := by rw [hu]; exact lt_irrefl 0
    exact ⟨(mem_fourDimensionalOuterWedge_frontier v₀ p).2 ⟨⟨hu.le, hv⟩, fun h => hz h.1⟩,
      fun h => hz ((mem_wedge_chronologicalPast hR h₀ hv).1 h)⟩

end KruskalChronology

section ContinuumMatter

open Matrix Topology
open scoped ComplexOrder

/-- The continuum configurations of the discrete-target theory. -/
abbrev ContinuumConfiguration (X : Type*) [TopologicalSpace X] := LocallyConstant X Bool

def continuumConfigurationsEquiv {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (root : X) : ContinuumConfiguration X ≃ Bool where
  toFun f := f root
  invFun := LocallyConstant.const X
  left_inv f := (f.eq_const root).symm
  right_inv _ := rfl

/-- The configurations registered in a region are restrictions of global
fields. This retains the agreement between different components of a cut. -/
def continuumRestriction {X : Type*} [TopologicalSpace X] (region : Set X) :
    ContinuumConfiguration X → region → Bool :=
  fun f x => f x

def regionLabelEquiv {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {region : Set X} (hne : region.Nonempty) :
    Bool ≃ Set.range (continuumRestriction region) := by
  let observe (b : Bool) : Set.range (continuumRestriction region) :=
    ⟨fun _ => b, ⟨LocallyConstant.const X b, rfl⟩⟩
  refine Equiv.ofBijective observe ⟨?_, ?_⟩
  · intro a b h
    obtain ⟨x, hx⟩ := hne
    exact congrFun (congrArg Subtype.val h) ⟨x, hx⟩
  · rintro ⟨g, f, rfl⟩
    obtain ⟨x, _⟩ := hne
    refine ⟨f x, Subtype.ext ?_⟩
    funext y
    exact f.apply_eq_of_preconnectedSpace x y

/-- The continuum state restricted by pullback to the two local outcomes. -/
def continuumRegionExpectation {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {region : Set X} (hne : region.Nonempty) (p : ℝ)
    (observable : Set.range (continuumRestriction region) → ℂ) : ℂ :=
  ∑ b : Bool, (sectorWeight p b : ℂ) * observable (regionLabelEquiv hne b)

def labelProjection {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {region : Set X} (hne : region.Nonempty) (b : Bool) :
    Set.range (continuumRestriction region) → ℂ :=
  fun x => if (regionLabelEquiv hne).symm x = b then 1 else 0

theorem continuum_label_probability {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {region : Set X} (hne : region.Nonempty) (p : ℝ) (b : Bool) :
    continuumRegionExpectation hne p (labelProjection hne b) = (sectorWeight p b : ℂ) := by
  cases b <;> simp [continuumRegionExpectation, labelProjection]

/-- The density matrix of a diagonal state expressed in the label basis. -/
def twoSectorDensity (p : ℝ) : Matrix Bool Bool ℂ :=
  diagonal (fun b => (sectorWeight p b : ℂ))

theorem twoSectorDensity_posSemidef {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    (twoSectorDensity p).PosSemidef := by
  rw [twoSectorDensity, posSemidef_diagonal_iff]
  intro b
  cases b
  · exact Complex.zero_le_real.mpr h₀
  · exact Complex.zero_le_real.mpr (sub_nonneg.mpr h₁)

theorem twoSectorDensity_trace (p : ℝ) : trace (twoSectorDensity p) = 1 := by
  simp [twoSectorDensity, sectorWeight]

/-- A joint state with the same global sector label on both nonempty pieces. -/
def jointSectorDensity (p : ℝ) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  diagonal (fun a => if a.1 = a.2 then (sectorWeight p a.1 : ℂ) else 0)

def traceOutComplement {A B : Type*} [Fintype B] (rho : Matrix (A × B) (A × B) ℂ) :
    Matrix A A ℂ :=
  fun i j => ∑ k : B, rho (i, k) (j, k)

theorem jointSectorDensity_partialTrace (p : ℝ) :
    traceOutComplement (jointSectorDensity p) = twoSectorDensity p := by
  ext i j
  cases i <;> cases j <;>
    simp [traceOutComplement, jointSectorDensity, twoSectorDensity]

/-- Square matrix realization of the real diagonal algebra. -/
private def diagonalWeights {n : Type*} [Fintype n] [DecidableEq n] :
    (n → ℝ) →⋆ₐ[ℝ] Matrix n n ℂ where
  toFun v := diagonal fun i => (v i : ℂ)
  map_zero' := by simp
  map_one' := by simp
  map_add' v w := by
    simp only [Pi.add_apply, Complex.ofReal_add, diagonal_add]
  map_mul' v w := by
    simp only [Pi.mul_apply, Complex.ofReal_mul, diagonal_mul_diagonal]
  commutes' r := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal, Matrix.algebraMap_matrix_apply, h]
  map_star' v := by
    rw [Matrix.star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1
    funext i
    change (v i : ℂ) = star (v i : ℂ)
    simp

/-- Use uniqueness of the continuous functional calculus with evaluation at
each diagonal entry. -/
theorem cfc_complex_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (f : ℝ → ℝ) (hf : Continuous f) (d : n → ℝ) :
    cfc f (diagonal (fun i => (d i : ℂ))) =
      diagonal (fun i => ((f (d i) : ℝ) : ℂ)) := by
  let A := diagonalWeights d
  have hA : IsSelfAdjoint A := (IsSelfAdjoint.all d).map diagonalWeights
  let node (i : n) : spectrum ℝ A :=
    ⟨d i, spectrum.of_algebraMap_mem ℂ (by
      change (algebraMap ℝ ℂ (d i)) ∈ spectrum ℂ (diagonal fun j => (d j : ℂ))
      rw [spectrum_diagonal]
      exact ⟨i, rfl⟩)⟩
  let ev : C(spectrum ℝ A, ℝ) →⋆ₐ[ℝ] (n → ℝ) :=
    { toFun := fun g i => g (node i)
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      commutes' := fun _ => rfl
      map_star' := fun _ => rfl }
  let phi := diagonalWeights.comp ev
  have hphi : Continuous phi := by
    change Continuous (fun g : C(spectrum ℝ A, ℝ) =>
      diagonal (fun i => (g (node i) : ℂ)))
    exact (continuous_pi (fun i =>
      Complex.continuous_ofReal.comp (continuous_eval_const (node i)))).matrix_diagonal
  have hId : phi (.restrict (spectrum ℝ A) (.id ℝ)) = A := rfl
  have hEq := cfcHom_eq_of_continuous_of_map_id hA phi hphi hId
  change cfc f A = _
  rw [cfc_apply f A hA hf.continuousOn, hEq]
  rfl


def sectorVonNeumannEntropy (p : ℝ) : ℝ :=
  (trace (cfc Real.negMulLog (twoSectorDensity p))).re

theorem sectorVonNeumannEntropy_eq (p : ℝ) :
    sectorVonNeumannEntropy p = -(p * Real.log p + (1 - p) * Real.log (1 - p)) := by
  unfold sectorVonNeumannEntropy twoSectorDensity
  rw [cfc_complex_diagonal Real.negMulLog Real.continuous_negMulLog]
  simp [sectorWeight, Real.negMulLog]
  ring

theorem reducedStateEntropy (p : ℝ) :
    (trace (cfc Real.negMulLog (traceOutComplement (jointSectorDensity p)))).re =
      -(p * Real.log p + (1 - p) * Real.log (1 - p)) := by
  rw [jointSectorDensity_partialTrace]
  exact sectorVonNeumannEntropy_eq p

end ContinuumMatter

section KruskalMatter

open Matrix Topology
open scoped ComplexOrder

theorem starConvex_kruskal_regular : StarConvex ℝ (0 : UV) physicalRegion := by
  intro p hp a b ha hb hab
  change p.1 * p.2 < 1 at hp
  simp only [smul_zero, zero_add]
  change (b * p.1) * (b * p.2) < 1
  have hb' : b ≤ 1 := by linarith
  have hsq : b^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hb') hb]
  by_cases h : 0 ≤ p.1 * p.2
  · nlinarith only [hp, mul_le_mul_of_nonneg_right hsq h]
  · nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) (le_of_not_ge h)]

instance kruskalRegular_preconnected : PreconnectedSpace (↥physicalRegion) :=
  isPreconnected_iff_preconnectedSpace.mp
    (starConvex_kruskal_regular.isPathConnected (by unfold physicalRegion; simp)).isConnected.isPreconnected

instance roundSphere_preconnected : PreconnectedSpace RoundSphere := by
  have hdim : 1 < Module.rank ℝ AngularVector := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  exact isPreconnected_iff_preconnectedSpace.mp
    (isConnected_sphere hdim (0 : AngularVector) (by norm_num : (0 : ℝ) ≤ 1)).isPreconnected

/-- The von Neumann entropy evaluated on the actual image of the restriction
map of the continuum locally constant configurations. -/
def continuumCutEntropy {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {region : Set X} (hne : region.Nonempty) (p : ℝ) : ℝ := by
  classical
  let e := regionLabelEquiv hne
  letI : Fintype (Set.range (continuumRestriction region)) := Fintype.ofEquiv Bool e
  let rho := diagonal (fun q => (sectorWeight p (e.symm q) : ℂ))
  exact (trace (cfc Real.negMulLog rho)).re

theorem continuumCutEntropy_eq {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {region : Set X} (hne : region.Nonempty) (p : ℝ) :
    continuumCutEntropy hne p = sectorVonNeumannEntropy p := by
  classical
  let _ : Fintype (Set.range (continuumRestriction region)) := Fintype.ofEquiv Bool (regionLabelEquiv hne)
  unfold continuumCutEntropy sectorVonNeumannEntropy twoSectorDensity
  dsimp only
  rw [cfc_complex_diagonal Real.negMulLog Real.continuous_negMulLog,
      cfc_complex_diagonal Real.negMulLog Real.continuous_negMulLog,
      trace_diagonal, trace_diagonal]
  congr 1
  exact (Equiv.sum_comp (regionLabelEquiv hne)
    (fun q => (Real.negMulLog (sectorWeight p ((regionLabelEquiv hne).symm q)) : ℂ))).symm.trans
      (Finset.sum_congr rfl fun b _ => by rw [Equiv.symm_apply_apply])

/-- Any family of nonempty restrictions of this topological state has the
same entropy, hence the cutoff limit on a nonempty continuum cut exists. -/
theorem continuumCutEntropy_cutoff_limit {X Index : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {region : Set X} (hne : region.Nonempty) (p : ℝ)
    {F : Filter Index} (cutoffs : Index → {Y : Set X // Y.Nonempty}) :
    Tendsto (fun d => continuumCutEntropy (cutoffs d).property p) F
      (𝓝 (continuumCutEntropy hne p)) := by
  simp only [continuumCutEntropy_eq]
  exact tendsto_const_nhds

def fourDimensionalWedgeLightsheet (R v₀ : ℝ) : Set KruskalPoint :=
  frontier (fourDimensionalOuterWedge v₀) \
    chronologicalPast R (fourDimensionalOuterWedge v₀)

theorem fourDimensionalWedgeLightsheet_nonempty {R v₀ : ℝ}
    (hR : 0 < R) (h₀ : 0 ≤ v₀) : (fourDimensionalWedgeLightsheet R v₀).Nonempty := by
  let p : KruskalPoint :=
    (⟨(0, v₀), by unfold physicalRegion; simp⟩,
     ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by
       simp⟩)
  exact ⟨p, (mem_four_dimensional_future_wedge_boundary hR h₀ p).2 ⟨rfl, le_rfl⟩⟩

theorem fourDimensionalWedgeLightsheet_entropy {R v₀ : ℝ} (hR : 0 < R) (h₀ : 0 ≤ v₀) :
    continuumCutEntropy (fourDimensionalWedgeLightsheet_nonempty hR h₀) (1 / 2) = Real.log 2 := by
  rw [continuumCutEntropy_eq, sectorVonNeumannEntropy_eq]
  have hlog : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hlog]
  ring

end KruskalMatter

/-- Use the continuum reduced state on the future boundary of the lifted
Kruskal outer wedge in the generalized entropy and the strict mass bound. -/
theorem four_dimensional_wedge_entropy_gap {G M v₀ : ℝ}
    (hG : 0 < G) (hM : 0 < M) (h₀ : 0 ≤ v₀) :
    let R := horizonRadius G M
    let L := fourDimensionalWedgeLightsheet R v₀
    ∃ hL : L.Nonempty,
      let S := genEntropy G (horizonArea G M) (continuumCutEntropy hL (1 / 2))
      (∀ p, p ∈ L ↔ (nullCoordinates p).1 = 0 ∧ v₀ ≤ (nullCoordinates p).2) ∧
      (4 * Real.pi * G * M^2 - S = -Real.log 2) ∧
      M < Real.sqrt (S / (4 * Real.pi * G)) := by
  have hR : 0 < horizonRadius G M := by unfold horizonRadius; positivity
  dsimp only
  refine ⟨fourDimensionalWedgeLightsheet_nonempty hR h₀, ?_⟩
  refine ⟨mem_four_dimensional_future_wedge_boundary hR h₀, ?_⟩
  rw [fourDimensionalWedgeLightsheet_entropy hR h₀]
  simpa only [binaryEntropy_half] using mixed_sector_counterexample (M := M) hG

#print axioms QuantumPenrose.kruskalConformalFactor_smoothAt
#print axioms QuantumPenrose.ef_radial_metric_in_kruskal
#print axioms QuantumPenrose.mem_four_dimensional_future_wedge_boundary
#print axioms QuantumPenrose.reducedStateEntropy
#print axioms QuantumPenrose.four_dimensional_wedge_entropy_gap

section AngularStokes

open scoped RealInnerProductSpace

abbrev CubeCoordinates := Fin 3 → ℝ
abbrev CubeTwoForm := CubeCoordinates [⋀^Fin 2]→L[ℝ] ℝ

def cubeBasisVector (i : Fin 3) : CubeCoordinates := Pi.single i 1

def cubeVolumeForm : CubeCoordinates [⋀^Fin 3]→L[ℝ] ℝ :=
  { toContinuousMultilinearMap :=
      ⟨(Matrix.detRowAlternating : CubeCoordinates [⋀^Fin 3]→ₗ[ℝ] ℝ).toMultilinearMap,
        continuous_id.matrix_det⟩
    map_eq_zero_of_eq' := fun v _i _j he hne => Matrix.detRowAlternating.map_eq_zero_of_eq v he hne }

/-- The ambient form whose restriction to the unit sphere is its area form. -/
def sphereAngularForm : CubeCoordinates →L[ℝ] CubeTwoForm := cubeVolumeForm.curryLeft

def euclideanCoordinates : CubeCoordinates ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm

def spherePullback (f : CubeCoordinates → CubeCoordinates) (x : CubeCoordinates) : CubeTwoForm :=
  (sphereAngularForm (f x)).compContinuousLinearMap (fderiv ℝ f x)

theorem spherePullback_differentiable {f : CubeCoordinates → CubeCoordinates}
    (hf : ContDiff ℝ 2 f) : Differentiable ℝ (spherePullback f) := by
  intro x
  exact (sphereAngularForm.differentiableAt.comp x
    (hf.differentiable (by norm_num) x)).continuousAlternatingMapCompContinuousLinearMap
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)

theorem spherePullback_closed {f : CubeCoordinates → CubeCoordinates} {x : CubeCoordinates}
    (hf : ContDiffAt ℝ 2 f x)
    (hSphere : ∀ᶠ z in 𝓝 x, ‖euclideanCoordinates (f z)‖ = 1) :
    extDeriv (spherePullback f) x = 0 := by
  unfold spherePullback
  rw [extDeriv_pullback sphereAngularForm.differentiableAt hf (by simp)]
  let J := fderiv ℝ f x
  have hDeriv : HasFDerivAt (fun z => euclideanCoordinates (f z))
      (euclideanCoordinates.toContinuousLinearMap.comp J) x :=
    euclideanCoordinates.toContinuousLinearMap.hasFDerivAt.comp x
      (hf.differentiableAt (by norm_num)).hasFDerivAt
  have hConst : HasFDerivAt (fun z => ‖euclideanCoordinates (f z)‖^2) 0 x :=
    (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).congr_of_eventuallyEq
      (hSphere.mono fun z hz => by
      change ‖euclideanCoordinates (f z)‖ ^ 2 = 1
      rw [hz, one_pow])
  have hJ : ¬ Function.Surjective J := by
    intro hSurj
    obtain ⟨v, hv⟩ := hSurj (f x)
    have harg := congrArg (fun L : CubeCoordinates →L[ℝ] ℝ => L v) (hDeriv.norm_sq.unique hConst)
    simp only [smul_apply, ContinuousLinearMap.comp_apply, zero_apply,
      innerSL_apply_apply] at harg
    rw [hv] at harg
    change (2 : ℕ) • ⟪euclideanCoordinates (f x), euclideanCoordinates (f x)⟫ = 0 at harg
    rw [real_inner_self_eq_norm_sq, hSphere.self_of_nhds] at harg
    norm_num at harg
  ext v
  change extDeriv sphereAngularForm (f x) (fun i => J (v i)) = 0
  have hDependent : ¬ LinearIndependent ℝ (fun i => J (v i)) := by
    intro hi
    have hspan := hi.span_eq_top_of_card_eq_finrank' (by simp [CubeCoordinates])
    have hle : Submodule.span ℝ (Set.range (fun i => J (v i))) ≤ LinearMap.range J.toLinearMap :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact ⟨v i, rfl⟩)
    rw [hspan] at hle
    exact hJ (LinearMap.range_eq_top.mp (top_unique hle))
  exact (extDeriv sphereAngularForm (f x)).toAlternatingMap.map_linearDependent (fun i => J (v i)) hDependent

def cubicalFlux (omega : CubeCoordinates → CubeTwoForm) (i : Fin 3) (x : CubeCoordinates) : ℝ :=
  (-1 : ℝ) ^ i.val * omega x (i.removeNth cubeBasisVector)

def cubicalBoundaryIntegral (omega : CubeCoordinates → CubeTwoForm)
    (a b : CubeCoordinates) : ℝ :=
  ∑ i : Fin 3,
    ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), cubicalFlux omega i (i.insertNth (b i) x)) -
     ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), cubicalFlux omega i (i.insertNth (a i) x))

theorem cubicalFlux_differentiableAt {omega : CubeCoordinates → CubeTwoForm}
    {x : CubeCoordinates} (h : DifferentiableAt ℝ omega x) (i : Fin 3) :
    DifferentiableAt ℝ (cubicalFlux omega i) x :=
  ((ContinuousAlternatingMap.apply ℝ CubeCoordinates ℝ
    (i.removeNth cubeBasisVector)).differentiableAt.comp x h).const_mul _

theorem cubicalFlux_divergence {omega : CubeCoordinates → CubeTwoForm} {x : CubeCoordinates}
    (h : DifferentiableAt ℝ omega x) :
    (∑ i : Fin 3, fderiv ℝ (cubicalFlux omega i) x (cubeBasisVector i)) =
      extDeriv omega x cubeBasisVector := by
  rw [extDeriv_apply h]
  apply Finset.sum_congr rfl
  intro i _
  have hEval : DifferentiableAt ℝ (fun z => omega z (i.removeNth cubeBasisVector)) x :=
    (ContinuousAlternatingMap.apply ℝ CubeCoordinates ℝ
      (i.removeNth cubeBasisVector)).differentiableAt.comp x h
  change (fderiv ℝ (((-1 : ℝ) ^ i.val) • (fun z => omega z (i.removeNth cubeBasisVector))) x)
    (cubeBasisVector i) = _
  rw [fderiv_const_smul hEval]
  fin_cases i <;> norm_num [smul_apply]


/-- Stokes on a Euclidean parameter box for a closed two-form. -/
theorem cubical_boundary_integral_zero {omega : CubeCoordinates → CubeTwoForm}
    {a b : CubeCoordinates} (hab : a ≤ b) (hDiff : Differentiable ℝ omega)
    (closedOnBox : ∀ x ∈ Icc a b, extDeriv omega x = 0) :
    cubicalBoundaryIntegral omega a b = 0 := by
  have hZero : (fun x => ∑ i : Fin 3, fderiv ℝ (cubicalFlux omega i) x (cubeBasisVector i))
      =ᵐ[(volume : Measure CubeCoordinates).restrict (Icc a b)] (fun _ => 0) :=
    (ae_restrict_mem measurableSet_Icc).mono fun x hx => by
      change (∑ i : Fin 3, fderiv ℝ (cubicalFlux omega i) x (cubeBasisVector i)) = 0
      rw [cubicalFlux_divergence (hDiff x), closedOnBox x hx]
      rfl
  have hi : IntegrableOn (fun x => ∑ i : Fin 3, fderiv ℝ (cubicalFlux omega i) x (cubeBasisVector i))
      (Icc a b) := by
    have hi : Integrable (fun _ : CubeCoordinates => (0 : ℝ))
        ((volume : Measure CubeCoordinates).restrict (Icc a b)) := by simp
    exact hi.congr hZero.symm
  have hStokes := integral_divergence_of_hasFDerivAt_off_countable' a b hab
    (cubicalFlux omega) (fun i x => fderiv ℝ (cubicalFlux omega i) x)
    ∅ countable_empty
    (fun i => (fun x _ => (cubicalFlux_differentiableAt (hDiff x) i).continuousAt.continuousWithinAt))
    (fun x _ i => (cubicalFlux_differentiableAt (hDiff x) i).hasFDerivAt) hi
  change (∫ x in Icc a b, ∑ i : Fin 3, fderiv ℝ (cubicalFlux omega i) x (cubeBasisVector i)) =
    cubicalBoundaryIntegral omega a b at hStokes
  rw [integral_congr_ae hZero, integral_zero] at hStokes
  exact hStokes.symm

/-- Stokes for the pullback of the round angular-area form to a smooth box.
The sphere condition is only needed in a neighbourhood of each point of the box. -/
theorem sphere_pullback_boundary_integral_zero {f : CubeCoordinates → CubeCoordinates}
    {a b : CubeCoordinates} (hab : a ≤ b) (hf : ContDiff ℝ 2 f)
    (hsphere : ∀ x ∈ Icc a b, ∀ᶠ z in 𝓝 x, ‖euclideanCoordinates (f z)‖ = 1) :
    cubicalBoundaryIntegral (spherePullback f) a b = 0 :=
  cubical_boundary_integral_zero hab (spherePullback_differentiable hf)
    (fun x hx => spherePullback_closed hf.contDiffAt (hsphere x hx))

end AngularStokes

section RoundArea

open Matrix
open scoped Interval

def polarSphere (theta phi : ℝ) : CubeCoordinates :=
  ![Real.sin theta * Real.cos phi, Real.sin theta * Real.sin phi, Real.cos theta]

def polarTheta (theta phi : ℝ) : CubeCoordinates :=
  ![Real.cos theta * Real.cos phi, Real.cos theta * Real.sin phi, -Real.sin theta]

def polarPhi (theta phi : ℝ) : CubeCoordinates :=
  ![-(Real.sin theta * Real.sin phi), Real.sin theta * Real.cos phi, 0]

theorem polarSphere_theta_deriv (theta phi : ℝ) :
    HasDerivAt (fun t => polarSphere t phi) (polarTheta theta phi) theta := by
  apply hasDerivAt_pi.2
  intro i
  fin_cases i
  · exact (Real.hasDerivAt_sin theta).mul_const (Real.cos phi)
  · exact (Real.hasDerivAt_sin theta).mul_const (Real.sin phi)
  · exact Real.hasDerivAt_cos theta

theorem polarSphere_phi_deriv (theta phi : ℝ) :
    HasDerivAt (fun t => polarSphere theta t) (polarPhi theta phi) phi := by
  apply hasDerivAt_pi.2
  intro i
  fin_cases i
  · change HasDerivAt (fun t => Real.sin theta * Real.cos t)
      (-(Real.sin theta * Real.sin phi)) phi
    simpa only [mul_neg] using (Real.hasDerivAt_cos phi).const_mul (Real.sin theta)
  · exact (Real.hasDerivAt_sin phi).const_mul (Real.sin theta)
  · exact hasDerivAt_const phi (Real.cos theta)

theorem polarSphere_angular_density (theta phi : ℝ) :
    sphereAngularForm (polarSphere theta phi) ![polarTheta theta phi, polarPhi theta phi] =
      Real.sin theta := by
  change Matrix.det (Matrix.of ![polarSphere theta phi, polarTheta theta phi, polarPhi theta phi]) = _
  calc
    _ = Real.sin theta * (Real.sin theta ^ 2 + Real.cos theta ^ 2) *
          (Real.sin phi ^ 2 + Real.cos phi ^ 2) := by
      rw [Matrix.det_fin_three]
      simp [polarSphere, polarTheta, polarPhi, -Real.sin_sq_add_cos_sq]
      ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, Real.sin_sq_add_cos_sq, mul_one, mul_one]

/-- Integrate the round area form in polar coordinates. The same
parameterization gives the area density at area radius R after scaling. -/
theorem roundSphereAreaIntegral (R : ℝ) :
    (∫ phi in (0 : ℝ)..(2 * Real.pi), ∫ theta in (0 : ℝ)..Real.pi,
      R^2 * sphereAngularForm (polarSphere theta phi) ![polarTheta theta phi, polarPhi theta phi]) =
      4 * Real.pi * R^2 := by
  simp_rw [polarSphere_angular_density]
  have hi : (∫ theta in (0 : ℝ)..Real.pi, R ^ 2 * Real.sin theta) = 2 * R^2 := by
    rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi]
    ring
  rw [hi]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

end RoundArea

#print axioms QuantumPenrose.sphere_pullback_boundary_integral_zero
#print axioms QuantumPenrose.roundSphereAreaIntegral

section AngularChains

abbrev FaceCoordinates := Fin 2 → ℝ
abbrev AngularPatch := FaceCoordinates → CubeCoordinates

private def faceVector (i : Fin 3) : FaceCoordinates →L[ℝ] CubeCoordinates where
  toFun x := i.insertNth (α := fun _ => ℝ) 0 x
  map_add' x y := by
    ext j
    cases j using Fin.succAboveCases i <;> simp
  map_smul' c x := by
    ext j
    cases j using Fin.succAboveCases i <;> simp
  cont := continuous_pi fun j => by
    cases j using Fin.succAboveCases i with
    | x => simpa only [Fin.insertNth_apply_same] using continuous_const
    | p k => simpa only [Fin.insertNth_apply_succAbove] using continuous_apply k

private theorem face_insert (i : Fin 3) (c : ℝ) (x : FaceCoordinates) :
    i.insertNth (α := fun _ => ℝ) c x =
      faceVector i x + i.insertNth (α := fun _ => ℝ) c (0 : FaceCoordinates) := by
  ext j
  cases j using Fin.succAboveCases i <;> simp [faceVector]

private theorem face_derivative (i : Fin 3) (c : ℝ) (x : FaceCoordinates) :
    HasFDerivAt (i.insertNth (α := fun _ => ℝ) c) (faceVector i) x := by
  convert (faceVector i).hasFDerivAt.add_const
    (i.insertNth (α := fun _ => ℝ) c (0 : FaceCoordinates)) using 1
  funext y
  exact face_insert i c y

private theorem faceVector_basis (i : Fin 3) (j : Fin 2) :
    faceVector i (Pi.single j 1) = cubeBasisVector (i.succAbove j) := by
  ext k
  cases k using Fin.succAboveCases i with
  | x => simp [faceVector, cubeBasisVector]
  | p k => simp [faceVector, cubeBasisVector, Pi.single_apply, Fin.succAbove_inj]

def angularPatchDensity (g : AngularPatch) (x : FaceCoordinates) : ℝ :=
  sphereAngularForm (g x) (fun j => fderiv ℝ g x (Pi.single j 1))

def angularPatchIntegral (g : AngularPatch) : ℝ :=
  ∫ x in Icc (0 : FaceCoordinates) 1, angularPatchDensity g x

private theorem angularPatchDensity_face {f : CubeCoordinates → CubeCoordinates}
    (hf : Differentiable ℝ f) (i : Fin 3) (c : ℝ) (x : FaceCoordinates) :
    angularPatchDensity (f ∘ i.insertNth (α := fun _ => ℝ) c) x =
      spherePullback f (i.insertNth c x) (i.removeNth cubeBasisVector) := by
  have h := (hf (i.insertNth c x)).hasFDerivAt.comp x (face_derivative i c x)
  unfold angularPatchDensity spherePullback
  rw [h.fderiv]
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, faceVector_basis]
  rfl

/-- A smooth sphere-valued three-dimensional cube. Its image condition is
required locally around its closed parameter domain. -/
structure SmoothSphereCube where
  toFun : CubeCoordinates → CubeCoordinates
  smooth : ContDiff ℝ 2 toFun
  onSphere : ∀ x ∈ Icc (0 : CubeCoordinates) 1,
    ∀ᶠ z in 𝓝 x, ‖euclideanCoordinates (toFun z)‖ = 1

def angularCubeFace (f : SmoothSphereCube) (i : Fin 3) (c : ℝ) : AngularPatch :=
  f.toFun ∘ i.insertNth (α := fun _ => ℝ) c

def angularCubicalBoundary : FreeAbelianGroup SmoothSphereCube →+ FreeAbelianGroup AngularPatch :=
  FreeAbelianGroup.lift fun f => ∑ i : Fin 3, (-1 : ℤ)^i.val •
    (FreeAbelianGroup.of (angularCubeFace f i 1) - FreeAbelianGroup.of (angularCubeFace f i 0))

def angularCubicalIntegral : FreeAbelianGroup AngularPatch →+ ℝ :=
  FreeAbelianGroup.lift angularPatchIntegral

/-- The angular integral vanishes on every boundary of a finite sum of
oriented smooth cubes. -/
theorem angularCubicalIntegral_boundary_zero (chain : FreeAbelianGroup SmoothSphereCube) :
    angularCubicalIntegral (angularCubicalBoundary chain) = 0 := by
  induction chain using FreeAbelianGroup.induction_on with
  | zero => simp
  | of f =>
    rw [angularCubicalBoundary, FreeAbelianGroup.lift_apply_of, map_sum]
    have hd : Differentiable ℝ f.toFun := f.smooth.differentiable (by norm_num)
    have hStokes := sphere_pullback_boundary_integral_zero
       (show (0 : CubeCoordinates) ≤ 1 by intro i; exact zero_le_one) f.smooth f.onSphere
    have hsign (i : Fin 3) (x : ℝ) : ((-1 : ℤ)^i.val) • x = (-1 : ℝ)^i.val * x := by
      fin_cases i <;> norm_num
    unfold cubicalBoundaryIntegral at hStokes
    simp only [map_zsmul, map_sub, hsign, angularCubicalIntegral, FreeAbelianGroup.lift_apply_of]
    convert hStokes using 1
    apply Finset.sum_congr rfl
    intro i _
    have hface (c : ℝ) :
        angularPatchIntegral (angularCubeFace f i c) =
          ∫ x in Icc (0 : FaceCoordinates) 1,
            spherePullback f.toFun (i.insertNth c x) (i.removeNth cubeBasisVector) := by
      unfold angularPatchIntegral angularCubeFace
      simp_rw [angularPatchDensity_face hd]
    simp only [hface, cubicalFlux, Function.comp_def, Pi.zero_apply, Pi.one_apply,
      integral_const_mul, mul_sub]
    rfl
  | neg f ih => simp only [map_neg, ih, neg_zero]
  | add a b ha hb => simp only [map_add, ha, hb, add_zero]

theorem angularCubicalIntegral_eq_of_boundary
    {comparison reference : FreeAbelianGroup AngularPatch}
    {chain : FreeAbelianGroup SmoothSphereCube}
    (h : comparison - reference = angularCubicalBoundary chain) :
    angularCubicalIntegral comparison = angularCubicalIntegral reference := by
  rw [← sub_eq_zero, ← map_sub, h, angularCubicalIntegral_boundary_zero]

end AngularChains

section CausalEndpoint

open scoped NNReal

def kruskalAngularSpeed (R U V : ℝ) : ℝ :=
  Real.sqrt (kruskalConformalFactor R (kruskalScaledRadius (-(U * V)))) /
    (2 * kruskalAreaRadius R U V)

theorem kruskalAngularSpeed_continuousAt {R : ℝ} {p : UV}
    (hR : 0 < R) (hp : p.1 * p.2 < 1) :
    ContinuousAt (fun x : UV => kruskalAngularSpeed R x.1 x.2) p := by
  have hc := (kruskalConformalFactor_smoothAt (n := 0) R hp).continuousAt
  have hr := (kruskalAreaRadius_smoothAt (n := 0) R hp).continuousAt
  exact hc.sqrt.div (continuousAt_const.mul hr)
    (mul_ne_zero (by norm_num) (kruskalAreaRadius_pos hR hp).ne')

/-- The normalized future cone bounds the angular speed by a continuous
function of the regular radial coordinates. -/
theorem kruskal_causal_angular_speed {R U V du dv : ℝ} {dw : AngularVector}
    (hR : 0 < R) (hUV : U * V < 1) (hTime : du + dv = 1)
    (hCausal : kruskalSquare R U V du dv dw ≤ 0) :
    ‖dw‖ ≤ kruskalAngularSpeed R U V := by
  let C := kruskalConformalFactor R (kruskalScaledRadius (-(U * V)))
  let r := kruskalAreaRadius R U V
  have hC : 0 < C := kruskalConformalFactor_pos hR
    (kruskalScaledRadius_pos (by linarith))
  have hr : 0 < r := kruskalAreaRadius_pos hR hUV
  have hprod : du * dv ≤ 1 / 4 := by
    nlinarith only [sq_nonneg (du - dv), congrArg (fun t : ℝ => t ^ 2) hTime]
  have hSq : r ^ 2 * ‖dw‖ ^ 2 ≤ C * (du * dv) := by
    change -C * du * dv + r ^ 2 * ‖dw‖ ^ 2 ≤ 0 at hCausal
    linarith only [hCausal]
  have hBound := hSq.trans (mul_le_mul_of_nonneg_left hprod hC.le)
  have hRoot : (Real.sqrt C)^2 = C := Real.sq_sqrt hC.le
  change ‖dw‖ ≤ Real.sqrt C / (2 * r)
  rw [le_div_iff₀ (by positivity)]
  by_contra! h
  have hstrict := mul_self_lt_mul_self (Real.sqrt_nonneg C) h
  nlinarith only [hstrict, hRoot, hBound]

theorem causal_angular_distance_bound {R a b B : ℝ} {u v : ℝ → ℝ}
    {w : ℝ → AngularVector} (hR : 0 < R) (hab : a ≤ b)
    (hw : ContinuousOn w (Icc a b))
    (hReg : ∀ s ∈ Ico a b, u s * v s < 1)
    (hB : ∀ s ∈ Ico a b, kruskalAngularSpeed R (u s) (v s) ≤ B)
    (hCone : ∀ s ∈ Ico a b, ∃ du dv dw,
      HasDerivWithinAt w dw (Ici s) s ∧ du + dv = 1 ∧
        kruskalSquare R (u s) (v s) du dv dw ≤ 0) :
    dist (w b) (w a) ≤ B * (b - a) := by
  classical
  choose du dv dw hDeriv htime hCausal using hCone
  let D : ℝ → AngularVector := fun s => if hs : s ∈ Ico a b then dw s hs else 0
  rw [dist_eq_norm]
  apply norm_image_sub_le_of_norm_deriv_right_le_segment hw (f' := D) _ _
    b (right_mem_Icc.mpr hab)
  · intro s hs
    simpa only [D, dite_eq_left hs] using hDeriv s hs
  · intro s hs
    rw [show D s = dw s hs by simp only [D, dite_eq_left hs]]
    exact (kruskal_causal_angular_speed hR (hReg s hs) (htime s hs) (hCausal s hs)).trans (hB s hs)

private theorem nonnegative_of_product_pos_and_sum_nonnegative {u v : ℝ}
    (hprod : 0 < u * v) (hsum : 0 ≤ u + v) : 0 ≤ u ∧ 0 ≤ v := by
  rcases mul_pos_iff.mp hprod with h | h
  · exact ⟨h.1.le, h.2.le⟩
  · exfalso
    linarith only [h.1, h.2, hsum]

/-- A finite future endpoint at or below a central Cauchy-slice time
cannot be on the Kruskal singularity. -/
theorem regular_future_endpoint {x y : UV} (hx : x ∈ physicalRegion)
    (hu : x.1 ≤ y.1) (hv : x.2 ≤ y.2) (hprod : y.1 * y.2 ≤ 1)
    (htime : y.1 + y.2 < 2) : y ∈ physicalRegion := by
  change x.1 * x.2 < 1 at hx
  change y.1 * y.2 < 1
  by_contra! h
  have hEq := le_antisymm hprod h
  by_cases hSum : 0 ≤ y.1 + y.2
  · have hsq : (y.1 + y.2)^2 < 4 := by
      nlinarith only [mul_pos (sub_pos.mpr htime) (show 0 < 2 + (y.1 + y.2) by linarith)]
    nlinarith only [hsq, hEq, sq_nonneg (y.1 - y.2)]
  · have hNeg : 0 ≤ -y.1 ∧ 0 ≤ -y.2 :=
      nonnegative_of_product_pos_and_sum_nonnegative
        (by nlinarith only [hEq]) (by linarith [lt_of_not_ge hSum])
    have hXY := mul_le_mul (neg_le_neg hu) (neg_le_neg hv) hNeg.2
      (hNeg.1.trans (neg_le_neg hu))
    nlinarith only [hXY, hx, hEq]

theorem regular_past_endpoint {x y : UV} (hx : x ∈ physicalRegion)
    (hu : y.1 ≤ x.1) (hv : y.2 ≤ x.2) (hprod : y.1 * y.2 ≤ 1)
    (htime : -2 < y.1 + y.2) : y ∈ physicalRegion := by
  have h := regular_future_endpoint (x := (-x.1, -x.2)) (y := (-y.1, -y.2))
    (by simpa [physicalRegion] using hx) (neg_le_neg hu) (neg_le_neg hv)
    (by simpa only [neg_mul_neg] using hprod) (by dsimp; linarith)
  simpa [physicalRegion] using h

/-- A normalized monotone radial profile is 1-Lipschitz in the product
metric. This uses the sum of the two null coordinates as time. -/
theorem causal_radial_lipschitz {S : Set ℝ} {u v : ℝ → ℝ}
    (hu : MonotoneOn u S) (hv : MonotoneOn v S)
    (htime : ∀ t ∈ S, u t + v t = t) :
    LipschitzOnWith 1 (fun t => (u t, v t)) S := by
  apply LipschitzOnWith.of_dist_le_mul
  have ordered (s t : ℝ) (hs : s ∈ S) (ht : t ∈ S) (hst : s ≤ t) :
      dist (u s, v s) (u t, v t) ≤ dist s t := by
    rw [Prod.dist_eq, max_le_iff]
    simp only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst),
      abs_of_nonpos (sub_nonpos.mpr (hu hs ht hst)),
      abs_of_nonpos (sub_nonpos.mpr (hv hs ht hst))]
    exact ⟨by linarith [htime s hs, htime t ht, hv hs ht hst],
      by linarith [htime s hs, htime t ht, hu hs ht hst]⟩
  intro s hs t ht
  simp only [NNReal.coe_one, one_mul]
  rcases le_total s t with h | h
  · exact ordered s t hs ht h
  · rw [dist_comm (u s, v s) (u t, v t), dist_comm s t]
    exact ordered t s ht hs h

theorem causal_radial_has_finite_limit {S : Set ℝ} {b : ℝ}
    {u v : ℝ → ℝ} [NeBot (𝓝[S] b)] (hu : MonotoneOn u S) (hv : MonotoneOn v S)
    (htime : ∀ t ∈ S, u t + v t = t) :
    ∃ p : UV, Tendsto (fun t => (u t, v t)) (𝓝[S] b) (𝓝 p) := by
  apply cauchy_map_iff_exists_tendsto.mp
  exact (cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le
    (causal_radial_lipschitz hu hv htime).uniformContinuousOn inf_le_right

/-- Once the radial coordinates have a regular limit, angular motion has a
limit on the sphere as well. Completeness is used only at this step. -/
theorem causal_angular_limit_of_distance_bound {R b : ℝ} {S : Set ℝ}
    {u v : ℝ → ℝ} {w : ℝ → AngularVector} {p : UV} [NeBot (𝓝[S] b)]
    (hR : 0 < R) (hS : OrdConnected S)
    (hSphere : ∀ t ∈ S, w t ∈ Metric.sphere (0 : AngularVector) 1)
    (hDistance : ∀ a ∈ S, ∀ c ∈ S, a ≤ c → ∀ B : ℝ≥0,
      (∀ t ∈ Icc a c, kruskalAngularSpeed R (u t) (v t) ≤ B) →
      dist (w c) (w a) ≤ B * (c - a))
    (hp : p ∈ physicalRegion) (hLimit : Tendsto (fun t => (u t, v t)) (𝓝[S] b) (𝓝 p)) :
    ∃ ω ∈ Metric.sphere (0 : AngularVector) 1, Tendsto w (𝓝[S] b) (𝓝 ω) := by
  let speed := fun x : UV => kruskalAngularSpeed R x.1 x.2
  let B : ℝ≥0 := ⟨|speed p| + 1, by positivity⟩
  have hB : ∀ᶠ t in 𝓝[S] b, speed (u t, v t) < (B : ℝ) := by
    have hc : Tendsto (fun t => speed (u t, v t)) (𝓝[S] b) (𝓝 (speed p)) :=
      (kruskalAngularSpeed_continuousAt hR hp).tendsto.comp hLimit
    exact hc (Iio_mem_nhds (by change speed p < |speed p| + 1; linarith [le_abs_self (speed p)]))
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhdsWithin_iff.mp hB
  let slice := S ∩ Metric.ball b ε
  have hsl : OrdConnected slice := hS.inter (convex_ball b ε).ordConnected
  have hmem : slice ∈ 𝓝[S] b :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hε))
  have hlip : LipschitzOnWith B w slice := by
    have ordered (s t : ℝ) (hs : s ∈ slice) (ht : t ∈ slice) (hst : s ≤ t) :
        dist (w t) (w s) ≤ (B : ℝ) * dist t s := by
      have hI := hsl.out hs ht
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)]
      apply hDistance s hs.1 t ht.1 hst B
      intro x hx
      have hm := hI hx
      exact (hεB (show x ∈ Metric.ball b ε ∩ S from ⟨hm.2, hm.1⟩)).le
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    rcases le_total s t with h | h
    · rw [dist_comm (w s) (w t), dist_comm s t]
      exact ordered s t hs ht h
    · exact ordered t s ht hs h
  obtain ⟨ω, hω⟩ := cauchy_map_iff_exists_tendsto.mp
    ((cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le
      hlip.uniformContinuousOn (le_principal_iff.mpr hmem))
  have hSfilter : ∀ᶠ t in 𝓝[S] b, t ∈ S := self_mem_nhdsWithin
  exact ⟨ω, Metric.isClosed_sphere.mem_of_tendsto hω (hSfilter.mono hSphere), hω⟩

/-- Once the radial coordinates have a regular limit, angular motion has a
limit on the sphere as well. Completeness is used only at this step. -/
theorem causal_angular_has_regular_limit {R b : ℝ} {S : Set ℝ}
    {u v : ℝ → ℝ} {w : ℝ → AngularVector} {p : UV} [NeBot (𝓝[S] b)]
    (hR : 0 < R) (hS : OrdConnected S) (hReg : ∀ t ∈ S, u t * v t < 1)
    (hW : ContinuousOn w S)
    (hSphere : ∀ t ∈ S, w t ∈ Metric.sphere (0 : AngularVector) 1)
    (hCone : ∀ t ∈ S, ∃ du dv dw,
      HasDerivWithinAt w dw (Ici t) t ∧ du + dv = 1 ∧
        kruskalSquare R (u t) (v t) du dv dw ≤ 0)
    (hp : p ∈ physicalRegion) (hLimit : Tendsto (fun t => (u t, v t)) (𝓝[S] b) (𝓝 p)) :
    ∃ ω ∈ Metric.sphere (0 : AngularVector) 1, Tendsto w (𝓝[S] b) (𝓝 ω) := by
  apply causal_angular_limit_of_distance_bound hR hS hSphere _ hp hLimit
  intro a ha c hc hac B hB
  have hs := hS.out ha hc
  exact causal_angular_distance_bound hR hac (hW.mono hs)
    (fun t ht => hReg t (hs (Ico_subset_Icc_self ht)))
    (fun t ht => hB t (Ico_subset_Icc_self ht))
    (fun t ht => hCone t (hs (Ico_subset_Icc_self ht)))
/-- At a finite future endpoint below the singularity time, the normalized
curve has a limit in the regular four-dimensional spacetime. -/
theorem causal_future_limit_is_regular_of_distance_bound {R b t₀ : ℝ} {S : Set ℝ}
    {u v : ℝ → ℝ} {w : ℝ → AngularVector} [NeBot (𝓝[S] b)]
    (hR : 0 < R) (hS : OrdConnected S) (hb : b < 2) (ht₀ : t₀ ∈ S) (hlt : t₀ < b)
    (hu : MonotoneOn u S) (hv : MonotoneOn v S)
    (htime : ∀ t ∈ S, u t + v t = t) (hReg : ∀ t ∈ S, u t * v t < 1)
    (hSphere : ∀ t ∈ S, w t ∈ Metric.sphere (0 : AngularVector) 1)
    (hDistance : ∀ a ∈ S, ∀ c ∈ S, a ≤ c → ∀ B : ℝ≥0,
      (∀ t ∈ Icc a c, kruskalAngularSpeed R (u t) (v t) ≤ B) →
      dist (w c) (w a) ≤ B * (c - a)) :
    ∃ q : KruskalPoint,
      Tendsto (fun t => (u t, v t)) (𝓝[S] b) (𝓝 (nullCoordinates q)) ∧
        Tendsto w (𝓝[S] b) (𝓝 q.2.val) := by
  obtain ⟨p, hp⟩ := causal_radial_has_finite_limit (b := b) hu hv htime
  have huLim : Tendsto u (𝓝[S] b) (𝓝 p.1) := continuous_fst.continuousAt.tendsto.comp hp
  have hvLim : Tendsto v (𝓝[S] b) (𝓝 p.2) := continuous_snd.continuousAt.tendsto.comp hp
  have hSF : ∀ᶠ t in 𝓝[S] b, t ∈ S := self_mem_nhdsWithin
  have hAfter : ∀ᶠ t in 𝓝[S] b, t₀ < t :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlt)
  have hProd : p.1 * p.2 ≤ 1 := le_of_tendsto (huLim.mul hvLim)
    (hSF.mono fun t ht => (hReg t ht).le)
  have hId : Tendsto (fun t : ℝ => t) (𝓝[S] b) (𝓝 b) := nhdsWithin_le_nhds
  have hSum : p.1 + p.2 = b :=
    tendsto_nhds_unique (huLim.add hvLim) (hId.congr' (hSF.mono fun t ht => (htime t ht).symm))
  have hRegular : p ∈ physicalRegion := regular_future_endpoint (x := (u t₀, v t₀)) (hReg t₀ ht₀)
    (ge_of_tendsto huLim ((hSF.and hAfter).mono fun t ht => hu ht₀ ht.1 ht.2.le))
    (ge_of_tendsto hvLim ((hSF.and hAfter).mono fun t ht => hv ht₀ ht.1 ht.2.le))
    hProd (by rw [hSum]; exact hb)
  obtain ⟨ω, hω, hωlim⟩ :=
    causal_angular_limit_of_distance_bound (b := b) hR hS hSphere hDistance hRegular hp
  exact ⟨(⟨p, hRegular⟩, ⟨ω, hω⟩), hp, hωlim⟩

/-- At a finite future endpoint below the singularity time, the normalized
curve has a limit in the regular four-dimensional spacetime. -/
theorem causal_future_limit_is_regular {R b t₀ : ℝ} {S : Set ℝ}
    {u v : ℝ → ℝ} {w : ℝ → AngularVector} [NeBot (𝓝[S] b)]
    (hR : 0 < R) (hS : OrdConnected S) (hb : b < 2) (ht₀ : t₀ ∈ S) (hlt : t₀ < b)
    (hu : MonotoneOn u S) (hv : MonotoneOn v S)
    (htime : ∀ t ∈ S, u t + v t = t) (hReg : ∀ t ∈ S, u t * v t < 1)
    (hw : ContinuousOn w S)
    (hSphere : ∀ t ∈ S, w t ∈ Metric.sphere (0 : AngularVector) 1)
    (hCone : ∀ t ∈ S, ∃ du dv dw,
      HasDerivWithinAt w dw (Ici t) t ∧ du + dv = 1 ∧
        kruskalSquare R (u t) (v t) du dv dw ≤ 0) :
    ∃ q : KruskalPoint,
      Tendsto (fun t => (u t, v t)) (𝓝[S] b) (𝓝 (nullCoordinates q)) ∧
        Tendsto w (𝓝[S] b) (𝓝 q.2.val) := by
  apply causal_future_limit_is_regular_of_distance_bound hR hS hb ht₀ hlt hu hv htime hReg hSphere
  intro a ha c hc hac B hB
  have hs := hS.out ha hc
  exact causal_angular_distance_bound hR hac (hw.mono hs)
    (fun t ht => hReg t (hs (Ico_subset_Icc_self ht)))
    (fun t ht => hB t (Ico_subset_Icc_self ht))
    (fun t ht => hCone t (hs (Ico_subset_Icc_self ht)))
end CausalEndpoint

#print axioms QuantumPenrose.angularCubicalIntegral_eq_of_boundary
#print axioms QuantumPenrose.causal_future_limit_is_regular

section HorizonShape

theorem kruskalScaledRadius_zero : kruskalScaledRadius 0 = 1 := by
  have hs : kruskalScaledRadius 0 ∈ Ici (0 : ℝ) := (kruskalScaledRadius_pos (by norm_num)).le
  have h₁ : (1 : ℝ) ∈ Ici (0 : ℝ) := by norm_num
  apply kruskalRadiusForward_strictMono.injOn hs h₁
  rw [kruskalScaledRadius_spec (by norm_num : (-1 : ℝ) < 0)]
  simp [kruskalRadiusForward]

theorem kruskalAreaRadius_on_horizon (R V : ℝ) :
    kruskalAreaRadius R 0 V = R := by
  simp [kruskalAreaRadius, kruskalScaledRadius_zero]

def outgoingGraphCut (v₀ : ℝ) (profile : RoundSphere → ℝ) (s : ℝ) : Set KruskalPoint :=
  {x | (nullCoordinates x).1 = 0 ∧ (nullCoordinates x).2 = v₀ + s * profile x.2}

def ingoingGraphCut (v₀ : ℝ) (profile : RoundSphere → ℝ) (s : ℝ) : Set KruskalPoint :=
  {x | (nullCoordinates x).1 = s * profile x.2 ∧ (nullCoordinates x).2 = v₀}

theorem outgoingGraphCut_nonempty (v₀ : ℝ) (profile : RoundSphere → ℝ) (s : ℝ)
    (ω : RoundSphere) : (outgoingGraphCut v₀ profile s).Nonempty := by
  let z : KruskalPoint :=
    (⟨(0, v₀ + s * profile ω), by unfold physicalRegion; simp⟩, ω)
  exact ⟨z, rfl, rfl⟩

theorem ingoingGraphCut_eventually_nonempty (v₀ : ℝ) (profile : RoundSphere → ℝ)
    (ω : RoundSphere) : ∀ᶠ s in 𝓝 (0 : ℝ), (ingoingGraphCut v₀ profile s).Nonempty := by
  have hc : Continuous (fun s => (s * profile ω) * v₀) :=
    (continuous_id.mul continuous_const).mul continuous_const
  have hb : ∀ᶠ s in 𝓝 (0 : ℝ), (s * profile ω) * v₀ < 1 :=
    hc.continuousAt.eventually_lt continuousAt_const (by simp)
  filter_upwards [hb] with s hs
  let z : KruskalPoint := (⟨(s * profile ω, v₀), hs⟩, ω)
  exact ⟨z, rfl, rfl⟩

/-- The null graph pullback contains only the angular metric; the
displacement and its angular derivative may vary by generator. -/
theorem outgoing_graph_metric (R v₀ s displacement dV : ℝ) (w : AngularVector) :
    kruskalSquare R 0 (v₀ + s * displacement) 0 dV w = R^2 * ‖w‖^2 := by
  simp [kruskalSquare, kruskalAreaRadius_on_horizon]

theorem ingoing_graph_metric (R v₀ s displacement dU : ℝ) (w : AngularVector) :
    kruskalSquare R (s * displacement) v₀ dU 0 w =
      kruskalAreaRadius R (s * displacement) v₀ ^ 2 * ‖w‖^2 := by
  simp [kruskalSquare]

theorem ingoing_graph_angular_density_derivative (R v₀ displacement : ℝ) :
    HasDerivAt (fun s => kruskalAreaRadius R (s * displacement) v₀ ^ 2)
      (-(2 * R^2 * v₀ * displacement / Real.exp 1)) 0 := by
  have hU : HasDerivAt (fun s => s * displacement) displacement 0 := by
    simpa only [id_eq, one_mul] using (hasDerivAt_id (0 : ℝ)).mul_const displacement
  have hr := kruskalAreaRadius_along (R := R) (by simp : (0 * displacement) * v₀ < 1)
    hU (hasDerivAt_const (0 : ℝ) v₀)
  dsimp only at hr
  have h := hr.pow 2
  convert h using 1
  simp only [zero_mul, mul_zero, neg_zero, kruskalScaledRadius_zero, one_mul, add_zero,
    Nat.cast_ofNat, kruskalAreaRadius_on_horizon]
  ring

/-- The horizon graph has vanishing outgoing variation and a strictly
negative ingoing variation of its area density wherever the displacement
is positive. The restricted continuum entropy has zero variation. -/
theorem horizon_graph_first_variations {R v₀ : ℝ} (hR : 0 < R) (hv₀ : 0 < v₀)
    (profile : RoundSphere → ℝ) (ω : RoundSphere) :
    HasDerivAt (fun s => kruskalAreaRadius R 0 (v₀ + s * profile ω) ^ 2) 0 0 ∧
    HasDerivAt (fun s => kruskalAreaRadius R (s * profile ω) v₀ ^ 2)
      (-(2 * R^2 * v₀ * profile ω / Real.exp 1)) 0 ∧
    (0 < profile ω → -(2 * R^2 * v₀ * profile ω / Real.exp 1) < 0) ∧
    (∀ s, continuumCutEntropy (outgoingGraphCut_nonempty v₀ profile s ω) (1 / 2) =
      sectorVonNeumannEntropy (1 / 2)) ∧
    (∀ᶠ s in 𝓝 (0 : ℝ), ∃ hs : (ingoingGraphCut v₀ profile s).Nonempty,
      continuumCutEntropy hs (1 / 2) = sectorVonNeumannEntropy (1 / 2)) := by
  refine ⟨?_, ingoing_graph_angular_density_derivative R v₀ (profile ω), ?_, ?_, ?_⟩
  · simpa only [kruskalAreaRadius_on_horizon] using hasDerivAt_const (0 : ℝ) (R^2)
  · intro hpos
    have hp : 0 < 2 * R^2 * v₀ * profile ω / Real.exp 1 := by positivity
    exact neg_lt_zero.mpr hp
  · intro s
    exact continuumCutEntropy_eq _ _
  · filter_upwards [ingoingGraphCut_eventually_nonempty v₀ profile ω] with s hs
    exact ⟨hs, continuumCutEntropy_eq _ _⟩

end HorizonShape

section ComparisonMetric

open Matrix
open scoped RealInnerProductSpace

def warpedCutGram (a r u v : ℝ) (x y : CubeCoordinates) : ℝ :=
  (a * u^2 + r^2 * (x ⬝ᵥ x)) * (a * v^2 + r^2 * (y ⬝ᵥ y)) -
    (a * u * v + r^2 * (x ⬝ᵥ y)) ^ 2

private theorem cube_dot_inner (x y : CubeCoordinates) :
    x ⬝ᵥ y = ⟪euclideanCoordinates x, euclideanCoordinates y⟫ := by
  rw [dotProduct_comm]
  change y ⬝ᵥ x = y ⬝ᵥ star x
  simp

private theorem warpedCutGram_eq (a r u v : ℝ) (x y : CubeCoordinates) :
    warpedCutGram a r u v x y =
      r^4 * ‖euclideanCoordinates (x ⨯₃ y)‖^2 +
      a * r^2 * ‖euclideanCoordinates (v • x - u • y)‖^2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← cube_dot_inner, ← cube_dot_inner, cross_dot_cross]
  simp only [warpedCutGram, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm y x]
  ring

/-- Pointwise angular-area calibration for a parametrized comparison cut.
Its area density is the square root of the induced two-dimensional Gram
determinant. The radial parts of both tangent vectors can be arbitrary. -/
theorem warpedCut_angular_area_bound {r R a u v : ℝ} (hR : 0 ≤ R) (hr : R ≤ r) (ha : 0 ≤ a)
    {ω : CubeCoordinates} (hω : ‖euclideanCoordinates ω‖ = 1) (x y : CubeCoordinates) :
    R^2 * |sphereAngularForm ω ![x, y]| ≤ Real.sqrt (warpedCutGram a r u v x y) := by
  have hdet : sphereAngularForm ω ![x, y] = ω ⬝ᵥ (x ⨯₃ y) := by
    rw [triple_product_eq_det]
    rfl
  have hCS := abs_real_inner_le_norm (euclideanCoordinates ω) (euclideanCoordinates (x ⨯₃ y))
  rw [hω, one_mul, ← cube_dot_inner, ← hdet] at hCS
  calc
    _ ≤ r^2 * ‖euclideanCoordinates (x ⨯₃ y)‖ := by
      exact mul_le_mul (by nlinarith [mul_nonneg hR (sub_nonneg.mpr hr), sq_nonneg (r - R)])
        hCS (abs_nonneg _) (sq_nonneg r)
    _ ≤ _ := by
      apply (Real.le_sqrt (by positivity) ?_).2
      · rw [warpedCutGram_eq]
        nlinarith [mul_nonneg (mul_nonneg ha (sq_nonneg r))
          (sq_nonneg ‖euclideanCoordinates (v • x - u • y)‖)]
      · rw [warpedCutGram_eq]
        positivity

end ComparisonMetric

#print axioms QuantumPenrose.horizon_graph_first_variations
#print axioms QuantumPenrose.warpedCut_angular_area_bound

section CausalCrossing

open scoped NNReal

def regularCurveEndpoint (S : Set ℝ) (u v : ℝ → ℝ) (w : ℝ → AngularVector) (b : ℝ) : Prop :=
  ∃ q : KruskalPoint,
    Tendsto (fun t => (u t, v t)) (𝓝[S] b) (𝓝 (nullCoordinates q)) ∧
      Tendsto w (𝓝[S] b) (𝓝 q.2.val)

/-- A time-normalized future causal profile without a regular boundary
endpoint meets every later time slice below the future singularity time. -/
theorem causal_profile_crosses_later_slice_of_distance_bound {R t₀ target : ℝ} {S : Set ℝ}
    {u v : ℝ → ℝ} {w : ℝ → AngularVector}
    (hR : 0 < R) (hopen : IsOpen S) (hS : OrdConnected S)
    (ht₀ : t₀ ∈ S) (hbefore : t₀ < target) (hcentral : target < 2)
    (hu : MonotoneOn u S) (hv : MonotoneOn v S)
    (htime : ∀ t ∈ S, u t + v t = t) (hReg : ∀ t ∈ S, u t * v t < 1)
    (hSphere : ∀ t ∈ S, w t ∈ Metric.sphere (0 : AngularVector) 1)
    (hDistance : ∀ a ∈ S, ∀ c ∈ S, a ≤ c → ∀ B : ℝ≥0,
      (∀ t ∈ Icc a c, kruskalAngularSpeed R (u t) (v t) ≤ B) →
      dist (w c) (w a) ≤ B * (c - a))
    (hEndless : ∀ b ∈ closure S \ S, ¬ regularCurveEndpoint S u v w b) :
    target ∈ S := by
  by_contra hm
  have hupper : ∀ x ∈ S, x ≤ target := by
    intro t ht
    by_contra! hc
    exact hm (hS.out ht₀ ht ⟨hbefore.le, hc.le⟩)
  have hBdd : BddAbove S := ⟨target, hupper⟩
  have hne : S.Nonempty := ⟨t₀, ht₀⟩
  let b := sSup S
  have hclosure : b ∈ closure S := csSup_mem_closure hne hBdd
  have hbtarget : b ≤ target := csSup_le hne hupper
  have hnot (x : ℝ) (hx : x ∈ S) : x < b := by
    have hxb : x ≤ b := le_csSup hBdd hx
    by_contra! h
    have heq : x = b := le_antisymm hxb h
    have hnear : S ∈ 𝓝[>] b := mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds (heq ▸ hx))
    have hgt : Ioi b ∈ 𝓝[>] b := self_mem_nhdsWithin
    obtain ⟨y, hy, hygt⟩ := Filter.nonempty_of_mem (inter_mem hnear hgt)
    exact (not_lt_of_ge (le_csSup hBdd hy)) hygt
  have hbnot : b ∉ S := fun ht => (lt_irrefl b) (hnot b ht)
  have : NeBot (𝓝[S] b) := mem_closure_iff_nhdsWithin_neBot.mp hclosure
  exact hEndless b ⟨hclosure, hbnot⟩
    (causal_future_limit_is_regular_of_distance_bound hR hS (hbtarget.trans_lt hcentral) ht₀ (hnot t₀ ht₀)
    hu hv htime hReg hSphere hDistance)

/-- A time-normalized future causal profile without a regular boundary
endpoint meets every later time slice below the future singularity time. -/
theorem causal_profile_crosses_later_slice {R t₀ target : ℝ} {S : Set ℝ}
    {u v : ℝ → ℝ} {w : ℝ → AngularVector}
    (hR : 0 < R) (hopen : IsOpen S) (hS : OrdConnected S)
    (ht₀ : t₀ ∈ S) (hbefore : t₀ < target) (hcentral : target < 2)
    (hu : MonotoneOn u S) (hv : MonotoneOn v S)
    (htime : ∀ t ∈ S, u t + v t = t) (hReg : ∀ t ∈ S, u t * v t < 1)
    (hw : ContinuousOn w S)
    (hSphere : ∀ t ∈ S, w t ∈ Metric.sphere (0 : AngularVector) 1)
    (hCone : ∀ t ∈ S, ∃ du dv dw,
      HasDerivWithinAt w dw (Ici t) t ∧ du + dv = 1 ∧
        kruskalSquare R (u t) (v t) du dv dw ≤ 0)
    (hEndless : ∀ b ∈ closure S \ S, ¬ regularCurveEndpoint S u v w b) :
    target ∈ S := by
  apply causal_profile_crosses_later_slice_of_distance_bound
    hR hopen hS ht₀ hbefore hcentral hu hv htime hReg hSphere _ hEndless
  intro a ha c hc hac B hB
  have hs := hS.out ha hc
  exact causal_angular_distance_bound hR hac (hw.mono hs)
    (fun t ht => hReg t (hs (Ico_subset_Icc_self ht)))
    (fun t ht => hB t (Ico_subset_Icc_self ht))
    (fun t ht => hCone t (hs (Ico_subset_Icc_self ht)))
end CausalCrossing

section AECausalEndpoint

open scoped Interval RealInnerProductSpace

/-- Angular-distance estimate for absolutely continuous causal paths. In a
compact parameter interval the cone condition is required almost everywhere. -/
theorem causal_angular_distance_bound_ae {R a b B : ℝ} {u v : ℝ → ℝ}
    {w : ℝ → AngularVector} (hR : 0 < R) (hab : a ≤ b) (hB : 0 ≤ B)
    (hw : AbsolutelyContinuousOnInterval w a b)
    (hCone : ∀ᵐ t ∂volume, t ∈ Ioc a b →
      u t * v t < 1 ∧ kruskalAngularSpeed R (u t) (v t) ≤ B ∧
      ∃ du dv dw, HasDerivAt w dw t ∧ du + dv = 1 ∧
        kruskalSquare R (u t) (v t) du dv dw ≤ 0) :
    dist (w b) (w a) ≤ B * (b - a) := by
  rw [dist_eq_norm]
  let D := w b - w a
  change ‖D‖ ≤ B * (b - a)
  by_cases hD : D = 0
  · rw [hD, norm_zero]
    exact mul_nonneg hB (sub_nonneg.mpr hab)
  let L : AngularVector →L[ℝ] ℝ := innerSL ℝ D
  let f := L ∘ w
  have hf : AbsolutelyContinuousOnInterval f a b :=
    L.lipschitzWith.comp_absolutelyContinuousOnInterval hw
  have hbound : ∀ᵐ t ∂volume, t ∈ Ι a b → ‖deriv f t‖ ≤ ‖D‖ * B := by
    filter_upwards [hCone] with t ht hm
    rw [uIoc_of_le hab] at hm
    obtain ⟨hReg, hSpeed, du, dv, dw, hDeriv, hsum, hcausal⟩ := ht hm
    have h := L.hasFDerivAt.comp_hasDerivAt t hDeriv
    change HasDerivAt f (L dw) t at h
    rw [h.deriv, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm D dw).trans
      (mul_le_mul_of_nonneg_left
        ((kruskal_causal_angular_speed hR hReg hsum hcausal).trans hSpeed) (norm_nonneg D))
  have hFTC := intervalIntegral.norm_integral_le_of_norm_le_const_ae hbound
  rw [hf.integral_deriv_eq_sub, abs_of_nonneg (sub_nonneg.mpr hab), Real.norm_eq_abs] at hFTC
  change |⟪D, w b⟫ - ⟪D, w a⟫| ≤ _ at hFTC
  rw [← inner_sub_right, show w b - w a = D by rfl, real_inner_self_eq_norm_sq,
    abs_of_nonneg (sq_nonneg _)] at hFTC
  have hpos : 0 < ‖D‖ := norm_pos_iff.mpr hD
  apply le_of_mul_le_mul_left _ hpos
  nlinarith only [hFTC]

end AECausalEndpoint

#print axioms QuantumPenrose.causal_profile_crosses_later_slice_of_distance_bound
#print axioms QuantumPenrose.causal_angular_distance_bound_ae

section CausalTimeReflection

open scoped NNReal

private def reflectTime : ℝ ≃ₜ ℝ where
  toFun t := -t
  invFun t := -t
  left_inv t := neg_neg t
  right_inv t := neg_neg t
  continuous_toFun := continuous_neg
  continuous_invFun := continuous_neg

private theorem reflectTime_apply (t : ℝ) : reflectTime t = -t := rfl

private theorem kruskalAngularSpeed_reflect (R u v : ℝ) :
    kruskalAngularSpeed R (-u) (-v) = kruskalAngularSpeed R u v := by
  simp only [kruskalAngularSpeed, kruskalAreaRadius, neg_mul_neg]

/-- Time slices strictly between the past and future singularities meet
any causal profile without a regular finite endpoint. The distance bound
allows profiles whose tangent satisfies the cone condition almost everywhere. -/
theorem causal_profile_crosses_central_slice {R t₀ target : ℝ} {S : Set ℝ}
    {u v : ℝ → ℝ} {w : ℝ → AngularVector}
    (hR : 0 < R) (hopen : IsOpen S) (hS : OrdConnected S)
    (ht₀ : t₀ ∈ S) (hcentral : -2 < target ∧ target < 2)
    (hu : MonotoneOn u S) (hv : MonotoneOn v S)
    (htime : ∀ t ∈ S, u t + v t = t) (hReg : ∀ t ∈ S, u t * v t < 1)
    (hSphere : ∀ t ∈ S, w t ∈ Metric.sphere (0 : AngularVector) 1)
    (hDistance : ∀ a ∈ S, ∀ c ∈ S, a ≤ c → ∀ B : ℝ≥0,
      (∀ t ∈ Icc a c, kruskalAngularSpeed R (u t) (v t) ≤ B) →
      dist (w c) (w a) ≤ B * (c - a))
    (hEndless : ∀ b ∈ closure S \ S, ¬ regularCurveEndpoint S u v w b) :
    target ∈ S := by
  rcases lt_trichotomy t₀ target with h | rfl | h
  · exact causal_profile_crosses_later_slice_of_distance_bound hR hopen hS ht₀ h hcentral.2
      hu hv htime hReg hSphere hDistance hEndless
  · exact ht₀
  let T := reflectTime ⁻¹' S
  let U := fun t : ℝ => -u (-t)
  let V := fun t : ℝ => -v (-t)
  let W := fun t : ℝ => w (-t)
  have reflMem (t : ℝ) : t ∈ T ↔ -t ∈ S := Iff.rfl
  have hT : IsOpen T := hopen.preimage reflectTime.continuous
  have hOrd : OrdConnected T := hS.preimage_anti (fun _ _ ht => neg_le_neg ht)
  have hStart : -t₀ ∈ T := by simpa only [reflMem, neg_neg] using ht₀
  have hU : MonotoneOn U T := fun a ha b hb hab =>
    neg_le_neg (hu ((reflMem b).mp hb) ((reflMem a).mp ha) (neg_le_neg hab))
  have hV : MonotoneOn V T := fun a ha b hb hab =>
    neg_le_neg (hv ((reflMem b).mp hb) ((reflMem a).mp ha) (neg_le_neg hab))
  have hTime : ∀ t ∈ T, U t + V t = t := by
    intro t ht
    dsimp only [U, V]
    linarith only [htime (-t) ht]
  have hRegT : ∀ t ∈ T, U t * V t < 1 := by
    intro t ht
    simpa only [U, V, neg_mul_neg] using hReg (-t) ht
  have hSphereT : ∀ t ∈ T, W t ∈ Metric.sphere (0 : AngularVector) 1 :=
    fun t ht => hSphere (-t) ht
  have hDistanceT : ∀ a ∈ T, ∀ c ∈ T, a ≤ c → ∀ B : ℝ≥0,
      (∀ t ∈ Icc a c, kruskalAngularSpeed R (U t) (V t) ≤ B) →
      dist (W c) (W a) ≤ B * (c - a) := by
    intro a ha c hc hac B hB
    have hD := hDistance (-c) hc (-a) ha (neg_le_neg hac) B
    rw [show c - a = -a - -c by ring, dist_comm]
    apply hD
    intro t ht
    have hnt : -t ∈ Icc a c := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa only [U, V, neg_neg, kruskalAngularSpeed_reflect] using hB (-t) hnt
  have hEndT : ∀ b ∈ closure T \ T, ¬ regularCurveEndpoint T U V W b := by
    rintro b ⟨hbCl, hbNot⟩ ⟨q, hq, hω⟩
    have hbS : -b ∈ closure S := by
      change b ∈ reflectTime ⁻¹' closure S
      rw [reflectTime.preimage_closure]
      exact hbCl
    have hr : ((-(nullCoordinates q).1, -(nullCoordinates q).2) : UV) ∈ physicalRegion := by
      change -(nullCoordinates q).1 * -(nullCoordinates q).2 < 1
      rw [neg_mul_neg]
      exact q.1.property
    let q' : KruskalPoint := (⟨(-(nullCoordinates q).1, -(nullCoordinates q).2), hr⟩, q.2)
    have hFlip : Tendsto reflectTime (𝓝[S] (-b)) (𝓝[T] b) := by
      rw [← show reflectTime ⁻¹' T = S by
        ext t
        simp only [T, mem_preimage, reflectTime_apply, neg_neg]]
      rw [Tendsto, reflectTime.isOpenEmbedding.map_nhdsWithin_preimage_eq, reflectTime_apply, neg_neg]
    apply hEndless (-b) ⟨hbS, hbNot⟩
    refine ⟨q', ?_, ?_⟩
    · let flip := fun p : UV => (-p.1, -p.2)
      have hflip : Continuous flip := continuous_fst.neg.prodMk continuous_snd.neg
      exact hflip.continuousAt.tendsto.comp (hq.comp hFlip) |>.congr' (.of_forall fun t => by
        simp [Function.comp_def, flip, U, V, reflectTime_apply])
    · exact (hω.comp hFlip).congr' (.of_forall fun t => by
        simp [W, reflectTime_apply])
  have hHit := causal_profile_crosses_later_slice_of_distance_bound hR hT hOrd hStart
    (neg_lt_neg h) (by linarith [hcentral.1] : -target < 2)
    hU hV hTime hRegT hSphereT hDistanceT hEndT
  simpa only [reflMem, neg_neg] using hHit

end CausalTimeReflection

section KruskalWorldlines

open scoped NNReal

/-- Future causal curves in the regular Kruskal spacetime, parametrized by
the sum of the two null coordinates. The metric condition holds almost
everywhere on each compact parameter interval. -/
structure KruskalCausalWorldline (R : ℝ) where
  domain : Set ℝ
  openDomain : IsOpen domain
  interval : OrdConnected domain
  u : ℝ → ℝ
  v : ℝ → ℝ
  angle : ℝ → AngularVector
  monoU : MonotoneOn u domain
  monoV : MonotoneOn v domain
  time : ∀ t ∈ domain, u t + v t = t
  regular : ∀ t ∈ domain, u t * v t < 1
  onSphere : ∀ t ∈ domain, angle t ∈ Metric.sphere (0 : AngularVector) 1
  angleAC : ∀ a ∈ domain, ∀ b ∈ domain, AbsolutelyContinuousOnInterval angle a b
  cone : ∀ᵐ t ∂volume, t ∈ domain → ∃ du dv dw,
    HasDerivAt u du t ∧ HasDerivAt v dv t ∧ HasDerivAt angle dw t ∧ du + dv = 1 ∧
      kruskalSquare R (u t) (v t) du dv dw ≤ 0

namespace KruskalCausalWorldline

variable {R : ℝ}

def inextendible (c : KruskalCausalWorldline R) : Prop :=
  ∀ t ∈ closure c.domain \ c.domain, ¬ regularCurveEndpoint c.domain c.u c.v c.angle t

def point (c : KruskalCausalWorldline R) {t : ℝ} (ht : t ∈ c.domain) : KruskalPoint :=
  (⟨(c.u t, c.v t), c.regular t ht⟩, ⟨c.angle t, c.onSphere t ht⟩)

def trace (c : KruskalCausalWorldline R) : Set KruskalPoint :=
  {p | ∃ t, ∃ ht : t ∈ c.domain, c.point ht = p}

theorem angular_distance_bound (c : KruskalCausalWorldline R) (hR : 0 < R)
    {a b : ℝ} (ha : a ∈ c.domain) (hb : b ∈ c.domain) (hab : a ≤ b) (B : ℝ≥0)
    (hB : ∀ t ∈ Icc a b, kruskalAngularSpeed R (c.u t) (c.v t) ≤ B) :
    dist (c.angle b) (c.angle a) ≤ B * (b - a) := by
  apply causal_angular_distance_bound_ae hR hab B.coe_nonneg (c.angleAC a ha b hb)
  filter_upwards [c.cone] with t ht hmem
  have hi := Ioc_subset_Icc_self hmem
  have td := c.interval.out ha hb hi
  obtain ⟨du, dv, dw, _, _, hw, htime, hcausal⟩ := ht td
  exact ⟨c.regular t td, hB t hi, du, dv, dw, hw, htime, hcausal⟩

theorem crosses_central_time (c : KruskalCausalWorldline R) (hR : 0 < R) (hc : c.inextendible)
    {t₀ : ℝ} (ht₀ : t₀ ∈ c.domain) {t : ℝ} (ht : -2 < t ∧ t < 2) : t ∈ c.domain :=
  causal_profile_crosses_central_slice hR c.openDomain c.interval ht₀ ht
    c.monoU c.monoV c.time c.regular c.onSphere
    (fun _a ha _b hb hab B => c.angular_distance_bound hR ha hb hab B) hc

end KruskalCausalWorldline

def physicalOuterSlice (v₀ : ℝ) : Set KruskalPoint :=
  {p | (nullCoordinates p).1 + (nullCoordinates p).2 = v₀ ∧ (nullCoordinates p).1 ≤ 0}

def causalOuterDomain (R v₀ : ℝ) : Set KruskalPoint :=
  {p | ∀ c : KruskalCausalWorldline R, c.inextendible → p ∈ c.trace →
    (c.trace ∩ physicalOuterSlice v₀).Nonempty}

theorem wedge_subset_causalOuterDomain {R v₀ : ℝ} (hR : 0 < R) (hv : -2 < v₀ ∧ v₀ < 2)
    {p : KruskalPoint} (hU : (nullCoordinates p).1 ≤ 0) (hV : v₀ ≤ (nullCoordinates p).2) :
    p ∈ causalOuterDomain R v₀ := by
  intro c hc hp
  obtain ⟨t, ht, rfl⟩ := hp
  have hv₀ := c.crosses_central_time hR hc ht hv
  refine ⟨c.point hv₀, ⟨v₀, hv₀, rfl⟩, c.time v₀ hv₀, ?_⟩
  change c.u v₀ ≤ 0
  rcases le_total v₀ t with htmin | htmax
  · exact (c.monoU hv₀ ht htmin).trans hU
  · have h := c.monoV ht hv₀ htmax
    change v₀ ≤ c.v t at hV
    linarith only [c.time v₀ hv₀, h, hV]

private theorem kruskalSquare_swap (R U V du dv : ℝ) (w : AngularVector) :
    kruskalSquare R V U dv du w = kruskalSquare R U V du dv w := by
  simp only [kruskalSquare, kruskalAreaRadius, mul_comm V U]
  ring

namespace KruskalCausalWorldline

variable {R : ℝ}

def fixedU (R u₀ : ℝ) (ω : RoundSphere) : KruskalCausalWorldline R where
  domain := {t | u₀ * (t - u₀) < 1}
  openDomain := isOpen_lt (continuous_const.mul (continuous_id.sub continuous_const)) continuous_const
  interval := by
    constructor
    intro a ha b hb t ht
    change u₀ * (t - u₀) < 1
    rcases le_total 0 u₀ with hn | hp
    · exact (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) hn).trans_lt hb
    · exact (mul_le_mul_of_nonpos_left (sub_le_sub_right ht.1 _) hp).trans_lt ha
  u := fun _ => u₀
  v := fun t => t - u₀
  angle := fun _ => ω.val
  monoU := fun _ _ _ _ _ => le_rfl
  monoV := fun _ _ _ _ h => sub_le_sub_right h _
  time := fun t _ => by ring
  regular := fun _ h => h
  onSphere := fun _ _ => ω.property
  angleAC := fun _ _ _ _ => (LipschitzWith.const ω.val).lipschitzOnWith.absolutelyContinuousOnInterval
  cone := .of_forall fun t _ =>
    ⟨0, 1, 0, hasDerivAt_const t u₀,
      by simpa only [id_eq] using (hasDerivAt_id t).sub_const u₀,
      hasDerivAt_const t ω.val, zero_add 1, by simp [kruskalSquare]⟩

def swapNull (c : KruskalCausalWorldline R) : KruskalCausalWorldline R where
  domain := c.domain
  openDomain := c.openDomain
  interval := c.interval
  u := c.v
  v := c.u
  angle := c.angle
  monoU := c.monoV
  monoV := c.monoU
  time := fun t ht => (add_comm _ _).trans (c.time t ht)
  regular := fun t ht => (mul_comm _ _).trans_lt (c.regular t ht)
  onSphere := c.onSphere
  angleAC := c.angleAC
  cone := c.cone.mono fun t ht hd => by
    obtain ⟨du, dv, dw, hu, hv, hw, hsum, hs⟩ := ht hd
    exact ⟨dv, du, dw, hv, hu, hw, (add_comm _ _).trans hsum,
      (kruskalSquare_swap R _ _ _ _ _).trans_le hs⟩

theorem inextendible_of_continuous_radial (c : KruskalCausalWorldline R)
    (hu : Continuous c.u) (hv : Continuous c.v)
    (hDom : ∀ t, t ∈ c.domain ↔ c.u t * c.v t < 1) : c.inextendible := by
  rintro t ⟨ht, hn⟩ ⟨p, hp, _⟩
  have : NeBot (𝓝[c.domain] t) := mem_closure_iff_nhdsWithin_neBot.mp ht
  have h := tendsto_nhds_unique hp ((hu.prodMk hv).continuousAt.continuousWithinAt :
    Tendsto (fun z => (c.u z, c.v z)) (𝓝[c.domain] t) (𝓝 (c.u t, c.v t)))
  change nullCoordinates p = (c.u t, c.v t) at h
  have hr : (c.u t, c.v t) ∈ physicalRegion := by rw [← h]; exact p.1.property
  exact hn ((hDom t).2 hr)

theorem fixedU_inextendible (R u₀ : ℝ) (ω : RoundSphere) : (fixedU R u₀ ω).inextendible :=
  inextendible_of_continuous_radial _ continuous_const (continuous_id.sub continuous_const)
    (fun _ => Iff.rfl)

theorem fixedV_inextendible (R v₀ : ℝ) (ω : RoundSphere) :
    ((fixedU R v₀ ω).swapNull).inextendible := by
  apply inextendible_of_continuous_radial _
    (continuous_id.sub continuous_const) continuous_const
  intro t
  change v₀ * (t - v₀) < 1 ↔ (t - v₀) * v₀ < 1
  rw [mul_comm v₀]

theorem mem_fixedU_trace (R : ℝ) (p : KruskalPoint) :
    p ∈ (fixedU R (nullCoordinates p).1 p.2).trace := by
  have hreg : (nullCoordinates p).1 * (nullCoordinates p).2 < 1 := p.1.property
  let t := (nullCoordinates p).1 + (nullCoordinates p).2
  have ht : t ∈ (fixedU R (nullCoordinates p).1 p.2).domain := by
    change (nullCoordinates p).1 * (t - (nullCoordinates p).1) < 1
    dsimp only [t]
    rwa [add_sub_cancel_left]
  refine ⟨t, ht, Prod.ext (Subtype.ext ?_) rfl⟩
  exact Prod.ext rfl (by change t - (nullCoordinates p).1 = (nullCoordinates p).2; dsimp [t]; ring)

theorem mem_fixedV_trace (R : ℝ) (p : KruskalPoint) :
    p ∈ (fixedU R (nullCoordinates p).2 p.2).swapNull.trace := by
  have hreg : (nullCoordinates p).2 * (nullCoordinates p).1 < 1 := by
    rw [mul_comm]
    exact p.1.property
  let t := (nullCoordinates p).1 + (nullCoordinates p).2
  have ht : t ∈ (fixedU R (nullCoordinates p).2 p.2).swapNull.domain := by
    change (nullCoordinates p).2 * (t - (nullCoordinates p).2) < 1
    dsimp only [t]
    rwa [add_sub_cancel_right]
  refine ⟨t, ht, Prod.ext (Subtype.ext ?_) rfl⟩
  exact Prod.ext (by change t - (nullCoordinates p).2 = (nullCoordinates p).1; dsimp [t]; ring) rfl

end KruskalCausalWorldline

/-- The outer domain of dependence defined using the actual four-dimensional
causal-curve condition is the closed right outer wedge. -/
theorem mem_causalOuterDomain_iff {R v₀ : ℝ} (hR : 0 < R) (hv : -2 < v₀ ∧ v₀ < 2)
    (p : KruskalPoint) :
    p ∈ causalOuterDomain R v₀ ↔ (nullCoordinates p).1 ≤ 0 ∧ v₀ ≤ (nullCoordinates p).2 := by
  constructor
  · intro hp
    obtain ⟨_, ⟨t, ht, rfl⟩, _, hCutU⟩ := hp _
      (KruskalCausalWorldline.fixedU_inextendible R (nullCoordinates p).1 p.2)
      (KruskalCausalWorldline.mem_fixedU_trace R p)
    obtain ⟨_, ⟨s, hs, rfl⟩, hCutTime, hCutV⟩ := hp _
      (KruskalCausalWorldline.fixedV_inextendible R (nullCoordinates p).2 p.2)
      (KruskalCausalWorldline.mem_fixedV_trace R p)
    change (nullCoordinates p).1 ≤ 0 at hCutU
    change (s - (nullCoordinates p).2) + (nullCoordinates p).2 = v₀ at hCutTime
    change s - (nullCoordinates p).2 ≤ 0 at hCutV
    exact ⟨hCutU, by linarith only [hCutTime, hCutV]⟩
  · exact fun h => wedge_subset_causalOuterDomain hR hv h.1 h.2

theorem interior_causalOuterDomain {R v₀ : ℝ} (hR : 0 < R) (hv : -2 < v₀ ∧ v₀ < 2) :
    interior (causalOuterDomain R v₀) = fourDimensionalOuterWedge v₀ := by
  have hset : causalOuterDomain R v₀ = nullCoordinates ⁻¹' (Iic 0 ×ˢ Ici v₀) := by
    ext p
    exact mem_causalOuterDomain_iff hR hv p
  rw [hset, ← nullCoordinates_open.preimage_interior_eq_interior_preimage nullCoordinates_continuous,
    interior_prod_eq, interior_Iic, interior_Ici]
  rfl

/-- Future boundary of the interior of the actual outer domain of dependence. -/
def causalLightsheet (R v₀ : ℝ) : Set KruskalPoint :=
  frontier (interior (causalOuterDomain R v₀)) \
    chronologicalPast R (interior (causalOuterDomain R v₀))

theorem causalLightsheet_eq {R v₀ : ℝ} (hR : 0 < R) (h₀ : 0 ≤ v₀) (h₂ : v₀ < 2) :
    causalLightsheet R v₀ = fourDimensionalWedgeLightsheet R v₀ := by
  unfold causalLightsheet fourDimensionalWedgeLightsheet
  rw [interior_causalOuterDomain hR ⟨by linarith, h₂⟩]

theorem mem_causalLightsheet_iff {R v₀ : ℝ} (hR : 0 < R) (h₀ : 0 ≤ v₀) (h₂ : v₀ < 2)
    (p : KruskalPoint) :
    p ∈ causalLightsheet R v₀ ↔ (nullCoordinates p).1 = 0 ∧ v₀ ≤ (nullCoordinates p).2 := by
  rw [causalLightsheet_eq hR h₀ h₂]
  exact mem_four_dimensional_future_wedge_boundary hR h₀ p

theorem causalLightsheet_nonempty {R v₀ : ℝ} (hR : 0 < R) (h₀ : 0 ≤ v₀) (h₂ : v₀ < 2) :
    (causalLightsheet R v₀).Nonempty := by
  rw [causalLightsheet_eq hR h₀ h₂]
  exact fourDimensionalWedgeLightsheet_nonempty hR h₀

theorem causalLightsheet_entropy {R v₀ : ℝ} (hR : 0 < R) (h₀ : 0 ≤ v₀) (h₂ : v₀ < 2) :
    continuumCutEntropy (causalLightsheet_nonempty hR h₀ h₂) (1 / 2) = Real.log 2 := by
  rw [continuumCutEntropy_eq, ← continuumCutEntropy_eq
    (fourDimensionalWedgeLightsheet_nonempty hR h₀)]
  exact fourDimensionalWedgeLightsheet_entropy hR h₀

end KruskalWorldlines

/-- The strict mass bound fails when evaluated on the future boundary of
the four-dimensional outer domain of dependence for this two-sector state. -/
theorem causal_lightsheet_quantum_penrose_gap {G M v₀ : ℝ}
    (hG : 0 < G) (hM : 0 < M) (h₀ : 0 < v₀) (h₂ : v₀ < 2) :
    let R := horizonRadius G M
    let L := causalLightsheet R v₀
    ∃ hL : L.Nonempty,
      let S := genEntropy G (horizonArea G M) (continuumCutEntropy hL (1 / 2))
      (∀ p, p ∈ L ↔ (nullCoordinates p).1 = 0 ∧ v₀ ≤ (nullCoordinates p).2) ∧
      Tendsto (admSurfaceMass G R) atTop (𝓝 M) ∧
      (4 * Real.pi * G * M^2 - S = -Real.log 2) ∧
      M < Real.sqrt (S / (4 * Real.pi * G)) := by
  have hR : 0 < horizonRadius G M := by unfold horizonRadius; positivity
  dsimp only
  refine ⟨causalLightsheet_nonempty hR h₀.le h₂, mem_causalLightsheet_iff hR h₀.le h₂,
    adm_mass_at_infinity hG hM, ?_⟩
  rw [causalLightsheet_entropy hR h₀.le h₂]
  simpa only [binaryEntropy_half] using mixed_sector_counterexample (M := M) hG

#print axioms QuantumPenrose.causal_profile_crosses_central_slice
#print axioms QuantumPenrose.interior_causalOuterDomain
#print axioms QuantumPenrose.causalLightsheet_entropy
#print axioms QuantumPenrose.causal_lightsheet_quantum_penrose_gap

section ExteriorCutIntegration

open Matrix


def exteriorNullCoordinates (v₀ x : ℝ) : UV := (v₀ / 2 - x, v₀ / 2 + x)

theorem exteriorNullCoordinates_regular {v₀ x : ℝ} (h₀ : 0 ≤ v₀) (hx : v₀ / 2 ≤ x) :
    exteriorNullCoordinates v₀ x ∈ physicalRegion := by
  have hU : v₀ / 2 - x ≤ 0 := by linarith
  have hV : 0 ≤ v₀ / 2 + x := by linarith
  exact (mul_nonpos_of_nonpos_of_nonneg hU hV).trans_lt zero_lt_one

theorem kruskalAreaRadius_ge_horizon {R U V : ℝ} (hR : 0 < R) (hU : U ≤ 0) (hV : 0 ≤ V) :
    R ≤ kruskalAreaRadius R U V := by
  have hq : 0 ≤ -(U * V) := neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hU hV)
  have h₁ : -1 < -(U * V) := by linarith
  have hs : 1 ≤ kruskalScaledRadius (-(U * V)) := by
    by_contra! h
    have hleft : kruskalScaledRadius (-(U * V)) ∈ Ici (0 : ℝ) :=
      (kruskalScaledRadius_pos h₁).le
    have hright : (1 : ℝ) ∈ Ici (0 : ℝ) := by norm_num
    have hb := kruskalRadiusForward_strictMono hleft hright h
    rw [kruskalScaledRadius_spec h₁] at hb
    have : kruskalRadiusForward 1 = 0 := by simp [kruskalRadiusForward]
    exact (not_lt_of_ge hq) (this ▸ hb)
  unfold kruskalAreaRadius
  exact le_mul_of_one_le_right hR.le hs

def exteriorRadius (R v₀ x : ℝ) : ℝ :=
  kruskalAreaRadius R (exteriorNullCoordinates v₀ x).1 (exteriorNullCoordinates v₀ x).2

def exteriorRadialMetric (R v₀ x : ℝ) : ℝ :=
  kruskalConformalFactor R (kruskalScaledRadius (-
    ((exteriorNullCoordinates v₀ x).1 * (exteriorNullCoordinates v₀ x).2)))

theorem exterior_slice_induced_square (R v₀ x dx : ℝ) (dw : AngularVector) :
    kruskalSquare R (exteriorNullCoordinates v₀ x).1 (exteriorNullCoordinates v₀ x).2
        (-dx) dx dw =
      exteriorRadialMetric R v₀ x * dx^2 + exteriorRadius R v₀ x ^ 2 * ‖dw‖^2 := by
  unfold kruskalSquare exteriorRadius exteriorRadialMetric
  ring

/-- A patch of a comparison cut on the exterior time slice. Its area is
computed from the Gram determinant of the pullback metric. -/
structure ExteriorCutPatch (v₀ : ℝ) where
  x : FaceCoordinates → ℝ
  angle : AngularPatch
  smoothX : ContDiff ℝ 1 x
  smoothAngle : ContDiff ℝ 1 angle
  inExterior : ∀ z ∈ Icc (0 : FaceCoordinates) 1, v₀ / 2 ≤ x z
  onSphere : ∀ z ∈ Icc (0 : FaceCoordinates) 1, ‖euclideanCoordinates (angle z)‖ = 1

namespace ExteriorCutPatch

def areaDensity {v₀ : ℝ} (p : ExteriorCutPatch v₀) (R : ℝ) (z : FaceCoordinates) : ℝ :=
  Real.sqrt (warpedCutGram (exteriorRadialMetric R v₀ (p.x z))
    (exteriorRadius R v₀ (p.x z))
    (fderiv ℝ p.x z (Pi.single 0 1)) (fderiv ℝ p.x z (Pi.single 1 1))
    (fderiv ℝ p.angle z (Pi.single 0 1)) (fderiv ℝ p.angle z (Pi.single 1 1)))

theorem angular_density_le_area {R v₀ : ℝ} (hR : 0 < R) (h₀ : 0 ≤ v₀)
    (p : ExteriorCutPatch v₀) {z : FaceCoordinates} (hz : z ∈ Icc (0 : FaceCoordinates) 1) :
    R^2 * |angularPatchDensity p.angle z| ≤ p.areaDensity R z := by
  have hp := p.inExterior z hz
  have hU : (exteriorNullCoordinates v₀ (p.x z)).1 ≤ 0 := by
    dsimp [exteriorNullCoordinates]; linarith
  have hV : 0 ≤ (exteriorNullCoordinates v₀ (p.x z)).2 := by
    dsimp [exteriorNullCoordinates]; linarith
  have hr : R ≤ exteriorRadius R v₀ (p.x z) := kruskalAreaRadius_ge_horizon hR hU hV
  have ha : 0 ≤ exteriorRadialMetric R v₀ (p.x z) :=
    (kruskalConformalFactor_pos hR (kruskalScaledRadius_pos
      (by linarith [mul_nonpos_of_nonpos_of_nonneg hU hV]))).le
  have hTangents : (fun j : Fin 2 => fderiv ℝ p.angle z (Pi.single j 1)) =
      ![fderiv ℝ p.angle z (Pi.single (0 : Fin 2) 1), fderiv ℝ p.angle z (Pi.single (1 : Fin 2) 1)] := by
    ext j k
    fin_cases j <;> rfl
  unfold angularPatchDensity areaDensity
  rw [hTangents]
  exact warpedCut_angular_area_bound hR.le hr ha (p.onSphere z hz) _ _

private abbrev patchBox := Icc (0 : FaceCoordinates) 1

def area {v₀ : ℝ} (p : ExteriorCutPatch v₀) (R : ℝ) : ℝ :=
  ∫ z in patchBox, p.areaDensity R z

private theorem continuous_patch_tangent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : FaceCoordinates → E} (hf : ContDiff ℝ 1 f) (j : Fin 2) :
    Continuous (fun z => fderiv ℝ f z (Pi.single j 1)) :=
  (hf.continuous_fderiv_apply one_ne_zero).comp (continuous_id.prodMk continuous_const)

theorem angularPatchDensity_continuous {v₀ : ℝ} (p : ExteriorCutPatch v₀) :
    Continuous (angularPatchDensity p.angle) := by
  have hEval (i : Fin 2) := continuous_patch_tangent p.smoothAngle i
  have hDet : (fun z => angularPatchDensity p.angle z) =
      (fun z => Matrix.det (Matrix.of ![p.angle z,
        fderiv ℝ p.angle z (Pi.single (0 : Fin 2) 1),
        fderiv ℝ p.angle z (Pi.single (1 : Fin 2) 1)])) := by
    funext z
    have hrows : (fun j : Fin 2 => fderiv ℝ p.angle z (Pi.single j 1)) =
        ![fderiv ℝ p.angle z (Pi.single (0 : Fin 2) 1),
          fderiv ℝ p.angle z (Pi.single (1 : Fin 2) 1)] := by
      ext j k
      fin_cases j <;> rfl
    unfold angularPatchDensity
    rw [hrows]
    rfl
  change Continuous (fun z => angularPatchDensity p.angle z)
  rw [hDet]
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  fin_cases i
  · exact p.smoothAngle.continuous
  · exact hEval 0
  · exact hEval 1

theorem areaDensity_continuousOn {R v₀ : ℝ} (h₀ : 0 ≤ v₀) (p : ExteriorCutPatch v₀) :
    ContinuousOn (p.areaDensity R) patchBox := by
  have hCoords : Continuous (fun z => exteriorNullCoordinates v₀ (p.x z)) := by
    unfold exteriorNullCoordinates
    exact (continuous_const.sub p.smoothX.continuous).prodMk
      (continuous_const.add p.smoothX.continuous)
  intro z hz
  have hU := exteriorNullCoordinates_regular h₀ (p.inExterior z hz)
  have hR : ContinuousAt (fun y => exteriorRadius R v₀ (p.x y)) z :=
    (kruskalAreaRadius_smoothAt (n := 0) R hU).continuousAt.comp_of_eq (hCoords.continuousAt (x := z)) rfl
  have hA : ContinuousAt (fun y => exteriorRadialMetric R v₀ (p.x y)) z :=
    (kruskalConformalFactor_smoothAt (n := 0) R hU).continuousAt.comp_of_eq (hCoords.continuousAt (x := z)) rfl
  have hX (i : Fin 2) : ContinuousAt (fun y => fderiv ℝ p.x y (Pi.single i 1)) z :=
    (continuous_patch_tangent p.smoothX i).continuousAt
  have hW (i : Fin 2) : Continuous (fun y => fderiv ℝ p.angle y (Pi.single i 1)) :=
    continuous_patch_tangent p.smoothAngle i
  have hDot (i j : Fin 2) :
      ContinuousAt (fun y => fderiv ℝ p.angle y (Pi.single i 1) ⬝ᵥ
        fderiv ℝ p.angle y (Pi.single j 1)) z := ((hW i).dotProduct (hW j)).continuousAt
  apply ContinuousAt.continuousWithinAt
  unfold areaDensity warpedCutGram
  exact ((((hA.mul ((hX 0).pow 2)).add ((hR.pow 2).mul (hDot 0 0))).mul
    ((hA.mul ((hX 1).pow 2)).add ((hR.pow 2).mul (hDot 1 1)))).sub
    ((((hA.mul (hX 0)).mul (hX 1)).add ((hR.pow 2).mul (hDot 0 1))).pow 2)).sqrt

/-- The angular integral of a smooth patch is bounded by its induced area. -/
theorem area_ge_angularIntegral {R v₀ : ℝ} (hR : 0 < R) (h₀ : 0 ≤ v₀)
    (p : ExteriorCutPatch v₀) :
    R^2 * |angularPatchIntegral p.angle| ≤ p.area R := by
  have hAng : IntegrableOn (angularPatchDensity p.angle) patchBox :=
    p.angularPatchDensity_continuous.continuousOn.integrableOn_compact isCompact_Icc
  have hArea : IntegrableOn (p.areaDensity R) patchBox :=
    (p.areaDensity_continuousOn h₀).integrableOn_compact isCompact_Icc
  calc
    _ ≤ R^2 * (∫ z in patchBox, |angularPatchDensity p.angle z|) :=
      mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (sq_nonneg R)
    _ = (∫ z in patchBox, R^2 * |angularPatchDensity p.angle z|) :=
      (integral_const_mul _ _).symm
    _ ≤ _ := integral_mono_ae (hAng.abs.const_mul _) hArea
      ((ae_restrict_mem measurableSet_Icc).mono fun _ hz => p.angular_density_le_area hR h₀ hz)

end ExteriorCutPatch
/-- The oriented angular chain traced by a finite family of smooth exterior
patches. The signs record the orientation of each parameterization. -/
def exteriorAngularChain {ι : Type*} [Fintype ι] {v₀ : ℝ}
    (p : ι → ExteriorCutPatch v₀) (reversed : ι → Bool) : FreeAbelianGroup AngularPatch :=
  ∑ i, (if reversed i then (-1 : ℤ) else 1) • FreeAbelianGroup.of (p i).angle

theorem exteriorPatchArea_ge_of_cubical_homology {ι : Type*} [Fintype ι] {R v₀ : ℝ}
    (hR : 0 < R) (h₀ : 0 ≤ v₀) (p : ι → ExteriorCutPatch v₀) (reversed : ι → Bool)
    {reference : FreeAbelianGroup AngularPatch} {filling : FreeAbelianGroup SmoothSphereCube}
    (hRef : angularCubicalIntegral reference = 4 * Real.pi)
    (hChain : exteriorAngularChain p reversed - reference = angularCubicalBoundary filling) :
    4 * Real.pi * R^2 ≤ ∑ i, (p i).area R := by
  have hInt : angularCubicalIntegral (exteriorAngularChain p reversed) = 4 * Real.pi :=
    (angularCubicalIntegral_eq_of_boundary hChain).trans hRef
  let f : ι → ℝ :=
    fun i => (if reversed i then (-1 : ℤ) else 1) • angularPatchIntegral (p i).angle
  have hf : ∑ i, f i = 4 * Real.pi := by
    simpa only [exteriorAngularChain, f, map_sum, map_zsmul, angularCubicalIntegral,
      FreeAbelianGroup.lift_apply_of] using hInt
  have hsign (i : ι) : |f i| = |angularPatchIntegral (p i).angle| := by
    cases hi : reversed i <;> simp [f, hi]
  calc
    _ = R^2 * |∑ i, f i| := by rw [hf, abs_of_nonneg (by positivity)]; ring
    _ ≤ R^2 * ∑ i, |f i| := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg R)
    _ = ∑ i, R^2 * |angularPatchIntegral (p i).angle| := by simp only [hsign, Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun i _ => (p i).area_ge_angularIntegral hR h₀

end ExteriorCutIntegration

section RoundReference

open Matrix
open scoped Interval

def unitPolarPatch : AngularPatch := fun z =>
  polarSphere (Real.pi * z 0) (2 * Real.pi * z 1)

private theorem unitPolarPatch_differentiable : Differentiable ℝ unitPolarPatch := by
  have h (i : Fin 2) : Differentiable ℝ (fun z : FaceCoordinates => z i) := by
    let L : FaceCoordinates →L[ℝ] ℝ := ContinuousLinearMap.proj i
    exact L.differentiable
  apply differentiable_pi.2
  intro j
  fin_cases j
  · change Differentiable ℝ (fun z : FaceCoordinates =>
      Real.sin (Real.pi * z 0) * Real.cos (2 * Real.pi * z 1))
    fun_prop
  · change Differentiable ℝ (fun z : FaceCoordinates =>
      Real.sin (Real.pi * z 0) * Real.sin (2 * Real.pi * z 1))
    fun_prop
  · change Differentiable ℝ (fun z : FaceCoordinates => Real.cos (Real.pi * z 0))
    fun_prop

private theorem unitPolarPatch_basis_derivatives (z : FaceCoordinates) :
    fderiv ℝ unitPolarPatch z (Pi.single 0 1) =
        Real.pi • polarTheta (Real.pi * z 0) (2 * Real.pi * z 1) ∧
    fderiv ℝ unitPolarPatch z (Pi.single 1 1) =
        (2 * Real.pi) • polarPhi (Real.pi * z 0) (2 * Real.pi * z 1) := by
  have hp (j : Fin 2) : HasDerivAt (fun s : ℝ => z + s • Pi.single j (1 : ℝ))
      (Pi.single j (1 : ℝ)) 0 := by
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add z
  have hder (j : Fin 2) : HasDerivAt (fun s : ℝ => unitPolarPatch (z + s • Pi.single j 1))
      (fderiv ℝ unitPolarPatch z (Pi.single j 1)) 0 := by
    have hAt : HasFDerivAt unitPolarPatch (fderiv ℝ unitPolarPatch z) (z + (0 : ℝ) • Pi.single j 1) := by
      simpa only [zero_smul, add_zero] using (unitPolarPatch_differentiable z).hasFDerivAt
    exact hAt.comp_hasDerivAt 0 (hp j)
  have hline (c y : ℝ) : HasDerivAt (fun s : ℝ => c * (y + s)) c 0 := by
    simpa only [id_eq, zero_add, mul_one] using
      ((hasDerivAt_id (0 : ℝ)).const_add y).const_mul c
  constructor
  · have hcalc := (polarSphere_theta_deriv (Real.pi * z 0) (2 * Real.pi * z 1)).scomp_of_eq 0 (hline Real.pi (z 0)) (by simp)
    have hfun : (fun s => unitPolarPatch (z + s • Pi.single 0 1)) =
        (fun s => polarSphere (Real.pi * (z 0 + s)) (2 * Real.pi * z 1)) := by
      funext s
      simp [unitPolarPatch]
    exact (hder 0).unique (hfun.symm ▸ hcalc)
  · have hcalc := (polarSphere_phi_deriv (Real.pi * z 0) (2 * Real.pi * z 1)).scomp_of_eq 0 (hline (2 * Real.pi) (z 1)) (by simp)
    have hfun : (fun s => unitPolarPatch (z + s • Pi.single 1 1)) =
        (fun s => polarSphere (Real.pi * z 0) (2 * Real.pi * (z 1 + s))) := by
      funext s
      simp [unitPolarPatch]
    exact (hder 1).unique (hfun.symm ▸ hcalc)

theorem unitPolarPatch_density (z : FaceCoordinates) :
    angularPatchDensity unitPolarPatch z = (2 * Real.pi^2) * Real.sin (Real.pi * z 0) := by
  let θ := Real.pi * z 0
  let φ := 2 * Real.pi * z 1
  have hv (j : Fin 2) : fderiv ℝ unitPolarPatch z (Pi.single j 1) =
      ![Real.pi, 2 * Real.pi] j • ![polarTheta θ φ, polarPhi θ φ] j := by
    fin_cases j
    · exact (unitPolarPatch_basis_derivatives z).1
    · exact (unitPolarPatch_basis_derivatives z).2
  unfold angularPatchDensity
  simp_rw [hv]
  rw [ContinuousAlternatingMap.map_smul_univ]
  rw [show unitPolarPatch z = polarSphere θ φ by rfl, polarSphere_angular_density,
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem unitPolarPatch_integral : angularPatchIntegral unitPolarPatch = 4 * Real.pi := by
  unfold angularPatchIntegral
  simp_rw [unitPolarPatch_density]
  have hBox : Icc (0 : FaceCoordinates) 1 = univ.pi (fun _ => Icc (0 : ℝ) 1) := by
    ext z
    simp only [mem_Icc, Set.mem_pi, mem_univ, true_implies]
    exact forall_and.symm
  have hPi : ((volume : Measure FaceCoordinates).restrict (Icc 0 1)) =
      Measure.pi (fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) := by
    rw [hBox, volume_pi, Measure.restrict_pi_pi]
  rw [hPi, integral_const_mul]
  let f : Fin 2 → ℝ → ℝ := ![fun x => Real.sin (Real.pi * x), fun _ => 1]
  have hprod (z : FaceCoordinates) : Real.sin (Real.pi * z 0) = ∏ j, f j (z j) := by
    simp [Fin.prod_univ_two, f]
  simp_rw [hprod, integral_fintype_prod_eq_prod, Fin.prod_univ_two]
  have hOne : (∫ x in Icc (0 : ℝ) 1, (1 : ℝ)) = 1 := by simp
  have hSin : (∫ x in Icc (0 : ℝ) 1, Real.sin (Real.pi * x)) = 2 / Real.pi := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    rw [intervalIntegral.integral_comp_mul_left _ Real.pi_ne_zero, mul_zero, mul_one, integral_sin,
      Real.cos_zero, Real.cos_pi]
    norm_num [div_eq_mul_inv, mul_comm]
  simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, hOne, hSin, mul_one]
  field_simp [Real.pi_ne_zero]
  ring

def roundReferenceChain : FreeAbelianGroup AngularPatch := FreeAbelianGroup.of unitPolarPatch

theorem roundReferenceChain_integral : angularCubicalIntegral roundReferenceChain = 4 * Real.pi :=
  (FreeAbelianGroup.lift_apply_of _ _).trans unitPolarPatch_integral

end RoundReference

/-- Generalized entropy minimality for comparison patches whose oriented
angular chain differs from the round reference by a smooth cubical boundary. -/
theorem causal_lightsheet_minimality_of_cubical_comparison {ι : Type*} [Fintype ι]
    {G M v₀ : ℝ} (hG : 0 < G) (hM : 0 < M) (h₀ : 0 ≤ v₀) (h₂ : v₀ < 2)
    (p : ι → ExteriorCutPatch v₀) (orientationReversed : ι → Bool)
    {filling : FreeAbelianGroup SmoothSphereCube}
    (hComparison : exteriorAngularChain p orientationReversed - roundReferenceChain =
      angularCubicalBoundary filling)
    {comparisonLightsheet : Set KruskalPoint} (hLight : comparisonLightsheet.Nonempty) :
    let R := horizonRadius G M
    let hR : 0 < R := by unfold R horizonRadius; positivity
    genEntropy G (horizonArea G M)
      (continuumCutEntropy (causalLightsheet_nonempty hR h₀ h₂) (1 / 2)) ≤
      genEntropy G (∑ i, (p i).area R) (continuumCutEntropy hLight (1 / 2)) := by
  have hR : 0 < horizonRadius G M := by unfold horizonRadius; positivity
  dsimp only
  simp only [continuumCutEntropy_eq]
  exact exterior_minimality hG
    (exteriorPatchArea_ge_of_cubical_homology hR h₀ p orientationReversed
      roundReferenceChain_integral hComparison) _

#print axioms QuantumPenrose.ExteriorCutPatch.area_ge_angularIntegral
#print axioms QuantumPenrose.exteriorPatchArea_ge_of_cubical_homology
#print axioms QuantumPenrose.roundReferenceChain_integral
#print axioms QuantumPenrose.causal_lightsheet_minimality_of_cubical_comparison

section WeightedArea

open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]

/-- Weighted area of the image of a differentiable planar coordinate
map, with no injectivity assumption. -/
theorem weighted_image_le_jacobian {f : E → E} {f' : E → E →L[ℝ] E}
    {w : E → ℝ≥0∞} {s : Set E} (hs : MeasurableSet s) (hf : Measurable f)
    (hw : Measurable w) (hDiff : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hJac : Measurable (fun x => ENNReal.ofReal |(f' x).det|)) :
    ∫⁻ y in f '' s, w y ∂μ ≤
      ∫⁻ x in s, ENNReal.ofReal |(f' x).det| * w (f x) ∂μ := by
  let J := fun x => ENNReal.ofReal |(f' x).det|
  have hμ : μ.restrict (f '' s) ≤ Measure.map f ((μ.restrict s).withDensity J) := by
    apply Measure.le_iff.mpr
    intro t ht
    rw [Measure.restrict_apply ht, Measure.map_apply hf ht,
      withDensity_apply _ (hf ht), Measure.restrict_restrict (hf ht)]
    rw [inter_comm t, ← Set.image_inter_preimage, inter_comm (f ⁻¹' t)]
    exact addHaar_image_le_lintegral_abs_det_fderiv μ (hs.inter (hf ht))
      (fun x hx => (hDiff x hx.1).mono inter_subset_left)
  apply (lintegral_mono' hμ le_rfl).trans_eq
  rw [lintegral_map hw hf]
  exact lintegral_withDensity_eq_lintegral_mul (μ.restrict s) (f := J) hJac (hw.comp hf)

end WeightedArea

section ExteriorProjection

/-- If a region fills the inner boundary of the exterior slice and excludes
some point on every radial ray, its outer frontier meets every ray. -/
theorem exterior_cut_angular_surjective {x₀ : ℝ}
    {region cut : Set (Ici x₀ × RoundSphere)}
    (hFrontier : frontier region ⊆ cut)
    (hInner : ∀ ω : RoundSphere, (⟨x₀, show x₀ ≤ x₀ from le_rfl⟩, ω) ∈ region)
    (hAway : ∀ ω : RoundSphere, ∃ x : Ici x₀, (x, ω) ∉ region) :
    Prod.snd '' cut = Set.univ := by
  apply subset_antisymm (subset_univ _)
  intro ω _
  let ray : Ici x₀ → Ici x₀ × RoundSphere := fun t => (t, ω)
  have hray : Continuous ray := continuous_id.prodMk continuous_const
  let A := ray ⁻¹' region
  have hA : A.Nonempty := ⟨⟨x₀, show x₀ ≤ x₀ from le_rfl⟩, hInner ω⟩
  obtain ⟨x, hx⟩ := hAway ω
  have hProper : A ≠ univ := fun h => hx (show x ∈ A by rw [h]; exact mem_univ _)
  have : PreconnectedSpace (Ici x₀) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
  obtain ⟨t, ht⟩ := nonempty_frontier_iff.mpr ⟨hA, hProper⟩
  exact ⟨ray t, hFrontier (hray.frontier_preimage_subset region ht), rfl⟩

end ExteriorProjection

#print axioms QuantumPenrose.weighted_image_le_jacobian
#print axioms QuantumPenrose.exterior_cut_angular_surjective

section StereographicDensity

open Real

/-- Area density of the inverse stereographic parameterization, in
coordinates scaled by two relative to the usual unit sphere projection. -/
def stereoAreaWeight (p : ℝ × ℝ) : ℝ := 16 / (4 + p.1^2 + p.2^2)^2

private theorem radialStereoArea :
    (∫ r in Ioi (0 : ℝ), r * (16 / (4 + r^2)^2)) = 2 := by
  let f := fun r : ℝ => -8 * (4 + r^2)⁻¹
  have hF (r : ℝ) : HasDerivAt f (r * (16 / (4 + r^2)^2)) r := by
    have hbase : HasDerivAt (fun t : ℝ => 4 + t^2) (2 * r) r := by
      simpa [Pi.pow_apply, id_eq] using
        ((hasDerivAt_id r).pow 2).const_add (4 : ℝ)
    have hne : 4 + r^2 ≠ 0 := by positivity
    have h := (hbase.inv hne).const_mul (-8 : ℝ)
    convert h using 1
    field_simp
    ring
  have hPow : Tendsto (fun r : ℝ => r^2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hDen : Tendsto (fun r : ℝ => 4 + r^2) atTop atTop := by
    simpa only [add_comm] using tendsto_atTop_add_const_right atTop (4 : ℝ) hPow
  have hLim : Tendsto f atTop (𝓝 0) := by
    simpa only [f, Function.comp_apply, mul_zero] using (tendsto_inv_atTop_zero.comp hDen).const_mul (-8 : ℝ)
  have h := integral_Ioi_of_hasDerivAt_of_nonneg'
    (a := (0 : ℝ)) (fun r _ => hF r)
    (fun r hr => mul_nonneg (le_of_lt hr) (by positivity)) hLim
  convert h using 1
  norm_num [f]

theorem stereoAreaWeight_integral :
    (∫ p : ℝ × ℝ, stereoAreaWeight p) = 4 * Real.pi := by
  rw [← integral_comp_polarCoord_symm stereoAreaWeight]
  have hPolar (p : ℝ × ℝ) :
      p.1 • stereoAreaWeight (polarCoord.symm p) = p.1 * (16 / (4 + p.1^2)^2) := by
    change p.1 * (16 / (4 + (p.1 * Real.cos p.2)^2 + (p.1 * Real.sin p.2)^2)^2) = _
    rw [show 4 + (p.1 * Real.cos p.2)^2 + (p.1 * Real.sin p.2)^2 =
        4 + p.1^2 * (Real.sin p.2 ^ 2 + Real.cos p.2 ^ 2) by ring,
      Real.sin_sq_add_cos_sq, mul_one]
  simp_rw [hPolar]
  have hSplit :
      (fun p : ℝ × ℝ => p.1 * (16 / (4 + p.1^2)^2)) =
      (fun p : ℝ × ℝ => (p.1 * (16 / (4 + p.1^2)^2)) * (fun _ : ℝ => (1 : ℝ)) p.2) := by
    funext p
    rw [mul_one]
  rw [hSplit, polarCoord_target, Measure.volume_eq_prod ℝ ℝ]
  have hProd := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun r : ℝ => r * (16 / (4 + r^2)^2)) (fun _ : ℝ => (1 : ℝ)) (Ioi 0) (Ioo (-Real.pi) Real.pi)
  rw [hProd, radialStereoArea]
  have hLen : (∫ _ : ℝ in Ioo (-Real.pi) Real.pi, (1 : ℝ)) = 2 * Real.pi := by
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
    simp only [smul_eq_mul, mul_one]
    ring
  rw [hLen]
  ring

end StereographicDensity

section StereographicChart

open Matrix

abbrev StereoPlane := ℝ × ℝ
abbrev StereoAmbient := Fin 3 → ℝ

def stereoDenom (p : StereoPlane) : ℝ := 4 + p.1^2 + p.2^2

theorem stereoDenom_pos (p : StereoPlane) : 0 < stereoDenom p := by
  unfold stereoDenom
  positivity

def stereoInverse (p : StereoPlane) : StereoAmbient :=
  ![4 * p.1 / stereoDenom p, 4 * p.2 / stereoDenom p, 1 - 8 / stereoDenom p]

def stereoForward (p : StereoAmbient) : StereoPlane :=
  (2 * p 0 / (1 - p 2), 2 * p 1 / (1 - p 2))

def stereoSphere : Set StereoAmbient := {p | p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1}

theorem stereoInverse_mem_sphere (p : StereoPlane) : stereoInverse p ∈ stereoSphere := by
  change (4 * p.1 / stereoDenom p)^2 + (4 * p.2 / stereoDenom p)^2 +
    (1 - 8 / stereoDenom p)^2 = 1
  field_simp [(stereoDenom_pos p).ne']
  unfold stereoDenom
  ring

theorem stereoInverse_north_ne (p : StereoPlane) : stereoInverse p 2 ≠ 1 := by
  change 1 - 8 / stereoDenom p ≠ 1
  have hh : 0 < 8 / stereoDenom p := div_pos (by norm_num) (stereoDenom_pos p)
  linarith

theorem stereoForward_inverse (p : StereoPlane) : stereoForward (stereoInverse p) = p := by
  have hd := (stereoDenom_pos p).ne'
  ext
  · change 2 * (4 * p.1 / stereoDenom p) / (1 - (1 - 8 / stereoDenom p)) = p.1
    field_simp
    ring
  · change 2 * (4 * p.2 / stereoDenom p) / (1 - (1 - 8 / stereoDenom p)) = p.2
    field_simp
    ring

theorem stereoInverse_forward {p : StereoAmbient} (hp : p ∈ stereoSphere) (hn : p 2 ≠ 1) :
    stereoInverse (stereoForward p) = p := by
  change p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 at hp
  have hden : 1 - p 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
  have h : stereoDenom (stereoForward p) = 8 / (1 - p 2) := by
    unfold stereoDenom stereoForward
    dsimp
    field_simp
    linear_combination 4 * hp
  apply funext
  intro i
  fin_cases i
  · change 4 * (2 * p 0 / (1 - p 2)) / stereoDenom (stereoForward p) = p 0
    rw [h]
    field_simp
    ring
  · change 4 * (2 * p 1 / (1 - p 2)) / stereoDenom (stereoForward p) = p 1
    rw [h]
    field_simp
    ring
  · change 1 - 8 / stereoDenom (stereoForward p) = p 2
    rw [h]
    field_simp
    ring

def stereoDenomD (p : StereoPlane) : StereoPlane →L[ℝ] ℝ :=
  (2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ

def stereoInverseD (p : StereoPlane) : StereoPlane →L[ℝ] StereoAmbient :=
  let d := stereoDenom p
  let L := stereoDenomD p
  ContinuousLinearMap.pi ![
    (4 / d) • ContinuousLinearMap.fst ℝ ℝ ℝ - (4 * p.1 / d^2) • L,
    (4 / d) • ContinuousLinearMap.snd ℝ ℝ ℝ - (4 * p.2 / d^2) • L,
    (8 / d^2) • L]

theorem stereoDenom_hasFDerivAt (p : StereoPlane) : HasFDerivAt stereoDenom (stereoDenomD p) p := by
  unfold stereoDenom stereoDenomD
  have hu : HasFDerivAt (@Prod.fst ℝ ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hv : HasFDerivAt (@Prod.snd ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  convert ((hu.pow 2).const_add 4).add (hv.pow 2) using 1
  norm_num [pow_one]

theorem stereoInverse_hasFDerivAt (p : StereoPlane) :
    HasFDerivAt stereoInverse (stereoInverseD p) p := by
  have hd := (stereoDenom_pos p).ne'
  have hu : HasFDerivAt (@Prod.fst ℝ ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hv : HasFDerivAt (@Prod.snd ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have hinv := (hasDerivAt_inv hd).comp_hasFDerivAt p (stereoDenom_hasFDerivAt p)
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · convert (hu.const_mul 4).mul hinv using 1
    · funext q
      change 4 * q.1 / stereoDenom q = 4 * q.1 * (stereoDenom q)⁻¹
      rw [div_eq_mul_inv]
    · apply ContinuousLinearMap.ext
      intro q
      simp [stereoInverseD, div_eq_mul_inv]
      ring
  · convert (hv.const_mul 4).mul hinv using 1
    · funext q
      change 4 * q.2 / stereoDenom q = 4 * q.2 * (stereoDenom q)⁻¹
      rw [div_eq_mul_inv]
    · apply ContinuousLinearMap.ext
      intro q
      simp [stereoInverseD, div_eq_mul_inv]
      ring
  · convert (hinv.const_mul 8).const_sub 1 using 1
    · funext q
      change 1 - 8 / stereoDenom q = 1 - 8 * (stereoDenom q)⁻¹
      rw [div_eq_mul_inv]
    · apply ContinuousLinearMap.ext
      intro q
      simp [stereoInverseD, div_eq_mul_inv]
      ring

theorem stereoForward_contDiffAt {p : StereoAmbient} (hp : p 2 ≠ 1) :
    ContDiffAt ℝ 1 stereoForward p := by
  have hd : 1 - p 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
  unfold stereoForward
  fun_prop (disch := exact hd)

end StereographicChart

section StereographicJacobian

open Matrix

def stereoE₀ : StereoPlane := (1, 0)
def stereoE₁ : StereoPlane := (0, 1)

theorem stereoSphere_iff_norm (p : StereoAmbient) :
    p ∈ stereoSphere ↔ ‖euclideanCoordinates p‖ = 1 := by
  have hNorm : ‖euclideanCoordinates p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    rfl
  change p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 ↔ _
  rw [← hNorm]
  constructor
  · intro h
    have he := sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans (one_pow 2).symm)
    exact he.resolve_right (by linarith [norm_nonneg (euclideanCoordinates p)])
  · intro h
    rw [h, one_pow]

theorem stereoInverse_angle_norm (p : StereoPlane) : ‖euclideanCoordinates (stereoInverse p)‖ = 1 :=
  (stereoSphere_iff_norm _).mp (stereoInverse_mem_sphere p)

theorem stereoInverse_angularDensity (p : StereoPlane) :
    sphereAngularForm (stereoInverse p) ![stereoInverseD p stereoE₀, stereoInverseD p stereoE₁] =
      -stereoAreaWeight p := by
  change Matrix.det (Matrix.of ![stereoInverse p,
    stereoInverseD p stereoE₀, stereoInverseD p stereoE₁]) = _
  rw [Matrix.det_fin_three]
  simp [stereoInverse, stereoInverseD, stereoE₀, stereoE₁, stereoDenomD, stereoAreaWeight]
  field_simp [(stereoDenom_pos p).ne']
  unfold stereoDenom
  ring

theorem planar_det_eq (A : StereoPlane →L[ℝ] StereoPlane) :
    A.det = (A stereoE₀).1 * (A stereoE₁).2 - (A stereoE₁).1 * (A stereoE₀).2 := by
  change LinearMap.det A.toLinearMap = _
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Module.Basis.coe_finTwoProd_repr, stereoE₀, stereoE₁]

private theorem stereo_decompose (A : StereoPlane →L[ℝ] StereoAmbient) (v : StereoPlane) :
    A v = v.1 • A stereoE₀ + v.2 • A stereoE₁ := by
  have hv : v.1 • stereoE₀ + v.2 • stereoE₁ = v := by simp [stereoE₀, stereoE₁]
  rw [← map_smul, ← map_smul, ← map_add, hv]

theorem sphereAngularForm_planar_comp (ω : StereoAmbient) (B : StereoPlane →L[ℝ] StereoAmbient)
    (A : StereoPlane →L[ℝ] StereoPlane) :
    sphereAngularForm ω ![B (A stereoE₀), B (A stereoE₁)] =
      A.det * sphereAngularForm ω ![B stereoE₀, B stereoE₁] := by
  rw [planar_det_eq, stereo_decompose B (A stereoE₀), stereo_decompose B (A stereoE₁)]
  change Matrix.det (Matrix.of ![ω, _, _]) =
    _ * Matrix.det (Matrix.of ![ω, B stereoE₀, B stereoE₁])
  simp [Matrix.det_fin_three]
  ring

theorem stereo_sphere_pullback_density {a : StereoPlane → StereoAmbient}
    {z : StereoPlane} (hA : DifferentiableAt ℝ a z)
    (hSphere : ∀ᶠ y in 𝓝 z, a y ∈ stereoSphere) (hNorth : a z 2 ≠ 1)
    (F : StereoPlane → StereoPlane) (hF : F =ᶠ[𝓝 z] stereoForward ∘ a) :
    |sphereAngularForm (a z) ![fderiv ℝ a z stereoE₀, fderiv ℝ a z stereoE₁]| =
      |(fderiv ℝ F z).det| * stereoAreaWeight (F z) := by
  have hN : ∀ᶠ y in 𝓝 z, a y 2 ≠ 1 := by
    have hCont : ContinuousAt (fun y => a y 2) z := (continuous_apply 2).continuousAt.comp hA.continuousAt
    exact hCont.eventually_ne hNorth
  have hDiffF : DifferentiableAt ℝ F z :=
    ((stereoForward_contDiffAt hNorth).differentiableAt one_ne_zero).comp z hA |>.congr_of_eventuallyEq hF
  have hEq : stereoInverse ∘ F =ᶠ[𝓝 z] a := by
    filter_upwards [hSphere, hN, hF] with y hs hn hf
    change F y = stereoForward (a y) at hf
    change stereoInverse (F y) = a y
    rw [hf, stereoInverse_forward hs hn]
  have hDiff := (stereoInverse_hasFDerivAt (F z)).comp z hDiffF.hasFDerivAt
  have hD : fderiv ℝ a z = (stereoInverseD (F z)).comp (fderiv ℝ F z) := by
    rw [← hEq.fderiv_eq, hDiff.fderiv]
  have hp := hEq.self_of_nhds
  change stereoInverse (F z) = a z at hp
  rw [← hp, hD]
  change |sphereAngularForm (stereoInverse (F z)) ![
      stereoInverseD (F z) (fderiv ℝ F z stereoE₀), stereoInverseD (F z) (fderiv ℝ F z stereoE₁)]| = _
  rw [sphereAngularForm_planar_comp, stereoInverse_angularDensity, abs_mul, abs_neg,
    abs_of_nonneg (show 0 ≤ stereoAreaWeight (F z) by unfold stereoAreaWeight; positivity)]

end StereographicJacobian

section ExteriorChartArea

open scoped ENNReal

/-- Smooth local coordinates for the radial and angular components of a
comparison surface on the exterior time slice. -/
structure ExteriorChart (v₀ : ℝ) where
  source : Set StereoPlane
  source_open : IsOpen source
  radial : StereoPlane → ℝ
  angular : StereoPlane → StereoAmbient
  smooth_radial : ContDiffOn ℝ 1 radial source
  smooth_angular : ContDiffOn ℝ 1 angular source
  outside : ∀ z ∈ source, v₀ / 2 ≤ radial z
  sphere : ∀ z ∈ source, angular z ∈ stereoSphere

namespace ExteriorChart

variable {v₀ : ℝ}

def density (c : ExteriorChart v₀) (R : ℝ) (z : StereoPlane) : ℝ :=
  Real.sqrt (warpedCutGram (exteriorRadialMetric R v₀ (c.radial z))
    (exteriorRadius R v₀ (c.radial z))
    (fderiv ℝ c.radial z stereoE₀) (fderiv ℝ c.radial z stereoE₁)
    (fderiv ℝ c.angular z stereoE₀) (fderiv ℝ c.angular z stereoE₁))

def area (c : ExteriorChart v₀) (R : ℝ) (s : Set StereoPlane) : ℝ≥0∞ :=
  ∫⁻ z in s, ENNReal.ofReal (c.density R z)

def awayFromNorth (c : ExteriorChart v₀) : Set StereoPlane :=
  c.source ∩ {z | c.angular z 2 ≠ 1}

theorem awayFromNorth_open (c : ExteriorChart v₀) : IsOpen c.awayFromNorth := by
  change IsOpen (c.source ∩ (fun z => c.angular z 2) ⁻¹' ({1} : Set ℝ)ᶜ)
  exact ((continuous_apply 2).comp_continuousOn c.smooth_angular.continuousOn).isOpen_inter_preimage
    c.source_open isClosed_singleton.isOpen_compl

theorem project_contDiffOn (c : ExteriorChart v₀) :
    ContDiffOn ℝ 1 (stereoForward ∘ c.angular) c.awayFromNorth := by
  intro z hz
  have hA := c.smooth_angular.contDiffAt (c.source_open.mem_nhds hz.1)
  exact ((stereoForward_contDiffAt hz.2).comp z hA).contDiffWithinAt

theorem angular_density_bound (c : ExteriorChart v₀) {R : ℝ} (hR : 0 < R) (h₀ : 0 ≤ v₀)
    {z : StereoPlane} (hz : z ∈ c.source) :
    R^2 * |sphereAngularForm (c.angular z)
      ![fderiv ℝ c.angular z stereoE₀, fderiv ℝ c.angular z stereoE₁]| ≤ c.density R z := by
  have hx := c.outside z hz
  have hU : (exteriorNullCoordinates v₀ (c.radial z)).1 ≤ 0 := by
    dsimp [exteriorNullCoordinates]
    linarith
  have hV : 0 ≤ (exteriorNullCoordinates v₀ (c.radial z)).2 := by
    dsimp [exteriorNullCoordinates]
    linarith
  have hr : R ≤ exteriorRadius R v₀ (c.radial z) := kruskalAreaRadius_ge_horizon hR hU hV
  have ha : 0 ≤ exteriorRadialMetric R v₀ (c.radial z) :=
    (kruskalConformalFactor_pos hR (kruskalScaledRadius_pos
      (by linarith [mul_nonpos_of_nonpos_of_nonneg hU hV]))).le
  exact warpedCut_angular_area_bound hR.le hr ha ((stereoSphere_iff_norm _).mp (c.sphere z hz)) _ _

/-- Integrating the sphere area measure over the projected image of one
parameter piece is bounded by its induced area. The piece can be any
measurable subset of the open parameter domain. -/
theorem projected_area_le (c : ExteriorChart v₀) {R : ℝ} (hR : 0 < R) (h₀ : 0 ≤ v₀)
    {s : Set StereoPlane} (hs : MeasurableSet s) (hsub : s ⊆ c.source) :
    ∫⁻ y in (stereoForward ∘ c.angular) '' (s ∩ c.awayFromNorth),
        ENNReal.ofReal (R^2 * stereoAreaWeight y) ≤ c.area R s := by
  classical
  let T := c.awayFromNorth
  let s' := s ∩ T
  let P := stereoForward ∘ c.angular
  let F := T.piecewise P (fun _ => 0)
  let D := T.piecewise (fderiv ℝ P) (fun _ => 0)
  have hT : IsOpen T := c.awayFromNorth_open
  have hDiffP : ContDiffOn ℝ 1 P T := c.project_contDiffOn
  have hF : Measurable F :=
    hDiffP.continuousOn.measurable_piecewise continuousOn_const hT.measurableSet
  have hD : Measurable D := (hDiffP.continuousOn_fderiv_of_isOpen hT le_rfl).measurable_piecewise
    continuousOn_const hT.measurableSet
  have hw : Measurable (fun y => ENNReal.ofReal (R^2 * stereoAreaWeight y)) := by
    apply ENNReal.continuous_ofReal.measurable.comp
    apply Continuous.measurable
    unfold stereoAreaWeight
    fun_prop (disch := first | positivity | (intro x; positivity))
  have hDiff (z : StereoPlane) (hz : z ∈ s') : HasFDerivAt F (D z) z := by
    have he : F =ᶠ[𝓝 z] P := (show ∀ᶠ y in 𝓝 z, y ∈ T from hT.mem_nhds hz.2).mono fun _ h => Set.piecewise_eq_of_mem T P _ h
    have hd := (hDiffP.contDiffAt (hT.mem_nhds hz.2)).differentiableAt one_ne_zero
    simpa only [D, Set.piecewise_eq_of_mem T (fderiv ℝ P) _ hz.2] using
      hd.hasFDerivAt.congr_of_eventuallyEq he
  have hJac : Measurable (fun z => ENNReal.ofReal |(D z).det|) :=
    ENNReal.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp
      (ContinuousLinearMap.continuous_det.measurable.comp hD))
  have hImg : F '' s' = P '' s' :=
    image_congr (fun z hz => Set.piecewise_eq_of_mem T P _ hz.2)
  change (∫⁻ y in P '' s', ENNReal.ofReal (R^2 * stereoAreaWeight y)) ≤ _
  rw [← hImg]
  have hs' : MeasurableSet s' := hs.inter hT.measurableSet
  apply (weighted_image_le_jacobian volume hs' hF hw (fun z hz => (hDiff z hz).hasFDerivWithinAt)
    hJac).trans
  apply le_trans ?_ (lintegral_mono_set (inter_subset_left : s' ⊆ s))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hs'] with z hz
  have hz₀ := hsub hz.1
  have hS : ∀ᶠ y in 𝓝 z, c.angular y ∈ stereoSphere :=
    (show ∀ᶠ y in 𝓝 z, y ∈ c.source from c.source_open.mem_nhds hz₀).mono c.sphere
  have hA := (c.smooth_angular.contDiffAt (c.source_open.mem_nhds hz₀)).differentiableAt one_ne_zero
  have he : F =ᶠ[𝓝 z] stereoForward ∘ c.angular :=
    (show ∀ᶠ y in 𝓝 z, y ∈ T from hT.mem_nhds hz.2).mono fun _ h => Set.piecewise_eq_of_mem T P _ h
  have hEq := stereo_sphere_pullback_density hA hS hz.2.2 F he
  have hD' := (hDiff z hz).fderiv
  rw [← hD', ← ENNReal.ofReal_mul (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = R^2 * (|(fderiv ℝ F z).det| * stereoAreaWeight (F z)) := by ring
    _ ≤ c.density R z := hEq ▸ c.angular_density_bound hR h₀ hz₀

end ExteriorChart

theorem scaled_stereoAreaWeight_lintegral (R : ℝ) :
    ∫⁻ p : StereoPlane, ENNReal.ofReal (R^2 * stereoAreaWeight p) =
      ENNReal.ofReal (4 * Real.pi * R^2) := by
  have hI : Integrable stereoAreaWeight := by
    by_contra h
    have he := stereoAreaWeight_integral
    rw [integral_undef h] at he
    have hPos : 0 < 4 * Real.pi := by positivity
    exact hPos.ne' he.symm
  rw [← ofReal_integral_eq_lintegral_ofReal (hI.const_mul _) (ae_of_all _ fun _ => by
    unfold stereoAreaWeight
    positivity), integral_const_mul, stereoAreaWeight_integral, mul_comm]

/-- A family of chart pieces covering every angular ray has total induced
area at least that of the horizon. No injectivity of the projection is used. -/
theorem exterior_area_ge_of_angular_cover {ι : Type*} [Countable ι] {R v₀ : ℝ}
    (hR : 0 < R) (h₀ : 0 ≤ v₀) (c : ι → ExteriorChart v₀) (piece : ι → Set StereoPlane)
    (hPiece : ∀ i, MeasurableSet (piece i)) (hSub : ∀ i, piece i ⊆ (c i).source)
    (hCover : ∀ y : StereoPlane, ∃ i, ∃ z ∈ piece i, (c i).angular z = stereoInverse y) :
    ENNReal.ofReal (4 * Real.pi * R^2) ≤ ∑' i, (c i).area R (piece i) := by
  let V := fun i => (stereoForward ∘ (c i).angular) '' (piece i ∩ (c i).awayFromNorth)
  have hUniv : (univ : Set StereoPlane) ⊆ ⋃ i, V i := by
    intro y _
    obtain ⟨i, z, hz, hy⟩ := hCover y
    refine mem_iUnion.mpr ⟨i, z, ⟨hz, hSub i hz, ?_⟩, ?_⟩
    · change (c i).angular z 2 ≠ 1
      rw [hy]
      exact stereoInverse_north_ne y
    · change stereoForward ((c i).angular z) = y
      rw [hy, stereoForward_inverse]
  rw [← scaled_stereoAreaWeight_lintegral R, ← setLIntegral_univ]
  apply (lintegral_mono_set hUniv).trans
  apply (lintegral_iUnion_le V _).trans
  exact ENNReal.tsum_le_tsum fun i => (c i).projected_area_le hR h₀ (hPiece i) (hSub i)

end ExteriorChartArea

section ExteriorChartChange

open Matrix
open scoped ENNReal

private theorem planar_linear_decompose {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : StereoPlane →L[ℝ] E) (x : StereoPlane) :
    A x = x.1 • A stereoE₀ + x.2 • A stereoE₁ := by
  have hx : x.1 • stereoE₀ + x.2 • stereoE₁ = x := by simp [stereoE₀, stereoE₁]
  rw [← map_smul, ← map_smul, ← map_add, hx]

theorem warpedCutGram_reparametrize (a r : ℝ)
    (X : StereoPlane →L[ℝ] ℝ) (Y : StereoPlane →L[ℝ] StereoAmbient)
    (A : StereoPlane →L[ℝ] StereoPlane) :
    warpedCutGram a r (X (A stereoE₀)) (X (A stereoE₁)) (Y (A stereoE₀)) (Y (A stereoE₁)) =
      A.det^2 * warpedCutGram a r (X stereoE₀) (X stereoE₁) (Y stereoE₀) (Y stereoE₁) := by
  rw [planar_det_eq, planar_linear_decompose X (A stereoE₀), planar_linear_decompose X (A stereoE₁),
    planar_linear_decompose Y (A stereoE₀), planar_linear_decompose Y (A stereoE₁)]
  simp only [warpedCutGram, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm (Y stereoE₁) (Y stereoE₀)]
  ring

/-- The induced area density has the ordinary Jacobian transformation law. -/
theorem ExteriorChart.density_changeCoordinates {v₀ R : ℝ} {c d : ExteriorChart v₀}
    {F : StereoPlane → StereoPlane} {z : StereoPlane}
    (hFz : F z ∈ d.source) (hF : DifferentiableAt ℝ F z)
    (hX : c.radial =ᶠ[𝓝 z] d.radial ∘ F)
    (hY : c.angular =ᶠ[𝓝 z] d.angular ∘ F) :
    c.density R z = |(fderiv ℝ F z).det| * d.density R (F z) := by
  have hDX := (d.smooth_radial.contDiffAt (d.source_open.mem_nhds hFz)).differentiableAt one_ne_zero
  have hDY := (d.smooth_angular.contDiffAt (d.source_open.mem_nhds hFz)).differentiableAt one_ne_zero
  have hDX' := hDX.hasFDerivAt.comp z hF.hasFDerivAt
  have hDY' := hDY.hasFDerivAt.comp z hF.hasFDerivAt
  have hX' := (hDX'.congr_of_eventuallyEq hX).fderiv
  have hY' := (hDY'.congr_of_eventuallyEq hY).fderiv
  have hxEq : c.radial z = d.radial (F z) := hX.self_of_nhds
  unfold ExteriorChart.density
  rw [hxEq, hX', hY']
  simp only [ContinuousLinearMap.comp_apply]
  rw [warpedCutGram_reparametrize, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- Induced area of a measurable piece is unchanged by an injective
change of coordinates. The formula holds on arbitrary chart overlaps. -/
theorem ExteriorChart.area_changeCoordinates {v₀ R : ℝ} {c d : ExteriorChart v₀}
    {F : StereoPlane → StereoPlane} {s : Set StereoPlane}
    (hs : MeasurableSet s) (hTarget : MapsTo F s d.source)
    (hDiff : ∀ z ∈ s, DifferentiableAt ℝ F z) (hInj : InjOn F s)
    (hX : ∀ z ∈ s, c.radial =ᶠ[𝓝 z] d.radial ∘ F)
    (hY : ∀ z ∈ s, c.angular =ᶠ[𝓝 z] d.angular ∘ F) :
    c.area R s = d.area R (F '' s) := by
  unfold ExteriorChart.area
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (fun z hz => (hDiff z hz).hasFDerivAt.hasFDerivWithinAt) hInj]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hs] with z hz
  rw [ExteriorChart.density_changeCoordinates (hTarget hz) (hDiff z hz) (hX z hz) (hY z hz),
    ENNReal.ofReal_mul (abs_nonneg _)]

end ExteriorChartChange

section ExteriorManifold

open scoped ENNReal Manifold

variable {S : Type*} [TopologicalSpace S] [ChartedSpace StereoPlane S]

/-- The ambient map of a smooth comparison surface, with its topology
induced by the embedding in the exterior time slice. -/
structure ExteriorSurface (v₀ : ℝ) (S : Type*) [TopologicalSpace S] [ChartedSpace StereoPlane S] where
  point : S → Ici (v₀ / 2) × RoundSphere
  embedding : Topology.IsEmbedding point
  radial_smooth : ContMDiff 𝓘(ℝ, StereoPlane) 𝓘(ℝ, ℝ) 1 (fun x => (point x).1.val)
  angular_smooth : ContMDiff 𝓘(ℝ, StereoPlane) 𝓘(ℝ, StereoAmbient) 1
    (fun x => euclideanCoordinates.symm (point x).2.val)

/-- A finite collection of compact chart neighborhoods covering the
comparison surface. Their compactness gives finite coordinate integrals. -/
structure ExteriorChartCover (S : Type*) [TopologicalSpace S] [ChartedSpace StereoPlane S] where
  size : ℕ
  center : Fin size → S
  region : Fin size → Set S
  compact : ∀ i, IsCompact (region i)
  withinChart : ∀ i, region i ⊆ (chartAt StereoPlane (center i)).source
  cover : ⋃ i, region i = Set.univ

theorem exteriorChartCover_nonempty [CompactSpace S] [LocallyCompactSpace S] :
    Nonempty (ExteriorChartCover S) := by
  classical
  choose K hK hInt hSub using fun x : S =>
    exists_compact_subset (chartAt StereoPlane x).open_source (mem_chart_source StereoPlane x)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (K x))
    (fun _ => isOpen_interior) (fun x _ => mem_iUnion.mpr ⟨x, hInt x⟩)
  let e := t.equivFin
  let center : Fin t.card → S := fun i => (e.symm i).val
  refine ⟨⟨t.card, center, fun i => K (center i), fun i => hK _, fun i => hSub _, ?_⟩⟩
  apply subset_antisymm (subset_univ _)
  intro x hx
  obtain ⟨p, hp⟩ := mem_iUnion.mp (ht hx)
  obtain ⟨hpt, hpx⟩ := mem_iUnion.mp hp
  exact mem_iUnion.mpr ⟨e ⟨p, hpt⟩, by simpa [center] using interior_subset hpx⟩

namespace ExteriorChartCover

def piece (A : ExteriorChartCover S) (i : Fin A.size) : Set S := disjointed A.region i

theorem piece_subset (A : ExteriorChartCover S) (i : Fin A.size) : A.piece i ⊆ A.region i :=
  disjointed_subset A.region i

theorem piece_pairwiseDisjoint (A : ExteriorChartCover S) :
    Pairwise (fun i j => Disjoint (A.piece i) (A.piece j)) := disjoint_disjointed A.region

theorem piece_cover (A : ExteriorChartCover S) : ⋃ i, A.piece i = Set.univ :=
  iUnion_disjointed.trans A.cover

theorem piece_measurable [T2Space S] [MeasurableSpace S] [BorelSpace S]
    (A : ExteriorChartCover S) (i : Fin A.size) : MeasurableSet (A.piece i) := by
  unfold piece
  rw [disjointed_eq_inter_compl]
  exact (A.compact i).isClosed.measurableSet.inter
    (MeasurableSet.iInter fun j : Fin A.size => MeasurableSet.iInter fun _ : j < i =>
      (A.compact j).isClosed.measurableSet.compl)

end ExteriorChartCover

namespace ExteriorSurface

def localChart [IsManifold 𝓘(ℝ, StereoPlane) 1 S] {v₀ : ℝ} (σ : ExteriorSurface v₀ S) (p : S) : ExteriorChart v₀ where
  source := (chartAt StereoPlane p).target
  source_open := (chartAt StereoPlane p).open_target
  radial := fun z => (σ.point ((chartAt StereoPlane p).symm z)).1.val
  angular := fun z => euclideanCoordinates.symm (σ.point ((chartAt StereoPlane p).symm z)).2.val
  smooth_radial := (σ.radial_smooth.comp_contMDiffOn (contMDiffOn_chart_symm (x := p))).contDiffOn
  smooth_angular := (σ.angular_smooth.comp_contMDiffOn (contMDiffOn_chart_symm (x := p))).contDiffOn
  outside := fun z _ => (σ.point ((chartAt StereoPlane p).symm z)).1.property
  sphere := fun z _ =>
    (stereoSphere_iff_norm _).mpr (by
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact (mem_sphere_zero_iff_norm.mp (σ.point ((chartAt StereoPlane p).symm z)).2.property))

def chartPiece (p : S) (B : Set S) : Set StereoPlane :=
  (chartAt StereoPlane p).target ∩ (chartAt StereoPlane p).symm ⁻¹' B

theorem chartPiece_measurable [MeasurableSpace S] [BorelSpace S] (p : S) {B : Set S}
    (hB : MeasurableSet B) : MeasurableSet (chartPiece p B) := by
  classical
  let e := chartAt StereoPlane p
  have hm : Measurable (e.target.piecewise e.symm (fun _ => p)) :=
    e.continuousOn_invFun.measurable_piecewise continuousOn_const e.open_target.measurableSet
  have h : chartPiece p B = e.target ∩ (e.target.piecewise e.symm (fun _ => p)) ⁻¹' B := by
    ext z
    constructor
    · rintro ⟨hz, hb⟩
      change z ∈ e.target at hz
      refine ⟨hz, ?_⟩
      change e.target.piecewise e.symm (fun _ => p) z ∈ B
      rwa [Set.piecewise_eq_of_mem _ _ _ hz]
    · rintro ⟨hz, hb⟩
      change e.target.piecewise e.symm (fun _ => p) z ∈ B at hb
      rw [Set.piecewise_eq_of_mem _ _ _ hz] at hb
      exact ⟨hz, hb⟩
  rw [h]
  exact e.open_target.measurableSet.inter (hm hB)

theorem chartPiece_eq_image (p : S) {B : Set S} (hB : B ⊆ (chartAt StereoPlane p).source) :
    chartPiece p B = chartAt StereoPlane p '' B := by
  let e := chartAt StereoPlane p
  ext z
  constructor
  · rintro ⟨hz, hb⟩
    exact ⟨e.symm z, hb, e.right_inv hz⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨e.map_source (hB hx), by
      change e.symm (e x) ∈ B
      rwa [e.left_inv (hB hx)]⟩

def areaWithCover [IsManifold 𝓘(ℝ, StereoPlane) 1 S] {v₀ : ℝ} (σ : ExteriorSurface v₀ S) (R : ℝ) (A : ExteriorChartCover S) : ℝ≥0∞ :=
  ∑' i, (σ.localChart (A.center i)).area R (chartPiece (A.center i) (A.piece i))

theorem areaWithCover_ge_of_surjective [IsManifold 𝓘(ℝ, StereoPlane) 1 S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
    {R v₀ : ℝ} (σ : ExteriorSurface v₀ S) (hR : 0 < R) (h₀ : 0 ≤ v₀)
    (A : ExteriorChartCover S) (hSurj : Function.Surjective (fun x => (σ.point x).2)) :
    ENNReal.ofReal (4 * Real.pi * R^2) ≤ σ.areaWithCover R A := by
  apply exterior_area_ge_of_angular_cover hR h₀ (fun i => σ.localChart (A.center i))
    (fun i => chartPiece (A.center i) (A.piece i))
  · exact fun i => chartPiece_measurable _ (A.piece_measurable i)
  · exact fun _ _ hz => hz.1
  · intro y
    let ω : RoundSphere :=
      ⟨euclideanCoordinates (stereoInverse y), mem_sphere_zero_iff_norm.mpr (stereoInverse_angle_norm y)⟩
    obtain ⟨x, hx⟩ := hSurj ω
    change (σ.point x).2 = ω at hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (show x ∈ ⋃ i, A.piece i by rw [A.piece_cover]; exact mem_univ _)
    have hs := A.withinChart i (A.piece_subset i hi)
    let e := chartAt StereoPlane (A.center i)
    refine ⟨i, e x, ⟨e.map_source hs, ?_⟩, ?_⟩
    · change e.symm (e x) ∈ A.piece i
      rwa [e.left_inv hs]
    · change euclideanCoordinates.symm (σ.point (e.symm (e x))).2.val = stereoInverse y
      rw [e.left_inv hs, hx]
      exact euclideanCoordinates.symm_apply_apply _

theorem angular_surjective_of_enclosing {v₀ : ℝ} (σ : ExteriorSurface v₀ S)
    {region : Set (Ici (v₀ / 2) × RoundSphere)}
    (hCompact : IsCompact (closure region))
    (hFrontier : frontier region ⊆ range σ.point)
    (hInner : ∀ ω : RoundSphere, (⟨v₀ / 2, show v₀ / 2 ≤ v₀ / 2 from le_rfl⟩, ω) ∈ region) :
    Function.Surjective (fun x => (σ.point x).2) := by
  let radial : Ici (v₀ / 2) × RoundSphere → ℝ := fun x => x.1.val
  have hRadial : Continuous radial := continuous_subtype_val.comp continuous_fst
  obtain ⟨C, hC⟩ := hCompact.bddAbove_image hRadial.continuousOn
  have hAway (ω : RoundSphere) : ∃ x : Ici (v₀ / 2), (x, ω) ∉ region := by
    let X := max C (v₀ / 2) + 1
    have hx : v₀ / 2 ≤ X := by
      have hm : v₀ / 2 ≤ max C (v₀ / 2) := le_max_right _ _
      dsimp only [X]
      linarith
    refine ⟨⟨X, hx⟩, ?_⟩
    intro hr
    have hbound := hC (mem_image_of_mem radial (subset_closure hr))
    change X ≤ C at hbound
    have hCmax : C ≤ max C (v₀ / 2) := le_max_left _ _
    dsimp only [X] at hbound
    linarith
  have he := exterior_cut_angular_surjective hFrontier hInner hAway
  intro ω
  obtain ⟨q, ⟨x, rfl⟩, hx⟩ := show ω ∈ Prod.snd '' range σ.point by rw [he]; exact mem_univ _
  exact ⟨x, hx⟩

end ExteriorSurface

end ExteriorManifold

section ExteriorIntrinsicArea

open scoped ENNReal Manifold

variable {S : Type*} [TopologicalSpace S] [ChartedSpace StereoPlane S]
  [IsManifold 𝓘(ℝ, StereoPlane) 1 S]
  [MeasurableSpace S] [BorelSpace S]

namespace ExteriorSurface

/-- Local area on an overlap computed in either manifold chart. -/
theorem localChart_area_eq {v₀ R : ℝ} (σ : ExteriorSurface v₀ S) (p q : S)
    {B : Set S} (hB : MeasurableSet B)
    (hp : B ⊆ (chartAt StereoPlane p).source) (hq : B ⊆ (chartAt StereoPlane q).source) :
    (σ.localChart p).area R (chartPiece p B) = (σ.localChart q).area R (chartPiece q B) := by
  let e := chartAt StereoPlane p
  let d := chartAt StereoPlane q
  let F : StereoPlane → StereoPlane := d ∘ e.symm
  let V := e.target ∩ e.symm ⁻¹' d.source
  have hV : IsOpen V := e.continuousOn_invFun.isOpen_inter_preimage e.open_target d.open_source
  have hSrc : ContMDiffOn 𝓘(ℝ, StereoPlane) 𝓘(ℝ, StereoPlane) 1 e.symm e.target :=
    contMDiffOn_chart_symm (x := p)
  have hTgt : ContMDiffOn 𝓘(ℝ, StereoPlane) 𝓘(ℝ, StereoPlane) 1 d d.source :=
    contMDiffOn_chart (x := q)
  have hF : ContDiffOn ℝ 1 F V :=
    (hTgt.comp (hSrc.mono inter_subset_left) (fun _ hx => hx.2)).contDiffOn
  have hImage : F '' chartPiece p B = chartPiece q B := by
    rw [chartPiece_eq_image _ hp, chartPiece_eq_image _ hq, image_image]
    apply Set.image_congr
    intro x hx
    change d (e.symm (e x)) = d x
    rw [e.left_inv (hp hx)]
  rw [← hImage]
  have hVpiece : chartPiece p B ⊆ V := fun _ hz => ⟨hz.1, hq hz.2⟩
  apply ExteriorChart.area_changeCoordinates (chartPiece_measurable p hB)
  · exact fun z hz => d.map_source (hVpiece hz).2
  · exact fun z hz => (hF.contDiffAt (hV.mem_nhds (hVpiece hz))).differentiableAt one_ne_zero
  · intro x hx y hy hxy
    exact e.symm.injOn hx.1 hy.1 (d.injOn (hVpiece hx).2 (hVpiece hy).2 hxy)
  · intro z hz
    have hn : ∀ᶠ y in 𝓝 z, y ∈ V := hV.mem_nhds (hVpiece hz)
    filter_upwards [hn] with y hy
    change (σ.point (e.symm y)).1.val = (σ.point (d.symm (d (e.symm y)))).1.val
    rw [d.left_inv hy.2]
  · intro z hz
    have hn : ∀ᶠ y in 𝓝 z, y ∈ V := hV.mem_nhds (hVpiece hz)
    filter_upwards [hn] with y hy
    change euclideanCoordinates.symm (σ.point (e.symm y)).2.val =
      euclideanCoordinates.symm (σ.point (d.symm (d (e.symm y)))).2.val
    rw [d.left_inv hy.2]

theorem localChart_area_iUnion {ι : Type*} [Countable ι] {v₀ R : ℝ}
    (σ : ExteriorSurface v₀ S) (p : S) (B : ι → Set S)
    (hB : ∀ i, MeasurableSet (B i)) (hd : Pairwise (fun i j => Disjoint (B i) (B j))) :
    (σ.localChart p).area R (chartPiece p (⋃ i, B i)) =
      ∑' i, (σ.localChart p).area R (chartPiece p (B i)) := by
  have hU : chartPiece p (⋃ i, B i) = ⋃ i, chartPiece p (B i) := by
    unfold chartPiece
    rw [preimage_iUnion, inter_iUnion]
  have hd' : Pairwise (fun i j => Disjoint (chartPiece p (B i)) (chartPiece p (B j))) := by
    intro i j hij
    exact Set.disjoint_left.mpr (fun z hzi hzj => (Set.disjoint_left.mp (hd hij)) hzi.2 hzj.2)
  unfold ExteriorChart.area
  rw [hU, lintegral_iUnion (fun i => chartPiece_measurable p (hB i)) hd']

/-- Two compact chart covers give the same induced area. The common
refinement consists of intersections between their disjoint pieces. -/
theorem areaWithCover_eq [T2Space S] {v₀ R : ℝ} (σ : ExteriorSurface v₀ S)
    (A B : ExteriorChartCover S) : σ.areaWithCover R A = σ.areaWithCover R B := by
  unfold areaWithCover
  have h₁ (i : Fin A.size) :
      (σ.localChart (A.center i)).area R (chartPiece (A.center i) (A.piece i)) =
        ∑' j, (σ.localChart (A.center i)).area R (chartPiece (A.center i) (A.piece i ∩ B.piece j)) := by
    have h := σ.localChart_area_iUnion (R := R) (A.center i) (fun j => A.piece i ∩ B.piece j)
      (fun j => (A.piece_measurable i).inter (B.piece_measurable j))
      (fun j k hjk => (B.piece_pairwiseDisjoint hjk).mono inter_subset_right inter_subset_right)
    rw [← inter_iUnion, B.piece_cover, inter_univ] at h
    exact h
  have h₂ (j : Fin B.size) :
      (σ.localChart (B.center j)).area R (chartPiece (B.center j) (B.piece j)) =
        ∑' i, (σ.localChart (B.center j)).area R (chartPiece (B.center j) (A.piece i ∩ B.piece j)) := by
    have h := σ.localChart_area_iUnion (R := R) (B.center j) (fun i => A.piece i ∩ B.piece j)
      (fun i => (A.piece_measurable i).inter (B.piece_measurable j))
      (fun i k hik => (A.piece_pairwiseDisjoint hik).mono inter_subset_left inter_subset_left)
    rw [← iUnion_inter, A.piece_cover, univ_inter] at h
    exact h
  simp_rw [h₁, h₂]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun j => tsum_congr fun i => ?_
  exact σ.localChart_area_eq (A.center i) (B.center j)
    ((A.piece_measurable i).inter (B.piece_measurable j))
    (inter_subset_left.trans ((A.piece_subset i).trans (A.withinChart i)))
    (inter_subset_right.trans ((B.piece_subset j).trans (B.withinChart j)))

end ExteriorSurface

end ExteriorIntrinsicArea

section ExteriorAreaFiniteness

open Matrix
open scoped ENNReal Manifold

theorem ExteriorChart.density_continuousOn {R v₀ : ℝ} (c : ExteriorChart v₀) (h₀ : 0 ≤ v₀) :
    ContinuousOn (c.density R) c.source := by
  intro z hz
  have hN := c.source_open.mem_nhds hz
  have hRad := c.smooth_radial.continuousOn.continuousAt hN
  have hCoords : ContinuousAt (fun y => exteriorNullCoordinates v₀ (c.radial y)) z :=
    (continuousAt_const.sub hRad).prodMk (continuousAt_const.add hRad)
  have hRegular := exteriorNullCoordinates_regular h₀ (c.outside z hz)
  have hr : ContinuousAt (fun y => exteriorRadius R v₀ (c.radial y)) z :=
    (kruskalAreaRadius_smoothAt (n := 0) R hRegular).continuousAt.comp_of_eq hCoords rfl
  have ha : ContinuousAt (fun y => exteriorRadialMetric R v₀ (c.radial y)) z :=
    (kruskalConformalFactor_smoothAt (n := 0) R hRegular).continuousAt.comp_of_eq hCoords rfl
  have hDx (e : StereoPlane) : ContinuousAt (fun y => fderiv ℝ c.radial y e) z :=
    ((c.smooth_radial.continuousOn_fderiv_of_isOpen c.source_open le_rfl).continuousAt hN).clm_apply
      continuousAt_const
  have hDy (e : StereoPlane) : ContinuousAt (fun y => fderiv ℝ c.angular y e) z :=
    ((c.smooth_angular.continuousOn_fderiv_of_isOpen c.source_open le_rfl).continuousAt hN).clm_apply
      continuousAt_const
  have hDot (e f : StereoPlane) : ContinuousAt
      (fun y => fderiv ℝ c.angular y e ⬝ᵥ fderiv ℝ c.angular y f) z := by
    have hc : Continuous (fun p : StereoAmbient × StereoAmbient => p.1 ⬝ᵥ p.2) :=
      continuous_fst.dotProduct continuous_snd
    exact hc.continuousAt.comp_of_eq ((hDy e).prodMk (hDy f)) rfl
  apply ContinuousAt.continuousWithinAt
  unfold ExteriorChart.density warpedCutGram
  exact ((((ha.mul ((hDx stereoE₀).pow 2)).add ((hr.pow 2).mul (hDot stereoE₀ stereoE₀))).mul
    ((ha.mul ((hDx stereoE₁).pow 2)).add ((hr.pow 2).mul (hDot stereoE₁ stereoE₁)))).sub
    ((((ha.mul (hDx stereoE₀)).mul (hDx stereoE₁)).add ((hr.pow 2).mul
      (hDot stereoE₀ stereoE₁))).pow 2)).sqrt

theorem ExteriorChart.area_lt_top {R v₀ : ℝ} (c : ExteriorChart v₀) (h₀ : 0 ≤ v₀)
    {K : Set StereoPlane} (hK : IsCompact K) (hSub : K ⊆ c.source) :
    c.area R K < ⊤ := by
  have h := (c.density_continuousOn (R := R) h₀).mono hSub
  change (∫⁻ z in K, ENNReal.ofReal (c.density R z)) < ⊤
  rw [← ofReal_integral_eq_lintegral_ofReal (h.integrableOn_compact hK)
    (ae_of_all _ (fun _ => Real.sqrt_nonneg _))]
  exact ENNReal.ofReal_lt_top

variable {S : Type*} [TopologicalSpace S] [ChartedSpace StereoPlane S]
  [IsManifold 𝓘(ℝ, StereoPlane) 1 S]

namespace ExteriorSurface

theorem areaWithCover_lt_top {R v₀ : ℝ} (σ : ExteriorSurface v₀ S) (h₀ : 0 ≤ v₀)
    (A : ExteriorChartCover S) : σ.areaWithCover R A < ⊤ := by
  classical
  unfold areaWithCover
  rw [tsum_fintype]
  apply ENNReal.sum_lt_top.mpr
  intro i _
  let e := chartAt StereoPlane (A.center i)
  have hComp : IsCompact (e '' A.region i) :=
    (A.compact i).image_of_continuousOn (e.continuousOn_toFun.mono (A.withinChart i))
  have hSub : e '' A.region i ⊆ (σ.localChart (A.center i)).source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_source (A.withinChart i hz)
  have hSmall : chartPiece (A.center i) (A.piece i) ⊆ e '' A.region i := by
    rw [chartPiece_eq_image (A.center i) ((A.piece_subset i).trans (A.withinChart i))]
    exact image_mono (A.piece_subset i)
  exact (lintegral_mono_set hSmall).trans_lt
    ((σ.localChart (A.center i)).area_lt_top h₀ hComp hSub)

variable [CompactSpace S] [LocallyCompactSpace S]

/-- Induced area, obtained by integrating the metric density over a compact
chart cover. The value is independent of the chosen cover. -/
def intrinsicArea {v₀ : ℝ} (σ : ExteriorSurface v₀ S) (R : ℝ) : ℝ :=
  (σ.areaWithCover R (Classical.choice (exteriorChartCover_nonempty (S := S)))).toReal

theorem intrinsicArea_eq [T2Space S] [MeasurableSpace S] [BorelSpace S] {R v₀ : ℝ}
    (σ : ExteriorSurface v₀ S) (A : ExteriorChartCover S) :
    σ.intrinsicArea R = (σ.areaWithCover R A).toReal := by
  unfold intrinsicArea
  rw [σ.areaWithCover_eq _ A]

theorem intrinsicArea_ge_of_enclosing [T2Space S] [MeasurableSpace S] [BorelSpace S] {R v₀ : ℝ}
    (σ : ExteriorSurface v₀ S) (hR : 0 < R) (h₀ : 0 ≤ v₀)
    {region : Set (Ici (v₀ / 2) × RoundSphere)} (hCompact : IsCompact (closure region))
    (hFrontier : frontier region ⊆ range σ.point)
    (hInner : ∀ ω : RoundSphere, (⟨v₀ / 2, show v₀ / 2 ≤ v₀ / 2 from le_rfl⟩, ω) ∈ region) :
    4 * Real.pi * R^2 ≤ σ.intrinsicArea R := by
  let A : ExteriorChartCover S := Classical.choice exteriorChartCover_nonempty
  have hfinite := σ.areaWithCover_lt_top (R := R) h₀ A
  have hbound := σ.areaWithCover_ge_of_surjective hR h₀ A
    (σ.angular_surjective_of_enclosing hCompact hFrontier hInner)
  rw [σ.intrinsicArea_eq A]
  have h := ENNReal.toReal_mono hfinite.ne hbound
  rwa [ENNReal.toReal_ofReal (by positivity)] at h

end ExteriorSurface

end ExteriorAreaFiniteness

section ArbitraryExteriorDomain

open scoped NNReal

def kruskalSliceTime (x : KruskalPoint) : ℝ := (nullCoordinates x).1 + (nullCoordinates x).2

theorem kruskalSliceTime_continuous : Continuous kruskalSliceTime :=
  nullCoordinates_continuous.fst.add nullCoordinates_continuous.snd

def centralKruskalSlice (t : ℝ) : Set KruskalPoint := kruskalSliceTime ⁻¹' {t}

def kruskalDomainOfDependence (R : ℝ) (A : Set KruskalPoint) : Set KruskalPoint :=
  {p | ∀ c : KruskalCausalWorldline R, c.inextendible → p ∈ c.trace →
    (c.trace ∩ A).Nonempty}

def futureExteriorBoundary (R : ℝ) (A : Set KruskalPoint) : Set KruskalPoint :=
  frontier (interior (kruskalDomainOfDependence R A)) \
    chronologicalPast R (interior (kruskalDomainOfDependence R A))

namespace KruskalCausalWorldline

variable {R : ℝ}

theorem point_time (c : KruskalCausalWorldline R) {t : ℝ} (ht : t ∈ c.domain) :
    kruskalSliceTime (c.point ht) = t := c.time t ht

theorem radial_point_dist_le (c : KruskalCausalWorldline R) {a b : ℝ}
    (ha : a ∈ c.domain) (hb : b ∈ c.domain) :
    dist (nullCoordinates (c.point ha)) (nullCoordinates (c.point hb)) ≤ dist a b := by
  have h := (causal_radial_lipschitz c.monoU c.monoV c.time).dist_le_mul _ ha _ hb
  change dist (c.u a, c.v a) (c.u b, c.v b) ≤ dist a b
  simpa only [NNReal.coe_one, one_mul] using h

/-- Nearby events have uniformly nearby intersections with the central time
slice, along every inextendible causal curve through each event. -/
theorem central_intersections_near {p : KruskalPoint} {t : ℝ}
    (hR : 0 < R) (ht : -2 < t ∧ t < 2) (hp : kruskalSliceTime p = t)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 p, ∀ c : KruskalCausalWorldline R, c.inextendible → q ∈ c.trace →
      ∃ ht' : t ∈ c.domain, dist (c.point ht') p < ε := by
  let A := kruskalAngularSpeed R (nullCoordinates p).1 (nullCoordinates p).2
  let B : ℝ≥0 := ⟨max A 0 + 1, by linarith [le_max_right A 0]⟩
  have hBpos : 0 < (B : ℝ) := by change 0 < max A 0 + 1; linarith [le_max_right A 0]
  have hBound : A < (B : ℝ) := by change A < max A 0 + 1; linarith [le_max_left A 0]
  have hSpeed : ContinuousAt (fun x : UV => kruskalAngularSpeed R x.1 x.2) (nullCoordinates p) :=
    kruskalAngularSpeed_continuousAt hR p.1.property
  obtain ⟨δ, hδ, hδBound⟩ := Metric.eventually_nhds_iff.mp (hSpeed.eventually_lt continuousAt_const hBound)
  let ρ := min (δ / 2) (ε / 2)
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hqRad : ∀ᶠ q in 𝓝 p, dist (nullCoordinates q) (nullCoordinates p) < ρ :=
    nullCoordinates_continuous.continuousAt (Metric.ball_mem_nhds _ hρ)
  have hqAng : ∀ᶠ q in 𝓝 p, dist q.2 p.2 < ε / 2 :=
    continuous_snd.continuousAt (Metric.ball_mem_nhds _ (by positivity))
  have hqT₁ : ∀ᶠ q in 𝓝 p, dist (kruskalSliceTime q) t < ρ := by
    rw [← hp]
    exact kruskalSliceTime_continuous.continuousAt (Metric.ball_mem_nhds _ hρ)
  have hqT₂ : ∀ᶠ q in 𝓝 p, dist (kruskalSliceTime q) t < ε / (2 * B) := by
    rw [← hp]
    exact kruskalSliceTime_continuous.continuousAt (Metric.ball_mem_nhds _ (by positivity))
  filter_upwards [hqRad, hqAng, hqT₁, hqT₂] with q hrad hang htime htime₂
  intro c hc hq
  obtain ⟨s, hs, rfl⟩ := hq
  simp only [c.point_time hs] at htime htime₂
  have ht' := c.crosses_central_time hR hc hs ht
  refine ⟨ht', ?_⟩
  have hRadEst (a : ℝ) (ha : a ∈ c.domain) (hsa : dist a s ≤ dist s t) :
      dist (nullCoordinates (c.point ha)) (nullCoordinates p) < 2 * ρ :=
    calc
      _ ≤ dist (nullCoordinates (c.point ha)) (nullCoordinates (c.point hs)) +
           dist (nullCoordinates (c.point hs)) (nullCoordinates p) := dist_triangle _ _ _
      _ ≤ dist s t + dist (nullCoordinates (c.point hs)) (nullCoordinates p) :=
        add_le_add_left ((c.radial_point_dist_le ha hs).trans hsa) _
      _ < _ := by linarith
  have hAngEst : dist (c.angle t) (c.angle s) ≤ B * dist s t := by
    rcases le_total s t with hst | hts
    · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
      apply c.angular_distance_bound hR hs ht' hst B
      intro a ha
      have had := c.interval.out hs ht' ha
      have hd : dist a s ≤ dist s t := by
        rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ha.1),
          abs_of_nonpos (sub_nonpos.mpr hst)]
        linarith [ha.2]
      change kruskalAngularSpeed R (nullCoordinates (c.point had)).1 (nullCoordinates (c.point had)).2 ≤ B
      apply (hδBound (y := nullCoordinates (c.point had)) ?_).le
      exact (hRadEst a had hd).trans_le (by dsimp only [ρ]; linarith [min_le_left (δ / 2) (ε / 2)])
    · rw [dist_comm (c.angle t) (c.angle s), Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)]
      apply c.angular_distance_bound hR ht' hs hts B
      intro a ha
      have had := c.interval.out ht' hs ha
      have hd : dist a s ≤ dist s t := by
        rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ha.2),
          abs_of_nonneg (sub_nonneg.mpr hts)]
        linarith [ha.1]
      change kruskalAngularSpeed R (nullCoordinates (c.point had)).1 (nullCoordinates (c.point had)).2 ≤ B
      apply (hδBound (y := nullCoordinates (c.point had)) ?_).le
      exact (hRadEst a had hd).trans_le (by dsimp only [ρ]; linarith [min_le_left (δ / 2) (ε / 2)])
  have hAngD : dist (c.angle t) (c.angle s) < ε / 2 := by
    calc
      _ ≤ (B : ℝ) * dist s t := hAngEst
      _ < (B : ℝ) * (ε / (2 * B)) := mul_lt_mul_of_pos_left htime₂ hBpos
      _ = _ := by field_simp
  rw [Prod.dist_eq, max_lt_iff]
  constructor
  · exact (hRadEst t ht' (dist_comm _ _).le).trans_le
      (by dsimp only [ρ]; linarith [min_le_right (δ / 2) (ε / 2)])
  · change dist (c.angle t) p.2.val < ε
    change dist (c.angle s) p.2.val < ε / 2 at hang
    linarith [dist_triangle (c.angle t) (c.angle s) p.2.val]

end KruskalCausalWorldline

/-- Relative interior on the central slice is spacetime interior of the
domain of dependence. -/
theorem slice_interior_mem_domain_interior {R t : ℝ} {A : Set KruskalPoint}
    {p : KruskalPoint} (hR : 0 < R) (ht : -2 < t ∧ t < 2)
    (hp : kruskalSliceTime p = t) (hA : A ∈ 𝓝[centralKruskalSlice t] p) :
    p ∈ interior (kruskalDomainOfDependence R A) := by
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhdsWithin_iff.mp hA
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [KruskalCausalWorldline.central_intersections_near hR ht hp hε] with q hq
  intro c hc hqc
  obtain ⟨ht', hdist⟩ := hq c hc hqc
  exact ⟨c.point ht', ⟨t, ht', rfl⟩, hBall ⟨hdist, c.point_time ht'⟩⟩

theorem fixedU_bound_on_domain {R u₀ : ℝ} {A : Set KruskalPoint}
    (hA : ∀ p ∈ A, (nullCoordinates p).1 ≤ u₀) :
    ∀ p ∈ kruskalDomainOfDependence R A, (nullCoordinates p).1 ≤ u₀ := by
  intro p hp
  obtain ⟨x, ⟨s, hs, rfl⟩, hx⟩ := hp _
    (KruskalCausalWorldline.fixedU_inextendible R (nullCoordinates p).1 p.2)
    (KruskalCausalWorldline.mem_fixedU_trace R p)
  have h := hA _ hx
  change (nullCoordinates p).1 ≤ u₀ at h
  exact h

/-- At the maximal first null coordinate attained in the closure of an
open exterior slice, the corresponding point belongs to its future boundary. -/
theorem mem_futureExteriorBoundary_of_maximal_U {R t : ℝ} {A : Set KruskalPoint}
    (hR : 0 < R) (ht : -2 < t ∧ t < 2)
    (hTime : ∀ x ∈ A, kruskalSliceTime x = t)
    (hRelOpen : ∀ x ∈ A, A ∈ 𝓝[centralKruskalSlice t] x)
    {p : KruskalPoint} (hp : p ∈ closure A)
    (hU : ∀ x ∈ A, (nullCoordinates x).1 ≤ (nullCoordinates p).1) :
    p ∈ futureExteriorBoundary R A := by
  have hIncl : A ⊆ interior (kruskalDomainOfDependence R A) :=
    fun x hx => slice_interior_mem_domain_interior hR ht (hTime x hx) (hRelOpen x hx)
  have hLim := closure_mono hIncl hp
  have hBound := fixedU_bound_on_domain (R := R) hU
  have hPast : p ∉ chronologicalPast R (interior (kruskalDomainOfDependence R A)) := by
    rintro ⟨y, hy, hxy⟩
    exact (not_lt_of_ge (hBound y (interior_subset hy))) (timelike_null_coordinates_strict hR hxy).1
  have hNotInt : p ∉ interior (kruskalDomainOfDependence R A) := by
    intro he
    let J := interior (kruskalDomainOfDependence R A)
    let U := (nullCoordinates p).1
    have hOpen : IsOpen (nullCoordinates '' J) := nullCoordinates_open J isOpen_interior
    have hNear := hOpen.mem_nhds (show nullCoordinates p ∈ nullCoordinates '' J from ⟨p, he, rfl⟩)
    have hb : nullCoordinates '' J ⊆ Iic U ×ˢ (univ : Set ℝ) := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨hBound y (interior_subset hy), mem_univ _⟩
    have hInt : nullCoordinates p ∈ interior (Iic U ×ˢ (univ : Set ℝ)) :=
      mem_interior_iff_mem_nhds.mpr (mem_of_superset hNear hb)
    rw [interior_prod_eq, interior_Iic, interior_univ] at hInt
    exact (lt_irrefl U) hInt.1
  exact ⟨⟨hLim, fun hx => hNotInt (interior_subset hx)⟩, hPast⟩

end ArbitraryExteriorDomain

section ComparisonLightsheets

abbrev ExteriorPosition (t : ℝ) := Ici (t / 2) × RoundSphere

def exteriorSlicePoint {t : ℝ} (ht : 0 ≤ t) (q : ExteriorPosition t) : KruskalPoint :=
  (⟨exteriorNullCoordinates t q.1.val, exteriorNullCoordinates_regular ht q.1.property⟩, q.2)

def exteriorSlicePosition (t : ℝ) (p : KruskalPoint) : ExteriorPosition t :=
  (⟨max (t / 2) (t / 2 - (nullCoordinates p).1), show t / 2 ≤ _ from le_max_left _ _⟩, p.2)

theorem exteriorSlicePoint_continuous {t : ℝ} (ht : 0 ≤ t) :
    Continuous (exteriorSlicePoint ht) :=
  (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk
    (continuous_const.add (continuous_subtype_val.comp continuous_fst))).subtype_mk _).prodMk continuous_snd

theorem exteriorSlicePosition_continuous (t : ℝ) : Continuous (exteriorSlicePosition t) :=
  ((continuous_const.max (continuous_const.sub nullCoordinates_continuous.fst)).subtype_mk _).prodMk
    continuous_snd

theorem exteriorSlicePoint_time {t : ℝ} (ht : 0 ≤ t) (q : ExteriorPosition t) :
    kruskalSliceTime (exteriorSlicePoint ht q) = t := by
  change t / 2 - q.1.val + (t / 2 + q.1.val) = t
  ring

theorem exteriorSlicePosition_point {t : ℝ} (ht : 0 ≤ t) (q : ExteriorPosition t) :
    exteriorSlicePosition t (exteriorSlicePoint ht q) = q := by
  refine Prod.ext (Subtype.ext ?_) rfl
  change max (t / 2) (t / 2 - (t / 2 - q.1.val)) = q.1.val
  rw [show t / 2 - (t / 2 - q.1.val) = q.1.val by ring, max_eq_right q.1.property]

theorem exteriorSlicePoint_position {t : ℝ} (ht : 0 ≤ t) {p : KruskalPoint}
    (hTime : kruskalSliceTime p = t) (hU : (nullCoordinates p).1 ≤ 0) :
    exteriorSlicePoint ht (exteriorSlicePosition t p) = p := by
  have hx : t / 2 ≤ t / 2 - (nullCoordinates p).1 := by linarith
  have hu : (exteriorSlicePosition t p).1.val = t / 2 - (nullCoordinates p).1 := max_eq_right hx
  refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) rfl
  · change t / 2 - (exteriorSlicePosition t p).1.val = (nullCoordinates p).1
    rw [hu]
    ring
  · change t / 2 + (exteriorSlicePosition t p).1.val = (nullCoordinates p).2
    change (nullCoordinates p).1 + (nullCoordinates p).2 = t at hTime
    rw [hu]
    linarith

theorem exteriorSlice_image_relatively_open {t : ℝ} (ht : 0 ≤ t)
    {outside : Set (ExteriorPosition t)} (hOpen : IsOpen outside)
    (hInner : ∀ ω : RoundSphere,
      (⟨t / 2, show t / 2 ≤ t / 2 from le_rfl⟩, ω) ∉ outside)
    {p : KruskalPoint} (hp : p ∈ exteriorSlicePoint ht '' outside) :
    exteriorSlicePoint ht '' outside ∈ 𝓝[centralKruskalSlice t] p := by
  obtain ⟨q, hq, rfl⟩ := hp
  have hx : t / 2 < q.1.val := by
    rcases (show t / 2 ≤ q.1.val from q.1.property).eq_or_lt with h | h
    · have he : (⟨t / 2, show t / 2 ≤ t / 2 from le_rfl⟩, q.2) = q :=
        Prod.ext (Subtype.ext h) rfl
      exact False.elim (hInner q.2 (he.symm ▸ hq))
    · exact h
  have hup : (nullCoordinates (exteriorSlicePoint ht q)).1 < 0 := by
    change t / 2 - q.1.val < 0
    linarith
  have hu : ∀ᶠ y in 𝓝 (exteriorSlicePoint ht q), (nullCoordinates y).1 < 0 :=
    nullCoordinates_continuous.fst.continuousAt.eventually_lt continuousAt_const hup
  have hh : exteriorSlicePosition t (exteriorSlicePoint ht q) ∈ outside := by
    rw [exteriorSlicePosition_point]
    exact hq
  have hm : ∀ᶠ y in 𝓝 (exteriorSlicePoint ht q), exteriorSlicePosition t y ∈ outside :=
    (exteriorSlicePosition_continuous t).continuousAt (hOpen.mem_nhds hh)
  have hS : ∀ᶠ y in 𝓝[centralKruskalSlice t] (exteriorSlicePoint ht q), y ∈ centralKruskalSlice t :=
    self_mem_nhdsWithin
  filter_upwards [hu.filter_mono nhdsWithin_le_nhds, hm.filter_mono nhdsWithin_le_nhds, hS] with y hy hu hs
  exact ⟨exteriorSlicePosition t y, hu, exteriorSlicePoint_position ht hs hy.le⟩

private theorem exteriorPosition_minimum_in_closure {t : ℝ}
    {outside : Set (ExteriorPosition t)} (hne : outside.Nonempty) :
    ∃ p ∈ closure outside, ∀ q ∈ outside, p.1.val ≤ q.1.val := by
  obtain ⟨z, hz⟩ := hne
  let K : Set (ExteriorPosition t) := Iic z.1 ×ˢ univ
  have hIic : IsCompact (Iic z.1) := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    have h : Subtype.val '' (Iic z.1 : Set (Ici (t / 2))) = Icc (t / 2) z.1.val := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.property, hy⟩
      · intro hx
        exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
    rw [h]
    exact isCompact_Icc
  have hCompact : IsCompact K := hIic.prod isCompact_univ
  have hC : IsCompact (K ∩ closure outside) := hCompact.inter_right isClosed_closure
  have hNonempty : (K ∩ closure outside).Nonempty := ⟨z, ⟨show z.1 ≤ z.1 from le_rfl, mem_univ _⟩, subset_closure hz⟩
  have hCont : Continuous (fun q : ExteriorPosition t => q.1.val) :=
    continuous_subtype_val.comp continuous_fst
  obtain ⟨p, hp, hMin⟩ := hC.exists_isMinOn hNonempty hCont.continuousOn
  refine ⟨p, hp.2, ?_⟩
  intro q hq
  by_cases h : q.1 ≤ z.1
  · exact hMin ⟨⟨h, mem_univ _⟩, subset_closure hq⟩
  · exact (hMin ⟨⟨show z.1 ≤ z.1 from le_rfl, mem_univ _⟩, subset_closure hz⟩).trans (le_of_not_ge h)

def comparisonLightsheet {t : ℝ} (R : ℝ) (ht : 0 ≤ t) (outside : Set (ExteriorPosition t)) :
    Set KruskalPoint := futureExteriorBoundary R (exteriorSlicePoint ht '' outside)

theorem comparisonLightsheet_nonempty {R t : ℝ} (hR : 0 < R) (h₀ : 0 ≤ t) (h₂ : t < 2)
    {outside : Set (ExteriorPosition t)} (hOpen : IsOpen outside) (hNe : outside.Nonempty)
    (hInner : ∀ ω : RoundSphere,
      (⟨t / 2, show t / 2 ≤ t / 2 from le_rfl⟩, ω) ∉ outside) :
    (comparisonLightsheet R h₀ outside).Nonempty := by
  obtain ⟨p, hp, hMin⟩ := exteriorPosition_minimum_in_closure hNe
  refine ⟨exteriorSlicePoint h₀ p, ?_⟩
  apply mem_futureExteriorBoundary_of_maximal_U (t := t) hR ⟨by linarith, h₂⟩
  · rintro _ ⟨q, _, rfl⟩
    exact exteriorSlicePoint_time h₀ q
  · exact fun _ hx => exteriorSlice_image_relatively_open h₀ hOpen hInner hx
  · exact mem_closure_image (exteriorSlicePoint_continuous h₀).continuousAt hp
  · rintro _ ⟨q, hq, rfl⟩
    change t / 2 - q.1.val ≤ t / 2 - p.1.val
    exact sub_le_sub_left (hMin q hq) _

end ComparisonLightsheets

section SmoothExteriorMinimality

open scoped Manifold

variable {S : Type*} [TopologicalSpace S] [ChartedSpace StereoPlane S]

/-- The regular exterior of the bounded region separated off by a
comparison surface. The surface can have several components. -/
structure EnclosingRegion {v₀ : ℝ} (σ : ExteriorSurface v₀ S) where
  region : Set (ExteriorPosition v₀)
  compactClosure : IsCompact (closure region)
  frontierSubset : frontier region ⊆ range σ.point
  containsInner : ∀ ω : RoundSphere,
    (⟨v₀ / 2, show v₀ / 2 ≤ v₀ / 2 from le_rfl⟩, ω) ∈ region

namespace EnclosingRegion

variable {v₀ : ℝ} {σ : ExteriorSurface v₀ S} (cut : EnclosingRegion σ)

def outside : Set (ExteriorPosition v₀) := (closure cut.region)ᶜ

theorem outside_open : IsOpen cut.outside := isClosed_closure.isOpen_compl

theorem outside_nonempty : cut.outside.Nonempty := by
  let radial : ExteriorPosition v₀ → ℝ := fun p => p.1.val
  have hc : Continuous radial := continuous_subtype_val.comp continuous_fst
  obtain ⟨C, hC⟩ := cut.compactClosure.bddAbove_image hc.continuousOn
  let x := max C (v₀ / 2) + 1
  have hx : v₀ / 2 ≤ x := by dsimp [x]; linarith [le_max_right C (v₀ / 2)]
  let ω : RoundSphere :=
    ⟨euclideanCoordinates (stereoInverse 0), mem_sphere_zero_iff_norm.mpr (stereoInverse_angle_norm _)⟩
  refine ⟨(⟨x, hx⟩, ω), ?_⟩
  intro hm
  have h := hC (mem_image_of_mem radial hm)
  change x ≤ C at h
  dsimp only [x] at h
  linarith [le_max_left C (v₀ / 2)]

theorem inner_not_mem_outside (ω : RoundSphere) :
    (⟨v₀ / 2, show v₀ / 2 ≤ v₀ / 2 from le_rfl⟩, ω) ∉ cut.outside :=
  fun h => h (subset_closure (cut.containsInner ω))

theorem lightsheet_nonempty {R : ℝ} (hR : 0 < R) (h₀ : 0 ≤ v₀) (h₂ : v₀ < 2) :
    (comparisonLightsheet R h₀ cut.outside).Nonempty :=
  comparisonLightsheet_nonempty hR h₀ h₂ cut.outside_open cut.outside_nonempty cut.inner_not_mem_outside

end EnclosingRegion

variable
  [IsManifold 𝓘(ℝ, StereoPlane) 1 S] [CompactSpace S] [LocallyCompactSpace S]
  [T2Space S] [MeasurableSpace S] [BorelSpace S]

/-- Generalized entropy comparison for any compact smooth embedded
enclosing surface and any chosen open exterior part of its time slice.
The entropy uses the future boundary of that exterior part's domain. -/
theorem causal_lightsheet_minimality_for_smooth_enclosing_surfaces
    {G M v₀ : ℝ} (hG : 0 < G) (hM : 0 < M) (h₀ : 0 ≤ v₀) (h₂ : v₀ < 2)
    (σ : ExteriorSurface v₀ S) (cut : EnclosingRegion σ)
    {outside : Set (ExteriorPosition v₀)} (hOpen : IsOpen outside) (hNe : outside.Nonempty)
    (hInner : ∀ ω : RoundSphere,
      (⟨v₀ / 2, show v₀ / 2 ≤ v₀ / 2 from le_rfl⟩, ω) ∉ outside) :
    let R := horizonRadius G M
    let hR : 0 < R := by unfold R horizonRadius; positivity
    genEntropy G (horizonArea G M)
      (continuumCutEntropy (causalLightsheet_nonempty hR h₀ h₂) (1 / 2)) ≤
      genEntropy G (σ.intrinsicArea R)
        (continuumCutEntropy (comparisonLightsheet_nonempty hR h₀ h₂ hOpen hNe hInner) (1 / 2)) := by
  have hR : 0 < horizonRadius G M := by unfold horizonRadius; positivity
  dsimp only
  simp only [continuumCutEntropy_eq]
  exact exterior_minimality hG
    (σ.intrinsicArea_ge_of_enclosing hR h₀ cut.compactClosure cut.frontierSubset cut.containsInner) _

theorem causal_lightsheet_minimality_for_enclosing_region
    {G M v₀ : ℝ} (hG : 0 < G) (hM : 0 < M) (h₀ : 0 ≤ v₀) (h₂ : v₀ < 2)
    (σ : ExteriorSurface v₀ S) (cut : EnclosingRegion σ) :
    let R := horizonRadius G M
    let hR : 0 < R := by unfold R horizonRadius; positivity
    genEntropy G (horizonArea G M)
      (continuumCutEntropy (causalLightsheet_nonempty hR h₀ h₂) (1 / 2)) ≤
      genEntropy G (σ.intrinsicArea R)
        (continuumCutEntropy (cut.lightsheet_nonempty hR h₀ h₂) (1 / 2)) := by
  exact causal_lightsheet_minimality_for_smooth_enclosing_surfaces
    hG hM h₀ h₂ σ cut cut.outside_open cut.outside_nonempty cut.inner_not_mem_outside

end SmoothExteriorMinimality

#print axioms QuantumPenrose.stereoInverse_hasFDerivAt
#print axioms QuantumPenrose.stereo_sphere_pullback_density
#print axioms QuantumPenrose.exterior_area_ge_of_angular_cover
#print axioms QuantumPenrose.ExteriorSurface.areaWithCover_eq
#print axioms QuantumPenrose.ExteriorSurface.intrinsicArea_ge_of_enclosing
#print axioms QuantumPenrose.comparisonLightsheet_nonempty
#print axioms QuantumPenrose.causal_lightsheet_minimality_for_enclosing_region

section OuterWedgeCauchySlice

open scoped NNReal

namespace KruskalCausalWorldline

variable {R : ℝ}

def inextendibleWithin (c : KruskalCausalWorldline R) (W : Set KruskalPoint) : Prop :=
  ∀ b ∈ closure c.domain \ c.domain, ∀ q ∈ W,
    Tendsto (fun t => (c.u t, c.v t)) (𝓝[c.domain] b) (𝓝 (nullCoordinates q)) →
    Tendsto c.angle (𝓝[c.domain] b) (𝓝 q.2.val) → False

private theorem limit_null_time (c : KruskalCausalWorldline R) {b : ℝ}
    {p : UV} [NeBot (𝓝[c.domain] b)]
    (h : Tendsto (fun t => (c.u t, c.v t)) (𝓝[c.domain] b) (𝓝 p)) :
    p.1 + p.2 = b := by
  have hA : ∀ᶠ x in 𝓝[c.domain] b, x ∈ c.domain := self_mem_nhdsWithin
  have hId : Tendsto (fun x : ℝ => x) (𝓝[c.domain] b) (𝓝 b) := nhdsWithin_le_nhds
  exact tendsto_nhds_unique
    ((continuous_fst.add continuous_snd).continuousAt.tendsto.comp h)
    (hId.congr' (hA.mono fun x hx => (c.time x hx).symm))

private theorem past_limit_near_central_time (c : KruskalCausalWorldline R) (hR : 0 < R)
    {b t₀ : ℝ} [NeBot (𝓝[c.domain] b)] (hb : -2 < b) (ht₀ : t₀ ∈ c.domain) (hbt : b < t₀) :
    ∃ q : KruskalPoint,
      Tendsto (fun t => (c.u t, c.v t)) (𝓝[c.domain] b) (𝓝 (nullCoordinates q)) ∧
      Tendsto c.angle (𝓝[c.domain] b) (𝓝 q.2.val) := by
  obtain ⟨p, h⟩ := causal_radial_has_finite_limit (b := b) c.monoU c.monoV c.time
  have hU : Tendsto c.u (𝓝[c.domain] b) (𝓝 p.1) := continuous_fst.continuousAt.tendsto.comp h
  have hV : Tendsto c.v (𝓝[c.domain] b) (𝓝 p.2) := continuous_snd.continuousAt.tendsto.comp h
  have hd : ∀ᶠ t in 𝓝[c.domain] b, t ∈ c.domain := self_mem_nhdsWithin
  have hBefore : ∀ᶠ t in 𝓝[c.domain] b, t < t₀ :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hbt)
  have hProd : p.1 * p.2 ≤ 1 := le_of_tendsto (hU.mul hV) (hd.mono fun t ht => (c.regular t ht).le)
  have hRegular : p ∈ physicalRegion :=
    regular_past_endpoint (x := (c.u t₀, c.v t₀)) (c.regular t₀ ht₀)
      (le_of_tendsto hU ((hd.and hBefore).mono fun _ h => c.monoU h.1 ht₀ h.2.le))
      (le_of_tendsto hV ((hd.and hBefore).mono fun _ h => c.monoV h.1 ht₀ h.2.le))
      hProd (by rw [c.limit_null_time h]; exact hb)
  obtain ⟨ω, hω, hωlim⟩ := causal_angular_limit_of_distance_bound hR c.interval c.onSphere
    (fun _a ha _d hd had B => c.angular_distance_bound hR ha hd had B) hRegular h
  exact ⟨(⟨p, hRegular⟩, ⟨ω, hω⟩), h, hωlim⟩

/-- The central exterior slice is Cauchy for the open Kruskal outer wedge:
every future causal curve in the wedge with no endpoint there crosses it
once. The parameters are the central Kruskal time function. -/
theorem crosses_open_wedge_slice (c : KruskalCausalWorldline R) (hR : 0 < R)
    {v₀ : ℝ} (hTime : -2 < v₀ ∧ v₀ < 2) (hn : c.domain.Nonempty)
    (hW : c.trace ⊆ fourDimensionalOuterWedge v₀)
    (hend : c.inextendibleWithin (fourDimensionalOuterWedge v₀)) :
    ∃! t : ℝ, ∃ ht : t ∈ c.domain, kruskalSliceTime (c.point ht) = v₀ := by
  obtain ⟨t₀, ht₀⟩ := hn
  have hHit : v₀ ∈ c.domain := by
    by_contra hm
    have hFst (t : ℝ) (ht : t ∈ c.domain) : c.u t < 0 := (hW ⟨t, ht, rfl⟩).1
    have hSnd (t : ℝ) (ht : t ∈ c.domain) : v₀ < c.v t := (hW ⟨t, ht, rfl⟩).2
    rcases lt_or_gt_of_ne (ne_of_mem_of_not_mem ht₀ hm) with h | h
    · have hUpper : ∀ x ∈ c.domain, x ≤ v₀ := by
        intro x hx
        by_contra! hh
        exact hm (c.interval.out ht₀ hx ⟨h.le, hh.le⟩)
      let b := sSup c.domain
      have hBdd : BddAbove c.domain := ⟨v₀, hUpper⟩
      have hCl : b ∈ closure c.domain := csSup_mem_closure ⟨t₀, ht₀⟩ hBdd
      have hbv : b ≤ v₀ := csSup_le ⟨t₀, ht₀⟩ hUpper
      have hbnot : b ∉ c.domain := by
        intro hb
        have hn : c.domain ∈ 𝓝[>] b := mem_nhdsWithin_of_mem_nhds (c.openDomain.mem_nhds hb)
        obtain ⟨y, hy, hgt⟩ := Filter.nonempty_of_mem (inter_mem hn (self_mem_nhdsWithin : Ioi b ∈ 𝓝[>] b))
        exact (not_lt_of_ge (le_csSup hBdd hy)) hgt
      have htb : t₀ < b := lt_of_le_of_ne (le_csSup hBdd ht₀) (ne_of_mem_of_not_mem ht₀ hbnot)
      have : NeBot (𝓝[c.domain] b) := mem_closure_iff_nhdsWithin_neBot.mp hCl
      obtain ⟨q, hq, hω⟩ := causal_future_limit_is_regular_of_distance_bound hR c.interval
        (hbv.trans_lt hTime.2) ht₀ htb c.monoU c.monoV c.time c.regular c.onSphere
        (fun _a ha _d hd had B => c.angular_distance_bound hR ha hd had B)
      have hd : ∀ᶠ t in 𝓝[c.domain] b, t ∈ c.domain := self_mem_nhdsWithin
      have hAfter : ∀ᶠ t in 𝓝[c.domain] b, t₀ < t :=
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds htb)
      have hV : Tendsto c.v (𝓝[c.domain] b) (𝓝 (nullCoordinates q).2) :=
        continuous_snd.continuousAt.tendsto.comp hq
      have hqv := (hSnd t₀ ht₀).trans_le (ge_of_tendsto hV
        ((hd.and hAfter).mono fun _ h => c.monoV ht₀ h.1 h.2.le))
      have hsum := c.limit_null_time hq
      exact hend b ⟨hCl, hbnot⟩ q ⟨by linarith, hqv⟩ hq hω
    · have hLower : ∀ x ∈ c.domain, v₀ ≤ x := by
        intro x hx
        by_contra! hh
        exact hm (c.interval.out hx ht₀ ⟨hh.le, h.le⟩)
      let b := sInf c.domain
      have hBdd : BddBelow c.domain := ⟨v₀, hLower⟩
      have hCl : b ∈ closure c.domain := csInf_mem_closure ⟨t₀, ht₀⟩ hBdd
      have hbv : v₀ ≤ b := le_csInf ⟨t₀, ht₀⟩ hLower
      have hbnot : b ∉ c.domain := by
        intro hb
        have hn : c.domain ∈ 𝓝[<] b := mem_nhdsWithin_of_mem_nhds (c.openDomain.mem_nhds hb)
        obtain ⟨y, hy, hlt⟩ := Filter.nonempty_of_mem (inter_mem hn (self_mem_nhdsWithin : Iio b ∈ 𝓝[<] b))
        exact (not_lt_of_ge (csInf_le hBdd hy)) hlt
      have hbt : b < t₀ := lt_of_le_of_ne (csInf_le hBdd ht₀) (ne_of_mem_of_not_mem ht₀ hbnot).symm
      have : NeBot (𝓝[c.domain] b) := mem_closure_iff_nhdsWithin_neBot.mp hCl
      obtain ⟨q, hq, hω⟩ := c.past_limit_near_central_time hR (hTime.1.trans_le hbv) ht₀ hbt
      have hd : ∀ᶠ t in 𝓝[c.domain] b, t ∈ c.domain := self_mem_nhdsWithin
      have hBefore : ∀ᶠ t in 𝓝[c.domain] b, t < t₀ :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hbt)
      have hU : Tendsto c.u (𝓝[c.domain] b) (𝓝 (nullCoordinates q).1) :=
        continuous_fst.continuousAt.tendsto.comp hq
      have hqu := (le_of_tendsto hU ((hd.and hBefore).mono fun _ h =>
        c.monoU h.1 ht₀ h.2.le)).trans_lt (hFst t₀ ht₀)
      have hsum := c.limit_null_time hq
      exact hend b ⟨hCl, hbnot⟩ q ⟨hqu, by linarith⟩ hq hω
  exact ⟨v₀, ⟨hHit, c.point_time hHit⟩, fun t ⟨ht, h⟩ => (c.point_time ht).symm.trans h⟩

end KruskalCausalWorldline
end OuterWedgeCauchySlice

section TopologicalMatterResponse

open Matrix

/-- A connected cylinder has one admissible locally constant history
when its endpoint labels agree. Its amplitude uses no metric data. -/
def locallyConstantCylinderKernel {X Metric : Type*} [TopologicalSpace X]
    (x y : X) (_metric : Metric) : Matrix Bool Bool ℂ := by
  classical
  exact fun i j =>
    if ∃ f : ContinuumConfiguration X, f x = i ∧ f y = j then 1 else 0

theorem locallyConstantCylinderKernel_eq_one {X Metric : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (x y : X) (g : Metric) : locallyConstantCylinderKernel x y g = 1 := by
  classical
  ext i j
  have h : (∃ f : ContinuumConfiguration X, f x = i ∧ f y = j) ↔ i = j := by
    constructor
    · rintro ⟨f, hi, hj⟩
      exact hi.symm.trans ((f.apply_eq_of_preconnectedSpace x y).trans hj)
    · rintro rfl
      exact ⟨LocallyConstant.const X i, rfl, rfl⟩
  simp [locallyConstantCylinderKernel, h, Matrix.one_apply]

/-- Effective matter action of the normalized sector state in a metric
background, from its cylinder partition value. -/
def locallyConstantMatterAction {X Metric : Type*} [TopologicalSpace X]
    (x y : X) (p : ℝ) (g : Metric) : ℝ :=
  -Real.log (trace (twoSectorDensity p * locallyConstantCylinderKernel x y g)).re

theorem locallyConstantMatterAction_eq_zero {X Metric : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (x y : X) (p : ℝ) (g : Metric) : locallyConstantMatterAction x y p g = 0 := by
  rw [locallyConstantMatterAction, locallyConstantCylinderKernel_eq_one, mul_one, twoSectorDensity_trace]
  norm_num

/-- The matter action has zero response along every metric variation. -/
theorem locallyConstantMatterAction_metric_variation {X Metric : Type*}
    [TopologicalSpace X] [PreconnectedSpace X] (x y : X) (p : ℝ) (g : ℝ → Metric) (s : ℝ) :
    HasDerivAt (fun t => locallyConstantMatterAction x y p (g t)) 0 s := by
  simp only [locallyConstantMatterAction_eq_zero]
  exact hasDerivAt_const s (0 : ℝ)

end TopologicalMatterResponse

section GraphEntropyVariation

open scoped ENNReal

/-- A smooth scalar area profile can be differentiated after integration
against a finite angular measure. The angular displacement need not be constant. -/
theorem integral_scaled_profile_first_variation {Ω : Type*} [TopologicalSpace Ω]
    [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f : ℝ → ℝ} {df : ℝ} (hsmooth : ContDiffAt ℝ 1 f 0) (hderiv : HasDerivAt f df 0)
    {g : Ω → ℝ} (hg : Continuous g) :
    HasDerivAt (fun s => ∫ ω, f (s * g ω) ∂μ) (df * ∫ ω, g ω ∂μ) 0 := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  let B := max C 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  have hBg (ω : Ω) : ‖g ω‖ ≤ B := (hC ω (mem_univ _)).trans (le_max_left _ _)
  obtain ⟨U, hU, hsU⟩ := hsmooth.contDiffOn (m := 1) le_rfl (by simp)
  obtain ⟨W, hWU, hWopen, hW₀⟩ := mem_nhds_iff.mp hU
  have hcont' : ContinuousAt (deriv f) 0 := by
    have hh := (hsmooth.continuousAt_fderiv one_ne_zero).clm_apply
      (continuousAt_const : ContinuousAt (fun _ : ℝ => (1 : ℝ)) 0)
    exact hh
  let D : ℝ := ‖deriv f 0‖ + 1
  have hD : 0 ≤ D := by positivity
  have hNearD : ∀ᶠ x in 𝓝 (0 : ℝ), ‖deriv f x‖ < D := by
    apply hcont'.norm.eventually_lt continuousAt_const
    dsimp [D]
    linarith
  have hNear : W ∩ {x | ‖deriv f x‖ < D} ∈ 𝓝 (0 : ℝ) := inter_mem (hWopen.mem_nhds hW₀) hNearD
  obtain ⟨δ, hδ, hδNear⟩ := Metric.mem_nhds_iff.mp hNear
  let s := Metric.ball (0 : ℝ) (δ / B)
  have hs : s ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds _ (div_pos hδ hB)
  have hSmall (t : ℝ) (ht : t ∈ s) (ω : Ω) : t * g ω ∈ Metric.ball (0 : ℝ) δ := by
    have ht' : ‖t‖ < δ / B := by
      simpa only [s, Metric.mem_ball, dist_zero_right] using ht
    rw [Metric.mem_ball, dist_zero_right, norm_mul]
    calc
      _ ≤ ‖t‖ * B := mul_le_mul_of_nonneg_left (hBg ω) (norm_nonneg _)
      _ < δ := (lt_div_iff₀ hB).mp ht'
  let F := fun (t : ℝ) (ω : Ω) => f (t * g ω)
  let F' := fun (t : ℝ) (ω : Ω) => deriv f (t * g ω) * g ω
  have hMeas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) μ := by
    filter_upwards [show ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ s from hs] with t ht
    apply Continuous.aestronglyMeasurable
    have hg' : Continuous (fun ω => t * g ω) := continuous_const.mul hg
    exact continuousOn_univ.mp ((hsU.continuousOn.mono hWU).comp hg'.continuousOn
      (fun ω _ => (hδNear (hSmall t ht ω)).1))
  have hInt : Integrable (F 0) μ := by simp [F]
  have hMeas' : AEStronglyMeasurable (F' 0) μ := by
    have hc : Continuous (fun ω => deriv f 0 * g ω) := continuous_const.mul hg
    simpa only [F', zero_mul] using hc.aestronglyMeasurable
  have hbound : ∀ᵐ ω ∂μ, ∀ t ∈ s, ‖F' t ω‖ ≤ D * B := ae_of_all _ fun ω t ht => by
    rw [show F' t ω = deriv f (t * g ω) * g ω by rfl, norm_mul]
    exact mul_le_mul (hδNear (hSmall t ht ω)).2.le (hBg ω) (norm_nonneg _) hD
  have hCalc : ∀ᵐ ω ∂μ, ∀ t ∈ s, HasDerivAt (F · ω) (F' t ω) t := ae_of_all _ fun ω t ht => by
    have hOpen := hWopen.mem_nhds (hδNear (hSmall t ht ω)).1
    have hdiff := ((hsU.mono hWU).contDiffAt hOpen).differentiableAt one_ne_zero
    have hinner : HasDerivAt (fun u : ℝ => u * g ω) (g ω) t := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id t).mul_const (g ω)
    exact hdiff.hasDerivAt.comp t hinner
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hMeas hInt hMeas'
    hbound (integrable_const _) hCalc).2
  simpa [F, F', hderiv.deriv, integral_const_mul] using h

end GraphEntropyVariation

section HorizonIntegratedEntropy

open scoped ENNReal

def roundStereographicPoint (y : StereoPlane) : RoundSphere :=
  ⟨euclideanCoordinates (stereoInverse y), mem_sphere_zero_iff_norm.mpr (stereoInverse_angle_norm y)⟩

theorem roundStereographicPoint_continuous : Continuous roundStereographicPoint := by
  have h : Continuous stereoInverse := continuous_iff_continuousAt.mpr
    (fun y => (stereoInverse_hasFDerivAt y).continuousAt)
  exact (euclideanCoordinates.continuous.comp h).subtype_mk _

/-- The unit sphere area measure in stereographic coordinates. A single
omitted pole has zero measure. -/
def roundAngularMeasure : Measure RoundSphere :=
  Measure.map roundStereographicPoint (volume.withDensity (fun y => ENNReal.ofReal (stereoAreaWeight y)))

theorem roundAngularMeasure_univ : roundAngularMeasure univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [roundAngularMeasure, Measure.map_apply roundStereographicPoint_continuous.measurable
    MeasurableSet.univ, preimage_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  simpa only [one_pow, one_mul, mul_one] using scaled_stereoAreaWeight_lintegral 1

instance : IsFiniteMeasure roundAngularMeasure := ⟨roundAngularMeasure_univ ▸ ENNReal.ofReal_lt_top⟩

theorem roundAngularMeasure_horizon_area (R : ℝ) :
    (∫ _ : RoundSphere, R^2 ∂roundAngularMeasure) = 4 * Real.pi * R^2 := by
  rw [integral_const, measureReal_def, roundAngularMeasure_univ, ENNReal.toReal_ofReal (by positivity)]
  rfl

def shapeCutEntropyFamily (regions : ℝ → Set KruskalPoint) (s : ℝ) : ℝ := by
  classical
  exact if h : (regions s).Nonempty then continuumCutEntropy h (1 / 2) else 0

theorem shapeCutEntropyFamily_constant {regions : ℝ → Set KruskalPoint}
    (h : ∀ᶠ s in 𝓝 (0 : ℝ), (regions s).Nonempty) :
    shapeCutEntropyFamily regions =ᶠ[𝓝 (0 : ℝ)] fun _ => sectorVonNeumannEntropy (1 / 2) := by
  filter_upwards [h] with s hs
  rw [shapeCutEntropyFamily, dite_eq_left hs, continuumCutEntropy_eq]

def nullGraphGeneralizedEntropy (G : ℝ) (density : ℝ → RoundSphere → ℝ)
    (regions : ℝ → Set KruskalPoint) (s : ℝ) : ℝ :=
  genEntropy G (∫ ω, density s ω ∂roundAngularMeasure) (shapeCutEntropyFamily regions s)

/-- First variations of the full area plus quantum entropy functional along
arbitrary continuous angular displacement profiles on the horizon. -/
theorem horizon_null_graph_generalized_entropy_variations {G R v₀ : ℝ}
    {profile : RoundSphere → ℝ} (hProfile : Continuous profile)
    {outgoingRegion ingoingRegion : ℝ → Set KruskalPoint}
    (hOut : ∀ᶠ s in 𝓝 (0 : ℝ), (outgoingRegion s).Nonempty)
    (hIn : ∀ᶠ s in 𝓝 (0 : ℝ), (ingoingRegion s).Nonempty) :
    HasDerivAt (nullGraphGeneralizedEntropy G (fun s ω =>
      kruskalAreaRadius R 0 (v₀ + s * profile ω) ^ 2) outgoingRegion) 0 0 ∧
    HasDerivAt (nullGraphGeneralizedEntropy G (fun s ω =>
      kruskalAreaRadius R (s * profile ω) v₀ ^ 2) ingoingRegion)
      (-(2 * R^2 * v₀ / Real.exp 1) / (4 * G) * (∫ ω, profile ω ∂roundAngularMeasure)) 0 := by
  let f : ℝ → ℝ := fun u => kruskalAreaRadius R u v₀ ^ 2
  have hC : ContDiffAt ℝ 1 f 0 := by
    unfold f
    have hReg : ((0, v₀) : UV).1 * ((0, v₀) : UV).2 < 1 := by simp
    have hMap : ContDiffAt ℝ 1 (fun u : ℝ => (u, v₀)) 0 := contDiffAt_id.prodMk contDiffAt_const
    exact ((kruskalAreaRadius_smoothAt (n := 1) R hReg).fun_comp 0 hMap).pow 2
  have hD : HasDerivAt f (-(2 * R^2 * v₀ / Real.exp 1)) 0 := by
    simpa only [f, mul_one] using ingoing_graph_angular_density_derivative R v₀ 1
  have hVar := integral_scaled_profile_first_variation roundAngularMeasure hC hD hProfile
  have hOutEntropy := (hasDerivAt_const (0 : ℝ) (sectorVonNeumannEntropy (1 / 2))).congr_of_eventuallyEq
    (shapeCutEntropyFamily_constant hOut)
  have hInEntropy := (hasDerivAt_const (0 : ℝ) (sectorVonNeumannEntropy (1 / 2))).congr_of_eventuallyEq
    (shapeCutEntropyFamily_constant hIn)
  constructor
  · unfold nullGraphGeneralizedEntropy genEntropy
    simp_rw [kruskalAreaRadius_on_horizon]
    have h := (hasDerivAt_const (0 : ℝ)
      ((∫ _ : RoundSphere, R^2 ∂roundAngularMeasure) / (4 * G))).add hOutEntropy
    change HasDerivAt (fun s => (∫ _ : RoundSphere, R^2 ∂roundAngularMeasure) / (4 * G) +
      shapeCutEntropyFamily outgoingRegion s) (0 + 0) 0 at h
    simpa only [zero_add] using h
  · unfold nullGraphGeneralizedEntropy genEntropy
    convert (hVar.div_const (4 * G)).add hInEntropy using 1
    simp only [add_zero, div_eq_mul_inv]
    ring

/-- The outgoing expansion vanishes and the ingoing expansion is strictly
negative in the two future null directions. A positive affine
rescaling at a generator multiplies the corresponding value by a
positive factor and preserves these signs. -/
theorem horizon_quantum_expansion_certificate {G R v₀ : ℝ}
    (hG : 0 < G) (hR : 0 < R) (hv₀ : 0 < v₀) :
    ∃ Θout Θin : RoundSphere → ℝ,
      (∀ ω, Θout ω = 0 ∧ Θin ω < 0) ∧
      ∀ (profile : RoundSphere → ℝ), Continuous profile →
      ∀ _ω : RoundSphere,
        HasDerivAt (nullGraphGeneralizedEntropy G
          (fun s x => kruskalAreaRadius R 0 (v₀ + s * profile x) ^ 2)
          (outgoingGraphCut v₀ profile))
          (∫ x, (R^2 / (4 * G)) * Θout x * profile x ∂roundAngularMeasure) 0 ∧
        HasDerivAt (nullGraphGeneralizedEntropy G
          (fun s x => kruskalAreaRadius R (s * profile x) v₀ ^ 2)
          (ingoingGraphCut v₀ profile))
          (∫ x, (R^2 / (4 * G)) * Θin x * profile x ∂roundAngularMeasure) 0 := by
  refine ⟨fun _ => 0, fun _ => -(2 * v₀ / Real.exp 1), ?_, ?_⟩
  · intro _
    exact ⟨rfl, neg_lt_zero.mpr (by positivity)⟩
  · intro profile hp ω
    have hOut : ∀ᶠ s in 𝓝 (0 : ℝ), (outgoingGraphCut v₀ profile s).Nonempty :=
      Eventually.of_forall (fun s => outgoingGraphCut_nonempty v₀ profile s ω)
    have hIn := ingoingGraphCut_eventually_nonempty v₀ profile ω
    obtain ⟨h₁, h₂⟩ := horizon_null_graph_generalized_entropy_variations
      (G := G) (R := R) hp hOut hIn
    refine ⟨?_, ?_⟩
    · simpa only [mul_zero, zero_mul, integral_zero] using h₁
    · rw [integral_const_mul]
      convert h₂ using 1
      field_simp [hG.ne', Real.exp_ne_zero 1]

end HorizonIntegratedEntropy

section AffineHorizonVariation

open Matrix

/-- The radial acceleration in the Eddington-Finkelstein chart. The first
two entries are advanced time and area radius. -/
def efGeodesicAcceleration (f df r sine cosine : ℝ) (velocity accel : Fin 4 → ℝ)
    (j : Fin 4) : ℝ :=
  accel j + ∑ k : Fin 4, ∑ l : Fin 4, efGamma f df r sine cosine j k l * velocity k * velocity l

theorem ef_ingoing_radial_is_affine (R r sine cosine : ℝ) (j : Fin 4) :
    efGeodesicAcceleration (1 - R / r) (R / r^2) r sine cosine ![0, -1, 0, 0]
      (fun _ => 0) j = 0 := by
  fin_cases j <;> norm_num [efGeodesicAcceleration, efGamma, Fin.sum_univ_succ]

/-- With area radius fixed at the horizon, the Kruskal V coordinate is
affine along its future outgoing generator. -/
theorem ef_outgoing_horizon_is_affine {R V : ℝ} (_hR : 0 < R) (hV : 0 < V)
    (sine cosine : ℝ) (j : Fin 4) :
    efGeodesicAcceleration 0 R⁻¹ R sine cosine
      ![2 * R / V, 0, 0, 0] ![-2 * R / V^2, 0, 0, 0] j = 0 := by
  fin_cases j <;> norm_num [efGeodesicAcceleration, efGamma, Fin.sum_univ_succ]
  field_simp [_hR.ne', hV.ne']
  ring

def ingoingAffineNullCoordinate (R v₀ s : ℝ) : ℝ :=
  - kruskalRadiusForward ((R - s) / R) / v₀

theorem ingoingAffineNullCoordinate_regular {R v₀ s : ℝ} (hR : 0 < R) (hV : 0 < v₀)
    (hs : s < R) : ingoingAffineNullCoordinate R v₀ s * v₀ < 1 := by
  have dy : 0 < (R - s) / R := by positivity
  have h := kruskalRadiusForward_strictMono (show (0 : ℝ) ∈ Ici 0 by norm_num)
    (show (R - s) / R ∈ Ici 0 from dy.le) dy
  have h0 : kruskalRadiusForward 0 = -1 := by simp [kruskalRadiusForward]
  rw [h0] at h
  unfold ingoingAffineNullCoordinate
  rw [div_mul_cancel₀ _ hV.ne']
  linarith

theorem ingoingAffineRadius {R v₀ s : ℝ} (hR : 0 < R) (hV : 0 < v₀)
    (hs : s < R) :
    kruskalAreaRadius R (ingoingAffineNullCoordinate R v₀ s) v₀ = R - s := by
  have hr := ingoingAffineNullCoordinate_regular hR hV hs
  have hq : -1 < -(ingoingAffineNullCoordinate R v₀ s * v₀) := by linarith
  have he : -(ingoingAffineNullCoordinate R v₀ s * v₀) = kruskalRadiusForward ((R - s) / R) := by
    unfold ingoingAffineNullCoordinate
    rw [div_mul_cancel₀ _ hV.ne', neg_neg]
  have href : (R - s) / R ∈ Ici (0 : ℝ) := (div_pos (sub_pos.mpr hs) hR).le
  have hroot : kruskalScaledRadius (-(ingoingAffineNullCoordinate R v₀ s * v₀)) ∈ Ici (0 : ℝ) :=
    (kruskalScaledRadius_pos hq).le
  have hx := kruskalRadiusForward_strictMono.injOn hroot href ((kruskalScaledRadius_spec hq).trans he)
  rw [kruskalAreaRadius, hx]
  field_simp

def ingoingAffineGraphCut (R v₀ : ℝ) (profile : RoundSphere → ℝ) (s : ℝ) : Set KruskalPoint :=
  {p | (nullCoordinates p).1 = ingoingAffineNullCoordinate R v₀ (s * profile p.2) ∧
        (nullCoordinates p).2 = v₀}

theorem ingoingAffineGraphCut_eventually_nonempty {R v₀ : ℝ} (hR : 0 < R) (hV : 0 < v₀)
    (profile : RoundSphere → ℝ) (ω : RoundSphere) :
    ∀ᶠ s in 𝓝 (0 : ℝ), (ingoingAffineGraphCut R v₀ profile s).Nonempty := by
  have hc : ContinuousAt (fun s => s * profile ω) 0 := continuousAt_id.mul continuousAt_const
  have h : ∀ᶠ s in 𝓝 (0 : ℝ), s * profile ω < R :=
    hc.eventually_lt continuousAt_const (by simpa only [zero_mul] using hR)
  filter_upwards [h] with s hs
  exact ⟨(⟨(ingoingAffineNullCoordinate R v₀ (s * profile ω), v₀),
    ingoingAffineNullCoordinate_regular hR hV hs⟩, ω), rfl, rfl⟩

/-- The area term of the ingoing affine graph is its induced angular
density, and the entropy of every nonempty cut in this family is fixed. -/
theorem horizon_ingoing_affine_generalized_entropy_variation {G R v₀ : ℝ}
    (hR : 0 < R) (hV : 0 < v₀) {profile : RoundSphere → ℝ} (hProfile : Continuous profile)
    (ω : RoundSphere) :
    HasDerivAt (nullGraphGeneralizedEntropy G
      (fun s x => (R - s * profile x)^2)
      (ingoingAffineGraphCut R v₀ profile))
      (-(2 * R) / (4 * G) * ∫ x, profile x ∂roundAngularMeasure) 0 := by
  let f : ℝ → ℝ := fun z => (R - z)^2
  have hf : ContDiffAt ℝ 1 f 0 := (contDiffAt_const.sub contDiffAt_id).pow 2
  have hd : HasDerivAt f (-(2 * R)) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_sub R).pow 2
    convert h using 1
    · rfl
    · norm_num [id_eq]
  have hArea := integral_scaled_profile_first_variation roundAngularMeasure hf hd hProfile
  have hEntropy := (hasDerivAt_const (0 : ℝ) (sectorVonNeumannEntropy (1 / 2))).congr_of_eventuallyEq
    (shapeCutEntropyFamily_constant (ingoingAffineGraphCut_eventually_nonempty hR hV profile ω))
  unfold nullGraphGeneralizedEntropy genEntropy
  convert (hArea.div_const (4 * G)).add hEntropy using 1
  simp only [add_zero, div_eq_mul_inv]
  ring

/-- Quantum expansion is normalized by proper area. The outgoing value
is zero and the ingoing value is `-2/R` in the affine radius parameter. -/
theorem horizon_affine_quantum_marginal {G R v₀ : ℝ}
    (hG : 0 < G) (hR : 0 < R) (hV : 0 < v₀)
    (profile : RoundSphere → ℝ) (hProfile : Continuous profile) (ω : RoundSphere) :
    HasDerivAt (nullGraphGeneralizedEntropy G
      (fun s x => kruskalAreaRadius R 0 (v₀ + s * profile x)^2)
      (outgoingGraphCut v₀ profile)) 0 0 ∧
    HasDerivAt (nullGraphGeneralizedEntropy G
      (fun s x => (R - s * profile x)^2)
      (ingoingAffineGraphCut R v₀ profile))
      (∫ x, (R^2 / (4 * G)) * (-2 / R) * profile x ∂roundAngularMeasure) 0 ∧
    -2 / R < 0 := by
  have hOut : ∀ᶠ s in 𝓝 (0 : ℝ), (outgoingGraphCut v₀ profile s).Nonempty :=
    Eventually.of_forall (fun s => outgoingGraphCut_nonempty v₀ profile s ω)
  have hOutVar := (horizon_null_graph_generalized_entropy_variations
    (G := G) (R := R) (v₀ := v₀) hProfile hOut hOut).1
  refine ⟨hOutVar, ?_, div_neg_of_neg_of_pos (by norm_num) hR⟩
  rw [integral_const_mul]
  convert horizon_ingoing_affine_generalized_entropy_variation (G := G) hR hV hProfile ω using 1
  field_simp [hR.ne', hG.ne']

end AffineHorizonVariation

section CartesianSchwarzschildEnd

def cartesianRadius (x : CubeCoordinates) : ℝ := Real.sqrt (∑ i, (x i)^2)

def cartesianRadial (x : CubeCoordinates) (i : Fin 3) : ℝ := x i / cartesianRadius x

def schwSpatialMetric (R : ℝ) (x : CubeCoordinates) (i j : Fin 3) : ℝ :=
  (if i = j then 1 else 0) + R / (cartesianRadius x - R) * cartesianRadial x i * cartesianRadial x j

private theorem cartesianCoordinate_partial (x : CubeCoordinates) (k i : Fin 3) :
    HasDerivAt (fun s : ℝ => (x + s • cubeBasisVector k) i) (if k = i then 1 else 0) 0 := by
  simpa [cubeBasisVector, Pi.single_apply, eq_comm, id_eq] using
    (((hasDerivAt_id (0 : ℝ)).mul_const (cubeBasisVector k i)).const_add (x i))

theorem cartesianRadius_partial {x : CubeCoordinates} (hx : 0 < cartesianRadius x) (k : Fin 3) :
    HasDerivAt (fun s : ℝ => cartesianRadius (x + s • cubeBasisVector k)) (cartesianRadial x k) 0 := by
  have hsum : HasDerivAt (fun s : ℝ => ∑ i : Fin 3, ((x + s • cubeBasisVector k) i)^2)
      (∑ i : Fin 3, 2 * x i * (if k = i then 1 else 0)) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    have hi := (cartesianCoordinate_partial x k i).pow 2
    change HasDerivAt (fun s : ℝ => ((x + s • cubeBasisVector k) i)^2)
      ((2 : ℝ) * ((x + (0 : ℝ) • cubeBasisVector k) i) ^ ((2 : ℕ) - 1) * (if k = i then 1 else 0)) 0 at hi
    by_cases hki : k = i <;> simpa [hki] using hi
  have hpos : 0 ≤ ∑ i : Fin 3, (x i)^2 := by positivity
  have hv : (∑ i : Fin 3, ((x + (0 : ℝ) • cubeBasisVector k) i)^2) ≠ 0 := by
    simpa only [zero_smul, add_zero] using (ne_of_gt ((Real.sqrt_pos).mp hx))
  have h := hsum.sqrt hv
  have hsum' : (∑ i : Fin 3, 2 * x i * (if k = i then 1 else 0)) = 2 * x k := by
    simp [mul_ite]
  rw [hsum', zero_smul, add_zero] at h
  convert h using 1
  · rfl
  · unfold cartesianRadial cartesianRadius
    ring

theorem cartesianRadial_partial {x : CubeCoordinates} (hx : 0 < cartesianRadius x) (k i : Fin 3) :
    HasDerivAt (fun s : ℝ => cartesianRadial (x + s • cubeBasisVector k) i)
      (((if k = i then 1 else 0) - cartesianRadial x k * cartesianRadial x i) / cartesianRadius x) 0 := by
  have h := (cartesianCoordinate_partial x k i).fun_div (cartesianRadius_partial hx k)
    (by simpa only [zero_smul, add_zero] using hx.ne')
  convert h using 1
  · rfl
  · simp [cartesianRadial]
    field_simp [hx.ne']
    split <;> ring

/-- The tensor used in the ADM flux is the actual Cartesian derivative of
the spatial metric, with the radial unit vector differentiated as well. -/
theorem schwSpatialMetric_partial {R : ℝ} (hR : 0 < R) {x : CubeCoordinates}
    (hx : R < cartesianRadius x) (k i j : Fin 3) :
    HasDerivAt (fun s : ℝ => schwSpatialMetric R (x + s • cubeBasisVector k) i j)
      (radialMetricPartial (cartesianRadial x) (R / (cartesianRadius x - R))
        (-R / (cartesianRadius x - R)^2) (cartesianRadius x) k i j) 0 := by
  have hxp := hR.trans hx
  let r := cartesianRadius x
  let n := cartesianRadial x
  let z := fun s : ℝ => x + s • cubeBasisVector k
  have hz : z 0 = x := by simp [z]
  let a := fun s => R / (cartesianRadius (z s) - R)
  let b := fun s => cartesianRadial (z s) i
  let d := fun s => cartesianRadial (z s) j
  have ha0 : a 0 = R / (r - R) := by unfold a; rw [hz]
  have hb0 : b 0 = n i := by unfold b; rw [hz]
  have hd0 : d 0 = n j := by unfold d; rw [hz]
  have hA : HasDerivAt a ((-R / (r - R)^2) * n k) 0 := by
    have hv : cartesianRadius (z 0) - R ≠ 0 := by rw [hz]; exact (sub_pos.mpr hx).ne'
    have h := (hasDerivAt_const (0 : ℝ) R).fun_div ((cartesianRadius_partial hxp k).sub_const R) hv
    change HasDerivAt a
      ((0 * (cartesianRadius (z 0) - R) - R * n k) / (cartesianRadius (z 0) - R)^2) 0 at h
    rw [hz] at h
    convert h using 1
    change _ = (0 * (r - R) - R * n k) / (r - R)^2
    ring
  have hb := cartesianRadial_partial hxp k i
  have hd := cartesianRadial_partial hxp k j
  change HasDerivAt b _ 0 at hb
  change HasDerivAt d _ 0 at hd
  have h := ((hA.mul hb).mul hd).const_add (if i = j then (1 : ℝ) else 0)
  rw [show (a * b) 0 = a 0 * b 0 from rfl, ha0, hb0, hd0] at h
  convert h using 1
  · rfl
  · unfold radialMetricPartial
    ring

theorem cartesianRadial_unit {x : CubeCoordinates} (hx : 0 < cartesianRadius x) :
    (∑ i, (cartesianRadial x i)^2) = 1 := by
  simp only [cartesianRadial, div_pow, ← Finset.sum_div]
  have h : (cartesianRadius x)^2 = ∑ i, (x i)^2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [← h, div_self (pow_ne_zero 2 hx.ne')]

theorem schwSpatialMetric_falloff {R : ℝ} (hR : 0 < R) {x : CubeCoordinates}
    (hx : 2 * R ≤ cartesianRadius x) (i j : Fin 3) :
    |schwSpatialMetric R x i j - (if i = j then 1 else 0)| ≤ 2 * R / cartesianRadius x := by
  have hr : 0 < cartesianRadius x := (by linarith : 0 < 2 * R).trans_le hx
  have hRr : 0 < cartesianRadius x - R := by linarith
  have hn (k : Fin 3) : |cartesianRadial x k| ≤ 1 := by
    have h := Finset.single_le_sum (s := Finset.univ) (f := fun l => (cartesianRadial x l)^2)
      (fun l _ => sq_nonneg (cartesianRadial x l)) (Finset.mem_univ k)
    rw [cartesianRadial_unit hr] at h
    exact (sq_le_one_iff_abs_le_one _).mp h
  unfold schwSpatialMetric
  rw [add_sub_cancel_left, abs_mul, abs_mul, abs_of_nonneg (div_nonneg hR.le hRr.le)]
  calc
    _ ≤ R / (cartesianRadius x - R) * 1 * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hn i) (by positivity)) (hn j) (abs_nonneg _) (by positivity)
    _ ≤ 2 * R / cartesianRadius x := by
      rw [mul_one, mul_one, div_le_div_iff₀ hRr hr]
      nlinarith only [mul_nonneg hR.le (sub_nonneg.mpr hx)]

end CartesianSchwarzschildEnd

section SchwarzschildADMFlux

def chartPartialSpatialMetric (R : ℝ) (x : CubeCoordinates) (k i j : Fin 3) : ℝ :=
  deriv (fun s : ℝ => schwSpatialMetric R (x + s • cubeBasisVector k) i j) 0

def chartADMNormalFlux (R : ℝ) (x : CubeCoordinates) : ℝ :=
  ∑ i : Fin 3, cartesianRadial x i * (∑ j : Fin 3,
    (chartPartialSpatialMetric R x j i j - chartPartialSpatialMetric R x i j j))

theorem chartADMNormalFlux_eq {R : ℝ} (hR : 0 < R) {x : CubeCoordinates} (hx : R < cartesianRadius x) :
    chartADMNormalFlux R x = 2 * (R / (cartesianRadius x - R)) / cartesianRadius x := by
  unfold chartADMNormalFlux chartPartialSpatialMetric
  simp_rw [(schwSpatialMetric_partial hR hx _ _ _).deriv]
  exact radialMetric_normal_flux (cartesianRadial_unit (hR.trans hx)) _ _ _

def cartesianSpherePoint (r : ℝ) (ω : RoundSphere) : CubeCoordinates :=
  r • euclideanCoordinates.symm ω.val

theorem cartesianSpherePoint_radius {r : ℝ} (hr : 0 < r) (ω : RoundSphere) :
    cartesianRadius (cartesianSpherePoint r ω) = r := by
  let p := euclideanCoordinates.symm ω.val
  have hNorm : ‖euclideanCoordinates p‖ = 1 := by
    rw [show euclideanCoordinates p = ω.val from euclideanCoordinates.apply_symm_apply _]
    exact mem_sphere_zero_iff_norm.mp ω.property
  have hp : p ∈ stereoSphere := (stereoSphere_iff_norm p).mpr hNorm
  have hsum : ∑ i : Fin 3, p i ^ 2 = 1 := by
    rw [Fin.sum_univ_three]
    exact hp
  unfold cartesianRadius
  have he (i : Fin 3) : (cartesianSpherePoint r ω i)^2 = r^2 * (p i)^2 := by
    change (r * p i)^2 = _
    ring
  simp only [he, ← Finset.mul_sum, hsum, mul_one]
  exact Real.sqrt_sq hr.le

/-- The geometric ADM surface integral on the Schwarzschild end, with
the Cartesian metric partial derivatives and the round area measure. -/
def schwarzschildADMSurfaceIntegral (G R r : ℝ) : ℝ :=
  (∫ ω, r^2 * chartADMNormalFlux R (cartesianSpherePoint r ω) ∂roundAngularMeasure) /
    (16 * Real.pi * G)

theorem schwarzschildADMSurfaceIntegral_eq {G R r : ℝ} (hR : 0 < R) (hr : R < r) :
    schwarzschildADMSurfaceIntegral G R r = admSurfaceMass G R r := by
  have hr' := hR.trans hr
  have hFlux (ω : RoundSphere) :
      chartADMNormalFlux R (cartesianSpherePoint r ω) = 2 * (R / (r - R)) / r := by
    have hx : R < cartesianRadius (cartesianSpherePoint r ω) := by rwa [cartesianSpherePoint_radius hr']
    rw [chartADMNormalFlux_eq hR hx, cartesianSpherePoint_radius hr']
  unfold schwarzschildADMSurfaceIntegral admSurfaceMass
  simp_rw [hFlux]
  rw [integral_mul_const, roundAngularMeasure_horizon_area]

theorem schwarzschild_ADM_limit {G M : ℝ} (hG : 0 < G) (hM : 0 < M) :
    Tendsto (schwarzschildADMSurfaceIntegral G (horizonRadius G M)) atTop (𝓝 M) := by
  have hR : 0 < horizonRadius G M := by unfold horizonRadius; positivity
  exact (adm_mass_at_infinity hG hM).congr'
    ((eventually_gt_atTop _).mono fun _ hr => (schwarzschildADMSurfaceIntegral_eq hR hr).symm)

/-- The Schwarzschild static time slice is obtained in advanced
coordinates by putting `dv = dr / (1 - R/r)`. -/
theorem ef_static_spatial_square {R r : ℝ} (hR : 0 < R) (hr : R < r) (dr angularSq : ℝ) :
    -(1 - R / r) * (dr / (1 - R / r)) ^ 2 +
      2 * (dr / (1 - R / r)) * dr + r^2 * angularSq =
      dr^2 + R / (r - R) * dr^2 + r^2 * angularSq := by
  have hr0 := (hR.trans hr).ne'
  have hgap := (sub_pos.mpr hr).ne'
  have hf : 1 - R / r = (r - R) / r := by field_simp
  rw [hf]
  field_simp [hr0, hgap]
  ring

theorem schwSpatialMetric_quadraticForm (R : ℝ) (x dx : CubeCoordinates) :
    (∑ i : Fin 3, ∑ j : Fin 3, dx i * schwSpatialMetric R x i j * dx j) =
      (∑ i, (dx i)^2) + R / (cartesianRadius x - R) * (∑ i, cartesianRadial x i * dx i)^2 := by
  simp [schwSpatialMetric, Fin.sum_univ_three]
  ring

/-- The Cartesian coefficients used in the ADM integral are the pullback
of the static spatial metric, including its angular part. -/
theorem schwarzschild_static_cartesian_pullback {R : ℝ} (hR : 0 < R) {x : CubeCoordinates}
    (hx : R < cartesianRadius x) (dx : CubeCoordinates) :
    let r := cartesianRadius x
    let dr := ∑ i, cartesianRadial x i * dx i
    let angularSq := (∑ i, (dx i - dr * cartesianRadial x i)^2) / r^2;
    -(1 - R / r) * (dr / (1 - R / r)) ^ 2 +
      2 * (dr / (1 - R / r)) * dr + r^2 * angularSq =
      (∑ i : Fin 3, ∑ j : Fin 3, dx i * schwSpatialMetric R x i j * dx j) := by
  dsimp only
  rw [ef_static_spatial_square hR hx, schwSpatialMetric_quadraticForm]
  let r := cartesianRadius x
  let dr := ∑ i, cartesianRadial x i * dx i
  have hOrth : (∑ i, (dx i - dr * cartesianRadial x i)^2) = (∑ i, (dx i)^2) - dr^2 := by
    have hn := cartesianRadial_unit (hR.trans hx)
    simp only [dr, Fin.sum_univ_three] at *
    linear_combination (cartesianRadial x 0 * dx 0 + cartesianRadial x 1 * dx 1 +
      cartesianRadial x 2 * dx 2)^2 * hn
  rw [hOrth]
  field_simp [(hR.trans hx).ne']
  ring

end SchwarzschildADMFlux

section SchwarzschildHorizonCurvature

open Matrix

def efRiemann (f df ddf r s c : ℝ) (k l i j : Fin 4) : ℝ :=
  efGammaDerivative f df ddf r s c i k j l - efGammaDerivative f df ddf r s c j k i l +
    ∑ a : Fin 4, (efGamma f df r s c k i a * efGamma f df r s c a j l -
      efGamma f df r s c k j a * efGamma f df r s c a i l)

def efHorizonDualIndex (i : Fin 4) : Fin 4 := ![1, 0, 2, 3] i

theorem efHorizonMetric_support (R s : ℝ) (i j : Fin 4) :
    efMetric 0 R s i j =
      if j = efHorizonDualIndex i then efMetric 0 R s i (efHorizonDualIndex i) else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [efMetric, efHorizonDualIndex]

theorem efHorizonInverse_support (R s : ℝ) (i j : Fin 4) :
    efInverse 0 R s i j =
      if j = efHorizonDualIndex i then efInverse 0 R s i (efHorizonDualIndex i) else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [efInverse, efHorizonDualIndex]

/-- The curvature-square contraction at the horizon, using that each row
of the metric and inverse in these coordinates has just one nonzero entry. -/
def efHorizonKretschmann (R s c : ℝ) : ℝ :=
  ∑ k : Fin 4, ∑ l : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
    efMetric 0 R s k (efHorizonDualIndex k) *
    efInverse 0 R s l (efHorizonDualIndex l) *
    efInverse 0 R s i (efHorizonDualIndex i) *
    efInverse 0 R s j (efHorizonDualIndex j) *
    efRiemann 0 R⁻¹ (-2 / R^2) R s c k l i j *
    efRiemann 0 R⁻¹ (-2 / R^2) R s c (efHorizonDualIndex k) (efHorizonDualIndex l)
      (efHorizonDualIndex i) (efHorizonDualIndex j)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem efHorizonKretschmann_eq {R theta : ℝ} (hR : R ≠ 0) (hs : Real.sin theta ≠ 0) :
    efHorizonKretschmann R (Real.sin theta) (Real.cos theta) = 12 / R^4 := by
  norm_num [efHorizonKretschmann, efHorizonDualIndex, efMetric, efInverse, efRiemann, efGamma,
    efGammaDerivative, Fin.sum_univ_succ]
  field_simp [hR, hs]
  linear_combination 8 * (Real.cos theta^2 - Real.sin theta^2 - 1) * Real.sin_sq_add_cos_sq theta

def horizonMetricDiagonalWeight (R s : ℝ) (i : Fin 4) : ℝ := ![1, 1, R^2, R^2 * s^2] i

def horizonInverseDiagonalWeight (R s : ℝ) (i : Fin 4) : ℝ := ![1, 1, 1 / R^2, 1 / (R^2 * s^2)] i

theorem efHorizonMetric_weighted (R s : ℝ) (i j : Fin 4) :
    efMetric 0 R s i j =
      if j = efHorizonDualIndex i then horizonMetricDiagonalWeight R s i else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [efMetric, efHorizonDualIndex, horizonMetricDiagonalWeight]

theorem efHorizonInverse_weighted (R s : ℝ) (i j : Fin 4) :
    efInverse 0 R s i j =
      if j = efHorizonDualIndex i then horizonInverseDiagonalWeight R s i else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [efInverse, efHorizonDualIndex, horizonInverseDiagonalWeight]

/-- The shortened formula equals the full contraction of the Riemann
tensor with the metric and the three inverse metric factors. -/
theorem efHorizonKretschmann_is_contraction (R s c : ℝ) :
    efHorizonKretschmann R s c =
      ∑ k : Fin 4, ∑ l : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
        ∑ a : Fin 4, (efMetric 0 R s k a *
        ∑ b : Fin 4, (efInverse 0 R s l b *
        ∑ d : Fin 4, (efInverse 0 R s i d *
        ∑ e : Fin 4, (efInverse 0 R s j e *
          (efRiemann 0 R⁻¹ (-2 / R^2) R s c k l i j *
           efRiemann 0 R⁻¹ (-2 / R^2) R s c a b d e))))) := by
  simp only [efHorizonKretschmann, efHorizonMetric_weighted, efHorizonInverse_weighted,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [mul_assoc]

end SchwarzschildHorizonCurvature

section StrictQuantumPenroseCounterexample

open scoped Manifold

/-- A counterexample to the strict mass-entropy formula with the
future-boundary prescription and the compact smooth comparison cuts of
the exterior Cauchy slice. The state is the equal mixture of the two
locally constant sectors. -/
structure StrictQuantumPenroseCounterexample (G M v₀ : ℝ) (h₀ : 0 ≤ v₀) : Prop where
  lightNonempty : (causalLightsheet (horizonRadius G M) v₀).Nonempty
  lightOnHorizon : ∀ p, p ∈ causalLightsheet (horizonRadius G M) v₀ ↔
    (nullCoordinates p).1 = 0 ∧ v₀ ≤ (nullCoordinates p).2
  admMass : Tendsto (schwarzschildADMSurfaceIntegral G (horizonRadius G M)) atTop (𝓝 M)
  asymptoticFlat : ∀ x : CubeCoordinates, 2 * horizonRadius G M ≤ cartesianRadius x →
    ∀ i j : Fin 3, |schwSpatialMetric (horizonRadius G M) x i j - (if i = j then 1 else 0)| ≤
      2 * horizonRadius G M / cartesianRadius x
  areaNormalization : (∫ _ : RoundSphere, (horizonRadius G M)^2 ∂roundAngularMeasure) = horizonArea G M
  vacuum : ∀ (r theta : ℝ), r ≠ 0 → Real.sin theta ≠ 0 → ∀ i j : Fin 4,
    efRicci (1 - horizonRadius G M / r) (horizonRadius G M / r^2)
      (-2 * horizonRadius G M / r^3) r (Real.sin theta) (Real.cos theta) i j = 0
  horizonCurvature : ∀ theta : ℝ, Real.sin theta ≠ 0 →
    efHorizonKretschmann (horizonRadius G M) (Real.sin theta) (Real.cos theta) =
      12 / (horizonRadius G M)^4
  zeroMatterMetricResponse : ∀ x y : KruskalPoint,
    ∀ (metric : ℝ → KruskalPoint → Fin 4 → Fin 4 → ℝ) (s : ℝ),
    HasDerivAt (fun t => locallyConstantMatterAction x y (1 / 2) (metric t)) 0 s
  outerCauchySlice : ∀ c : KruskalCausalWorldline (horizonRadius G M),
    c.domain.Nonempty → c.trace ⊆ fourDimensionalOuterWedge v₀ →
    c.inextendibleWithin (fourDimensionalOuterWedge v₀) →
    ∃! t : ℝ, ∃ ht : t ∈ c.domain, kruskalSliceTime (c.point ht) = v₀
  marginalAndFutureNonexpanding :
    ∀ v : ℝ, v₀ ≤ v → ∀ profile : RoundSphere → ℝ, Continuous profile →
      ∀ _ω : RoundSphere,
        let R := horizonRadius G M
        HasDerivAt (nullGraphGeneralizedEntropy G
          (fun s x => kruskalAreaRadius R 0 (v + s * profile x)^2)
          (outgoingGraphCut v profile)) 0 0 ∧
        HasDerivAt (nullGraphGeneralizedEntropy G
          (fun s x => (R - s * profile x)^2)
          (ingoingAffineGraphCut R v profile))
          (∫ x, (R^2 / (4 * G)) * (-2 / R) * profile x ∂roundAngularMeasure) 0 ∧
        -2 / R < 0
  exteriorMinimal :
    ∀ {X : Type*} [TopologicalSpace X] [ChartedSpace StereoPlane X]
    [IsManifold 𝓘(ℝ, StereoPlane) 1 X] [CompactSpace X] [LocallyCompactSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X],
    ∀ (σ : ExteriorSurface v₀ X) (cut : EnclosingRegion σ),
      let R := horizonRadius G M
      ∃ hLight : (comparisonLightsheet R h₀ cut.outside).Nonempty,
        genEntropy G (horizonArea G M) (continuumCutEntropy lightNonempty (1 / 2)) ≤
          genEntropy G (σ.intrinsicArea R) (continuumCutEntropy hLight (1 / 2))
  exactGap : 4 * Real.pi * G * M^2 -
    genEntropy G (horizonArea G M) (continuumCutEntropy lightNonempty (1 / 2)) = -Real.log 2
  strictFailure : M < Real.sqrt
    (genEntropy G (horizonArea G M) (continuumCutEntropy lightNonempty (1 / 2)) / (4 * Real.pi * G))

theorem strict_quantum_penrose_counterexample {G M v₀ : ℝ}
    (hG : 0 < G) (hM : 0 < M) (h₀ : 0 < v₀) (h₂ : v₀ < 2) :
    StrictQuantumPenroseCounterexample G M v₀ h₀.le := by
  have hR : 0 < horizonRadius G M := by unfold horizonRadius; positivity
  obtain ⟨hL, hH, _, hGap, hFailure⟩ := causal_lightsheet_quantum_penrose_gap hG hM h₀ h₂
  refine ⟨hL, hH, schwarzschild_ADM_limit hG hM,
    (fun _ hx i j => schwSpatialMetric_falloff hR hx i j), roundAngularMeasure_horizon_area _,
    ?_, (fun theta hs => efHorizonKretschmann_eq (theta := theta) hR.ne' hs), ?_, ?_, ?_, ?_, hGap, hFailure⟩
  · intro r θ hr hθ i j
    exact efSchwarzschild_vacuum (horizonRadius G M) hr hθ i j
  · intro x y metric s
    exact locallyConstantMatterAction_metric_variation x y (1 / 2) metric s
  · intro c hn hw he
    exact c.crosses_open_wedge_slice hR ⟨by linarith, h₂⟩ hn hw he
  · intro v hv profile hp ω
    exact horizon_affine_quantum_marginal hG hR (h₀.trans_le hv) profile hp ω
  · intro X _ _ _ _ _ _ _ _ σ cut
    exact ⟨cut.lightsheet_nonempty hR h₀.le h₂,
      causal_lightsheet_minimality_for_enclosing_region hG hM h₀.le h₂ σ cut⟩

/-- Counterexamples exist with horizon radii exceeding any prescribed
lower radius, at each positive Newton constant. -/
theorem strict_quantum_penrose_counterexample_large_radius {G : ℝ} (hG : 0 < G) (lowerRadius : ℝ) :
    ∃ M : ℝ, 0 < M ∧ lowerRadius ≤ horizonRadius G M ∧
      StrictQuantumPenroseCounterexample G M 1 (by norm_num) := by
  let R := max lowerRadius 1
  let M := R / (2 * G)
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right lowerRadius 1)
  have hM : 0 < M := div_pos hR (by positivity)
  have hEq : horizonRadius G M = R := by
    unfold horizonRadius M
    field_simp [hG.ne']
  refine ⟨M, hM, ?_, strict_quantum_penrose_counterexample hG hM (by norm_num) (by norm_num)⟩
  rw [hEq]
  exact le_max_left _ _

/-- For any positive bound on the dimensionless horizon curvature, the
same strict counterexample can be chosen within that bound. -/
theorem strict_quantum_penrose_counterexample_small_curvature {G ε : ℝ}
    (hG : 0 < G) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ StrictQuantumPenroseCounterexample G M 1 (by norm_num) ∧
      ∀ theta : ℝ, Real.sin theta ≠ 0 →
        G^2 * efHorizonKretschmann (horizonRadius G M) (Real.sin theta) (Real.cos theta) < ε := by
  let B := max 1 (12 * G^2 / ε + 1)
  obtain ⟨M, hM, hB, hCounter⟩ := strict_quantum_penrose_counterexample_large_radius hG B
  let R := horizonRadius G M
  have hR : 0 < R := by unfold R horizonRadius; positivity
  have hOne : 1 ≤ R := (le_max_left _ _).trans hB
  have hRad : 12 * G^2 / ε < R := by
    have h := (le_max_right (1 : ℝ) (12 * G^2 / ε + 1)).trans hB
    linarith
  have hPow : R ≤ R^4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hOne (show (1 : ℕ) ≤ 4 by decide)
  refine ⟨M, hM, hCounter, fun theta hθ => ?_⟩
  rw [hCounter.horizonCurvature theta hθ]
  change G^2 * (12 / R^4) < ε
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  have hScale := (div_lt_iff₀ hε).mp (hRad.trans_le hPow)
  nlinarith only [hScale]

end StrictQuantumPenroseCounterexample

#print axioms QuantumPenrose.KruskalCausalWorldline.crosses_open_wedge_slice
#print axioms QuantumPenrose.locallyConstantMatterAction_metric_variation
#print axioms QuantumPenrose.horizon_affine_quantum_marginal
#print axioms QuantumPenrose.schwarzschild_static_cartesian_pullback
#print axioms QuantumPenrose.schwarzschild_ADM_limit
#print axioms QuantumPenrose.efHorizonKretschmann_is_contraction
#print axioms QuantumPenrose.efHorizonKretschmann_eq
#print axioms QuantumPenrose.strict_quantum_penrose_counterexample
#print axioms QuantumPenrose.strict_quantum_penrose_counterexample_large_radius
#print axioms QuantumPenrose.strict_quantum_penrose_counterexample_small_curvature

end QuantumPenrose

end
