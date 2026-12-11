import Lean
/-!
# Definitional equality up to the spelling of universe levels (issue #12102)

`max u v` and `max v u` are equivalent levels, but terms that differ only in how they spell
equivalent levels are neither pointer- nor structurally equal, so the structural fast paths of
`isDefEq` and of the kernel miss on them. Unfolding does not help: the unfolded terms keep the
mismatch. Both checkers must recognize such terms before unfolding.
-/

universe u v t

open Lean

-- Mario Carneiro's minimization from the issue: `bar` is a constant whose value is a large term.
structure X : Type u where x : Nat
opaque a (_ : Nat) : X.{u} := ⟨0⟩
opaque b (_ _ : X.{u}) : X.{u} := ⟨0⟩
elab "big%" : term =>
  let rec foo : Nat → Nat → Expr
    | 0, i => mkApp (mkConst ``a [.param `u]) (mkNatLit i)
    | n+1, i => mkApp2 (mkConst ``b [.param `u]) (foo n (2*i)) (foo n (2*i+1))
  pure (foo 12 0)
structure A where
opaque foo (_ : X.{u}) : A := ⟨⟩
structure B extends A
set_option maxRecDepth 100000 in
def bar : B := ⟨foo big%⟩

-- Elaborator: about 0.12M heartbeats for this declaration with the fix, about 2.1M without.
set_option maxHeartbeats 500 in
example : B.toA bar.{max v u} = B.toA bar.{max u v} := rfl

/--
Type checks `Eq.refl lhs : lhs = rhs` in the kernel alone (no `isDefEq`) and reports which
constants the kernel unfolded.
-/
def kernelCheckRefl (name : Name) (ty lhs rhs : Expr) (lvl : Level) : Elab.Command.CommandElabM Unit := do
  let decl := Declaration.thmDecl {
    name, levelParams := [`u, `v]
    type := mkApp3 (mkConst ``Eq [lvl]) ty lhs rhs
    value := mkApp2 (mkConst ``Eq.refl [lvl]) ty lhs }
  match Kernel.Environment.addDecl ((← getEnv).toKernelEnv.enableDiag true) (← getOptions) decl with
  | .ok env =>
    let unfolded := env.diagnostics.unfoldCounter.toList.map (·.1) |>.toArray.qsort Name.lt
    logInfo m!"{name}: unfolded {unfolded}"
  | .error _ => logInfo m!"{name}: kernel error"

def vu : Level := .max (.param `v) (.param `u)
def uv : Level := .max (.param `u) (.param `v)

-- Kernel, projection of a constant: `B.toA bar.{max v u} = B.toA bar.{max u v}`. The projection
-- function `B.toA` has no universe parameters, so it is unfolded; `bar` must not be.
/-- info: projConst: unfolded [B.toA] -/
#guard_msgs in
run_cmd
  kernelCheckRefl `projConst (mkConst ``A)
    (mkApp (mkConst ``B.toA) (mkConst ``bar [vu])) (mkApp (mkConst ``B.toA) (mkConst ``bar [uv])) 1

-- Kernel, abbreviation applied to a large argument (the shape of projection functions such as
-- `DFunLike.coe` in Mathlib): `wrap.{max v u} t.{max v u} = wrap.{max u v} t.{max u v}`.
abbrev wrap (x : X.{u}) : X.{u} := x
def tree (l : Level) : Expr :=
  let rec go : Nat → Nat → Expr
    | 0, i => mkApp (mkConst ``a [l]) (mkNatLit i)
    | n+1, i => mkApp2 (mkConst ``b [l]) (go n (2*i)) (go n (2*i+1))
  go 12 0

/-- info: abbrevApp: unfolded [] -/
#guard_msgs in
run_cmd
  kernelCheckRefl `abbrevApp (mkConst ``X [vu])
    (mkApp (mkConst ``wrap [vu]) (tree vu)) (mkApp (mkConst ``wrap [uv]) (tree uv)) (.succ vu)

/-!
Jovan Gerbscheid's minimization (Zulip, February 2026): `inst'` gets its level from a hole that is
solved late (`max u ?w` with `?w := v` inlined), `inst` from a type known up front (normalized, so
its `max` is ordered by name). The comparison goes through projection functions and instances,
which `tryHeuristic` skips. With `β : Type t` the two spellings differ, and the elaborator used to
unfold the whole instance chain and hit `maxRecDepth`.
-/

abbrev N := 1000
class A' (α : Type u) where
  a : α → α
class B' (α : Type u) extends A' α
class C' (α : Type u) extends A' α
class X' (α : Type u) (n : Nat) where
  a : α → α
section
variable {α : Type u}
instance [X' α N] : B' α where a := X'.a N
instance [X' α N] : C' α where a := X'.a N
instance {n : Nat} [X' α n] : X' α (n + 1) where a := X'.a n
instance : X' α 0 where a x := x
end

set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 10000

#guard_msgs in
example (α : Type u) (β : Type v) :
    let inst' : B' (α × (_ : Type _)) := inferInstance;
    let inst : C' (α × β) := inferInstance;
    inst.a = inst'.a :=
  rfl

#guard_msgs in
example (α : Type u) (β : Type t) :
    let inst' : B' (α × (_ : Type _)) := inferInstance;
    let inst : C' (α × β) := inferInstance;
    inst.a = inst'.a :=
  rfl
