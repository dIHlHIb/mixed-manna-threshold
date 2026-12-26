#!/bin/sh
# Run from the package root with the pinned toolchain.
set -eu
export CC=cc
work=.proof-check-$$
mkdir "$work"
trap 'rm -f "$work"/Test.lean "$work"/log "$work"/*.olean; rmdir "$work"' 0
trap 'exit 1' INT HUP TERM
run() {
    lean -j1 "$@"
}
run --version | grep -F 'version 4.19.0,'
export LEAN_PATH="$PWD/$work"
modules="Sharp Near Repair Scalars Finite Market Prices Least Targets Layers Transfers Nonnegative Negative Normalization Existence"
for src in lean/*.lean; do
    case " $modules " in
        *" $(basename "$src" .lean) "*) ;;
        *) echo "Unlisted source $src" >&2; exit 1 ;;
    esac
    if grep -En '^[[:space:]]*prefix[[:space:]:]|(^|[^[:alnum:]_])(sorry|sorryAx|admit|axiom|unsafe|implemented_by|implementedBy|allowUnsafeReducibility|native_decide|extern|opaque|syntax|macro|elab|notation|infix[lr]?|postfix|initialize|run_tac)([^[:alnum:]_]|$)' "$src"; then
        echo "Forbidden source construct in $src" >&2
        exit 1
    fi
done
for mod in $modules; do
    src=lean/$mod.lean
    test -f "$src"
    if ! run -DwarningAsError=true -o "$work/$mod.olean" "$src" >"$work/log" 2>&1; then
        cat "$work/log" >&2
        exit 1
    fi
    cat "$work/log"
    # Fail closed on unknown dependencies, multiline or unexpected output.
    awk '
      /^\047[[:alnum:]_.]+\047 does not depend on any axioms$/ { next }
      /^\047[[:alnum:]_.]+\047 depends on axioms: \[/ {
        sub(/^.*axioms: \[/,"")
        if (!sub(/\]$/,"")) exit 1
        n=split($0,a,", ")
        for(i=1;i<=n;i++)
          if (a[i]!="propext" && a[i]!="Quot.sound" && a[i]!="Classical.choice") exit 1
        next
      }
      { exit 1 }
    ' "$work/log"
    for name in $(sed -n 's/^#print axioms //p' "$src"); do
        grep -F ".$name'" "$work/log" >/dev/null || exit 1
    done
done
audit() {
    file=$1
    shift
    for name do
        grep -Fx "#print axioms $name" "lean/$file.lean" >/dev/null || exit 1
    done
}
mutate() {
    src=lean/$1.lean
    sed "$2" "$src" >"$work/Test.lean"
    if cmp -s "$src" "$work/Test.lean"; then
        echo "Mutation missed its target" >&2
        exit 1
    fi
    if run "$work/Test.lean" >"$work/log" 2>&1; then
        echo "Mutation survived: $3" >&2
        exit 1
    fi
    if ! grep -Ei 'error: (type mismatch|application type mismatch|unsolved goals|omega|tactic|failed to prove|invalid .*argument|invalid constructor|.*has type)' "$work/log" >/dev/null; then
        cat "$work/log" >&2
        exit 1
    fi
    echo "Rejected: $3"
}
audit Near together obstruction bounds witnessFair witnessPO near exampleTwo
audit Sharp obstruction witnessFair witnessPO profile sharpness example16
audit Repair interlace deleteGood commonWeight redistribute exampleMove exampleDeletion
audit Scalars mulLt
audit Finite pairLt
audit Market supportedPO
audit Prices extend attainable
audit Least optimal bounded
audit Targets feasibleOf
audit Layers optimize incoming
audit Transfers noMove
audit Nonnegative optimalFair fromNonnegative
audit Negative settled negativeFair
audit Normalization normalizedExistence normalize restoreFair restorePO
audit Existence existence atBoundary exampleExistence
mutate Existence '/^theorem existence /,/ := by$/s/b i\*d c ≤ m.v i g/b i*d c ≤ m.v i g + 1/' 'weaken the size threshold by one'
mutate Existence '/^theorem atBoundary /,/ := by$/s/(true,false) = 4/(true,false) = 5/' 'raise the boundary good by one'
mutate Negative '/^theorem settled /,/ := by$/s/own m A j ≤ without m A i i c/own m A j < without m A i i c/' 'require strict comparison after dropping a chore'
mutate Existence '/^theorem existence /,/ := by$/s/EF1 m A ∧ fPO m A/(∀ i j, bundle m A i j ≤ own m A i) ∧ fPO m A/' 'demand envy-freeness without any deletion'
mutate Sharp '/^theorem profile /,/ := by$/s/value t A s = t-10/value t A s = t-9/' 'raise the exact minimum by one'
mutate Repair '/^theorem interlace /,/ := by$/s/mass a h ≤ mass b h + h/mass a h + 1 ≤ mass b h + h/' 'save one more unit in interlacing'
mutate Repair '/^theorem deleteGood /,/ := by$/s/: other ≤ self := by/: other < self := by/' 'require a strict comparison after deletion'
